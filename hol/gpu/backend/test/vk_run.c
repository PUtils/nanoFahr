// Runs dispatches through Vulkan, the same protocol as metal_run: jobs on stdin, one per line,
//   spv-path gs ngroups nbufs reps then each buffer as: len w0 w1 ..., then the info words as: len w0 w1 ...
// and per job one line of every buffer's words (hex, buffers ended by |), then "time <seconds per dispatch>".
// The driver is the loader's choice: pick one with VK_DRIVER_FILES (MoltenVK, KosmicKrisp, lavapipe). Test code only.
// Build: cc -O2 vk_run.c -I/opt/homebrew/include -L/opt/homebrew/lib -lvulkan -o vk_run
#include <vulkan/vulkan.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define CK(x) do { VkResult r_ = (x); if (r_ != VK_SUCCESS) { fprintf(stderr, "%s: %d\n", #x, r_); exit(1); } } while (0)

static VkDevice dev;
static VkPhysicalDevice pd;
static VkQueue queue;
static uint32_t qf;
static VkCommandPool pool;
static int rte32;   // the device rounds binary32 to nearest even where a module asks (shaderRoundingModeRTEFloat32)

// A workgroup size or count past what the device promises is invalid usage, not an error Vulkan reports: refuse the dispatch instead.
static VkPhysicalDeviceLimits lim;

static uint32_t memtype(uint32_t bits) {
    VkPhysicalDeviceMemoryProperties mp;
    vkGetPhysicalDeviceMemoryProperties(pd, &mp);
    VkMemoryPropertyFlags want = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
    for (uint32_t i = 0; i < mp.memoryTypeCount; i++)
        if ((bits & (1u << i)) && (mp.memoryTypes[i].propertyFlags & want) == want) return i;
    fprintf(stderr, "no host-visible memory\n"); exit(1);
}

static void init(void) {
    const char *iext[] = {VK_KHR_PORTABILITY_ENUMERATION_EXTENSION_NAME};
    VkApplicationInfo app = {VK_STRUCTURE_TYPE_APPLICATION_INFO, 0, "vk_run", 1, 0, 0, VK_API_VERSION_1_1};
    VkInstanceCreateInfo ici = {VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, 0, VK_INSTANCE_CREATE_ENUMERATE_PORTABILITY_BIT_KHR, &app,
                                0, 0, 1, iext};
    VkInstance inst;
    CK(vkCreateInstance(&ici, 0, &inst));
    uint32_t n = 8;
    VkPhysicalDevice pds[8];
    CK(vkEnumeratePhysicalDevices(inst, &n, pds));
    if (!n) { fprintf(stderr, "no device\n"); exit(1); }
    // A real GPU before one on the CPU, so that lavapipe, installed beside a vendor's driver, never stands in for it.
    VkPhysicalDeviceProperties pp;
    pd = pds[0];
    for (uint32_t i = 0; i < n; i++) {
        vkGetPhysicalDeviceProperties(pds[i], &pp);
        if (pp.deviceType != VK_PHYSICAL_DEVICE_TYPE_CPU) { pd = pds[i]; break; }
    }
    vkGetPhysicalDeviceProperties(pd, &pp);
    fprintf(stderr, "device: %s\n", pp.deviceName);
    lim = pp.limits;
    uint32_t nq = 16;
    VkQueueFamilyProperties qp[16];
    vkGetPhysicalDeviceQueueFamilyProperties(pd, &nq, qp);
    for (qf = 0; qf < nq && !(qp[qf].queueFlags & VK_QUEUE_COMPUTE_BIT); qf++) {}
    uint32_t ne = 0;
    vkEnumerateDeviceExtensionProperties(pd, 0, &ne, 0);
    VkExtensionProperties *ep = malloc(ne * sizeof *ep);
    vkEnumerateDeviceExtensionProperties(pd, 0, &ne, ep);
    const char *dext[2];
    uint32_t nd = 0, fc = 0;
    for (uint32_t i = 0; i < ne; i++) {
        if (!strcmp(ep[i].extensionName, "VK_KHR_portability_subset")) dext[nd++] = "VK_KHR_portability_subset";
        if (!strcmp(ep[i].extensionName, VK_KHR_SHADER_FLOAT_CONTROLS_EXTENSION_NAME)) { dext[nd++] = VK_KHR_SHADER_FLOAT_CONTROLS_EXTENSION_NAME; fc = 1; }
    }
    // A module with the GPU's own float operations declares RoundingModeRTE for 32 bits, which needs the extension (core from
    // Vulkan 1.2) and the device's promise; without them such a module is refused below rather than run.
    if (fc) {
        VkPhysicalDeviceFloatControlsPropertiesKHR fcp = {VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FLOAT_CONTROLS_PROPERTIES_KHR};
        VkPhysicalDeviceProperties2 pp2 = {VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2, &fcp};
        vkGetPhysicalDeviceProperties2(pd, &pp2);
        rte32 = fcp.shaderRoundingModeRTEFloat32 == VK_TRUE;
    }
    fprintf(stderr, "float controls: %s, shaderRoundingModeRTEFloat32: %s\n", fc ? "yes" : "no", rte32 ? "yes" : "no");
    float pri = 1;
    VkDeviceQueueCreateInfo qci = {VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO, 0, 0, qf, 1, &pri};
    // FAHRGPU_ROBUST=1 turns on robustBufferAccess. FahrGPU's kernels guard every access, so their words do not depend on it; it is
    // for a driver that performs a guarded access the branch skips and faults on its address (SwiftShader: repro/swiftshader-*).
    VkPhysicalDeviceFeatures feat = {0};
    if (getenv("FAHRGPU_ROBUST") && *getenv("FAHRGPU_ROBUST") == '1') {
        feat.robustBufferAccess = VK_TRUE;
        fprintf(stderr, "robustBufferAccess: on\n");
    }
    VkDeviceCreateInfo dci = {VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, 0, 0, 1, &qci, 0, 0, nd, dext, &feat};
    CK(vkCreateDevice(pd, &dci, 0, &dev));
    vkGetDeviceQueue(dev, qf, 0, &queue);
    VkCommandPoolCreateInfo pci = {VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, 0, VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT, qf};
    CK(vkCreateCommandPool(dev, &pci, 0, &pool));
}

static uint32_t *readfile(const char *p, size_t *len) {
    FILE *f = fopen(p, "rb");
    if (!f) { perror(p); exit(1); }
    fseek(f, 0, SEEK_END);
    *len = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint32_t *b = malloc(*len);
    if (fread(b, 1, *len, f) != *len) exit(1);
    fclose(f);
    return b;
}

static char *tok(char **s) {
    while (**s == ' ') (*s)++;
    char *t = *s;
    while (**s && **s != ' ' && **s != '\n') (*s)++;
    if (**s) *(*s)++ = 0;
    return t;
}

int main(void) {
    init();
    static char line[1 << 28];
    while (fgets(line, sizeof line, stdin)) {
        char *s = line;
        char *path = tok(&s);
        if (!*path) continue;
        uint32_t gs = atoi(tok(&s)), ng = atoi(tok(&s)), nb = atoi(tok(&s)), reps = atoi(tok(&s));
        if (gs > lim.maxComputeWorkGroupSize[0] || gs > lim.maxComputeWorkGroupInvocations || ng > lim.maxComputeWorkGroupCount[0]) {
            printf("refused: past the device's limits\ntime 0\n");
            fflush(stdout);
            continue;
        }
        uint32_t nbuf = nb + 1;
        uint32_t *lens = calloc(nbuf, 4), **words = calloc(nbuf, sizeof(uint32_t *));
        for (uint32_t i = 0; i < nbuf; i++) {
            lens[i] = atoi(tok(&s));
            words[i] = calloc(lens[i] + 1, 4);
            for (uint32_t j = 0; j < lens[i]; j++) words[i][j] = (uint32_t)strtoul(tok(&s), 0, 16);
        }
        size_t clen;
        uint32_t *code = readfile(path, &clen);
        // OpCapability RoundingModeRTE: words 0x00020011 4467, after the 5-word header.
        for (size_t i = 5; i + 1 < clen / 4; i++)
            if (code[i] == 0x00020011u && code[i + 1] == 4467u && !rte32) {
                fprintf(stderr, "%s: needs shaderRoundingModeRTEFloat32, which this device does not promise\n", path); exit(1);
            }
        VkShaderModuleCreateInfo smi = {VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, 0, 0, clen, code};
        VkShaderModule sm;
        CK(vkCreateShaderModule(dev, &smi, 0, &sm));
        VkDescriptorSetLayoutBinding *bs = calloc(nbuf, sizeof *bs);
        for (uint32_t i = 0; i < nbuf; i++)
            bs[i] = (VkDescriptorSetLayoutBinding){i, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT, 0};
        VkDescriptorSetLayoutCreateInfo dli = {VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, 0, 0, nbuf, bs};
        VkDescriptorSetLayout dsl;
        CK(vkCreateDescriptorSetLayout(dev, &dli, 0, &dsl));
        VkPipelineLayoutCreateInfo pli = {VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, 0, 0, 1, &dsl, 0, 0};
        VkPipelineLayout pl;
        CK(vkCreatePipelineLayout(dev, &pli, 0, &pl));
        VkSpecializationMapEntry me = {0, 0, 4};
        VkSpecializationInfo spi = {1, &me, 4, &gs};
        VkComputePipelineCreateInfo cpi = {VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO, 0, 0,
            {VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, 0, 0, VK_SHADER_STAGE_COMPUTE_BIT, sm, "main", &spi}, pl, 0, 0};
        VkPipeline pipe;
        CK(vkCreateComputePipelines(dev, 0, 1, &cpi, 0, &pipe));
        VkBuffer *buf = calloc(nbuf, sizeof *buf);
        VkDeviceMemory *mem = calloc(nbuf, sizeof *mem);
        uint32_t **map = calloc(nbuf, sizeof *map);
        for (uint32_t i = 0; i < nbuf; i++) {
            VkBufferCreateInfo bi = {VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, 0, 0, 4 * (lens[i] ? lens[i] : 1),
                                     VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, VK_SHARING_MODE_EXCLUSIVE, 0, 0};
            CK(vkCreateBuffer(dev, &bi, 0, &buf[i]));
            VkMemoryRequirements mr;
            vkGetBufferMemoryRequirements(dev, buf[i], &mr);
            VkMemoryAllocateInfo ai = {VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, 0, mr.size, memtype(mr.memoryTypeBits)};
            CK(vkAllocateMemory(dev, &ai, 0, &mem[i]));
            CK(vkBindBufferMemory(dev, buf[i], mem[i], 0));
            CK(vkMapMemory(dev, mem[i], 0, VK_WHOLE_SIZE, 0, (void **)&map[i]));
            memcpy(map[i], words[i], 4 * (lens[i] ? lens[i] : 1));
        }
        VkDescriptorPoolSize ps = {VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, nbuf};
        VkDescriptorPoolCreateInfo dpi = {VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, 0, 0, 1, 1, &ps};
        VkDescriptorPool dp;
        CK(vkCreateDescriptorPool(dev, &dpi, 0, &dp));
        VkDescriptorSetAllocateInfo dai = {VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO, 0, dp, 1, &dsl};
        VkDescriptorSet ds;
        CK(vkAllocateDescriptorSets(dev, &dai, &ds));
        VkDescriptorBufferInfo *dbi = calloc(nbuf, sizeof *dbi);
        VkWriteDescriptorSet *wr = calloc(nbuf, sizeof *wr);
        for (uint32_t i = 0; i < nbuf; i++) {
            dbi[i] = (VkDescriptorBufferInfo){buf[i], 0, VK_WHOLE_SIZE};
            wr[i] = (VkWriteDescriptorSet){VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, 0, ds, i, 0, 1, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 0,
                                           &dbi[i], 0};
        }
        vkUpdateDescriptorSets(dev, nbuf, wr, 0, 0);
        VkCommandBufferAllocateInfo cai = {VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, 0, pool, VK_COMMAND_BUFFER_LEVEL_PRIMARY, 1};
        VkCommandBuffer cb;
        CK(vkAllocateCommandBuffers(dev, &cai, &cb));
        VkFenceCreateInfo fci = {VK_STRUCTURE_TYPE_FENCE_CREATE_INFO, 0, 0};
        VkFence fence;
        CK(vkCreateFence(dev, &fci, 0, &fence));
        double total = 0;
        for (uint32_t r = 0; r < reps; r++) {
            if (r) for (uint32_t i = 0; i < nb; i++) memcpy(map[i], words[i], 4 * lens[i]);
            VkCommandBufferBeginInfo cbi = {VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO, 0, VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT, 0};
            CK(vkBeginCommandBuffer(cb, &cbi));
            vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe);
            vkCmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pl, 0, 1, &ds, 0, 0);
            vkCmdDispatch(cb, ng, 1, 1);
            VkMemoryBarrier mb = {VK_STRUCTURE_TYPE_MEMORY_BARRIER, 0, VK_ACCESS_SHADER_WRITE_BIT, VK_ACCESS_HOST_READ_BIT};
            vkCmdPipelineBarrier(cb, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_HOST_BIT, 0, 1, &mb, 0, 0, 0, 0);
            CK(vkEndCommandBuffer(cb));
            VkSubmitInfo si = {VK_STRUCTURE_TYPE_SUBMIT_INFO, 0, 0, 0, 0, 1, &cb, 0, 0};
            struct timespec t0, t1;
            clock_gettime(CLOCK_MONOTONIC, &t0);
            CK(vkQueueSubmit(queue, 1, &si, fence));
            CK(vkWaitForFences(dev, 1, &fence, 1, ~0ull));
            clock_gettime(CLOCK_MONOTONIC, &t1);
            total += (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
            CK(vkResetFences(dev, 1, &fence));
            CK(vkResetCommandBuffer(cb, 0));
        }
        for (uint32_t i = 0; i < nb; i++) {
            for (uint32_t j = 0; j < lens[i]; j++) printf("%x ", map[i][j]);
            printf("| ");
        }
        printf("\ntime %g\n", total / (reps ? reps : 1));
        fflush(stdout);
        vkDestroyFence(dev, fence, 0);
        vkFreeCommandBuffers(dev, pool, 1, &cb);
        vkDestroyDescriptorPool(dev, dp, 0);
        for (uint32_t i = 0; i < nbuf; i++) { vkUnmapMemory(dev, mem[i]); vkDestroyBuffer(dev, buf[i], 0); vkFreeMemory(dev, mem[i], 0); free(words[i]); }
        vkDestroyPipeline(dev, pipe, 0);
        vkDestroyPipelineLayout(dev, pl, 0);
        vkDestroyDescriptorSetLayout(dev, dsl, 0);
        vkDestroyShaderModule(dev, sm, 0);
        free(code); free(lens); free(words); free(bs); free(buf); free(mem); free(map); free(dbi); free(wr);
    }
    return 0;
}
