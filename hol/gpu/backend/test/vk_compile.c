// vk_compile FILE...: hand each SPIR-V module to the Vulkan driver's compiler, as a compute pipeline, and run nothing. Used with
// Mesa's drm-shim, which stands in for a GPU's kernel driver, so that a vendor's real shader compiler (RADV's, ANV's) sees every
// module FahrGPU emits on a machine without that GPU. It shows the compiler takes each module, neither refusing nor crashing; it
// cannot show the code is right, which only a run does. Each module is compiled at two workgroup sizes, 64 and the device's
// largest up to 1024, with as many storage buffers as it binds. Prints one line per module and a summary; exits 1 on any refusal.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <vulkan/vulkan.h>

static VkDevice dev;
static int rte32;

static uint32_t *slurp(const char *p, size_t *n) {
    FILE *f = fopen(p, "rb");
    if (!f) return 0;
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint32_t *w = malloc(sz ? sz : 4);
    *n = fread(w, 1, sz, f) / 4;
    fclose(f);
    return w;
}

// The number of bindings (one past the largest Binding decoration) and whether the module asks for RoundingModeRTE.
static void scan(const uint32_t *w, size_t n, uint32_t *nb, int *rte) {
    *nb = 0; *rte = 0;
    for (size_t i = 5; i < n;) {
        uint32_t op = w[i] & 0xffff, len = w[i] >> 16;
        if (!len) break;
        if (op == 71 && len >= 4 && w[i + 2] == 33 && w[i + 3] + 1 > *nb) *nb = w[i + 3] + 1;   // OpDecorate .. Binding n
        if (op == 16 && len >= 3 && w[i + 2] == 4462) *rte = 1;                                // OpExecutionMode .. RoundingModeRTE
        i += len;
    }
}

static VkResult compile(const uint32_t *w, size_t n, uint32_t nb, uint32_t gs) {
    VkShaderModuleCreateInfo smi = {VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, 0, 0, 4 * n, w};
    VkShaderModule sm;
    VkResult r = vkCreateShaderModule(dev, &smi, 0, &sm);
    if (r) return r;
    VkDescriptorSetLayoutBinding bs[64];
    for (uint32_t i = 0; i < nb; i++)
        bs[i] = (VkDescriptorSetLayoutBinding){i, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT, 0};
    VkDescriptorSetLayoutCreateInfo dli = {VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, 0, 0, nb, bs};
    VkDescriptorSetLayout dsl;
    vkCreateDescriptorSetLayout(dev, &dli, 0, &dsl);
    VkPipelineLayoutCreateInfo pli = {VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, 0, 0, 1, &dsl, 0, 0};
    VkPipelineLayout pl;
    vkCreatePipelineLayout(dev, &pli, 0, &pl);
    VkSpecializationMapEntry me = {0, 0, 4};
    VkSpecializationInfo spi = {1, &me, 4, &gs};
    VkComputePipelineCreateInfo cpi = {VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO, 0, 0,
        {VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, 0, 0, VK_SHADER_STAGE_COMPUTE_BIT, sm, "main", &spi}, pl, 0, 0};
    VkPipeline pipe;
    r = vkCreateComputePipelines(dev, 0, 1, &cpi, 0, &pipe);
    if (!r) vkDestroyPipeline(dev, pipe, 0);
    vkDestroyPipelineLayout(dev, pl, 0);
    vkDestroyDescriptorSetLayout(dev, dsl, 0);
    vkDestroyShaderModule(dev, sm, 0);
    return r;
}

int main(int argc, char **argv) {
    VkApplicationInfo app = {VK_STRUCTURE_TYPE_APPLICATION_INFO, 0, "vk_compile", 1, 0, 0, VK_API_VERSION_1_1};
    VkInstanceCreateInfo ici = {VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, 0, 0, &app};
    VkInstance inst;
    if (vkCreateInstance(&ici, 0, &inst)) { fprintf(stderr, "no instance\n"); return 2; }
    uint32_t n = 8;
    VkPhysicalDevice pds[8], pd = 0;
    vkEnumeratePhysicalDevices(inst, &n, pds);
    VkPhysicalDeviceProperties pp;
    for (uint32_t i = 0; i < n; i++) {   // never lavapipe: the point is the vendor's compiler
        vkGetPhysicalDeviceProperties(pds[i], &pp);
        if (pp.deviceType != VK_PHYSICAL_DEVICE_TYPE_CPU) { pd = pds[i]; break; }
    }
    if (!pd) { fprintf(stderr, "no GPU device\n"); return 2; }
    vkGetPhysicalDeviceProperties(pd, &pp);
    VkPhysicalDeviceDriverProperties drv = {VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DRIVER_PROPERTIES};
    VkPhysicalDeviceFloatControlsProperties fcp = {VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FLOAT_CONTROLS_PROPERTIES, &drv};
    VkPhysicalDeviceProperties2 pp2 = {VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2, &fcp};
    vkGetPhysicalDeviceProperties2(pd, &pp2);
    rte32 = fcp.shaderRoundingModeRTEFloat32 == VK_TRUE;
    uint32_t big = pp.limits.maxComputeWorkGroupSize[0];
    if (big > pp.limits.maxComputeWorkGroupInvocations) big = pp.limits.maxComputeWorkGroupInvocations;
    if (big > 1024) big = 1024;
    printf("device: %s; driver: %s %s; Vulkan %u.%u; shaderRoundingModeRTEFloat32: %s; largest workgroup %u\n", pp.deviceName,
           drv.driverName, drv.driverInfo, VK_VERSION_MAJOR(pp.apiVersion), VK_VERSION_MINOR(pp.apiVersion), rte32 ? "yes" : "no", big);
    uint32_t qf = 0, nq = 16;
    VkQueueFamilyProperties qp[16];
    vkGetPhysicalDeviceQueueFamilyProperties(pd, &nq, qp);
    while (qf < nq && !(qp[qf].queueFlags & VK_QUEUE_COMPUTE_BIT)) qf++;
    float pri = 1;
    VkDeviceQueueCreateInfo qci = {VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO, 0, 0, qf, 1, &pri};
    const char *ext[] = {VK_KHR_SHADER_FLOAT_CONTROLS_EXTENSION_NAME};
    VkDeviceCreateInfo dci = {VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, 0, 0, 1, &qci, 0, 0, 1, ext, 0};
    if (vkCreateDevice(pd, &dci, 0, &dev)) { fprintf(stderr, "no device\n"); return 2; }
    int bad = 0, done = 0, skipped = 0;
    for (int a = 1; a < argc; a++) {
        size_t nw;
        uint32_t *w = slurp(argv[a], &nw);
        if (!w || nw < 5 || w[0] != 0x07230203) { printf("%s: not SPIR-V\n", argv[a]); bad++; continue; }
        uint32_t nb; int rte;
        scan(w, nw, &nb, &rte);
        if (rte && !rte32) { skipped++; free(w); continue; }   // such a device is given the integer-only module instead
        uint32_t sizes[2] = {64, big};
        for (int s = 0; s < 2; s++) {
            VkResult r = compile(w, nw, nb, sizes[s]);
            if (r) { printf("%s, workgroup %u: refused, VkResult %d\n", argv[a], sizes[s], r); bad++; }
        }
        done++;
        free(w);
    }
    printf("%d modules compiled, %d with RoundingModeRTE left out, %d refused\n", done, skipped, bad);
    return bad ? 1 : 0;
}
