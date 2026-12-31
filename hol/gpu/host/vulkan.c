/* FahrGPU's Vulkan backend: SPIR-V from gpuSpirvBin's encoder, on the first device that is not a CPU's, or else lavapipe's.

   A module with the GPU's own float addition, subtraction and multiplication (lower_kh T) declares RoundingModeRTE, which a device
   promises with shaderRoundingModeRTEFloat32 (VK_KHR_shader_float_controls, core from Vulkan 1.2). On a device without it the code is
   the integer code (lower_kh F), and a module that declares it is refused. FAHRGPU_FLOATS=hw or int forces either, for testing.
   Vulkan 1.1 is the minimum.

   robustBufferAccess is turned on, and a device without it is not used (fg_open goes on to the next backend, and in the end the
   interpreter). Every access a kernel makes sits in a branch on its buffer's bound, so the words do not depend on robustness; it is
   there for a driver that performs a guarded access the branch skips (SwiftShader does: test/repro/swiftshader-guarded-load.spvasm),
   which without it may fault on an address past the buffer and stop the process, where the self-test cannot fall back. With it, such
   an access stays inside the buffer and its value is thrown away. */
#include "backend.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <vulkan/vulkan.h>

typedef struct {
    VkInstance inst;
    VkPhysicalDevice pd;
    VkDevice dev;
    VkQueue queue;
    VkCommandPool pool;
    VkPhysicalDeviceMemoryProperties mp;
    int rte32;
    uint32_t max_gs, max_groups, max_shared;
    char key[512]; /* the device's name and IDs, its driver's version and the API's */
} vstate;

typedef struct {
    VkShaderModule sm;
    VkDescriptorSetLayout dsl;
    VkPipelineLayout pl;
    VkPipeline pipe;
    uint32_t nbuf;
} vpipe;

static int v_open(void **st, int *hw) {
    vstate *s = calloc(1, sizeof *s);
    if (!s) return FG_NO_BACKEND;
    const char *iext[] = {VK_KHR_PORTABILITY_ENUMERATION_EXTENSION_NAME};
    VkApplicationInfo app = {VK_STRUCTURE_TYPE_APPLICATION_INFO, 0, "fahrgpu", 1, 0, 0, VK_API_VERSION_1_1};
    VkInstanceCreateInfo ici = {VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, 0, VK_INSTANCE_CREATE_ENUMERATE_PORTABILITY_BIT_KHR, &app,
                                0, 0, 1, iext};
    if (vkCreateInstance(&ici, 0, &s->inst) != VK_SUCCESS) {
        ici.flags = 0, ici.enabledExtensionCount = 0;
        if (vkCreateInstance(&ici, 0, &s->inst) != VK_SUCCESS) { free(s); return FG_NO_BACKEND; }
    }
    uint32_t n = 8;
    VkPhysicalDevice pds[8];
    if (vkEnumeratePhysicalDevices(s->inst, &n, pds) < 0 || !n) { vkDestroyInstance(s->inst, 0); free(s); return FG_NO_BACKEND; }
    VkPhysicalDeviceProperties pp;
    s->pd = pds[0];
    for (uint32_t i = 0; i < n; i++) {
        vkGetPhysicalDeviceProperties(pds[i], &pp);
        if (pp.deviceType != VK_PHYSICAL_DEVICE_TYPE_CPU) { s->pd = pds[i]; break; }
    }
    vkGetPhysicalDeviceProperties(s->pd, &pp);
    snprintf(s->key, sizeof s->key, "%s %04x:%04x|driver %u|api %u", pp.deviceName, pp.vendorID, pp.deviceID, pp.driverVersion,
             pp.apiVersion);
    s->max_gs = pp.limits.maxComputeWorkGroupSize[0] < pp.limits.maxComputeWorkGroupInvocations ? pp.limits.maxComputeWorkGroupSize[0]
                                                                                                   : pp.limits.maxComputeWorkGroupInvocations;
    s->max_groups = pp.limits.maxComputeWorkGroupCount[0];
    s->max_shared = pp.limits.maxComputeSharedMemorySize / 4;
    if (pp.apiVersion < VK_API_VERSION_1_1) { vkDestroyInstance(s->inst, 0); free(s); return FG_NO_BACKEND; }
    vkGetPhysicalDeviceMemoryProperties(s->pd, &s->mp);
    uint32_t nq = 16, qf;
    VkQueueFamilyProperties qp[16];
    vkGetPhysicalDeviceQueueFamilyProperties(s->pd, &nq, qp);
    for (qf = 0; qf < nq && !(qp[qf].queueFlags & VK_QUEUE_COMPUTE_BIT); qf++) {}
    if (qf == nq) { vkDestroyInstance(s->inst, 0); free(s); return FG_NO_BACKEND; }
    uint32_t ne = 0;
    vkEnumerateDeviceExtensionProperties(s->pd, 0, &ne, 0);
    VkExtensionProperties *ep = malloc((ne ? ne : 1) * sizeof *ep);
    vkEnumerateDeviceExtensionProperties(s->pd, 0, &ne, ep);
    const char *dext[2];
    uint32_t nd = 0, fc = 0;
    for (uint32_t i = 0; i < ne; i++) {
        if (!strcmp(ep[i].extensionName, "VK_KHR_portability_subset")) dext[nd++] = "VK_KHR_portability_subset";
        if (!strcmp(ep[i].extensionName, VK_KHR_SHADER_FLOAT_CONTROLS_EXTENSION_NAME)) dext[nd++] = VK_KHR_SHADER_FLOAT_CONTROLS_EXTENSION_NAME, fc = 1;
    }
    free(ep);
    if (fc) {
        VkPhysicalDeviceFloatControlsPropertiesKHR fcp = {VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FLOAT_CONTROLS_PROPERTIES_KHR};
        VkPhysicalDeviceProperties2 pp2 = {VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2, &fcp};
        vkGetPhysicalDeviceProperties2(s->pd, &pp2);
        s->rte32 = fcp.shaderRoundingModeRTEFloat32 == VK_TRUE;
    }
    VkPhysicalDeviceFeatures have;
    vkGetPhysicalDeviceFeatures(s->pd, &have);
    if (!have.robustBufferAccess) { vkDestroyInstance(s->inst, 0); free(s); return FG_NO_BACKEND; }
    VkPhysicalDeviceFeatures want = {0};
    want.robustBufferAccess = VK_TRUE;
    float pri = 1;
    VkDeviceQueueCreateInfo qci = {VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO, 0, 0, qf, 1, &pri};
    VkDeviceCreateInfo dci = {VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, 0, 0, 1, &qci, 0, 0, nd, dext, &want};
    if (vkCreateDevice(s->pd, &dci, 0, &s->dev) != VK_SUCCESS) { vkDestroyInstance(s->inst, 0); free(s); return FG_NO_BACKEND; }
    vkGetDeviceQueue(s->dev, qf, 0, &s->queue);
    VkCommandPoolCreateInfo pci = {VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, 0, VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT, qf};
    if (vkCreateCommandPool(s->dev, &pci, 0, &s->pool) != VK_SUCCESS) {
        vkDestroyDevice(s->dev, 0), vkDestroyInstance(s->inst, 0), free(s);
        return FG_NO_BACKEND;
    }
    const char *force = getenv("FAHRGPU_FLOATS");
    *hw = force && !strcmp(force, "hw") ? 1 : force && !strcmp(force, "int") ? 0 : s->rte32;
    *st = s;
    return FG_OK;
}

static void v_close(void *st) {
    vstate *s = st;
    vkDestroyCommandPool(s->dev, s->pool, 0);
    vkDestroyDevice(s->dev, 0);
    vkDestroyInstance(s->inst, 0);
    free(s);
}

static void v_release(void *st, void *p) {
    vstate *s = st;
    vpipe *v = p;
    if (v->pipe) vkDestroyPipeline(s->dev, v->pipe, 0);
    if (v->pl) vkDestroyPipelineLayout(s->dev, v->pl, 0);
    if (v->dsl) vkDestroyDescriptorSetLayout(s->dev, v->dsl, 0);
    if (v->sm) vkDestroyShaderModule(s->dev, v->sm, 0);
    free(v);
}

static int v_compile(void *st, const void *code, size_t len, uint32_t gs, uint32_t nb, void **pipe) {
    vstate *s = st;
    if (len % 4 || len < 20) return FG_REFUSED;
    uint32_t *w = malloc(len);
    if (!w) return FG_DEVICE_ERROR;
    memcpy(w, code, len);
    /* OpCapability RoundingModeRTE, after the five-word header */
    for (size_t i = 5; i + 1 < len / 4; i++)
        if (w[i] == 0x00020011u && w[i + 1] == 4467u && !s->rte32) { free(w); return FG_REFUSED; }
    vpipe *v = calloc(1, sizeof *v);
    if (!v) { free(w); return FG_DEVICE_ERROR; }
    v->nbuf = nb + 1;
    VkShaderModuleCreateInfo smi = {VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, 0, 0, len, w};
    VkResult r = vkCreateShaderModule(s->dev, &smi, 0, &v->sm);
    free(w);
    VkDescriptorSetLayoutBinding *bs = calloc(v->nbuf, sizeof *bs);
    for (uint32_t i = 0; bs && i < v->nbuf; i++)
        bs[i] = (VkDescriptorSetLayoutBinding){i, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT, 0};
    VkDescriptorSetLayoutCreateInfo dli = {VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, 0, 0, v->nbuf, bs};
    if (r == VK_SUCCESS && bs) r = vkCreateDescriptorSetLayout(s->dev, &dli, 0, &v->dsl);
    free(bs);
    VkPipelineLayoutCreateInfo pli = {VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, 0, 0, 1, &v->dsl, 0, 0};
    if (r == VK_SUCCESS) r = vkCreatePipelineLayout(s->dev, &pli, 0, &v->pl);
    VkSpecializationMapEntry me = {0, 0, 4};
    VkSpecializationInfo spi = {1, &me, 4, &gs};
    VkComputePipelineCreateInfo cpi = {VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO, 0, 0,
        {VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, 0, 0, VK_SHADER_STAGE_COMPUTE_BIT, v->sm, "main", &spi}, v->pl, 0, 0};
    if (r == VK_SUCCESS) r = vkCreateComputePipelines(s->dev, 0, 1, &cpi, 0, &v->pipe);
    if (r != VK_SUCCESS) { v_release(st, v); return FG_REFUSED; }
    *pipe = v;
    return FG_OK;
}

static int memtype(vstate *s, uint32_t bits) {
    VkMemoryPropertyFlags want = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
    for (uint32_t i = 0; i < s->mp.memoryTypeCount; i++)
        if ((bits & (1u << i)) && (s->mp.memoryTypes[i].propertyFlags & want) == want) return (int)i;
    return -1;
}

static int v_run(void *st, void *p, uint32_t ngroups, uint32_t gs, uint32_t nb, uint32_t *const *bufs, const uint32_t *lens,
                 const uint32_t *info, uint32_t ninfo, double *gpu_seconds) {
    (void)gs;
    vstate *s = st;
    vpipe *v = p;
    if (ngroups == 0) return FG_OK;
    uint32_t nbuf = nb + 1;
    VkBuffer *buf = calloc(nbuf, sizeof *buf);
    VkDeviceMemory *mem = calloc(nbuf, sizeof *mem);
    uint32_t **map = calloc(nbuf, sizeof *map);
    VkDescriptorBufferInfo *dbi = calloc(nbuf, sizeof *dbi);
    VkWriteDescriptorSet *wr = calloc(nbuf, sizeof *wr);
    VkDescriptorPool dp = 0;
    VkCommandBuffer cb = 0;
    VkFence fence = 0;
    int res = FG_DEVICE_ERROR;
    if (!buf || !mem || !map || !dbi || !wr) goto out;
    for (uint32_t i = 0; i < nbuf; i++) {
        if (i < nb && fg_first(bufs, i) < i) { dbi[i] = dbi[fg_first(bufs, i)]; continue; }
        uint32_t n = i < nb ? lens[i] : ninfo;
        VkBufferCreateInfo bi = {VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, 0, 0, 4 * (VkDeviceSize)(n ? n : 1),
                                 VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, VK_SHARING_MODE_EXCLUSIVE, 0, 0};
        if (vkCreateBuffer(s->dev, &bi, 0, &buf[i]) != VK_SUCCESS) { res = FG_TOO_LARGE; goto out; }
        VkMemoryRequirements mr;
        vkGetBufferMemoryRequirements(s->dev, buf[i], &mr);
        int mt = memtype(s, mr.memoryTypeBits);
        VkMemoryAllocateInfo ai = {VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, 0, mr.size, (uint32_t)mt};
        if (mt < 0 || vkAllocateMemory(s->dev, &ai, 0, &mem[i]) != VK_SUCCESS) { res = FG_TOO_LARGE; goto out; }
        if (vkBindBufferMemory(s->dev, buf[i], mem[i], 0) != VK_SUCCESS) goto out;
        if (vkMapMemory(s->dev, mem[i], 0, VK_WHOLE_SIZE, 0, (void **)&map[i]) != VK_SUCCESS) goto out;
        if (n) memcpy(map[i], i < nb ? bufs[i] : info, 4 * (size_t)n);
        dbi[i] = (VkDescriptorBufferInfo){buf[i], 0, VK_WHOLE_SIZE};
    }
    VkDescriptorPoolSize ps = {VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, nbuf};
    VkDescriptorPoolCreateInfo dpi = {VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, 0, 0, 1, 1, &ps};
    if (vkCreateDescriptorPool(s->dev, &dpi, 0, &dp) != VK_SUCCESS) goto out;
    VkDescriptorSetAllocateInfo dai = {VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO, 0, dp, 1, &v->dsl};
    VkDescriptorSet ds;
    if (vkAllocateDescriptorSets(s->dev, &dai, &ds) != VK_SUCCESS) goto out;
    for (uint32_t i = 0; i < nbuf; i++)
        wr[i] = (VkWriteDescriptorSet){VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, 0, ds, i, 0, 1, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 0,
                                       &dbi[i], 0};
    vkUpdateDescriptorSets(s->dev, nbuf, wr, 0, 0);
    VkCommandBufferAllocateInfo cai = {VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, 0, s->pool, VK_COMMAND_BUFFER_LEVEL_PRIMARY, 1};
    if (vkAllocateCommandBuffers(s->dev, &cai, &cb) != VK_SUCCESS) { cb = 0; goto out; }
    VkFenceCreateInfo fci = {VK_STRUCTURE_TYPE_FENCE_CREATE_INFO, 0, 0};
    if (vkCreateFence(s->dev, &fci, 0, &fence) != VK_SUCCESS) { fence = 0; goto out; }
    VkCommandBufferBeginInfo cbi = {VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO, 0, VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT, 0};
    if (vkBeginCommandBuffer(cb, &cbi) != VK_SUCCESS) goto out;
    vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, v->pipe);
    vkCmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, v->pl, 0, 1, &ds, 0, 0);
    vkCmdDispatch(cb, ngroups, 1, 1);
    VkMemoryBarrier mb = {VK_STRUCTURE_TYPE_MEMORY_BARRIER, 0, VK_ACCESS_SHADER_WRITE_BIT, VK_ACCESS_HOST_READ_BIT};
    vkCmdPipelineBarrier(cb, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_HOST_BIT, 0, 1, &mb, 0, 0, 0, 0);
    if (vkEndCommandBuffer(cb) != VK_SUCCESS) goto out;
    VkSubmitInfo si = {VK_STRUCTURE_TYPE_SUBMIT_INFO, 0, 0, 0, 0, 1, &cb, 0, 0};
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    if (vkQueueSubmit(s->queue, 1, &si, fence) != VK_SUCCESS) goto out;
    if (vkWaitForFences(s->dev, 1, &fence, 1, ~0ull) != VK_SUCCESS) goto out;
    clock_gettime(CLOCK_MONOTONIC, &t1);
    for (uint32_t i = 0; i < nb; i++)
        if (lens[i] && fg_first(bufs, i) == i) memcpy(bufs[i], map[i], 4 * (size_t)lens[i]);
    if (gpu_seconds) *gpu_seconds = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
    res = FG_OK;
out:
    if (fence) vkDestroyFence(s->dev, fence, 0);
    if (cb) vkFreeCommandBuffers(s->dev, s->pool, 1, &cb);
    if (dp) vkDestroyDescriptorPool(s->dev, dp, 0);
    for (uint32_t i = 0; buf && mem && i < nbuf; i++) {
        if (map && map[i]) vkUnmapMemory(s->dev, mem[i]);
        if (buf[i]) vkDestroyBuffer(s->dev, buf[i], 0);
        if (mem[i]) vkFreeMemory(s->dev, mem[i], 0);
    }
    free(buf), free(mem), free(map), free(dbi), free(wr);
    return res;
}

static const char *v_key(void *st) { return ((vstate *)st)->key; }

static void v_limits(void *st, uint32_t *gs, uint32_t *groups, uint32_t *shared) {
    vstate *s = st;
    *gs = s->max_gs, *groups = s->max_groups, *shared = s->max_shared;
}

const fg_ops fg_vulkan_ops = {"vulkan", FG_SPIRV, v_open, v_close, v_compile, v_release, v_run, v_key, v_limits};
