// SPDX-License-Identifier: Apache-2.0
// NativeActivity, Vulkan 1.0. One recording spans every submit and mask
// upload up to present. No application buffer is borrowed across calls.
#define VK_USE_PLATFORM_ANDROID_KHR
#include <vulkan/vulkan.h>
#include <android/asset_manager.h>
#include <stdlib.h>
#include <string.h>
#include "activity.h"
#include "vulkan.h"

#define INFO(type) .sType = VK_STRUCTURE_TYPE_##type
#define OK(call) checked((call), __LINE__)
#define STAGES (VK_SHADER_STAGE_VERTEX_BIT | VK_SHADER_STAGE_FRAGMENT_BIT)
#define GRAPHICS VK_PIPELINE_BIND_POINT_GRAPHICS
#define SAMPLED VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL
#define COLOR VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL
#define TRANSFER VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL
#define COPY_FROM VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL
#define PRESENT VK_IMAGE_LAYOUT_PRESENT_SRC_KHR

enum { STRIDE = 40, BATCH = 512, FRAMES = 2, SLOTS = 9, PAGE_SIZE_BYTES = 65536, PARAMS = 5 };
_Static_assert(BATCH * STRIDE <= PAGE_SIZE_BYTES, "Retained vertices must stay out of large transfer pages");
static const VkImageSubresourceRange color_range = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 1, 0, 1};

static bool checked(VkResult result, int line) {
    if (result != VK_SUCCESS) ERROR("Vulkan error %d at vulkan.c:%d", result, line);
    return result == VK_SUCCESS;
}

struct image {
    VkImage handle;
    VkImageView view;
    VkExtent2D size;
    VkImageLayout layout;
    VkFramebuffer framebuffer;
    bool scratch;
    VkSemaphore ready; // Presentation waits belong to swapchain images, not CPU frames.
    uint64_t presented;
    VkDeviceMemory memory;
    VkDescriptorPool pool;
    VkDescriptorSet set;
    struct image *next;
};

// Persistently mapped pages hold both instance data and tightly packed R8
// rectangles. Reuse the pages and their copy lists only after the frame fence.
struct page {
    struct page *next, *pending;
    VkBuffer buffer;
    VkDeviceMemory memory;
    void *map;
    size_t size, used;
    VkBufferImageCopy *copies;
    uint32_t count, capacity, idle;
};

struct batch {
    struct page *page;
    VkDeviceSize offset;
    uint32_t count;
};

// The two pipelines share their layout and dynamic states. These bindings
// survive a render pass break, but never the start of a new command buffer.
struct bindings {
    VkPipeline pipeline;
    VkDescriptorSet set, photo;
    struct page *vertices;
    VkDeviceSize base;
    VkRect2D clip;
    float params[PARAMS];
    struct batch pending;
};

struct frame {
    VkFence done;
    VkSemaphore available;
    VkCommandBuffer cmd;
    struct page *pages, *large;
    struct batch borrowed[SLOTS];
    struct image *retired;
};

struct backdrop {
    struct image *layers[2];
    uint64_t used;
};

struct renderer {
    ANativeWindow *window;
    AAssetManager *assets;
    VkInstance instance;
    pthread_t loader;
    bool loading;
    uint32_t family;
    VkPhysicalDevice gpu;
    VkPhysicalDeviceMemoryProperties memory;
    VkDevice device;
    VkSurfaceKHR surface;
    VkQueue queue;
    VkSwapchainKHR swapchain;
    VkFormat format;
    VkExtent2D extent;
    uint32_t count, index;
    uint64_t presented;
    bool repairing;
    VkRect2D repair;
    struct image *windows, *atlas, *layers[2], *target;
    struct image *canvas;
    struct backdrop effects[2];
    unsigned next_effect, reuse;
    bool copy_window;
    struct image *photos[PHOTO_SLOTS];
    struct batch retained[SLOTS];
    VkRenderPass load, clear;
    VkDescriptorSetLayout binding;
    VkPipelineLayout layout;
    VkPipeline scene, blur;
    VkSampler sampler;
    VkCommandPool commands;
    struct frame frames[FRAMES];
    unsigned slot;
    VkCommandBuffer cmd;
    struct page **cursor[2], *uploads;
    struct bindings bound;
    VkClearValue background;
    VkRect2D clip;
    float params[PARAMS]; // viewport.xy, transition shift, scroll, first-instance scroll
    int64_t x, bottom, width, height;
    bool initialized, acquired, recreate, suboptimal, drawing, clearing, clipped;
};

// Instance creation needs neither a window nor an Android UI thread.
static void *load(void *opaque) {
    struct renderer *v = opaque;
    const char *extensions[] = {VK_KHR_SURFACE_EXTENSION_NAME, VK_KHR_ANDROID_SURFACE_EXTENSION_NAME};
    // Some Android loaders expose zero devices without application metadata.
    VkApplicationInfo app = {INFO(APPLICATION_INFO), .pApplicationName = "Rattle", .apiVersion = VK_API_VERSION_1_0};
    VkInstanceCreateInfo instance = {INFO(INSTANCE_CREATE_INFO), .pApplicationInfo = &app,
        .enabledExtensionCount = 2, .ppEnabledExtensionNames = extensions};
    if (!OK(vkCreateInstance(&instance, NULL, &v->instance))) v->instance = VK_NULL_HANDLE;
    return NULL;
}

void *rattle_vk_prepare(void) {
    struct renderer *v = calloc(1, sizeof *v);
    if (!v) return NULL;
    v->loading = pthread_create(&v->loader, NULL, load, v) == 0;
    if (!v->loading) load(v);
    return v;
}

static void join(struct renderer *v) {
    if (v->loading) pthread_join(v->loader, NULL);
    v->loading = false;
}

static bool device(struct renderer *v) {
    join(v);
    if (!v->instance) return false;
    VkAndroidSurfaceCreateInfoKHR surface = {INFO(ANDROID_SURFACE_CREATE_INFO_KHR), .window = v->window};
    if (!OK(vkCreateAndroidSurfaceKHR(v->instance, &surface, NULL, &v->surface))) return false;
    if (v->device) {
        VkBool32 supported;
        return OK(vkGetPhysicalDeviceSurfaceSupportKHR(v->gpu, v->family, v->surface, &supported)) && supported;
    }
    uint32_t count;
    if (!OK(vkEnumeratePhysicalDevices(v->instance, &count, NULL))) return false;
    if (!count) {
        ERROR("Vulkan loader reported no physical devices");
        return false;
    }
    VkPhysicalDevice devices[count];
    if (!OK(vkEnumeratePhysicalDevices(v->instance, &count, devices))) return false;
    uint32_t family = 0;
    for (uint32_t i = 0; i < count && !v->gpu; i++) {
        uint32_t n;
        vkGetPhysicalDeviceQueueFamilyProperties(devices[i], &n, NULL);
        VkQueueFamilyProperties queues[n];
        vkGetPhysicalDeviceQueueFamilyProperties(devices[i], &n, queues);
        for (family = 0; family < n; family++) {
            VkBool32 present;
            if ((queues[family].queueFlags & VK_QUEUE_GRAPHICS_BIT) &&
                OK(vkGetPhysicalDeviceSurfaceSupportKHR(devices[i], family, v->surface, &present)) && present) {
                v->gpu = devices[i];
                break;
            }
        }
    }
    if (!v->gpu) return false;
    vkGetPhysicalDeviceMemoryProperties(v->gpu, &v->memory);
    float priority = 1;
    VkDeviceQueueCreateInfo queue = {INFO(DEVICE_QUEUE_CREATE_INFO), .queueFamilyIndex = family,
        .queueCount = 1, .pQueuePriorities = &priority};
    const char *swap = VK_KHR_SWAPCHAIN_EXTENSION_NAME;
    VkDeviceCreateInfo info = {INFO(DEVICE_CREATE_INFO), .queueCreateInfoCount = 1,
        .pQueueCreateInfos = &queue, .enabledExtensionCount = 1, .ppEnabledExtensionNames = &swap};
    if (!OK(vkCreateDevice(v->gpu, &info, NULL, &v->device))) return false;
    v->family = family;
    vkGetDeviceQueue(v->device, family, 0, &v->queue);
    VkCommandPoolCreateInfo pool = {INFO(COMMAND_POOL_CREATE_INFO), .queueFamilyIndex = family,
        .flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT};
    return OK(vkCreateCommandPool(v->device, &pool, NULL, &v->commands));
}

static bool swapchain(struct renderer *v) {
    VkSurfaceCapabilitiesKHR caps;
    uint32_t n;
    if (!OK(vkGetPhysicalDeviceSurfaceCapabilitiesKHR(v->gpu, v->surface, &caps)) ||
        !OK(vkGetPhysicalDeviceSurfaceFormatsKHR(v->gpu, v->surface, &n, NULL)) || !n) return false;
    VkSurfaceFormatKHR formats[n];
    if (!OK(vkGetPhysicalDeviceSurfaceFormatsKHR(v->gpu, v->surface, &n, formats))) return false;
    // Scene colors are already encoded. An sRGB attachment would encode them twice.
    VkFormat previous = v->format;
    v->format = VK_FORMAT_UNDEFINED;
    for (uint32_t i = 0; i < n; i++) {
        VkFormat f = formats[i].format;
        if (formats[i].colorSpace != VK_COLOR_SPACE_SRGB_NONLINEAR_KHR) continue;
        if (f == VK_FORMAT_UNDEFINED) f = VK_FORMAT_R8G8B8A8_UNORM;
        if (f == VK_FORMAT_R8G8B8A8_UNORM || f == VK_FORMAT_B8G8R8A8_UNORM) { v->format = f; break; }
    }
    if (!v->format || (previous && previous != v->format)) return false;
    v->extent = caps.currentExtent;
    if (v->extent.width == UINT32_MAX) {
        v->extent.width = ANativeWindow_getWidth(v->window);
        v->extent.height = ANativeWindow_getHeight(v->window);
    }
    if (!v->extent.width || !v->extent.height) return false;
    n = caps.minImageCount + 1;
    if (caps.maxImageCount && n > caps.maxImageCount) n = caps.maxImageCount;
    // Some window systems expose only COLOR_ATTACHMENT. Use a readable
    // canvas on those surfaces instead of requesting an unsupported usage.
    v->copy_window = caps.supportedUsageFlags & VK_IMAGE_USAGE_TRANSFER_SRC_BIT;
    VkSwapchainCreateInfoKHR info = {INFO(SWAPCHAIN_CREATE_INFO_KHR), .surface = v->surface,
        .minImageCount = n, .imageFormat = v->format, .imageColorSpace = VK_COLOR_SPACE_SRGB_NONLINEAR_KHR,
        .imageExtent = v->extent, .imageArrayLayers = 1,
        .imageUsage = VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT | (v->copy_window ? VK_IMAGE_USAGE_TRANSFER_SRC_BIT : 0),
        .preTransform = caps.supportedTransforms & VK_SURFACE_TRANSFORM_IDENTITY_BIT_KHR
            ? VK_SURFACE_TRANSFORM_IDENTITY_BIT_KHR : caps.currentTransform,
        .compositeAlpha = caps.supportedCompositeAlpha & -caps.supportedCompositeAlpha,
        // Even occluded pixels must survive presentation for buffer-age repair.
        .presentMode = VK_PRESENT_MODE_FIFO_KHR, .clipped = VK_FALSE};
    return OK(vkCreateSwapchainKHR(v->device, &info, NULL, &v->swapchain));
}

static bool pass(struct renderer *v, VkAttachmentLoadOp load, VkRenderPass *out) {
    VkAttachmentDescription color = {.format = v->format, .samples = VK_SAMPLE_COUNT_1_BIT,
        .loadOp = load, .storeOp = VK_ATTACHMENT_STORE_OP_STORE,
        .initialLayout = load == VK_ATTACHMENT_LOAD_OP_CLEAR ? VK_IMAGE_LAYOUT_UNDEFINED : COLOR, .finalLayout = COLOR};
    VkAttachmentReference ref = {0, COLOR};
    VkSubpassDescription subpass = {.pipelineBindPoint = GRAPHICS, .colorAttachmentCount = 1,
        .pColorAttachments = &ref};
    // A clear can discard the old contents, not the acquire wait or a previous
    // layer read. A pass resumed after uploads must also see the earlier store.
    VkSubpassDependency dependency = {.srcSubpass = VK_SUBPASS_EXTERNAL, .dstSubpass = 0,
        .srcStageMask = VK_PIPELINE_STAGE_COLOR_ATTACHMENT_OUTPUT_BIT |
            VK_PIPELINE_STAGE_VERTEX_SHADER_BIT | VK_PIPELINE_STAGE_FRAGMENT_SHADER_BIT,
        .srcAccessMask = VK_ACCESS_COLOR_ATTACHMENT_WRITE_BIT | VK_ACCESS_SHADER_READ_BIT,
        .dstStageMask = VK_PIPELINE_STAGE_COLOR_ATTACHMENT_OUTPUT_BIT,
        .dstAccessMask = VK_ACCESS_COLOR_ATTACHMENT_READ_BIT | VK_ACCESS_COLOR_ATTACHMENT_WRITE_BIT};
    VkRenderPassCreateInfo info = {INFO(RENDER_PASS_CREATE_INFO), .attachmentCount = 1,
        .pAttachments = &color, .subpassCount = 1, .pSubpasses = &subpass,
        .dependencyCount = 1, .pDependencies = &dependency};
    return OK(vkCreateRenderPass(v->device, &info, NULL, out));
}

static bool layout(struct renderer *v) {
    VkSamplerCreateInfo sampler = {INFO(SAMPLER_CREATE_INFO), .minFilter = VK_FILTER_LINEAR,
        .magFilter = VK_FILTER_LINEAR, .addressModeU = VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE,
        .addressModeV = VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE, .addressModeW = VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE};
    if (!OK(vkCreateSampler(v->device, &sampler, NULL, &v->sampler))) return false;
    VkDescriptorSetLayoutBinding sample = {.descriptorType = VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER,
        .descriptorCount = 1, .stageFlags = STAGES, .pImmutableSamplers = &v->sampler};
    VkDescriptorSetLayoutCreateInfo binding = {INFO(DESCRIPTOR_SET_LAYOUT_CREATE_INFO),
        .bindingCount = 1, .pBindings = &sample};
    if (!OK(vkCreateDescriptorSetLayout(v->device, &binding, NULL, &v->binding))) return false;
    VkPushConstantRange push = {STAGES, 0, sizeof v->params};
    VkDescriptorSetLayout sets[] = {v->binding, v->binding}; // atlas, independent photo
    VkPipelineLayoutCreateInfo info = {INFO(PIPELINE_LAYOUT_CREATE_INFO), .setLayoutCount = 2,
        .pSetLayouts = sets, .pushConstantRangeCount = 1, .pPushConstantRanges = &push};
    return OK(vkCreatePipelineLayout(v->device, &info, NULL, &v->layout));
}

static VkShaderModule shader(struct renderer *v, const char *name) {
    AAsset *asset = AAssetManager_open(v->assets, name, AASSET_MODE_BUFFER);
    VkShaderModule module = VK_NULL_HANDLE;
    if (asset) {
        VkShaderModuleCreateInfo info = {INFO(SHADER_MODULE_CREATE_INFO),
            .codeSize = AAsset_getLength64(asset), .pCode = AAsset_getBuffer(asset)};
        if (info.pCode && info.codeSize && !(info.codeSize % 4))
            OK(vkCreateShaderModule(v->device, &info, NULL, &module));
        AAsset_close(asset);
    }
    if (!module) ERROR("Cannot load Vulkan shader %s", name);
    return module;
}

static bool pipeline(struct renderer *v, bool blur) {
    VkPipelineShaderStageCreateInfo stages[] = {
        {INFO(PIPELINE_SHADER_STAGE_CREATE_INFO), .stage = VK_SHADER_STAGE_VERTEX_BIT, .pName = "main",
            .module = shader(v, blur ? "blur_vert.spv" : "scene_vert.spv")},
        {INFO(PIPELINE_SHADER_STAGE_CREATE_INFO), .stage = VK_SHADER_STAGE_FRAGMENT_BIT, .pName = "main",
            .module = shader(v, blur ? "blur_frag.spv" : "scene_frag.spv")},
    };
    VkVertexInputBindingDescription binding = {0, STRIDE, VK_VERTEX_INPUT_RATE_INSTANCE};
    VkVertexInputAttributeDescription attributes[] = {
        {0, 0, VK_FORMAT_R32G32B32A32_SFLOAT, 0}, {1, 0, VK_FORMAT_R16G16B16A16_UINT, 16},
        {2, 0, VK_FORMAT_R8G8B8A8_UNORM, 24}, {3, 0, VK_FORMAT_R8G8B8A8_UNORM, 28},
        {4, 0, VK_FORMAT_R32G32_SFLOAT, 32},
    };
    VkPipelineVertexInputStateCreateInfo input = {INFO(PIPELINE_VERTEX_INPUT_STATE_CREATE_INFO),
        .vertexBindingDescriptionCount = blur ? 0 : 1, .pVertexBindingDescriptions = &binding,
        .vertexAttributeDescriptionCount = blur ? 0 : 5, .pVertexAttributeDescriptions = attributes};
    VkPipelineInputAssemblyStateCreateInfo assembly = {INFO(PIPELINE_INPUT_ASSEMBLY_STATE_CREATE_INFO),
        .topology = VK_PRIMITIVE_TOPOLOGY_TRIANGLE_STRIP};
    VkPipelineRasterizationStateCreateInfo raster = {INFO(PIPELINE_RASTERIZATION_STATE_CREATE_INFO), .lineWidth = 1};
    VkPipelineMultisampleStateCreateInfo samples = {INFO(PIPELINE_MULTISAMPLE_STATE_CREATE_INFO),
        .rasterizationSamples = VK_SAMPLE_COUNT_1_BIT};
    VkPipelineColorBlendAttachmentState color = {.blendEnable = !blur, .colorWriteMask = 15,
        .srcColorBlendFactor = VK_BLEND_FACTOR_ONE, .dstColorBlendFactor = VK_BLEND_FACTOR_ONE_MINUS_SRC_ALPHA,
        .srcAlphaBlendFactor = VK_BLEND_FACTOR_ONE, .dstAlphaBlendFactor = VK_BLEND_FACTOR_ONE_MINUS_SRC_ALPHA};
    VkPipelineColorBlendStateCreateInfo blend = {INFO(PIPELINE_COLOR_BLEND_STATE_CREATE_INFO),
        .attachmentCount = 1, .pAttachments = &color};
    VkPipelineViewportStateCreateInfo viewport = {INFO(PIPELINE_VIEWPORT_STATE_CREATE_INFO),
        .viewportCount = 1, .scissorCount = 1};
    VkDynamicState states[] = {VK_DYNAMIC_STATE_VIEWPORT, VK_DYNAMIC_STATE_SCISSOR};
    VkPipelineDynamicStateCreateInfo dynamic = {INFO(PIPELINE_DYNAMIC_STATE_CREATE_INFO),
        .dynamicStateCount = 2, .pDynamicStates = states};
    VkGraphicsPipelineCreateInfo info = {INFO(GRAPHICS_PIPELINE_CREATE_INFO), .stageCount = 2,
        .pStages = stages, .pVertexInputState = &input, .pInputAssemblyState = &assembly,
        .pViewportState = &viewport, .pRasterizationState = &raster, .pMultisampleState = &samples,
        .pColorBlendState = &blend, .pDynamicState = &dynamic, .layout = v->layout, .renderPass = v->load};
    bool ok = stages[0].module && stages[1].module && OK(vkCreateGraphicsPipelines(v->device,
        VK_NULL_HANDLE, 1, &info, NULL, blur ? &v->blur : &v->scene));
    for (int i = 0; i < 2; i++) vkDestroyShaderModule(v->device, stages[i].module, NULL);
    return ok;
}

static bool allocate(struct renderer *v, VkMemoryRequirements req, VkMemoryPropertyFlags flags, VkDeviceMemory *out) {
    for (uint32_t i = 0; i < v->memory.memoryTypeCount; i++) {
        if (!(req.memoryTypeBits & (1u << i)) || (v->memory.memoryTypes[i].propertyFlags & flags) != flags) continue;
        VkMemoryAllocateInfo info = {INFO(MEMORY_ALLOCATE_INFO), .allocationSize = req.size, .memoryTypeIndex = i};
        return OK(vkAllocateMemory(v->device, &info, NULL, out));
    }
    return false;
}

static bool view(struct renderer *v, struct image *im, VkFormat format, bool target) {
    VkImageViewCreateInfo info = {INFO(IMAGE_VIEW_CREATE_INFO), .image = im->handle,
        .viewType = VK_IMAGE_VIEW_TYPE_2D, .format = format, .subresourceRange = color_range};
    if (!OK(vkCreateImageView(v->device, &info, NULL, &im->view))) return false;
    if (!target) return true;
    VkFramebufferCreateInfo fb = {INFO(FRAMEBUFFER_CREATE_INFO), .renderPass = v->load, .attachmentCount = 1,
        .pAttachments = &im->view, .width = im->size.width, .height = im->size.height, .layers = 1};
    return OK(vkCreateFramebuffer(v->device, &fb, NULL, &im->framebuffer));
}

static bool buffers(struct renderer *v) {
    uint32_t n;
    if (!OK(vkGetSwapchainImagesKHR(v->device, v->swapchain, &n, NULL)) || !n) return false;
    VkImage images[n];
    if (!OK(vkGetSwapchainImagesKHR(v->device, v->swapchain, &n, images))) return false;
    v->windows = calloc(n, sizeof *v->windows);
    if (!v->windows) return false;
    v->count = n;
    VkSemaphoreCreateInfo sem = {INFO(SEMAPHORE_CREATE_INFO)};
    for (uint32_t i = 0; i < n; i++) {
        struct image *im = &v->windows[i];
        im->handle = images[i];
        im->size = v->extent;
        if (!view(v, im, v->format, true) || !OK(vkCreateSemaphore(v->device, &sem, NULL, &im->ready))) return false;
    }
    if (v->frames[0].done) return true;
    VkFenceCreateInfo fence = {INFO(FENCE_CREATE_INFO), .flags = VK_FENCE_CREATE_SIGNALED_BIT};
    VkCommandBufferAllocateInfo cmd = {INFO(COMMAND_BUFFER_ALLOCATE_INFO), .commandPool = v->commands,
        .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY, .commandBufferCount = 1};
    for (unsigned i = 0; i < FRAMES; i++) {
        struct frame *f = &v->frames[i];
        if (!OK(vkCreateSemaphore(v->device, &sem, NULL, &f->available)) ||
            !OK(vkCreateFence(v->device, &fence, NULL, &f->done)) ||
            !OK(vkAllocateCommandBuffers(v->device, &cmd, &f->cmd))) return false;
    }
    return true;
}

enum usage { LAYER, MASK, PHOTO, BACKDROP };

static bool texture(struct renderer *v, struct image **out, VkExtent2D size, enum usage use) {
    struct image *im = *out = calloc(1, sizeof *im);
    if (!im) return false;
    im->size = size;
    bool target = use == LAYER || use == BACKDROP;
    im->scratch = use == BACKDROP;
    VkImageCreateInfo info = {INFO(IMAGE_CREATE_INFO), .imageType = VK_IMAGE_TYPE_2D,
        .format = use == MASK ? VK_FORMAT_R8_UNORM : use == PHOTO ? VK_FORMAT_R8G8B8A8_UNORM : v->format,
        .extent = {size.width, size.height, 1},
        .mipLevels = 1, .arrayLayers = 1, .samples = VK_SAMPLE_COUNT_1_BIT, .tiling = VK_IMAGE_TILING_OPTIMAL,
        .usage = VK_IMAGE_USAGE_SAMPLED_BIT | (target ? VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT : 0) |
                 (use == LAYER ? VK_IMAGE_USAGE_TRANSFER_SRC_BIT : VK_IMAGE_USAGE_TRANSFER_DST_BIT)};
    if (!OK(vkCreateImage(v->device, &info, NULL, &im->handle))) return false;
    VkMemoryRequirements req;
    vkGetImageMemoryRequirements(v->device, im->handle, &req);
    if (!allocate(v, req, VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT, &im->memory) ||
        !OK(vkBindImageMemory(v->device, im->handle, im->memory, 0)) || !view(v, im, info.format, target)) return false;
    // A descriptor, like the image, stays immutable until its last frame retires.
    VkDescriptorPoolSize one = {VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER, 1};
    VkDescriptorPoolCreateInfo pool = {INFO(DESCRIPTOR_POOL_CREATE_INFO), .maxSets = 1,
        .poolSizeCount = 1, .pPoolSizes = &one};
    if (!OK(vkCreateDescriptorPool(v->device, &pool, NULL, &im->pool))) return false;
    VkDescriptorSetAllocateInfo set = {INFO(DESCRIPTOR_SET_ALLOCATE_INFO), .descriptorPool = im->pool,
        .descriptorSetCount = 1, .pSetLayouts = &v->binding};
    if (!OK(vkAllocateDescriptorSets(v->device, &set, &im->set))) return false;
    VkDescriptorImageInfo source = {.imageView = im->view, .imageLayout = SAMPLED};
    VkWriteDescriptorSet write = {INFO(WRITE_DESCRIPTOR_SET), .dstSet = im->set, .descriptorCount = 1,
        .descriptorType = one.type, .pImageInfo = &source};
    vkUpdateDescriptorSets(v->device, 1, &write, 0, NULL);
    return true;
}

static void retire(struct renderer *v, struct image **slot) {
    struct frame *f = &v->frames[v->slot];
    if (!*slot) return;
    (*slot)->next = f->retired;
    f->retired = *slot;
    *slot = NULL;
}

static void collect(VkDevice device, struct frame *f) {
    while (f->retired) {
        struct image *im = f->retired;
        f->retired = im->next;
        vkDestroyDescriptorPool(device, im->pool, NULL);
        vkDestroyFramebuffer(device, im->framebuffer, NULL);
        vkDestroyImageView(device, im->view, NULL);
        vkDestroyImage(device, im->handle, NULL);
        vkFreeMemory(device, im->memory, NULL);
        free(im);
    }
}

static void free_page(VkDevice device, struct page **slot) {
    struct page *p = *slot;
    *slot = p->next;
    vkDestroyBuffer(device, p->buffer, NULL);
    vkFreeMemory(device, p->memory, NULL);
    free(p->copies);
    free(p);
}

static void release_windows(struct renderer *v) {
    for (uint32_t i = 0; i < v->count; i++) {
        struct image *im = &v->windows[i];
        vkDestroySemaphore(v->device, im->ready, NULL);
        vkDestroyFramebuffer(v->device, im->framebuffer, NULL);
        vkDestroyImageView(v->device, im->view, NULL);
    }
    free(v->windows);
    v->windows = NULL;
    v->count = 0;
    vkDestroySwapchainKHR(v->device, v->swapchain, NULL);
    v->swapchain = VK_NULL_HANDLE;
}

static void drop_pair(struct renderer *v, struct image **pair) {
    retire(v, &pair[0]);
    retire(v, &pair[1]);
}

static void drop_backdrop(struct renderer *v) {
    retire(v, &v->canvas);
    for (unsigned i = 0; i < 2; ++i) drop_pair(v, v->effects[i].layers);
}

int32_t rattle_vk_detach(void *ctx) {
    struct renderer *v = ctx;
    if (!v || v->cmd || v->acquired || !OK(vkDeviceWaitIdle(v->device))) return 0;
    drop_backdrop(v);
    for (unsigned i = 0; i < FRAMES; i++) {
        struct frame *f = &v->frames[i];
        collect(v->device, f);
        while (f->large) free_page(v->device, &f->large);
    }
    release_windows(v);
    vkDestroySurfaceKHR(v->instance, v->surface, NULL);
    v->surface = VK_NULL_HANDLE;
    v->window = NULL;
    return 1;
}

void rattle_vk_close(void *ctx) {
    struct renderer *v = ctx;
    if (!v) return;
    join(v);
    VkDevice d = v->device;
    if (d) {
        vkDeviceWaitIdle(d);
        vkDestroyCommandPool(d, v->commands, NULL);
        drop_backdrop(v);
        retire(v, &v->atlas);
        for (unsigned i = 0; i < PHOTO_SLOTS; i++) retire(v, &v->photos[i]);
        retire(v, &v->layers[0]);
        retire(v, &v->layers[1]);
        for (unsigned i = 0; i < FRAMES; i++) {
            struct frame *f = &v->frames[i];
            collect(d, f);
            while (f->pages) free_page(d, &f->pages);
            while (f->large) free_page(d, &f->large);
            vkDestroyFence(d, f->done, NULL);
            vkDestroySemaphore(d, f->available, NULL);
        }
        release_windows(v);
        vkDestroyPipeline(d, v->scene, NULL);
        vkDestroyPipeline(d, v->blur, NULL);
        vkDestroyPipelineLayout(d, v->layout, NULL);
        vkDestroyDescriptorSetLayout(d, v->binding, NULL);
        vkDestroySampler(d, v->sampler, NULL);
        vkDestroyRenderPass(d, v->load, NULL);
        vkDestroyRenderPass(d, v->clear, NULL);
        vkDestroyDevice(d, NULL);
    }
    if (v->instance) {
        vkDestroySurfaceKHR(v->instance, v->surface, NULL);
        vkDestroyInstance(v->instance, NULL);
    }
    free(v);
}

int32_t rattle_vk_open(void *ctx, struct host *h) {
    struct renderer *v = ctx;
    if (!v || !h || !h->window) return 0;
    v->window = h->window;
    v->assets = h->app->activity->assetManager;
    return device(v) && swapchain(v) &&
        (v->scene || (pass(v, VK_ATTACHMENT_LOAD_OP_LOAD, &v->load) &&
        pass(v, VK_ATTACHMENT_LOAD_OP_CLEAR, &v->clear) && layout(v) && pipeline(v, false))) && buffers(v);
}

static bool begin(struct renderer *v) {
    if (v->cmd) return true;
    struct frame *f = &v->frames[v->slot];
    if (!OK(vkWaitForFences(v->device, 1, &f->done, VK_TRUE, UINT64_MAX))) return false;
    collect(v->device, f);
    // A later frame may still be reading this immutable vertex range. Only
    // reuse its tail until the retained draw is replaced in command order.
    struct frame *other = &v->frames[1 - v->slot];
    memset(f->borrowed, 0, sizeof f->borrowed);
    for (struct page *p = f->pages; p; p = p->next) p->used = 0;
    // A slot can be captured and replaced within one submission. Protect
    // both the current version and the range still borrowed by the other frame.
    for (unsigned i = 0; i < SLOTS; ++i) {
        struct batch ranges[] = {v->retained[i], other->borrowed[i]};
        for (unsigned j = 0; j < 2; ++j) {
            struct page *p = ranges[j].page;
            size_t end = ranges[j].offset + STRIDE * ranges[j].count;
            if (p && p->used < end) p->used = end;
        }
    }
    // A burst of uploads must not set a permanent staging high-water mark.
    // The first page stays hot; retained and borrowed ranges above stay pinned.
    if (f->pages) {
        for (struct page **slot = &f->pages->next; *slot;) {
            struct page *p = *slot;
            if (!p->used && ++p->idle > 4) free_page(v->device, slot);
            else slot = &p->next;
        }
    }
    // Large transfers cannot contain retained vertices. Keep them available
    // for the next use of this frame slot, then drop idle staging allocations.
    for (struct page **slot = &f->large; *slot;) {
        struct page *p = *slot;
        if (!p->used) free_page(v->device, slot);
        else {
            p->used = 0;
            slot = &p->next;
        }
    }
    v->cursor[0] = &f->pages;
    v->cursor[1] = &f->large;
    v->bound = (struct bindings){0};
    VkCommandBufferBeginInfo info = {INFO(COMMAND_BUFFER_BEGIN_INFO), .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT};
    if (!OK(vkBeginCommandBuffer(f->cmd, &info))) return false;
    v->cmd = f->cmd;
    return true;
}

static struct page *reserve(struct renderer *v, size_t bytes, bool mask, VkDeviceSize *offset) {
    // Keep neighboring glyphs in one buffer even after a wide mask spills
    // out of the stream. A photo already occupies its own copy command.
    struct page *bulk = *v->cursor[1];
    bool large = bytes > PAGE_SIZE_BYTES || (mask && bulk && bulk->used && bulk->size - bulk->used >= bytes);
    struct page **slot = v->cursor[large];
    while (*slot && (*slot)->size - (*slot)->used < bytes) slot = &(*slot)->next;
    struct page *p = *slot;
    if (!p) {
        p = *slot = calloc(1, sizeof *p);
        if (!p) return NULL;
        size_t minimum = large && mask ? 4 * PAGE_SIZE_BYTES : PAGE_SIZE_BYTES;
        p->size = bytes < minimum ? minimum : bytes;
        VkBufferCreateInfo info = {INFO(BUFFER_CREATE_INFO), .size = p->size,
            .usage = VK_BUFFER_USAGE_VERTEX_BUFFER_BIT | VK_BUFFER_USAGE_TRANSFER_SRC_BIT};
        if (!OK(vkCreateBuffer(v->device, &info, NULL, &p->buffer))) goto failed;
        VkMemoryRequirements req;
        vkGetBufferMemoryRequirements(v->device, p->buffer, &req);
        if (!allocate(v, req, VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT, &p->memory) ||
            !OK(vkBindBufferMemory(v->device, p->buffer, p->memory, 0)) ||
            !OK(vkMapMemory(v->device, p->memory, 0, VK_WHOLE_SIZE, 0, &p->map))) goto failed;
    }
    v->cursor[large] = slot;
    *offset = p->used;
    p->used += bytes;
    p->idle = 0;
    return p;
failed:
    free_page(v->device, slot);
    return NULL;
}

static VkPipelineStageFlags access_stage(VkImageLayout layout, VkAccessFlags *access) {
    switch (layout) {
    case COPY_FROM:
        *access = VK_ACCESS_TRANSFER_READ_BIT;
        return VK_PIPELINE_STAGE_TRANSFER_BIT;
    case TRANSFER:
        *access = VK_ACCESS_TRANSFER_WRITE_BIT;
        return VK_PIPELINE_STAGE_TRANSFER_BIT;
    case COLOR:
        *access = VK_ACCESS_COLOR_ATTACHMENT_READ_BIT | VK_ACCESS_COLOR_ATTACHMENT_WRITE_BIT;
        return VK_PIPELINE_STAGE_COLOR_ATTACHMENT_OUTPUT_BIT;
    case SAMPLED:
        *access = VK_ACCESS_SHADER_READ_BIT;
        return VK_PIPELINE_STAGE_VERTEX_SHADER_BIT | VK_PIPELINE_STAGE_FRAGMENT_SHADER_BIT;
    default:
        *access = 0;
        return layout == PRESENT ? VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT : VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT;
    }
}

static void barrier(struct renderer *v, struct image *im, VkImageLayout next) {
    VkImageMemoryBarrier b = {INFO(IMAGE_MEMORY_BARRIER), .oldLayout = im->layout, .newLayout = next,
        .srcQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED, .dstQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED,
        .image = im->handle, .subresourceRange = color_range};
    VkPipelineStageFlags src = access_stage(im->layout, &b.srcAccessMask);
    VkPipelineStageFlags dst = access_stage(next, &b.dstAccessMask);
    // Chain the swapchain's first layout transition to the acquire wait.
    if (im->ready && (im->layout == VK_IMAGE_LAYOUT_UNDEFINED || im->layout == PRESENT))
        src = VK_PIPELINE_STAGE_COLOR_ATTACHMENT_OUTPUT_BIT;
    vkCmdPipelineBarrier(v->cmd, src, dst, 0, 0, NULL, 0, NULL, 1, &b);
    im->layout = next;
}

static void start_pass(struct renderer *v) {
    if (v->drawing) return;
    struct image *im = v->target;
    if (!v->clearing && im->layout != COLOR) barrier(v, im, COLOR);
    im->layout = COLOR;
    VkRenderPassBeginInfo info = {INFO(RENDER_PASS_BEGIN_INFO), .renderPass = v->clearing ? v->clear : v->load,
        .framebuffer = im->framebuffer, .renderArea.extent = im->size, .clearValueCount = 1, .pClearValues = &v->background};
    if (v->repairing || im->scratch) info.renderArea = v->clip;
    vkCmdBeginRenderPass(v->cmd, &info, VK_SUBPASS_CONTENTS_INLINE);
    v->clearing = false;
    v->drawing = true;
}

static void flush_draw(struct renderer *v) {
    struct batch *b = &v->bound.pending;
    if (!b->count) return;
    uint32_t first = b->page ? (b->offset - v->bound.base) / STRIDE : 0;
    vkCmdDraw(v->cmd, b->page ? 4 : 3, b->count, 0, first);
    b->count = 0;
}

static void end_pass(struct renderer *v) {
    if (!v->drawing) return;
    flush_draw(v);
    vkCmdEndRenderPass(v->cmd);
    v->drawing = false;
}

static void finish_target(struct renderer *v) {
    if (v->clearing) start_pass(v);
    end_pass(v);
}

int32_t rattle_vk_upload(void *ctx, int32_t x, int32_t y, int32_t w, int32_t h,
                         const uint8_t *alpha, int32_t stride) {
    struct renderer *v = ctx;
    if (!v || !alpha || x < 0 || y < 0 || w <= 0 || h <= 0 || stride < w) return 0;
    VkExtent2D limit = v->atlas ? v->atlas->size : (VkExtent2D){2048, 2048};
    if ((uint32_t)x + w > limit.width || (uint32_t)y + h > limit.height || !begin(v)) return 0;
    VkDeviceSize offset;
    struct page *p = reserve(v, (w * h + 3) & ~3, true, &offset);
    if (!p) return 0;
    uint8_t *dst = (uint8_t *)p->map + offset;
    if (p->count == p->capacity) {
        uint32_t cap = p->capacity ? 2 * p->capacity : 16;
        void *copies = realloc(p->copies, cap * sizeof *p->copies);
        if (!copies) return 0;
        p->copies = copies;
        p->capacity = cap;
    }
    if (stride == w) memcpy(dst, alpha, w * h);
    else for (int i = 0; i < h; i++) memcpy(dst + i * w, alpha + (size_t)i * stride, w);
    if (!p->count) {
        p->pending = v->uploads;
        v->uploads = p;
    }
    p->copies[p->count++] = (VkBufferImageCopy){.bufferOffset = offset,
        .imageSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 0, 1}, .imageOffset = {x, y, 0}, .imageExtent = {w, h, 1}};
    return 1;
}

// The recorder's skyline makes regions disjoint until the next submit.
// Flush at that boundary, not just at present: the same pixels can be reused
// immediately after the draw consuming the previous generation.
static bool uploads(struct renderer *v) {
    if (!v->uploads) return true;
    if (!v->atlas) return false;
    end_pass(v);
    barrier(v, v->atlas, TRANSFER);
    for (struct page *p = v->uploads; p; p = p->pending) {
        vkCmdCopyBufferToImage(v->cmd, p->buffer, v->atlas->handle, TRANSFER, p->count, p->copies);
        p->count = 0;
    }
    v->uploads = NULL;
    return true;
}

int32_t rattle_vk_photo(void *ctx, unsigned index, unsigned w, unsigned h, const void *pixels) {
    struct renderer *v = ctx;
    if (index >= PHOTO_SLOTS || !w || !h || w > 512 || h > 512 || !begin(v)) return 0;
    struct image **slot = &v->photos[index];
    // The sampled -> transfer barrier orders prior reads on this queue,
    // including previous frames. Only a size change needs a new descriptor.
    if (!*slot || (*slot)->size.width != w || (*slot)->size.height != h) {
        retire(v, slot);
        if (!texture(v, slot, (VkExtent2D){w, h}, PHOTO)) {
            retire(v, slot);
            return 0;
        }
    }
    VkDeviceSize offset;
    struct page *p = reserve(v, 4 * w * h, false, &offset);
    if (!p) {
        retire(v, slot);
        return 0;
    }
    memcpy((uint8_t *)p->map + offset, pixels, 4 * w * h);
    VkBufferImageCopy copy = {.bufferOffset = offset,
        .imageSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 0, 1}, .imageExtent = {w, h, 1}};
    end_pass(v);
    barrier(v, *slot, TRANSFER);
    vkCmdCopyBufferToImage(v->cmd, p->buffer, (*slot)->handle, TRANSFER, 1, &copy);
    barrier(v, *slot, SAMPLED);
    return 1;
}

void rattle_vk_release_photo(void *ctx, unsigned index) {
    struct renderer *v = ctx;
    retire(v, &v->photos[index]);
}

static bool acquire(struct renderer *v) {
    if (v->acquired) return true;
    VkResult result = vkAcquireNextImageKHR(v->device, v->swapchain, UINT64_MAX,
        v->frames[v->slot].available, VK_NULL_HANDLE, &v->index);
    if (result == VK_ERROR_OUT_OF_DATE_KHR || result == VK_ERROR_SURFACE_LOST_KHR) {
        v->recreate = true;
        return false;
    }
    v->suboptimal = result == VK_SUBOPTIMAL_KHR;
    if (!v->suboptimal && !OK(result)) return false;
    v->acquired = true;
    return true;
}

// The compositor can recycle images in any order. Measure from this
// particular image's last successful presentation, not the CPU frame slot.
uint32_t rattle_vk_age(void *ctx) {
    struct renderer *v = ctx;
    if (v->recreate || !begin(v) || !acquire(v)) return 0;
    // On surfaces without transfer-src support the scene lives in a single
    // persistent canvas. Only the final copy uses the acquired image.
    if (!v->copy_window) return v->canvas && v->canvas->layout == SAMPLED;
    uint64_t last = v->windows[v->index].presented;
    uint64_t age = v->presented + 1 - last;
    return last && age <= UINT32_MAX ? (uint32_t)age : 0;
}

static int32_t clamp_edge(int64_t value, uint32_t limit) {
    return value < 0 ? 0 : value > limit ? limit : value;
}

static VkRect2D scissor(struct renderer *v) {
    VkExtent2D size = v->target->size;
    if (!v->clipped) return v->repairing ? v->repair : (VkRect2D){.extent = size};
    int64_t end = size.height - v->bottom;
    int32_t x = clamp_edge(v->x, size.width), y = clamp_edge(end - v->height, size.height);
    return (VkRect2D){{x, y}, {clamp_edge(v->x + v->width, size.width) - x, clamp_edge(end, size.height) - y}};
}

static bool target(struct renderer *v, uint32_t layer, uint32_t w, uint32_t h, int32_t x, int32_t bottom) {
    if (!w || !h) return false;
    finish_target(v);
    if (!layer) {
        if (!acquire(v)) return false;
        if (!v->copy_window && !v->canvas && !texture(v, &v->canvas, v->extent, LAYER)) return false;
        v->target = v->canvas ? v->canvas : &v->windows[v->index];
    } else {
        if (layer != 3) {
            w = w < 4 ? 1 : w / 4;
            h = h < 4 ? 1 : h / 4;
        }
        struct image *first = v->layers[0];
        if (!first || first->size.width != w || first->size.height != h) {
            if (layer == 2) return false;
            for (int i = 0; i < 2; i++) {
                retire(v, &v->layers[i]);
                if (layer == 3 && i == 1) break;
                if (!texture(v, &v->layers[i], (VkExtent2D){w, h}, LAYER)) return false;
            }
        }
        v->target = v->layers[layer == 2];
    }
    // The protocol's insets and scissor Y are measured from the bottom, as
    // in GL. The Vulkan vertex shader maps scene coordinates from the top.
    VkViewport viewport = {x, (float)v->target->size.height - bottom - h, w, h, 0, 1};
    vkCmdSetViewport(v->cmd, 0, 1, &viewport);
    v->clip = scissor(v);
    return true;
}

static bool visible(struct renderer *v) {
    return v->clip.extent.width && v->clip.extent.height;
}

static void clear(struct renderer *v) {
    // A partial pass must LOAD the acquired image. The normal clear pass
    // starts in UNDEFINED and would discard the pixels outside renderArea.
    if (!v->repairing && !v->clipped && !v->drawing) {
        v->clearing = true; // Fold into the render pass, even across intervening uploads.
        return;
    }
    VkClearAttachment color = {.aspectMask = VK_IMAGE_ASPECT_COLOR_BIT, .clearValue = v->background};
    if (!visible(v)) return;
    VkClearRect area = {.rect = v->clip, .layerCount = 1};
    start_pass(v);
    flush_draw(v);
    vkCmdClearAttachments(v->cmd, 1, &color, 1, &area);
}

static bool draw(struct renderer *v, struct image *source, struct image *photo, VkPipeline pipeline,
                 const float *params, struct batch batch) {
    if (!v->target || !source || source == v->target) return false;
    if (!visible(v)) return true;
    struct bindings *state = &v->bound;
    struct batch *prev = &state->pending;
    // Vulkan requires both statically used descriptors to be valid, even
    // for a draw that has no photos. Reuse the atlas as its unused sampler.
    VkDescriptorSet second = photo ? photo->set : source->set;
    bool new_clip = memcmp(&state->clip, &v->clip, sizeof v->clip) != 0;
    bool new_params = !state->pipeline || memcmp(state->params, params, sizeof state->params) != 0;
    // Adjacent scrolling groups may merge; a page with a stationary
    // background must still start at instance zero.
    if (prev->count && batch.page && prev->page == batch.page &&
        prev->offset + STRIDE * prev->count == batch.offset && params[3] == params[4] &&
        state->pipeline == pipeline && state->set == source->set && state->photo == second && !new_clip && !new_params) {
        prev->count += batch.count;
        return true;
    }
    flush_draw(v);
    if (source->layout != SAMPLED) {
        end_pass(v);
        barrier(v, source, SAMPLED);
    }
    start_pass(v);
    if (new_clip) {
        vkCmdSetScissor(v->cmd, 0, 1, &v->clip);
        state->clip = v->clip;
    }
    if (state->pipeline != pipeline) {
        vkCmdBindPipeline(v->cmd, GRAPHICS, pipeline);
        state->pipeline = pipeline;
    }
    bool atlas_changed = state->set != source->set;
    bool photo_changed = pipeline == v->scene && state->photo != second;
    if (atlas_changed || photo_changed) {
        VkDescriptorSet sets[] = {source->set, second};
        vkCmdBindDescriptorSets(v->cmd, GRAPHICS, v->layout, !atlas_changed, atlas_changed + photo_changed,
                                sets + !atlas_changed, 0, NULL);
        state->set = source->set;
        if (photo_changed) state->photo = second;
    }
    if (new_params) {
        vkCmdPushConstants(v->cmd, v->layout, STAGES, 0, sizeof state->params, params);
        memcpy(state->params, params, sizeof state->params);
    }
    // Reuse the page binding across intervening texture and pipeline
    // changes. Only a stationary first instance needs firstInstance = 0.
    if (batch.page && (state->vertices != batch.page || batch.offset < state->base ||
        (batch.offset - state->base) % STRIDE || (params[3] != params[4] && batch.offset != state->base))) {
        vkCmdBindVertexBuffers(v->cmd, 0, 1, &batch.page->buffer, &batch.offset);
        state->vertices = batch.page;
        state->base = batch.offset;
    }
    *prev = batch;
    return true;
}

// The first ten words are the final rounded instance. The remaining words
// describe the scene viewport, scratch extent and two bottom-origin blit boxes.
static bool backdrop(struct renderer *v, struct image **layers, const uint32_t *p) {
    struct image *scene = v->target;
    VkRect2D clip = v->clip;
    VkExtent2D size = {p[14], p[15]};
    if (!scene || p[16] >= p[18] || p[17] >= p[19] || !size.width || !size.height ||
        p[20] || p[21] || p[22] != size.width || p[23] != size.height) return false;
    if (p[18] > scene->size.width || p[19] > scene->size.height) {
        v->recreate = true; // Surface changed between layout and acquisition.
        return false;
    }
    if (!v->blur && !pipeline(v, true)) return false;
    // Match geometry::blur_scale. Do not blit a wide kernel straight to
    // quarter size: that would miss entire rows and columns of the source.
    float radius;
    memcpy(&radius, p + 9, sizeof radius);
    unsigned factor = radius < 4.f ? 1 : radius < 24.f ? 2 : radius < 48.f ? 4 : 8;
    unsigned scale = factor > 2 ? factor / 2 : 1;
    VkExtent2D capture = {size.width * scale, size.height * scale};
    for (unsigned i = 0; i < 2; ++i) {
        VkExtent2D need = i ? size : capture;
        struct image *im = layers[i];
        if (im && im->size.width == need.width && im->size.height == need.height) continue;
        retire(v, &layers[i]);
        if (!texture(v, &layers[i], need, BACKDROP)) return false;
    }
    finish_target(v);
    barrier(v, scene, COPY_FROM);
    barrier(v, layers[0], TRANSFER);
    VkImageBlit region = {
        .srcSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 0, 1},
        .srcOffsets = {{p[16], scene->size.height - p[19], 0}, {p[18], scene->size.height - p[17], 1}},
        .dstSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 0, 1},
        .dstOffsets = {{0, 0, 0}, {capture.width, capture.height, 1}},
    };
    vkCmdBlitImage(v->cmd, scene->handle, COPY_FROM, layers[0]->handle, TRANSFER, 1, &region, VK_FILTER_LINEAR);
    VkViewport viewport = {0, 0, size.width, size.height, 0, 1};
    vkCmdSetViewport(v->cmd, 0, 1, &viewport);
    v->clip = (VkRect2D){.extent = size};
    for (int i = 0; i < 2; i++) {
        float step[PARAMS] = {0, 0, radius / factor};
        step[i] = 1.f / (i ? size.height : size.width);
        v->target = layers[1-i];
        v->clearing = true;
        if (!draw(v, layers[i], NULL, v->blur, step, (struct batch){.count = 1})) return false;
        finish_target(v);
    }
    v->target = scene;
    v->clip = clip;
    viewport = (VkViewport){p[10], (float)scene->size.height - p[11] - p[13], p[12], p[13], 0, 1};
    vkCmdSetViewport(v->cmd, 0, 1, &viewport);
    return true;
}

static bool command(struct renderer *v, uint32_t op, uint32_t object, const uint32_t *p, uint32_t bytes) {
    switch (op) {
    case 0: {
        if (bytes != 4 || v->initialized) return false;
        uint32_t bg = p[0];
        v->background.color = (VkClearColorValue){{((bg >> 16) & 255) / 255.f,
            ((bg >> 8) & 255) / 255.f, (bg & 255) / 255.f, 1}};
        v->initialized = true;
        return true;
    }
    case 11: {
        if (bytes != 8 || object >= SLOTS) return false;
        struct batch *b = &v->retained[object];
        if (!b->page || b->count != p[0]) return false;
        memcpy(&v->params[3], p + 1, sizeof(float));
        if (object) v->params[4] = v->params[3];
        struct frame *f = &v->frames[v->slot];
        if (!f->borrowed[object].page) f->borrowed[object] = *b;
        bool ok = draw(v, v->atlas, NULL, v->scene, v->params, *b);
        v->params[3] = v->params[4] = 0;
        return ok;
    }
    case 9: case 10: case 12: case 13: {
        struct image *source = v->atlas;
        if (op == 13) {
            if (bytes != 24 * 4 || !v->target || !v->params[0]) return false;
            unsigned index = v->next_effect++;
            if (!visible(v)) return true;
            struct backdrop *effect = &v->effects[index % 2];
            if (index >= v->reuse && !backdrop(v, effect->layers, p)) return false;
            effect->used = v->presented;
            source = effect->layers[0];
            bytes = STRIDE;
        }
        if (!bytes || bytes > BATCH * STRIDE || bytes % STRIDE || !v->params[0]) return false;
        if (op == 10 && object >= SLOTS) return false;
        if (op == 12 && (!object || object > PHOTO_SLOTS)) return false;
        struct image *photo = op == 12 ? v->photos[object-1] : NULL;
        if (op == 12 && !photo) return false;
        // A clipped capture is still needed for future retained draws.
        if (op != 10 && !visible(v)) return v->target && source;
        struct batch b = {.count = bytes / STRIDE};
        b.page = reserve(v, bytes, false, &b.offset);
        if (!b.page) return false;
        memcpy((uint8_t *)b.page->map + b.offset, p, bytes);
        if (op == 10) v->retained[object] = b;
        return draw(v, source, photo, v->scene, v->params, b);
    }
    case 2:
        if (bytes != 20 || !p[1] || !p[2]) return false;
        v->params[0] = p[1];
        v->params[1] = p[2];
        memcpy(&v->params[2], p + 4, sizeof(float));
        return true;
    case 3: {
        if (bytes != 8 || p[1] > 2 || !v->layers[p[1] == 1]) return false;
        if (!v->blur && !pipeline(v, true)) return false;
        struct image *source = v->layers[p[1] == 1];
        float step[PARAMS] = {0};
        if (p[1] != 2) step[p[1]] = 1.f / (p[1] ? source->size.height : source->size.width);
        return draw(v, source, NULL, v->blur, step, (struct batch){.count = 1});
    }
    case 4:
        if (bytes != 8 || !p[0] || !p[1] || p[0] > 2048 || p[1] > 2048) return false;
        // Uploads predating the initial allocation had no atlas to check against.
        for (struct page *page = v->uploads; page; page = page->pending) {
            for (uint32_t i = 0; i < page->count; i++) {
                VkBufferImageCopy *r = &page->copies[i];
                if (r->imageOffset.x + r->imageExtent.width > p[0] ||
                    r->imageOffset.y + r->imageExtent.height > p[1]) return false;
            }
        }
        retire(v, &v->atlas);
        return texture(v, &v->atlas, (VkExtent2D){p[0], p[1]}, MASK) && uploads(v);
    case 5:
        if (bytes == 8 && object <= 3) return target(v, object, p[0], p[1], 0, 0);
        if (bytes == 16 && !object) return target(v, 0, p[0], p[1], p[2], p[3]);
        return false;
    case 6:
        if (bytes || !v->target) return false;
        if (object) {
            if (v->target->memory && v->target != v->canvas) return false;
            retire(v, &v->layers[0]);
            retire(v, &v->layers[1]);
        }
        clear(v);
        return true;
    case 7:
        if (bytes != 16 && bytes != 20) return false;
        v->clipped = true;
        v->x = bytes == 20 ? (int32_t)p[4] : 0;
        v->width = object;
        v->bottom = (int64_t)(int32_t)p[0] - (int32_t)p[1] - (int32_t)p[2];
        v->height = (int64_t)(int32_t)p[2] - (int32_t)p[3];
        if (v->height < 0) v->height = 0;
        if (v->target) v->clip = scissor(v);
        return true;
    case 8:
        if (bytes) return false;
        v->clipped = false;
        if (v->target) v->clip = scissor(v);
        return true;
    default: return false;
    }
}

uint64_t rattle_vk_submit(void *ctx, const uint32_t *commands, uint32_t byte_count) {
    struct renderer *v = ctx;
    if (!v || !commands || ((uintptr_t)commands & 3) || byte_count < 28 || !begin(v)) return 0;
    if (v->recreate) return 1; // Surface status is delivered by present, never as a bad stream.
    if (v->atlas && !uploads(v)) return 0;
    if (commands[0]) {
        // Only an age query on a complete window stream can request repair.
        uint32_t x = commands[1], bottom = commands[2], w = commands[3], h = commands[4];
        if (!v->acquired || v->target) return 0;
        if (v->canvas ? v->canvas->layout != SAMPLED : v->windows[v->index].layout != PRESENT) return 0;
        if (x > v->extent.width || w > v->extent.width - x ||
            bottom > v->extent.height || h > v->extent.height - bottom) {
            v->recreate = true; // Resize between layout and acquisition.
            return 1;
        }
        v->repair = (VkRect2D){{x, v->extent.height - bottom - h}, {w, h}};
        v->repairing = true;
    }
    v->next_effect = 0;
    v->reuse = commands[5];
    if (v->reuse > 2) return 0;
    // Even a zero-area repair can be followed by a frame that needs to
    // sample the same pair on another acquired image.
    for (unsigned i = 0; i < v->reuse; ++i) v->effects[i].used = v->presented;
    commands += 7;
    byte_count -= 28;
    while (byte_count) {
        if (byte_count < 12) return 0;
        uint32_t bytes = commands[2];
        byte_count -= 12;
        if (bytes > byte_count || bytes % 4) return 0;
        if (!command(v, commands[0], commands[1], commands + 3, bytes)) return v->recreate;
        commands += 3 + bytes / 4;
        byte_count -= bytes;
    }
    return 1;
}

uint64_t rattle_vk_present(void *ctx) {
    struct renderer *v = ctx;
    if (!v) return 0;
    if (v->recreate) return 2;
    if (!v->acquired || !uploads(v)) return 0;
    finish_target(v);
    struct image *im = &v->windows[v->index];
    if (v->canvas) {
        if (!v->blur && !pipeline(v, true)) return 0;
        v->repairing = false;
        v->target = im;
        v->clip = (VkRect2D){.extent = v->extent};
        VkViewport viewport = {0, 0, v->extent.width, v->extent.height, 0, 1};
        vkCmdSetViewport(v->cmd, 0, 1, &viewport);
        v->clearing = true;
        if (!draw(v, v->canvas, NULL, v->blur, (float[PARAMS]){0}, (struct batch){.count = 1})) return 0;
        finish_target(v);
    }
    // With empty damage there is no pass or layout transition, but the
    // acquire/present semaphores must still be consumed and signalled.
    if (im->layout != PRESENT) barrier(v, im, PRESENT);
    for (unsigned i = 0; i < 2; ++i) {
        struct backdrop *effect = &v->effects[i];
        if (effect->layers[0] && v->presented - effect->used >= 4) drop_pair(v, effect->layers);
    }
    struct frame *f = &v->frames[v->slot];
    VkPipelineStageFlags wait = VK_PIPELINE_STAGE_COLOR_ATTACHMENT_OUTPUT_BIT;
    VkSubmitInfo submit = {INFO(SUBMIT_INFO), .waitSemaphoreCount = 1, .pWaitSemaphores = &f->available,
        .pWaitDstStageMask = &wait, .commandBufferCount = 1, .pCommandBuffers = &v->cmd,
        .signalSemaphoreCount = 1, .pSignalSemaphores = &im->ready};
    if (!OK(vkEndCommandBuffer(v->cmd)) || !OK(vkResetFences(v->device, 1, &f->done)) ||
        !OK(vkQueueSubmit(v->queue, 1, &submit, f->done))) return 0;
    VkPresentInfoKHR present = {INFO(PRESENT_INFO_KHR), .waitSemaphoreCount = 1, .pWaitSemaphores = &im->ready,
        .swapchainCount = 1, .pSwapchains = &v->swapchain, .pImageIndices = &v->index};
    VkResult result = vkQueuePresentKHR(v->queue, &present);
    if (result == VK_SUCCESS || result == VK_SUBOPTIMAL_KHR) im->presented = ++v->presented;
    v->repairing = false;
    v->acquired = false;
    v->target = NULL;
    v->cmd = VK_NULL_HANDLE;
    v->slot = (v->slot + 1) % FRAMES;
    // Android can also report suboptimal for a compositor rotation. Reopening
    // an identically sized swapchain would then request recreation forever.
    if (result == VK_SUBOPTIMAL_KHR || (result == VK_SUCCESS && v->suboptimal)) {
        VkSurfaceCapabilitiesKHR caps;
        result = vkGetPhysicalDeviceSurfaceCapabilitiesKHR(v->gpu, v->surface, &caps);
        if (result == VK_SUCCESS && caps.currentExtent.width != UINT32_MAX &&
            (caps.currentExtent.width != v->extent.width || caps.currentExtent.height != v->extent.height)) return 2;
    }
    if (result == VK_ERROR_OUT_OF_DATE_KHR || result == VK_ERROR_SURFACE_LOST_KHR) return 2;
    return OK(result);
}
