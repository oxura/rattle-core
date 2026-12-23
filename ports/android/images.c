// SPDX-License-Identifier: Apache-2.0
// One decoder per image-using scene. The worker never owns a graphics context,
// model pointer, JNI reference from another thread or borrowed APK byte range.
#include "activity.h"
#include "vulkan.h"
#ifdef RATTLE_DEVICE
#include "device.h"
#include <sys/mman.h>
#include <sys/stat.h>
#endif
#include <android/asset_manager.h>
#include <android/bitmap.h>
#ifndef RATTLE_VULKAN
#include <GLES3/gl3.h>
#endif
#include <pthread.h>
#include <errno.h>
#include <unistd.h>
#include <stdlib.h>
#include <string.h>

// Two CPU-only lookahead slots. A scroll can start with all twelve visible
// slots pinned. Never use speculative work to evict one of those textures.
enum { LOOKAHEAD = 2, PHOTO_HINT = 1u << 31 };
enum state { EMPTY, QUEUED, READING, READY, UPLOADED, FAILED };
typedef char image_path[sizeof("images/") + 96];
struct photo {
    image_path path;
    uint64_t used;
    enum state state;
    uint32_t texture, width, height, resident;
#ifndef RATTLE_VULKAN
    uint16_t texture_width, texture_height;
#endif
    void *rgba;
};
struct images {
    AAssetManager *assets;
    const char *files;
    JavaVM *vm;
    pthread_t thread;
    pthread_mutex_t lock;
    pthread_cond_t work;
    bool stop, awaiting;
    int ready;
    uint64_t frame;
    struct photo photos[PHOTO_SLOTS + LOOKAHEAD];
    uint32_t resident, budget;
#ifdef RATTLE_VULKAN
    void *renderer;
#endif
    // Render thread only. A deferred miss reserves one of the frame's
    // distinct names, but cannot displace another visible tile until present.
    unsigned requested, waiting;
    image_path deferred[PHOTO_SLOTS];
    struct photo *last;
};

static bool raised(JNIEnv *e) {
    if (!(*e)->ExceptionCheck(e)) return false;
    (*e)->ExceptionClear(e);
    return true;
}

// API 26 BitmapFactory understands PNG, JPEG and WebP. Inspect bounds first:
// even a very small packaged asset may describe a very large decoded bitmap.
static jbyteArray read_image(JNIEnv *e, struct images *c, const char *path) {
    AAsset *file = AAssetManager_open(c->assets, path, AASSET_MODE_BUFFER);
    if (file) {
        int64_t bytes = AAsset_getLength64(file);
        const void *source = bytes > 0 && bytes <= (8 << 20) ? AAsset_getBuffer(file) : NULL;
        jbyteArray data = source ? (*e)->NewByteArray(e, (int)bytes) : NULL;
        if (data) (*e)->SetByteArrayRegion(e, data, 0, (int)bytes, source);
        AAsset_close(file);
        return data;
    }
#ifdef RATTLE_DEVICE
    int fd = device_photo(c->files, path + 7);
    if (fd < 0) return NULL;
    struct stat info;
    size_t n = fstat(fd, &info) || info.st_size <= 0 || info.st_size > (8 << 20) ? 0 : info.st_size;
    void *src = n ? mmap(NULL, n, PROT_READ, MAP_PRIVATE, fd, 0) : MAP_FAILED;
    close(fd);
    if (src == MAP_FAILED) return NULL;
    jbyteArray data = (*e)->NewByteArray(e, n);
    if (data) (*e)->SetByteArrayRegion(e, data, 0, n, src);
    munmap(src, n);
    return data;
#else
    return NULL;
#endif
}

static bool decode(JNIEnv *e, struct images *c, struct photo *p) {
    jbyteArray data = read_image(e, c, p->path);
    if (raised(e) || !data) return false;
    jsize bytes = (*e)->GetArrayLength(e, data);
    jclass factory = (*e)->FindClass(e, "android/graphics/BitmapFactory");
    jclass options = (*e)->FindClass(e, "android/graphics/BitmapFactory$Options");
    jmethodID read = (*e)->GetStaticMethodID(e, factory, "decodeByteArray",
        "([BIILandroid/graphics/BitmapFactory$Options;)Landroid/graphics/Bitmap;");
    jobject opts = (*e)->NewObject(e, options, (*e)->GetMethodID(e, options, "<init>", "()V"));
    if (raised(e) || !opts) return false;
    jfieldID bounds = (*e)->GetFieldID(e, options, "inJustDecodeBounds", "Z");
    (*e)->SetBooleanField(e, opts, bounds, JNI_TRUE);
    (*e)->CallStaticObjectMethod(e, factory, read, data, 0, (int)bytes, opts);
    if (raised(e)) return false;
    int w = (*e)->GetIntField(e, opts, (*e)->GetFieldID(e, options, "outWidth", "I"));
    int h = (*e)->GetIntField(e, opts, (*e)->GetFieldID(e, options, "outHeight", "I"));
    if (w < 1 || h < 1 || w > 16384 || h > 16384) return false;
    int scale = 1;
    while (w > 512 * scale || h > 512 * scale) scale *= 2;
    (*e)->SetBooleanField(e, opts, bounds, JNI_FALSE);
    (*e)->SetIntField(e, opts, (*e)->GetFieldID(e, options, "inSampleSize", "I"), scale);
    jobject bitmap = (*e)->CallStaticObjectMethod(e, factory, read, data, 0, (int)bytes, opts);
    if (raised(e) || !bitmap) return false;
    AndroidBitmapInfo info;
    void *pixels;
    if (AndroidBitmap_getInfo(e, bitmap, &info) || info.format != ANDROID_BITMAP_FORMAT_RGBA_8888 ||
        !info.width || !info.height || info.width > 512 || info.height > 512 ||
        AndroidBitmap_lockPixels(e, bitmap, &pixels)) return false;
    unsigned line = 4 * info.width;
    p->rgba = malloc(line * info.height);
    if (p->rgba) {
        p->width = info.width;
        p->height = info.height;
        if (info.stride == line) memcpy(p->rgba, pixels, line * info.height);
        else for (unsigned i = 0; i < info.height; ++i)
            memcpy((uint8_t *)p->rgba + i * line, (uint8_t *)pixels + i * info.stride, line);
    }
    AndroidBitmap_unlockPixels(e, bitmap);
    return p->rgba != NULL;
}

// Called with the queue locked. Consume one visible miss per wake; the next
// frame rearms it if another photo is still outstanding. Hints alone never
// drive the renderer. A failed decode must settle the placeholder too.
static void notify(struct images *c) {
    if (!c->awaiting) return;
    c->awaiting = false;
    // The fd stays live until after join; EAGAIN means a wake is pending.
    (void)TEMP_FAILURE_RETRY(eventfd_write(c->ready, 1));
}

static void *reader(void *arg) {
    struct images *c = arg;
    JNIEnv *e = NULL;
    bool attached = (*c->vm)->AttachCurrentThread(c->vm, &e, NULL) == JNI_OK;
    pthread_mutex_lock(&c->lock);
    while (!c->stop) {
        struct photo *p = NULL;
        for (int i = 0; i < PHOTO_SLOTS + LOOKAHEAD; ++i) {
            if (i == PHOTO_SLOTS && p) break; // visible demand before any hint
            struct photo *candidate = &c->photos[i];
            if (candidate->state == QUEUED && (!p || candidate->used > p->used)) p = candidate;
        }
        if (!p) { pthread_cond_wait(&c->work, &c->lock); continue; }
        p->state = READING;
        pthread_mutex_unlock(&c->lock);
        bool ok = false;
        if (attached) {
            if ((*e)->PushLocalFrame(e, 16) == JNI_OK) {
                ok = decode(e, c, p);
                (*e)->PopLocalFrame(e, NULL);
            }
            raised(e);
        }
        if (!ok) ERROR("Cannot decode %s", p->path);
        pthread_mutex_lock(&c->lock);
        p->state = ok ? READY : FAILED;
        notify(c);
    }
    pthread_mutex_unlock(&c->lock);
    if (attached) (*c->vm)->DetachCurrentThread(c->vm);
    return NULL;
}

struct images *rattle_images(struct host *h) {
    struct images *c = calloc(1, sizeof *c);
    if (!c) return NULL;
    c->assets = h->app->activity->assetManager;
    c->files = h->app->activity->internalDataPath;
    c->vm = h->app->activity->vm;
    c->frame = 1;
    // Budget about one viewport of cached RGBA. The visible working set
    // always wins, even on a small screen showing twelve full-size photos.
    uint64_t bytes = (uint64_t)h->width * h->height * 4;
    c->budget = bytes < (1 << 20) ? 1 << 20 : bytes > (8 << 20) ? 8 << 20 : bytes;
    c->ready = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
    if (c->ready < 0) { free(c); return NULL; }
    ALooper *looper = ALooper_forThread();
    if (ALooper_addFd(looper, c->ready, IMAGE_READY, ALOOPER_EVENT_INPUT, NULL, NULL) != 1) {
        close(c->ready);
        free(c);
        return NULL;
    }
    if (!pthread_mutex_init(&c->lock, NULL)) {
        if (!pthread_cond_init(&c->work, NULL)) {
            if (!pthread_create(&c->thread, NULL, reader, c)) return c;
            pthread_cond_destroy(&c->work);
        }
        pthread_mutex_destroy(&c->lock);
    }
    ALooper_removeFd(looper, c->ready);
    close(c->ready);
    free(c);
    return NULL;
}

void rattle_images_close(struct images *c) {
    pthread_mutex_lock(&c->lock);
    c->stop = true;
    pthread_cond_signal(&c->work);
    pthread_mutex_unlock(&c->lock);
    pthread_join(c->thread, NULL);
    ALooper_removeFd(ALooper_forThread(), c->ready);
    close(c->ready);
    pthread_cond_destroy(&c->work);
    pthread_mutex_destroy(&c->lock);
    // The renderer releases the textures with its context (also on context loss).
    for (int i = 0; i < PHOTO_SLOTS + LOOKAHEAD; ++i) free(c->photos[i].rgba);
    free(c);
}

static void queue(struct images *c, struct photo *p, const char *path) {
    free(p->rgba);
    p->rgba = NULL;
    memcpy(p->path, path, sizeof p->path);
    p->state = QUEUED;
    pthread_cond_signal(&c->work);
}

// All path and state changes happen with the worker lock held. Move decoded
// ownership, not pixels. An in-flight read already owns the only copy.
static bool demand(struct images *c, struct photo *p, const char *path) {
    for (unsigned i = PHOTO_SLOTS; i < PHOTO_SLOTS + LOOKAHEAD; ++i) {
        struct photo *hint = &c->photos[i];
        if (strcmp(hint->path, path)) continue;
        if (hint->state == READING) return false;
        free(p->rgba);
        p->rgba = hint->rgba;
        p->width = hint->width;
        p->height = hint->height;
        p->state = hint->state;
        memcpy(p->path, hint->path, sizeof p->path);
        *hint = (struct photo){0};
        return true;
    }
    queue(c, p, path);
    return true;
}

static void hint(struct images *c, const char *path) {
    struct photo *old = NULL;
    for (unsigned i = PHOTO_SLOTS; i < PHOTO_SLOTS + LOOKAHEAD; ++i) {
        struct photo *p = &c->photos[i];
        if (!strcmp(p->path, path)) { p->used = c->frame; return; }
        if (p->state != READING && p->used < c->frame && (!old || p->used < old->used)) old = p;
    }
    if (old) {
        queue(c, old, path);
        old->used = c->frame;
    }
}

static void trim(struct images *c) {
    for (unsigned i = 0; i < PHOTO_SLOTS && c->resident > c->budget; ++i) {
        struct photo *p = &c->photos[i];
        if (!p->resident || p->used + 4 >= c->frame) continue;
        // A queued replacement can still own its predecessor's texture.
        // The worker never touches texture names or resident byte counts.
        pthread_mutex_lock(&c->lock);
        if (p->state == UPLOADED) {
            p->state = EMPTY;
            p->path[0] = 0;
            p->used = 0;
        }
        pthread_mutex_unlock(&c->lock);
#ifdef RATTLE_VULKAN
        rattle_vk_release_photo(c->renderer, i);
#else
        glDeleteTextures(1, &p->texture);
#endif
        p->texture = 0;
        c->resident -= p->resident;
        p->resident = 0;
    }
}

void rattle_images_presented(struct images *c) {
    if (c->waiting) {
        pthread_mutex_lock(&c->lock);
        for (unsigned i = 0; i < PHOTO_SLOTS && c->waiting; ++i) {
            struct photo *p = &c->photos[i];
            if (p->used == c->frame || p->state == READING) continue;
            if (demand(c, p, c->deferred[--c->waiting])) {
                p->used = c->frame;
                // An already decoded hint will have no future worker wake.
                if (p->state == READY || p->state == FAILED) notify(c);
            }
        }
        c->waiting = 0;
        pthread_mutex_unlock(&c->lock);
    }
    trim(c);
    c->last = NULL;
    c->requested = 0;
    ++c->frame;
}

static uint32_t upload(struct images *c, struct photo *p, uint64_t renderer) {
#ifdef RATTLE_VULKAN
    unsigned index = p - c->photos;
    c->renderer = (void *)(uintptr_t)renderer;
    return rattle_vk_photo(c->renderer, index, p->width, p->height, p->rgba) ? index + 1 : 0;
#else
    (void)c;
    bool fresh = !p->texture;
    if (fresh) glGenTextures(1, &p->texture);
    glBindTexture(GL_TEXTURE_2D, p->texture);
    if (fresh) {
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, GL_LINEAR);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MAG_FILTER, GL_LINEAR);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_S, GL_CLAMP_TO_EDGE);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_T, GL_CLAMP_TO_EDGE);
    }
    if (!fresh && p->texture_width == p->width && p->texture_height == p->height) {
        glTexSubImage2D(GL_TEXTURE_2D, 0, 0, 0, p->width, p->height, GL_RGBA, GL_UNSIGNED_BYTE, p->rgba);
    } else {
        glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA8, p->width, p->height, 0, GL_RGBA, GL_UNSIGNED_BYTE, p->rgba);
        p->texture_width = p->width;
        p->texture_height = p->height;
    }
    glBindTexture(GL_TEXTURE_2D, (GLuint)renderer);
    if (glGetError() == GL_NO_ERROR) return p->texture;
    glDeleteTextures(1, &p->texture);
    return 0;
#endif
}

// Pin until present, including transition capture and intermediate flushes.
// Zero means pending, UINT64_MAX means unavailable. Bit 32 on a texture
// signals a new upload even when the slot and its geometry were reused.
uint64_t rattle_photo(struct images *c, uint64_t renderer, const uint8_t *name, uint32_t n) {
    bool preload = n & PHOTO_HINT;
    n &= ~PHOTO_HINT;
    if (!n || n > 96 || memchr(name, '/', n) || memchr(name, 0, n)) return UINT64_MAX;
    // A successful lookup pins the slot for this frame. The decoder
    // cannot mutate an uploaded slot, even across intermediate submits.
    if (c->last && !c->last->path[7+n] && !memcmp(c->last->path + 7, name, n)) return c->last->texture;
    image_path path = "images/";
    memcpy(path + 7, name, n);
    for (unsigned i = 0; i < c->waiting; ++i)
        if (!strcmp(c->deferred[i], path)) return 0;
    struct photo *p = NULL, *old = NULL;
    pthread_mutex_lock(&c->lock);
    for (int i = 0; i < PHOTO_SLOTS; ++i) {
        struct photo *slot = &c->photos[i];
        if (!strcmp(slot->path, path)) { p = slot; break; }
        if (slot->state != READING && slot->used < c->frame && (!old || slot->used < old->used)) old = slot;
    }
    if (preload) {
        if (!p) hint(c, path);
        pthread_mutex_unlock(&c->lock);
        return 0;
    }
    if (!p || p->used != c->frame) {
        if (c->requested == PHOTO_SLOTS) {
            pthread_mutex_unlock(&c->lock);
            return UINT64_MAX;
        }
        ++c->requested;
    }
    if (!p) {
        // At the leading edge of a scroll the next eleven requests may
        // still use those eleven old tiles. Evict only after seeing them.
        if (!old || (old->used && old->used + 1 == c->frame) || !demand(c, old, path)) {
            c->awaiting = true;
            memcpy(c->deferred[c->waiting++], path, sizeof path);
            pthread_mutex_unlock(&c->lock);
            return 0;
        }
        p = old;
    }
    p->used = c->frame;
    enum state state = p->state;
    if (state == QUEUED || state == READING) c->awaiting = true;
    pthread_mutex_unlock(&c->lock);
    if (state == READY) {
        uint32_t texture = upload(c, p, renderer);
        c->resident -= p->resident;
        p->resident = texture ? p->width * p->height * 4 : 0;
        c->resident += p->resident;
        free(p->rgba);
        p->rgba = NULL;
        pthread_mutex_lock(&c->lock);
        p->texture = texture;
        p->state = texture ? UPLOADED : FAILED;
        pthread_mutex_unlock(&c->lock);
        if (!texture) return UINT64_MAX;
        c->last = p;
        return (UINT64_C(1) << 32) | texture;
    }
    if (state == UPLOADED) c->last = p;
    return state == UPLOADED ? p->texture : state == FAILED ? UINT64_MAX : 0;
}
