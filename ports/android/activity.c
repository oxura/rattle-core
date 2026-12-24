// SPDX-License-Identifier: Apache-2.0
// Android calls C function pointers. App, scene, gesture and lifetime policy
// live in native.rt; this adapter owns only OS handles and callback plumbing.
#define __ANDROID_UNAVAILABLE_SYMBOLS_ARE_WEAK__ 1
#include "activity.h"
#include "jobs.h"
#ifdef RATTLE_SQLITE
#include "database.h"
#endif
#ifdef RATTLE_DEVICE
#include "device.h"
#endif
#ifdef RATTLE_HOT
#include "reload.h"
#endif
#include <arpa/inet.h>
#include <sys/socket.h>
#include <android/api-level.h>
#ifndef RATTLE_VULKAN
#include <EGL/egl.h>
#endif
#include <errno.h>
#include <fcntl.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <zlib.h>

enum { SIZE, START, WINDOW, TERM, RESUME, PAUSE, FRAME, SAVE, STOP, KEY, DOWN, MOVE, UP, CANCEL, LOW_MEMORY, EDIT };
enum { OK = 1, REDRAW = 2, FINISH = 4, PASS = 8 };

// Same envelope as LocalStore: big-endian length, CRC32, model bytes.
// A failed read must not silently initialize a new journal over the old one.
int64_t rattle_snapshot(struct host *h, int mode, uint32_t size, uint32_t scroll) {
    struct android_app *app = h->app;
    if (mode == 0 && app->savedState) {
        // Only Android instance state includes a transient scroll position.
        if (app->savedStateSize > 65540 || app->savedStateSize < 8) return -1;
#ifdef RATTLE_SQLITE
        if (size) h->legacy = database_missing(h);
#endif
        memcpy(&scroll, app->savedState, 4);
        size = app->savedStateSize - 4;
        memcpy(h->model, (uint8_t *)app->savedState + 4, size);
        return ((uint64_t)scroll << 32) | size;
    }
    if (mode == 3) {
#ifdef RATTLE_SQLITE
        return 2 | h->legacy;
#else
        return 0;
#endif
    }
    if (mode == 0 && !size) return 0;
    if (mode && (size < 4 || size > 65536)) return -1;
    if (mode == 1) {
        uint8_t *copy = malloc(size + 4);
        if (!copy) return -1;
        memcpy(copy, &scroll, 4);
        memcpy(copy + 4, h->model, size);
        app->savedState = copy;
        app->savedStateSize = size + 4;
        return 1;
    }
#ifdef RATTLE_SQLITE
    if (mode == 2) return database_store(h, size);
    int64_t loaded = database_load(h);
    if (loaded != -2) return loaded;
#endif
    int dir = open(app->activity->internalDataPath, O_DIRECTORY | O_RDONLY | O_CLOEXEC);
    if (dir < 0) return -1;
    const char *name = "rattle.data", *tmp = "rattle.pending";
    uint32_t header[2];
    int result = -1;
    if (!mode) {
        int fd = openat(dir, name, O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
        if (fd < 0 && errno == ENOENT) result = 0;
        if (fd >= 0) {
            uint8_t extra;
            if (read(fd, header, sizeof header) == sizeof header) {
                size = ntohl(header[0]);
                if (size >= 4 && size <= 65536 && read(fd, h->model, size) == size &&
                    read(fd, &extra, 1) == 0 && crc32(0, h->model, size) == ntohl(header[1])) result = size;
            }
            close(fd);
        }
    } else {
        int fd = openat(dir, tmp, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC | O_NOFOLLOW, 0600);
        if (fd >= 0) {
            header[0] = htonl(size);
            header[1] = htonl(crc32(0, h->model, size));
            bool written = write(fd, header, sizeof header) == sizeof header &&
                           write(fd, h->model, size) == size && fsync(fd) == 0;
            if (close(fd) == 0 && written && renameat(dir, tmp, dir, name) == 0) result = 1;
            else unlinkat(dir, tmp, 0);
        }
    }
    close(dir);
#ifdef RATTLE_SQLITE
    // Only the model can validate and upgrade a legacy .data snapshot.
    h->legacy = result > 0;
#endif
    return result;
}

// NativeActivity still receives MOVE through ViewRootImpl on the UI thread.
// Opt the attached window out of Android's input batching. We already merge
// motion on the render looper. The glue callback is constant for this DSO;
// both installing it and dispatching focus are confined to the main thread.
extern ANativeActivity_createFunc rattle_glue_start;
static void (*glue_focus)(ANativeActivity *, int);
static void (*glue_resume)(ANativeActivity *);
static void (*glue_pause)(ANativeActivity *);
static void (*glue_destroy)(ANativeActivity *);

// The glue's start handshake has published userData by resume. Destroy
// waits for android_main to exit, so unregister UI callbacks before that wait.
static void resume_activity(ANativeActivity *a) {
    glue_resume(a);
    struct android_app *app = a->instance;
    editor_resume(app->userData);
}

static void pause_activity(ANativeActivity *a) {
    struct android_app *app = a->instance;
    editor_pause(app->userData);
    glue_pause(a);
}

static void destroy(ANativeActivity *a) {
    struct android_app *app = a->instance;
    // An Activity can finish in onCreate without ever starting.
    pthread_mutex_lock(&app->mutex);
    struct host *h = app->userData;
    pthread_mutex_unlock(&app->mutex);
    if (h) editor_detach(h);
    glue_destroy(a);
}

static void focus(ANativeActivity *a, int focused) {
    if (focused && android_get_device_api_level() >= 30) {
        JNIEnv *e = a->env;
        jclass activity = (*e)->GetObjectClass(e, a->clazz);
        jmethodID window = (*e)->GetMethodID(e, activity, "getWindow", "()Landroid/view/Window;");
        jobject w = (*e)->CallObjectMethod(e, a->clazz, window);
        jmethodID decor = (*e)->GetMethodID(e, (*e)->GetObjectClass(e, w), "getDecorView", "()Landroid/view/View;");
        jobject view = (*e)->CallObjectMethod(e, w, decor);
        jmethodID request = (*e)->GetMethodID(e, (*e)->GetObjectClass(e, view), "requestUnbufferedDispatch", "(I)V");
        (*e)->CallVoidMethod(e, view, request, AINPUT_SOURCE_CLASS_POINTER);
    }
    glue_focus(a, focused);
}

JNIEXPORT void ANativeActivity_onCreate(ANativeActivity *a, void *state, size_t bytes) {
    rattle_glue_start(a, state, bytes);
    glue_resume = a->callbacks->onResume;
    glue_pause = a->callbacks->onPause;
    glue_focus = a->callbacks->onWindowFocusChanged;
    glue_destroy = a->callbacks->onDestroy;
    a->callbacks->onResume = resume_activity;
    a->callbacks->onPause = pause_activity;
    a->callbacks->onWindowFocusChanged = focus;
    a->callbacks->onDestroy = destroy;
}

#ifndef RATTLE_VULKAN
// Overlap driver loading with Activity and window setup. No GL context,
// surface, model or JNI handle crosses threads. eglInitialize and all
// ownership of the display stay on the render thread.
static void *load_driver(void *unused) {
    (void)unused;
    eglGetDisplay(EGL_DEFAULT_DISPLAY);
    eglReleaseThread();
    return NULL;
}
#endif

#if RATTLE_DEVICE & 32
// Android's UI looper sends complete, nonblocking datagrams. Never execute
// a model callback on it, and reject actions from a superseded node tree.
static bool access_open(struct host *h) {
    JNIEnv *e = h->env;
    jobject activity = h->app->activity->clazz;
    jclass cls = (*e)->GetObjectClass(e, activity);
    jmethodID connect = (*e)->GetMethodID(e, cls, "connectAccess", "(I)V");
    h->publish = (*e)->GetMethodID(e, cls, "publishAccess", "(II[B)V");
    (*e)->DeleteLocalRef(e, cls);
    if (!connect || !h->publish) return false;
    int fds[2];
    if (socketpair(AF_UNIX, SOCK_DGRAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0, fds) < 0) return false;
    h->access_fd = fds[0];
    (*e)->CallVoidMethod(e, activity, connect, fds[1]);
    close(fds[1]);
    if ((*e)->ExceptionCheck(e)) { (*e)->ExceptionClear(e); return false; }
    return ALooper_addFd(ALooper_forThread(), fds[0], LOOPER_ID_USER + 1, ALOOPER_EVENT_INPUT, NULL, NULL) == 1;
}

static void publish(struct host *h, int a, int b, jbyteArray scene) {
    JNIEnv *e = h->env;
    (*e)->CallVoidMethod(e, h->app->activity->clazz, h->publish, a, b, scene);
    if ((*e)->ExceptionCheck(e)) {
        (*e)->ExceptionClear(e);
        ERROR("Could not publish accessibility nodes");
    }
}

static void access_frame(struct host *h, bool force) {
    if (!h->access_enabled || h->failed || !h->window) return;
    const void *tree = (const void *)(uintptr_t)rattle_entry((uint8_t *)h, 20, force, 0);
    if (!tree) return;
    uint32_t n;
    memcpy(&n, tree, sizeof n);
    JNIEnv *e = h->env;
    jbyteArray scene = (*e)->NewByteArray(e, n);
    if (!scene) { (*e)->ExceptionClear(e); return; }
    (*e)->SetByteArrayRegion(e, scene, 0, n, tree);
    publish(h, ++h->access_serial, 0, scene);
    (*e)->DeleteLocalRef(e, scene);
}
#endif

static void frame(long ns, void *opaque);

// Android 13+ selects a presentation timeline per frame, including during
// refresh switches. Never predict it from the previous display period.
static void timeline(const AChoreographerFrameCallbackData *data, void *opaque)
        __attribute__((availability(android, introduced=33)));
static void timeline(const AChoreographerFrameCallbackData *data, void *opaque) {
    size_t i = AChoreographerFrameCallbackData_getPreferredFrameTimelineIndex(data);
    frame(AChoreographerFrameCallbackData_getFrameTimelineExpectedPresentationTimeNanos(data, i), opaque);
}

static void post_frame(struct host *h) {
    if (__builtin_available(android 33, *)) {
        AChoreographer_postVsyncCallback(h->clock, timeline, h);
    } else {
#if __ANDROID_API__ >= 29
        AChoreographer_postFrameCallback64(h->clock, frame, h);
#else
        // Both supported ABIs have a 64-bit long on API 26–28.
        AChoreographer_postFrameCallback(h->clock, frame, h);
#endif
    }
}

static int complete(struct host *h, unsigned op, int status, bool leading) {
    if (!(status & OK) || (status & FINISH)) {
        if (status == 16) ERROR("--native requires Application::scene_only(); use the default host for widgets");
        else if (status == 32) ERROR("Cannot open saved data; the original file has not been changed");
        else if (!(status & OK)) ERROR("Native scene failed at event %u (status %d)", op, status);
        h->failed = true;
        ANativeActivity_finish(h->app->activity);
    } else {
        h->dirty |= (status & REDRAW) != 0;
        if (!h->first_frame && !h->pending && (h->dirty || leading)) {
            h->pending = true;
            post_frame(h);
        }
    }
    return !(status & PASS);
}

// A leading input frame can arrive before the last predicted presentation.
// Clamp small reversals only while animating, not across long idle periods.
static void frame_time(struct host *h) {
    if (h->last_frame - h->now < 250u) h->now = h->last_frame;
    h->last_frame = h->now;
}

static int dispatch(struct host *h, unsigned op, uint32_t a, uint32_t b) {
    // Even after finish(), release EGL before the framework takes the window back.
    if (h->failed && op != TERM) return 0;
    if (op == FRAME || op == TERM) h->first_frame = false;
    if (op == FRAME) frame_time(h);
    int status = (int)rattle_entry((uint8_t *)h, op, a, b);
    // Complete a tap or key immediately, including a DOWN/UP pair that
    // arrived before its first tick. Keep continuous moves gated to vsync.
    bool leading = (status & REDRAW) &&
                   ((op == MOVE && !h->pending) || op == UP || op == KEY);
    if (leading) {
        h->dirty = false;
        frame_time(h);
        status = (int)rattle_entry((uint8_t *)h, FRAME, 0, 0);
    }
    // Only a stream of moves needs a tick to throttle the next sample.
    // A release or key with no active animation has no trailing work.
#if RATTLE_DEVICE & 32
    if ((status & OK) && (leading || op == FRAME)) access_frame(h, false);
#endif
    return complete(h, op, status, leading && op == MOVE);
}

// Results can arrive after a long idle interval. A newly retargeted track
// must start at delivery, not at the last touch or Choreographer frame.
static void result_time(struct host *h) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    h->now = t.tv_sec * 1000 + t.tv_nsec / 1000000;
}

void job_result(struct host *h, uint32_t token, uint32_t n) {
    result_time(h);
    dispatch(h, 16, token, n);
}

static void frame(long ns, void *opaque) {
    struct host *h = opaque;
    h->pending = false;
    if (!h->dirty || h->first_frame) return;
    h->dirty = false;
    h->now = ns / 1000000;
    dispatch(h, FRAME, 0, 0);
}

static int32_t input(struct android_app *app, AInputEvent *event) {
    struct host *h = app->userData;
    // The inline field receives its own input. Never forward an outside
    // dismissal gesture to the scene as a press on the underlying control.
    if (h->editor.draft) return 1;
    if (AInputEvent_getType(event) == AINPUT_EVENT_TYPE_KEY) {
        h->now = AKeyEvent_getEventTime(event) / 1000000;
        int action = AKeyEvent_getAction(event);
        if (AKeyEvent_getMetaState(event) & AMETA_SHIFT_ON) action |= 1 << 8;
        return dispatch(h, KEY, AKeyEvent_getKeyCode(event), action);
    }
    if (AInputEvent_getType(event) != AINPUT_EVENT_TYPE_MOTION) return 0;
    int raw = AMotionEvent_getAction(event);
    int action = raw & AMOTION_EVENT_ACTION_MASK;
    size_t count = AMotionEvent_getPointerCount(event);
#if RATTLE_DEVICE & 32
    if (count && h->access_enabled && (action == AMOTION_EVENT_ACTION_HOVER_ENTER ||
        action == AMOTION_EVENT_ACTION_HOVER_MOVE || action == AMOTION_EVENT_ACTION_HOVER_EXIT)) {
        int x = action == AMOTION_EVENT_ACTION_HOVER_EXIT ? -1 : (int)AMotionEvent_getX(event, 0) - h->left;
        publish(h, x, (int)AMotionEvent_getY(event, 0) - h->top, NULL);
        return 1;
    }
#endif
    h->now = AMotionEvent_getEventTime(event) / 1000000;
    if (action == AMOTION_EVENT_ACTION_CANCEL || !count || count > 2)
        return dispatch(h, CANCEL, 0, 0);
    h->change = action == AMOTION_EVENT_ACTION_POINTER_DOWN ? 1 :
                action == AMOTION_EVENT_ACTION_POINTER_UP ? 2 : 0;
    if (!h->change && action > AMOTION_EVENT_ACTION_MOVE) return 0;
    // Only the action index identifies the joining/lifting contact. Put it
    // second; ordinary MOVE events can present the IDs in either order.
    size_t second = h->change ? (raw & AMOTION_EVENT_ACTION_POINTER_INDEX_MASK)
                                  >> AMOTION_EVENT_ACTION_POINTER_INDEX_SHIFT : 1;
    if (h->change && (count != 2 || second > 1)) return dispatch(h, CANCEL, 0, 0);
    size_t first = 1 - second;
    h->pointer = AMotionEvent_getPointerId(event, first);
    h->other = -1;
    if (count == 2) {
        h->other = AMotionEvent_getPointerId(event, second);
        h->other_x = (int32_t)AMotionEvent_getX(event, second) - h->left;
        h->other_y = (int32_t)AMotionEvent_getY(event, second) - h->top;
    }
    return dispatch(h, action == AMOTION_EVENT_ACTION_DOWN ? DOWN : action == AMOTION_EVENT_ACTION_UP ? UP : MOVE,
                    (int32_t)AMotionEvent_getX(event, first) - h->left, (int32_t)AMotionEvent_getY(event, first) - h->top);
}

static void command(struct android_app *app, int32_t cmd) {
    struct host *h = app->userData;
    switch (cmd) {
        case APP_CMD_INIT_WINDOW:
        case APP_CMD_WINDOW_RESIZED:
        case APP_CMD_WINDOW_REDRAW_NEEDED:
        case APP_CMD_CONTENT_RECT_CHANGED:
            if (!app->window) break;
            int w = ANativeWindow_getWidth(app->window), height = ANativeWindow_getHeight(app->window);
            // The NDK glue writes this on the Android UI thread. Coordinates
            // of input and the drawable include system bars; layout must not.
            pthread_mutex_lock(&app->mutex);
            ARect r = app->contentRect;
            pthread_mutex_unlock(&app->mutex);
            // INIT_WINDOW can precede NativeActivity's first global layout.
            // Opening against the whole surface here would clamp a restored
            // scroll position against the wrong height (including the bars).
            if (r.left < 0 || r.top < 0 || r.right > w || r.bottom > height ||
                r.right <= r.left || r.bottom <= r.top) break;
            // A NativeActivity handling rotation itself can keep the same
            // ANativeWindow while its old EGL buffers still have portrait
            // dimensions. Reattach on width changes, not keyboard insets.
            bool resized = h->width && h->width != (uint32_t)(r.right - r.left);
            if (resized) dispatch(h, TERM, 0, 0);
            else if (h->width && (h->height != (uint32_t)(r.bottom - r.top) ||
                     h->left != r.left || h->top != r.top)) dispatch(h, CANCEL, 0, 0);
            if (!h->window || resized) h->first_frame = true;
            h->window = app->window;
            h->width = r.right - r.left;
            h->height = r.bottom - r.top;
            h->left = r.left;
            h->top = r.top;
            h->bottom = height - r.bottom;
            h->rtl = AConfiguration_getLayoutDirection(app->config) == ACONFIGURATION_LAYOUTDIR_RTL;
            char codes[4] = {0};
            AConfiguration_getLanguage(app->config, codes);
            AConfiguration_getCountry(app->config, codes + 2);
            memcpy(&h->locale, codes, sizeof codes);
            result_time(h);
            dispatch(h, WINDOW, 0, 0);
            break;
        case APP_CMD_TERM_WINDOW:
            h->dirty = false;
            dispatch(h, TERM, 0, 0);
            h->window = NULL;
            break;
        case APP_CMD_RESUME:
            settings(h);
            dispatch(h, RESUME, 0, 0);
            break;
        case APP_CMD_PAUSE: dispatch(h, PAUSE, 0, 0); break;
        case APP_CMD_LOST_FOCUS:
        case APP_CMD_INPUT_CHANGED: dispatch(h, CANCEL, 0, 0); break;
        case APP_CMD_SAVE_STATE: dispatch(h, SAVE, 0, 0); break;
        case APP_CMD_LOW_MEMORY:
            trim_masks(h);
#ifdef RATTLE_NATIVE_TEXT
            release_text(h);
#endif
            dispatch(h, LOW_MEMORY, 0, 0);
            break;
    }
}

void android_main(struct android_app *app) {
    struct host h = {.app = app, .clock = AChoreographer_getInstance(), .editor.fd = -1};
#ifndef RATTLE_VULKAN
    pthread_t driver;
    bool loading = pthread_create(&driver, NULL, load_driver, NULL) == 0;
#endif
    JavaVM *vm = app->activity->vm;
    bool attached = (*vm)->AttachCurrentThread(vm, &h.env, NULL) == JNI_OK;
#ifdef RATTLE_HOT
    int reload = reload_start(&h);
#else
    h.model = calloc(1, 81920);
#endif
    h.engine = calloc(1, rattle_entry(NULL, SIZE, 0, 0));
    pthread_mutex_lock(&app->mutex);
    app->userData = &h;
    pthread_mutex_unlock(&app->mutex);
    bool initialized = attached && h.clock && h.engine && h.model && init_masks(&h);
#if RATTLE_DEVICE & 32
    h.access_fd = -1;
    initialized = initialized && access_open(&h);
#endif
#ifdef RATTLE_HOT
    initialized = initialized && reload >= 0;
#endif
    if (initialized) {
        app->onAppCmd = command;
        app->onInputEvent = input;
        dispatch(&h, START, 0, 0);
    } else {
        ERROR("Could not initialize NativeActivity");
        ANativeActivity_finish(app->activity);
    }
    // Drain teardown even after finish; the UI thread waits for the glue's
    // acknowledgement. No callback can run outside this thread's looper.
    while (!app->destroyRequested) {
        struct android_poll_source *source = NULL;
        int events, fd;
        // Opening a renderer can take several refresh periods. Fold queued
        // resize, inset and redraw commands into the first real buffer. Never
        // wait for another event or vsync, or draw after a queued TERM.
        int id = ALooper_pollOnce(h.first_frame && !h.failed ? 0 : -1, &fd, &events, (void **)&source);
        if (h.first_frame && !h.failed && id != LOOPER_ID_MAIN) {
            h.dirty = false;
            result_time(&h);
            dispatch(&h, FRAME, 0, 0);
        }
        if (id == IMAGE_READY) {
            eventfd_t count;
            if (TEMP_FAILURE_RETRY(eventfd_read(fd, &count)) == 0 && !h.failed)
                complete(&h, FRAME, OK | REDRAW, false);
        }
        // A wake can coincide with another source, including a save request.
        if (h.editor.submitted && !h.failed) {
            result_time(&h);
            complete(&h, EDIT, editor_deliver(&h), false);
        }
#ifdef RATTLE_HOT
        if (id == LOOPER_ID_USER && initialized && reload_receive(&h, reload))
            complete(&h, FRAME, OK | REDRAW, false);
#endif
#if RATTLE_DEVICE & 32
        if (id == LOOPER_ID_USER + 1 && initialized && !h.failed) {
            uint32_t message[3];
            if (read(h.access_fd, message, sizeof message) == sizeof message) {
                if (!message[1] && (message[2] == UINT32_MAX || message[2] == UINT32_MAX-1)) {
                    h.access_enabled = message[2] == UINT32_MAX;
                    access_frame(&h, true);
                } else if (h.access_enabled && message[0] == h.access_serial && !h.editor.draft) {
                    result_time(&h);
                    dispatch(&h, 21, message[1], message[2]);
                }
            }
        }
#endif
        if (id >= 0 && source) source->process(app, source);
    }
#ifndef RATTLE_VULKAN
    if (loading) pthread_join(driver, NULL);
#endif
    h.dirty = false;
#ifdef RATTLE_DEVICE
#if RATTLE_DEVICE & 32
    if (h.access_fd >= 0) {
        ALooper_removeFd(ALooper_forThread(), h.access_fd);
        close(h.access_fd);
    }
#endif
    if (attached) device_close(&h);
#endif
    jobs_close(&h);
#ifdef RATTLE_SQLITE
    if (attached) database_close(&h);
#endif
    editor_release(&h);
    if (initialized) rattle_entry((uint8_t *)&h, STOP, 0, 0);
#ifdef RATTLE_NATIVE_TEXT
    release_text(&h);
#endif
    free(h.engine);
#ifdef RATTLE_HOT
    reload_stop(&h, reload);
#else
    free(h.model);
#endif
    if (attached) (*vm)->DetachCurrentThread(vm);
}
