// SPDX-License-Identifier: Apache-2.0
#include <jni.h>
#include <stdint.h>
#include <stdlib.h>
#include <android/choreographer.h>
#include <android/native_window_jni.h>

extern uint64_t rattle_entry(uint8_t *, uint64_t, uint32_t, uint32_t);

// Four pointer slots, matching egl::Window. Never share a window across threads.
struct window { ANativeWindow *native; void *display, *context, *surface; };

static void release(struct window *w) {
    // EGL detaches and clears its borrowed handle. The JNI owner still
    // owes the original reference acquired by ANativeWindow_fromSurface.
    ANativeWindow *native = w->native;
    rattle_entry((uint8_t *)w, 12, 0, 0);
    ANativeWindow_release(native);
    free(w);
}

JNIEXPORT jlong JNICALL Java_org_oxura_rattle_SceneGpu_open(JNIEnv *env, jclass cls, jobject surface) {
    (void)cls;
    struct window *w = calloc(1, sizeof *w);
    if (!w) return 0;
    w->native = ANativeWindow_fromSurface(env, surface);
    if (!w->native) { free(w); return 0; }
    if (!rattle_entry((uint8_t *)w, 10, 0, 0)) { release(w); return 0; }
    return (jlong)(uintptr_t)w;
}

JNIEXPORT void JNICALL Java_org_oxura_rattle_SceneGpu_close(JNIEnv *env, jclass cls, jlong window) {
    (void)env;
    (void)cls;
    release((struct window *)(uintptr_t)window);
}

JNIEXPORT jint JNICALL Java_org_oxura_rattle_SceneGpu_submit(
        JNIEnv *env, jclass owner, jobject data, jint bytes, jlong window) {
    (void)owner;
    jlong capacity = (*env)->GetDirectBufferCapacity(env, data);
    uint8_t *buffer = (*env)->GetDirectBufferAddress(env, data);
    if (!buffer || bytes < 0 || bytes > capacity || !rattle_entry(buffer, 1, 0, bytes)) {
        jclass error = (*env)->FindClass(env, "java/lang/IllegalArgumentException");
        if (error) (*env)->ThrowNew(env, error, "Invalid Rattle GPU commands");
        return 0;
    }
    return window ? (jint)rattle_entry((uint8_t *)(uintptr_t)window, 11, 0, 0) : 1;
}

// Scheduled on Android's main Looper. Only the Runnable survives across vsync,
// never a pointer to an Activity's native session, EGL state or a JNIEnv.
static JavaVM *vm;
static jmethodID run;
JNIEXPORT jint JNICALL JNI_OnLoad(JavaVM *machine, void *reserved) {
    (void)reserved;
    JNIEnv *env;
    if ((*machine)->GetEnv(machine, (void **)&env, JNI_VERSION_1_6) != JNI_OK) return JNI_ERR;
    jclass task = (*env)->FindClass(env, "java/lang/Runnable");
    if (!task) return JNI_ERR;
    run = (*env)->GetMethodID(env, task, "run", "()V");
    if (!run) return JNI_ERR;
    vm = machine;
    return JNI_VERSION_1_6;
}

static void frame(long timestamp, void *task) {
    (void)timestamp;
    JNIEnv *env;
    if ((*vm)->GetEnv(vm, (void **)&env, JNI_VERSION_1_6) != JNI_OK) return;
    (*env)->CallVoidMethod(env, task, run);
    (*env)->DeleteGlobalRef(env, task);
}

JNIEXPORT void JNICALL Java_org_oxura_rattle_SceneList_scheduleFrame(JNIEnv *env, jclass cls, jobject task) {
    (void)cls;
    jobject ref = (*env)->NewGlobalRef(env, task);
    if (ref) AChoreographer_postFrameCallback(AChoreographer_getInstance(), frame, ref);
}
