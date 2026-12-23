// SPDX-License-Identifier: Apache-2.0
#include <jni.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#ifdef RATTLE_REPORT
#include <android/log.h>
#include <unistd.h>

extern ssize_t __real_write(int, const void *, size_t);
// Keep Bionic's write contract. Android usually discards native stderr.
// Forward the compiler location, not the application-supplied panic payload.
JNIEXPORT ssize_t __wrap_write(int fd, const void *bytes, size_t size) {
    static const char prefix[] = "panicked at ";
    static const char stack[] = "Rattle: stack limit exceeded (64 KiB)\n";
    if (fd == STDERR_FILENO && size == sizeof stack - 1 && !memcmp(bytes, stack, size))
        __android_log_write(ANDROID_LOG_FATAL, "Rattle", stack);
    if (fd == STDERR_FILENO && size > sizeof prefix - 1 && !memcmp(bytes, prefix, sizeof prefix - 1)) {
        const char *text = bytes;
        size_t n = size < 1024 ? size : 1024;
        const char *end = memchr(text, '\n', n);
        __android_log_print(ANDROID_LOG_FATAL, "Rattle", "%.*s", (int)(end ? end - text : (ptrdiff_t)n), text);
    }
    return __real_write(fd, bytes, size);
}
#endif

void *rattle_alloc(size_t size, size_t align) {
    if (align <= _Alignof(max_align_t)) return malloc(size);
    void *block;
    return posix_memalign(&block, align, size) == 0 ? block : NULL;
}

// On failure the old allocation is still owned by the caller. A zero
// requested length must not turn a successful free into a failed realloc.
void *rattle_realloc(void *block, size_t old, size_t size, size_t align) {
    if (align <= _Alignof(max_align_t)) return realloc(block, size ? size : 1);
    void *next = rattle_alloc(size ? size : 1, align);
    if (!next) return NULL;
    memcpy(next, block, old < size ? old : size);
    free(block);
    return next;
}

void rattle_free(void *block) { free(block); }

#ifdef RATTLE_HOT
extern uint64_t rattle_startup(uint8_t *, uint64_t, uint32_t, uint32_t);
__attribute__((visibility("default")))
uint64_t rattle_reload_v1(uint8_t *buffer, uint64_t op, uint32_t token, uint32_t value) {
    return rattle_startup(buffer, op, token, value);
}
#endif

#ifndef NATIVE_ACTIVITY
extern uint64_t rattle_entry(uint8_t *buffer, uint64_t operation, uint32_t token, uint32_t value);

JNIEXPORT jlong JNICALL Java_org_oxura_rattle_RattleActivity_render(
        JNIEnv *env, jclass owner, jobject buffer, jlong operation, jint token, jint value) {
    (void)owner;
    if (!buffer || (*env)->GetDirectBufferCapacity(env, buffer) != 81920) return 0;
    uint8_t *data = (*env)->GetDirectBufferAddress(env, buffer);
    if (!data) return 0;
    return (jlong)rattle_entry(data, (uint64_t)operation, (uint32_t)token, (uint32_t)value);
}
#endif
