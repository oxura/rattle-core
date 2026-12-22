// SPDX-License-Identifier: Apache-2.0
#include <jni.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>

void *rattle_alloc(size_t size, size_t align) {
    if (align <= _Alignof(max_align_t)) return malloc(size);
    void *block;
    return posix_memalign(&block, align, size) == 0 ? block : NULL;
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
