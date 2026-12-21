// SPDX-License-Identifier: Apache-2.0
#include <jni.h>
#include <stdint.h>

extern uint64_t rattle_gpu(uint8_t *, uint64_t, uint32_t, uint32_t);

JNIEXPORT void JNICALL Java_org_oxura_rattle_SceneGpu_submit(
        JNIEnv *env, jclass owner, jobject data, jint bytes, jint vbo) {
    (void)owner;
    jlong capacity = (*env)->GetDirectBufferCapacity(env, data);
    uint8_t *buffer = (*env)->GetDirectBufferAddress(env, data);
    if (!buffer || capacity < 0 || capacity > INT32_MAX || !rattle_gpu(buffer, bytes, vbo, capacity)) {
        jclass error = (*env)->FindClass(env, "java/lang/IllegalArgumentException");
        if (error) (*env)->ThrowNew(env, error, "Invalid Rattle instance buffer");
    }
}
