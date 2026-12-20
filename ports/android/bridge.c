// SPDX-License-Identifier: Apache-2.0
#include <jni.h>
#include <stdint.h>

extern uint64_t rattle_entry(uint8_t *output, uint64_t saved, uint32_t action, uint32_t value);

JNIEXPORT jlong JNICALL Java_org_oxura_rattle_RattleActivity_render(
        JNIEnv *env, jclass owner, jobject buffer, jlong saved, jint action, jint value) {
    (void)owner;
    uint8_t *output = NULL;
    if (buffer) {
        if ((*env)->GetDirectBufferCapacity(env, buffer) < 4096 ||
            !(output = (*env)->GetDirectBufferAddress(env, buffer))) {
            (*env)->ThrowNew(env, (*env)->FindClass(env, "java/lang/IllegalArgumentException"),
                             "Rattle needs a direct buffer of at least 4096 bytes");
            return saved;
        }
    }
    return (jlong)rattle_entry(output, (uint64_t)saved, (uint32_t)action, (uint32_t)value);
}
