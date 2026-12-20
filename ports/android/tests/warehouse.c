// SPDX-License-Identifier: Apache-2.0
// Link the APK's two object files to a freestanding test entry for QEMU user mode.
#include <jni.h>
#include <unistd.h>

// The Android .so resolves write in bionic. The freestanding test has no libc.
ssize_t write(int fd, const void *bytes, size_t count) {
    register long result __asm__("x0") = fd;
    register const void *ptr __asm__("x1") = bytes;
    register size_t len __asm__("x2") = count;
    register long nr __asm__("x8") = 64;
    __asm__ volatile("svc #0" : "+r"(result) : "r"(ptr), "r"(len), "r"(nr) : "memory");
    return result;
}

JNIEXPORT jlong JNICALL Java_org_oxura_rattle_RattleActivity_render(
        JNIEnv *, jclass, jobject, jlong, jint, jint);

static jint ship(jint state, jint quantity) {
    return Java_org_oxura_rattle_RattleActivity_render(NULL, NULL, NULL, state, 1, quantity) & 0xffffff;
}

static int exercise(void) {
    const jint opening = 0x0a0804;
    jint after = ship(opening, 3);
    if (after != 0x0d0504 || ship(after, 6) != after) return 1;
    if (ship(opening, 257) != opening || ship(opening, -255) != opening) return 2;

    const int totals[] = {0, 10, 127, 254, 255};
    for (int i = 0; i < 5; ++i) {
        int sent = totals[i];
        for (int held = 0; held < 256; ++held) {
            int state = (sent << 16) | (held << 8) | 19;
            for (int q = 0; q < 256; ++q) {
                int actual = ship(state, q);
                if (q > held || sent + q > 255) {
                    if (actual != state) return 3;
                } else if ((actual & 255) != 19 || ((actual >> 8) & 255) + q != held ||
                           (actual >> 16) != sent + q) return 4;
            }
        }
    }
    return 0;
}

void _start(void) {
    register long code __asm__("x0") = exercise();
    register long exit_nr __asm__("x8") = 93;
    __asm__ volatile("svc #0" : : "r"(code), "r"(exit_nr) : "memory");
    __builtin_unreachable();
}
