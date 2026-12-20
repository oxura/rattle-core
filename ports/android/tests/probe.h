// SPDX-License-Identifier: Apache-2.0
// Freestanding QEMU harness for the same AArch64 objects that go into the APK.
#include <stdint.h>
#include <unistd.h>

ssize_t write(int fd, const void *bytes, size_t count) {
    register long result __asm__("x0") = fd;
    register const void *ptr __asm__("x1") = bytes;
    register size_t len __asm__("x2") = count;
    register long nr __asm__("x8") = 64;
    __asm__ volatile("svc #0" : "+r"(result) : "r"(ptr), "r"(len), "r"(nr) : "memory");
    return result;
}

extern uint64_t rattle_entry(uint8_t *, uint64_t, uint32_t, uint32_t);
enum { OPEN, PRESS, TOGGLE, SUBMIT, SAVE };
static _Alignas(16) uint8_t session[32768];
static uint32_t frame;
static uint64_t send_event(int op, uint32_t token, uint32_t value) {
    uint64_t result = rattle_entry(session, op, token, value);
    frame = (uint32_t)result;
    return result;
}

static uint32_t word(const uint8_t *p) {
    return p[0] | (p[1] << 8) | (p[2] << 16) | ((uint32_t)p[3] << 24);
}

static uint32_t token_for(uint32_t key) {
    for (unsigned i = 0; i + 11 <= frame && session[i]; ) {
        if (word(session + i + 1) == key && session[i] != 10) return word(session + i + 5);
        i += 11 + session[i + 9] + 256 * session[i + 10];
    }
    return 0;
}

static uint64_t submit(uint32_t token, const char *s) {
    uint32_t n = 0;
    while (s[n]) { session[n] = s[n]; ++n; }
    return send_event(SUBMIT, token, n);
}

#define CHECK(test) do { if (!(test)) return __LINE__; } while (0)
static int exercise(void);
void _start(void) {
    register long code __asm__("x0") = exercise();
    register long exit_nr __asm__("x8") = 93;
    __asm__ volatile("svc #0" : : "r"(code), "r"(exit_nr) : "memory");
    __builtin_unreachable();
}
