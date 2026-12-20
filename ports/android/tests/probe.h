// SPDX-License-Identifier: Apache-2.0
// The APK's AArch64 objects, linked with the NDK's static libc for QEMU.
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t rattle_entry(uint8_t *, uint64_t, uint32_t, uint32_t);
enum { OPEN, PRESS, TOGGLE, SUBMIT, SAVE, CLOSE, CONFIG, STORE, CHANGE, DATE };
static _Alignas(16) uint8_t session[81920];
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
int main(void) {
    int result = exercise();
    if (result) fprintf(stderr, "probe failed at line %d\n", result);
    send_event(CLOSE, 0, 0);
    return result;
}
