// SPDX-License-Identifier: Apache-2.0
// The APK's model objects linked with static Bionic, independent of the Android UI.
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t rattle_entry(uint8_t *, uint64_t, uint32_t, uint32_t);
enum { OPEN, PRESS, TOGGLE, SUBMIT, SAVE, CLOSE, CONFIG, STORE, CHANGE, DATE };
static _Alignas(16) uint8_t session[81920];
static uint32_t frame;
#ifdef RATTLE_COMPARE
// The wire result and any returned scratch bytes, never the live Session
// (allocator addresses and backend-specific representations are private).
static uint64_t trace_event(uint8_t *data, uint64_t op, uint32_t token, uint32_t value) {
    uint64_t result = rattle_entry(data, op, token, value);
    uint32_t n = result;
    if (op == CONFIG || op == CLOSE || (op >= 10 && op <= 13) || op == 27) n = 0;
    if (n > 65536) __builtin_trap();
    fwrite(&op, sizeof op, 1, stdout);
    fwrite(&token, sizeof token, 1, stdout);
    fwrite(&value, sizeof value, 1, stdout);
#ifdef TIMED_CATALOG
    // Normalize only a decimal duration at the end of a label. The rest
    // of the frame (including tokens, label prefix and reply flags) matters.
    if (op == PRESS && n) {
        uint32_t flags = result >> 32;
        fwrite(&flags, sizeof flags, 1, stdout);
        for (unsigned i = 0; i < n;) {
            if (n - i == 1 && !data[i]) { putchar(0); break; }
            if (n - i < 11) __builtin_trap();
            unsigned len = data[i+9] + 256 * data[i+10];
            unsigned end = i + 11 + len;
            if (end > n) __builtin_trap();
            unsigned prefix = len;
            if (len >= 6 && (!memcmp(data+end-3, " us", 3) || !memcmp(data+end-3, " ns", 3))) {
                unsigned j = end - 3;
                while (j > i+11 && data[j-1] >= '0' && data[j-1] <= '9') --j;
                if (j >= i+13 && j < end-3 && !memcmp(data+j-2, ": ", 2)) prefix = j - (i+11);
            }
            fwrite(data+i, 1, 9, stdout);
            fwrite(&prefix, sizeof prefix, 1, stdout);
            fwrite(data+i+11, 1, prefix, stdout);
            if (prefix < len) fwrite(data+end-3, 1, 3, stdout);
            i = end;
        }
        return result;
    }
#endif
    fwrite(&result, sizeof result, 1, stdout);
    // Job requests and results encode length + 1; WORK writes to its own
    // output half. Never compare uninitialized padding or obsolete input.
    if (op == 16 || op == 17) {
        if (n > 32769) __builtin_trap();
        if (n) fwrite(data + (op == 17 ? 32768 : 0), 1, n - 1, stdout);
    } else fwrite(data, 1, n, stdout);
    return result;
}
#define rattle_entry trace_event
#endif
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
        // Only binding records carry tokens. Motion parameters, geometry and
        // passive panel IDs can all equal a control key on the same page.
        if (word(session + i + 1) == key) {
            switch (session[i] & 127) {
            case 7: case 8: case 9: case 11: case 12: case 14: case 16: case 19:
            case 21: case 22: case 24: case 33: case 34: case 42: case 43:
            case 44: case 45: case 49: case 69:
                return word(session + i + 5);
            }
        }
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
