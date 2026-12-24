// SPDX-License-Identifier: Apache-2.0
#include <stdint.h>

extern uint64_t rattle_entry(uint8_t *, uint64_t, uint32_t, uint32_t);
extern long protect(void *, unsigned long, int);
__asm__(".globl write; write: mov w8, #64; svc #0; ret\n"
        ".globl protect; protect: mov w8, #226; svc #0; ret");

// Keep the end address fixed against an inaccessible page. Every length
// varies the start alignment without misaligning even one scalar element.
static uint8_t arena[131072] __attribute__((aligned(65536)));
static uint64_t expected[4100];
static const uint8_t widths[] = {1, 1, 1, 2, 4, 8, 1, 1, 1, 2, 4, 8};

static int run(unsigned op, unsigned n, unsigned arg) {
    unsigned width = op < 12 ? widths[op] : 1;
    uint64_t mask = UINT64_MAX >> (64 - 8 * width);
    unsigned cells = n + (op == 12);
    uint8_t *p = arena + 65536 - cells * width;
    for (int i = -32; i < 0; ++i) p[i] = 0x79;
    for (unsigned i = 0; i < cells; ++i) {
        uint64_t x = i * UINT64_C(0x147bceFA3195c3a9);
        if (i % 5 == 1) x = mask;
        if (i % 5 == 3) x = arg;
        expected[i] = x & mask;
        for (unsigned j = 0; j < width; ++j) p[i*width+j] = x >> (8*j);
    }
    uint64_t result = rattle_entry(p, n, op, arg);
    uint64_t want = 0;
    if (op == 0) want = UINT64_MAX - 9;
    if (op == 1) want = n < arg ? arg : n;
    if (op == 2) want = arg;
    if (op == 6) want = UINT32_MAX - 4;
    if (op == 19) want = 23;
    for (unsigned i = 0; i < n; ++i) {
        uint64_t x = expected[i];
        switch (op) {
        case 0: case 1: if (i >= arg) want += x; break;
        case 2: want = (uint8_t)(want + x); break;
        case 3: want += x == arg; break;
        case 4: case 5: want += x; break;
        case 6: want = (uint32_t)(want + (x <= arg)); break;
        case 7: want += x != 0; break;
        case 8: expected[i] += arg; break;
        case 9: expected[i] *= arg; break;
        case 10: expected[i] ^= arg; break;
        case 11: expected[i] -= arg; break;
        case 12: expected[i+1] = (uint8_t)(x + 7); break;
        case 13: want = want + x > 255 ? 255 : want + x; break;
        case 14: if (!(i & 1)) want += x; break;
        case 15: want += x > want; break;
        case 16: if (x > arg) { ++want; expected[i] = 0; } break;
        case 17: expected[i] = arg - x; break;
        case 19: if (i >= arg) { want = x; expected[i] = x + 11; } break;
        }
    }
    if (result != want) return 1;
    for (int i = -32; i < 0; ++i) if (p[i] != 0x79) return 1;
    for (unsigned i = 0; i < cells; ++i)
        for (unsigned j = 0; j < width; ++j)
            if (p[i*width+j] != (uint8_t)(expected[i] >> (8*j))) return 1;
    return 0;
}

static int exercise(void) {
    if (protect(arena + 65536, 65536, 0)) return 99;
    if (TRAP) {
        // The checked addition overflows inside the first possible vector.
        arena[0] = 255;
        arena[1] = 1;
        rattle_entry(arena, 64, 18, 0);
        return 98;
    }
    const unsigned args[] = {0, 3, 255};
    for (unsigned test = 0; test <= 19; ++test) {
        if (test == 18 || (test >= 12 && test < 18) != FALLBACK) continue;
        for (unsigned k = 0; k < 3; ++k) {
            for (unsigned n = 0; n <= 131; ++n)
                if (run(test, n, args[k])) return test + 1;
            for (unsigned n = 4095; n <= 4099; ++n)
                if (run(test, n, args[k])) return test + 1;
        }
    }
    return 0;
}

void _start(void) {
    int status = exercise();
    __asm__ volatile("mov w0, %w0; mov w8, #93; svc #0" :: "r"(status) : "x0", "x8");
}
