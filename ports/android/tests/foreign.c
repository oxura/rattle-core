// SPDX-License-Identifier: Apache-2.0
#include <stdint.h>
#include <stddef.h>

uint8_t *seven(uint8_t *p, int8_t b, uint16_t c, int32_t d, uint64_t e, size_t f, uint64_t g) {
    if (b != -5 || c != 60000 || d != -123456 || e != 0x100000001 || f != 9 || g != 0x200000003)
        return NULL;
    *p = 42;
    return p;
}

uint64_t eight(uint32_t a, uint64_t b, int32_t c, uint64_t d, uint32_t e, uint64_t f, int64_t g, uint64_t h) {
    if (a != 1 || b != 2 || c != -3 || d != 4 || e != 5 || f != 6 || g != -0x100000002) return 0;
    return h;
}

double mix(float a, uint64_t b, double c, int32_t d, float e, uint32_t f, double g, int64_t h,
           float i, double j, float k, float l, double m, float n, int64_t o, int64_t p) {
    if (a != 0.5 || b != 0x100000001 || c != -0.25 || d != -4 || e != 5.5 || f != 6 ||
        g != 7.25 || h != -8 || i != 9.5 || j != 10.25 || k != 11.5 || l != 12.5 ||
        m != -13.25 || n != 14.5 || o != 15 || p != -16) return 0;
    return j + i;
}

float scale(float factor, float value) { return factor * value; }

// SysV extends narrow C arguments according to their declared signedness.
int16_t narrow(int8_t a, uint8_t b, int16_t c, uint16_t d) {
    return (a == -86 && b == 212 && c == -30042 && d == 60042) ? -31111 : 0;
}

uint64_t last(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e,
              uint64_t f, uint64_t g, uint64_t h, const uint8_t *p) {
    if (a != 1 || b != 2 || c != 3 || d != 4 || e != 5 || f != 6 || g != 7 || h != 8) return 0;
    return 0x100000000 + *p;
}
