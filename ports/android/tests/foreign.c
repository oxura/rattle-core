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
