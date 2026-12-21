// SPDX-License-Identifier: Apache-2.0
#include "probe.h"

static int exercise(void) {
    CHECK(send_event(OPEN, 0, 0));
    CHECK(send_event(SAVE, 0, 0) == 77 && session[12] == 1);
    CHECK(word(session+4) == 0xa5 && word(session+8) == 0x80000000);
    for (int i = 0; i < 64; ++i)
        CHECK(session[13+i] == ((UINT64_C(0x80000000000000a5) >> i) & 1 ? 9 : 3));
    return 0;
}
