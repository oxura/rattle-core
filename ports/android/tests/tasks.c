// SPDX-License-Identifier: Apache-2.0
#include "probe.h"

static int exercise(void) {
    CHECK(send_event(OPEN, 0, 0));
    uint32_t add = token_for(1);
    CHECK(!send_event(TOGGLE, add, 1));
    CHECK(!send_event(SUBMIT, add, 16385));
    CHECK(!submit(add, "\xc0\x80"));
    CHECK(submit(add, "  ") && !token_for(100));
    CHECK(submit(token_for(1), "  Заказать чай  ") >> 32 == 1);
    uint32_t check = token_for(100);
    CHECK(check && !send_event(TOGGLE, check, 2));
    CHECK(!submit(add, "stale"));
    CHECK(send_event(TOGGLE, check, 1) && token_for(2) && token_for(3));
    CHECK(send_event(PRESS, token_for(2), 0) && !token_for(100) && !token_for(3));
    CHECK(send_event(SAVE, 0, 0));
    CHECK(session[4] == 1 && session[6] == 2 && word(session + 7) == sizeof("Заказать чай") - 1);
    CHECK(session[11] == 0xd0 && session[12] == 0x97);
    CHECK(send_event(OPEN, 0, frame) >> 32 == 0 && token_for(2) && !token_for(100));
    CHECK(send_event(PRESS, token_for(2), 0) && token_for(100));
    CHECK(submit(token_for(1), "second") && token_for(101));
    CHECK(send_event(PRESS, token_for(3), 0) && token_for(101) && !token_for(100));
    CHECK(submit(token_for(1), "third") && token_for(100) && token_for(101));
    // Recover from unsupported, truncated, trailing and malformed snapshots, not native bytes.
    for (int i = 0; i < 5; ++i) {
        CHECK(send_event(SAVE, 0, 0));
        uint32_t size = frame;
        if (i == 0) session[0] = 99;
        if (i == 1) --size;
        if (i == 2) ++size;
        if (i == 3) session[11] = 0xff;
        if (i == 4) session[6] = 42;
        CHECK(send_event(OPEN, 0, size) >> 32 == UINT32_MAX && !token_for(100));
        CHECK(submit(token_for(1), "new") >> 32 == 1);
    }
    char title[98];
    for (int i = 0; i < 97; ++i) title[i] = 'a';
    title[97] = 0;
    CHECK(submit(token_for(1), title) >> 32 == 0 && !token_for(101));
    title[96] = 0;
    for (int i = 1; i < 12; ++i) CHECK(submit(token_for(1), title) >> 32 == 1 && token_for(100 + i));
    CHECK(submit(token_for(1), "overflow") >> 32 == 0 && !token_for(112));
    CHECK(send_event(SAVE, 0, 0) && session[5] == 3);
    CHECK(send_event(OPEN, 0, frame) >> 32 == 0 && token_for(111));
    return 0;
}
