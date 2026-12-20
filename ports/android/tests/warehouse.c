// SPDX-License-Identifier: Apache-2.0
#include "probe.h"

static int exercise(void) {
    CHECK(send_event(OPEN, 0, 0));
    CHECK(submit(token_for(1), "3") >> 32 == 1);
    CHECK(submit(token_for(1), "6") && send_event(SAVE, 0, 0) == 10);
    CHECK(session[4] == 4 && session[5] == 5 && session[6] == 13 && session[7] == 2 && session[9] == 3);
    const char *invalid[] = { "257", "-255", "", "9x", "4294967297" };
    for (int i = 0; i < 5; ++i) {
        CHECK(send_event(OPEN, 0, frame) >> 32 == 0);
        CHECK(submit(token_for(1), invalid[i]) && send_event(SAVE, 0, 0) == 10);
        CHECK(session[5] == 5 && session[6] == 13 && session[7] == 1 && session[9] == 3);
    }
    // Seed stock through the snapshot format, then exercise the real field, parser and reducer.
    const int totals[] = {0, 10, 127, 254, 255};
    for (int i = 0; i < 5; ++i) {
        int sent = totals[i];
        for (int held = 0; held < 256; ++held) {
            for (int q = 0; q < 256; ++q) {
                session[4] = 19;
                session[5] = held;
                session[6] = sent;
                session[7] = session[8] = 0;
                CHECK(send_event(OPEN, 0, 9) >> 32 == 0);
                char digits[] = {'0' + q / 100, '0' + q / 10 % 10, '0' + q % 10, 0};
                CHECK(submit(token_for(1), digits + (q < 100) + (q < 10)));
                CHECK(send_event(SAVE, 0, 0));
                CHECK(session[4] == 19);
                if (!q || q > held || sent + q > 255) {
                    CHECK(session[5] == held && session[6] == sent && session[8] == 0);
                    CHECK(session[7] == (!q ? 1 : q > held ? 2 : 3));
                } else {
                    CHECK(session[5] + q == held && session[6] == sent + q && session[7] == 0);
                    CHECK(session[8] == 1 && session[9] == q);
                }
            }
        }
    }
    return 0;
}
