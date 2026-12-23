// SPDX-License-Identifier: Apache-2.0
// Compare both ARM64 compilers at the actual application boundary. Supply
// the empty-page reply here; database_forma.c exercises the real database.
#include "probe.h"

enum { PHONE = (100 << 16) | 327, TABLET = (150 << 16) | 580, DB_OPEN = 26, COMMAND = 27 };
#define press(key) send_event(PRESS, token_for(key), 0)
#define label(text) memmem(session, frame, text, sizeof(text) - 1)

static int exercise(void) {
    CHECK(send_event(OPEN, PHONE, 0) && send_event(DB_OPEN, 0, 0));
    CHECK(send_event(COMMAND, 0, 0) == 0x44000001);
    unsigned n = send_event(16, 1, 0) - 1;
    CHECK(n > 36 && n < 8192 && session[23] == 0);
    uint32_t size = n - 36;
    memmove(session + 13, session + 36, size);
    memset(session, 0, 13);
    session[1] = 1;
    memcpy(session + 9, &size, 4);
    session[size + 13] = 6;
    memset(session + size + 14, 0, 97);
    CHECK(send_event(18, 1, size + 111) && label("USD 0.00"));
    CHECK(press(42) && label("JPY 0") && !label("JPY 0.00"));
    CHECK(press(7) && submit(token_for(35), "20230229") && press(31) && label("does not exist"));
    CHECK(submit(token_for(35), "20240229") && submit(token_for(30), "1"));
    CHECK(press(31) && label("Check available funds"));
    CHECK(press(1) && press(8) && submit(token_for(34), "Paycheck"));
    CHECK(submit(token_for(35), "20240229") && submit(token_for(30), "2000"));
    CHECK(send_event(SAVE, 0, 0) && frame < 512 && send_event(OPEN, TABLET, frame));
    CHECK(send_event(DB_OPEN, 0, 0) && send_event(16, 1, 0) == 37);
    memset(session, 0, size + 111);
    session[1] = 1;
    memcpy(session + 9, &size, 4);
    session[size + 13] = 6;
    CHECK(send_event(18, 1, size + 111) && label("Paycheck"));
    uint32_t confirm = token_for(31);
    CHECK(send_event(PRESS, confirm, 0) && !send_event(PRESS, confirm, 0));
    CHECK(send_event(16, 2, 0) > size && session[23] == 4 && word(session + 12) == 1);
    session[0] = 1;
    CHECK(send_event(18, 2, 1) && label("Ledger changed"));
    return 0;
}
