// SPDX-License-Identifier: Apache-2.0
// The two workers intentionally finish out of order. Compare their results
// and the exact visible ledger against the second compiler, not native structs.
#include "probe.h"

enum { PHONE = (100 << 16) | 327, TABLET = (125 << 16) | 580,
       REQUEST = 16, WORK, DONE, STORE_FAILED = 25, DB_OPEN, COMMAND, ITEM, SELECT };
#define press(key) send_event(PRESS, token_for(key), 0)
#define label(text) memmem(session, frame, text, sizeof(text) - 1)

static int total(void) {
    CHECK(send_event(DB_OPEN, 0, 0));
    uint32_t first = send_event(COMMAND, 0, 0), second = send_event(COMMAND, 1, 0);
    CHECK(first == 1 && second == (1u << 24 | 2));
    for (int id = 2; id; --id) {
        CHECK(send_event(REQUEST, id, 0) == 30001);
        CHECK(send_event(WORK, id, 30000) == 29);
        memcpy(session, session + 32768, 28);
        CHECK(send_event(DONE, id, 28));
    }
    return 0;
}

static int exercise(void) {
    CHECK(send_event(OPEN, PHONE, 0) && label("Checking") && label("$2450.00"));
    // A snapshot starts with the version, two table words, then the first
    // row's id, bucket, u16 length and 250 little-endian amounts.
    CHECK(send_event(SAVE, 0, 0) && frame > 522);
    CHECK(session[20] == 244 && session[21] == 1 && (word(session + 22) & 65535) == 1519);
    static _Alignas(16) uint8_t invalid[81920];
    memcpy(invalid, session, frame);
    invalid[20]--; // short row with the remainder of the snapshot still present
    CHECK(!rattle_entry(invalid, 24, PHONE, frame));
    memcpy(invalid, session, frame);
    invalid[22] = invalid[23] = 0;
    CHECK(!rattle_entry(invalid, 24, PHONE, frame));
    CHECK(!total() && label("$344380.00"));
    CHECK(press(5) && label("$267558.15"));
    CHECK(press(5) && label("$143518.49"));
    CHECK(press(7) && submit(token_for(30), "245001") && press(31) && label("Check the balance"));
    CHECK(submit(token_for(30), "4294967296") && press(31) && label("positive amount"));
    CHECK(submit(token_for(30), "0") && press(31) && label("positive amount"));
    CHECK(submit(token_for(30), "1250") && send_event(SAVE, 0, 0));
    CHECK(frame < 65536 && send_event(OPEN, TABLET, frame) && label("1250"));
    uint32_t confirm = token_for(31);
    CHECK(send_event(PRESS, confirm, 0) && label("$2437.50") && label("$8712.50"));
    CHECK(!send_event(PRESS, confirm, 0)); // stale action cannot repeat the debit
    CHECK(send_event(STORE_FAILED, 0, 0) && label("Not saved"));
    CHECK(press(2) && label("$2437.50") && label("$8712.50"));
    CHECK(press(3) && label("To Checking"));
    CHECK(submit(token_for(30), "1250"));
    CHECK(press(31) && label("$2450.00"));
    CHECK(press(4) && label("30000 purchases"));
    uint32_t search = token_for(13);
    CHECK(send_event(ITEM, 29999, 72) && label("#30000") && label("$76.00"));
    CHECK(submit(search, "TAXI") && label("3750 purchases"));
    CHECK(press(21) && label("No purchases"));
    CHECK(press(22) && label("3750 purchases"));
    CHECK(submit(token_for(13), "") && label("7500 purchases"));
    CHECK(press(20) && send_event(SELECT, 0, 0) && label("Purchase #1"));
    CHECK(submit(token_for(30), "65536") && press(31) && label("65535 cents"));
    CHECK(submit(token_for(30), "1518") && press(31) && label("30000 purchases"));
    CHECK(press(1) && label("$2450.01") && label("$143518.48"));
    CHECK(send_event(STORE, 0, 0) && frame < 65536 && send_event(OPEN, PHONE, frame));
    CHECK(label("$2450.01") && !total() && press(5) && press(5) && label("$143518.48"));
    CHECK(press(4) && send_event(ITEM, 0, 72) && label("$15.18"));
    return 0;
}
