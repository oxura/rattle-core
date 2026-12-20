// SPDX-License-Identifier: Apache-2.0
#include "probe.h"

static uint64_t change(uint32_t token, const char *text) {
    size_t n = strlen(text);
    memcpy(session, text, n);
    return send_event(CHANGE, token, n);
}

static int shows(const char *text) {
    size_t n = strlen(text);
    for (unsigned i = 0; i + 11 <= frame && session[i]; ) {
        unsigned len = session[i + 9] + 256 * session[i + 10];
        if (i + 11 + len > frame) return 0;
        if (len == n && !memcmp(session + i + 11, text, n)) return 1;
        i += 11 + len;
    }
    return 0;
}

#define PRESS_KEY(key) send_event(PRESS, token_for(key), 0)
#define SAVED(result) (((result) >> 58) & 1)
#define CLEARED(result) (((result) >> 32) & 0xffffff)

static int exercise(void) {
    CHECK(send_event(CONFIG, 0, 0) == 1);
    CHECK(send_event(OPEN, 0, 0));
    uint32_t add = token_for(1);
    uint32_t projects = token_for(4);
    CHECK(add && !send_event(TOGGLE, add, 1));
    CHECK(!send_event(SUBMIT, add, 16385) && !send_event(CHANGE, add, 4097));
    CHECK(!submit(add, "\xc0\x80"));
    CHECK(submit(add, "  ") && shows("Enter a task first.") && !token_for(100));
    CHECK(CLEARED(submit(add, "  Заказать чай  ")) == 1 && shows("Заказать чай"));
    CHECK(!shows("New task")); // Body-only invalidation leaves the mounted field and its token live.
    uint32_t check = token_for(100);
    CHECK(check && !send_event(TOGGLE, check, 2));
    uint64_t batch = send_event(TOGGLE | 256, check, 1);
    CHECK(SAVED(batch) && (batch >> 59 & 1) && token_for(2) && token_for(3));
    uint32_t hide = token_for(2);
    unsigned attached = word(session + frame);
    uint8_t stored[256];
    CHECK(attached >= 4 && attached <= sizeof(stored));
    memcpy(stored, session + frame + 4, attached);
    CHECK(send_event(STORE, 0, 0) == attached && !memcmp(stored, session, attached));
    CHECK(!send_event(TOGGLE, check, 0));
    CHECK(send_event(PRESS, hide, 0) && !token_for(100) && !token_for(3));
    CHECK(send_event(SAVE, 0, 0));
    CHECK(send_event(OPEN, 0, frame) >> 32 == 0 && token_for(2) && !token_for(100));
    add = token_for(1);
    CHECK(PRESS_KEY(2) && token_for(100));
    CHECK(submit(add, "second") && token_for(101));
    CHECK(PRESS_KEY(3) && shows("Clear completed tasks?"));
    CHECK(PRESS_KEY(15) && token_for(101) && !token_for(100));
    CHECK(CLEARED(submit(token_for(1), "third")) == 1 && token_for(100) && token_for(101));
    CHECK(PRESS_KEY(400));
    uint32_t due = token_for(11);
    CHECK(due && !submit(add, "stale"));
    CHECK(send_event(DATE, due, 20230229) && shows("Choose a valid date."));
    CHECK(send_event(DATE, token_for(11), 20240229) && shows("Due 2024-02-29"));
    CHECK(send_event(SAVE, 0, 0) && send_event(OPEN, 0, frame) && shows("Due 2024-02-29"));
    CHECK(SAVED(submit(token_for(8), "Deliver")) && shows("Deliver\nDue 2024-02-29"));
    CHECK(PRESS_KEY(4));
    uint32_t name = token_for(7);
    CHECK(name && !send_event(PRESS, projects, 0));
    CHECK(submit(name, "inbox") && shows("That project already exists."));
    CHECK(SAVED(submit(name, "Work")) && shows("Work") && !token_for(100));
    CHECK(PRESS_KEY(5));
    uint32_t query = token_for(6);
    CHECK(change(query, "DELIV") && token_for(400) && !token_for(401));
    CHECK(change(query, "missing") && shows("No matching tasks."));
    CHECK(change(query, "deliv") && PRESS_KEY(400));
    CHECK(PRESS_KEY(10) && PRESS_KEY(701) && shows("Project: Work"));
    uint32_t rename = token_for(8);
    CHECK(PRESS_KEY(12) && shows("Set due date"));
    CHECK(SAVED(submit(rename, "Deliver")) && token_for(6) && shows("Search"));
    CHECK(send_event(STORE, 0, 0));
    uint32_t saved = frame;
    CHECK(send_event(CLOSE, 0, 0) && send_event(CLOSE, 0, 0));
    CHECK(!send_event(PRESS, query, 0));
    // Reopen into the selected project without session-only navigation or search.
    CHECK(send_event(OPEN, 0, saved) && shows("Work") && shows("Deliver") && !token_for(6));
    CHECK(!token_for(101) && !shows("Due 2024-02-29"));
    // Unaligned prefix and suffix lengths around the ARM64 word and SIMD copy boundaries.
    char block[66];
    for (unsigned n = 1; n < sizeof(block); n++) {
        for (unsigned i = 0; i < n; i++) block[i] = 'a' + i % 26;
        block[n] = 0;
        CHECK(send_event(OPEN, 0, 0) && submit(token_for(1), block) && shows(block));
        CHECK(send_event(SAVE, 0, 0) && send_event(OPEN, 0, frame) && shows(block));
    }
    CHECK(send_event(OPEN, 0, 0) && submit(token_for(1), "Needs tea"));
    // Truncation, trailing bytes, unsupported versions, malformed text and tags.
    for (int i = 0; i < 5; ++i) {
        CHECK(send_event(SAVE, 0, 0));
        uint32_t size = frame;
        if (i == 0) session[0] = 99;
        if (i == 1) --size;
        if (i == 2) ++size;
        if (i == 3) session[28] = 0xff;
        if (i == 4) session[18] = 42;
        CHECK(send_event(OPEN, 0, size) >> 32 == UINT32_MAX && !token_for(100));
        CHECK(CLEARED(submit(token_for(1), "new")) == 1);
    }
    CHECK(send_event(SAVE, 0, 0) && send_event(OPEN, 0, frame));
    add = token_for(1);
    char title[162];
    memset(title, 'a', 161);
    title[161] = 0;
    CHECK(CLEARED(submit(add, title)) == 0 && !token_for(101));
    title[160] = 0;
    for (int i = 1; i < 256; ++i) CHECK(CLEARED(submit(add, title)) == 1);
    CHECK(!SAVED(submit(add, "overflow")) && shows("256 tasks saved. Clear completed tasks to add more."));
    CHECK(token_for(109) && !token_for(110) && PRESS_KEY(31) && token_for(110) && !token_for(100));
    CHECK(send_event(SAVE, 0, 0) && frame > 40000);
    CHECK(send_event(OPEN, 0, frame) >> 32 == 0 && token_for(110));
    CHECK(PRESS_KEY(30) && token_for(100));
    return 0;
}
