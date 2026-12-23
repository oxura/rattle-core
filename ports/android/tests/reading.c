// SPDX-License-Identifier: Apache-2.0
#include "probe.h"

enum { PHONE = (100 << 16) | 327, PATCH_SAVE = 5 };

static int progress(void) {
    for (unsigned i = 0; i + 11 <= frame && session[i]; ) {
        unsigned len = session[i+9] + 256 * session[i+10];
        if (session[i] == 51 && len == 8 && i+19 <= frame) return word(session+i+11) & 65535;
        i += 11 + len;
    }
    return -1;
}

static int exercise(void) {
    CHECK(send_event(OPEN, PHONE, 0) && progress() == 0);
    uint32_t editor = token_for(3), read = token_for(5), reset = token_for(6);
    CHECK(submit(editor, "The Left Hand of Darkness") >> 58 == PATCH_SAVE);
    CHECK(progress() < 0 && !token_for(5) && !token_for(6));
    CHECK(!submit(editor, "Lost update"));
    for (int i = 1; i <= 6; ++i) {
        CHECK(send_event(PRESS, read, 0) >> 58 == PATCH_SAVE && progress() == i*100/6);
        CHECK(!token_for(3) && !token_for(6));
        unsigned next = token_for(5);
        CHECK(next && !send_event(PRESS, read, 0));
        read = next;
    }
    CHECK(send_event(PRESS, reset, 0) >> 58 == PATCH_SAVE && progress() == 0);
    CHECK(send_event(STORE, 0, 0) && send_event(OPEN, PHONE, frame));
    CHECK(memmem(session, frame, "The Left Hand of Darkness", 25));
    CHECK(submit(token_for(3), "") >> 58 == PATCH_SAVE);
    CHECK(send_event(STORE, 0, 0) && send_event(OPEN, PHONE, frame));
    CHECK(memmem(session, frame, "Add a book", 10));
    CHECK(!memmem(session, frame, "Darkness", 8));
    // Language is host configuration, not persisted state. A patch and a
    // strict reattachment both use the active locale.
    const uint64_t ru = (uint64_t)word((const uint8_t *)"ruRU") << 32;
    frame = (uint32_t)rattle_entry(session, ru | OPEN, PHONE, 0);
    CHECK(frame && memmem(session, frame, "Чтение", sizeof "Чтение" - 1));
    CHECK(send_event(PRESS, token_for(5), 0) && memmem(session, frame, "5 минут", sizeof "5 минут" - 1));
    CHECK(memmem(session, frame, "Добавить 5 минут", sizeof "Добавить 5 минут" - 1));
    CHECK(send_event(SAVE, 0, 0));
    unsigned saved = frame;
    CHECK(send_event(CLOSE, 0, 0));
    const uint64_t ar = (uint64_t)word((const uint8_t *)"arEG") << 32;
    frame = (uint32_t)rattle_entry(session, ar | 24, PHONE | (1u << 30), saved);
    CHECK(frame && memmem(session, frame, "سجل القراءة", sizeof "سجل القراءة" - 1));
    CHECK(memmem(session, frame, "أضف 5 دقائق", sizeof "أضف 5 دقائق" - 1));
    frame = (uint32_t)rattle_entry(session, ru | 31, PHONE, 0);
    CHECK(frame && memmem(session, frame, "5 минут", sizeof "5 минут" - 1));
    return 0;
}
