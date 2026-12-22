// SPDX-License-Identifier: Apache-2.0
#include "probe.h"

enum { PHONE = (100 << 16) | 327, LARGE = (180 << 16) | 580, SLIDE = 14, RESTORE = 24 };
#define press(key) send_event(PRESS, token_for(key), 0)
#define label(text) memmem(session, frame, text, sizeof(text)-1)

static uint64_t response(unsigned status, const char *json) {
    const size_t n = strlen(json);
    session[0] = 0;
    memcpy(session + 1, &status, 4);
    uint32_t size = n;
    memcpy(session + 5, &size, 4);
    memcpy(session + 9, json, n);
    return send_event(18, 1, n + 9);
}

#define UNITS "\"current_units\":{\"temperature_2m\":\"\\u00b0C\"}"
#define CURRENT "\"current\":{\"time\":\"2026-12-23T08:15\",\"temperature_2m\":-7.5}"
#define REPORT "{" CURRENT "," UNITS "}"

static int exercise(void) {
    CHECK(send_event(OPEN, PHONE, 0) && label("Lake Bled"));
    CHECK(press(18) && label("Cancel sync"));
    for (unsigned i = 0; i < 3; ++i) CHECK(send_event(27, i, 0) == (0x80000001u + (i << 24) + i));
    CHECK(!send_event(27, 3, 0));
    CHECK(response(200, REPORT) && send_event(27, 0, 0) == 0x80000004u);
    CHECK(send_event(16, 4, 0) && label("latitude=31.10"));
    CHECK(send_event(OPEN, PHONE, 0) && press(18) && press(18) && label("Sync all forecasts"));
    for (unsigned i = 0; i < 3; ++i) CHECK(send_event(27, i, 0) == (0x10000000u + (i << 24)));
    CHECK(send_event(OPEN, PHONE, 0) && press(100) && press(11) && label("Trip tools"));
    CHECK(press(61) && send_event(27, 0, 0) == 0x25000065u);
    CHECK(send_event(16, 101, 0) == 2 && session[0] == 2);
    session[0] = 10;
    memcpy(session + 1, "device-1234567890abcdef1234567890abcdef.jpg", 43);
    CHECK(send_event(18, 101, 44) && label("Cover photo updated"));
    CHECK(send_event(SAVE, 0, 0) && send_event(OPEN, PHONE, frame) && label("Trip tools") && label("device-12345678"));
    CHECK(press(63) && send_event(16, 101, 0) == 2 && session[0] == 6);
    session[0] = 2;
    CHECK(send_event(18, 101, 1) && label("Permission denied"));
    CHECK(send_event(STORE, 0, 0) && send_event(OPEN, PHONE, frame) && label("device-12345678"));
    CHECK(send_event(OPEN, PHONE, 0) && label("Lake Bled"));
    CHECK(press(100) && press(14) >> 59 == 5 && label("Cancel request"));
    CHECK(send_event(16, 1, 0) && label("api.open-meteo.com") && label("latitude=46.36"));
    CHECK(response(200, REPORT) && label("-7.5 °C") && label("08:15 UTC"));
    CHECK(press(14) && response(200, "{" CURRENT "," UNITS ",\"v\":[[[[[[[[[[[[[[[\"\\ud834\\udd1e\"]]]]]]]]]]]]]]]}") >> 58 == 1);
    CHECK(press(14) && press(14) >> 61 == 1 && label("Refresh weather"));
    CHECK(press(14) && response(503, REPORT) && label("Update failed") && label("-7.5 °C"));
    const char *invalid[] = {
        REPORT " garbage", "{" CURRENT "," UNITS ",}", "{" CURRENT "," UNITS ",\"cur\\u0072ent\":null}",
        "{" CURRENT "," UNITS ",\"x\":\"\\ud834\"}", "{" CURRENT "," UNITS ",\"x\":01}",
        "{" CURRENT "," UNITS ",\"x\":[[[[[[[[[[[[[[[[0]]]]]]]]]]]]]]]]}",
        "{\"current\":{\"temperature_2m\":5,\"time\":\"now\"}," UNITS "}"
    };
    for (size_t i = 0; i < sizeof invalid / sizeof *invalid; ++i) {
        CHECK(press(14) && response(200, invalid[i]) && label("Update failed") && label("-7.5 °C"));
    }
    CHECK(send_event(STORE, 0, 0) && send_event(OPEN, PHONE, frame) && press(100) && label("-7.5 °C"));
    CHECK(press(9) && press(30) && label("Enter a trip name"));
    CHECK(submit(token_for(22), "  Lake circuit  ") && label("Lake circuit"));
    CHECK(submit(token_for(25), "Meet at 岸\nDay two"));
    CHECK(send_event(SLIDE, token_for(28), 29) && label("Duration: 30 days") && !label("Visited"));
    CHECK(send_event(SAVE, 0, 0) && send_event(OPEN, LARGE, frame) && label("Day two"));
    CHECK(send_event(STORE, 0, 0) && send_event(OPEN, PHONE, frame) && !label("Lake circuit"));
    CHECK(press(41) && label("No trips planned yet"));
    CHECK(press(40) && press(100) && press(9));
    CHECK(submit(token_for(22), "Lake circuit") && submit(token_for(25), "Kayak at sunrise"));
    unsigned save = token_for(30), slide = token_for(28), toggle = token_for(29);
    CHECK(send_event(TOGGLE, toggle, 1) && label("Visited") && !label("Duration:"));
    CHECK(!send_event(TOGGLE, toggle, 0)); // previous token expired
    CHECK(send_event(SLIDE, slide, 0) && label("Duration: 1 day") && !label("Visited"));
    CHECK(send_event(PRESS, save, 0) >> 58 == 1 && label("Visited"));
    CHECK(send_event(25, 0, 0) && label("Save failed. Retry") && label("Lake circuit"));
    CHECK(send_event(SAVE, 0, 0) && send_event(OPEN, PHONE, frame) && label("Save failed. Retry"));
    CHECK(press(17) >> 58 == 1 && !label("Save failed") && label("Lake circuit"));
    CHECK(press(200) && submit(token_for(22), "Discard me") && press(5) && !label("Discard me"));
    CHECK(press(5) && submit(token_for(2), "KAYAK") && label("Lake Bled") && !label("Dolomites"));
    CHECK(press(41) && label("Trips completed: 1") && press(200) && label("Kayak at sunrise"));
    CHECK(submit(token_for(22), "Lake tour") && press(30) && label("Lake tour"));
    CHECK(send_event(STORE, 0, 0) && send_event(OPEN, PHONE, frame) && press(41) && label("Lake tour"));
    CHECK(press(200) && press(31) && press(54) && label("Lake tour"));
    CHECK(press(31) && press(53) && label("No trips planned yet"));
    CHECK(press(40) && press(100));
    char title[65], memo[145];
    memset(title, 'T', 64); title[64] = 0;
    memset(memo, 'M', 144); memo[144] = 0;
    for (int i = 0; i < 256; i++) {
        title[0] = 'A' + i % 26;
        CHECK(press(9) && submit(token_for(22), title) && submit(token_for(25), memo) && press(30));
    }
    CHECK(!token_for(9) && label("Trip limit reached"));
    CHECK(press(13) && token_for(208) && !token_for(200));
    CHECK(press(208) && send_event(SAVE, 0, 0) && send_event(OPEN, PHONE, frame) && label("Delete trip"));
    CHECK(press(31) && press(53) && token_for(9));
    CHECK(send_event(STORE, 0, 0));
    unsigned n = frame;
    CHECK(word(session + 8) == (0xDB010000u | 255) && n <= 65536);
    // Duplicate primary key in the second row. Hot restore must reject
    // the entire table rather than attaching a partial destination index.
    memcpy(session + 12 + 231, session + 12, 4);
    CHECK(send_event(CLOSE, 0, 0) && !send_event(RESTORE, PHONE, n));
    return 0;
}
