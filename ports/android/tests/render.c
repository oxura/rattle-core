// SPDX-License-Identifier: Apache-2.0
// Replay production Rattle frames and image-cache requests at the platform
// boundaries. No JNI decoder or graphics driver is involved in these counts.
#include <assert.h>
#include <stdio.h>
#include <time.h>
#include "../images.c"

static struct images cache = {.frame = 1, .budget = 1 << 20,
                             .lock = PTHREAD_MUTEX_INITIALIZER, .work = PTHREAD_COND_INITIALIZER};
static unsigned textures[PHOTO_SLOTS], photo_bytes;

// Account for allocations crossing the actual Rattle allocator boundary,
// independently of texture traffic or work done by the C test harness.
static unsigned allocs, frees, resizes;
extern void *__real_rattle_realloc(void *, size_t, size_t, size_t);
void *__wrap_rattle_realloc(void *block, size_t old, size_t size, size_t align) {
    ++resizes;
    return __real_rattle_realloc(block, old, size, align);
}
extern void *__real_rattle_alloc(size_t, size_t);
extern void __real_rattle_free(void *);
void *__wrap_rattle_alloc(size_t size, size_t align) {
    void *p = __real_rattle_alloc(size, align);
    if (p) ++allocs;
    return p;
}
void __wrap_rattle_free(void *p) {
    if (p) ++frees;
    __real_rattle_free(p);
}
struct images *__wrap_rattle_images(struct host *h) { assert(h->engine); return &cache; }
void __wrap_rattle_images_close(struct images *c) { assert(c == &cache); }

int32_t rattle_vk_photo(void *ctx, unsigned slot, unsigned w, unsigned h, const void *pixels) {
    assert(ctx == &cache && slot < PHOTO_SLOTS);
    textures[slot] = *(const uint8_t *)pixels;
    photo_bytes += w * h * 4;
    return 1;
}

void rattle_vk_release_photo(void *ctx, unsigned slot) {
    assert(ctx == &cache && slot < PHOTO_SLOTS && textures[slot]);
    textures[slot] = 0;
}

static void decoded(struct photo *p) {
    p->state = READY;
    p->width = p->height = 128;
    p->rgba = calloc(128 * 128, 4);
    *(uint8_t *)p->rgba = p->path[7];
    notify(&cache);
}

// Move a full viewport by one tile. Finish each decode between frames;
// slot eviction, pinning, cache hits and pixel uploads run in images.c.
static unsigned tiles(unsigned first) {
    unsigned cold = 0;
    for (unsigned i = 0; i < PHOTO_SLOTS; i++) {
        uint8_t id = first + i;
        uint32_t t = rattle_photo(&cache, (uintptr_t)&cache, &id, 1);
        assert(rattle_photo(&cache, (uintptr_t)&cache, &id, 1) == t);
        if (!t) ++cold;
        else assert(t <= PHOTO_SLOTS && textures[t-1] == id);
    }
    uint8_t overflow = first + PHOTO_SLOTS;
    assert(rattle_photo(&cache, (uintptr_t)&cache, &overflow, 1) == UINT64_MAX);
    rattle_images_presented(&cache);
    for (unsigned i = 0; i < PHOTO_SLOTS; i++) {
        struct photo *p = &cache.photos[i];
        if (p->state == QUEUED) decoded(p);
    }
    return cold;
}

// At a scrolling edge, all GPU slots were used last frame. A decoded
// hint has to wait for present; no decoder will run again to wake us.
static void deferred_ready(void) {
    eventfd_t wakes;
    assert(!eventfd_read(cache.ready, &wakes) && wakes == 2); // one per cold set
    uint8_t id = 18;
    assert(!rattle_photo(&cache, (uintptr_t)&cache, &id, PHOTO_HINT | 1));
    struct photo *hint = &cache.photos[PHOTO_SLOTS];
    assert(hint->state == QUEUED);
    decoded(hint);
    assert(eventfd_read(cache.ready, &wakes) < 0 && errno == EAGAIN);
    assert(!rattle_photo(&cache, (uintptr_t)&cache, &id, 1));
    for (uint8_t i = 1; i < PHOTO_SLOTS; i++) assert(rattle_photo(&cache, (uintptr_t)&cache, &i, 1));
    assert(cache.waiting == 1 && hint->state == READY);
    rattle_images_presented(&cache);
    assert(!eventfd_read(cache.ready, &wakes) && wakes == 1);
    assert(hint->state == EMPTY && rattle_photo(&cache, (uintptr_t)&cache, &id, 1) >> 32 == 1);
    rattle_images_presented(&cache);
}

static uint8_t wire[65536];
static unsigned length;
static void record(uint8_t kind, uint32_t x, uint32_t size, const void *payload, uint16_t n) {
    assert(length + 11 + n <= sizeof wire);
    uint8_t *p = wire + length;
    *p = kind;
    memcpy(p + 1, &x, 4);
    memcpy(p + 5, &size, 4);
    memcpy(p + 9, &n, 2);
    if (n) memcpy(p + 11, payload, n);
    length += 11 + n;
}

// Positive = photo ID, negative = label ID, zero = shape,
// -1000/-1001 = shadows, -2000 = exact color and translated y.
static int order[1024];
static unsigned total, drawn, batches, stream_bytes, mask_bytes, label, uv[600], raster_calls;
static unsigned captured, replayed, instance_bytes, instances, backdrops;
static struct { unsigned count; uint32_t words[512 * 10]; } slots[9];
static struct { uint32_t color; int y; } marker[1024];

static void expect(uint32_t color, int y) {
    assert(total < sizeof order / sizeof *order);
    marker[total].color = color;
    marker[total].y = y;
    order[total++] = -2000;
}
static void shape(unsigned x, unsigned y, unsigned w, unsigned h, uint32_t color, uint32_t effect) {
    uint32_t material[] = {color, color, effect};
    record(32, y << 16 | x, h << 16 | w, material, sizeof material);
}
static void brush(unsigned x, unsigned y, unsigned w, unsigned h, uint32_t end, uint32_t effect) {
    uint8_t payload[13];
    uint32_t stops[] = {0xff2468ac, end};
    memcpy(payload, stops, 8);
    payload[8] = 1;
    memcpy(payload + 9, &effect, 4);
    record(60, y << 16 | x, h << 16 | w, payload, sizeof payload);
}
static void panel(void) {
    length = 0;
    total = 1; // stationary page background
    record(35, 0, 1, NULL, 0);
    record(23, 1, 0, NULL, 0);
    record(25, 580, 640, NULL, 0);
}
static void photo(unsigned id) {
    uint8_t payload[] = {4,0,0,0, 1,0,0,0, id};
    record(50, 0, 16 << 16 | 16, payload, sizeof payload);
    order[total++] = id;
}
static void caption(unsigned id, unsigned x, unsigned y, unsigned h) {
    char buf[32];
    int n = snprintf(buf, sizeof buf, "tile:%03u", id);
    record(26, y << 16 | x, h << 16 | 50, buf, n);
}
static void text(unsigned id) {
    caption(id, 0, 0, 16);
    order[total++] = -(int)id;
}

uint64_t rattle_model(uint8_t *data, uint64_t op, uint32_t a, uint32_t b) {
    if (op == 6) return 2;
    if (op == 5 || op == 10) return 0;
    if (op == 11) return (1ull << 32) | (400 - ((uint32_t *)data)[1]); // scroll delta
    if (op == 18) {
        memcpy(data, wire, length);
        return (1ull << 60) | length; // PATCH
    }
    assert(op == 0 && a && !b);
    memcpy(data, wire, length);
    return length;
}
void *rattle_assets(struct host *h) { return h->app; }
int64_t rattle_snapshot(struct host *h, int mode, unsigned size, unsigned scroll) {
    assert(h->model && !mode && !size && !scroll);
    return 0;
}
bool rattle_edit(struct host *, uint32_t, const uint8_t *, uint32_t, const uint8_t *, uint32_t,
                 uint32_t, uint32_t, const int32_t *) { abort(); }
unsigned rattle_schedule(struct host *h, unsigned id, unsigned n) { assert(h->engine && !id && !n); return 1; }
uint64_t rattle_mask(struct host *h, const uint8_t *s, uint32_t n, uint32_t style, int width) {
    assert(h->engine && (!style || style == 512) && width == 50 && n == 8 && !memcmp(s, "tile:", 5));
    ++raster_calls;
    label = (s[5]-'0') * 100 + (s[6]-'0') * 10 + s[7]-'0';
    return (label == 599 ? 600 : 8) << 16 | 22;
}
int rattle_upload(struct host *h, uint64_t texture, int x, int y) {
    assert(h->engine && texture == (uintptr_t)&cache && label < 600);
    uv[label] = (y+1) << 16 | (x+1);
    mask_bytes += 24 * (label == 599 ? 602 : 10);
    return 1;
}

void *rattle_vk_prepare(void) { return &cache; }
int32_t rattle_vk_open(void *ctx, struct host *h) { return ctx == &cache && h->engine; }
int32_t rattle_vk_detach(void *ctx) { return ctx == &cache; }
void rattle_vk_close(void *ctx) { assert(ctx == &cache); }
static unsigned age;
static struct { uint32_t active, x, bottom, w, h; } repair;
uint32_t rattle_vk_age(void *ctx) { assert(ctx == &cache); return age; }
uint64_t rattle_vk_present(void *ctx) {
    assert(ctx == &cache && drawn == (repair.active && !repair.w ? 0 : total));
    drawn = 0;
    return 1;
}
static float scalar(uint32_t bits) {
    float f;
    memcpy(&f, &bits, sizeof f);
    return f;
}

uint64_t rattle_vk_submit(void *ctx, const uint32_t *p, uint32_t bytes) {
    assert(ctx == &cache && bytes >= 28);
    memcpy(&repair, p, sizeof repair);
    stream_bytes += bytes;
    for (p += 7, bytes -= 28; bytes; p += 3 + p[2]/4) {
        assert(bytes >= 12 && p[2] <= bytes-12);
        bytes -= 12 + p[2];
        if (*p == 4) memset(uv, 0, sizeof uv);
        if (*p == 13) {
            assert(p[2] == 24 * 4 && drawn == 2);
            ++backdrops;
            continue;
        }
        if (*p < 9) { assert(*p <= 6); continue; }
        ++batches;
        const uint32_t *q = p + 3;
        unsigned count = p[2] / 40;
        float delta = 0;
        if (*p == 11) {
            assert(p[1] < 9 && p[2] == 8 && p[3] && p[3] == slots[p[1]].count);
            q = slots[p[1]].words;
            count = p[3];
            delta = scalar(p[4]);
            ++replayed;
        } else {
            assert(*p == 9 || *p == 10 || *p == 12);
            assert(count && count <= 512 && !(p[2] % 40));
            instance_bytes += p[2];
            if (*p == 10) {
                assert(p[1] < 9);
                slots[p[1]].count = count;
                memcpy(slots[p[1]].words, q, p[2]);
                ++captured;
            }
        }
        instances += count;
        for (unsigned i = 0; i < count; ++i, q += 10) {
            assert(drawn < total);
            // Only the first instance of slot zero is stationary.
            float y = scalar(q[1]) + (p[1] || i ? delta : 0);
            if (!drawn) assert(y == 0);
            int id = order[drawn++];
            if (id == -2000) {
                assert(q[6] == marker[drawn-1].color && y == marker[drawn-1].y);
            } else if (id > 0) {
                assert(*p == 12 && p[1] && p[1] <= PHOTO_SLOTS && textures[p[1]-1] == (unsigned)id);
                assert(q[8] == 0x40800000 && q[9] == 0xbf800000); // radius 4, photo sampling
            } else if (id == -1000) assert(q[9] == 0x40000000); // softness 2
            else if (id == -1001) assert(q[5] >> 16 == 65535 && q[9] == 0x40800000);
            else if (id < 0) assert(q[4] && q[4] == uv[-id] && q[5] == ((id == -599 ? 600u : 8u) << 16 | 22));
            else assert(!q[5] && !q[9]);
        }
    }
    return 1;
}

static struct host host = {.width = 628, .height = 720, .dpi = 160, .font = 100, .other = -1};
static void event(unsigned op, unsigned a) { assert(rattle_entry((uint8_t *)&host, op, a, 0) == 1); }
static void show(void) {
    wire[length++] = 0;
    if (!host.engine) {
        host.model = malloc(sizeof wire);
        host.engine = malloc(rattle_entry(NULL, 0, 0, 0));
        event(1, 0);
        event(4, 0);
        assert(rattle_entry((uint8_t *)&host, 2, 0, 0) == 3);
        event(6, 0);
    } else {
        memcpy(host.model, wire, length);
        event(19, length);
        event(6, 0);
    }
}

static void patch(void) {
    wire[length++] = 0;
    assert(rattle_entry((uint8_t *)&host, 16, 1, 0) == 3);
    event(6, 0);
}
static void scroll(int dy) {
    assert(rattle_entry((uint8_t *)&host, 10, 150, 400) == 3);
    assert(rattle_entry((uint8_t *)&host, 11, 150, 400 - dy) == 3);
    assert(rattle_entry((uint8_t *)&host, 13, 0, 0) == 3);
    event(6, 0);
}

static void moving(unsigned x) {
    panel();
    photo(2);
    uint32_t paint[] = {0x80102030, 0xff405060, 3};
    record(32, 100 << 16 | x, 20 << 16 | 20, paint, sizeof paint);
    order[total++] = 0;
    show();
}

static void shadow(unsigned x) {
    panel();
    photo(2);
    uint32_t effect[] = {0x88001122, 4 << 16 | 2, (uint32_t)(uint16_t)-8 << 16 | (uint16_t)-26, 2};
    record(61, 100 << 16 | x, 20 << 16 | 20, effect, sizeof effect);
    order[total++] = -1001;
    // Fully transparent stops must not cost a second instance.
    uint32_t clear[] = {0x00ffffff, 0x00112233, 2};
    record(32, 100 << 16 | x, 20 << 16 | 20, clear, sizeof clear);
    show();
}

static void damage(void) {
    host.left = 5;
    host.bottom = 7;
    age = 1;
    moving(10);
    assert(!repair.active); // inset / target change
    moving(40);
    // Row starts at (24, 12). Include both old and new bounds and account
    // for the bottom-origin repair box and the window's safe-area offset.
    assert(repair.active && repair.x <= 39 && repair.x + repair.w >= 89);
    assert(repair.bottom <= 595 && repair.bottom + repair.h >= 615);
    assert(repair.w < 60 && repair.h < 30);
    moving(100);
    age = 3;
    moving(150);
    assert(repair.active && repair.x <= 39 && repair.x + repair.w >= 199 && repair.h < 30);
    printf("Age 3, moving 20x20 overlay: repair %ux%u of %ux%u\n", repair.w, repair.h, host.width, host.height);
    age = 5;
    event(6, 0);
    assert(!repair.active); // older than the damage history
    age = 1;
    panel();
    photo(2);
    show();
    assert(repair.active && repair.x <= 179 && repair.x + repair.w >= 199 && repair.w < 30);
    event(6, 0);
    assert(repair.active && !repair.w && !repair.h);
    // An unchanged texture handle is not proof of unchanged pixels.
    for (unsigned i = 0; i < PHOTO_SLOTS; ++i) {
        if (textures[i] == 2) decoded(&cache.photos[i]);
    }
    photo_bytes = 0;
    event(6, 0);
    assert(!repair.active && photo_bytes == 128 * 128 * 4);
    event(6, 0);
    assert(repair.active && !repair.w); // this image already has the upload
    age = 3;
    event(6, 0);
    assert(!repair.active); // older images still need the uploaded pixels
    age = 1;
    shadow(40);
    shadow(120);
    assert(repair.active && repair.x <= 30 && repair.x + repair.w >= 156);
    assert(repair.bottom <= 590 && repair.bottom + repair.h >= 636);
    assert(repair.w < 140 && repair.h < 55);
    age = 0;
}

static void occlusion(void) {
    panel();
    shape(16, 16, 20, 20, 0xffaa1100, 0);
    brush(0, 0, 120, 80, 0xfe345678, 0);
    expect(0xffaa1100, 28); // translucent gradient stop
    expect(0xff2468ac, 12);
    show();

    panel();
    shape(16, 16, 20, 20, 0xffaa1100, 0);
    brush(0, 0, 120, 80, 0xff345678, 2 << 16);
    expect(0xffaa1100, 28); // outline, not an opaque fill
    expect(0xff2468ac, 12);
    show();

    panel();
    shape(2, 2, 8, 8, 0xff112233, 0);
    shape(30, 16, 20, 20, 0xffaa1100, 2 << 16);
    uint32_t shadow[] = {0x88001122, 4 << 16 | 2, (uint16_t)-40, 2};
    record(61, 24 << 16 | 32, 16 << 16 | 16, shadow, sizeof shadow);
    brush(0, 0, 120, 80, 0xff345678, 40);
    expect(0xff112233, 14); // corner is not inside the round panel
    order[total++] = -1000; // the covered caster's shadow escapes
    order[total++] = -1001; // signed offset extends past the left edge
    expect(0xff2468ac, 12);
    show();

    panel();
    caption(5, 25, 3, 2); // the eight-pixel mask extends above the opaque interior
    caption(6, 25, 20, 16);
    shape(0, 0, 100, 48, 0xff112233, 0);
    order[total++] = -5;
    expect(0xff112233, 12);
    show();

    panel();
    shape(30, 16, 20, 20, 0xffaa1100, 0);
    uint32_t blur = 12 << 16;
    record(59, 0, 80 << 16 | 180, &blur, sizeof blur);
    shape(40, 16, 20, 20, 0xff00aa11, 0);
    brush(0, 0, 120, 80, 0xff345678, 0);
    expect(0xffaa1100, 28); // required by the intervening backdrop
    expect(0xff2468ac, 12);
    show();
    assert(backdrops == 1);

    panel();
    shape(30, 16, 20, 20, 0xffaa1100, 0);
    brush(0, 0, 120, 80, 0xff345678, 0);
    expect(0xff2468ac, 12);
    show();
    length = 0;
    total = 1;
    record(53, 0, 640 << 16 | 580, NULL, 0);
    record(54, 128 << 16 | 100, 0, NULL, 0);
    record(23, 1, 0, NULL, 0);
    record(25, 580, 640, NULL, 0);
    shape(30, 16, 20, 20, 0xffaa1100, 0);
    brush(0, 0, 120, 80, 0xff345678, 0);
    expect(0x80aa1100, 28); // the patch faded the whole row
    expect(0x802468ac, 12);
    patch();
    event(6, 0);
}

static void covered_text(void) {
    host.height = 2400;
    length = 0;
    total = 1;
    record(35, 0, 5, NULL, 0);
    record(23, 1, 0, NULL, 0);
    record(25, 580, 2352, NULL, 0);
    for (unsigned i = 0; i < 24; ++i) {
        uint32_t type[] = {0xff123456, 9};
        char caption[24];
        memcpy(caption, type, sizeof type);
        snprintf(caption + 8, 16, "tile:%03u", i + 501);
        record(39, (1060 + i/6*50) << 16 | (32 + i%6*85), 16 << 16 | 50, caption, 16);
    }
    brush(0, 0, 580, 2352, 0xffabcdef, 12);
    expect(0xff2468ac, 12);
    raster_calls = mask_bytes = instances = 0;
    show();
    printf("Opaque sheet, 24 cold captions: %u instances, %u raster calls, %u mask bytes\n",
           instances, raster_calls, mask_bytes);
    assert(instances == 2 && !raster_calls && !mask_bytes);
    host.height = 720;
}

static void expected_cards(int scroll_y) {
    total = 1;
    for (int i = 0; i < 18; i++) {
        int top = 12 + 96*i - scroll_y;
        if (top >= 720 || top + 96 <= 0) continue;
        expect(0xff2468ac, top + 10);
        for (int j = 0; j < 12; j++) expect(0xff220000 + 32*i + j, top + 64);
        order[total++] = -(10 + i);
    }
}

static void cards(void) {
    length = 0;
    record(35, 0, 6, NULL, 0);
    for (unsigned i = 0; i < 18; ++i) {
        if (!(i % 6)) record(52, i/6 + 1, 0, NULL, 0);
        record(23, 10 + i, 0, NULL, 0);
        record(25, 580, 96, NULL, 0);
        // A sheet covers the chart and its title, not the footer.
        for (unsigned j = 0; j < 24; ++j)
            shape(40 + j%12*32, 20 + j/12*14, 18, 8, 0xff110000 + 32*i + j, 2);
        caption(100 + i, 430, 18, 16);
        brush(16, 10, 478, 44, 0xff345678, 4);
        for (unsigned j = 0; j < 12; ++j) shape(96 + j*36, 64, 24, 8, 0xff220000 + 32*i + j, 2);
        caption(10 + i, 20, 60, 16);
    }
    expected_cards(0);
    show();
    captured = replayed = instances = instance_bytes = stream_bytes = 0;
    clock_t start = clock();
    for (int i = 1; i <= 120; i++) {
        expected_cards(2*i);
        scroll(2);
    }
    printf("18 layered cards, 120 scroll frames: %u captures, %u replays, %u instances, "
           "%u streamed instance bytes, %u command bytes, %ld QEMU CPU us/frame\n",
           captured, replayed, instances, instance_bytes, stream_bytes,
           (long)((clock() - start) * 1000000 / CLOCKS_PER_SEC / 120));
    assert(captured && replayed > 200 && instance_bytes < 30000);
    // Traverse the same visibility boundaries in reverse.
    for (int i = 119; i >= 0; i--) {
        expected_cards(2*i);
        scroll(-2);
    }
}

static void expected_chart(int scroll_y) {
    total = 1;
    for (int i = 0; i < 620; i++) expect(0xff001000 + i, 20 + i/25*24 - scroll_y);
    expect(0xff557799, 648 - scroll_y);
}

static void chart(unsigned groups) {
    bool grouped = groups != 0;
    length = 0;
    record(35, 0, 7 + groups, NULL, 0);
    if (grouped) record(52, 3, 0, NULL, 0);
    record(23, 11, 0, NULL, 0);
    record(25, 580, 624, NULL, 0);
    for (unsigned i = 0; i < 620; i++)
        shape(12 + i%25*21, 8 + i/25*24, 19, 14, 0xff001000 + i, 3);
    if (grouped) record(52, 1, 0, NULL, 0); // reserved; the first group cannot borrow it
    record(23, 12, 0, NULL, 0);
    record(25, 580, 600, NULL, 0);
    shape(24, 12, 240, 28, 0xff557799, 4);
    if (groups == 8) {
        for (unsigned i = 2; i <= 8; i++) if (i != 3) record(52, i, 0, NULL, 0);
    }
    expected_chart(0);
    show();
    if (groups == 8) {
        // No spare slot for the chart. Stream the entire chart again,
        // not a retained suffix, and still reuse the smaller second group.
        captured = replayed = instance_bytes = 0;
        event(6, 0);
        assert(!captured && replayed == 1 && instance_bytes == 621 * 40);
        return;
    }
    unsigned warm = allocs, growth = resizes;
    captured = replayed = instances = instance_bytes = stream_bytes = 0;
    clock_t start = clock();
    for (int i = 1; i <= 90; i++) {
        expected_chart(2*i);
        scroll(2);
    }
    printf("622 instances, 90 %s scroll frames: %u captures, %u replays, %u streamed instance bytes, "
           "%u command bytes, %ld QEMU CPU us/frame\n", grouped ? "group" : "page", captured,
           replayed, instance_bytes, stream_bytes, (long)((clock() - start) * 1000000 / CLOCKS_PER_SEC / 90));
    assert(instances == 622 * 90 && !captured && replayed == (grouped ? 3 : 2) * 90);
    assert(instance_bytes == (grouped ? 40 : 0) * 90 && warm == allocs && growth == resizes);
}

static void recycle(void) {
    length = 0;
    total = 1;
    record(35, 0, 9, NULL, 0);
    record(52, 1, 0, NULL, 0);
    record(23, 1, 0, NULL, 0);
    record(25, 580, 60, NULL, 0);
    text(570);
    record(52, 2, 0, NULL, 0);
    record(23, 2, 0, NULL, 0);
    record(25, 580, 620, NULL, 0);
    show();
    replayed = captured = 0;
    length = 0;
    record(23, 2, 0, NULL, 0);
    record(25, 580, 620, NULL, 0);
    shape(16, 0, 8, 8, 0xff123456, 0);
    expect(0xff123456, 72);
    text(599); // forces atlas growth in the middle of the second group
    patch();
    assert(replayed == 1 && !captured && !uv[570]);
    event(6, 0);
    assert(uv[570] && captured == 2 && replayed == 1);
    event(6, 0);
    assert(replayed == 3 && captured == 2);
}

static void lookahead(void) {
    panel();
    photo(2);
    record(23, 2, 0, NULL, 0);
    record(25, 580, 100, NULL, 0);
    record(23, 3, 0, NULL, 0);
    record(25, 580, 100, NULL, 0);
    uint8_t payload[] = {4,0,0,0, 1,0,0,0, 99};
    record(50, 0, 16 << 16 | 16, payload, sizeof payload);
    photo_bytes = 0;
    show();
    struct photo *hint = &cache.photos[PHOTO_SLOTS];
    assert(!photo_bytes && hint->state == QUEUED && hint->path[7] == 99);
    hint->state = READING;
    event(6, 0); // repeated hint must not steal or requeue the in-flight slot
    assert(hint->state == READING && cache.photos[PHOTO_SLOTS+1].state == EMPTY);
    decoded(hint);
    panel();
    photo(99);
    show();
    assert(hint->state == EMPTY && !hint->rgba && photo_bytes == 128 * 128 * 4);
    cache.budget = 128 * 128 * 4;
    for (int i = 0; i < 6; ++i) event(6, 0);
    assert(cache.resident == cache.budget && photo_bytes == 128 * 128 * 4);
    printf("Preloaded tile: no visible miss; idle photo cache trimmed to %u bytes\n", cache.resident);
}

int main(void) {
    cache.ready = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
    assert(cache.ready >= 0);
    assert(tiles(2) == PHOTO_SLOTS && !tiles(2));
    photo_bytes = 0;
    unsigned cold = tiles(1);
    assert(!tiles(1));
    unsigned replaced = photo_bytes;
    printf("12 visible 128x128 photos, one leading insert: %u cold, %u RGBA bytes\n", cold, replaced);
    assert(cold == 1 && replaced == 128 * 128 * 4);
    deferred_ready();
    panel();
    for (unsigned i = 1; i <= 6; i++) {
        for (unsigned j = 0; j < 8; j++) {
            uint32_t paint[] = {0xff102030, 0xff405060, 2 << 16 | 8};
            record(32, 0, 16 << 16 | 16, paint, sizeof paint);
            order[total++] = -1000;
            order[total++] = 0;
            photo(i);
        }
        text(i);
    }
    for (unsigned i = 7; i <= 134; ++i) text(i);
    show();
    enum { FRAMES = 120 };
    const unsigned warm = allocs, growth = resizes;
    assert(warm > 0);
    batches = stream_bytes = photo_bytes = mask_bytes = 0;
    clock_t start = clock();
    for (unsigned i = 0; i < FRAMES; i++) event(6, 0);
    printf("%u instances, %u warm frames: %u batches/frame, %u stream bytes/frame, %u texture bytes, %ld QEMU CPU us/frame\n",
           total, FRAMES, batches/FRAMES, stream_bytes/FRAMES, photo_bytes + mask_bytes,
           (long)((clock() - start) * 1000000 / CLOCKS_PER_SEC / FRAMES));
    printf("Warm frame Rattle allocations: %u across %d frames\n", allocs - warm, FRAMES);
    assert(allocs == warm && resizes == growth && !photo_bytes && !mask_bytes);
    assert(batches == FRAMES * 6); // masks stay on the atlas beside each photo
    age = 3;
    batches = stream_bytes = 0;
    for (unsigned i = 0; i < FRAMES; i++) event(6, 0);
    printf("Unchanged age-3 frames: %u batches/frame, %u stream bytes/frame\n", batches/FRAMES, stream_bytes/FRAMES);
    assert(allocs == warm && resizes == growth && !batches && !photo_bytes && !mask_bytes && repair.active && !repair.w);
    age = 0;
    panel();
    for (unsigned i = 0; i < 540; ++i) photo(2);
    batches = 0;
    show();
    printf("540 repeated tiles across the batch limit: %u batches\n", batches);
    assert(batches == 2);
    panel();
    photo(1);
    photo(2);
    photo(1);
    for (unsigned i = 1; i <= 500; i++) text(i);
    show(); // atlas growth invalidates every old UV
    event(6, 0);
    mask_bytes = 0;
    event(6, 0);
    assert(!mask_bytes);
    damage();
    occlusion();
    covered_text();
    cards();
    chart(0);
    chart(2);
    chart(8);
    recycle();
    lookahead();
    event(8, 0);
    close(cache.ready);
    assert(allocs == frees);
    printf("Rattle allocations at teardown: %u allocated, %u resized, %u freed\n", allocs, resizes, frees);
    for (unsigned alignment = 8; alignment <= 64; alignment *= 8) {
        unsigned char *block = __real_rattle_alloc(40, alignment);
        assert(block);
        memset(block, 0x5a, 40);
        block = __real_rattle_realloc(block, 40, 100, alignment);
        assert(block && !((uintptr_t)block % alignment) && block[39] == 0x5a);
        block = __real_rattle_realloc(block, 100, 11, alignment);
        assert(block && !((uintptr_t)block % alignment) && block[10] == 0x5a);
        block = __real_rattle_realloc(block, 11, 0, alignment);
        assert(block && !((uintptr_t)block % alignment));
        __real_rattle_free(block);
    }
    free(host.model);
    free(host.engine);
}
