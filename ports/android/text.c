// SPDX-License-Identifier: Apache-2.0
// Optional API 29+ backend for single-line alpha masks. Nothing here owns a
// Java object or a GL texture. A miss is retried as one complete Android line.
#include "activity.h"
#include <android/font_matcher.h>
#include <SheenBidi/SheenBidi.h>
#include <hb-ft.h>
#include FT_CACHE_H
#include FT_MULTIPLE_MASTERS_H
#include <stdlib.h>
#include <string.h>

enum { FACES = 12, SPANS = 64, GLYPHS = 512, UNITS = 1024 };

struct span { unsigned begin, end; AFont *font; hb_script_t script; };
struct mark { FT_BitmapGlyph image; FTC_Node pin; int x, y; };
struct text {
    FT_Library library;
    FTC_Manager manager;
    FTC_ImageCache images;
    AFontMatcher *matcher;
    AFont *faces[FACES];
    hb_buffer_t *buffer;
    hb_language_t language;
    uint8_t *pixels;
    size_t capacity;
};
struct line {
    struct mark marks[GLYPHS];
    unsigned count;
    int left, top, right, bottom, pen, spacing;
    bool rtl;
};

static FT_Error load_face(FTC_FaceID id, FT_Library library, void *context, FT_Face *out) {
    (void)context;
    AFont *font = id;
    FT_Error err = FT_New_Face(library, AFont_getFontFilePath(font), AFont_getCollectionIndex(font), out);
    if (err) return err;
    FT_Face face = *out;
    if (!FT_IS_SCALABLE(face) || FT_HAS_COLOR(face)) err = FT_Err_Invalid_File_Format;
    if (!err && AFont_getAxisCount(font)) {
        FT_MM_Var *axes;
        err = FT_Get_MM_Var(face, &axes);
        if (!err) {
            FT_Fixed coords[32];
            if (axes->num_axis > 32) err = FT_Err_Invalid_Argument;
            for (unsigned i = 0; !err && i < axes->num_axis; ++i) {
                coords[i] = axes->axis[i].def;
                for (size_t j = 0; j < AFont_getAxisCount(font); ++j)
                    if (AFont_getAxisTag(font, j) == axes->axis[i].tag)
                        coords[i] = (FT_Fixed)(AFont_getAxisValue(font, j) * 65536);
            }
            if (!err) err = FT_Set_Var_Design_Coordinates(face, axes->num_axis, coords);
            FT_Done_MM_Var(library, axes);
        }
    }
    if (err) { FT_Done_Face(face); *out = NULL; }
    return err;
}

static bool same_face(AFont *a, AFont *b) {
    if (AFont_getCollectionIndex(a) != AFont_getCollectionIndex(b) ||
        AFont_getAxisCount(a) != AFont_getAxisCount(b) ||
        strcmp(AFont_getFontFilePath(a), AFont_getFontFilePath(b))) return false;
    for (size_t i = 0; i < AFont_getAxisCount(a); ++i)
        if (AFont_getAxisTag(a, i) != AFont_getAxisTag(b, i) ||
            AFont_getAxisValue(a, i) != AFont_getAxisValue(b, i)) return false;
    return true;
}

void release_text(struct host *h) {
    struct text *t = h->text;
    if (!t) return;
    if (t->buffer) hb_buffer_destroy(t->buffer);
    if (t->manager) FTC_Manager_Done(t->manager);
    if (t->library) FT_Done_FreeType(t->library);
    for (int i = 0; i < FACES; ++i) AFont_close(t->faces[i]);
    if (t->matcher) AFontMatcher_destroy(t->matcher);
    free(t->pixels);
    free(t);
    h->text = NULL;
    h->pixels = NULL;
}

static struct text *open_text(struct host *h) {
    struct text *t = h->text = calloc(1, sizeof *t);
    if (!t) return NULL;
    t->matcher = AFontMatcher_create();
    t->buffer = hb_buffer_create();
    if (!t->matcher || !hb_buffer_allocation_successful(t->buffer) || FT_Init_FreeType(&t->library) ||
        FTC_Manager_New(t->library, FACES, 24, 256 * 1024, load_face, NULL, &t->manager) ||
        FTC_ImageCache_New(t->manager, &t->images)) {
        release_text(h);
        return NULL;
    }
    char tag[6] = {0};
    AConfiguration_getLanguage(h->app->config, tag);
    AConfiguration_getCountry(h->app->config, tag + 3);
    if (tag[3]) tag[2] = '-';
    if (tag[0]) {
        AFontMatcher_setLocales(t->matcher, tag);
        t->language = hb_language_from_string(tag, -1);
    }
    return t;
}

// Match in logical order, before reversing the spans within an RTL run.
// Never recycle an FTC face ID while the line still pins any of its glyphs.
static AFont *match(struct text *t, const uint16_t *chars, unsigned n, unsigned *length) {
    AFont *font = AFontMatcher_match(t->matcher, "sans-serif", chars, n, length);
    if (!font) return NULL;
    for (int i = 0; i < FACES; ++i) {
        if (!t->faces[i]) return t->faces[i] = font;
        if (same_face(font, t->faces[i])) {
            AFont_close(font);
            return t->faces[i];
        }
    }
    AFont_close(font);
    return NULL;
}

// FTC activates the exact size on lookup. Its finalizer releases the
// shaper on eviction, even when the face survives at a different size.
static void destroy_font(void *size) {
    hb_font_destroy(((FT_Size)size)->generic.data);
}

static bool shape(struct text *t, struct line *line, const uint16_t *chars, int length,
                  const struct span *s, unsigned begin, unsigned end, bool rtl, unsigned size) {
    FTC_ScalerRec scale = {s->font, 0, size, 0, 72, 72};
    FT_Size ft;
    if (FTC_Manager_LookupSize(t->manager, &scale, &ft)) return false;
    int flags = FT_LOAD_NO_HINTING | FT_LOAD_NO_BITMAP;
    hb_font_t *font = ft->generic.data;
    if (!font) {
        font = hb_ft_font_create(ft->face, NULL);
        if (font == hb_font_get_empty()) return false;
        hb_ft_font_set_load_flags(font, flags);
        ft->generic = (FT_Generic){font, destroy_font};
    }
    hb_buffer_t *b = t->buffer;
    hb_buffer_reset(b);
    hb_buffer_add_utf16(b, chars, length, begin, end - begin);
    hb_buffer_set_direction(b, rtl ? HB_DIRECTION_RTL : HB_DIRECTION_LTR);
    hb_buffer_set_script(b, s->script);
    hb_buffer_set_language(b, t->language);
    hb_shape(font, b, NULL, 0);
    unsigned n;
    hb_glyph_info_t *info = hb_buffer_get_glyph_infos(b, &n);
    hb_glyph_position_t *pos = hb_buffer_get_glyph_positions(b, NULL);
    if (!hb_buffer_allocation_successful(b) || !n || !pos || n > GLYPHS - line->count) return false;
    int ascent = (int)(ft->metrics.ascender >> 6), descent = (int)(-ft->metrics.descender >> 6);
    if (-ascent < line->top) line->top = -ascent;
    if (descent > line->bottom) line->bottom = descent;
    for (unsigned i = 0; i < n; ++i) {
        FT_Glyph glyph;
        struct mark *m = &line->marks[line->count];
        if (!info[i].codepoint || FTC_ImageCache_LookupScaler(t->images, &scale, flags | FT_LOAD_RENDER,
                info[i].codepoint, &glyph, &m->pin)) return false;
        ++line->count;
        if (glyph->format != FT_GLYPH_FORMAT_BITMAP) return false;
        m->image = (FT_BitmapGlyph)glyph;
        FT_Bitmap *map = &m->image->bitmap;
        if (map->pixel_mode != FT_PIXEL_MODE_GRAY || map->pitch < 0) return false;
        m->x = ((line->pen + pos[i].x_offset + 32) >> 6) + m->image->left;
        m->y = -((pos[i].y_offset + 32) >> 6) - m->image->top;
        int right = m->x + (int)map->width, bottom = m->y + (int)map->rows;
        if (m->x < line->left) line->left = m->x;
        if (m->y < line->top) line->top = m->y;
        if (right > line->right) line->right = right;
        if (bottom > line->bottom) line->bottom = bottom;
        line->pen += pos[i].x_advance;
        if (i + 1 == n || info[i].cluster != info[i+1].cluster) line->pen += line->spacing;
        if (line->pen > 2048 * 64) return false;
    }
    return true;
}

static bool layout(struct text *t, struct line *line, const SBCodepointSequence *seq, unsigned size) {
    const uint16_t *chars = seq->stringBuffer;
    unsigned length = seq->stringLength;
    SBAlgorithmRef algo = SBAlgorithmCreate(seq);
    SBParagraphRef p = algo ? SBAlgorithmCreateParagraph(algo, 0, length, SBLevelDefaultLTR) : NULL;
    SBLineRef visual = p && SBParagraphGetLength(p) == length ? SBParagraphCreateLine(p, 0, length) : NULL;
    SBScriptLocatorRef scripts = SBScriptLocatorCreate();
    bool ok = false;
    if (!visual || !scripts) goto done;
    line->rtl = (SBParagraphGetBaseLevel(p) & 1) != 0;
    SBScriptLocatorLoadCodepoints(scripts, seq);
    struct span spans[SPANS];
    unsigned count = 0;
    while (SBScriptLocatorMoveNext(scripts)) {
        const SBScriptAgent *a = SBScriptLocatorGetAgent(scripts);
        unsigned end = a->offset + a->length;
        for (unsigned off = a->offset; off < end;) {
            if (count == SPANS) goto done;
            unsigned n = 0;
            AFont *font = match(t, chars + off, end - off, &n);
            if (!font || !n || n > end - off) goto done;
            spans[count++] = (struct span){off, off + n, font, hb_script_from_iso15924_tag(SBScriptGetUnicodeTag(a->script))};
            off += n;
        }
    }
    const SBRun *runs = SBLineGetRunsPtr(visual);
    for (size_t i = 0; i < SBLineGetRunCount(visual); ++i) {
        bool rtl = runs[i].level & 1;
        unsigned start = runs[i].offset, stop = start + runs[i].length;
        for (unsigned j = 0; j < count; ++j) {
            struct span *s = &spans[rtl ? count - 1 - j : j];
            unsigned a = start > s->begin ? start : s->begin, b = stop < s->end ? stop : s->end;
            if (a < b && !shape(t, line, chars, length, s, a, b, rtl, size)) goto done;
        }
    }
    ok = line->count != 0;
done:
    if (scripts) SBScriptLocatorRelease(scripts);
    if (visual) SBLineRelease(visual);
    if (p) SBParagraphRelease(p);
    if (algo) SBAlgorithmRelease(algo);
    return ok;
}

uint64_t text_mask(struct host *h, const uint8_t *bytes, unsigned n, int style, float px, int width) {
    if (!n || n > UNITS || px < 1 || px > 256) return 0;
    SBCodepointSequence src = {SBStringEncodingUTF8, bytes, n};
    uint16_t chars[UNITS];
    unsigned length = 0;
    for (SBUInteger i = 0; i < n;) {
        uint32_t c = SBCodepointSequenceGetCodepointAt(&src, &i);
        if (c < 32 || c == 0x2028 || c == 0x2029 || c > 0x10ffff) return 0;
        if (c >= 0x10000) {
            c -= 0x10000;
            chars[length++] = 0xd800 | (c >> 10);
            c = 0xdc00 | (c & 1023);
        }
        chars[length++] = c;
    }
    struct text *t = h->text ? h->text : open_text(h);
    if (!t) return 0;
    if (t->faces[FACES-1]) {
        for (int i = 0; i < FACES; ++i) {
            FTC_Manager_RemoveFaceID(t->manager, t->faces[i]);
            AFont_close(t->faces[i]);
            t->faces[i] = NULL;
        }
    }
    AFontMatcher_setStyle(t->matcher, style == 2 ? 400 : style == 6 ? 700 : 500, false);
    SBCodepointSequence seq = {SBStringEncodingUTF16, chars, length};
    struct line line;
    line.count = 0;
    line.left = line.top = line.right = line.bottom = line.pen = 0;
    line.spacing = style == 4 && length == n ? -(int)(px * 64 * 0.035f + 0.5f) : 0;
    uint64_t result = 0;
    if (!layout(t, &line, &seq, (unsigned)(px * 64 + 0.5f))) goto done;
    int right = (line.pen + 63) >> 6;
    int w = (line.right > right ? line.right : right) - line.left + 3;
    int rows = line.bottom - line.top;
    // Delegate ellipsis to Android rather than splitting a grapheme cluster.
    if (w > width || w <= 0 || rows <= 0 || rows > 2046 || line.pen <= 0) goto done;
    size_t bytes_needed = (size_t)(w + 2) * (rows + 2);
    if (t->capacity < bytes_needed) {
        void *next = realloc(t->pixels, bytes_needed);
        if (!next) goto done;
        t->pixels = next;
        t->capacity = bytes_needed;
    }
    memset(t->pixels, 0, bytes_needed);
    for (unsigned i = 0; i < line.count; ++i) {
        const struct mark *m = &line.marks[i];
        const FT_Bitmap *map = &m->image->bitmap;
        for (unsigned y = 0; y < map->rows; ++y) {
            uint8_t *dst = t->pixels + (1 + m->y - line.top + y) * (w + 2) + 1 + m->x - line.left;
            const uint8_t *src_row = map->buffer + y * map->pitch;
            for (unsigned x = 0; x < map->width; ++x)
                dst[x] += ((255 - dst[x]) * src_row[x] + 127) / 255;
        }
    }
    h->pixels = t->pixels;
    h->stride = w + 2;
    h->rows = rows + 2;
    result = (uint64_t)line.rtl << 63 | (uint64_t)line.pen << 32 | (unsigned)rows << 16 | (unsigned)w;
done:
    for (unsigned i = 0; i < line.count; ++i) FTC_Node_Unref(line.marks[i].pin, t->manager);
    return result;
}
