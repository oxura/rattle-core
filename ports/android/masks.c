// SPDX-License-Identifier: Apache-2.0
// Only cache misses cross into the platform font/layout and vector APIs.
// Use Android's fallback fonts and shaping, including scripts with combining
// marks. No application classes are looked up on this attached thread.
#include "activity.h"
#include <android/bitmap.h>
#ifdef RATTLE_VULKAN
#include "vulkan.h"
#else
#include <GLES3/gl3.h>
#endif

#define CLASS(s) (*e)->FindClass(e, s)
#define METHOD(c,n,s) (*e)->GetMethodID(e, c, n, s)
#define STATIC(c,n,s) (*e)->GetStaticMethodID(e, c, n, s)
#define STR(s) (*e)->NewStringUTF(e, s)
#define OBJ(o,m,...) (*e)->CallObjectMethod(e, o, m, ##__VA_ARGS__)
#define VOID(o,m,...) (*e)->CallVoidMethod(e, o, m, ##__VA_ARGS__)

static bool failed(JNIEnv *e) {
    if (!(*e)->ExceptionCheck(e)) return false;
    (*e)->ExceptionDescribe(e);
    (*e)->ExceptionClear(e);
    return true;
}

void settings(struct host *h) {
    JNIEnv *e = h->env;
    jclass animator = CLASS("android/animation/ValueAnimator");
    h->animate = (*e)->CallStaticBooleanMethod(e, animator, STATIC(animator, "areAnimatorsEnabled", "()Z"));
    (*e)->DeleteLocalRef(e, animator);
}

bool init_masks(struct host *h) {
    JNIEnv *e = h->env;
    jobject activity = h->app->activity->clazz;
    jclass context = CLASS("android/content/Context");
    h->resources = OBJ(activity, METHOD(context, "getResources", "()Landroid/content/res/Resources;"));
    h->package = OBJ(activity, METHOD(context, "getPackageName", "()Ljava/lang/String;"));
    jobject cfg = OBJ(h->resources, METHOD(CLASS("android/content/res/Resources"), "getConfiguration",
                                          "()Landroid/content/res/Configuration;"));
    if (failed(e) || !cfg) return false;
    jclass type = CLASS("android/content/res/Configuration");
    h->font = (*e)->GetFloatField(e, cfg, (*e)->GetFieldID(e, type, "fontScale", "F")) * 100 + 0.5f;
    h->dpi = AConfiguration_getDensity(h->app->config);
    h->dark = AConfiguration_getUiModeNight(h->app->config) == ACONFIGURATION_UI_MODE_NIGHT_YES;
    return h->dpi > 0;
}

// Called outside the per-mask local frame so these references live until
// the attached render thread exits. Pure native text needs neither object.
static bool init_paint(struct host *h) {
    JNIEnv *e = h->env;
    jclass paint = CLASS("android/text/TextPaint");
    h->paint = (*e)->NewObject(e, paint, METHOD(paint, "<init>", "(I)V"), 129);
    jclass family = CLASS("android/graphics/Typeface");
    h->medium = (*e)->CallStaticObjectMethod(e, family, STATIC(family, "create",
        "(Ljava/lang/String;I)Landroid/graphics/Typeface;"), STR("sans-serif-medium"), 0);
    return !failed(e) && h->paint && h->medium;
}

static jobject icon(struct host *h, unsigned index, int side) {
    static const char *names[] = {"ic_account_balance_wallet", "ic_history", "ic_tune", "ic_airplanemode_active",
        "ic_photo_camera", "ic_security", "ic_arrow_back_ios_new", "ic_chevron_right"};
    if (index >= sizeof names / sizeof *names) return NULL;
    JNIEnv *e = h->env;
    jclass res = CLASS("android/content/res/Resources");
    int id = (*e)->CallIntMethod(e, h->resources, METHOD(res, "getIdentifier",
        "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;)I"), STR(names[index]), STR("drawable"), h->package);
    if (!id) return NULL;
    jobject drawable = OBJ(h->app->activity->clazz, METHOD(CLASS("android/content/Context"),
        "getDrawable", "(I)Landroid/graphics/drawable/Drawable;"), id);
    if (drawable) VOID(drawable, METHOD(CLASS("android/graphics/drawable/Drawable"), "setBounds", "(IIII)V"), 0, 0, side, side);
    return drawable;
}

static jstring decode(JNIEnv *e, const uint8_t *bytes, int n, bool *simple) {
    // Most initial labels are short and entirely printable ASCII. Only
    // these can skip the platform's bidi, line breaking and UTF-8 decoder.
    jchar chars[128];
    if (n <= 128) {
        int i = 0;
        while (i < n && bytes[i] >= 32 && bytes[i] < 127) {
            chars[i] = bytes[i];
            ++i;
        }
        if (i == n) {
            *simple = true;
            return (*e)->NewString(e, chars, n);
        }
    }
    // NewStringUTF expects modified UTF-8, not the SDK's UTF-8.
    jbyteArray utf = (*e)->NewByteArray(e, n);
    if (!utf) return NULL;
    (*e)->SetByteArrayRegion(e, utf, 0, n, (const jbyte *)bytes);
    jclass string = CLASS("java/lang/String");
    return (*e)->NewObject(e, string, METHOD(string, "<init>", "([BLjava/lang/String;)V"), utf, STR("UTF-8"));
}

static jobject line(struct host *h, const uint8_t *bytes, int n, int style, float px, int *width, int *height,
                    uint32_t *advance, int *baseline, unsigned layout_spec, bool fragment, bool rtl) {
    JNIEnv *e = h->env;
    bool simple = false;
    jstring text = decode(e, bytes, n, &simple);
    // Inline markup is decoded only on a rich paragraph mask miss.
    if (!text) return NULL;
    jclass paint = CLASS("android/graphics/Paint");
    VOID(h->paint, METHOD(paint, "setTextSize", "(F)V"), (double)px);
#if defined(RATTLE_DEVICE) && (RATTLE_DEVICE & 128)
    bool rich = layout_spec & 0x8000;
#endif
    unsigned font = (layout_spec & 0x7fff) >> 5;
    layout_spec &= 31;
    int tracking = (int)(font >> 3);
    if (tracking >= 64) tracking -= 128;
    VOID(h->paint, METHOD(paint, "setLetterSpacing", "(F)V"), style == 4 ? -0.035 : tracking / 1000.0);
    jobject face = style == 2 ? NULL : h->medium;
    if (font & 7) {
        static const char *families[] = {"sans-serif", "serif", "monospace", "sans-serif-condensed"};
        jclass family = CLASS("android/graphics/Typeface");
        bool weighted = h->app->activity->sdkVersion >= 28;
        int flags = (style == 6 ? 1 : 0) | ((font & 4) ? 2 : 0);
        face = (*e)->CallStaticObjectMethod(e, family, STATIC(family, "create",
            "(Ljava/lang/String;I)Landroid/graphics/Typeface;"), STR(families[font & 3]), weighted ? 0 : flags);
        if (weighted) {
            int weight = style == 6 ? 700 : style == 2 ? 400 : 500;
            face = (*e)->CallStaticObjectMethod(e, family, STATIC(family, "create",
                "(Landroid/graphics/Typeface;IZ)Landroid/graphics/Typeface;"), face, weight, (font & 4) != 0);
        }
    } else if (style == 6) {
        jclass family = CLASS("android/graphics/Typeface");
        face = (*e)->GetStaticObjectField(e, family,
            (*e)->GetStaticFieldID(e, family, "DEFAULT_BOLD", "Landroid/graphics/Typeface;"));
    }
    OBJ(h->paint, METHOD(paint, "setTypeface", "(Landroid/graphics/Typeface;)Landroid/graphics/Typeface;"), face);
    float measured = layout_spec ? *width : (*e)->CallFloatMethod(e, h->paint,
        METHOD(paint, "measureText", "(Ljava/lang/String;)F"), text);
    if (measured + 3 < *width) *width = (int)measured + 3;
    // measureText rounds each run up. Preserve fractional positions when
    // Rattle composes several cached ASCII runs into a single numeric label.
    if (fragment && measured + 3 <= *width) {
        float dx = (*e)->CallFloatMethod(e, h->paint, METHOD(paint, "getRunAdvance",
            "(Ljava/lang/CharSequence;IIIIZI)F"), text, 0, n, 0, n, JNI_FALSE, n);
        if (dx > 0 && dx <= *width) *advance = (uint32_t)(dx * 64 + 0.5f);
    }
    if (simple && measured + 3 <= *width) {
        // Match StaticLayout(includePad=false) with one left-to-right line.
        // Canvas still shapes the whole string, including letter spacing.
        float ascent = (*e)->CallFloatMethod(e, h->paint, METHOD(paint, "ascent", "()F"));
        float descent = (*e)->CallFloatMethod(e, h->paint, METHOD(paint, "descent", "()F"));
        *baseline = (int)(0.5f - ascent);
        *height = *baseline + (int)(0.5f + descent);
        return text;
    }
    jobject paragraph = text;
    int length = (*e)->GetStringLength(e, text);
#if defined(RATTLE_DEVICE) && (RATTLE_DEVICE & 128)
    if (rich) {
        jclass activity = (*e)->GetObjectClass(e, h->app->activity->clazz);
        paragraph = (*e)->CallStaticObjectMethod(e, activity, STATIC(activity, "previewNote",
            "(Ljava/lang/String;)Ljava/lang/CharSequence;"), text);
        if (!paragraph) return NULL;
        length = (*e)->CallIntMethod(e, paragraph, METHOD(CLASS("java/lang/CharSequence"), "length", "()I"));
    }
#endif
    jclass builder = CLASS("android/text/StaticLayout$Builder");
    jobject b = (*e)->CallStaticObjectMethod(e, builder, STATIC(builder, "obtain",
        "(Ljava/lang/CharSequence;IILandroid/text/TextPaint;I)Landroid/text/StaticLayout$Builder;"),
        paragraph, 0, length, h->paint, *width);
    if (!b) return NULL;
    OBJ(b, METHOD(builder, "setIncludePad", "(Z)Landroid/text/StaticLayout$Builder;"), JNI_FALSE);
    OBJ(b, METHOD(builder, "setMaxLines", "(I)Landroid/text/StaticLayout$Builder;"), 1 + (layout_spec & 7));
    // ALIGN_NORMAL follows paragraph direction, not the page. A Latin
    // title on a mirrored page still starts on the right; do not reverse
    // it a second time for a paragraph Android already lays out RTL.
    if (rtl && (layout_spec >> 3) != 1) {
        bool reverse = false;
        if (!simple) {
            jclass heuristics = CLASS("android/text/TextDirectionHeuristics");
            jobject first = (*e)->GetStaticObjectField(e, heuristics, (*e)->GetStaticFieldID(e, heuristics,
                "FIRSTSTRONG_LTR", "Landroid/text/TextDirectionHeuristic;"));
            reverse = (*e)->CallBooleanMethod(e, first, METHOD(CLASS("android/text/TextDirectionHeuristic"),
                "isRtl", "(Ljava/lang/CharSequence;II)Z"), paragraph, 0, length);
        }
        if (!reverse) layout_spec ^= 16;
    }
    if (layout_spec >> 3) {
        jclass alignment = CLASS("android/text/Layout$Alignment");
        const char *name = (layout_spec >> 3) == 1 ? "ALIGN_CENTER" : "ALIGN_OPPOSITE";
        jobject edge = (*e)->GetStaticObjectField(e, alignment,
            (*e)->GetStaticFieldID(e, alignment, name, "Landroid/text/Layout$Alignment;"));
        OBJ(b, METHOD(builder, "setAlignment", "(Landroid/text/Layout$Alignment;)Landroid/text/StaticLayout$Builder;"), edge);
    }
    jclass cut = CLASS("android/text/TextUtils$TruncateAt");
    jobject end = (*e)->GetStaticObjectField(e, cut, (*e)->GetStaticFieldID(e, cut, "END", "Landroid/text/TextUtils$TruncateAt;"));
    OBJ(b, METHOD(builder, "setEllipsize", "(Landroid/text/TextUtils$TruncateAt;)Landroid/text/StaticLayout$Builder;"), end);
    jobject layout = OBJ(b, METHOD(builder, "build", "()Landroid/text/StaticLayout;"));
    if (layout) {
        jclass kind = CLASS("android/text/Layout");
        *height = (*e)->CallIntMethod(e, layout, METHOD(kind, "getHeight", "()I"));
        if (!layout_spec && (*e)->CallIntMethod(e, layout, METHOD(kind, "getParagraphDirection", "(I)I"), 0) < 0)
            *advance |= 0x80000000u;
    }
    return layout;
}

static jobject field(JNIEnv *e, jclass c, const char *name, const char *type) {
    return (*e)->GetStaticObjectField(e, c, (*e)->GetStaticFieldID(e, c, name, type));
}
#define GRAPHIC(type, name) field(e, CLASS("android/graphics/" type), name, "Landroid/graphics/" type ";")

static jobject alpha_bitmap(JNIEnv *e, int width, int height) {
    jclass bitmap = CLASS("android/graphics/Bitmap");
    return (*e)->CallStaticObjectMethod(e, bitmap, STATIC(bitmap, "createBitmap",
        "(IILandroid/graphics/Bitmap$Config;)Landroid/graphics/Bitmap;"), width+2, height+2,
        GRAPHIC("Bitmap$Config", "ALPHA_8"));
}

static jobject alpha_canvas(JNIEnv *e, jclass canvas, int width, int height, jobject *image) {
    *image = alpha_bitmap(e, width, height);
    if (!*image) return NULL;
    return (*e)->NewObject(e, canvas, METHOD(canvas, "<init>", "(Landroid/graphics/Bitmap;)V"), *image);
}

void trim_masks(struct host *h) {
    JNIEnv *e = h->env;
    if (h->canvas) (*e)->DeleteLocalRef(e, h->canvas);
    if (h->scratch) (*e)->DeleteLocalRef(e, h->scratch);
    h->canvas = h->scratch = NULL;
    h->capacity_w = h->capacity_h = 0;
}

// Only complete, single-line runs use this canvas. They never translate or
// clip it. Keep the transparent one-pixel guard on all four edges, including
// when a narrow glyph follows a much wider label.
static bool draw_run(struct host *h, jstring text, int w, int height, int baseline) {
    JNIEnv *e = h->env;
    jclass canvas = CLASS("android/graphics/Canvas");
    if (!h->scratch || w > h->capacity_w || height > h->capacity_h) {
        int cw = w > h->capacity_w ? w : h->capacity_w;
        int ch = height > h->capacity_h ? height : h->capacity_h;
        trim_masks(h);
        if ((*e)->PushLocalFrame(e, 8) < 0) {
            (*e)->DeleteLocalRef(e, canvas);
            return false;
        }
        jobject image = alpha_bitmap(e, cw, ch);
        h->scratch = (*e)->PopLocalFrame(e, image);
        if (h->scratch) h->canvas = (*e)->NewObject(e, canvas,
            METHOD(canvas, "<init>", "(Landroid/graphics/Bitmap;)V"), h->scratch);
        h->capacity_w = cw;
        h->capacity_h = ch;
    } else {
        jclass bitmap = (*e)->GetObjectClass(e, h->scratch);
        VOID(h->scratch, METHOD(bitmap, "eraseColor", "(I)V"), 0);
        (*e)->DeleteLocalRef(e, bitmap);
    }
    if (h->canvas && !(*e)->ExceptionCheck(e)) {
        VOID(h->canvas, METHOD(canvas, "drawText", "(Ljava/lang/String;FFLandroid/graphics/Paint;)V"),
             text, 1.0, 1.0 + baseline, h->paint);
    }
    (*e)->DeleteLocalRef(e, canvas);
    if (failed(e) || !h->canvas) return false;
    h->bitmap = h->scratch;
    h->upload_w = w + 2;
    h->upload_h = height + 2;
    return true;
}
static uint16_t half(const uint8_t *p) { return p[0] | (p[1] << 8); }

static jobject vector_mask(JNIEnv *e, const uint8_t *p, unsigned n, int width, int height, uint32_t style) {
    bool morph = style & (1u << 30), trace = style & (1u << 29);
    float progress = ((style >> 14) & 16383u) * .0001f;
    // The second vector has the same topology, including its clip. Its
    // nine-byte brush prefix is not part of the destination mask key.
    if (morph) {
        if (n < 33 || !(n & 1)) return NULL;
        n = (n - 9) / 2;
    }
    if (n < 12 || !half(p) || !half(p+2) || width <= 0 || width > 2046 || height <= 0 || height > 2046)
        return NULL;
    const uint8_t *end = p + n;
    float sx = (float)width / half(p), sy = (float)height / half(p+2);
    float unit = sx < sy ? sx : sy;
    float stroke = half(p+4) * unit, blur = half(p+6) * unit;
    unsigned count[] = {half(p+8), half(p+10)};
    if (!count[0] || count[0] + count[1] > 1024) return NULL;
    p += 12;

    jclass canvas = CLASS("android/graphics/Canvas"), path = CLASS("android/graphics/Path");
    jclass paint = CLASS("android/graphics/Paint");
    jobject image, target = alpha_canvas(e, canvas, width, height, &image);
    if (!target) return NULL;
    // A stroke or blur can cross the design box. Keep the atlas guard clear.
    (*e)->CallBooleanMethod(e, target, METHOD(canvas, "clipRect", "(IIII)Z"), 1, 1, width+1, height+1);
    VOID(target, METHOD(canvas, "translate", "(FF)V"), 1.0, 1.0);
    jmethodID draw = METHOD(canvas, "drawPath", "(Landroid/graphics/Path;Landroid/graphics/Paint;)V");
    jmethodID commands[] = {METHOD(path, "moveTo", "(FF)V"), METHOD(path, "lineTo", "(FF)V"),
        METHOD(path, "quadTo", "(FFFF)V"), METHOD(path, "cubicTo", "(FFFFFF)V"), METHOD(path, "close", "()V")};
    static const unsigned coords[] = {2, 2, 4, 6, 0};
    for (unsigned pass = 0; pass < 2 && count[pass]; ++pass) {
        jobject shape = (*e)->NewObject(e, path, METHOD(path, "<init>", "()V"));
        jobject ink = (*e)->NewObject(e, paint, METHOD(paint, "<init>", "(I)V"), 1); // anti-alias
        if (!shape || !ink) return NULL;
        VOID(shape, METHOD(path, "setFillType", "(Landroid/graphics/Path$FillType;)V"),
            GRAPHIC("Path$FillType", pass ? "INVERSE_EVEN_ODD" : "EVEN_ODD"));
        for (unsigned i = 0; i < count[pass]; ++i) {
            if (p == end) return NULL;
            if (morph && *p != p[n+9]) return NULL;
            unsigned op = *p++;
            if (op >= sizeof coords / sizeof *coords || (!i && op) || end - p < 2 * coords[op]) return NULL;
            jvalue args[6];
            for (unsigned k = 0; k < coords[op]; k += 2, p += 4) {
                float x = (int16_t)half(p), y = (int16_t)half(p+2);
                if (morph) {
                    x += ((int16_t)half(p+n+9) - x) * (1.f-progress);
                    y += ((int16_t)half(p+n+11) - y) * (1.f-progress);
                }
                args[k].f = x * sx;
                args[k+1].f = y * sy;
            }
            (*e)->CallVoidMethodA(e, shape, commands[op], args);
        }
        if (pass) {
            // Erase the inverse mask with antialiased edges. Unlike clipPath
            // this also clips the *output* of the software mask filter.
            jclass mode = CLASS("android/graphics/PorterDuffXfermode");
            jobject clear = (*e)->NewObject(e, mode, METHOD(mode, "<init>", "(Landroid/graphics/PorterDuff$Mode;)V"),
                GRAPHIC("PorterDuff$Mode", "CLEAR"));
            OBJ(ink, METHOD(paint, "setXfermode", "(Landroid/graphics/Xfermode;)Landroid/graphics/Xfermode;"), clear);
        } else {
            if (trace && progress < 1.f) {
                jclass measure = CLASS("android/graphics/PathMeasure");
                jobject arc = (*e)->NewObject(e, measure, METHOD(measure, "<init>", "(Landroid/graphics/Path;Z)V"), shape, JNI_FALSE);
                float distance = (*e)->CallFloatMethod(e, arc, METHOD(measure, "getLength", "()F"));
                shape = (*e)->NewObject(e, path, METHOD(path, "<init>", "()V"));
                (*e)->CallBooleanMethod(e, arc, METHOD(measure, "getSegment", "(FFLandroid/graphics/Path;Z)Z"),
                                        0.f, distance * progress, shape, JNI_TRUE);
            }
            if (stroke > 0) {
                VOID(ink, METHOD(paint, "setStyle", "(Landroid/graphics/Paint$Style;)V"), GRAPHIC("Paint$Style", "STROKE"));
                VOID(ink, METHOD(paint, "setStrokeWidth", "(F)V"), (double)stroke);
                VOID(ink, METHOD(paint, "setStrokeCap", "(Landroid/graphics/Paint$Cap;)V"), GRAPHIC("Paint$Cap", "ROUND"));
                VOID(ink, METHOD(paint, "setStrokeJoin", "(Landroid/graphics/Paint$Join;)V"), GRAPHIC("Paint$Join", "ROUND"));
            }
            if (blur > 0) {
                jclass filter = CLASS("android/graphics/BlurMaskFilter");
                jobject soft = (*e)->NewObject(e, filter, METHOD(filter, "<init>", "(FLandroid/graphics/BlurMaskFilter$Blur;)V"),
                    blur > 128 ? 128.0 : (double)blur, GRAPHIC("BlurMaskFilter$Blur", "NORMAL"));
                OBJ(ink, METHOD(paint, "setMaskFilter", "(Landroid/graphics/MaskFilter;)Landroid/graphics/MaskFilter;"), soft);
            }
        }
        VOID(target, draw, shape, ink);
        if ((*e)->ExceptionCheck(e)) return NULL;
    }
    return p == end ? image : NULL;
}

// Low word: dimensions excluding the transparent guard. High word: optional
// Advance in 1/64 px for ASCII fragments. Bit 63 marks an RTL paragraph.
// Bit 62 certifies an untruncated line with width-independent pixels. Never
// reuse an Android fallback when a wider box could select native text.
#define INTRINSIC (UINT64_C(1) << 62)
uint64_t rattle_mask(struct host *h, const uint8_t *bytes, uint32_t n, uint32_t style, int width) {
    JNIEnv *e = h->env;
    if (style & 0x80000000u) {
        int height = style & 16383u;
        if ((*e)->PushLocalFrame(e, 48) < 0) return 0;
        jobject image = vector_mask(e, bytes, n, width, height, style);
        if (failed(e)) image = NULL;
        h->bitmap = (*e)->PopLocalFrame(e, image);
        return h->bitmap ? (uint32_t)height << 16 | (uint32_t)width : 0;
    }
    uint32_t advance = 0;
    unsigned layout_spec = style >> 16;
    bool rtl = (style & 0x8000) != 0;
    if (style & 0x4000) layout_spec |= 0x8000;
    style &= 0x3fff;
    bool fragment = style >= 128 && style < 134;
    if (fragment) style -= 128;
    float px = 0;
    if (style >= 512) {
        if (style >= 512 + 65 * 3) return 0;
        static const int weights[] = {2, 1, 6}; // regular, medium, bold
        px = (8 + (style - 512) / 3) * h->dpi * h->font / 16000.f;
        style = weights[(style - 512) % 3];
    } else if (style < 6) {
        static const int sizes[] = {30, 18, 14, 16, 40, 12};
        px = sizes[style] * h->dpi * h->font / 16000.f;
    } else if (style < 256) return 0;
    if (style < 256) {
#ifdef RATTLE_NATIVE_TEXT
        uint64_t mask = layout_spec ? 0 : text_mask(h, bytes, n, style, px, width);
        if (mask) return fragment ? mask : mask | INTRINSIC;
#endif
        if (!h->paint && !init_paint(h)) return 0;
    }
    if ((*e)->PushLocalFrame(e, 48) < 0) return 0;
    int height = width, baseline = 0;
#ifndef RATTLE_NATIVE_TEXT
    int available = width;
#endif
    jobject shape = style >= 256 ? icon(h, style - 256, width)
                                 : line(h, bytes, n, style, px, &width, &height,
                                        &advance, &baseline, layout_spec, fragment, rtl);
    bool valid = !failed(e) && shape && width > 0 && height > 0 && height <= 2046;
    // At most 256 KiB of reusable alpha pixels. Unusually large runs and
    // layouts with canvas transforms retain the one-shot path.
    if (valid && baseline && width <= 1022 && height <= 254) {
        jstring text = (*e)->PopLocalFrame(e, shape);
        if (!text) return 0;
        bool ok = draw_run(h, text, width, height, baseline);
        (*e)->DeleteLocalRef(e, text);
        if (!ok) return 0;
    } else {
        jobject image = NULL;
        if (valid) {
            jclass canvas = CLASS("android/graphics/Canvas");
            jobject target = alpha_canvas(e, canvas, width, height, &image);
            if (target && baseline) {
                VOID(target, METHOD(canvas, "drawText", "(Ljava/lang/String;FFLandroid/graphics/Paint;)V"),
                     shape, 1.0, 1.0 + baseline, h->paint);
            } else if (target) {
                VOID(target, METHOD(canvas, "translate", "(FF)V"), 1.0, 1.0);
                jclass kind = CLASS(style >= 256 ? "android/graphics/drawable/Drawable" : "android/text/Layout");
                VOID(shape, METHOD(kind, "draw", "(Landroid/graphics/Canvas;)V"), target);
            }
        }
        if (failed(e)) image = NULL;
        h->bitmap = (*e)->PopLocalFrame(e, image);
        if (!h->bitmap) return 0;
    }
    uint64_t mask = (uint64_t)advance << 32 | (uint32_t)height << 16 | (uint32_t)width;
#ifndef RATTLE_NATIVE_TEXT
    if (!layout_spec && !fragment && style < 256 && width < available) mask |= INTRINSIC;
#endif
    return mask;
}

static int upload(uint64_t texture, int x, int y, int w, int h, const uint8_t *pixels, int stride) {
#ifdef RATTLE_VULKAN
    return rattle_vk_upload((void *)(uintptr_t)texture, x, y, w, h, pixels, stride);
#else
    glBindTexture(GL_TEXTURE_2D, (GLuint)texture);
    glPixelStorei(GL_UNPACK_ALIGNMENT, 1);
    glPixelStorei(GL_UNPACK_ROW_LENGTH, stride);
    glTexSubImage2D(GL_TEXTURE_2D, 0, x, y, w, h, GL_RED, GL_UNSIGNED_BYTE, pixels);
    glPixelStorei(GL_UNPACK_ROW_LENGTH, 0);
    return 1;
#endif
}

int rattle_upload(struct host *h, uint64_t texture, int x, int y) {
#ifdef RATTLE_NATIVE_TEXT
    if (h->pixels) {
        int ok = upload(texture, x, y, h->stride, h->rows, h->pixels, h->stride);
        h->pixels = NULL;
        return ok;
    }
#endif
    JNIEnv *e = h->env;
    AndroidBitmapInfo info;
    void *pixels;
    int ok = AndroidBitmap_getInfo(e, h->bitmap, &info) == 0 && info.format == ANDROID_BITMAP_FORMAT_A_8 &&
             AndroidBitmap_lockPixels(e, h->bitmap, &pixels) == 0;
    if (ok) {
        int width = h->bitmap == h->scratch ? h->upload_w : (int)info.width;
        int height = h->bitmap == h->scratch ? h->upload_h : (int)info.height;
        ok = upload(texture, x, y, width, height, pixels, info.stride);
        AndroidBitmap_unlockPixels(e, h->bitmap);
    }
    if (h->bitmap != h->scratch) (*e)->DeleteLocalRef(e, h->bitmap);
    h->bitmap = NULL;
    return ok;
}

void *rattle_assets(struct host *h) { return h->app->activity->assetManager; }
