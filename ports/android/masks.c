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
                    uint32_t *advance, int *baseline) {
    JNIEnv *e = h->env;
    bool simple = false;
    jstring text = decode(e, bytes, n, &simple);
    if (!text) return NULL;
    jclass paint = CLASS("android/graphics/Paint");
    VOID(h->paint, METHOD(paint, "setTextSize", "(F)V"), (double)px);
    VOID(h->paint, METHOD(paint, "setLetterSpacing", "(F)V"), style == 4 ? -0.035 : 0.0);
    jobject face = style == 2 ? NULL : h->medium;
    if (style == 6) {
        jclass family = CLASS("android/graphics/Typeface");
        face = (*e)->GetStaticObjectField(e, family,
            (*e)->GetStaticFieldID(e, family, "DEFAULT_BOLD", "Landroid/graphics/Typeface;"));
    }
    OBJ(h->paint, METHOD(paint, "setTypeface", "(Landroid/graphics/Typeface;)Landroid/graphics/Typeface;"), face);
    float measured = (*e)->CallFloatMethod(e, h->paint, METHOD(paint, "measureText", "(Ljava/lang/String;)F"), text);
    if (measured + 3 < *width) *width = (int)measured + 3;
    // measureText rounds each run up. Preserve fractional positions when
    // Rattle composes several cached ASCII runs into a single numeric label.
    if (advance && measured + 3 <= *width) {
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
    jclass builder = CLASS("android/text/StaticLayout$Builder");
    jobject b = (*e)->CallStaticObjectMethod(e, builder, STATIC(builder, "obtain",
        "(Ljava/lang/CharSequence;IILandroid/text/TextPaint;I)Landroid/text/StaticLayout$Builder;"),
        text, 0, (*e)->GetStringLength(e, text), h->paint, *width);
    if (!b) return NULL;
    OBJ(b, METHOD(builder, "setIncludePad", "(Z)Landroid/text/StaticLayout$Builder;"), JNI_FALSE);
    OBJ(b, METHOD(builder, "setMaxLines", "(I)Landroid/text/StaticLayout$Builder;"), 1);
    jclass cut = CLASS("android/text/TextUtils$TruncateAt");
    jobject end = (*e)->GetStaticObjectField(e, cut, (*e)->GetStaticFieldID(e, cut, "END", "Landroid/text/TextUtils$TruncateAt;"));
    OBJ(b, METHOD(builder, "setEllipsize", "(Landroid/text/TextUtils$TruncateAt;)Landroid/text/StaticLayout$Builder;"), end);
    jobject layout = OBJ(b, METHOD(builder, "build", "()Landroid/text/StaticLayout;"));
    if (layout) *height = (*e)->CallIntMethod(e, layout, METHOD(CLASS("android/text/Layout"), "getHeight", "()I"));
    return layout;
}

// Low word: dimensions excluding the transparent guard. High word: optional
// advance in 1/64 px. Only ASCII fragments request it (bit 7, never an icon).
uint64_t rattle_mask(struct host *h, const uint8_t *bytes, uint32_t n, uint32_t style, int width) {
    JNIEnv *e = h->env;
    uint32_t advance = 0;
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
        uint64_t mask = text_mask(h, bytes, n, style, px, width);
        if (mask) return mask;
#endif
        if (!h->paint && !init_paint(h)) return 0;
    }
    if ((*e)->PushLocalFrame(e, 48) < 0) return 0;
    int height = width, baseline = 0;
    jobject shape = style >= 256 ? icon(h, style - 256, width)
                                 : line(h, bytes, n, style, px, &width, &height, fragment ? &advance : NULL, &baseline);
    jobject image = NULL;
    if (!failed(e) && shape && width > 0 && height > 0 && height <= 2046) {
        jclass bitmap = CLASS("android/graphics/Bitmap"), config = CLASS("android/graphics/Bitmap$Config");
        jobject alpha = (*e)->GetStaticObjectField(e, config, (*e)->GetStaticFieldID(e, config, "ALPHA_8", "Landroid/graphics/Bitmap$Config;"));
        image = (*e)->CallStaticObjectMethod(e, bitmap, STATIC(bitmap, "createBitmap",
            "(IILandroid/graphics/Bitmap$Config;)Landroid/graphics/Bitmap;"), width+2, height+2, alpha);
        if (image) {
            jclass canvas = CLASS("android/graphics/Canvas");
            jobject target = (*e)->NewObject(e, canvas, METHOD(canvas, "<init>", "(Landroid/graphics/Bitmap;)V"), image);
            if (target && baseline) {
                VOID(target, METHOD(canvas, "drawText", "(Ljava/lang/String;FFLandroid/graphics/Paint;)V"),
                     shape, 1.0, 1.0 + baseline, h->paint);
            } else if (target) {
                VOID(target, METHOD(canvas, "translate", "(FF)V"), 1.0, 1.0);
                jclass kind = CLASS(style >= 256 ? "android/graphics/drawable/Drawable" : "android/text/Layout");
                VOID(shape, METHOD(kind, "draw", "(Landroid/graphics/Canvas;)V"), target);
            }
        }
    }
    if (failed(e)) image = NULL;
    h->bitmap = (*e)->PopLocalFrame(e, image);
    return h->bitmap ? (uint64_t)advance << 32 | (uint32_t)height << 16 | (uint32_t)width : 0;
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
        ok = upload(texture, x, y, info.width, info.height, pixels, info.stride);
        AndroidBitmap_unlockPixels(e, h->bitmap);
    }
    (*e)->DeleteLocalRef(e, h->bitmap);
    h->bitmap = NULL;
    return ok;
}

void *rattle_assets(struct host *h) { return h->app->activity->assetManager; }
