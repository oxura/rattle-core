// SPDX-License-Identifier: Apache-2.0
#include "activity.h"
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/timerfd.h>
#include <unistd.h>

// The app lends neither model pointers nor scene geometry to the UI thread.
// Reuse the input buffer for the reply once Android has made its Strings.
struct draft {
    uint32_t token, title_n, value_n, limit;
    int x, y, width, height, padding, action_width, action_height, font;
    int tap_x, tap_y, start, end, input;
    bool search, multiline, rich, motion, dark, rtl;
    uint8_t bytes[];
};

enum { MAX_BYTES = 16384, CANCEL = 1, SUBMIT = 2, BORDERLESS_BUTTON = 16843563 };

#define CLASS(s) (*e)->FindClass(e, s)
#define METHOD(c,n,s) (*e)->GetMethodID(e, c, n, s)
#define STR(s) (*e)->NewStringUTF(e, s)
#define OBJ(o,m,...) (*e)->CallObjectMethod(e, o, m, ##__VA_ARGS__)
#define VOID(o,m,...) (*e)->CallVoidMethod(e, o, m, ##__VA_ARGS__)
#define CHECK(call) do { call; if ((*e)->ExceptionCheck(e)) goto failed; } while (0)

static void report(JNIEnv *e) {
    ERROR("Android text editor failed");
    if ((*e)->ExceptionCheck(e)) {
        (*e)->ExceptionDescribe(e);
        (*e)->ExceptionClear(e);
    }
}

// The first expiration posts the request to the UI looper. While editing,
// sample only the framework's latched button choice and visibility, not
// text or input events. No timer runs when the field is hidden or paused.
static bool arm(int fd, bool active) {
    struct itimerspec t = {0};
    if (active) {
        t.it_value.tv_nsec = 1;
        t.it_interval.tv_nsec = 32000000;
    }
    return timerfd_settime(fd, 0, &t, NULL) == 0;
}

bool rattle_edit(struct host *h, uint32_t token, const uint8_t *title, uint32_t title_n,
                 const uint8_t *value, uint32_t value_n, uint32_t limit, uint32_t mode,
                 const int32_t *bounds) {
    struct editor *ed = &h->editor;
    if (limit > MAX_BYTES || value_n > limit || title_n > INT32_MAX || ed->draft ||
        bounds[2] <= 0 || bounds[3] <= 0) return false;
    // Raw hints do not install a KeyListener that could silently rewrite
    // an invalid paste into a different, valid value.
    int input = 0;
    bool rich = mode == 16;
    if (rich) mode = 2;
    switch (mode) {
        case 0: case 1: case 2: break;
        case 3: input = 2; break;      // number
        case 8: input = 0x21; break;   // email
        case 9: input = 0x11; break;   // URI
        case 10: input = 3; break;     // phone
        case 11: input = 0x2002; break; // decimal
        default: return false;
    }
    size_t size = (size_t)title_n + value_n;
    struct draft *d = malloc(sizeof *d + (size > limit ? size : limit));
    if (!d) return false;
    int button = (64 * h->dpi * h->font + 8000) / 16000;
    int target = (48 * h->dpi + 80) / 160;
    if (button < target) button = target;
    // Preserve the entire editing measure for paragraphs and compact
    // fields. Only share a row when the editor keeps at least half of it.
    bool stacked = mode == 2 || bounds[2] < 4 * button;
    *d = (struct draft){
        .token = token, .title_n = title_n, .value_n = value_n, .limit = limit,
        .x = bounds[0], .y = bounds[1] < 0 ? 0 : bounds[1],
        .width = bounds[2], .height = bounds[3], .padding = (8 * h->dpi + 80) / 160,
        .action_width = button, .action_height = stacked ? target : 0,
        .font = (14 * h->font + 50) / 100, .search = mode == 1, .multiline = mode == 2,
        .tap_x = bounds[4], .tap_y = bounds[5], .start = bounds[6], .end = bounds[7],
        .input = input, .dark = h->dark, .rtl = bounds[8] != 0,
        .rich = rich, .motion = h->animate != 0
    };
    if (title_n) memcpy(d->bytes, title, title_n);
    if (value_n) memcpy(d->bytes + title_n, value, value_n);
    // Serialize the enqueue with resume/pause and closing the descriptor.
    pthread_mutex_lock(&h->app->mutex);
    ed->draft = d;
    bool queued = ed->fd >= 0 && (!ed->resumed || arm(ed->fd, true));
    if (!queued) ed->draft = NULL;
    pthread_mutex_unlock(&h->app->mutex);
    if (!queued) free(d);
    return queued;
}

// JNI's NewStringUTF/GetStringUTFChars use *modified* UTF-8. Only constants
// use those APIs: model strings include supplementary characters and NUL.
static jstring decode(JNIEnv *e, const uint8_t *data, jsize n) {
    jbyteArray bytes = (*e)->NewByteArray(e, n);
    if (!bytes) return NULL;
    if (n) (*e)->SetByteArrayRegion(e, bytes, 0, n, (const jbyte *)data);
    jclass string = CLASS("java/lang/String");
    return (*e)->NewObject(e, string, METHOD(string, "<init>", "([BLjava/lang/String;)V"), bytes, STR("UTF-8"));
}

static void keyboard(JNIEnv *e, struct editor *ed, bool show) {
    jclass view = CLASS("android/view/View"), imm = CLASS("android/view/inputmethod/InputMethodManager");
    jobject context, manager;
    CHECK(context = OBJ(ed->field, METHOD(view, "getContext", "()Landroid/content/Context;")));
    CHECK(manager = OBJ(context, METHOD(CLASS("android/content/Context"), "getSystemService",
                                         "(Ljava/lang/String;)Ljava/lang/Object;"), STR("input_method")));
    if (show) {
        CHECK((*e)->CallBooleanMethod(e, manager, METHOD(imm, "showSoftInput", "(Landroid/view/View;I)Z"), ed->field, 1));
    } else {
        jobject token;
        CHECK(token = OBJ(ed->field, METHOD(view, "getWindowToken", "()Landroid/os/IBinder;")));
        if (token) CHECK((*e)->CallBooleanMethod(e, manager, METHOD(imm, "hideSoftInputFromWindow",
                                                                   "(Landroid/os/IBinder;I)Z"), token, 0));
    }
    return;
failed:
    report(e);
}

static void finish(struct host *h, bool submit) {
    struct editor *ed = &h->editor;
    JNIEnv *e = h->app->activity->env;
    if (ed->resumed) arm(ed->fd, false);
    if (ed->panel) {
        keyboard(e, ed, false);
        VOID(ed->panel, METHOD(CLASS("android/app/Dialog"), "dismiss", "()V"));
        if ((*e)->ExceptionCheck(e)) report(e);
    }
    (*e)->DeleteGlobalRef(e, ed->panel);
    (*e)->DeleteGlobalRef(e, ed->actions);
    (*e)->DeleteGlobalRef(e, ed->field);
    ed->panel = ed->actions = ed->field = NULL;
    // Dismissal must also release the native editor token, otherwise
    // accessibility and hot reloading stay blocked until another render.
    if (!submit) ed->draft->value_n = UINT32_MAX;
    ed->submitted = true;
    ALooper_wake(h->app->looper);
}

static void show(struct host *h, JNIEnv *e) {
    struct editor *ed = &h->editor;
    struct draft *d = ed->draft;
    jobject activity = h->app->activity->clazz;
    jclass view = CLASS("android/view/View"), group = CLASS("android/widget/RadioGroup");
    jclass edit = CLASS("android/widget/EditText"), button = CLASS("android/widget/RadioButton");
    jclass params = CLASS("android/widget/RadioGroup$LayoutParams"), panel = CLASS("android/app/Dialog");
    jclass window = CLASS("android/view/Window"), attributes = CLASS("android/view/WindowManager$LayoutParams");
    jobject host, row, field, layout, proxy, content;
    CHECK(row = (*e)->NewObject(e, group, METHOD(group, "<init>", "(Landroid/content/Context;)V"), activity));
    CHECK(VOID(row, METHOD(group, "setOrientation", "(I)V"), 0));
    CHECK(VOID(row, METHOD(group, "setBaselineAligned", "(Z)V"), JNI_FALSE));
    content = row;
    if (d->action_height) {
        jclass column = CLASS("android/widget/LinearLayout");
        CHECK(content = (*e)->NewObject(e, column, METHOD(column, "<init>", "(Landroid/content/Context;)V"), activity));
        CHECK(VOID(content, METHOD(column, "setOrientation", "(I)V"), 1));
    }
    CHECK(VOID(content, METHOD(view, "setLayoutDirection", "(I)V"), d->rtl ? 1 : 0));
    CHECK(VOID(content, METHOD(view, "setBackgroundColor", "(I)V"), d->dark ? 0xff101c20 : 0xfffafcfb));
    // An autofill service must not be able to select a submit action.
    CHECK(VOID(content, METHOD(view, "setImportantForAutofill", "(I)V"), 8));
    CHECK(field = (*e)->NewObject(e, edit, METHOD(edit, "<init>", "(Landroid/content/Context;)V"), activity));
    jstring title, value;
    CHECK(title = decode(e, d->bytes, d->title_n));
    CHECK(value = decode(e, d->bytes + d->title_n, d->value_n));
    CHECK(VOID(field, METHOD(edit, "setHint", "(Ljava/lang/CharSequence;)V"), title));
    CHECK(VOID(field, METHOD(edit, "setTextColor", "(I)V"), d->dark ? 0xffeff9f6 : 0xff132e38));
    CHECK(VOID(field, METHOD(edit, "setHintTextColor", "(I)V"), d->dark ? 0xffbed2d5 : 0xff4c6270));
    // Some releases install a 5000 UTF-16-unit filter here. Never clip a
    // paste or composition: validate the complete byte string at submit.
    if (d->multiline) {
        // TYPE_CLASS_TEXT | TYPE_TEXT_FLAG_MULTI_LINE. Leave selection,
        // composing spans, undo, drag handles and cursor scrolling to EditText.
        CHECK(VOID(field, METHOD(edit, "setInputType", "(I)V"), 0x20001));
        CHECK(VOID(field, METHOD(edit, "setGravity", "(I)V"), 0x800033)); // START | TOP
        CHECK(VOID(field, METHOD(view, "setVerticalScrollBarEnabled", "(Z)V"), JNI_TRUE));
    } else {
        CHECK(VOID(field, METHOD(edit, "setSingleLine", "()V")));
        if (d->input) CHECK(VOID(field, METHOD(edit, "setRawInputType", "(I)V"), d->input));
    }
    jobjectArray filters;
    CHECK(filters = (*e)->NewObjectArray(e, 0, CLASS("android/text/InputFilter"), NULL));
    CHECK(VOID(field, METHOD(edit, "setFilters", "([Landroid/text/InputFilter;)V"), filters));
    // NO_FULLSCREEN | NO_EXTRACT_UI | DONE. Done hides the keyboard, but
    // only the explicit Save/Search action commits the draft.
    CHECK(VOID(field, METHOD(edit, "setImeOptions", "(I)V"), d->multiline ? 0x52000001 : 0x12000006));
    CHECK(VOID(field, METHOD(edit, "setTextSize", "(F)V"), 16.f));
    int pad = d->multiline ? d->padding : 0;
    CHECK(VOID(field, METHOD(view, "setPadding", "(IIII)V"), d->padding, pad, d->padding, pad));
    CHECK(VOID(field, METHOD(edit, "setText", "(Ljava/lang/CharSequence;)V"), value));
    CHECK(VOID(field, METHOD(view, "setTextDirection", "(I)V"), 2)); // FIRST_STRONG
    int length = (*e)->GetStringLength(e, value);
    if (d->start >= 0 && d->end >= d->start && d->end <= length) {
        CHECK(VOID(field, METHOD(edit, "setSelection", "(II)V"), d->start, d->end));
    } else CHECK(VOID(field, METHOD(edit, "setSelection", "(I)V"), length));
    jmethodID add = METHOD(CLASS("android/view/ViewGroup"), "addView",
                           "(Landroid/view/View;Landroid/view/ViewGroup$LayoutParams;)V");
    jmethodID dimensions = METHOD(params, "<init>", "(IIF)V");
    CHECK(layout = (*e)->NewObject(e, params, dimensions, d->action_height ? -1 : 0, d->action_height ? 0 : -1, 1.f));
    CHECK(VOID(content, add, field, layout));
    if (d->action_height) {
        CHECK(layout = (*e)->NewObject(e, params, dimensions, -1, d->action_height, 0.f));
        CHECK(VOID(content, add, row, layout));
    }

    int extra = d->action_height;
#ifdef RATTLE_DEVICE
    if (d->rich && (RATTLE_DEVICE & 128)) extra += d->action_height;
    jclass type = (*e)->GetObjectClass(e, activity);
    CHECK(VOID(activity, METHOD(type, "enhanceEditor", "(Landroid/widget/EditText;Landroid/widget/LinearLayout;IZZ)V"),
               field, content, d->action_height, d->rich && (RATTLE_DEVICE & 128), d->motion));
#endif
    // RadioGroup supplies the OS checked-change listener. Borderless actions
    // latch a choice for touch, keyboard and accessibility clicks alike.
    for (int id = CANCEL; id <= SUBMIT; ++id) {
        jobject action;
        CHECK(action = (*e)->NewObject(e, button, METHOD(button, "<init>",
            "(Landroid/content/Context;Landroid/util/AttributeSet;I)V"), activity, NULL, BORDERLESS_BUTTON));
        CHECK(VOID(action, METHOD(view, "setId", "(I)V"), id));
        CHECK(VOID(action, METHOD(button, "setButtonDrawable", "(Landroid/graphics/drawable/Drawable;)V"), NULL));
        CHECK(VOID(action, METHOD(button, "setAllCaps", "(Z)V"), JNI_FALSE));
        CHECK(VOID(action, METHOD(button, "setGravity", "(I)V"), 17));
        CHECK(VOID(action, METHOD(view, "setPadding", "(IIII)V"), 0, 0, 0, 0));
        CHECK(VOID(action, METHOD(button, "setMaxLines", "(I)V"), 1));
        CHECK(VOID(action, METHOD(button, "setAutoSizeTextTypeUniformWithConfiguration", "(IIII)V"),
                   10, d->font > 10 ? d->font : 11, 1, 1));
        int color = id == SUBMIT ? (d->dark ? 0xff65d7b1 : 0xff08775e) : (d->dark ? 0xffbed2d5 : 0xff4c6270);
        CHECK(VOID(action, METHOD(button, "setTextColor", "(I)V"), color));
        CHECK(VOID(action, METHOD(button, "setText", "(Ljava/lang/CharSequence;)V"),
                   STR(id == CANCEL ? "Cancel" : d->search ? "Search" : "Save")));
        CHECK(layout = (*e)->NewObject(e, params, dimensions, d->action_height ? 0 : d->action_width,
                                       -1, d->action_height ? 1.f : 0.f));
        CHECK(VOID(row, add, action, layout));
    }

    // NativeActivity owns the surface. PopupWindow subwindows disable
    // selection handles, so use a real DecorView as a row-sized, nonmodal
    // window. Android fits it to the area above the IME and handles Back.
    int theme = d->dark ? 16974376 : 16974396; // Theme.Material[.Light].Dialog.NoActionBar
    CHECK(proxy = (*e)->NewObject(e, panel, METHOD(panel, "<init>", "(Landroid/content/Context;I)V"), activity, theme));
    CHECK(host = OBJ(proxy, METHOD(panel, "getWindow", "()Landroid/view/Window;")));
    CHECK(VOID(host, METHOD(window, "setBackgroundDrawableResource", "(I)V"), 17170445)); // transparent
    CHECK(VOID(host, METHOD(window, "setElevation", "(F)V"), 0.f));
    CHECK(VOID(proxy, METHOD(panel, "setContentView", "(Landroid/view/View;)V"), content));
    CHECK(VOID(proxy, METHOD(panel, "setCanceledOnTouchOutside", "(Z)V"), JNI_TRUE));
    CHECK(VOID(host, METHOD(window, "clearFlags", "(I)V"), 2)); // DIM_BEHIND
    CHECK(VOID(host, METHOD(window, "addFlags", "(I)V"), 0x40020)); // WATCH_OUTSIDE_TOUCH | NOT_TOUCH_MODAL
    CHECK(VOID(host, METHOD(window, "setWindowAnimations", "(I)V"), 0));
    CHECK(VOID(host, METHOD(window, "setSoftInputMode", "(I)V"), 0x15)); // RESIZE | ALWAYS_VISIBLE
    CHECK(VOID(host, METHOD(window, "setGravity", "(I)V"), 0x33)); // TOP | LEFT
    CHECK(VOID(host, METHOD(window, "setLayout", "(II)V"), d->width, d->height + extra));
    CHECK(layout = OBJ(host, METHOD(window, "getAttributes", "()Landroid/view/WindowManager$LayoutParams;")));
    CHECK((*e)->SetIntField(e, layout, (*e)->GetFieldID(e, attributes, "x", "I"), d->x));
    CHECK((*e)->SetIntField(e, layout, (*e)->GetFieldID(e, attributes, "y", "I"), d->y));
    CHECK(ed->showing = METHOD(panel, "isShowing", "()Z"));
    CHECK(ed->checked = METHOD(group, "getCheckedRadioButtonId", "()I"));
    CHECK(ed->field = (*e)->NewGlobalRef(e, field));
    CHECK(ed->actions = (*e)->NewGlobalRef(e, row));
    CHECK(ed->panel = (*e)->NewGlobalRef(e, proxy));
    ed->request_ime = true;
    CHECK((*e)->CallBooleanMethod(e, field, METHOD(view, "requestFocus", "()Z")));
    CHECK(VOID(proxy, METHOD(panel, "show", "()V")));
    return;
failed:
    report(e);
    finish(h, false);
}

static void collect(struct host *h, JNIEnv *e) {
    struct editor *ed = &h->editor;
    struct draft *d = ed->draft;
    bool showing;
    int action;
    CHECK(showing = (*e)->CallBooleanMethod(e, ed->panel, ed->showing));
    CHECK(action = (*e)->CallIntMethod(e, ed->actions, ed->checked));
    if (!showing || action == CANCEL) goto cancel;
    if (action != SUBMIT) {
        if (!ed->resumed) return;
        if (ed->request_ime) {
            bool focused;
            CHECK(focused = (*e)->CallBooleanMethod(e, ed->field, METHOD(CLASS("android/view/View"), "hasWindowFocus", "()Z")));
            if (focused) {
                // Only the laid-out EditText knows the visual order of mixed
                // scripts, shaping clusters, line breaks and scroll offsets.
                if (d->start < 0 && d->tap_x >= 0 && d->tap_y >= 0 && d->value_n) {
                    jclass text = CLASS("android/widget/EditText");
                    int width, left, pos;
                    jclass view = CLASS("android/view/View");
                    CHECK(width = (*e)->CallIntMethod(e, ed->field, METHOD(view, "getWidth", "()I")));
                    CHECK(left = (*e)->CallIntMethod(e, ed->field, METHOD(view, "getLeft", "()I")));
                    if (d->tap_x >= left && d->tap_x < left + width) {
                        CHECK(pos = (*e)->CallIntMethod(e, ed->field, METHOD(text, "getOffsetForPosition", "(FF)I"),
                                                        (float)(d->tap_x - left), (float)d->tap_y));
                        if (pos >= 0) CHECK(VOID(ed->field, METHOD(text, "setSelection", "(I)V"), pos));
                    }
                }
                keyboard(e, ed, true);
                ed->request_ime = false;
            }
        }
        return;
    }
    // A UTF-16 unit costs at least one UTF-8 byte. Reject huge pastes
    // without first making two more copies of them.
    jclass edit = CLASS("android/widget/EditText");
    uint32_t n;
    jbyteArray bytes = NULL;
    bool valid = true;
    CHECK(n = (*e)->CallIntMethod(e, ed->field, METHOD(edit, "length", "()I")));
    if (n && n <= d->limit) {
        jobject editable;
        jstring text;
        CHECK(editable = OBJ(ed->field, METHOD(edit, "getText", "()Landroid/text/Editable;")));
        CHECK(text = OBJ(editable, METHOD(CLASS("java/lang/Object"), "toString", "()Ljava/lang/String;")));
        // getBytes silently replaces incomplete surrogates with '?'. A
        // composition may still be in progress; keep the draft editable.
        const jchar *units;
        CHECK(units = (*e)->GetStringChars(e, text, NULL));
        if (!units) goto failed;
        for (uint32_t i = 0; i < n; ++i) {
            if (units[i] < 0xd800 || units[i] > 0xdfff) continue;
            if (units[i] >= 0xdc00 || ++i == n || units[i] < 0xdc00 || units[i] > 0xdfff) {
                valid = false;
                break;
            }
        }
        (*e)->ReleaseStringChars(e, text, units);
        if (valid) {
            CHECK(bytes = OBJ(text, METHOD(CLASS("java/lang/String"), "getBytes", "(Ljava/lang/String;)[B"), STR("UTF-8")));
            n = (*e)->GetArrayLength(e, bytes);
        }
    }
    if (!valid || n > d->limit) {
        char error[64];
        if (valid) snprintf(error, sizeof error, "Limit: %u UTF-8 bytes", d->limit);
        else snprintf(error, sizeof error, "Finish composing the text");
        CHECK(VOID(ed->actions, METHOD(CLASS("android/widget/RadioGroup"), "clearCheck", "()V")));
        CHECK((*e)->CallBooleanMethod(e, ed->field, METHOD(edit, "requestFocus", "()Z")));
        CHECK(VOID(ed->field, METHOD(edit, "setError", "(Ljava/lang/CharSequence;)V"), STR(error)));
        return;
    }
    if (n) CHECK((*e)->GetByteArrayRegion(e, bytes, 0, n, (jbyte *)d->bytes));
    d->value_n = n;
    finish(h, true);
    return;
failed:
    report(e);
cancel:
    finish(h, false);
}

static int tick(int fd, int events, void *opaque) {
    (void)events;
    struct host *h = opaque;
    uint64_t count;
    if (TEMP_FAILURE_RETRY(read(fd, &count, sizeof count)) != sizeof count) return 1;
    JNIEnv *e = h->app->activity->env;
    if ((*e)->PushLocalFrame(e, 64) < 0) {
        report(e);
        finish(h, false);
    } else {
        if (h->editor.panel) collect(h, e);
        else show(h, e);
        (*e)->PopLocalFrame(e, NULL);
    }
    return 1;
}

void editor_resume(struct host *h) {
    struct editor *ed = &h->editor;
    int fd = ed->fd;
    if (fd < 0) {
        fd = timerfd_create(CLOCK_MONOTONIC, TFD_CLOEXEC | TFD_NONBLOCK);
        if (fd < 0 || ALooper_addFd(ALooper_forThread(), fd, ALOOPER_POLL_CALLBACK,
                                   ALOOPER_EVENT_INPUT, tick, h) != 1) {
            if (fd >= 0) close(fd);
            ERROR("Could not register Android editor");
            return;
        }
    }
    pthread_mutex_lock(&h->app->mutex);
    ed->fd = fd;
    ed->resumed = true;
    if (!ed->submitted && ed->draft) arm(fd, true);
    pthread_mutex_unlock(&h->app->mutex);
}

void editor_pause(struct host *h) {
    struct editor *ed = &h->editor;
    pthread_mutex_lock(&h->app->mutex);
    ed->resumed = false;
    if (ed->fd >= 0) arm(ed->fd, false);
    pthread_mutex_unlock(&h->app->mutex);
    // Process a click already latched before the pause/save handshake. An
    // unconfirmed draft stays in the EditText, never in the model snapshot.
    if (ed->panel) collect(h, h->app->activity->env);
}

void editor_detach(struct host *h) {
    struct editor *ed = &h->editor;
    if (ed->panel) finish(h, false);
    pthread_mutex_lock(&h->app->mutex);
    int fd = ed->fd;
    ed->fd = -1;
    pthread_mutex_unlock(&h->app->mutex);
    if (fd >= 0) {
        ALooper_removeFd(ALooper_forThread(), fd);
        close(fd);
    }
}

int editor_deliver(struct host *h) {
    struct editor *ed = &h->editor;
    struct draft *d = atomic_exchange(&ed->draft, NULL);
    ed->submitted = false;
    if (d->value_n && d->value_n != UINT32_MAX) memcpy(h->model, d->bytes, d->value_n);
    int status = (int)rattle_entry((uint8_t *)h, 15, d->token, d->value_n);
    free(d);
    return status;
}

void editor_release(struct host *h) {
    free(h->editor.draft);
}
