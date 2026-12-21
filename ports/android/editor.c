// SPDX-License-Identifier: Apache-2.0
#include "activity.h"
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/eventfd.h>
#include <unistd.h>

// A single outstanding edit owns the input bytes until the UI has made its
// Strings. Reuse that storage for the reply; never retain model pointers.
struct draft {
    uint32_t token, title_n, value_n, limit;
    int inset;
    bool search;
    uint8_t bytes[];
};

enum { MAX_BYTES = 16384, POSITIVE = -1, NEGATIVE = -2, SUBMIT = 1 };

#define CLASS(s) (*e)->FindClass(e, s)
#define METHOD(c,n,s) (*e)->GetMethodID(e, c, n, s)
#define STATIC(c,n,s) (*e)->GetStaticMethodID(e, c, n, s)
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

// AlertDialog can send a Message instead of calling a Java listener. Give
// it a mailbox on the existing app thread, not the main (Java) message loop
// which would consume it. The app polls only its native looper; hasMessages
// therefore records an explicit positive click, even for an unchanged value.
static bool mailbox(struct host *h) {
    struct editor *ed = &h->editor;
    JNIEnv *e = h->env;
    if (ed->handler) return true;
    jclass looper = CLASS("android/os/Looper");
    jclass handler = CLASS("android/os/Handler");
    if (!ed->looper) {
        CHECK((*e)->CallStaticVoidMethod(e, looper, STATIC(looper, "prepare", "()V")));
        CHECK(ed->looper = (*e)->CallStaticObjectMethod(e, looper,
            STATIC(looper, "myLooper", "()Landroid/os/Looper;")));
    }
    jobject local;
    CHECK(local = (*e)->NewObject(e, handler, METHOD(handler, "<init>", "(Landroid/os/Looper;)V"), ed->looper));
    CHECK(ed->handler = (*e)->NewGlobalRef(e, local));
    (*e)->DeleteLocalRef(e, local);
    (*e)->DeleteLocalRef(e, handler);
    (*e)->DeleteLocalRef(e, looper);
    return true;
failed:
    report(e);
    return false;
}

bool rattle_edit(struct host *h, uint32_t token, const uint8_t *title, uint32_t title_n,
                 const uint8_t *value, uint32_t value_n, uint32_t limit, uint32_t search) {
    struct editor *ed = &h->editor;
    if (limit > MAX_BYTES || value_n > limit || title_n > INT32_MAX || ed->draft || !mailbox(h)) return false;
    size_t size = (size_t)title_n + value_n;
    struct draft *d = malloc(sizeof *d + (size > limit ? size : limit));
    if (!d) return false;
    *d = (struct draft){token, title_n, value_n, limit, (int)((20*h->dpi + 80)/160), search == 1};
    if (title_n) memcpy(d->bytes, title, title_n);
    if (value_n) memcpy(d->bytes + title_n, value, value_n);
    // onDestroy removes and closes the fd on the looper that owns its
    // callback. Serialize just the enqueue with that close, never a JNI call.
    pthread_mutex_lock(&h->app->mutex);
    ed->draft = d;
    bool queued = ed->fd >= 0 && TEMP_FAILURE_RETRY(eventfd_write(ed->fd, 1)) == 0;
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

static void forget(JNIEnv *e, struct editor *ed) {
    (*e)->DeleteGlobalRef(e, ed->dialog);
    (*e)->DeleteGlobalRef(e, ed->field);
    ed->dialog = ed->field = NULL;
}

static void dismiss(JNIEnv *e, struct editor *ed) {
    if (!ed->dialog) return;
    VOID(ed->dialog, METHOD(CLASS("android/app/Dialog"), "dismiss", "()V"));
    if ((*e)->ExceptionCheck(e)) report(e);
    forget(e, ed);
}

static bool show(JNIEnv *e, struct editor *ed, jobject activity) {
    struct draft *d = ed->draft;
    jclass builder = CLASS("android/app/AlertDialog$Builder");
    jclass alert = CLASS("android/app/AlertDialog");
    jclass edit = CLASS("android/widget/EditText");
    jobject b, dialog, context, field, window, message;
    CHECK(b = (*e)->NewObject(e, builder, METHOD(builder, "<init>", "(Landroid/content/Context;)V"), activity));
    CHECK(dialog = OBJ(b, METHOD(builder, "create", "()Landroid/app/AlertDialog;")));
    CHECK(context = OBJ(dialog, METHOD(alert, "getContext", "()Landroid/content/Context;")));
    CHECK(field = (*e)->NewObject(e, edit, METHOD(edit, "<init>", "(Landroid/content/Context;)V"), context));
    jstring title, value;
    CHECK(title = decode(e, d->bytes, d->title_n));
    CHECK(value = decode(e, d->bytes + d->title_n, d->value_n));
    CHECK(VOID(dialog, METHOD(alert, "setTitle", "(Ljava/lang/CharSequence;)V"), title));
    CHECK(VOID(field, METHOD(edit, "setHint", "(Ljava/lang/CharSequence;)V"), title));

    // Never clip a paste or an IME composition. Some Android releases add
    // a 5000 UTF-16-unit filter in setSingleLine. Validate bytes on submit.
    CHECK(VOID(field, METHOD(edit, "setSingleLine", "()V")));
    jobjectArray filters;
    CHECK(filters = (*e)->NewObjectArray(e, 0, CLASS("android/text/InputFilter"), NULL));
    CHECK(VOID(field, METHOD(edit, "setFilters", "([Landroid/text/InputFilter;)V"), filters));
    // IME_FLAG_NO_EXTRACT_UI | IME_ACTION_DONE: keep dialog actions reachable
    // in landscape. Done hides the keyboard; only Save/Search commits.
    CHECK(VOID(field, METHOD(edit, "setImeOptions", "(I)V"), 0x10000006));
    CHECK(VOID(field, METHOD(edit, "setMinHeight", "(I)V"), d->inset * 48 / 20));
    CHECK(VOID(field, METHOD(edit, "setText", "(Ljava/lang/CharSequence;)V"), value));
    CHECK(VOID(field, METHOD(edit, "setSelection", "(I)V"), (*e)->GetStringLength(e, value)));
    CHECK(VOID(dialog, METHOD(alert, "setView", "(Landroid/view/View;IIII)V"),
               field, d->inset, d->inset/2, d->inset, 0));
    CHECK(message = OBJ(ed->handler, METHOD(CLASS("android/os/Handler"), "obtainMessage", "(I)Landroid/os/Message;"), SUBMIT));
    jmethodID button = METHOD(alert, "setButton", "(ILjava/lang/CharSequence;Landroid/os/Message;)V");
    CHECK(VOID(dialog, button, NEGATIVE, STR("Cancel"), NULL));
    CHECK(VOID(dialog, button, POSITIVE, STR(d->search ? "Search" : "Save"), message));
    CHECK(window = OBJ(dialog, METHOD(alert, "getWindow", "()Landroid/view/Window;")));
    // SOFT_INPUT_ADJUST_RESIZE | SOFT_INPUT_STATE_ALWAYS_VISIBLE
    CHECK(VOID(window, METHOD(CLASS("android/view/Window"), "setSoftInputMode", "(I)V"), 0x15));
    CHECK((*e)->CallBooleanMethod(e, field, METHOD(edit, "requestFocus", "()Z")));
    CHECK(ed->dialog = (*e)->NewGlobalRef(e, dialog));
    CHECK(ed->field = (*e)->NewGlobalRef(e, field));
    CHECK(VOID(dialog, METHOD(alert, "show", "()V")));
    return true;
failed:
    report(e);
    dismiss(e, ed);
    return false;
}

static int open_dialog(int fd, int events, void *opaque) {
    (void)events;
    struct host *h = opaque;
    eventfd_t count;
    if (TEMP_FAILURE_RETRY(eventfd_read(fd, &count)) != 0) return 1;
    ANativeActivity *a = h->app->activity;
    JNIEnv *e = a->env;
    if ((*e)->PushLocalFrame(e, 40) < 0) report(e);
    else {
        bool shown = show(e, &h->editor, a->clazz);
        (*e)->PopLocalFrame(e, NULL);
        if (shown) return 1;
    }
    free(atomic_exchange(&h->editor.draft, NULL));
    return 1;
}

void editor_attach(struct host *h) {
    if (h->editor.fd >= 0) return;
    int fd = eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK);
    if (fd < 0 || ALooper_addFd(ALooper_forThread(), fd, ALOOPER_POLL_CALLBACK,
                               ALOOPER_EVENT_INPUT, open_dialog, h) != 1) {
        if (fd >= 0) close(fd);
        ERROR("Could not register Android editor");
        return;
    }
    pthread_mutex_lock(&h->app->mutex);
    h->editor.fd = fd;
    pthread_mutex_unlock(&h->app->mutex);
}

// The dialog sends the button Message before it dismisses. A focus change
// while the dialog is still up (home, keyboard, system overlay) is not a
// submission. Cancel, Back and outside dismissal never send that Message.
void editor_collect(struct host *h, bool interactive) {
    struct editor *ed = &h->editor;
    if (!ed->dialog) return;
    JNIEnv *e = h->app->activity->env;
    jclass dialog = CLASS("android/app/Dialog");
    jclass handler = CLASS("android/os/Handler");
    bool showing, accepted;
    CHECK(showing = (*e)->CallBooleanMethod(e, ed->dialog, METHOD(dialog, "isShowing", "()Z")));
    CHECK(accepted = (*e)->CallBooleanMethod(e, ed->handler, METHOD(handler, "hasMessages", "(I)Z"), SUBMIT));
    if (!accepted && showing) return;
    if (!accepted) goto cancel;
    CHECK(VOID(ed->handler, METHOD(handler, "removeMessages", "(I)V"), SUBMIT));
    if (showing) CHECK(VOID(ed->dialog, METHOD(dialog, "dismiss", "()V")));
    struct draft *d = ed->draft;
    jclass edit = CLASS("android/widget/EditText");
    // A UTF-16 unit costs at least one UTF-8 byte. Reject huge pastes
    // without first making two more copies of them.
    uint32_t n;
    jbyteArray bytes = NULL;
    CHECK(n = (*e)->CallIntMethod(e, ed->field, METHOD(edit, "length", "()I")));
    if (n && n <= d->limit) {
        jobject editable;
        jstring text;
        CHECK(editable = OBJ(ed->field, METHOD(edit, "getText", "()Landroid/text/Editable;")));
        CHECK(text = OBJ(editable, METHOD(CLASS("java/lang/Object"), "toString", "()Ljava/lang/String;")));
        CHECK(bytes = OBJ(text, METHOD(CLASS("java/lang/String"), "getBytes", "(Ljava/lang/String;)[B"), STR("UTF-8")));
        n = (*e)->GetArrayLength(e, bytes);
    }
    if (n > d->limit) {
        if (!interactive) goto cancel;
        // EditText.setError opens a popup over the dialog buttons on compact screens.
        char error[64];
        snprintf(error, sizeof error, "Limit: %u UTF-8 bytes", d->limit);
        CHECK(VOID(ed->dialog, METHOD(dialog, "setTitle", "(Ljava/lang/CharSequence;)V"), STR(error)));
        CHECK(VOID(ed->dialog, METHOD(dialog, "show", "()V")));
        return;
    }
    if (n) CHECK((*e)->GetByteArrayRegion(e, bytes, 0, n, (jbyte *)d->bytes));
    d->value_n = n;
    forget(e, ed);
    ed->submitted = true;
    return;
failed:
    report(e);
cancel:
    dismiss(e, ed);
    free(atomic_exchange(&ed->draft, NULL));
}

void editor_detach(struct host *h) {
    struct editor *ed = &h->editor;
    pthread_mutex_lock(&h->app->mutex);
    int fd = ed->fd;
    ed->fd = -1;
    pthread_mutex_unlock(&h->app->mutex);
    if (fd >= 0) {
        ALooper_removeFd(ALooper_forThread(), fd);
        close(fd);
    }
    editor_collect(h, false);
    dismiss(h->app->activity->env, ed);
}

static int32_t rattle_edited(struct host *h, uint32_t token, const uint8_t *text, uint32_t len) {
    if (len > MAX_BYTES) return 0;
    if (len) memcpy(h->model, text, len);
    return rattle_entry((uint8_t *)h, 15, token, len) != 0;
}

int editor_deliver(struct host *h) {
    struct editor *ed = &h->editor;
    if (!atomic_exchange(&ed->submitted, false)) return 0;
    struct draft *d = atomic_exchange(&ed->draft, NULL);
    int status = rattle_edited(h, d->token, d->bytes, d->value_n);
    free(d);
    return status ? 1 : -1;
}

void editor_release(struct host *h) {
    struct editor *ed = &h->editor;
    free(ed->draft);
    if (!ed->looper) return;
    JNIEnv *e = h->env;
    (*e)->DeleteGlobalRef(e, ed->handler);
    jclass looper = CLASS("android/os/Looper");
    // Quit before entering loop so MessageQueue disposes its native handle
    // without waiting for work. This thread owns no Java listeners.
    CHECK(VOID(ed->looper, METHOD(looper, "quit", "()V")));
    CHECK((*e)->CallStaticVoidMethod(e, looper, STATIC(looper, "loop", "()V")));
    return;
failed:
    report(e);
}
