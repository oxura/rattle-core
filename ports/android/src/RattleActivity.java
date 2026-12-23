// SPDX-License-Identifier: Apache-2.0
package org.oxura.rattle;

import android.animation.ObjectAnimator;
import android.app.Activity;
import android.app.AlertDialog;
import android.app.DatePickerDialog;
import android.os.Build;
import android.os.Bundle;
import android.text.Editable;
import android.text.InputType;
import android.text.TextWatcher;
import android.util.SparseArray;
import android.view.Gravity;
import android.view.KeyEvent;
import android.view.View;
import android.view.inputmethod.EditorInfo;
import android.view.inputmethod.InputMethodManager;
import android.widget.*;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.Calendar;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.Executors;
import java.util.concurrent.FutureTask;

/** Android owns native controls, drafts and frame scheduling, never application data. */
public final class RattleActivity extends Activity {
    static { System.loadLibrary("rattle"); }
    private static native long render(ByteBuffer session, long operation, int token, int value);

    private static final int OPEN = 0, PRESS = 1, TOGGLE = 2, SUBMIT = 3, SAVE = 4,
        CLOSE = 5, CONFIG = 6, STORE = 7, CHANGE = 8, PICK = 9, LIST_ROWS = 15;
    private static final int BODY_ONLY = 1 << 24, QUIET = 1 << 25, PERSIST = 1 << 26;
    private static final int ATTACH_STORE = 1 << 8, ATTACHED = 1 << 27, PATCH = 1 << 28;
    private static final int TITLE = 1, HEADING = 2, TEXT = 3, ERROR = 4, METRIC = 5,
        PROGRESS = 6, NUMBER = 7, PRIMARY = 8, SECONDARY = 9, SEND = 10, FIELD = 11, CHECK = 12,
        PAGE = 13, BACK = 14, FOCUS = 15, EDIT = 16, BODY = 17, SEED = 18, DATE = 19,
        DATE_VALUE = 20, ACCESSORY = 21, LINK = 22;
    static final int CAPACITY = 65536;
    private static final int MAX_INPUT = 16384;
    // The last 16 KiB are private to Rattle. Native allocations belong to this activity.
    private final ByteBuffer buffer = ByteBuffer.allocateDirect(CAPACITY + 16384).order(ByteOrder.LITTLE_ENDIAN);
    private SparseArray<Node> nodes = new SparseArray<>(), next = new SparseArray<>();
    private final SparseArray<Node> header = new SparseArray<>();
    private LinearLayout column;
    private ScrollView scroll;
    private SceneList scene;
    private int viewport, gutter;
    private long openOperation;

    private static long pair(String code) {
        return code.length() == 2 ? code.charAt(0) | (long)code.charAt(1) << 8 : 0;
    }
    private boolean stackMetrics, resetDrafts, binding, opened, dirty;
    private int page, bodyStart, saveId;
    private Node back;
    private LocalStore store;
    private Object backCallback;
    private boolean worker;
    private FutureTask<Long> pending;
    private static final class Model {
        static final java.util.concurrent.Executor worker =
            Executors.newSingleThreadExecutor(r -> new Thread(r, "RattleModel"));
    }
    private boolean opening;

    private int dp(int n) { return Math.round(n * getResources().getDisplayMetrics().density); }

    @Override protected void onCreate(Bundle saved) {
        super.onCreate(saved);
        android.content.res.Configuration config = getResources().getConfiguration();
        int margin = Math.max(24, (config.screenWidthDp - 580) / 2);
        gutter = dp(margin);
        viewport = Math.max(1, config.screenWidthDp - 2 * margin) | (Math.round(config.fontScale * 100) << 16);
        if ((config.uiMode & android.content.res.Configuration.UI_MODE_NIGHT_MASK)
                == android.content.res.Configuration.UI_MODE_NIGHT_YES) viewport |= Integer.MIN_VALUE;
        java.util.Locale locale = config.getLocales().get(0);
        openOperation = OPEN | (pair(locale.getLanguage()) << 32) | (pair(locale.getCountry()) << 48);
        if (config.getLayoutDirection() == android.view.View.LAYOUT_DIRECTION_RTL) viewport |= 1 << 30;
        stackMetrics = config.fontScale > 1.3f || config.screenWidthDp < 320;
        long options = render(buffer, CONFIG, 0, 0);
        worker = (options & 4) != 0;
        // Scene-only windows already have an EGL renderer. Don't start another one for the decor.
        if ((options & 2) == 0) getWindow().addFlags(android.view.WindowManager.LayoutParams.FLAG_HARDWARE_ACCELERATED);
        else SceneRenderer.preload();
        if ((options & 1) != 0) store = new LocalStore(getFilesDir());
        byte[] model = saved == null ? null : saved.getByteArray("model");
        resetDrafts = saved != null && (model == null || model.length < 4 || model.length > CAPACITY);
        if (model != null && !resetDrafts) {
            mount(open(model), false);
            if (store != null && saved.getBoolean("dirty") && !resetDrafts) persist(-1);
        } else if (store != null) load();
        else if (worker) background(OPEN, viewport, 0);
        else mount(open(null), false);
    }

    // Exactly one owner of the session and scratch. Completion also runs
    // synchronously before save/close, without waiting for a UI callback.
    private void background(int op, int token, int value) {
        if (scene != null) scene.busy(true);
        opening = op == OPEN;
        FutureTask<Long> task = new FutureTask<>(() -> render(buffer, op == OPEN ? openOperation : op, token, value)) {
            @Override protected void done() {
                runOnUiThread(() -> { if (pending == this) finishPending(); });
            }
        };
        pending = task;
        Model.worker.execute(task);
    }

    private void finishPending() {
        if (pending == null) return;
        long result;
        try { result = pending.get(); }
        catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            throw new IllegalStateException(e);
        } catch (ExecutionException e) { throw new IllegalStateException(e.getCause()); }
        pending = null;
        if (scene != null) scene.busy(false);
        if (opening) mount(result, false);
        else complete(result);
    }

    private long open(byte[] model) {
        int size = model == null ? 0 : model.length;
        buffer.position(0).limit(CAPACITY);
        if (model != null) buffer.put(model);
        return render(buffer, openOperation, viewport, size);
    }

    private void mount(long result, boolean fromDisk) {
        opened = true;
        if ((int)(result >>> 32) == -1) {
            resetDrafts = true;
            if (fromDisk) {
                render(buffer, CLOSE, 0, 0);
                opened = false;
                loadFailed();
                return;
            }
            if (store != null) {
                render(buffer, CLOSE, 0, 0);
                opened = false;
                load();
                return;
            }
        }
        apply((int)result, 0, false);
    }

    private void load() {
        // Exclusive handoff: while opened is false only the worker owns the
        // buffer. Even if Android destroys us mid-load, release the new model.
        store.load(this::open, (frame, error) -> {
            if (isDestroyed() || isFinishing()) {
                if (error == null) render(buffer, CLOSE, 0, 0);
                return;
            }
            if (error != null) loadFailed();
            else mount(frame, true);
        });
    }

    private void loadFailed() {
        new AlertDialog.Builder(this).setMessage(R.string.read_failed).setCancelable(false)
            .setPositiveButton(R.string.retry, (dialog, which) -> load())
            .setNegativeButton(android.R.string.cancel, (dialog, which) -> finish()).show();
    }

    private byte[] snapshot(int op) {
        int size = (int)render(buffer, op, 0, 0);
        buffer.position(0).limit(CAPACITY);
        return copySnapshot(size);
    }

    private byte[] copySnapshot(int size) {
        if (size < 4 || size > buffer.remaining()) throw new IllegalStateException("Invalid Rattle snapshot");
        byte[] model = new byte[size];
        buffer.get(model);
        return model;
    }

    private void persist(int attachedAt) {
        // A retry from the write-error dialog may race a new press.
        finishPending();
        dirty = true;
        int id = ++saveId;
        byte[] model;
        if (attachedAt >= 0) {
            buffer.limit(CAPACITY).position(attachedAt);
            model = copySnapshot(buffer.getInt());
        } else model = snapshot(STORE);
        store.save(model, (ignored, error) -> {
            if (id != saveId || isDestroyed() || isFinishing()) return;
            if (error == null) { dirty = false; return; }
            new AlertDialog.Builder(this).setMessage(R.string.write_failed)
                .setPositiveButton(R.string.retry, (dialog, which) -> persist(-1))
                .setNegativeButton(android.R.string.cancel, null).show();
        });
    }

    @Override protected void onPause() {
        if (scene != null) scene.onPause();
        super.onPause();
    }

    @Override protected void onResume() {
        super.onResume();
        if (scene != null) scene.onResume();
    }

    @Override protected void onDestroy() {
        finishPending();
        if (opened) render(buffer, CLOSE, 0, 0);
        opened = false;
        super.onDestroy();
    }

    @Override protected void onRestoreInstanceState(Bundle saved) {
        // An old model must not populate unrelated new fields with old drafts.
        binding = true;
        super.onRestoreInstanceState(resetDrafts ? new Bundle() : saved);
        binding = false;
    }

    @Override protected void onSaveInstanceState(Bundle saved) {
        finishPending();
        super.onSaveInstanceState(saved);
        if (opened) {
            saved.putByteArray("model", snapshot(SAVE));
            saved.putBoolean("dirty", dirty);
        }
    }

    private void submit(Node node, int operation) {
        byte[] text = node.input.getText().toString().getBytes(StandardCharsets.UTF_8);
        if (text.length > MAX_INPUT) {
            node.input.setError(getString(R.string.too_long));
            return;
        }
        buffer.position(0).limit(CAPACITY);
        buffer.put(text);
        dispatch(operation, node.arg, text.length);
    }

    private void dispatch(int operation, int token, int value) {
        if (pending != null) return;
        int op = store == null ? operation : operation | ATTACH_STORE;
        if (worker && operation == PRESS) background(op, token, value);
        else complete(render(buffer, op, token, value));
    }

    private void complete(long result) {
        int flags = (int)(result >>> 32);
        // Binding a virtual list may request rows and overwrite the scratch.
        if ((flags & PERSIST) != 0 && (flags & ATTACHED) != 0) {
            persist((int)result);
        }
        apply((int)result, flags, true);
        if ((flags & PERSIST) != 0 && (flags & ATTACHED) == 0) {
            if (store == null) throw new IllegalStateException("Application did not opt into persistence");
            persist(-1);
        }
    }

    private static void copyNodes(SparseArray<Node> from, SparseArray<Node> to) {
        to.clear();
        for (int i = 0; i < from.size(); ++i) to.append(from.keyAt(i), from.valueAt(i));
    }

    private void apply(int size, int flags, boolean animate) {
        binding = true;
        int clear = flags & 0x00ffffff;
        if (clear != 0) {
            Node field = nodes.get(clear);
            if (field != null && field.input != null) field.input.setText("");
        }
        if ((flags & QUIET) != 0) { binding = false; return; }
        if (size <= 0 || size > CAPACITY) throw new IllegalStateException("Invalid Rattle event, key or capacity");
        buffer.position(0).limit(size);
        boolean partial = (flags & BODY_ONLY) != 0;
        if (SceneFrame.starts(buffer)) {
            if (partial) throw new IllegalStateException("Scene lists require a full frame");
            if (scene == null) {
                scene = new SceneList(this, gutter, new SceneList.Host() {
                    public ByteBuffer labels(int start, int count) {
                        if (!opened || pending != null) throw new IllegalStateException("List is not available");
                        int bytes = (int)render(buffer, LIST_ROWS, start, count);
                        if (bytes <= 0 || bytes > CAPACITY) throw new IllegalStateException("Invalid list window");
                        return buffer.position(0).limit(bytes);
                    }
                    public long pointer(int op, int x, int y, int time, int slop) {
                        buffer.limit(CAPACITY).putInt(0, x).putInt(4, y);
                        return render(buffer, op, time, slop);
                    }
                    public void slide(SceneFrame.Item item, int value) { dispatch(14, item.token, value); }
                    public void activate(SceneFrame.Item item) {
                        if (item.kind == SceneFrame.TILE || item.kind == SceneFrame.SWITCH)
                            dispatch(TOGGLE, item.token, item.checked ? 0 : 1);
                        else dispatch(PRESS, item.token, 0);
                    }
                });
                FrameLayout root = new FrameLayout(this);
                root.setFitsSystemWindows(true);
                root.addView(scene);
                setContentView(root);
                nodes.clear();
                header.clear();
                column = null;
                scroll = null;
                back = null;
            }
            scene.bind(buffer, (flags & PATCH) != 0);
            if (Build.VERSION.SDK_INT >= 33) syncBack();
            binding = false;
            return;
        }
        if (scroll == null) {
            scene = null;
            page = 0;
            scroll = new ScrollView(this);
            scroll.setFitsSystemWindows(true);
            column = new LinearLayout(this);
            column.setOrientation(LinearLayout.VERTICAL);
            column.setPadding(gutter, dp(12), gutter, dp(32));
            scroll.addView(column);
            setContentView(scroll);
        }
        int index = partial ? bodyStart : 0;
        if (partial) copyNodes(header, next);
        else back = null;
        int focus = 0;
        boolean entering = false;
        LinearLayout metrics = null;
        int cells = 0;
        while (true) {
            int bits = buffer.get() & 255;
            int kind = bits & 127;
            if (kind != METRIC && metrics != null) {
                if (metrics.getChildCount() > cells) metrics.removeViews(cells, metrics.getChildCount() - cells);
                metrics = null;
            }
            if (kind == 0) break;
            if (kind > LINK) throw new IllegalStateException("Cannot mix native widgets and a scene list");
            int key = buffer.getInt();
            int arg = buffer.getInt();
            int length = buffer.getShort() & 65535;
            if (kind == PAGE) {
                if (page != arg) {
                    entering = true;
                    page = arg;
                    nodes.clear();
                    column.removeAllViews();
                    scroll.scrollTo(0, 0);
                }
                continue;
            }
            if (kind == BODY) { bodyStart = index; copyNodes(next, header); continue; }
            if (kind == FOCUS) { focus = arg; continue; }
            if (kind == DATE_VALUE) { next.get(key).date = arg; continue; }
            if (kind == SEED) {
                Node field = next.get(arg);
                if (field == nodes.get(arg)) buffer.position(buffer.position() + length);
                else {
                    byte[] initial = new byte[length];
                    buffer.get(initial);
                    field.input.setText(new String(initial, StandardCharsets.UTF_8));
                    field.input.setSelection(field.input.length());
                }
                continue;
            }
            if (kind == ACCESSORY) {
                LinearLayout row = (LinearLayout)column.getChildAt(index - 1);
                if (next.get(key) != null) throw new IllegalStateException("Duplicate control key " + key);
                Node item = nodes.get(key);
                if (item == null || item.kind != kind) item = create(key, kind);
                next.put(key, item);
                if (row.getChildAt(1) != item.root) {
                    if (row.getChildCount() == 2) row.removeViewAt(1);
                    if (item.root.getParent() != null) ((LinearLayout)item.root.getParent()).removeView(item.root);
                    row.addView(item.root, stackMetrics ? -1 : -2, -2);
                }
                boolean changed = item.label(buffer, length);
                if (row.getChildAt(0) instanceof CheckBox) {
                    CharSequence title = ((CheckBox)row.getChildAt(0)).getText();
                    if (changed || title != item.relatedTitle) {
                        item.relatedTitle = title;
                        item.caption.setContentDescription(item.caption.getText() + ": " + title);
                    }
                }
                item.arg = arg;
                continue;
            }
            if (kind == METRIC) {
                if (metrics == null) {
                    metrics = (LinearLayout)place(index, -index - 1, METRIC).root;
                    ++index;
                    cells = 0;
                }
                bindMetric(metrics, cells++, length, arg);
                continue;
            }
            if (kind == SEND) {
                Node field = next.get(key);
                if (field == null || field.input == null) throw new IllegalStateException("Missing input " + key);
                arg = key;
                key |= 0x01000000;
            }
            Node node = place(index, key == 0 ? -index - 1 : key, kind);
            ++index;
            if (kind == PROGRESS) {
                if (node.arg != arg) progress((ProgressBar)node.root, arg, animate);
            } else {
                node.label(buffer, length);
                if (kind == CHECK) ((CheckBox)node.caption).setChecked((bits & 128) != 0);
                if (kind == BACK) back = node;
                if ((kind == CHECK || kind == SECONDARY) && buffer.get(buffer.position()) != ACCESSORY) {
                    LinearLayout row = (LinearLayout)node.root;
                    if (row.getChildCount() == 2) row.removeViewAt(1);
                }
            }
            node.arg = arg;
        }
        if (column.getChildCount() > index) column.removeViews(index, column.getChildCount() - index);
        SparseArray<Node> old = nodes;
        nodes = next;
        next = old;
        next.clear();
        binding = false;
        if (Build.VERSION.SDK_INT >= 33) syncBack();
        if (entering && animate) {
            InputMethodManager keyboard = getSystemService(InputMethodManager.class);
            Node field = nodes.get(focus);
            if (field != null && field.input != null) {
                field.input.requestFocus();
                field.input.post(() -> {
                    if (field.input.isAttachedToWindow() && field.input.hasFocus())
                        keyboard.showSoftInput(field.input, InputMethodManager.SHOW_IMPLICIT);
                });
            } else keyboard.hideSoftInputFromWindow(column.getWindowToken(), 0);
        }
    }

    private boolean hasBack() { return scene != null ? scene.hasBack() : back != null; }

    private void goBack() {
        if (scene != null) scene.back();
        else if (back != null) dispatch(PRESS, back.arg, 0);
    }

    private void syncBack() {
        if (hasBack() && backCallback == null) {
            android.window.OnBackInvokedCallback callback = this::goBack;
            getOnBackInvokedDispatcher().registerOnBackInvokedCallback(
                android.window.OnBackInvokedDispatcher.PRIORITY_DEFAULT, callback);
            backCallback = callback;
        } else if (!hasBack() && backCallback != null) {
            getOnBackInvokedDispatcher().unregisterOnBackInvokedCallback(
                (android.window.OnBackInvokedCallback)backCallback);
            backCallback = null;
        }
    }

    @Override public void onBackPressed() {
        if (hasBack()) goBack();
        else super.onBackPressed();
    }

    /** Only controls have explicit keys. Passive labels are local to a position and kind. */
    private Node place(int index, int key, int kind) {
        if (next.get(key) != null) throw new IllegalStateException("Duplicate control key " + key);
        Node node = nodes.get(key);
        if (node == null || node.kind != kind) node = create(key, kind);
        next.put(key, node);
        if (column.getChildAt(index) != node.root) {
            if (node.root.getParent() != null) column.removeView(node.root);
            column.addView(node.root, index);
        }
        return node;
    }

    private static final class Node {
        final int kind;
        final View root;
        final TextView caption;
        EditText input;
        int arg, date;
        CharSequence relatedTitle;
        byte[] bytes;

        Node(int kind, View root, TextView caption, int top) {
            this.kind = kind;
            this.root = root;
            this.caption = caption;
            LinearLayout.LayoutParams params = new LinearLayout.LayoutParams(-1, -2);
            params.topMargin = top;
            root.setLayoutParams(params);
        }

        // Skip both decoding and TextView layout for unchanged UTF-8 labels.
        boolean label(ByteBuffer buffer, int length) {
            int start = buffer.position();
            if (bytes != null && bytes.length == length) {
                int i = 0;
                while (i < length && bytes[i] == buffer.get(start + i)) ++i;
                if (i == length) { buffer.position(start + length); return false; }
            } else bytes = new byte[length];
            buffer.get(bytes);
            caption.setText(new String(bytes, StandardCharsets.UTF_8));
            return true;
        }
    }

    private TextView text(int size, boolean strong) {
        TextView view = new TextView(this);
        view.setTextSize(size);
        view.setTextColor(getColor(strong ? R.color.ink : R.color.muted));
        if (strong) view.setTypeface(android.graphics.Typeface.create("sans-serif-medium", 0));
        return view;
    }

    private Node create(int key, int kind) {
        if (kind == METRIC) {
            LinearLayout row = new LinearLayout(this);
            row.setBaselineAligned(false);
            if (stackMetrics) row.setOrientation(LinearLayout.VERTICAL);
            return new Node(kind, row, null, dp(24));
        }
        if (kind == PROGRESS) {
            ProgressBar bar = new ProgressBar(this, null, android.R.attr.progressBarStyleHorizontal);
            bar.setMax(1000);
            return new Node(kind, bar, null, dp(12));
        }
        if (kind == NUMBER || kind == FIELD || kind == EDIT) {
            LinearLayout group = new LinearLayout(this);
            group.setOrientation(LinearLayout.VERTICAL);
            TextView caption = text(16, true);
            Node node = new Node(kind, group, caption, dp(24));
            EditText input = node.input = new EditText(this);
            // setLabelFor generates a caption ID in 1..0x00ffffff. Keep saved
            // fields out of that range, and separate text and numeric drafts.
            input.setId((kind << 24) | key);
            caption.setLabelFor(input.getId());
            input.setSingleLine();
            input.setMinHeight(dp(52));
            // Do not silently filter pasted text into a different number.
            if (kind == NUMBER) input.setRawInputType(InputType.TYPE_CLASS_NUMBER);
            input.setImeOptions(EditorInfo.IME_ACTION_DONE);
            // Bound the three live drafts in a session without truncating a paste
            // or splitting an IME composition. Ordinary short edits allocate nothing here.
            if (kind == EDIT) input.setFilters(new android.text.InputFilter[] {
                (source, start, end, dest, from, to) -> {
                    if (dest.length() - (to - from) + end - start <= 1365) return null;
                    String proposed = dest.subSequence(0, from).toString() + source.subSequence(start, end)
                                    + dest.subSequence(to, dest.length());
                    if (proposed.getBytes(StandardCharsets.UTF_8).length <= 4096) return null;
                    input.setError(getString(R.string.draft_limit));
                    return dest.subSequence(from, to);
                }
            });
            if (kind == EDIT) input.addTextChangedListener(new TextWatcher() {
                public void beforeTextChanged(CharSequence s, int start, int count, int after) {}
                public void onTextChanged(CharSequence s, int start, int before, int count) {}
                public void afterTextChanged(Editable text) {
                    if (!binding && opened && nodes.get(key) == node) submit(node, CHANGE);
                }
            });
            input.setOnEditorActionListener((v, ime, event) -> {
                if (nodes.get(key) != node) return false;
                if (event != null && event.getKeyCode() == KeyEvent.KEYCODE_ENTER) {
                    if (event.getAction() == KeyEvent.ACTION_DOWN && event.getRepeatCount() == 0) submit(node, SUBMIT);
                    return true;
                }
                if (ime != EditorInfo.IME_ACTION_DONE) return false;
                submit(node, SUBMIT);
                return true;
            });
            group.addView(caption, -1, -2);
            group.addView(input, -1, -2);
            return node;
        }
        if (kind == PRIMARY || kind == SECONDARY || kind == SEND || kind == CHECK ||
                kind == BACK || kind == DATE || kind == ACCESSORY || kind == LINK) {
            boolean primary = kind == PRIMARY || kind == SEND;
            Button button = kind == CHECK ? new CheckBox(this) : new Button(this, null,
                primary ? android.R.attr.buttonStyle : android.R.attr.borderlessButtonStyle);
            button.setMinHeight(dp(56));
            button.setTextSize(17);
            button.setAllCaps(false);
            button.setTextColor(getColor(kind == CHECK ? R.color.ink : primary ? R.color.onAccent : R.color.accent));
            if (primary) button.setBackgroundTintList(getColorStateList(R.color.accent));
            if (kind == LINK || kind == BACK || kind == DATE) button.setGravity(Gravity.START | Gravity.CENTER_VERTICAL);
            View root = button;
            if (kind == CHECK || kind == SECONDARY) {
                LinearLayout row = new LinearLayout(this);
                row.setGravity(Gravity.CENTER_VERTICAL);
                row.setOrientation(stackMetrics ? LinearLayout.VERTICAL : LinearLayout.HORIZONTAL);
                row.addView(button, stackMetrics ? new LinearLayout.LayoutParams(-1, -2)
                                                 : new LinearLayout.LayoutParams(0, -2, 1));
                root = row;
            }
            Node node = new Node(kind, root, button, dp(primary ? 16 : 8));
            button.setOnClickListener(v -> {
                if (nodes.get(key) != node) return;
                if (kind == SEND) submit(nodes.get(node.arg), SUBMIT);
                else if (kind == DATE) pickDate(key, node);
                else if (kind == CHECK) dispatch(TOGGLE, node.arg, ((CheckBox)v).isChecked() ? 1 : 0);
                else dispatch(PRESS, node.arg, 0);
            });
            return node;
        }
        TextView view = text(kind == TITLE ? 32 : kind == HEADING ? 20 : 16, kind == TITLE || kind == HEADING);
        if (kind == ERROR) view.setTextColor(getColor(R.color.error));
        if (kind == TEXT || kind == ERROR) view.setAccessibilityLiveRegion(View.ACCESSIBILITY_LIVE_REGION_POLITE);
        if (android.os.Build.VERSION.SDK_INT >= 28 && (kind == TITLE || kind == HEADING)) view.setAccessibilityHeading(true);
        view.setLineSpacing(dp(4), 1);
        return new Node(kind, view, view, dp(kind == HEADING ? 24 : 8));
    }

    private void pickDate(int key, Node node) {
        Calendar start = Calendar.getInstance();
        if (node.date != 0) start.set(node.date / 10000, (node.date / 100) % 100 - 1, node.date % 100);
        int token = node.arg;
        new DatePickerDialog(this, (picker, year, month, day) -> {
            if (nodes.get(key) == node && token == node.arg)
                dispatch(PICK, token, year * 10000 + (month + 1) * 100 + day);
        }, start.get(Calendar.YEAR), start.get(Calendar.MONTH), start.get(Calendar.DAY_OF_MONTH)).show();
    }
    private void bindMetric(LinearLayout row, int index, int length, int arg) {
        LinearLayout cell = (LinearLayout)row.getChildAt(index);
        if (cell == null) {
            cell = new LinearLayout(this);
            cell.setOrientation(stackMetrics ? LinearLayout.HORIZONTAL : LinearLayout.VERTICAL);
            TextView caption = text(16, false);
            cell.addView(caption, stackMetrics ? new LinearLayout.LayoutParams(0, -2, 1)
                                               : new LinearLayout.LayoutParams(-1, -2));
            cell.addView(text(stackMetrics ? 20 : 32, true));
            cell.setImportantForAccessibility(View.IMPORTANT_FOR_ACCESSIBILITY_YES);
            cell.setTag(new Node(METRIC, cell, caption, 0));
            row.addView(cell, stackMetrics ? new LinearLayout.LayoutParams(-1, -2)
                                           : new LinearLayout.LayoutParams(0, -2, 1));
        }
        Node node = (Node)cell.getTag();
        if (node.label(buffer, length) || node.arg != arg) {
            String number = Integer.toUnsignedString(arg);
            ((TextView)cell.getChildAt(1)).setText(number);
            cell.setContentDescription(node.caption.getText() + ": " + number);
            node.arg = arg;
        }
    }

    private static void progress(ProgressBar bar, int arg, boolean animate) {
        int target = (arg & 65535) * 10;
        int duration = arg >>> 16;
        ObjectAnimator previous = (ObjectAnimator)bar.getTag(R.id.progress_animation);
        if (previous != null) previous.cancel();
        if (animate && duration != 0 && target != bar.getProgress()) {
            ObjectAnimator animator = ObjectAnimator.ofInt(bar, "progress", target);
            bar.setTag(R.id.progress_animation, animator);
            animator.setDuration(duration).start();
        } else bar.setProgress(target);
    }
}
