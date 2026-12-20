// SPDX-License-Identifier: Apache-2.0
package org.oxura.rattle;

import android.animation.ObjectAnimator;
import android.app.Activity;
import android.os.Bundle;
import android.text.InputType;
import android.util.SparseArray;
import android.view.KeyEvent;
import android.view.View;
import android.view.inputmethod.EditorInfo;
import android.widget.*;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;

/** Android owns native controls, drafts and frame scheduling, never application data. */
public final class RattleActivity extends Activity {
    static { System.loadLibrary("rattle"); }
    private static native long render(ByteBuffer session, long operation, int token, int value);

    private static final int OPEN = 0, PRESS = 1, TOGGLE = 2, SUBMIT = 3, SAVE = 4;
    private static final int TITLE = 1, HEADING = 2, TEXT = 3, ERROR = 4, METRIC = 5,
        PROGRESS = 6, NUMBER = 7, PRIMARY = 8, SECONDARY = 9, SEND = 10, FIELD = 11, CHECK = 12;
    private static final int CAPACITY = 16384;
    // Never read or write the opaque native session in the second half.
    private final ByteBuffer buffer = ByteBuffer.allocateDirect(2 * CAPACITY).order(ByteOrder.LITTLE_ENDIAN);
    private SparseArray<Node> nodes = new SparseArray<>(), next = new SparseArray<>();
    private LinearLayout column;
    private boolean stackMetrics, resetDrafts;

    private int dp(int n) { return Math.round(n * getResources().getDisplayMetrics().density); }

    @Override protected void onCreate(Bundle saved) {
        super.onCreate(saved);
        ScrollView scroll = new ScrollView(this);
        scroll.setFitsSystemWindows(true);
        column = new LinearLayout(this);
        column.setOrientation(LinearLayout.VERTICAL);
        android.content.res.Configuration config = getResources().getConfiguration();
        int gutter = dp(Math.max(24, (config.screenWidthDp - 580) / 2));
        stackMetrics = config.fontScale > 1.3f || config.screenWidthDp < 320;
        column.setPadding(gutter, dp(12), gutter, dp(32));
        scroll.addView(column);
        setContentView(scroll);
        byte[] model = saved == null ? null : saved.getByteArray("model");
        resetDrafts = saved != null && (model == null || model.length == 0 || model.length > CAPACITY);
        int length = model == null || resetDrafts ? 0 : model.length;
        if (length > 0) buffer.put(model);
        dispatch(OPEN, 0, length);
    }

    @Override protected void onRestoreInstanceState(Bundle saved) {
        // An old model must not populate unrelated new fields with old drafts.
        super.onRestoreInstanceState(resetDrafts ? new Bundle() : saved);
    }

    @Override protected void onSaveInstanceState(Bundle saved) {
        super.onSaveInstanceState(saved);
        int size = (int)render(buffer, SAVE, 0, 0);
        if (size <= 0 || size > CAPACITY) throw new IllegalStateException("Rattle snapshot exceeds 16 KiB");
        byte[] model = new byte[size];
        buffer.position(0).limit(size);
        buffer.get(model);
        saved.putByteArray("model", model);
    }

    private void submit(Node node) {
        byte[] text = node.input.getText().toString().getBytes(StandardCharsets.UTF_8);
        if (text.length > CAPACITY) {
            node.input.setError(getString(R.string.too_long));
            return;
        }
        buffer.position(0).limit(CAPACITY);
        buffer.put(text);
        dispatch(SUBMIT, node.arg, text.length);
    }

    private void dispatch(int operation, int token, int value) {
        long result = render(buffer, operation, token, value);
        int size = (int)result;
        if (size <= 0 || size > CAPACITY) throw new IllegalStateException("Invalid Rattle event, key or capacity");
        int clear = (int)(result >>> 32);
        if (operation == OPEN && clear == -1) resetDrafts = true;
        else if (clear != 0) {
            Node field = nodes.get(clear);
            if (field != null && field.input != null) field.input.setText("");
        }
        buffer.position(0).limit(size);
        int index = 0;
        LinearLayout metrics = null;
        int cells = 0;
        while (true) {
            int flags = buffer.get() & 255;
            int kind = flags & 127;
            if (kind != METRIC && metrics != null) {
                if (metrics.getChildCount() > cells) metrics.removeViews(cells, metrics.getChildCount() - cells);
                metrics = null;
            }
            if (kind == 0) break;
            int key = buffer.getInt();
            int arg = buffer.getInt();
            int length = buffer.getShort() & 65535;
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
                if (node.arg != arg) progress((ProgressBar)node.root, arg, operation != OPEN);
            } else {
                node.label(buffer, length);
                if (kind == CHECK) ((CheckBox)node.root).setChecked((flags & 128) != 0);
            }
            node.arg = arg;
        }
        if (column.getChildCount() > index) column.removeViews(index, column.getChildCount() - index);
        SparseArray<Node> old = nodes;
        nodes = next;
        next = old;
        next.clear();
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
        int arg;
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
        if (kind == NUMBER || kind == FIELD) {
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
            input.setOnEditorActionListener((v, ime, event) -> {
                if (nodes.get(key) != node) return false;
                if (event != null && event.getKeyCode() == KeyEvent.KEYCODE_ENTER) {
                    if (event.getAction() == KeyEvent.ACTION_DOWN && event.getRepeatCount() == 0) submit(node);
                    return true;
                }
                if (ime != EditorInfo.IME_ACTION_DONE) return false;
                submit(node);
                return true;
            });
            group.addView(caption, -1, -2);
            group.addView(input, -1, -2);
            return node;
        }
        if (kind == PRIMARY || kind == SECONDARY || kind == SEND || kind == CHECK) {
            boolean primary = kind == PRIMARY || kind == SEND;
            Button button = kind == CHECK ? new CheckBox(this) : new Button(this, null,
                primary ? android.R.attr.buttonStyle : android.R.attr.borderlessButtonStyle);
            button.setMinHeight(dp(56));
            button.setTextSize(17);
            button.setAllCaps(false);
            button.setTextColor(getColor(kind == CHECK ? R.color.ink : primary ? R.color.onAccent : R.color.accent));
            if (primary) button.setBackgroundTintList(getColorStateList(R.color.accent));
            Node node = new Node(kind, button, button, dp(primary ? 16 : 8));
            button.setOnClickListener(v -> {
                if (nodes.get(key) != node) return;
                if (kind == SEND) submit(nodes.get(node.arg));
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
