// SPDX-License-Identifier: Apache-2.0
package org.oxura.rattle;

import android.animation.ObjectAnimator;
import android.app.Activity;
import android.os.Bundle;
import android.text.InputType;
import android.view.KeyEvent;
import android.view.View;
import android.view.inputmethod.EditorInfo;
import android.widget.*;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;

/** Android owns the widgets and frame scheduling. The app supplies the tree and all transitions. */
public final class RattleActivity extends Activity {
    static { System.loadLibrary("rattle"); }
    private static native long render(ByteBuffer buffer, long saved, int action, int value);

    private static final int TITLE = 1, HEADING = 2, TEXT = 3, ERROR = 4, METRIC = 5,
        PROGRESS = 6, INPUT = 7, PRIMARY = 8, SECONDARY = 9, CLEAR = 10;
    private final ByteBuffer commands = ByteBuffer.allocateDirect(4096).order(ByteOrder.LITTLE_ENDIAN);
    private final byte[] label = new byte[4096];
    private final ArrayList<View> views = new ArrayList<>();
    private LinearLayout column;
    private EditText input;
    private long state;
    private boolean stackMetrics;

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
        column.setPadding(gutter, dp(12), gutter, dp(24));
        scroll.addView(column);
        setContentView(scroll);
        if (saved != null) state = saved.getLong("state");
        dispatch(0);
    }

    @Override protected void onSaveInstanceState(Bundle saved) {
        super.onSaveInstanceState(saved);
        saved.putLong("state", state);
    }

    private int number() {
        if (input == null) return 0;
        CharSequence s = input.getText();
        if (s.length() == 0) return -1;
        int value = 0;
        for (int i = 0; i < s.length(); ++i) {
            int digit = s.charAt(i) - '0';
            if (digit < 0 || digit > 9 || value > (Integer.MAX_VALUE - digit) / 10) return -1;
            value = value * 10 + digit;
        }
        return value;
    }

    private void dispatch(int action) {
        state = render(commands, state, action, number());
        commands.rewind();
        int index = 0;
        LinearLayout row = null;
        while (true) {
            int kind = commands.get() & 255;
            if (kind == 0) break;
            if (kind == 255) throw new IllegalStateException("Rattle screen exceeds 4096 bytes");
            int arg = commands.getInt();
            int length = commands.getShort() & 65535;
            if (kind == CLEAR) {
                if (action != 0 && input != null) input.setText("");
                continue;
            }
            View view;
            if (index == views.size()) {
                if (kind == METRIC && row == null) {
                    row = new LinearLayout(this);
                    row.setBaselineAligned(false);
                    if (stackMetrics) row.setOrientation(LinearLayout.VERTICAL);
                    add(row, 26);
                }
                view = create(kind, arg, row);
                view.setTag(kind);
                views.add(view);
            } else {
                view = views.get(index);
                if ((int)view.getTag() != kind) throw new IllegalStateException("Widget kind changed at " + index);
            }
            if (kind != METRIC) row = null;
            commands.get(label, 0, length);
            bind(view, kind, arg, length == 0 ? "" : new String(label, 0, length, StandardCharsets.UTF_8), action != 0);
            ++index;
        }
        if (views.size() != index) throw new IllegalStateException("Widget count changed");
    }

    private void add(View view, int top) {
        LinearLayout.LayoutParams params = new LinearLayout.LayoutParams(-1, -2);
        params.topMargin = dp(top);
        column.addView(view, params);
    }

    private TextView text(int size, boolean strong) {
        TextView view = new TextView(this);
        view.setTextSize(size);
        view.setTextColor(getColor(R.color.muted));
        if (strong) {
            view.setTypeface(android.graphics.Typeface.create("sans-serif-medium", 0));
            view.setTextColor(getColor(R.color.ink));
        }
        return view;
    }

    private View create(int kind, int action, LinearLayout row) {
        if (kind == METRIC) {
            LinearLayout cell = new LinearLayout(this);
            cell.setOrientation(stackMetrics ? LinearLayout.HORIZONTAL : LinearLayout.VERTICAL);
            cell.addView(text(16, false), stackMetrics ? new LinearLayout.LayoutParams(0, -2, 1)
                                                       : new LinearLayout.LayoutParams(-1, -2));
            cell.addView(text(stackMetrics ? 20 : 32, true));
            cell.setImportantForAccessibility(View.IMPORTANT_FOR_ACCESSIBILITY_YES);
            row.addView(cell, stackMetrics ? new LinearLayout.LayoutParams(-1, -2)
                                           : new LinearLayout.LayoutParams(0, -2, 1));
            return cell;
        }
        if (kind == PROGRESS) {
            ProgressBar bar = new ProgressBar(this, null, android.R.attr.progressBarStyleHorizontal);
            bar.setMax(1000);
            add(bar, 12);
            return bar;
        }
        if (kind == INPUT) {
            if (input != null) throw new IllegalStateException("Only one numeric input is supported");
            TextView caption = text(16, true);
            add(caption, 28);
            input = new EditText(this);
            input.setId(1);
            caption.setLabelFor(input.getId());
            input.setSingleLine();
            input.setMinHeight(dp(52));
            // Don't silently filter a pasted value into a different number.
            input.setRawInputType(InputType.TYPE_CLASS_NUMBER);
            input.setImeOptions(EditorInfo.IME_ACTION_DONE);
            input.setOnEditorActionListener((v, ime, key) -> {
                if (key != null && key.getKeyCode() == KeyEvent.KEYCODE_ENTER) {
                    if (key.getAction() == KeyEvent.ACTION_DOWN && key.getRepeatCount() == 0) dispatch(action);
                    return true;
                }
                if (ime != EditorInfo.IME_ACTION_DONE) return false;
                dispatch(action);
                return true;
            });
            add(input, 0);
            return caption;
        }
        if (kind == PRIMARY || kind == SECONDARY) {
            Button button = new Button(this, null, kind == PRIMARY ? android.R.attr.buttonStyle : android.R.attr.borderlessButtonStyle);
            button.setMinHeight(dp(56));
            button.setTextSize(17);
            button.setAllCaps(false);
            button.setTextColor(getColor(kind == PRIMARY ? R.color.onAccent : R.color.accent));
            if (kind == PRIMARY) button.setBackgroundTintList(getColorStateList(R.color.accent));
            button.setOnClickListener(v -> dispatch(action));
            add(button, kind == PRIMARY ? 14 : 8);
            return button;
        }
        TextView view = text(kind == TITLE ? 30 : kind == HEADING ? 20 : 16, kind == TITLE || kind == HEADING);
        if (kind == ERROR) view.setTextColor(getColor(R.color.error));
        if (kind == TEXT || kind == ERROR) view.setAccessibilityLiveRegion(View.ACCESSIBILITY_LIVE_REGION_POLITE);
        view.setLineSpacing(dp(6), 1);
        add(view, kind == HEADING ? 24 : 8);
        return view;
    }

    private static void set(TextView view, String value) {
        if (!value.contentEquals(view.getText())) view.setText(value);
    }

    private void bind(View view, int kind, int arg, String label, boolean animate) {
        if (kind == METRIC) {
            LinearLayout cell = (LinearLayout)view;
            set((TextView)cell.getChildAt(0), label);
            set((TextView)cell.getChildAt(1), Integer.toString(arg));
            cell.setContentDescription(label + ": " + arg);
        } else if (kind == PROGRESS) {
            ProgressBar bar = (ProgressBar)view;
            int target = (arg & 65535) * 10;
            int duration = arg >>> 16;
            ObjectAnimator previous = (ObjectAnimator)bar.getTag(R.id.progress_animation);
            if (previous != null) previous.cancel();
            if (animate && duration != 0 && target != bar.getProgress()) {
                ObjectAnimator animator = ObjectAnimator.ofInt(bar, "progress", target);
                bar.setTag(R.id.progress_animation, animator);
                animator.setDuration(duration).start();
            } else bar.setProgress(target);
        } else {
            set((TextView)view, label);
            if (kind == ERROR) view.setVisibility(label.isEmpty() ? View.GONE : View.VISIBLE);
        }
    }
}
