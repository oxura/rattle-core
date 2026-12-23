// SPDX-License-Identifier: Apache-2.0
package org.oxura.rattle;

import android.graphics.Typeface;
import android.os.Build;
import android.text.Editable;
import android.text.Spanned;
import android.text.TextWatcher;
import android.text.style.StrikethroughSpan;
import android.text.style.StyleSpan;
import android.view.View;
import android.view.WindowInsets;
import android.view.WindowInsetsAnimation;
import android.view.inputmethod.BaseInputConnection;
import android.widget.Button;
import android.widget.EditText;
import android.widget.LinearLayout;
import java.util.List;

/** Plain UTF-8 is authoritative. Only our own presentation spans are disposable. */
final class EditTools implements TextWatcher {
    private static final String[] MARKS = {"**", "_", "~~"};
    private static final String[] NAMES = {"Bold", "Italic", "Strike"};
    private interface Decoration {}
    private static final class Face extends StyleSpan implements Decoration {
        Face(int style) { super(style); }
    }
    private static final class Strike extends StrikethroughSpan implements Decoration {}

    static void install(EditText field, LinearLayout root, int height, boolean rich, boolean motion) {
        if (motion && Build.VERSION.SDK_INT >= 30) Insets.attach(root);
        if (!rich) return;
        LinearLayout tools = new LinearLayout(field.getContext());
        for (int i = 0; i < MARKS.length; ++i) {
            String mark = MARKS[i];
            Button action = new Button(field.getContext(), null, android.R.attr.borderlessButtonStyle);
            action.setText(NAMES[i]);
            action.setContentDescription(NAMES[i]);
            action.setAllCaps(false);
            action.setTextColor(field.getCurrentTextColor());
            action.setPadding(0, 0, 0, 0);
            action.setAutoSizeTextTypeUniformWithConfiguration(10, 16, 1, 2);
            action.setOnClickListener(v -> toggle(field, mark));
            tools.addView(action, new LinearLayout.LayoutParams(0, height, 1));
        }
        root.addView(tools, 1, new LinearLayout.LayoutParams(-1, height));
        EditTools watcher = new EditTools();
        field.addTextChangedListener(watcher);
        watcher.afterTextChanged(field.getText());
    }

    private static void toggle(EditText field, String mark) {
        Editable text = field.getText();
        int start = Math.min(field.getSelectionStart(), field.getSelectionEnd());
        int end = Math.max(field.getSelectionStart(), field.getSelectionEnd());
        if (start < 0 || BaseInputConnection.getComposingSpanStart(text) >= 0) return;
        int n = mark.length();
        String value = text.toString();
        boolean unwrap = start >= n && value.startsWith(mark, start - n) && value.startsWith(mark, end);
        int delta = unwrap ? -n : n;
        String body = value.substring(start, end);
        field.beginBatchEdit();
        try {
            if (unwrap) text.replace(start - n, end + n, body);
            else text.replace(start, end, mark + body + mark);
            field.setSelection(start + delta, end + delta);
        } finally { field.endBatchEdit(); }
        field.requestFocus();
    }

    @Override public void beforeTextChanged(CharSequence s, int start, int count, int after) {}
    @Override public void onTextChanged(CharSequence s, int start, int before, int count) {}
    @Override public void afterTextChanged(Editable text) {
        for (Decoration span : text.getSpans(0, text.length(), Decoration.class)) text.removeSpan(span);
        if (text.length() <= 16384) decorate(text, false);
    }

    static CharSequence preview(String source) {
        if (source.indexOf('_') < 0 && !source.contains("**") && !source.contains("~~")) return source;
        Editable text = new android.text.SpannableStringBuilder(source);
        decorate(text, true);
        return text;
    }

    private static void decorate(Editable text, boolean preview) {
        String source = text.toString();
        for (int i = 0; i < MARKS.length; ++i) {
            String mark = MARKS[i];
            int pos = 0, removed = 0;
            while ((pos = source.indexOf(mark, pos)) >= 0) {
                pos += mark.length();
                int end = source.indexOf(mark, pos);
                if (end < 0) break;
                if (end > pos) {
                    text.setSpan(i == 2 ? new Strike() : new Face(i == 0 ? Typeface.BOLD : Typeface.ITALIC),
                            pos - removed, end - removed, Spanned.SPAN_EXCLUSIVE_EXCLUSIVE);
                    if (preview) {
                        text.delete(end - removed, end - removed + mark.length());
                        text.delete(pos - removed - mark.length(), pos - removed);
                        removed += 2 * mark.length();
                    }
                }
                pos = end + mark.length();
            }
            if (removed != 0) source = text.toString();
        }
    }

    // The window manager may resize or pan the dialog. Animate only the
    // displacement between actual layouts, following the IME's own clock.
    private static final class Insets extends WindowInsetsAnimation.Callback {
        final View view;
        final int[] location = new int[2];
        private int start, offset;
        private WindowInsetsAnimation current;
        static void attach(View root) { root.setWindowInsetsAnimationCallback(new Insets(root)); }
        private Insets(View root) { super(DISPATCH_MODE_CONTINUE_ON_SUBTREE); view = root; }
        @Override public void onPrepare(WindowInsetsAnimation a) {
            if ((a.getTypeMask() & WindowInsets.Type.ime()) == 0) return;
            current = a;
            view.getLocationOnScreen(location);
            start = location[1];
            view.setTranslationY(0);
        }
        @Override public WindowInsetsAnimation.Bounds onStart(WindowInsetsAnimation a, WindowInsetsAnimation.Bounds b) {
            if (current == a) {
                view.getLocationOnScreen(location);
                offset = start - location[1];
                view.setTranslationY(offset);
            }
            return b;
        }
        @Override public WindowInsets onProgress(WindowInsets insets, List<WindowInsetsAnimation> animations) {
            if (current != null && animations.contains(current)) view.setTranslationY(offset * (1 - current.getInterpolatedFraction()));
            return insets;
        }
        @Override public void onEnd(WindowInsetsAnimation a) {
            if (current == a) { view.setTranslationY(0); current = null; }
        }
    }
}
