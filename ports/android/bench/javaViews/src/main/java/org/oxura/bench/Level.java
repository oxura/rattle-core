// SPDX-License-Identifier: Apache-2.0
package org.oxura.bench;

import android.app.Activity;
import android.content.res.ColorStateList;
import android.os.Bundle;
import android.view.Gravity;
import android.widget.*;

public final class Level extends Activity {
    private SeekBar slider;

    private int dp(int n) { return Math.round(n * getResources().getDisplayMetrics().density); }

    private TextView label(LinearLayout parent, int size, int height) {
        TextView text = new TextView(this);
        text.setGravity(Gravity.CENTER);
        text.setTextSize(size);
        text.setTextColor(0xff122925);
        parent.addView(text, -1, dp(height));
        return text;
    }

    @Override protected void onSaveInstanceState(Bundle state) {
        state.putInt("level", slider.getProgress());
        super.onSaveInstanceState(state);
    }

    @Override protected void onCreate(Bundle state) {
        super.onCreate(state);
        ColorStateList color = ColorStateList.valueOf(0xff006953);
        LinearLayout page = new LinearLayout(this);
        page.setOrientation(LinearLayout.VERTICAL);
        page.setPadding(dp(24), dp(12), dp(24), 0);
        page.setBackgroundColor(0xfff2f5f4);
        label(page, 30, 56).setText("Level");
        TextView amount = label(page, 40, 64);
        slider = new SeekBar(this);
        slider.setContentDescription("Level control");
        slider.setProgressTintList(color);
        slider.setThumbTintList(color);
        slider.setMax(100);
        slider.setProgress(state == null ? 25 : state.getInt("level", 25));
        amount.setText(slider.getProgress() + "%");
        slider.setOnSeekBarChangeListener(new SeekBar.OnSeekBarChangeListener() {
            @Override public void onProgressChanged(SeekBar bar, int value, boolean user) {
                amount.setText(value + "%");
            }
            @Override public void onStartTrackingTouch(SeekBar bar) {}
            @Override public void onStopTrackingTouch(SeekBar bar) {}
        });
        page.addView(slider, -1, dp(52));
        Button reset = new Button(this);
        reset.setText("Reset");
        reset.setAllCaps(false);
        reset.setBackgroundTintList(color);
        reset.setTextColor(-1);
        reset.setOnClickListener(v -> slider.setProgress(25));
        page.addView(reset, -1, dp(58));
        setContentView(page);
    }
}
