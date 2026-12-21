// SPDX-License-Identifier: Apache-2.0
package org.oxura.bench;

import android.app.Activity;
import android.os.Bundle;
import android.view.Gravity;
import android.view.View;
import android.view.ViewGroup;
import android.widget.*;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

public final class Level extends Activity {
    private final String[] parcels = new String[50000];
    private boolean filtered;
    private List<String> rows;
    private TextView title, timing;
    private Button filter;
    private ListView list;

    private int dp(int n) { return Math.round(n * getResources().getDisplayMetrics().density); }

    private TextView text(int size) {
        TextView v = new TextView(this);
        v.setTextSize(size);
        v.setTextColor(0xff122925);
        v.setGravity(Gravity.CENTER_VERTICAL);
        v.setMinHeight(dp(56));
        return v;
    }

    private void refresh() {
        long start = System.nanoTime();
        if (filtered) {
            rows = new ArrayList<>();
            for (String label : parcels) {
                if (label.contains("42")) rows.add(label);
            }
        } else {
            rows = Arrays.asList(parcels);
        }
        int count = rows.size();
        long micros = (System.nanoTime() - start) / 1000;
        timing.setText("Scan: " + micros + " us");
        title.setText(count + " parcels");
        filter.setText(filtered ? "Show all" : "Find 42");
        ((BaseAdapter) list.getAdapter()).notifyDataSetChanged();
        list.setSelection(0);
    }

    @Override protected void onCreate(Bundle saved) {
        super.onCreate(saved);
        for (int i = 0; i < parcels.length; i++) parcels[i] = "Parcel " + (i + 1);
        LinearLayout page = new LinearLayout(this);
        page.setOrientation(LinearLayout.VERTICAL);
        page.setPadding(dp(24), dp(12), dp(24), 0);
        page.setBackgroundColor(0xfff2f5f4);
        title = text(30);
        page.addView(title, -1, -2);
        timing = text(14);
        timing.setMinHeight(dp(32));
        page.addView(timing, -1, -2);
        filter = new Button(this);
        filter.setAllCaps(false);
        filter.setOnClickListener(v -> { filtered = !filtered; refresh(); });
        page.addView(filter, -1, dp(56));
        rows = Arrays.asList(parcels);
        list = new ListView(this);
        list.setDivider(null);
        list.setAdapter(new BaseAdapter() {
            @Override public int getCount() { return rows.size(); }
            @Override public String getItem(int i) { return rows.get(i); }
            @Override public long getItemId(int i) { return i; }
            @Override public boolean isEnabled(int i) { return false; }
            @Override public View getView(int i, View old, ViewGroup parent) {
                TextView v = old == null ? text(18) : (TextView) old;
                v.setText(getItem(i));
                return v;
            }
        });
        page.addView(list, -1, -1);
        refresh();
        setContentView(page);
    }
}
