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
    private Button filter, open;
    private ListView list;
    private LinearLayout page;
    private int detail;

    private int dp(int n) { return Math.round(n * getResources().getDisplayMetrics().density); }

    private TextView text(int size) {
        TextView v = new TextView(this);
        v.setTextSize(size);
        v.setTextColor(0xff122925);
        v.setGravity(Gravity.CENTER_VERTICAL);
        v.setMinHeight(dp(56));
        return v;
    }

    private LinearLayout column() {
        LinearLayout v = new LinearLayout(this);
        v.setOrientation(LinearLayout.VERTICAL);
        v.setPadding(dp(24), dp(12), dp(24), 0);
        v.setBackgroundColor(0xfff2f5f4);
        return v;
    }

    private Button button(LinearLayout parent, String title, View.OnClickListener listener) {
        Button v = new Button(this);
        v.setAllCaps(false);
        v.setText(title);
        v.setOnClickListener(listener);
        v.setMinHeight(dp(56));
        parent.addView(v, -1, -2);
        return v;
    }

    private void show(int position) {
        detail = position;
        if (position == 0) {
            setContentView(page);
            return;
        }
        String parcel = rows.get(position - 1);
        int number = Integer.parseInt(parcel.substring(7));
        LinearLayout info = column();
        TextView heading = text(30), result = text(14), lane = text(18);
        heading.setText(parcel);
        result.setMinHeight(dp(32));
        result.setText(position + " of " + rows.size());
        lane.setText("Sorting lane " + (number % 97 + 1));
        info.addView(heading, -1, -2);
        info.addView(result, -1, -2);
        info.addView(lane, -1, -2);
        if (position < rows.size()) button(info, "Next parcel", v -> show(position + 1));
        if (position > 1) button(info, "Previous parcel", v -> show(position - 1));
        button(info, "Back", v -> show(0));
        ScrollView scroll = new ScrollView(this);
        scroll.setFillViewport(true);
        scroll.addView(info);
        setContentView(scroll);
    }

    @Override public void onBackPressed() {
        if (detail == 0) super.onBackPressed();
        else show(0);
    }

    @Override protected void onSaveInstanceState(Bundle state) {
        state.putBoolean("filtered", filtered);
        state.putInt("detail", detail);
        super.onSaveInstanceState(state);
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
        open.setVisibility(filtered ? View.VISIBLE : View.GONE);
        if (filtered) open.setText("Open " + rows.get(0));
        ((BaseAdapter) list.getAdapter()).notifyDataSetChanged();
        list.setSelection(0);
    }

    @Override protected void onCreate(Bundle saved) {
        super.onCreate(saved);
        for (int i = 0; i < parcels.length; i++) parcels[i] = "Parcel " + (i + 1);
        page = column();
        title = text(30);
        page.addView(title, -1, -2);
        timing = text(14);
        timing.setMinHeight(dp(32));
        page.addView(timing, -1, -2);
        filter = button(page, "Find 42", v -> { filtered = !filtered; refresh(); });
        open = button(page, "", v -> show(1));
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
        filtered = saved != null && saved.getBoolean("filtered");
        refresh();
        show(saved == null ? 0 : saved.getInt("detail"));
    }
}
