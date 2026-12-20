// SPDX-License-Identifier: Apache-2.0
package org.oxura.rattle;

import android.animation.ValueAnimator;
import android.content.Context;
import android.graphics.Canvas;
import android.graphics.Paint;
import android.graphics.Typeface;
import android.text.TextPaint;
import android.text.TextUtils;
import android.util.SparseIntArray;
import android.util.TypedValue;
import android.view.View;
import android.view.ViewGroup;
import android.view.accessibility.AccessibilityNodeInfo;
import android.widget.BaseAdapter;
import android.widget.ListView;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;

/** Rattle resolves the geometry. ListView owns recycling, flings and keyboard navigation. */
final class SceneList extends ListView {
    interface Toggle { void send(int token, boolean checked); }
    private static final int BODY = 17, PANEL = 23, TILE = 24, SIZE = 25, TITLE = 26,
        ACTION = 29, TRACK = 30, FILL = 31, HEADER = 11;
    private final float density = getResources().getDisplayMetrics().density;
    private final TextPaint[] fonts = new TextPaint[4];
    private final Paint paint = new Paint(Paint.ANTI_ALIAS_FLAG);
    private final int accent, divider;
    private final Rows rows = new Rows();
    private final SparseIntArray keys = new SparseIntArray();
    private final ArrayList<Item> items = new ArrayList<>();
    private int count;

    static boolean starts(ByteBuffer b) {
        int kind = b.get(0) & 127;
        return kind == PANEL || kind == TILE;
    }

    SceneList(Context context, int gutter, Toggle toggle) {
        super(context);
        int ink = context.getColor(R.color.ink);
        accent = context.getColor(R.color.accent);
        divider = (ink & 0xffffff) | 0x22000000;
        int[] sizes = {30, 18, 14, 16};
        for (int i = 0; i < sizes.length; i++) {
            TextPaint font = fonts[i] = new TextPaint(Paint.ANTI_ALIAS_FLAG);
            font.setTextSize(TypedValue.applyDimension(TypedValue.COMPLEX_UNIT_SP, sizes[i],
                getResources().getDisplayMetrics()));
            font.setColor(i == 2 ? context.getColor(R.color.muted) : i == 3 ? accent : ink);
            if (i != 2) font.setTypeface(Typeface.create("sans-serif-medium", 0));
        }
        setId(R.id.scene);
        setPadding(gutter, Math.round(12 * density), gutter, Math.round(32 * density));
        setDivider(null);
        setAdapter(rows);
        setOnItemClickListener((parent, view, position, id) -> {
            Item item = ((Tile)view).item;
            if (position < count && items.get(position) == item && item.key == id && item.token != 0)
                toggle.send(item.token, !item.checked);
        });
    }

    private static int next(ByteBuffer data, int start) {
        return start + HEADER + (data.getShort(start + 9) & 65535);
    }

    // The shared JNI scratch will be overwritten by the next event or snapshot.
    // Retain only the draw records; tokens change on every frame, geometry may not.
    void bind(ByteBuffer data, boolean patch) {
        if (!patch) keys.clear();
        int n = 0;
        while (data.get(data.position()) != 0) {
            int bits = data.get() & 255, kind = bits & 127;
            int key = data.getInt(), token = data.getInt();
            data.getShort();
            if (kind == BODY) continue;
            if ((kind != PANEL && kind != TILE) || data.get() != SIZE)
                throw new IllegalStateException("Expected scene item");
            int width = data.getInt(), height = data.getInt();
            data.getShort();
            int start = data.position(), end = start;
            while (data.get(end) >= TITLE && data.get(end) <= FILL) end = next(data, end);
            int index = keys.get(key, -1);
            if (!patch) {
                if (index >= 0) throw new IllegalStateException("Duplicate scene key");
                index = n++;
                keys.put(key, index);
                if (index == items.size()) items.add(new Item());
            } else if (index < 0 || (items.get(index).token == 0) != (kind == PANEL)) {
                throw new IllegalStateException("Unknown scene item or changed role");
            }
            Item item = items.get(index);
            item.token = token;
            item.bind(key, bits >= 128, width, height, data, end - start);
            data.position(end);
            if (patch) {
                Tile view = (Tile)getChildAt(index - getFirstVisiblePosition());
                if (view != null && view.item == item) view.bind(item);
            }
        }
        if (patch) return;
        while (items.size() > n) items.remove(items.size() - 1);
        count = n;
        rows.notifyDataSetChanged();
    }

    private static final class Item {
        int key, token, width, height, revision;
        boolean checked;
        ByteBuffer commands;

        void bind(int id, boolean on, int w, int h, ByteBuffer src, int size) {
            if (commands == null || commands.capacity() < size) {
                commands = ByteBuffer.allocate(size).order(ByteOrder.LITTLE_ENDIAN);
            } else if (key == id && checked == on && width == w && height == h && commands.limit() == size) {
                int i = 0;
                while (i < size && commands.get(i) == src.get(src.position() + i)) i++;
                if (i == size) return;
            }
            key = id;
            checked = on;
            width = w;
            height = h;
            commands.limit(size);
            src.get(commands.array(), 0, size);
            revision++;
        }
    }

    private final class Rows extends BaseAdapter {
        public int getCount() { return count; }
        public Item getItem(int i) { return items.get(i); }
        public long getItemId(int i) { return items.get(i).key; }
        public boolean hasStableIds() { return true; }
        public boolean areAllItemsEnabled() { return false; }
        public boolean isEnabled(int i) { return items.get(i).token != 0; }
        public View getView(int i, View recycled, ViewGroup parent) {
            Tile view = recycled == null ? new Tile() : (Tile)recycled;
            view.bind(items.get(i));
            return view;
        }
    }

    private final class Tile extends View {
        private Item item;
        private int revision;
        private final ArrayList<String> labels = new ArrayList<>();
        private float scale = 1, velocity;
        private long last;

        Tile() {
            super(SceneList.this.getContext());
            setImportantForAccessibility(IMPORTANT_FOR_ACCESSIBILITY_YES);
        }

        void bind(Item next) {
            if (item == next && revision == next.revision) return;
            if (item != next) { scale = 1; velocity = 0; last = 0; }
            item = next;
            revision = item.revision;
            StringBuilder description = new StringBuilder();
            labels.clear();
            ByteBuffer data = item.commands;
            for (int pos = 0; pos < data.limit(); pos = next(data, pos)) {
                int type = data.get(pos);
                if (type >= TRACK) continue;
                int width = data.getShort(pos + 5) & 65535;
                int n = data.getShort(pos + 9) & 65535;
                String label = new String(data.array(), pos + HEADER, n, StandardCharsets.UTF_8);
                if (description.length() != 0) description.append(", ");
                description.append(label);
                labels.add(TextUtils.ellipsize(label, fonts[type - TITLE], width * density,
                    TextUtils.TruncateAt.END).toString());
            }
            setContentDescription(description);
            if (getMeasuredHeight() != Math.round(item.height * density)) requestLayout();
            invalidate();
        }

        @Override public void onInitializeAccessibilityNodeInfo(AccessibilityNodeInfo info) {
            super.onInitializeAccessibilityNodeInfo(info);
            if (item != null && item.token != 0) {
                info.setClassName("android.widget.CheckBox");
                info.setCheckable(true);
                info.setChecked(item.checked);
            } else if (android.os.Build.VERSION.SDK_INT >= 28) info.setHeading(true);
        }

        @Override protected void onMeasure(int w, int h) {
            setMeasuredDimension(MeasureSpec.getSize(w), Math.round(item.height * density));
        }

        @Override protected void drawableStateChanged() {
            super.drawableStateChanged();
            invalidate();
        }

        // Exact damped oscillator step. Retargeting mid-press preserves velocity.
        private void spring(Canvas canvas) {
            float target = isPressed() && item.token != 0 ? .974f : 1f;
            if (!ValueAnimator.areAnimatorsEnabled()) { scale = 1; velocity = 0; last = 0; return; }
            if (target == scale && velocity == 0) return;
            long time = getDrawingTime();
            double dt = last == 0 ? .008 : Math.max(0, time - last) * .001;
            last = time;
            double x = scale - target, b = (velocity + 22 * x) / 18;
            double decay = Math.exp(-22 * dt), cos = Math.cos(18 * dt), sin = Math.sin(18 * dt);
            double displacement = decay * (x * cos + b * sin);
            velocity = (float)(18 * decay * (b * cos - x * sin) - 22 * displacement);
            scale = target + (float)displacement;
            if (Math.abs(displacement) < .0002 && Math.abs(velocity) < .01) {
                scale = target; velocity = 0; last = 0;
            } else postInvalidateOnAnimation();
            canvas.scale(scale, scale, getWidth() * .5f, getHeight() * .5f);
        }

        @Override protected void onDraw(Canvas canvas) {
            canvas.save();
            spring(canvas);
            if (item.token != 0) {
                paint.setColor(divider);
                canvas.drawRect(0, getHeight() - density, getWidth(), getHeight(), paint);
            }
            float dx = (float)getWidth() / item.width;
            ByteBuffer data = item.commands;
            int label = 0;
            for (int pos = 0; pos < data.limit(); pos = next(data, pos)) {
                int type = data.get(pos);
                float x = (data.getShort(pos + 1) & 65535) * dx;
                float y = (data.getShort(pos + 3) & 65535) * density;
                float w = (data.getShort(pos + 5) & 65535) * dx;
                float h = (data.getShort(pos + 7) & 65535) * density;
                if (type >= TRACK) {
                    paint.setColor(type == FILL ? accent : divider);
                    canvas.drawRoundRect(x, y, x + w, y + h, h / 2, h / 2, paint);
                } else {
                    TextPaint font = fonts[type - TITLE];
                    String text = labels.get(label++);
                    float left = type == ACTION ? x + w - font.measureText(text) : x;
                    canvas.save();
                    canvas.clipRect(x, y, x + w, y + h);
                    canvas.drawText(text, left, y + (h - font.ascent() - font.descent()) / 2, font);
                    canvas.restore();
                }
            }
            canvas.restore();
        }
    }
}
