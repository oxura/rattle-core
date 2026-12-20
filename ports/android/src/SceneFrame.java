// SPDX-License-Identifier: Apache-2.0
package org.oxura.rattle;

import android.util.SparseIntArray;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;

/** One immutable handoff from the UI thread. The native scratch can be reused immediately. */
final class SceneFrame {
    static final int BODY = 17, PANEL = 23, TILE = 24, SIZE = 25, TITLE = 26, ACTION = 29,
        TRACK = 30, FILL = 31, SURFACE = 32, BUTTON = 33, BACK = 34, PAGE = 35,
        INVERSE_TITLE = 36, INVERSE_NOTE = 38;
    final int page, back;
    final Item[] rows;
    final int[] tops;
    final SparseIntArray keys;

    static boolean starts(ByteBuffer b) {
        int kind = b.get(0) & 127;
        return kind == PAGE || kind == PANEL || kind == TILE || kind == BUTTON || kind == BACK;
    }

    static final class Part {
        final int kind, x, y, w, h, from, to, radius, shadow;
        final String text;

        Part(ByteBuffer data, int kind) {
            this.kind = kind;
            x = data.getShort() & 65535;
            y = data.getShort() & 65535;
            w = data.getShort() & 65535;
            h = data.getShort() & 65535;
            int length = data.getShort() & 65535;
            if (kind == SURFACE) {
                if (length != 12) throw new IllegalStateException("Invalid surface");
                from = data.getInt();
                to = data.getInt();
                radius = data.getShort() & 65535;
                shadow = data.getShort() & 65535;
                text = null;
            } else {
                from = to = radius = shadow = 0;
                if (length == 0) text = null;
                else {
                    text = new String(data.array(), data.position(), length, StandardCharsets.UTF_8);
                    data.position(data.position() + length);
                }
            }
        }
    }

    static final class Item {
        final int key, kind, token, width, height;
        final boolean checked;
        private byte[] source;
        private final int start, count;
        private Part[] decoded;

        Item(ByteBuffer data, int flags) {
            kind = flags & 127;
            checked = (flags & 128) != 0;
            key = data.getInt();
            token = data.getInt();
            if (data.getShort() != 0 || data.get() != SIZE) throw new IllegalStateException("Missing scene bounds");
            width = data.getInt();
            height = data.getInt();
            data.getShort();
            source = data.array();
            start = data.position();
            int n = 0;
            while (true) {
                int pos = data.position();
                int op = data.get(pos) & 255;
                if (!(op >= TITLE && op <= SURFACE || op >= INVERSE_TITLE && op <= INVERSE_NOTE)) break;
                data.position(pos + 11 + (data.getShort(pos + 9) & 65535));
                n++;
            }
            count = n;
        }

        // Either accessibility or the render thread may need a row first.
        // Don't allocate labels or geometry for the rest of a long list at startup.
        synchronized Part[] parts() {
            if (decoded == null) {
                ByteBuffer data = ByteBuffer.wrap(source).order(ByteOrder.LITTLE_ENDIAN);
                data.position(start);
                decoded = new Part[count];
                for (int i = 0; i < count; i++) decoded[i] = new Part(data, data.get() & 255);
                source = null;
            }
            return decoded;
        }

        String description() {
            StringBuilder label = new StringBuilder();
            for (Part part : parts()) if (part.text != null) {
                if (label.length() != 0) label.append(", ");
                label.append(part.text);
            }
            return label.toString();
        }
    }

    SceneFrame(SceneFrame previous, ByteBuffer scratch, boolean patch, float density) {
        byte[] records = new byte[scratch.remaining()];
        scratch.get(records);
        ByteBuffer data = ByteBuffer.wrap(records).order(ByteOrder.LITTLE_ENDIAN);
        int id = patch ? previous.page : 0, pop = patch ? previous.back : -1;
        keys = patch ? previous.keys : new SparseIntArray();
        ArrayList<Item> list = patch ? null : new ArrayList<>();
        Item[] updated = patch ? previous.rows.clone() : null;
        boolean resize = !patch;
        if (data.get(0) == PAGE && !patch) {
            id = data.getInt(5);
            data.position(11);
        }
        while (true) {
            int bits = data.get() & 255;
            if (bits == 0) break;
            int kind = bits & 127;
            if (kind == BODY) { data.position(data.position() + 10); continue; }
            if (kind != PANEL && kind != TILE && kind != BUTTON && kind != BACK)
                throw new IllegalStateException("Cannot mix widgets and scene items");
            Item item = new Item(data, bits);
            int index = keys.get(item.key, -1);
            if (patch) {
                if (index < 0 || updated[index].kind != kind || kind != PANEL && kind != TILE)
                    throw new IllegalStateException("Patch changed item identity");
                resize |= updated[index].height != item.height;
                updated[index] = item;
            } else {
                if (index >= 0) throw new IllegalStateException("Duplicate scene key " + item.key);
                if (kind == BACK) {
                    if (pop != -1) throw new IllegalStateException("Duplicate Back action");
                    pop = list.size();
                }
                keys.put(item.key, list.size());
                list.add(item);
            }
        }
        page = id;
        back = pop;
        rows = patch ? updated : list.toArray(new Item[list.size()]);
        if (!resize) tops = previous.tops;
        else {
            tops = new int[rows.length + 1];
            tops[0] = Math.round(12 * density);
            for (int i = 0; i < rows.length; i++) tops[i+1] = tops[i] + Math.round(rows[i].height * density);
        }
    }

    int first(int y) {
        int lo = 0, hi = rows.length;
        while (lo < hi) {
            int mid = (lo + hi) >>> 1;
            if (tops[mid+1] <= y) lo = mid+1;
            else hi = mid;
        }
        return lo;
    }
}
