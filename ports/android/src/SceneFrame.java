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
        INVERSE_TITLE = 36, INVERSE_NOTE = 38, PAINT = 39, AMOUNT = 40, CAPTION = 41,
        SLIDER = 42, SWITCH = 43, TAB = 44, NAV = 45, SHEET = 46, DIALOG = 47, LIST = 48;
    private static final int LIST_KEY = 0x01000000;
    private final int headerRows, listTop, firstRow, rowDp, rowPx, total;
    final int page, back, background, layer, end, bar, padding;
    final SceneFrame below;
    final Item[] rows;
    final int[] tops;
    final SparseIntArray keys;

    static boolean starts(ByteBuffer b) {
        int kind = b.get(0) & 127;
        return kind == PAGE || kind == PANEL || kind == TILE || kind == BUTTON || kind == BACK
            || kind >= SLIDER && kind <= NAV || kind == LIST;
    }

    static final class Part {
        final int kind, x, y, w, h, from, to, radius, shadow;
        final String text;

        Part(String label, int height) {
            kind = TITLE + 1;
            text = label;
            w = 1;
            h = height;
            x = y = from = to = radius = shadow = 0;
        }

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
                if (kind == PAINT) {
                    from = data.getInt();
                    to = data.getInt();
                    length -= 8;
                } else from = to = 0;
                radius = shadow = 0;
                if (length == 0) text = null;
                else {
                    text = new String(data.array(), data.position(), length, StandardCharsets.UTF_8);
                    data.position(data.position() + length);
                }
            }
        }
    }

    static final class Item {
        final int key, kind, token, width, height, column, columns, value, max;
        final boolean checked;
        private final String label;
        private final byte[] source;
        private final int start, count, stop;
        private volatile Part[] decoded;

        Item(int index, int dp, String text) {
            key = LIST_KEY + index;
            kind = PANEL;
            label = text;
            height = dp;
            columns = width = 1;
            token = column = value = max = start = stop = count = 0;
            checked = false;
            source = null;
            decoded = new Part[]{new Part(text, dp)};
        }

        Item(ByteBuffer data, int flags) {
            kind = flags & 127;
            checked = (flags & 128) != 0;
            key = data.getInt();
            token = data.getInt();
            int length = data.getShort() & 65535;
            if (kind == SLIDER) {
                value = data.getInt();
                max = data.getInt();
                label = new String(data.array(), data.position(), length - 8, StandardCharsets.UTF_8);
                data.position(data.position() + length - 8);
            } else {
                value = max = 0;
                label = null;
            }
            if (data.get() != SIZE) throw new IllegalStateException("Missing scene bounds");
            width = data.getShort() & 65535;
            column = data.get() & 255;
            columns = (data.get() & 255) + 1;
            height = data.getInt();
            data.getShort();
            source = data.array();
            start = data.position();
            int n = 0;
            while (true) {
                int pos = data.position();
                int op = data.get(pos) & 255;
                if (!(op >= TITLE && op <= SURFACE || op >= INVERSE_TITLE && op <= CAPTION)) break;
                data.position(pos + 11 + (data.getShort(pos + 9) & 65535));
                n++;
            }
            count = n;
            stop = data.position();
        }

        // Tokens must be fresh, even if the visual part of a keyed row didn't change.
        void reuse(Item old) {
            Part[] prior = old.decoded;
            if (prior == null || stop - start != old.stop - old.start) return;
            for (int p = start; p < stop; p++)
                if (source[p] != old.source[old.start + p - start]) return;
            decoded = prior;
        }

        // Either accessibility or the render thread may need a row first.
        // Don't allocate labels or geometry for the rest of a long list at startup.
        synchronized Part[] parts() {
            if (decoded == null) {
                ByteBuffer data = ByteBuffer.wrap(source).order(ByteOrder.LITTLE_ENDIAN);
                data.position(start);
                Part[] parts = new Part[count];
                for (int i = 0; i < count; i++) parts[i] = new Part(data, data.get() & 255);
                decoded = parts;
            }
            return decoded;
        }

        String description() {
            if (label != null) return label;
            StringBuilder label = new StringBuilder();
            for (Part part : parts()) if (part.text != null) {
                if (label.length() != 0) label.append(", ");
                label.append(part.text);
            }
            return label.toString();
        }
    }

    static SceneFrame read(SceneFrame previous, ByteBuffer scratch, boolean patch, float density) {
        byte[] records = new byte[scratch.remaining()];
        scratch.get(records);
        ByteBuffer data = ByteBuffer.wrap(records).order(ByteOrder.LITTLE_ENDIAN);
        if (patch) return new SceneFrame(previous, data, true, density, previous.below);
        SceneFrame base = previous != null && previous.below != null ? previous.below : previous;
        SceneFrame main = new SceneFrame(base, data, false, density, null);
        if (data.get(data.position()) == 0) return main;
        return new SceneFrame(previous, data, false, density, main);
    }

    private SceneFrame(SceneFrame previous, ByteBuffer data, boolean patch, float density, SceneFrame base) {
        below = base;
        layer = patch ? previous.layer : base == null ? PAGE : data.get(data.position());
        padding = Math.round((layer == SHEET ? 28 : layer == DIALOG ? 16 : 12) * density);
        boolean header = !patch && data.get(data.position()) == layer;
        background = header ? data.getInt(data.position()+1) : patch ? previous.background : 0;
        page = header ? data.getInt(data.position()+5) : patch ? previous.page : 0;
        if (header) data.position(data.position() + 11);
        if (patch && previous.rowPx != 0)
            throw new IllegalStateException("Rebind the list after a model update");
        int entries = 0, dp = 0;
        int pop = patch ? previous.back : -1, dock = patch ? previous.end : -1;
        keys = patch ? previous.keys : new SparseIntArray();
        ArrayList<Item> list = patch ? null : new ArrayList<>();
        Item[] updated = patch ? previous.rows.clone() : null;
        boolean resize = !patch;
        while (true) {
            int bits = data.get(data.position()) & 255;
            if (bits == 0 || bits == SHEET || bits == DIALOG) break;
            data.get();
            int kind = bits & 127;
            if (kind == BODY) { data.position(data.position() + 10); continue; }
            if (kind == LIST) {
                entries = data.getInt();
                dp = data.getInt();
                int bytes = data.getShort();
                // Screen::start_body emits this delimiter even for an empty body.
                if (data.get(data.position()) == BODY) data.position(data.position() + 11);
                if (patch || base != null || dock >= 0 || bytes != 0 || data.get(data.position()) != 0
                        || entries < 0 || entries >= LIST_KEY || dp <= 0 || dp > 65535)
                    throw new IllegalStateException("Expected a terminal text list on a full page");
                break;
            }
            if (kind != PANEL && kind != TILE && kind != BUTTON && kind != BACK && !(kind >= SLIDER && kind <= NAV))
                throw new IllegalStateException("Cannot mix widgets and scene items");
            Item item = new Item(data, bits);
            int index = keys.get(item.key, -1);
            if (patch) {
                if (index < 0 || updated[index].kind != kind || updated[index] != previous.rows[index]
                    || item.columns != 1 || previous.rows[index].columns != 1 || kind == NAV)
                    throw new IllegalStateException("Patch changed item identity");
                resize |= updated[index].height != item.height;
                item.reuse(updated[index]);
                updated[index] = item;
            } else {
                if (index >= 0) throw new IllegalStateException("Duplicate scene key " + item.key);
                if (kind == BACK) {
                    if (pop != -1) throw new IllegalStateException("Duplicate Back action");
                    pop = list.size();
                }
                if (kind == NAV && dock < 0) dock = list.size();
                if (dock >= 0 && kind != NAV) throw new IllegalStateException("Navigation must be last");
                if (previous != null && previous.page == page) {
                    int old = previous.keys.get(item.key, -1);
                    if (old >= 0) item.reuse(previous.rows[old]);
                }
                keys.put(item.key, list.size());
                list.add(item);
            }
        }
        if (data.get(data.position()) != 0 && (patch || base != null))
            throw new IllegalStateException("Cannot patch or nest overlay boundaries");
        if (base != null && (pop < 0 || dock >= 0 && dock < (patch ? updated.length : list.size())))
            throw new IllegalStateException("An overlay needs one Back action and no navigation bar");
        back = pop;
        rows = patch ? updated : list.toArray(new Item[list.size()]);
        end = dock < 0 ? rows.length : dock;
        bar = end < rows.length ? Math.round(rows[end].height * density) : 0;
        if (!resize) tops = previous.tops;
        else {
            tops = new int[rows.length + 1];
            tops[0] = padding;
            for (int i = 0; i < rows.length; ) {
                int next = i + rows[i].columns;
                if (next > rows.length || i == end && next != rows.length)
                    throw new IllegalStateException("Incomplete scene row");
                for (int j = i; j < next; j++) tops[j] = tops[i];
                tops[next] = tops[i] + Math.round(rows[i].height * density);
                i = next;
            }
        }
        headerRows = end;
        listTop = tops[end];
        firstRow = 0;
        total = entries;
        rowDp = dp;
        rowPx = dp == 0 ? 0 : Math.max(1, Math.round(dp * density));
        if ((long)listTop + (long)rowPx * total > Integer.MAX_VALUE - 65536)
            throw new IllegalStateException("List exceeds Android scroll range");
    }

    int extent() { return listTop + total * rowPx; }

    int bottom(int i) {
        int next = i - rows[i].column + rows[i].columns;
        return next == headerRows ? listTop : tops[next];
    }

    int anchor(int key) {
        if (rowPx != 0 && key >= LIST_KEY && key - LIST_KEY < total)
            return listTop + (key - LIST_KEY) * rowPx;
        int i = keys.get(key, -1);
        return i < 0 ? -1 : tops[i];
    }

    SceneFrame window(SceneList.Host host, int scroll, int height) {
        if (total == 0 || height <= 0) return this;
        int first = Math.max(0, (scroll - listTop) / rowPx);
        int stop = (int)Math.min(total, ((long)scroll + height - listTop + rowPx - 1) / rowPx);
        if (stop <= first || first >= firstRow && stop <= firstRow + end - headerRows) return this;
        return new SceneFrame(this, host, Math.max(0, first - 8), Math.min(total, stop + 8));
    }

    // Share the immutable header and overlapping rows. Only request missing
    // contiguous runs; the UI thread may recycle the scratch after each run.
    private SceneFrame(SceneFrame old, SceneList.Host host, int first, int stop) {
        page = old.page; back = old.back; background = old.background; padding = old.padding;
        layer = PAGE; below = null; bar = 0;
        headerRows = old.headerRows; listTop = old.listTop; firstRow = first;
        total = old.total; rowPx = old.rowPx; rowDp = old.rowDp;
        end = headerRows + stop - first;
        rows = new Item[end];
        tops = new int[end + 1];
        keys = new SparseIntArray(end);
        System.arraycopy(old.rows, 0, rows, 0, headerRows);
        System.arraycopy(old.tops, 0, tops, 0, headerRows);
        for (int i = 0; i < headerRows; i++) keys.put(rows[i].key, i);
        int oldStop = old.firstRow + old.end - headerRows;
        for (int index = first; index < stop; ) {
            int out = headerRows + index - first;
            if (index >= old.firstRow && index < oldStop) {
                rows[out] = old.rows[headerRows + index - old.firstRow];
                index++;
                continue;
            }
            int to = Math.min(index + 64, index < old.firstRow ? Math.min(stop, old.firstRow) : stop);
            ByteBuffer labels = host.labels(index, to - index);
            while (index < to) {
                int n = labels.getInt();
                if (n < 0 || n > labels.remaining()) throw new IllegalStateException("Invalid list label");
                String text = StandardCharsets.UTF_8.decode(labels.slice().limit(n)).toString();
                labels.position(labels.position() + n);
                rows[out++] = new Item(index++, rowDp, text);
            }
        }
        for (int i = headerRows; i < end; i++) {
            keys.append(rows[i].key, i);
            tops[i] = listTop + (first + i - headerRows) * rowPx;
        }
        tops[end] = listTop + stop * rowPx;
    }
    int handle() { return layer == SHEET ? padding : 0; }

    int origin(int height) {
        if (below == null) return 0;
        int free = Math.max(0, height - tops[end] - padding);
        return layer == SHEET ? free : free / 2;
    }

    int viewport(int height) {
        return height - bar - origin(height) * (layer == DIALOG ? 2 : 1);
    }

    int first(int y) {
        int lo = 0, hi = end;
        while (lo < hi) {
            int mid = (lo + hi) >>> 1;
            if (bottom(mid) <= y) lo = mid+1;
            else hi = mid;
        }
        return lo;
    }
}
