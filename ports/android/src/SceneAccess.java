// SPDX-License-Identifier: Apache-2.0
package org.oxura.rattle;

import android.graphics.Rect;
import android.os.Build;
import android.os.Bundle;
import android.os.ParcelFileDescriptor;
import android.system.ErrnoException;
import android.system.Os;
import android.util.SparseArray;
import android.view.MotionEvent;
import android.view.View;
import android.view.accessibility.AccessibilityEvent;
import android.view.accessibility.AccessibilityManager;
import android.view.accessibility.AccessibilityNodeInfo;
import android.view.accessibility.AccessibilityNodeProvider;
import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;

/** Virtual children of the native surface. Only the UI looper touches these objects. */
final class SceneAccess extends View implements AccessibilityManager.AccessibilityStateChangeListener {
    private static final int CLICK = 65536, BACKWARD = 65537, FORWARD = 65538, EXPAND = 65539;
    private static final int FOCUS = 65540, BLUR = 65541;
    private final ParcelFileDescriptor channel;
    private final AccessibilityManager manager;
    private final SparseArray<Item> nodes = new SparseArray<>();
    private final AccessibilityNodeProvider provider = new Provider();
    private int generation, page, layer, scroll, position, keyboard, focused, hovered;
    private int[] order = new int[16];
    private int count;

    SceneAccess(DeviceActivity activity, ParcelFileDescriptor fd) {
        super(activity);
        channel = fd;
        manager = activity.getSystemService(AccessibilityManager.class);
        setImportantForAccessibility(IMPORTANT_FOR_ACCESSIBILITY_YES);
        setWillNotDraw(true);
        manager.addAccessibilityStateChangeListener(this);
        onAccessibilityStateChanged(manager.isEnabled());
    }

    void close() {
        manager.removeAccessibilityStateChangeListener(this);
        try { channel.close(); } catch (IOException ignored) { }
    }

    @Override public void onAccessibilityStateChanged(boolean enabled) {
        if (!enabled) {
            nodes.clear();
            focused = hovered = count = scroll = 0;
        }
        send(0, enabled ? -1 : -2);
    }

    // A nonblocking datagram carries a whole action or nothing. Never call the
    // model from a binder/UI thread, and never keep a pointer to a native host.
    private boolean send(int key, int action) {
        ByteBuffer packet = ByteBuffer.allocate(12).order(ByteOrder.LITTLE_ENDIAN);
        packet.putInt(generation).putInt(key).putInt(action);
        try { return Os.write(channel.getFileDescriptor(), packet.array(), 0, 12) == 12; }
        catch (ErrnoException | java.io.InterruptedIOException unavailable) { return false; }
    }

    private static final class Item {
        final int key, kind, value, max;
        final boolean checked;
        final Rect bounds;
        final String label;
        Item(ByteBuffer data) {
            key = data.getInt();
            int role = data.getInt();
            kind = role & 255;
            checked = (role & 256) != 0;
            bounds = new Rect(data.getInt(), data.getInt(), data.getInt(), data.getInt());
            value = data.getInt();
            max = data.getInt();
            int len = data.getInt();
            String source = new String(data.array(), data.position(), len, StandardCharsets.UTF_8);
            label = kind == 49 && value == 16 ? EditTools.preview(source).toString() : source;
            data.position(data.position() + len);
        }
        String role() {
            switch (kind) {
                case 23: return "android.widget.TextView";
                case 24: return "android.widget.CheckBox";
                case 43: return "android.widget.Switch";
                case 42: return "android.widget.SeekBar";
                case 49: return "android.widget.EditText";
                default: return "android.widget.Button";
            }
        }
    }

    void publish(int serial, byte[] bytes) {
        if (!manager.isEnabled()) return;
        ByteBuffer data = ByteBuffer.wrap(bytes).order(ByteOrder.LITTLE_ENDIAN);
        data.getInt();
        int id = data.getInt(), stack = data.getInt();
        boolean changed = id != page || stack != layer;
        if (changed) clearFocusNode();
        page = id;
        layer = stack;
        generation = serial;
        scroll = data.getInt();
        int previous = keyboard;
        keyboard = data.getInt();
        int y = data.getInt(), limit = data.getInt();
        nodes.clear();
        count = 0;
        while (data.hasRemaining()) {
            Item node = new Item(data);
            if (count == order.length) order = java.util.Arrays.copyOf(order, count * 2);
            order[count++] = node.key;
            nodes.put(node.key, node);
        }
        if (nodes.get(focused) == null) clearFocusNode();
        if (nodes.get(hovered) == null) hovered = 0;
        if (keyboard != previous && nodes.get(keyboard) != null) {
            notifyNode(keyboard, AccessibilityEvent.TYPE_VIEW_FOCUSED);
        }
        AccessibilityEvent e = AccessibilityEvent.obtain(AccessibilityEvent.TYPE_WINDOW_CONTENT_CHANGED);
        e.setContentChangeTypes(AccessibilityEvent.CONTENT_CHANGE_TYPE_SUBTREE);
        sendAccessibilityEventUnchecked(e);
        if (!changed && y != position) {
            AccessibilityEvent move = AccessibilityEvent.obtain(AccessibilityEvent.TYPE_VIEW_SCROLLED);
            move.setScrollable(true);
            move.setScrollY(y);
            move.setMaxScrollY(limit);
            sendAccessibilityEventUnchecked(move);
        }
        position = y;
    }

    private void notifyNode(int key, int type) {
        if (key == 0 || getParent() == null || !manager.isEnabled()) return;
        AccessibilityEvent event = AccessibilityEvent.obtain(type);
        event.setPackageName(getContext().getPackageName());
        event.setSource(this, key);
        Item item = nodes.get(key);
        if (item != null) {
            event.setClassName(item.role());
            event.setContentDescription(item.label);
            event.setChecked(item.checked);
        }
        getParent().requestSendAccessibilityEvent(this, event);
    }

    private void clearFocusNode() {
        notifyNode(focused, AccessibilityEvent.TYPE_VIEW_ACCESSIBILITY_FOCUS_CLEARED);
        focused = 0;
    }

    void explore(int x, int y) {
        if (!manager.isTouchExplorationEnabled()) return;
        int key = 0;
        for (int i = count - 1; i >= 0; --i) {
            if (nodes.get(order[i]).bounds.contains(x, y)) { key = order[i]; break; }
        }
        if (key == hovered) return;
        notifyNode(hovered, AccessibilityEvent.TYPE_VIEW_HOVER_EXIT);
        hovered = key;
        notifyNode(hovered, AccessibilityEvent.TYPE_VIEW_HOVER_ENTER);
    }

    @Override protected boolean dispatchHoverEvent(MotionEvent e) {
        if (!manager.isTouchExplorationEnabled()) return super.dispatchHoverEvent(e);
        explore(e.getActionMasked() == MotionEvent.ACTION_HOVER_EXIT ? -1 : (int)e.getX(), (int)e.getY());
        return true;
    }

    @Override public AccessibilityNodeProvider getAccessibilityNodeProvider() { return provider; }

    private final class Provider extends AccessibilityNodeProvider {
        @Override public AccessibilityNodeInfo findFocus(int type) {
            int key = type == AccessibilityNodeInfo.FOCUS_ACCESSIBILITY ? focused : keyboard;
            return key == 0 ? null : createAccessibilityNodeInfo(key);
        }

        @Override public AccessibilityNodeInfo createAccessibilityNodeInfo(int id) {
            if (id == HOST_VIEW_ID) {
                AccessibilityNodeInfo root = AccessibilityNodeInfo.obtain(SceneAccess.this);
                onInitializeAccessibilityNodeInfo(root);
                root.setScrollable((scroll & 3) != 0);
                if ((scroll & 1) != 0) root.addAction(AccessibilityNodeInfo.ACTION_SCROLL_BACKWARD);
                if ((scroll & 2) != 0) root.addAction(AccessibilityNodeInfo.ACTION_SCROLL_FORWARD);
                if (scroll == 4) root.addAction(AccessibilityNodeInfo.ACTION_EXPAND);
                for (int i = 0; i < count; i++) root.addChild(SceneAccess.this, order[i]);
                return root;
            }
            Item item = nodes.get(id);
            if (item == null) return null;
            AccessibilityNodeInfo n = AccessibilityNodeInfo.obtain();
            n.setSource(SceneAccess.this, id);
            n.setParent(SceneAccess.this);
            n.setPackageName(getContext().getPackageName());
            n.setClassName(item.role());
            n.setContentDescription(item.label);
            n.setEnabled(true);
            n.setImportantForAccessibility(true);
            n.setVisibleToUser(isShown());
            n.setBoundsInParent(item.bounds);
            Rect screen = new Rect(item.bounds);
            int[] offset = new int[2];
            getLocationOnScreen(offset);
            screen.offset(offset[0], offset[1]);
            n.setBoundsInScreen(screen);
            n.setFocusable(item.kind != 23 && scroll != 4);
            if (n.isFocusable()) n.addAction(id == keyboard ? AccessibilityNodeInfo.ACTION_CLEAR_FOCUS
                                                             : AccessibilityNodeInfo.ACTION_FOCUS);
            n.setFocused(id == keyboard);
            n.setAccessibilityFocused(id == focused);
            n.addAction(id == focused ? AccessibilityNodeInfo.ACTION_CLEAR_ACCESSIBILITY_FOCUS
                                      : AccessibilityNodeInfo.ACTION_ACCESSIBILITY_FOCUS);
            if (Build.VERSION.SDK_INT >= 28 && count > 0 && id == order[0] && item.kind == 23) n.setHeading(true);
            n.setCheckable(item.kind == 43 || item.kind == 24);
            n.setChecked(n.isCheckable() && item.checked);
            n.setSelected((item.kind == 44 || item.kind == 45) && item.checked);
            if (item.kind == 42) {
                n.setRangeInfo(AccessibilityNodeInfo.RangeInfo.obtain(AccessibilityNodeInfo.RangeInfo.RANGE_TYPE_INT,
                                                                       0, item.max, item.value));
                n.addAction(AccessibilityNodeInfo.AccessibilityAction.ACTION_SET_PROGRESS);
                if (item.value > 0) n.addAction(AccessibilityNodeInfo.ACTION_SCROLL_BACKWARD);
                if (item.value < item.max) n.addAction(AccessibilityNodeInfo.ACTION_SCROLL_FORWARD);
            } else if (item.kind != 23 || scroll == 4) {
                n.setClickable(true);
                n.addAction(AccessibilityNodeInfo.ACTION_CLICK);
                if (item.kind == 69) n.addAction(item.checked ? AccessibilityNodeInfo.ACTION_COLLAPSE : AccessibilityNodeInfo.ACTION_EXPAND);
            }
            return n;
        }

        @Override public boolean performAction(int id, int action, Bundle args) {
            if (id == HOST_VIEW_ID) {
                if (action == AccessibilityNodeInfo.ACTION_SCROLL_FORWARD && (scroll & 2) != 0) return send(0, FORWARD);
                if (action == AccessibilityNodeInfo.ACTION_SCROLL_BACKWARD && (scroll & 1) != 0) return send(0, BACKWARD);
                if (action == AccessibilityNodeInfo.ACTION_EXPAND && scroll == 4) return send(0, EXPAND);
                return SceneAccess.this.performAccessibilityAction(action, args);
            }
            Item item = nodes.get(id);
            if (item == null) return false;
            if (action == AccessibilityNodeInfo.ACTION_ACCESSIBILITY_FOCUS && focused != id) {
                clearFocusNode();
                focused = id;
                notifyNode(id, AccessibilityEvent.TYPE_VIEW_ACCESSIBILITY_FOCUSED);
                return true;
            }
            if (action == AccessibilityNodeInfo.ACTION_CLEAR_ACCESSIBILITY_FOCUS && focused == id) {
                clearFocusNode();
                return true;
            }
            if (scroll == 4 && action == AccessibilityNodeInfo.ACTION_CLICK) return send(0, EXPAND);
            if (scroll != 4 && item.kind != 23) {
                if (action == AccessibilityNodeInfo.ACTION_FOCUS && id != keyboard) return send(id, FOCUS);
                if (action == AccessibilityNodeInfo.ACTION_CLEAR_FOCUS && id == keyboard) return send(id, BLUR);
            }
            if (item.kind == 42) {
                if (action == AccessibilityNodeInfo.ACTION_SCROLL_BACKWARD && item.value > 0) return send(id, item.value - 1);
                if (action == AccessibilityNodeInfo.ACTION_SCROLL_FORWARD && item.value < item.max) return send(id, item.value + 1);
                if (action != AccessibilityNodeInfo.AccessibilityAction.ACTION_SET_PROGRESS.getId() || args == null) return false;
                float v = args.getFloat(AccessibilityNodeInfo.ACTION_ARGUMENT_PROGRESS_VALUE, Float.NaN);
                return v >= 0 && v <= item.max && send(id, Math.round(v));
            }
            if (action == AccessibilityNodeInfo.ACTION_CLICK && item.kind != 23 || item.kind == 69 &&
                action == (item.checked ? AccessibilityNodeInfo.ACTION_COLLAPSE : AccessibilityNodeInfo.ACTION_EXPAND)) {
                if (!send(id, CLICK)) return false;
                notifyNode(id, AccessibilityEvent.TYPE_VIEW_CLICKED);
                return true;
            }
            return false;
        }
    }
}
