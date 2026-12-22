// SPDX-License-Identifier: Apache-2.0
package org.oxura.rattle;

import android.animation.ValueAnimator;
import android.content.Context;
import android.graphics.Rect;
import android.view.SurfaceView;
import android.os.Build;
import android.os.Bundle;
import android.os.Parcelable;
import android.os.SystemClock;
import android.util.SparseIntArray;
import android.view.Display;
import android.view.Surface;
import android.view.Window;
import android.view.KeyEvent;
import android.view.MotionEvent;
import android.view.ViewConfiguration;
import android.view.accessibility.AccessibilityEvent;
import android.view.accessibility.AccessibilityManager;
import android.view.accessibility.AccessibilityNodeInfo;
import android.view.accessibility.AccessibilityNodeProvider;
import android.widget.OverScroller;
import java.nio.ByteBuffer;
import static org.oxura.rattle.SceneFrame.*;

/** A single EGL surface. The UI thread owns input and semantics; the GL thread owns GPU resources. */
final class SceneList extends SurfaceView {
    private static native void scheduleFrame(Runnable task);

    interface Host {
        ByteBuffer labels(int start, int count);
        long pointer(int op, int x, int y, int time, int slop);
        void activate(Item item);
        void slide(Item item, int value);
    }

    private final Host host;
    private final float dp;
    private final int gutter, slop, minSpeed, maxSpeed;
    private final OverScroller coast;
    private final Semantics semantics;
    private SceneFrame frame;
    private final SparseIntArray positions = new SparseIntArray();
    private int scroll, pointer = -1, down, focus, press;
    private int startY, slider, startValue, drag;
    private boolean outside, canPull, pulling;
    private float scale = 1, velocity;
    private long last, lastPull;
    private boolean tracking, pending, paused, busy;
    private final Runnable tick = this::advance;
    private final Runnable requestTick = () -> { redraw = true; schedule(); };
    private boolean redraw;
    private final Object lock = new Object();
    private SceneFrame published;
    private int offset, selected, active, pull, under;
    private float zoom;
    private boolean animate;
    private final SceneRenderer renderer;

    SceneList(Context context, int gutter, Host host) {
        super(context);
        this.host = host;
        this.gutter = gutter;
        dp = getResources().getDisplayMetrics().density;
        ViewConfiguration config = ViewConfiguration.get(context);
        slop = config.getScaledTouchSlop();
        minSpeed = config.getScaledMinimumFlingVelocity();
        maxSpeed = config.getScaledMaximumFlingVelocity();
        coast = new OverScroller(context);
        semantics = new Semantics();
        setId(R.id.scene);
        setFocusableInTouchMode(true);
        requestFocus();
        setImportantForAccessibility(IMPORTANT_FOR_ACCESSIBILITY_YES);
        renderer = new SceneRenderer(this, gutter);
        getHolder().addCallback(renderer);
    }

    // Request a supported mode, not a timer. Android may decline for battery or thermal reasons.
    void chooseRate(Surface surface) {
        Display display = getDisplay();
        Display.Mode current = display.getMode(), best = current;
        for (Display.Mode mode : display.getSupportedModes()) {
            if (mode.getPhysicalWidth() == current.getPhysicalWidth()
                    && mode.getPhysicalHeight() == current.getPhysicalHeight()
                    && mode.getRefreshRate() > best.getRefreshRate() && mode.getRefreshRate() <= 120.5f)
                best = mode;
        }
        if (best.getRefreshRate() < 89) return;
        if (Build.VERSION.SDK_INT >= 30) {
            surface.setFrameRate(best.getRefreshRate(), Surface.FRAME_RATE_COMPATIBILITY_DEFAULT);
        } else if (best != current) {
            Window window = ((android.app.Activity)getContext()).getWindow();
            android.view.WindowManager.LayoutParams params = window.getAttributes();
            params.preferredDisplayModeId = best.getModeId();
            window.setAttributes(params);
        }
    }

    void nextFrame() { post(requestTick); }

    boolean drawScene(SceneGpu gpu) {
        SceneFrame scene;
        int y, keyboard, pressed, distance, base;
        float factor;
        boolean motion;
        synchronized (lock) {
            scene = published; y = offset; keyboard = selected; pressed = active; factor = zoom; motion = animate;
            distance = pull; base = under;
        }
        return scene != null && gpu.draw(scene, y, keyboard, pressed, factor, motion, distance, base);
    }

    void busy(boolean value) {
        busy = value;
        if (busy) {
            coast.forceFinished(true);
            tracking = false;
            down = press = 0;
            // A quick tap can finish before the spring has published a
            // single pressed frame. Don't submit the unchanged page ahead
            // of the worker result. A visible held press still needs release.
            if (active != 0) publish();
        }
    }

    private void publish() {
        if (!busy) frame = frame.window(host, scroll, getHeight());
        synchronized (lock) {
            published = frame; offset = scroll; selected = focus != 0 ? focus : semantics.focused;
            active = press; zoom = scale;
            pull = drag;
            under = frame.below == null ? 0 : positions.get(frame.below.page);
            animate = !tracking && ValueAnimator.areAnimatorsEnabled();
        }
        renderer.request();
    }

    void bind(ByteBuffer data, boolean patch) {
        SceneFrame next = SceneFrame.read(frame, data, patch, dp);
        if (frame != null && (frame.page != next.page || frame.layer != next.layer)) {
            if (frame.below == null) positions.put(frame.page, scroll);
            scroll = next.below == null ? positions.get(next.page) : 0;
            focus = down = press = drag = slider = 0;
            tracking = pulling = false;
            coast.forceFinished(true);
            if (next.layer == SHEET && ValueAnimator.areAnimatorsEnabled()) {
                drag = next.viewport(getHeight());
                lastPull = SystemClock.uptimeMillis();
                schedule();
            }
        }
        frame = next;
        scroll = Math.min(scroll, limit());
        if (frame.keys.indexOfKey(focus) < 0) focus = 0;
        semantics.changed();
        publish();
    }

    boolean hasBack() { return frame != null && frame.back >= 0; }
    void back() { if (hasBack()) host.activate(frame.rows[frame.back]); }

    private int limit() {
        if (frame == null) return 0;
        int bottom = frame.below == null ? Math.round(24 * dp) : frame.padding;
        return Math.max(0, frame.extent() + bottom - frame.viewport(getHeight()));
    }

    @Override protected void onSizeChanged(int w, int h, int oldW, int oldH) {
        super.onSizeChanged(w, h, oldW, oldH);
        if (frame != null) { scroll = Math.min(scroll, limit()); publish(); }
    }

    @Override protected Parcelable onSaveInstanceState() {
        Bundle state = new Bundle();
        state.putParcelable("super", super.onSaveInstanceState());
        int first = frame.first(scroll);
        if (first < frame.end) {
            state.putInt("anchor", frame.rows[first].key);
            state.putFloat("fraction", (float)(scroll - frame.tops[first]) / (frame.bottom(first) - frame.tops[first]));
        }
        state.putInt("page", frame.page);
        return state;
    }
    @Override protected void onRestoreInstanceState(Parcelable saved) {
        Bundle state = (Bundle)saved;
        super.onRestoreInstanceState(state.getParcelable("super"));
        int y = frame.anchor(state.getInt("anchor"));
        if (y >= 0 && state.getInt("page") == frame.page) {
            scroll = Math.min(y, limit());
            frame = frame.window(host, scroll, getHeight());
            int i = frame.keys.get(state.getInt("anchor"), -1);
            if (i >= 0) {
                int distance = Math.round(state.getFloat("fraction") * (frame.bottom(i) - y));
                scroll = Math.max(0, Math.min(y + distance, limit()));
            }
            publish();
        }
    }

    private void move(int y) {
        int next = Math.max(0, Math.min(y, limit()));
        if (scroll == next) return;
        scroll = next;
        publish();
        sendAccessibilityEvent(AccessibilityEvent.TYPE_VIEW_SCROLLED);
    }

    private void schedule() {
        if (!paused && !pending) {
            pending = true;
            // Initial overlays may request a tick before the window exists.
            // Never block the input thread on the dynamic loader.
            if (SceneRenderer.ready()) scheduleFrame(tick);
            else postOnAnimation(tick);
        }
    }

    private void advance() {
        pending = false;
        if (paused || !isAttachedToWindow()) return;
        if (redraw) { redraw = false; renderer.request(); }
        if (coast.computeScrollOffset()) { move(coast.getCurrY()); schedule(); }
        if (drag > 0 && !pulling) {
            long now = SystemClock.uptimeMillis();
            drag = ValueAnimator.areAnimatorsEnabled() ? (int)(drag * Math.exp(-.023 * (now - lastPull))) : 0;
            lastPull = now;
            if (drag > 0) schedule();
            publish();
        }
        if (press == 0) return;
        float target = down != 0 ? .971f : 1;
        long time = SystemClock.uptimeMillis();
        double dt = last == 0 ? .008 : (time - last) * .001;
        last = time;
        // Exact damped oscillator, continuous velocity on release.
        double x = scale - target, b = (velocity + 22 * x) / 18;
        double decay = Math.exp(-22 * dt), cos = Math.cos(18 * dt), sin = Math.sin(18 * dt);
        double displacement = decay * (x * cos + b * sin);
        velocity = (float)(18 * decay * (b * cos - x * sin) - 22 * displacement);
        scale = target + (float)displacement;
        if (!ValueAnimator.areAnimatorsEnabled() || Math.abs(displacement) < .0002 && Math.abs(velocity) < .01) {
            scale = target; velocity = 0; last = 0;
            if (down == 0) press = 0;
        } else schedule();
        publish();
    }

    private int hit(float x, float y) {
        if (frame == null || x < gutter || x >= getWidth() - gutter || y < 0 || y >= getHeight()) return -1;
        int local = (int)y - frame.origin(getHeight()) - drag;
        if (local < frame.handle()) return -1;
        int i = frame.end;
        if (local < frame.viewport(getHeight())) {
            int at = scroll + local;
            i = frame.first(at);
            if (i >= frame.end || at < frame.tops[i]) return -1;
        }
        if (i >= frame.rows.length) return -1;
        int n = frame.rows[i].columns;
        return i + Math.min(n - 1, (int)((x - gutter) * n / (getWidth() - 2 * gutter)));
    }

    private boolean backdrop(int x, int y) {
        if (frame.below == null) return false;
        int top = frame.origin(getHeight()) + drag;
        return y < top || y >= top + frame.viewport(getHeight())
            || frame.layer == DIALOG && (x < gutter / 2 || x >= getWidth() - gutter / 2);
    }

    private void slide(Item item, int value) {
        int clamped = Math.max(0, Math.min(item.max, value));
        if (item.value != clamped) host.slide(item, clamped);
    }

    private void slideAt(Item item, int x) {
        float edge = gutter + 14 * dp;
        slide(item, Math.round(item.max * (x - edge) / Math.max(1, getWidth() - 2 * edge)));
    }

    @Override public boolean onTouchEvent(MotionEvent e) {
        if (frame == null || busy) return false;
        int action = e.getActionMasked();
        int time = (int)e.getEventTime();
        int x = Math.round(e.getX()), y = Math.round(e.getY());
        if (action == MotionEvent.ACTION_DOWN) {
            boolean interrupted = !coast.isFinished();
            coast.forceFinished(true);
            pointer = e.getPointerId(0);
            tracking = true;
            focus = 0;
            int i = hit(x, y);
            outside = backdrop(x, y);
            startY = y;
            canPull = frame.layer == SHEET && scroll == 0;
            pulling = false;
            slider = 0;
            down = i < 0 || interrupted || frame.rows[i].kind == PANEL ? 0 : frame.rows[i].key;
            if (down != 0 && frame.rows[i].kind == SLIDER) {
                // The independent GL thread can render this move before the next UI vsync.
                requestUnbufferedDispatch(e);
                slider = down;
                startValue = frame.rows[i].value;
                down = 0;
            }
            press = down;
            velocity = 0; scale = 1; last = 0;
            host.pointer(10, x, y, time, slop);
            // A slider follows the finger before touch slop is crossed. Vertical
            // intent or cancellation must restore the value from ACTION_DOWN.
            if (slider != 0) slideAt(frame.rows[i], x);
            else if (press != 0) schedule();
            else publish();
        } else if (tracking) {
            boolean cancel = action == MotionEvent.ACTION_CANCEL || e.getPointerCount() != 1 || e.getPointerId(0) != pointer;
            boolean up = action == MotionEvent.ACTION_UP;
            long cmd = host.pointer(cancel ? 13 : up ? 12 : 11, x, y, time, slop);
            int type = (int)(cmd >>> 32), value = (int)cmd, key = down;
            if (cancel || up) tracking = false;
            if (type != 0 || !tracking) {
                down = 0;
                if (press != 0 || type == 2) schedule();
            }
            if (outside) {
                if (type == 3 && backdrop(x, y)) back();
                return true;
            }
            if (slider != 0) {
                int index = frame.keys.get(slider, -1);
                if (index < 0 || frame.rows[index].kind != SLIDER) slider = 0;
                else {
                    Item item = frame.rows[index];
                    if (cancel || type == 1) slide(item, startValue);
                    else slideAt(item, x);
                    if (!tracking || type == 1) slider = 0;
                    if (type != 1) return true;
                }
            }
            if (pulling || type == 1 && canPull && scroll == 0 && y > startY) {
                drag = Math.max(0, y - startY);
                pulling = tracking;
                lastPull = SystemClock.uptimeMillis();
                if (up && drag > Math.min(frame.viewport(getHeight()) / 3, dp * 108)) back();
                else { publish(); if (!tracking) schedule(); }
                return true;
            }
            if (type == 1) move(scroll + value);
            else if (type == 2 && Math.abs(value) >= minSpeed && ValueAnimator.areAnimatorsEnabled()) {
                coast.fling(0, scroll, 0, Math.max(-maxSpeed, Math.min(maxSpeed, value)), 0, 0, 0, limit());
            } else if (type == 3 && key != 0) {
                int i = hit(x, y);
                if (i >= 0 && frame.rows[i].key == key) host.activate(frame.rows[i]);
            } else if (type == 4) back();
        }
        return true;
    }

    @Override public boolean onGenericMotionEvent(MotionEvent event) {
        if (event.getActionMasked() != MotionEvent.ACTION_SCROLL) return super.onGenericMotionEvent(event);
        if (frame == null || busy) return false;
        move(scroll - Math.round(event.getAxisValue(MotionEvent.AXIS_VSCROLL) * dp * 56));
        return true;
    }

    @Override public boolean onKeyDown(int key, KeyEvent event) {
        if (frame == null || busy) return false;
        if (key == KeyEvent.KEYCODE_MOVE_HOME || key == KeyEvent.KEYCODE_MOVE_END
                || key == KeyEvent.KEYCODE_PAGE_UP || key == KeyEvent.KEYCODE_PAGE_DOWN) {
            focus = 0;
            int step = frame.viewport(getHeight());
            move(key == KeyEvent.KEYCODE_MOVE_HOME ? 0 : key == KeyEvent.KEYCODE_MOVE_END ? limit()
                : key == KeyEvent.KEYCODE_PAGE_DOWN ? scroll + step : scroll - step);
            return true;
        }
        int i = frame.keys.get(focus, -1);
        boolean left = key == KeyEvent.KEYCODE_DPAD_LEFT, right = key == KeyEvent.KEYCODE_DPAD_RIGHT;
        if (i >= 0 && frame.rows[i].kind == SLIDER && (left || right)) {
            slide(frame.rows[i], frame.rows[i].value + (left ? -1 : 1));
            return true;
        }
        if (left || right || key == KeyEvent.KEYCODE_DPAD_DOWN || key == KeyEvent.KEYCODE_DPAD_UP || key == KeyEvent.KEYCODE_TAB) {
            int step = left || key == KeyEvent.KEYCODE_DPAD_UP || event.isShiftPressed() ? -1 : 1;
            if (i == -1) i = step < 0 ? frame.rows.length : frame.first(scroll) - 1;
            for (i += step; i >= 0 && i < frame.rows.length; i += step) {
                if (frame.rows[i].kind == PANEL) continue;
                focus = frame.rows[i].key;
                reveal(i);
                publish();
                return true;
            }
        } else if (i >= 0 && (key == KeyEvent.KEYCODE_ENTER || key == KeyEvent.KEYCODE_DPAD_CENTER || key == KeyEvent.KEYCODE_SPACE)) {
            if (event.getRepeatCount() == 0 && frame.rows[i].kind != SLIDER) host.activate(frame.rows[i]);
            return true;
        }
        return super.onKeyDown(key, event);
    }

    private void reveal(int i) {
        if (i >= frame.end) return;
        int view = frame.viewport(getHeight());
        if (frame.tops[i] < scroll + frame.handle()) move(frame.tops[i] - frame.handle());
        else if (frame.bottom(i) > scroll + view) move(frame.bottom(i) - view);
    }

    void onResume() {
        paused = false;
        renderer.pause(false);
        if (frame != null) publish();
    }

    void onPause() {
        paused = true;
        tracking = pulling = false;
        drag = slider = 0;
        coast.forceFinished(true);
        down = press = 0;
        renderer.pause(true);
    }

    @Override public AccessibilityNodeProvider getAccessibilityNodeProvider() { return semantics; }
    @Override public boolean dispatchHoverEvent(MotionEvent e) {
        if (!semantics.manager.isTouchExplorationEnabled()) return super.dispatchHoverEvent(e);
        int i = e.getActionMasked() == MotionEvent.ACTION_HOVER_EXIT ? -1 : hit(e.getX(), e.getY());
        return semantics.hover(i < 0 ? 0 : frame.rows[i].key);
    }

    private final class Semantics extends AccessibilityNodeProvider {
        final AccessibilityManager manager = getContext().getSystemService(AccessibilityManager.class);
        private int focused, hovered;

        private void event(int key, int type) {
            if (!manager.isEnabled() || key == 0) return;
            AccessibilityEvent e = AccessibilityEvent.obtain(type);
            e.setSource(SceneList.this, key);
            e.setPackageName(getContext().getPackageName());
            getParent().requestSendAccessibilityEvent(SceneList.this, e);
        }

        boolean hover(int key) {
            if (key != hovered) {
                event(hovered, AccessibilityEvent.TYPE_VIEW_HOVER_EXIT);
                event(key, AccessibilityEvent.TYPE_VIEW_HOVER_ENTER);
                hovered = key;
            }
            return key != 0;
        }

        void changed() {
            if (frame.keys.get(focused, -1) < 0) focused = 0;
            if (manager.isEnabled()) sendAccessibilityEvent(AccessibilityEvent.TYPE_WINDOW_CONTENT_CHANGED);
        }

        @Override public AccessibilityNodeInfo findFocus(int type) {
            int key = type == AccessibilityNodeInfo.FOCUS_ACCESSIBILITY ? focused : focus;
            return key == 0 ? null : createAccessibilityNodeInfo(key);
        }

        @Override public AccessibilityNodeInfo createAccessibilityNodeInfo(int key) {
            if (frame == null) return null;
            if (key == HOST_VIEW_ID) {
                AccessibilityNodeInfo root = AccessibilityNodeInfo.obtain(SceneList.this);
                onInitializeAccessibilityNodeInfo(root);
                root.setScrollable(limit() > 0);
                if (scroll > 0) root.addAction(AccessibilityNodeInfo.ACTION_SCROLL_BACKWARD);
                if (scroll < limit()) root.addAction(AccessibilityNodeInfo.ACTION_SCROLL_FORWARD);
                for (int i = frame.first(scroll + frame.handle()); i < frame.end && frame.tops[i] < scroll + frame.viewport(getHeight()); i++)
                    root.addChild(SceneList.this, frame.rows[i].key);
                for (int i = frame.end; i < frame.rows.length; i++) root.addChild(SceneList.this, frame.rows[i].key);
                return root;
            }
            int i = frame.keys.get(key, -1);
            if (i < 0) return null;
            Item item = frame.rows[i];
            AccessibilityNodeInfo node = AccessibilityNodeInfo.obtain();
            node.setSource(SceneList.this, key);
            node.setParent(SceneList.this);
            node.setPackageName(getContext().getPackageName());
            node.setClassName(item.kind == PANEL ? "android.widget.TextView" :
                item.kind == TILE ? "android.widget.CheckBox" : item.kind == SWITCH ? "android.widget.Switch" :
                item.kind == SLIDER ? "android.widget.SeekBar" : "android.widget.Button");
            node.setContentDescription(item.description());
            node.setEnabled(true);
            if (android.os.Build.VERSION.SDK_INT >= 28 && item.kind == PANEL)
                node.setHeading(i == 0);
            boolean toggle = item.kind == TILE || item.kind == SWITCH;
            node.setCheckable(toggle);
            node.setChecked(toggle && item.checked);
            node.setSelected((item.kind == TAB || item.kind == NAV) && item.checked);
            if (item.kind == SLIDER) {
                node.setRangeInfo(AccessibilityNodeInfo.RangeInfo.obtain(
                    AccessibilityNodeInfo.RangeInfo.RANGE_TYPE_INT, 0, item.max, item.value));
                node.addAction(AccessibilityNodeInfo.AccessibilityAction.ACTION_SET_PROGRESS);
                if (item.value > 0) node.addAction(AccessibilityNodeInfo.ACTION_SCROLL_BACKWARD);
                if (item.value < item.max) node.addAction(AccessibilityNodeInfo.ACTION_SCROLL_FORWARD);
            }
            node.setClickable(item.kind != PANEL && item.kind != SLIDER);
            node.setFocusable(true);
            node.setFocused(key == focus);
            node.setAccessibilityFocused(key == focused);
            if (node.isClickable()) node.addAction(AccessibilityNodeInfo.ACTION_CLICK);
            node.addAction(key == focused ? AccessibilityNodeInfo.ACTION_CLEAR_ACCESSIBILITY_FOCUS
                                          : AccessibilityNodeInfo.ACTION_ACCESSIBILITY_FOCUS);
            int origin = frame.origin(getHeight()) + drag, dock = getHeight() - frame.bar;
            int width = getWidth() - 2 * gutter;
            int y = i < frame.end ? origin + frame.tops[i] - scroll : dock;
            Rect bounds = new Rect(gutter + width * item.column / item.columns, y,
                gutter + width * (item.column+1) / item.columns, y + frame.bottom(i) - frame.tops[i]);
            node.setBoundsInParent(bounds);
            node.setVisibleToUser(isShown() && bounds.intersect(0, origin + frame.handle(), getWidth(),
                i < frame.end ? origin + frame.viewport(getHeight()) : getHeight()));
            int[] pos = new int[2];
            getLocationOnScreen(pos);
            bounds.offset(pos[0], pos[1]);
            node.setBoundsInScreen(bounds);
            return node;
        }

        @Override public boolean performAction(int key, int action, Bundle args) {
            if (frame == null || busy) return false;
            if (key == HOST_VIEW_ID) {
                if (action == AccessibilityNodeInfo.ACTION_SCROLL_FORWARD) move(scroll + getHeight() * 3/4);
                else if (action == AccessibilityNodeInfo.ACTION_SCROLL_BACKWARD) move(scroll - getHeight() * 3/4);
                else return performAccessibilityAction(action, args);
                return true;
            }
            int i = frame.keys.get(key, -1);
            if (i < 0) return false;
            Item item = frame.rows[i];
            if (item.kind == SLIDER) {
                if (action == AccessibilityNodeInfo.AccessibilityAction.ACTION_SET_PROGRESS.getId()) {
                    if (args == null) return false;
                    float value = args.getFloat(AccessibilityNodeInfo.ACTION_ARGUMENT_PROGRESS_VALUE, Float.NaN);
                    if (!Float.isFinite(value)) return false;
                    slide(item, Math.round(value));
                    return true;
                }
                if (action == AccessibilityNodeInfo.ACTION_SCROLL_FORWARD || action == AccessibilityNodeInfo.ACTION_SCROLL_BACKWARD) {
                    slide(item, item.value + (action == AccessibilityNodeInfo.ACTION_SCROLL_FORWARD ? 1 : -1));
                    return true;
                }
            }
            if (action == AccessibilityNodeInfo.ACTION_CLICK && item.kind != PANEL && item.kind != SLIDER) {
                event(key, AccessibilityEvent.TYPE_VIEW_CLICKED);
                host.activate(frame.rows[i]);
            } else if (action == AccessibilityNodeInfo.ACTION_ACCESSIBILITY_FOCUS && key != focused) {
                event(focused, AccessibilityEvent.TYPE_VIEW_ACCESSIBILITY_FOCUS_CLEARED);
                focused = key;
                reveal(i);
                event(key, AccessibilityEvent.TYPE_VIEW_ACCESSIBILITY_FOCUSED);
                publish();
            } else if (action == AccessibilityNodeInfo.ACTION_CLEAR_ACCESSIBILITY_FOCUS && key == focused) {
                focused = 0;
                event(key, AccessibilityEvent.TYPE_VIEW_ACCESSIBILITY_FOCUS_CLEARED);
                publish();
            } else return false;
            return true;
        }
    }
}
