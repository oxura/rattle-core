// SPDX-License-Identifier: Apache-2.0
package org.oxura.rattle;

import android.animation.ValueAnimator;
import android.content.Context;
import android.graphics.Rect;
import android.opengl.GLSurfaceView;
import android.os.Bundle;
import android.os.Parcelable;
import android.os.SystemClock;
import android.view.KeyEvent;
import android.view.MotionEvent;
import android.view.ViewConfiguration;
import android.view.accessibility.AccessibilityEvent;
import android.view.accessibility.AccessibilityManager;
import android.view.accessibility.AccessibilityNodeInfo;
import android.view.accessibility.AccessibilityNodeProvider;
import android.widget.OverScroller;
import java.nio.ByteBuffer;
import javax.microedition.khronos.egl.EGLConfig;
import javax.microedition.khronos.opengles.GL10;
import static org.oxura.rattle.SceneFrame.*;

/** A single EGL surface. The UI thread owns input and semantics; the GL thread owns GPU resources. */
final class SceneList extends GLSurfaceView implements GLSurfaceView.Renderer {
    interface Host {
        long pointer(int op, int x, int y, int time, int slop);
        void activate(Item item);
    }

    private final Host host;
    private final float dp;
    private final int gutter, slop, minSpeed, maxSpeed;
    private final OverScroller coast;
    private final Semantics semantics;
    private SceneFrame frame;
    private int scroll, previousScroll, previousPage, pointer = -1, down, focus, press;
    private float scale = 1, velocity;
    private long last;
    private boolean tracking, pending;
    private final Runnable tick = this::advance;
    private final Runnable redraw = this::requestRender;
    private final Object lock = new Object();
    private SceneFrame published;
    private int offset, selected, active;
    private float zoom;
    private boolean animate;
    private SceneGpu gpu;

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
        setEGLContextClientVersion(3);
        setEGLConfigChooser(8, 8, 8, 0, 0, 0);
        setRenderer(this);
        setRenderMode(RENDERMODE_WHEN_DIRTY);
    }

    @Override public void onSurfaceCreated(GL10 gl, EGLConfig config) {
        gpu = new SceneGpu(getContext(), gutter);
        gpu.create();
    }
    @Override public void onSurfaceChanged(GL10 gl, int w, int h) { gpu.resize(w, h); }
    @Override public void onDrawFrame(GL10 gl) {
        SceneFrame scene;
        int y, keyboard, pressed;
        float factor;
        boolean motion;
        synchronized (lock) {
            scene = published; y = offset; keyboard = selected; pressed = active; factor = zoom; motion = animate;
        }
        if (scene != null && gpu.draw(scene, y, keyboard, pressed, factor, motion)) postOnAnimation(redraw);
    }

    private void publish() {
        synchronized (lock) {
            published = frame; offset = scroll; selected = focus != 0 ? focus : semantics.focused;
            active = press; zoom = scale;
            animate = !tracking && ValueAnimator.areAnimatorsEnabled();
        }
        requestRender();
    }

    void bind(ByteBuffer data, boolean patch) {
        SceneFrame next = new SceneFrame(frame, data, patch, dp);
        if (frame != null && frame.page != next.page) {
            int restore = previousPage == next.page ? previousScroll : 0;
            previousPage = frame.page;
            previousScroll = scroll;
            scroll = restore;
            focus = down = press = 0;
            coast.forceFinished(true);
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
        return frame == null ? 0 : Math.max(0, frame.tops[frame.rows.length] + Math.round(32 * dp) - getHeight());
    }

    @Override protected void onSizeChanged(int w, int h, int oldW, int oldH) {
        super.onSizeChanged(w, h, oldW, oldH);
        if (frame != null) { scroll = Math.min(scroll, limit()); publish(); }
    }

    @Override protected Parcelable onSaveInstanceState() {
        Bundle state = new Bundle();
        state.putParcelable("super", super.onSaveInstanceState());
        int first = frame.first(scroll);
        if (first < frame.rows.length) {
            state.putInt("anchor", frame.rows[first].key);
            state.putFloat("fraction", (float)(scroll - frame.tops[first]) / (frame.tops[first+1] - frame.tops[first]));
        }
        state.putInt("page", frame.page);
        return state;
    }
    @Override protected void onRestoreInstanceState(Parcelable saved) {
        Bundle state = (Bundle)saved;
        super.onRestoreInstanceState(state.getParcelable("super"));
        int i = frame.keys.get(state.getInt("anchor"), -1);
        if (i >= 0 && state.getInt("page") == frame.page) {
            int distance = Math.round(state.getFloat("fraction") * (frame.tops[i+1] - frame.tops[i]));
            scroll = Math.max(0, Math.min(frame.tops[i] + distance, limit()));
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
        if (!pending) { pending = true; postOnAnimation(tick); }
    }

    private void advance() {
        pending = false;
        if (coast.computeScrollOffset()) { move(coast.getCurrY()); schedule(); }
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
        int at = scroll + (int)y;
        int i = frame.first(at);
        return i < frame.rows.length && at >= frame.tops[i] ? i : -1;
    }

    @Override public boolean onTouchEvent(MotionEvent e) {
        if (frame == null) return false;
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
            down = i < 0 || interrupted || frame.rows[i].kind == PANEL ? 0 : frame.rows[i].key;
            press = down;
            velocity = 0; scale = 1; last = 0;
            host.pointer(10, x, y, time, slop);
            advance();
            publish();
        } else if (tracking) {
            boolean cancel = action == MotionEvent.ACTION_CANCEL || e.getPointerCount() != 1 || e.getPointerId(0) != pointer;
            boolean up = action == MotionEvent.ACTION_UP;
            long cmd = host.pointer(cancel ? 13 : up ? 12 : 11, x, y, time, slop);
            int type = (int)(cmd >>> 32), value = (int)cmd, key = down;
            if (cancel || up) tracking = false;
            if (type != 0 || !tracking) { down = 0; schedule(); }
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
        move(scroll - Math.round(event.getAxisValue(MotionEvent.AXIS_VSCROLL) * dp * 56));
        return true;
    }

    @Override public boolean onKeyDown(int key, KeyEvent event) {
        if (frame == null) return false;
        int i = frame.keys.get(focus, -1);
        if (key == KeyEvent.KEYCODE_DPAD_DOWN || key == KeyEvent.KEYCODE_DPAD_UP || key == KeyEvent.KEYCODE_TAB) {
            int step = key == KeyEvent.KEYCODE_DPAD_UP || event.isShiftPressed() ? -1 : 1;
            if (i == -1) i = step < 0 ? frame.rows.length : frame.first(scroll) - 1;
            for (i += step; i >= 0 && i < frame.rows.length; i += step) {
                if (frame.rows[i].kind == PANEL) continue;
                focus = frame.rows[i].key;
                reveal(i);
                publish();
                return true;
            }
        } else if (i >= 0 && (key == KeyEvent.KEYCODE_ENTER || key == KeyEvent.KEYCODE_DPAD_CENTER || key == KeyEvent.KEYCODE_SPACE)) {
            if (event.getRepeatCount() == 0) host.activate(frame.rows[i]);
            return true;
        }
        return super.onKeyDown(key, event);
    }

    private void reveal(int i) {
        if (frame.tops[i] < scroll) move(frame.tops[i]);
        else if (frame.tops[i+1] > scroll + getHeight()) move(frame.tops[i+1] - getHeight());
    }

    @Override public void onResume() {
        super.onResume();
        if (frame != null) publish();
    }

    @Override public void onPause() {
        removeCallbacks(tick);
        removeCallbacks(redraw);
        pending = tracking = false;
        coast.forceFinished(true);
        down = press = 0;
        super.onPause();
        gpu = null;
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
                for (int i = frame.first(scroll); i < frame.rows.length && frame.tops[i] < scroll + getHeight(); i++)
                    root.addChild(SceneList.this, frame.rows[i].key);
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
                item.kind == TILE ? "android.widget.CheckBox" : "android.widget.Button");
            node.setContentDescription(item.description());
            node.setEnabled(true);
            if (android.os.Build.VERSION.SDK_INT >= 28 && item.kind == PANEL)
                node.setHeading(i == 0);
            node.setCheckable(item.kind == TILE);
            node.setChecked(item.checked);
            node.setClickable(item.kind != PANEL);
            node.setFocusable(true);
            node.setFocused(key == focus);
            node.setAccessibilityFocused(key == focused);
            if (item.kind != PANEL) node.addAction(AccessibilityNodeInfo.ACTION_CLICK);
            node.addAction(key == focused ? AccessibilityNodeInfo.ACTION_CLEAR_ACCESSIBILITY_FOCUS
                                          : AccessibilityNodeInfo.ACTION_ACCESSIBILITY_FOCUS);
            Rect bounds = new Rect(gutter, frame.tops[i] - scroll, getWidth()-gutter, frame.tops[i+1] - scroll);
            node.setBoundsInParent(bounds);
            node.setVisibleToUser(isShown() && bounds.intersect(0, 0, getWidth(), getHeight()));
            int[] pos = new int[2];
            getLocationOnScreen(pos);
            bounds.offset(pos[0], pos[1]);
            node.setBoundsInScreen(bounds);
            return node;
        }

        @Override public boolean performAction(int key, int action, Bundle args) {
            if (frame == null) return false;
            if (key == HOST_VIEW_ID) {
                if (action == AccessibilityNodeInfo.ACTION_SCROLL_FORWARD) move(scroll + getHeight() * 3/4);
                else if (action == AccessibilityNodeInfo.ACTION_SCROLL_BACKWARD) move(scroll - getHeight() * 3/4);
                else return performAccessibilityAction(action, args);
                return true;
            }
            int i = frame.keys.get(key, -1);
            if (i < 0) return false;
            if (action == AccessibilityNodeInfo.ACTION_CLICK && frame.rows[i].kind != PANEL) {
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
