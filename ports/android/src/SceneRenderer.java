// SPDX-License-Identifier: Apache-2.0
package org.oxura.rattle;

import android.view.Surface;
import android.view.SurfaceHolder;
import java.util.ArrayList;
import java.util.concurrent.CountDownLatch;

/** One thread per surface lifetime. No synchronous calls back to the UI thread. */
final class SceneRenderer implements SurfaceHolder.Callback2 {
    // The loader and the render thread race only to initialize the same
    // process-wide library. Widgets never reach this class.
    private static volatile boolean loaded;

    static void preload() {
        if (!loaded) new Thread(SceneRenderer::load, "RattleLoad").start();
    }

    private static synchronized void load() {
        if (!loaded) {
            System.loadLibrary("scene");
            loaded = true;
        }
    }

    static boolean ready() { return loaded; }

    private final SceneList view;
    private final int gutter;
    private Thread worker;
    private boolean dirty, stopped, paused;
    private int width, height;
    private ArrayList<Runnable> completions;

    SceneRenderer(SceneList view, int gutter) {
        this.view = view;
        this.gutter = gutter;
    }

    synchronized void request() { dirty = true; notifyAll(); }
    synchronized void pause(boolean value) { paused = value; request(); }

    @Override public synchronized void surfaceCreated(SurfaceHolder holder) {
        view.chooseRate(holder.getSurface());
        stopped = false;
        width = height = 0;
        Surface surface = holder.getSurface();
        worker = new Thread(() -> render(surface), "RattleGL");
        worker.start();
    }

    @Override public synchronized void surfaceChanged(SurfaceHolder holder, int format, int w, int h) {
        width = w;
        height = h;
        request();
    }

    @Override public synchronized void surfaceRedrawNeededAsync(SurfaceHolder holder, Runnable done) {
        if (completions == null) completions = new ArrayList<>();
        completions.add(done);
        request();
    }

    @Override public void surfaceRedrawNeeded(SurfaceHolder holder) {
        CountDownLatch latch = new CountDownLatch(1);
        surfaceRedrawNeededAsync(holder, latch::countDown);
        try { latch.await(); }
        catch (InterruptedException e) { Thread.currentThread().interrupt(); }
    }

    @Override public void surfaceDestroyed(SurfaceHolder holder) {
        synchronized (this) { stopped = true; notifyAll(); }
        // SurfaceHolder forbids touching the native window after this returns.
        boolean interrupted = false;
        for (;;) {
            try { worker.join(); break; }
            catch (InterruptedException e) { interrupted = true; }
        }
        worker = null;
        if (interrupted) Thread.currentThread().interrupt();
        complete(completions);
        completions = null;
    }

    private static void complete(ArrayList<Runnable> callbacks) {
        if (callbacks != null) for (Runnable done : callbacks) done.run();
    }

    private void render(Surface surface) {
        android.os.Process.setThreadPriority(android.os.Process.THREAD_PRIORITY_DISPLAY);
        load();
        long window = 0;
        int w = 0, h = 0;
        SceneGpu gpu = null;
        boolean recovering = false;
        try {
            for (;;) {
                int nextW, nextH;
                ArrayList<Runnable> done;
                synchronized (this) {
                    while (!stopped && (!dirty || (paused && completions == null) || width == 0 || height == 0)) {
                        try { wait(); }
                        catch (InterruptedException e) { Thread.currentThread().interrupt(); return; }
                    }
                    if (stopped) return;
                    nextW = width;
                    nextH = height;
                    dirty = false;
                    done = completions;
                    completions = null;
                }
                try {
                    if (window == 0) {
                        window = SceneGpu.open(surface);
                        if (window == 0) {
                            if (!surface.isValid()) continue;
                            throw new IllegalStateException("Cannot create EGL ES3 surface");
                        }
                        gpu = new SceneGpu(view.getContext(), gutter);
                        gpu.create();
                        w = h = 0;
                    }
                    if (w != nextW || h != nextH) gpu.resize(w = nextW, h = nextH);
                    boolean more = view.drawScene(gpu);
                    int status = gpu.present(window);
                    if (status == 1) {
                        recovering = false;
                        if (more) view.nextFrame();
                    } else {
                        SceneGpu.close(window);
                        window = 0;
                        if (!surface.isValid()) continue;
                        // EGL_CONTEXT_LOST and EGL_BAD_SURFACE invalidate every GL name.
                        if (recovering || (status != 0x300e && status != 0x300d))
                            throw new IllegalStateException("EGL swap failed: " + Integer.toHexString(status));
                        recovering = true;
                        request();
                    }
                } finally { complete(done); }
            }
        } finally { if (window != 0) SceneGpu.close(window); }
    }
}
