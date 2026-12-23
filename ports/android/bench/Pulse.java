// SPDX-License-Identifier: Apache-2.0
// Run via adb shell app_process, never linked into the measured applications.
import android.app.Instrumentation;
import android.os.Looper;
import android.os.SystemClock;
import android.view.InputDevice;
import android.view.KeyEvent;
import android.view.MotionEvent;

public final class Pulse {
    private static final Instrumentation input = new Instrumentation();

    private static void send(long down, int action, int x, int y) {
        MotionEvent event = MotionEvent.obtain(down, SystemClock.uptimeMillis(), action, x, y, 0);
        event.setSource(InputDevice.SOURCE_TOUCHSCREEN);
        input.sendPointerSync(event);
        event.recycle();
    }

    public static void main(String[] args) {
        Looper.prepare();
        if (args[0].equals("back")) {
            long stamp = System.nanoTime();
            input.sendKeyDownUpSync(KeyEvent.KEYCODE_BACK);
            System.out.println(stamp);
            return;
        }
        if (args[0].equals("tap")) {
            int x = Integer.parseInt(args[1]), y = Integer.parseInt(args[2]);
            long down = SystemClock.uptimeMillis();
            long stamp = System.nanoTime();
            send(down, MotionEvent.ACTION_DOWN, x, y);
            send(down, MotionEvent.ACTION_UP, x, y);
            System.out.println(stamp);
            return;
        }
        int start = Integer.parseInt(args[0]), end = Integer.parseInt(args[1]);
        int y = Integer.parseInt(args[2]);
        long down = SystemClock.uptimeMillis();
        if (args.length == 5 && (args[3].equals("sustain") || args[3].equals("scroll"))) {
            boolean scroll = args[3].equals("scroll");
            // One pass per second. Synchronous injection can run late; report
            // the actual interval, not a fictitious 120 Hz input stream.
            int moves = 120 * Integer.parseInt(args[4]);
            long startTime = System.nanoTime();
            send(down, MotionEvent.ACTION_DOWN, scroll ? y : start, scroll ? start : y);
            for (int i = 1; i <= moves; i++) {
                long delay = down + i * 1000L / 120 - SystemClock.uptimeMillis();
                if (delay > 0) SystemClock.sleep(delay);
                int distance = 120 - Math.abs(i % 240 - 120);
                int position = start + (end - start) * distance / 120;
                send(down, MotionEvent.ACTION_MOVE, scroll ? y : position, scroll ? position : y);
            }
            send(down, MotionEvent.ACTION_UP, scroll ? y : end, scroll ? end : y);
            System.out.println(startTime + " " + System.nanoTime() + " " + moves);
            return;
        }
        if (args.length == 4 && args[3].equals("sweep")) {
            // Match Perfetto's BOOTTIME clock, not uptime since last wake.
            System.out.println(SystemClock.elapsedRealtimeNanos());
            send(down, MotionEvent.ACTION_DOWN, start, y);
            // Fixed work even if synchronous input injection falls behind.
            final int hz = 50;
            for (int i = 1; i <= 5 * hz; i++) {
                long delay = down + i * 1000L / hz - SystemClock.uptimeMillis();
                if (delay > 0) SystemClock.sleep(delay);
                int distance = hz - Math.abs(i % (2 * hz) - hz);
                send(down, MotionEvent.ACTION_MOVE, start + (end - start) * distance / hz, y);
            }
            send(down, MotionEvent.ACTION_UP, end, y);
            System.out.println(SystemClock.elapsedRealtimeNanos());
            System.out.println(5 * hz);
            return;
        }
        System.out.println(System.nanoTime());
        send(down, MotionEvent.ACTION_DOWN, start, y);
        SystemClock.sleep(300);
        System.out.println(System.nanoTime());
        send(down, MotionEvent.ACTION_MOVE, end, y);
        SystemClock.sleep(200);
        System.out.println(System.nanoTime());
        send(down, MotionEvent.ACTION_UP, end, y);
    }
}
