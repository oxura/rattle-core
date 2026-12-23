// SPDX-License-Identifier: Apache-2.0
package org.oxura.rattle;

import android.Manifest;
import android.app.NativeActivity;
import android.app.Notification;
import android.app.NotificationChannel;
import android.app.NotificationManager;
import android.app.PendingIntent;
import android.content.ActivityNotFoundException;
import android.content.ClipData;
import android.content.ContentProvider;
import android.content.ContentValues;
import android.content.Context;
import android.content.Intent;
import android.content.pm.PackageManager;
import android.content.res.AssetFileDescriptor;
import android.database.Cursor;
import android.database.MatrixCursor;
import android.graphics.Bitmap;
import android.graphics.BitmapFactory;
import android.graphics.Matrix;
import android.location.Location;
import android.location.LocationListener;
import android.location.LocationManager;
import android.location.LocationProvider;
import android.media.ExifInterface;
import android.net.Uri;
import android.os.Build;
import android.os.Bundle;
import android.os.CancellationSignal;
import android.os.Handler;
import android.os.HandlerThread;
import android.os.Looper;
import android.os.OperationCanceledException;
import android.os.ParcelFileDescriptor;
import android.os.ProxyFileDescriptorCallback;
import android.os.SystemClock;
import android.os.storage.StorageManager;
import android.provider.MediaStore;
import android.provider.OpenableColumns;
import android.system.ErrnoException;
import android.system.OsConstants;
import java.io.BufferedInputStream;
import java.io.BufferedOutputStream;
import java.io.File;
import java.io.FileNotFoundException;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.lang.ref.WeakReference;
import java.nio.charset.StandardCharsets;
import java.util.HashSet;
import java.util.Locale;
import java.util.UUID;
import java.util.concurrent.atomic.AtomicBoolean;

/** Opt-in Android callbacks. No application classes, views or model state. */
public final class DeviceActivity extends NativeActivity {
    private static final int CAMERA = 1, GALLERY = 2, NOTIFY = 3, LOCATION = 4, MAP = 5,
            COARSE = 6, FINE = 7, NOTIFICATIONS = 8, REMOVE = 10, HAPTIC = 11,
            OPEN_TEXT = 12, NEXT_TEXT = 13, CREATE_TEXT = 14, WRITE_TEXT = 15, CLOSE_TEXT = 16;
    private static final int DONE = 0, INVALID = 1, DENIED = 2, CANCELLED = 3, UNAVAILABLE = 4,
            TOO_LARGE = 5, STORAGE = 6, APPROXIMATE = 8, GRANTED = 9, PHOTO = 10, ROUGH = 11, PRECISE = 12;
    private static final int LIMIT = 8 << 20;
    private static final int GRANTS = Intent.FLAG_GRANT_READ_URI_PERMISSION | Intent.FLAG_GRANT_WRITE_URI_PERMISSION;
    private static final String CHANNEL = "rattle";
    private final Handler ui = new Handler(Looper.getMainLooper());
    private volatile long issued;
    private boolean started, closed;
    private Request pending;
    private static int nextCode;

    private static native boolean completeDevice(long owner, long ticket, int result,
                                                  int lat, int lon, int accuracy, String name, byte[] data, int length);

    // Called by the native looper. A replacement invalidates queued work even
    // before the UI thread gets to the closure. Only that thread calls native.
    private void submitDevice(long owner, long ticket, int op, int lat, int lon, byte[] a, byte[] b) {
        issued = ticket;
        ui.post(() -> {
            if (closed || issued != ticket) return;
            if (pending != null) pending.clear();
            if (op == 0) return;
            Request request = new Request(owner, ticket, op);
            pending = request;
            try {
                request.start(lat, lon, a, b);
            } catch (SecurityException denied) {
                request.finish(DENIED);
            } catch (ActivityNotFoundException | IllegalArgumentException | IllegalStateException unavailable) {
                request.finish(UNAVAILABLE);
            } catch (IOException failed) {
                request.finish(STORAGE);
            }
        });
    }

    private SceneAccess access;

    // Duplicate the socket while the native caller still owns it. Install
    // the view on the UI looper; don't change NativeActivity's input queue.
    private void connectAccess(int fd) throws IOException {
        ParcelFileDescriptor channel = ParcelFileDescriptor.fromFd(fd);
        ui.post(() -> {
            if (closed) {
                try { channel.close(); } catch (IOException ignored) { }
                return;
            }
            access = new SceneAccess(this, channel);
            addContentView(access, new android.view.ViewGroup.LayoutParams(-1, -1));
        });
    }

    // JNI on the renderer thread: immutable input, no View or Activity state.
    private static CharSequence previewNote(String text) { return EditTools.preview(text); }

    private void enhanceEditor(android.widget.EditText field, android.widget.LinearLayout root,
                               int height, boolean rich, boolean motion) {
        EditTools.install(field, root, height, rich, motion);
    }

    private void publishAccess(int a, int b, byte[] scene) {
        ui.post(() -> {
            if (closed || access == null) return;
            if (scene == null) access.explore(a, b);
            else access.publish(a, scene);
        });
    }

    @Override public void onTrimMemory(int level) {
        super.onTrimMemory(level);
        // NativeActivity forwards onLowMemory, but Android can deliver only a
        // trim hint. Do not purge a healthy cache on every UI_HIDDEN.
        if (!closed && (level == TRIM_MEMORY_RUNNING_CRITICAL || level >= TRIM_MEMORY_BACKGROUND)) {
            super.onLowMemory();
        }
    }

    @Override protected void onDestroy() {
        closed = true;
        if (access != null) access.close();
        if (pending != null) pending.clear();
        if (documents != null) {
            documents.execute(() -> closeDocument());
            documents.shutdown();
        }
        super.onDestroy();
    }

    @Override protected void onStart() {
        super.onStart();
        started = true;
    }

    @Override protected void onStop() {
        // The system picker and permission dialog may stop their caller. Only
        // location access must end when this Activity leaves the foreground.
        started = false;
        if (pending != null && pending.op == LOCATION) pending.finish(CANCELLED);
        super.onStop();
    }

    private boolean allowed(String permission) {
        return checkSelfPermission(permission) == PackageManager.PERMISSION_GRANTED;
    }

    private final class Request implements LocationListener, Runnable {
        final long owner, ticket;
        final int op, code;
        LocationManager locations;
        HashSet<String> providers;
        boolean fine;
        Shot shot;
        CancellationSignal reading;

        Request(long owner, long ticket, int op) {
            this.owner = owner;
            this.ticket = ticket;
            this.op = op;
            code = ++nextCode & 0xffff;
        }

        boolean current() { return pending == this && issued == ticket; }
        @Override public void run() { finish(UNAVAILABLE); }

        void clear() {
            pending = null;
            ui.removeCallbacks(this);
            if (locations != null) locations.removeUpdates(this);
            if (reading != null) reading.cancel();
            if (shot != null) {
                shot.retire();
                shot.file.delete();
            }
        }

        void finish(int status) { finish(status, 0, 0, 0, null); }

        void finish(int status, int lat, int lon, int accuracy, File photo) {
            if (current()) {
                clear();
                if (completeDevice(owner, ticket, status, lat, lon, accuracy,
                                   photo == null ? null : photo.getName(), null, 0)) return;
            }
            if (photo != null) photo.delete();
        }

        void start(int lat, int lon, byte[] a, byte[] b) throws IOException {
            if (!started && op > 0 && op != NOTIFY && op != REMOVE && op != CLOSE_TEXT && op != NEXT_TEXT && op != WRITE_TEXT) { finish(CANCELLED); return; }
            if ((op == CAMERA || op == GALLERY) && importing.get()) { finish(UNAVAILABLE); return; }
            switch (op) {
                case COARSE: case FINE: case NOTIFICATIONS: permission(true); break;
                case LOCATION: locate(); break;
                case HAPTIC:
                    finish(getWindow().getDecorView().performHapticFeedback(
                            android.view.HapticFeedbackConstants.CLOCK_TICK) ? DONE : UNAVAILABLE);
                    break;
                case NOTIFY:
                    finish(postNotification(new String(a, StandardCharsets.UTF_8), new String(b, StandardCharsets.UTF_8)));
                    break;
                case MAP:
                    String point = String.format(Locale.ROOT, "%.6f,%.6f", lat / 1e6, lon / 1e6);
                    startActivity(new Intent(Intent.ACTION_VIEW, Uri.parse("geo:" + point + "?q=" + point)));
                    finish(DONE);
                    break;
                case CAMERA:
                    shot = new Shot(DeviceActivity.this);
                    Capture.active = shot;
                    Intent camera = new Intent(MediaStore.ACTION_IMAGE_CAPTURE).putExtra(MediaStore.EXTRA_OUTPUT, shot.uri);
                    camera.setClipData(ClipData.newRawUri("photo", shot.uri));
                    startActivityForResult(camera.addFlags(GRANTS), code);
                    break;
                case OPEN_TEXT:
                    startActivityForResult(new Intent(Intent.ACTION_OPEN_DOCUMENT).setType("*/*")
                            .addCategory(Intent.CATEGORY_OPENABLE), code);
                    break;
                case CREATE_TEXT:
                    startActivityForResult(new Intent(Intent.ACTION_CREATE_DOCUMENT).setType("text/plain")
                            .putExtra(Intent.EXTRA_TITLE, "records.txt").addCategory(Intent.CATEGORY_OPENABLE), code);
                    break;
                case NEXT_TEXT: case WRITE_TEXT: case CLOSE_TEXT: document(this, null, a); break;
                case GALLERY:
                    startActivityForResult(new Intent(Intent.ACTION_OPEN_DOCUMENT).setType("image/*")
                            .addCategory(Intent.CATEGORY_OPENABLE), code);
                    break;
                case REMOVE:
                    File file = new File(new File(getFilesDir(), "photos"), new String(a, StandardCharsets.US_ASCII));
                    finish(file.delete() ? DONE : STORAGE);
                    break;
                default: finish(-op); // rejected by the native capability or framing check
            }
        }

        void permission(boolean ask) {
            String coarse = Manifest.permission.ACCESS_COARSE_LOCATION;
            String precise = Manifest.permission.ACCESS_FINE_LOCATION;
            String notifications = Manifest.permission.POST_NOTIFICATIONS;
            if (op == NOTIFICATIONS) {
                if (ask && Build.VERSION.SDK_INT >= 33 && !allowed(notifications))
                    requestPermissions(new String[] { notifications }, code);
                else finish(notificationsEnabled() ? GRANTED : DENIED);
            } else if (allowed(precise)) finish(GRANTED);
            else if (ask && op == FINE) requestPermissions(new String[] { coarse, precise }, code);
            else if (allowed(coarse)) finish(APPROXIMATE);
            else if (ask) requestPermissions(new String[] { coarse }, code);
            else finish(DENIED);
        }

        void locate() {
            fine = allowed(Manifest.permission.ACCESS_FINE_LOCATION);
            if (!fine && !allowed(Manifest.permission.ACCESS_COARSE_LOCATION)) { finish(DENIED); return; }
            locations = getSystemService(LocationManager.class);
            if (locations == null) { finish(UNAVAILABLE); return; }
            providers = new HashSet<>();
            for (String provider : locations.getProviders(true)) {
                if (LocationManager.PASSIVE_PROVIDER.equals(provider) ||
                        (!fine && Build.VERSION.SDK_INT < 31 && LocationManager.GPS_PROVIDER.equals(provider))) continue;
                Location fix = locations.getLastKnownLocation(provider);
                if (fix != null) onLocationChanged(fix);
                if (!current()) return;
                locations.requestLocationUpdates(provider, 0, 0, this, ui.getLooper());
                providers.add(provider);
            }
            if (!providers.isEmpty()) ui.postDelayed(this, 15000);
            else finish(UNAVAILABLE);
        }

        private boolean recent(Location fix) {
            long age = SystemClock.elapsedRealtimeNanos() - fix.getElapsedRealtimeNanos();
            return age >= 0 && age <= 60000000000L && fix.hasAccuracy() && fix.getAccuracy() >= 0 &&
                   Math.abs(fix.getLatitude()) <= 90 && Math.abs(fix.getLongitude()) <= 180;
        }

        @Override public void onLocationChanged(Location fix) {
            if (!current() || !recent(fix)) return;
            if (!allowed(fine ? Manifest.permission.ACCESS_FINE_LOCATION : Manifest.permission.ACCESS_COARSE_LOCATION)) {
                finish(DENIED);
                return;
            }
            finish(fine ? PRECISE : ROUGH, (int)Math.round(fix.getLatitude() * 1e6),
                   (int)Math.round(fix.getLongitude() * 1e6), (int)Math.ceil(fix.getAccuracy()), null);
        }

        @Override public void onProviderEnabled(String name) {
            if (current()) providers.add(name);
        }
        @Override public void onProviderDisabled(String name) {
            if (current() && providers.remove(name) && providers.isEmpty()) finish(UNAVAILABLE);
        }
        // Required on API 26–29, where a provider may report this separately.
        @Override public void onStatusChanged(String name, int status, Bundle extras) {
            if (status == LocationProvider.OUT_OF_SERVICE) onProviderDisabled(name);
            else if (status == LocationProvider.AVAILABLE) onProviderEnabled(name);
        }
    }

    @Override public void onRequestPermissionsResult(int code, String[] permissions, int[] results) {
        Request r = pending;
        if (r == null || !r.current() || code != r.code) return;
        if (results.length == 0) r.finish(CANCELLED);
        else r.permission(false); // Check effective access, including an approximate grant.
    }

    private boolean notificationsEnabled() {
        NotificationManager manager = getSystemService(NotificationManager.class);
        if (manager == null || !manager.areNotificationsEnabled() ||
                (Build.VERSION.SDK_INT >= 33 && !allowed(Manifest.permission.POST_NOTIFICATIONS))) return false;
        NotificationChannel channel = manager.getNotificationChannel(CHANNEL);
        return channel == null || channel.getImportance() != NotificationManager.IMPORTANCE_NONE;
    }

    private int postNotification(String title, String body) {
        if (!notificationsEnabled()) return DENIED;
        NotificationManager manager = getSystemService(NotificationManager.class);
        manager.createNotificationChannel(new NotificationChannel(CHANNEL,
                getApplicationInfo().loadLabel(getPackageManager()), NotificationManager.IMPORTANCE_DEFAULT));
        PendingIntent open = PendingIntent.getActivity(this, 0, new Intent(this, DeviceActivity.class),
                                                      PendingIntent.FLAG_IMMUTABLE);
        manager.notify(1, new Notification.Builder(this, CHANNEL).setSmallIcon(android.R.drawable.ic_dialog_info)
                .setContentTitle(title).setContentText(body).setContentIntent(open).setAutoCancel(true).build());
        return DONE;
    }

    // Only one URI is live. No directory mapping, file:// URI, shared storage
    // permission or path supplied by a caller. Cap even an open camera writer.
    private static final class Shot {
        final File file;
        final Uri uri;
        final Context context;
        volatile boolean overflow;

        Shot(Context context) throws IOException {
            this.context = context.getApplicationContext();
            // One pending slot also bounds abandoned data after process death.
            // Unlink rather than truncating an inode a previous camera may hold.
            file = new File(context.getCacheDir(), "rattle-camera.tmp");
            if ((file.exists() && !file.delete()) || !file.createNewFile()) throw new IOException("Camera storage");
            uri = new Uri.Builder().scheme("content").authority(context.getPackageName() + ".rattle.capture")
                    .appendPath(UUID.randomUUID() + ".jpg").build();
        }

        synchronized void retire() {
            if (Capture.active == this) Capture.active = null;
            context.revokeUriPermission(uri, GRANTS);
        }
    }

    public static final class Capture extends ContentProvider {
        static volatile Shot active;
        private Handler io;
        private int handles;

        @Override public boolean onCreate() { return true; }
        @Override public String getType(Uri uri) { return "image/jpeg"; }
        @Override public Cursor query(Uri uri, String[] cols, String where, String[] args, String order) {
            Shot shot = active;
            if (shot == null || !shot.uri.equals(uri)) return null;
            if (cols == null) cols = new String[] { OpenableColumns.DISPLAY_NAME, OpenableColumns.SIZE };
            MatrixCursor cursor = new MatrixCursor(cols, 1);
            MatrixCursor.RowBuilder row = cursor.newRow();
            for (String col : cols) {
                if (OpenableColumns.DISPLAY_NAME.equals(col)) row.add(uri.getLastPathSegment());
                else if (OpenableColumns.SIZE.equals(col)) row.add(shot.file.length());
                else row.add(null);
            }
            return cursor;
        }
        @Override public Uri insert(Uri uri, ContentValues values) { throw new UnsupportedOperationException(); }
        @Override public int delete(Uri uri, String where, String[] args) { throw new UnsupportedOperationException(); }
        @Override public int update(Uri uri, ContentValues v, String where, String[] args) { throw new UnsupportedOperationException(); }

        private synchronized Handler acquire() {
            if (handles++ == 0) {
                HandlerThread thread = new HandlerThread("Rattle camera");
                thread.start();
                io = new Handler(thread.getLooper());
            }
            return io;
        }

        private synchronized void release() {
            if (--handles == 0) {
                io.getLooper().quitSafely();
                io = null;
            }
        }

        @Override public ParcelFileDescriptor openFile(Uri uri, String mode) throws FileNotFoundException {
            Shot shot = active;
            if (shot == null || !shot.uri.equals(uri)) throw new FileNotFoundException();
            int access = ParcelFileDescriptor.parseMode(mode);
            // Linux pwrite on an O_APPEND descriptor ignores its supplied
            // offset. Never let that bypass the camera file's size limit.
            if ((access & ParcelFileDescriptor.MODE_APPEND) != 0) throw new FileNotFoundException();
            ParcelFileDescriptor fd;
            synchronized (shot) {
                if (shot != active) throw new FileNotFoundException();
                fd = ParcelFileDescriptor.open(shot.file, access & ~ParcelFileDescriptor.MODE_CREATE);
            }
            ProxyFileDescriptorCallback proxy = new ProxyFileDescriptorCallback() {
                @Override public long onGetSize() { return fd.getStatSize(); }
                @Override public int onRead(long at, int n, byte[] data) throws ErrnoException {
                    if (active != shot) throw new ErrnoException("read", OsConstants.EBADF);
                    try { return android.system.Os.pread(fd.getFileDescriptor(), data, 0, n, at); }
                    catch (IOException e) { throw new ErrnoException("read", OsConstants.EIO); }
                }
                @Override public int onWrite(long at, int n, byte[] data) throws ErrnoException {
                    if (active != shot) throw new ErrnoException("write", OsConstants.EBADF);
                    if (at < 0 || at > LIMIT - n) {
                        shot.overflow = true;
                        throw new ErrnoException("write", OsConstants.EFBIG);
                    }
                    try { return android.system.Os.pwrite(fd.getFileDescriptor(), data, 0, n, at); }
                    catch (IOException e) { throw new ErrnoException("write", OsConstants.EIO); }
                }
                @Override public void onFsync() throws ErrnoException { android.system.Os.fsync(fd.getFileDescriptor()); }
                @Override public void onRelease() {
                    try { fd.close(); } catch (IOException ignored) { }
                    release();
                }
            };
            Handler handler = acquire();
            try {
                return shot.context.getSystemService(StorageManager.class).openProxyFileDescriptor(
                        access & ParcelFileDescriptor.MODE_READ_WRITE, proxy, handler);
            } catch (IOException | IllegalArgumentException | SecurityException failure) {
                proxy.onRelease();
                throw new FileNotFoundException(failure.getMessage());
            }
        }
    }

    // Stream handles belong exclusively to one background thread. No provider
    // I/O (including a final flush) runs on the renderer or Android UI thread.
    private java.util.concurrent.ExecutorService documents;
    private BufferedInputStream input;
    private BufferedOutputStream output;

    private int closeDocument() {
        try {
            if (input != null) input.close();
            if (output != null) output.close();
            return DONE;
        } catch (IOException | RuntimeException failed) { return STORAGE; }
        finally { input = null; output = null; }
    }

    private void document(Request r, Uri uri, byte[] part) {
        if (documents == null) documents = java.util.concurrent.Executors.newSingleThreadExecutor();
        documents.execute(() -> {
            int status = DONE, used = 0;
            byte[] data = null;
            try {
                if (uri != null && closeDocument() != DONE) throw new IOException();
                if (r.op == CREATE_TEXT) {
                    java.io.OutputStream dest = getContentResolver().openOutputStream(uri, "wt");
                    if (dest == null) throw new IOException();
                    output = new BufferedOutputStream(dest);
                } else if (r.op == WRITE_TEXT) {
                    if (output == null) throw new IOException();
                    output.write(part);
                } else if (r.op == CLOSE_TEXT) status = closeDocument();
                else {
                    if (r.op == OPEN_TEXT) {
                        InputStream src = getContentResolver().openInputStream(uri);
                        if (src == null) throw new IOException();
                        input = new BufferedInputStream(src);
                    }
                    if (input == null) throw new IOException();
                    data = new byte[16384];
                    int lines = 0;
                    while (lines < 64) {
                        int b = input.read();
                        if (b < 0) break;
                        if (used == data.length) { status = TOO_LARGE; break; }
                        data[used++] = (byte)b;
                        if (b == '\n') lines++;
                    }
                    if (status == DONE && used == 0) status = closeDocument();
                }
            } catch (IOException | RuntimeException failure) { status = STORAGE; }
            if (status != DONE) closeDocument();
            int result = status, length = used;
            byte[] chunk = data;
            ui.post(() -> {
                if (!r.current()) return;
                if (result != DONE || chunk == null) { r.finish(result); return; }
                r.clear();
                completeDevice(r.owner, r.ticket, 13, 0, 0, 0, null, chunk, length);
            });
        });
    }

    @Override protected void onActivityResult(int code, int result, Intent intent) {
        Request r = pending;
        if (r == null || !r.current() || code != r.code) return;
        if (r.op == OPEN_TEXT || r.op == CREATE_TEXT) {
            if (result != RESULT_OK) { r.finish(CANCELLED); return; }
            Uri uri = intent == null ? null : intent.getData();
            if (uri == null || !"content".equals(uri.getScheme()) ||
                    (getPackageName() + ".rattle.capture").equals(uri.getAuthority())) { r.finish(INVALID); return; }
            document(r, uri, null);
            return;
        }
        if (r.op != CAMERA && r.op != GALLERY) return;
        if (r.shot != null && r.shot.overflow) { r.finish(TOO_LARGE); return; }
        if (result != RESULT_OK) { r.finish(CANCELLED); return; }
        Uri uri = intent == null ? null : intent.getData();
        if (r.op == GALLERY && (uri == null || !"content".equals(uri.getScheme()) ||
                (getPackageName() + ".rattle.capture").equals(uri.getAuthority()))) { r.finish(INVALID); return; }
        if (!importing.compareAndSet(false, true)) { r.finish(UNAVAILABLE); return; }
        File source;
        if (r.shot != null) {
            r.shot.retire();
            source = r.shot.file;
            r.shot = null; // The importer now owns the temporary file.
            uri = null;
        } else source = new File(getCacheDir(), "rattle-picker.tmp");
        r.reading = new CancellationSignal();
        ui.postDelayed(r, 30000);
        importPhoto(getApplicationContext(), new WeakReference<>(r), ui, r.reading, source, uri);
    }

    // A slow or abandoned content provider cannot block either looper, pin
    // an Activity, queue unbounded jobs or publish a stale image to the model.
    private static final AtomicBoolean importing = new AtomicBoolean();
    private static void importPhoto(Context app, WeakReference<Request> target, Handler ui,
                                    CancellationSignal signal, File source, Uri uri) {
        new Thread(() -> {
            File dir = new File(app.getFilesDir(), "photos");
            File dest = new File(dir, "device-" + UUID.randomUUID().toString().replace("-", "") + ".jpg");
            int result;
            try {
                result = uri == null ? DONE : copy(app, uri, source, signal);
                signal.throwIfCanceled();
                if (result == DONE) result = savePhoto(source, dir, dest, signal);
            } catch (OperationCanceledException cancelled) { result = CANCELLED; }
            catch (SecurityException denied) { result = DENIED; }
            catch (IllegalArgumentException invalid) { result = INVALID; }
            catch (IOException failed) { result = STORAGE; }
            finally {
                source.delete();
                importing.set(false);
            }
            int status = result;
            ui.post(() -> {
                Request request = target.get();
                if (request != null) request.finish(status, 0, 0, 0, status == PHOTO ? dest : null);
                else if (status == PHOTO) dest.delete();
            });
        }, "Rattle photo").start();
    }

    private static int copy(Context app, Uri uri, File source, CancellationSignal signal) throws IOException {
        try (AssetFileDescriptor data = app.getContentResolver().openAssetFileDescriptor(uri, "r", signal)) {
            if (data == null) return UNAVAILABLE;
            long size = data.getLength();
            if (size > LIMIT) return TOO_LARGE;
            try (InputStream input = data.createInputStream(); FileOutputStream out = new FileOutputStream(source)) {
                signal.setOnCancelListener(() -> {
                    try { input.close(); } catch (IOException ignored) { }
                });
                byte[] chunk = new byte[16384];
                int remaining = LIMIT;
                for (int n; (n = input.read(chunk)) != -1;) {
                    signal.throwIfCanceled();
                    if (n > remaining) return TOO_LARGE;
                    out.write(chunk, 0, n);
                    remaining -= n;
                }
                if (size >= 0 && LIMIT - remaining != size) return INVALID;
            } finally {
                signal.setOnCancelListener(null);
            }
        }
        return DONE;
    }

    // Re-encode pixel data rather than preserving arbitrary metadata (including
    // EXIF coordinates). Reject corrupt/oversized images before publishing.
    private static int savePhoto(File source, File dir, File dest, CancellationSignal signal) throws IOException {
        if (source.length() > LIMIT) return TOO_LARGE;
        BitmapFactory.Options opts = new BitmapFactory.Options();
        opts.inJustDecodeBounds = true;
        BitmapFactory.decodeFile(source.getPath(), opts);
        int side = Math.max(opts.outWidth, opts.outHeight);
        if (opts.outWidth <= 0 || opts.outHeight <= 0) return INVALID;
        if (side > 16384) return TOO_LARGE;
        opts.inJustDecodeBounds = false;
        opts.inSampleSize = 1;
        while (side > 1024 * opts.inSampleSize) opts.inSampleSize *= 2;
        Bitmap bitmap = BitmapFactory.decodeFile(source.getPath(), opts);
        if (bitmap == null) return INVALID;
        if ("image/jpeg".equals(opts.outMimeType)) {
            int orientation = new ExifInterface(source.getPath()).getAttributeInt(ExifInterface.TAG_ORIENTATION, 1);
            if (orientation >= 2 && orientation <= 8) {
                Matrix matrix = new Matrix();
                matrix.setRotate(new int[] {0, 0, 0, 180, 180, 90, 90, 270, 270}[orientation]);
                if (orientation == 2 || orientation == 4 || orientation == 5 || orientation == 7) matrix.postScale(-1, 1);
                Bitmap original = bitmap;
                bitmap = Bitmap.createBitmap(original, 0, 0, original.getWidth(), original.getHeight(), matrix, false);
                if (bitmap != original) original.recycle();
            }
        }
        if (!dir.isDirectory() && !dir.mkdir()) return STORAGE;
        File tmp = new File(dir, ".incoming");
        try {
            signal.throwIfCanceled();
            try (FileOutputStream out = new FileOutputStream(tmp)) {
                if (!bitmap.compress(Bitmap.CompressFormat.JPEG, 90, out)) return STORAGE;
                out.getFD().sync();
            }
            File[] files = dir.listFiles();
            if (files == null) return STORAGE;
            if (tmp.length() > LIMIT || files.length > 512) return TOO_LARGE;
            long bytes = 0;
            for (File file : files) bytes += file.length();
            if (bytes > (128 << 20)) return TOO_LARGE;
            signal.throwIfCanceled();
            return tmp.renameTo(dest) ? PHOTO : STORAGE;
        } finally {
            tmp.delete();
            bitmap.recycle();
        }
    }
}
