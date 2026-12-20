// SPDX-License-Identifier: Apache-2.0
package org.oxura.rattle;

import android.os.Handler;
import android.os.Looper;
import android.system.ErrnoException;
import android.system.Os;
import java.io.*;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.zip.CRC32;

/** One queue per application process, including across Activity recreation. */
final class LocalStore {
    private static final ExecutorService IO = Executors.newSingleThreadExecutor();
    private final Handler main = new Handler(Looper.getMainLooper());
    private final File file;

    LocalStore(File directory) { file = new File(directory, "rattle.data"); }

    interface Result { void complete(byte[] data, IOException failure); }

    private static int checksum(byte[] bytes) {
        CRC32 crc = new CRC32();
        crc.update(bytes);
        return (int)crc.getValue();
    }

    void load(Result result) {
        IO.execute(() -> {
            try {
                if (!file.exists()) {
                    main.post(() -> result.complete(null, null));
                    return;
                }
                try (DataInputStream in = new DataInputStream(new FileInputStream(file))) {
                    int size = in.readInt(), crc = in.readInt();
                    if (size < 4 || size > RattleActivity.CAPACITY) throw new IOException("Invalid snapshot size");
                    byte[] bytes = new byte[size];
                    in.readFully(bytes);
                    if (in.read() != -1 || checksum(bytes) != crc) throw new IOException("Invalid snapshot checksum");
                    main.post(() -> result.complete(bytes, null));
                }
            } catch (IOException error) {
                main.post(() -> result.complete(null, error));
            }
        });
    }

    void save(byte[] bytes, Result result) {
        IO.execute(() -> {
            File tmp = new File(file.getParentFile(), "rattle.pending");
            try {
                try (FileOutputStream stream = new FileOutputStream(tmp);
                     DataOutputStream out = new DataOutputStream(stream)) {
                    out.writeInt(bytes.length);
                    out.writeInt(checksum(bytes));
                    out.write(bytes);
                    stream.getFD().sync();
                }
                Os.rename(tmp.getPath(), file.getPath());
                main.post(() -> result.complete(null, null));
            } catch (IOException | ErrnoException error) {
                tmp.delete();
                main.post(() -> result.complete(null, new IOException("Cannot save state", error)));
            }
        });
    }
}
