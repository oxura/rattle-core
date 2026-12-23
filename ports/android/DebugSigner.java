// SPDX-License-Identifier: Apache-2.0
// Host-only. No socket, application DEX or release keys. EOF ends the build session.
import com.android.apksig.ApkSigner;
import com.android.apksig.ApkVerifier;
import com.android.apksig.KeyConfig;
import com.android.apksig.util.DataSources;
import com.android.apksig.util.DataSinks;
import java.nio.ByteBuffer;
import java.io.BufferedReader;
import java.io.ByteArrayInputStream;
import java.io.InputStreamReader;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.security.KeyStore;
import java.security.PrivateKey;
import java.security.cert.X509Certificate;
import java.util.Arrays;
import java.util.Base64;
import java.util.List;

class DebugSigner {
    private static ApkSigner.SignerConfig load(byte[] bytes) throws Exception {
        var store = KeyStore.getInstance("PKCS12");
        var password = "android".toCharArray();
        store.load(new ByteArrayInputStream(bytes), password);
        var key = new KeyConfig.Jca((PrivateKey) store.getKey("debug", password));
        return new ApkSigner.SignerConfig.Builder("debug", key,
            List.of((X509Certificate) store.getCertificate("debug"))).build();
    }

    public static void main(String[] args) throws Exception {
        var requests = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.US_ASCII));
        var key = Path.of(args[0]);
        byte[] bytes = Files.exists(key) ? Files.readAllBytes(key) : null;
        var signer = bytes == null ? null : load(bytes);
        for (String line; (line = requests.readLine()) != null;) {
            var dir = Path.of(new String(Base64.getDecoder().decode(line), StandardCharsets.UTF_8));
            var current = Files.readAllBytes(key);
            if (!Arrays.equals(bytes, current)) {
                signer = load(current);
                bytes = current;
            }
            var input = dir.resolve("unsigned.apk");
            var output = dir.resolve("signed.apk");
            // Debug has one local key, no signing lineage and minSdk >= 26.
            // V2 covers every supported device; do not sign the same APK twice.
            var builder = new ApkSigner.Builder(List.of(signer))
                .setV1SigningEnabled(false).setV3SigningEnabled(false).setV4SigningEnabled(false)
                .setAlignmentPreserved(false).setLibraryPageAlignmentBytes(16384);
            // Avoid per-entry file mappings for small debug archives. Keep
            // asset-heavy projects on apksig's bounded file-backed path.
            ApkVerifier.Result result;
            if (Files.size(input) <= 4 << 20) {
                var data = Files.readAllBytes(input);
                var sink = DataSinks.newInMemoryDataSink(data.length + 65536);
                builder.setInputApk(DataSources.asDataSource(ByteBuffer.wrap(data))).setOutputApk(sink).build().sign();
                result = new ApkVerifier.Builder(sink).build().verify();
                if (result.isVerified()) {
                    try (var file = Files.newOutputStream(output)) {
                        sink.feed(0, sink.size(), DataSinks.asDataSink(file));
                    }
                }
            } else {
                builder.setInputApk(input.toFile()).setOutputApk(output.toFile()).build().sign();
                result = new ApkVerifier.Builder(output.toFile()).build().verify();
            }
            if (!result.isVerified()) throw new IllegalStateException(result.getErrors().toString());
            System.out.println("verified");
        }
    }
}
