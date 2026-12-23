// SPDX-License-Identifier: Apache-2.0
// Host-only. No socket, application DEX or release keys. EOF ends the build session.
import com.android.apksig.ApkSigner;
import com.android.apksig.ApkVerifier;
import com.android.apksig.KeyConfig;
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
            var output = dir.resolve("signed.apk").toFile();
            // Debug has one local key, no signing lineage and minSdk >= 26.
            // V2 covers every supported device; do not sign the same APK twice.
            new ApkSigner.Builder(List.of(signer)).setV1SigningEnabled(false).setV3SigningEnabled(false)
                .setInputApk(dir.resolve("unsigned.apk").toFile())
                .setAlignmentPreserved(false).setLibraryPageAlignmentBytes(16384)
                .setOutputApk(output).setV4SigningEnabled(false).build().sign();
            var result = new ApkVerifier.Builder(output).build().verify();
            if (!result.isVerified()) throw new IllegalStateException(result.getErrors().toString());
            System.out.println("verified");
        }
    }
}
