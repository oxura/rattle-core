# Android benchmarks

[Recorded samples](rc.5.json) · [Measured source revision](https://github.com/oxura/rattle-core/tree/ab57bf97a787bf64542f0bf97842f372ceb0772f) · [More workloads](../../../docs/platforms.md#compare-android-runtimes)

These runs answer three different questions: how long a developer waits for a rebuilt APK, how steadily an app presents frames, and where time goes inside the incremental compiler. Don't add the numbers together or use them as general language speed ratios.

Commands below start at the repository root on Linux. The recorded host was a Core i7-11700 (8 cores, 16 threads) running Fedora x86-64 with a Radeon RX 6600. The reference projects use [AGP, Kotlin 2.1.0 and Compose Material 1.7.6](build.gradle). Use JDK 17, Gradle 8.11, Android platforms 35 and 36, Build Tools 36.0.0 and a local filesystem supporting file notifications. Gradle and Kotlin are only needed to build the comparison apps.

For a matched SQLite, chart and 30,000-purchase list workload, see [Forma](../../../docs/platforms.md#forma). It supports dedicated ARM64 devices without root and keeps new measurements separate from the historical samples above.

## ARM64 code generation

After [building the direct compiler](../../../docs/platforms.md#experimental-arm64-builds) and the [Android LLVM translator](../../../docs/platforms.md#optional-android-llvm-experiment), install the Rust `aarch64-linux-android` target, NDK 28.2.13676358 and a `qemu-aarch64-static` that supports `-one-insn-per-tb`. Run:

```sh
python3 -B ports/arm64/test_loops.py
python3 -ISB ports/arm64/compare.py
```

[Compare](../../arm64/compare.py) builds one kernel per static executable. Input, return values and every output byte, including the guards, are checked against a scalar oracle at 160 lengths and varying alignments. Rust and Rattle share the loop bodies; the C version implements the same operations. Rust and NDK Clang use `-O2` or equivalent. The direct path uses the checked Release MIR rewrites; the optional LLVM path translates the original MIR.

`instructions_1024` counts guest instructions for a separate 1,024-byte call, not host instructions, cycles or wall time. The address filter includes the entry wrapper and kernel but excludes the test driver. `text_bytes` measures the linked `.text` section. The [loop tests](../../arm64/test_loops.py) separately exercise protected page boundaries, overflow, aliases and fallback. A lower count does not guarantee lower latency on a phone.

## Idle and active rendering

For the [Forma protocol](../../../docs/platforms.md#forma), add `--idle 5` to count new presentations and process CPU time before the first gesture. CPU readings have the granularity of the device's process clock. Zero observed ticks is not proof of zero power consumption.

On an emulator, `--host-gpu /sys/class/drm/cardN/device` samples a Linux GPU. When available, the runner integrates successive `power1_average` readings over `host_sample_s` and reports `temp1_input` start, peak and end temperatures. Check the driver's sensor labels. These are shared host readings, including other processes and any gaps between windows. They are **not** app energy, battery drain or phone temperature. For device-wide rail measurements use [a phone with ODPM](../../../docs/platforms.md#measure-device-energy).

## Edit to signed APK

[Level](level.rt) has a slider, percentage label and Reset action. Compare [Java Views](javaViews/), [Kotlin Views](views/) and [Kotlin Compose](compose/). [The runner](builds.py) works on temporary copies. It changes the visible string `Reset` to `Reset N`, starts the clock immediately before writing the file and stops when the builder reports that it is watching again. It rejects unchanged DEX/native payloads and calls `apksigner verify` outside the timed interval. The initial build and first edit are excluded.

| Median of five edits, ms | Rattle | Java Views | Kotlin Views | Kotlin Compose |
| --- | ---: | ---: | ---: | ---: |
| Kotlin in-process, first pass | 19.5 | 292.2 | 2,757.5 | 3,322.0 |
| Kotlin daemon, second pass | 18.8 | 196.1 | 567.0 | 710.8 |

The README uses the entire **second pass**, including the faster Gradle results. Its median time ratios are 196.1 / 18.8 = 10.4, 567.0 / 18.8 = 30.2 and 710.8 / 18.8 = 37.8. Java and Rattle also varied between passes: these are not isolated measurements of Kotlin daemon overhead. Each pass ran in table order. Rattle used the installed rc.5 kit's resident ARM64 builder with its prebuilt Android host. Gradle used offline continuous builds, the daemon, configuration cache, file watching and a zero quiet period. [Gradle limits](gradle.properties) include two workers and three active processors in the Gradle JVM. These are build-system comparisons, not equivalent compiler workloads, clean builds, hot reloads or device launch times.

```sh
# Install the rc.5 Android SDK first. Populate the Gradle cache once.
bench=ports/android/bench
gradle -p "$bench" :javaViews:assembleDebug :views:assembleDebug :compose:assembleDebug
mkdir -p build
export TMPDIR="$(mktemp -d "$PWD/build/measure.XXXXXXXX")"
kit=$(command -v rattle)
python3 "$bench/builds.py" --rattle "$kit" --watch --runs 5
printf '%s\n' '#!/bin/sh' 'exec gradle -Pkotlin.compiler.execution.strategy=daemon "$@"' > "$TMPDIR/gradle-daemon"
chmod +x "$TMPDIR/gradle-daemon"
python3 "$bench/builds.py" --rattle "$kit" --watch --runs 5 --gradle "$TMPDIR/gradle-daemon"
```

The recorded temporary directory was on Btrfs. Omitting `--rattle` selects the source checkout, not the packaged runtime. Omit `--watch` for independent CLI invocations. Use `--release` separately for optimized builds. Keep the APK type, edited source and machine fixed across comparisons.

## Atlas on Android

[Atlas in Rattle](../../../examples/atlas/) and [Atlas in Compose](atlasCompose/) use the same six illustrations, destination list, trip editor, local journal and forecast fixture. They do not share renderers, text input or database schemas. Both are signed release builds. The Rattle build uses the Linux LLVM path targeting **x86-64** and GLES, not ARM translation. The Compose build uses R8.

The recorded environment was a disposable, rooted Android API 30 x86-64 emulator with KVM, two virtual CPUs, 2 GiB guest RAM, host graphics, 750 × 1500 pixels at 320 dpi, 120 Hz, light mode, default text size and software keyboard. Do **not** use a personal device: the runner clears test app storage and reads databases. First [build the Linux translator](../../../docs/platforms.md#optional-android-llvm-experiment). Set `ANDROID_SERIAL` to the emulator serial.

```sh
bench=ports/android/bench
gradle -p "$bench" :atlasCompose:assembleRelease
run=$(mktemp -d)
platform="$ANDROID_HOME/platforms/android-35/android.jar"
javac --release 11 -cp "$platform" -d "$run" "$bench/Pulse.java"
"$ANDROID_HOME/build-tools/36.0.0/d8" --min-api 26 --lib "$platform" --output "$run/pulse.jar" "$run/Pulse.class"
python3 -B "$bench/atlas.py" "$run/apps" --abi x86_64
adb -s "$ANDROID_SERIAL" root
adb -s "$ANDROID_SERIAL" wait-for-device
adb -s "$ANDROID_SERIAL" push "$run/pulse.jar" /data/local/tmp/pulse.jar
python3 -B "$bench/atlas_run.py" "$ANDROID_SERIAL" "$run/apps" --runs 2 --scroll-seconds 31
```

For the optional Linux GPU counters, append `--host-gpu /sys/class/drm/card1/device` with the correct DRM card for your host. The [staging script](atlas.py) alters temporary copies only. The [runner](atlas_run.py) alternates order, scrolls through the list, opens Lake Bled, refreshes against loopback HTTP over `adb reverse`, saves a trip and checks SQLite after force-stop. It does not benchmark Internet latency.

| Run order | Presented FPS | P95 / P99 interval, ms | Gaps > 1.5 periods | CPU, one core | Saved PSS, KiB | Host GPU busy |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Rattle 1 | 119.93 | 8.56 / 8.69 | 0 | 6.84% | 25,289 | 4.41% |
| Compose 1 | 101.87 | 16.77 / 16.95 | 550 | 12.83% | 35,933 | 3.17% |
| Compose 2 | 103.46 | 16.80 / 16.94 | 502 | 12.16% | 38,107 | 3.08% |
| Rattle 2 | 119.94 | 8.52 / 8.63 | 0 | 6.81% | 25,469 | 4.88% |

Each run injected 3,720 moves. FPS and intervals come from SurfaceFlinger presentation timestamps, not the input rate. A gap longer than 12.5 ms is not proof of a missed rendering deadline. PSS is a memory snapshot after saving, not a peak. GPU counters include all host processes, not just the app, and say nothing conclusive about phone battery life.

Two runs cannot establish a stable distribution. An earlier exploratory pair reached 119.95 FPS for Rattle and 117.17 FPS for Compose; it is included separately in the [data](rc.5.json). Use the [hardware procedure](../../../docs/platforms.md#compare-android-runtimes) and repeat on your target phone before making device claims.

## Incremental compiler

A separate host-only measurement used the [Pulse](../../../examples/pulse.rt) model. The edit changes the text `Log full` to a new same-length label (`Full #00` through `Full #11`). No device, ADB transfer, APK packaging or signing is timed. Each cell is the median of six session medians, with two initial edits excluded and ten measured in each session. The [data](rc.5.json) includes session medians, not individual compilation times.

| Model rebuild, ms | [rc.4](https://github.com/oxura/rattle-core/tree/430458343) | rc.5 |
| --- | ---: | ---: |
| Frontend request | 3.211 | 1.363 |
| ARM64 generation request | 0.764 | 0.685 |
| Source snapshot to linked update | 5.106 | 3.176 |

Frontend time fell **58%** for this edit. The total includes linking and bookkeeping. An exact undo can hit an object cache and is **not** included in the fresh-edit numbers. To repeat the same workload, build each [kit](../../../docs/installation.md#move-the-android-sdk-to-another-machine) at its revision and extract to separate locations. Set `KIT4` and `KIT5` to the respective extracted directories containing `rattle`. From the rc.5 repository root:

```sh
for kit in "$KIT4" "$KIT5" "$KIT5" "$KIT4" "$KIT4" "$KIT5" "$KIT5" "$KIT4" "$KIT4" "$KIT5" "$KIT5" "$KIT4"; do
  python3 -ISB - "$kit" <<'PY'
import statistics, sys, tempfile, time
from pathlib import Path
sys.path.insert(0, str(Path(sys.argv[1]).resolve() / 'ports/android'))
import apk, watch

class Timed(watch.Compiler):
    def request(self, command):
        start = time.monotonic_ns()
        super().request(command)
        elapsed[command] = (time.monotonic_ns() - start) / 1e6

source = Path('examples/pulse.rt').read_text()
assert source.count('"Log full"') == 1
with tempfile.TemporaryDirectory() as folder:
    project, work = Path(folder) / 'app', Path(folder) / 'obj'
    project.mkdir()
    work.mkdir()
    session, hot = Timed(), watch.Hot()
    hot.device = True  # Select the update link path. No ADB connection or transfer.
    samples = []
    try:
        for i in range(12):
            (project / 'main.rt').write_text(source.replace('"Log full"', f'"Full #{i:02}"'))
            elapsed = {}
            start = time.monotonic_ns()
            tree = session.sources.capture(project)
            apk.native(work, tree, None, True, activity=True, split=True, cache=True,
                       session=session, app_tree=True, portable=True, hot=hot)
            total = (time.monotonic_ns() - start) / 1e6
            if i >= 2:
                samples.append((elapsed[b'F'], elapsed[b'H'], total))
        print(sys.argv[1], *map(statistics.median, zip(*samples)))
    finally:
        session.close()
PY
done
```
