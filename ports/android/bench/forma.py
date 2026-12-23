# SPDX-License-Identifier: Apache-2.0
"""Stage matched, signed Forma releases, or run them on a dedicated non-root device."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import time
from contextlib import ExitStack
from zipfile import ZipFile

from atlas import BENCH, ROOT, replace
from atlas_run import HostGPU, process_time
import measure

APPS = {'rattle': 'org.oxura.bench.formart/org.oxura.rattle.DeviceActivity',
        'compose': 'org.oxura.bench.forma/org.oxura.bench.Forma'}


def instrument(app, module):
    # Only the private benchmark copies import clocks. Measure the CPU time
    # spent summing each of the two chunks, not scheduling, UI or storage.
    main = app / 'main.rt'
    replace(main, '    partial: [u32; 7],', '    partial: [u32; 7],\n    cpu: u32,')
    replace(main, 'pending: Batch::new(), partial:', 'pending: Batch::new(), cpu: 0, partial:')
    replace(main, 'self.partial = [0; 7];', 'self.partial = [0; 7]; self.cpu = 0;')
    replace(main, 'ledger::summarize(id as usize - 1, input, out);',
            'let start = nanos(); ledger::summarize(id as usize - 1, input, out); '
            'let end = nanos(); out.word(if start < 0 || end < start { 0 } else { (end - start) as u32 });')
    replace(main, 'let Some(reply) = next', 'self.cpu += input.word().unwrap(); let Some(reply) = next')
    with main.open('a') as file:
        file.write('''
unsafe extern "C" { fn clock_gettime(clock: i32, time: *mut i64) -> i32; }
fn nanos() -> i64 {
    let mut ts = [0i64; 2];
    if unsafe { clock_gettime(3, ts.as_mut_ptr()) } != 0 { return -1; }
    ts[0] * 1000000000 + ts[1]
}
''')
    replace(app / 'views.rt', 'let indicator = Text(Style::Note, Start, t.muted, "All expenses by weekday");',
            'let time = ui::Text::<36>::number("Worker: ", self.cpu, " ns").unwrap();'
            ' let indicator = Text(Style::Note, Start, t.muted, time.as_str());')
    kotlin = module / 'src/main/java/org/oxura/bench/Forma.kt'
    replace(kotlin, 'var totals by remember', 'var cpu by remember { mutableLongStateOf(0L) }\n    var totals by remember')
    replace(kotlin, 'val halves = chunks.mapIndexed', 'val elapsed = LongArray(2)\n        val halves = chunks.mapIndexed')
    replace(kotlin, 'summarize(data, i * (count/2))', 'val start = android.os.Debug.threadCpuTimeNanos(); '
            'summarize(data, i * (count/2)).also { elapsed[i] = android.os.Debug.threadCpuTimeNanos() - start }')
    replace(kotlin, 'totals = LongArray(7)', 'cpu = elapsed.sum()\n        totals = LongArray(7)')
    replace(kotlin, 'All expenses by weekday', 'Worker: $cpu ns')


def digest(path):
    with path.open('rb') as data:
        return hashlib.file_digest(data, 'sha256').hexdigest()


def build(work, args):
    work.mkdir()
    app = work / 'examples/forma'
    bench = work / 'ports/android/bench'
    module = bench / 'formaCompose'
    ignore = shutil.ignore_patterns('build', '.gradle', '.kotlin', 'local.properties')
    shutil.copytree(BENCH / 'formaRattle', app, ignore=ignore)
    shutil.copytree(BENCH, bench, ignore=ignore)
    replace(app / 'rattle.toml', 'org.oxura.forma', APPS['rattle'].split('/')[0])
    instrument(app, module)
    key = work / 'bench.p12'
    signing = {**os.environ, 'RATTLE_STORE_PASSWORD': secrets.token_hex(16)}
    signing.pop('RATTLE_KEY_PASSWORD', None)
    commands = {'rattle': ([ROOT / 'rattle', 'build', 'apk', '--abi', args.abi, '--release', '--keystore', key,
                             '--alias', 'bench'], app, app / f'build/forma-{args.abi}-release.apk'),
                'compose': ([args.gradle, '--offline', '--console=plain', f'-PformaAbi={args.abi}', ':formaCompose:assembleRelease'],
                            bench, module / 'build/outputs/apk/release/formaCompose-release.apk')}
    report = {'abi': args.abi}
    try:
        subprocess.run(['keytool', '-genkeypair', '-keystore', key, '-storetype', 'PKCS12', '-storepass:env',
                        'RATTLE_STORE_PASSWORD', '-alias', 'bench', '-keyalg', 'RSA', '-keysize', '2048',
                        '-validity', '1', '-dname', 'CN=Forma comparison'], env=signing, check=True)
        for name, (command, cwd, apk) in commands.items():
            start = time.monotonic_ns()
            subprocess.run(command, cwd=cwd, env=signing if name == 'rattle' else None, check=True)
            ms = round((time.monotonic_ns() - start) / 1e6, 1)
            # AndroidX ships native paths for several ABIs. A universal
            # Compose APK would overstate the size of a device installation.
            with ZipFile(apk) as archive:
                abis = {p.split('/')[1] for p in archive.namelist() if p.startswith('lib/') and p.endswith('.so')}
                if abis != {args.abi}:
                    raise RuntimeError(f'expected only {args.abi} in {name}, found {abis}')
            dest = work / (name + '.apk')
            shutil.copyfile(apk, dest)
            report[name] = dict(build_ms=ms, bytes=dest.stat().st_size, sha256=digest(dest))
    finally:
        key.unlink(missing_ok=True)
    tools = Path(os.environ['ANDROID_HOME']) / 'build-tools/36.0.0'
    platform = tools.parents[1] / 'platforms/android-36/android.jar'
    subprocess.run(['javac', '--release', '17', '-cp', platform, '-d', work, BENCH / 'Pulse.java'], check=True)
    subprocess.run([tools / 'd8', '--lib', platform, '--min-api', '30', '--output', work / 'pulse.jar',
                    work / 'Pulse.class'], check=True)
    report['pulse'] = digest(work / 'pulse.jar')
    (work / 'build.json').write_text(json.dumps(report))
    print(json.dumps(report), flush=True)


def find(nodes, text):
    for label, box in nodes.items():
        if text in label:
            return box
    raise ValueError(f'missing {text!r}: {list(nodes)}')


def tap(pulse, box):
    x, y, right, bottom = box
    return int(measure.shell(f'{pulse} tap {(x+right)//2} {(y+bottom)//2}'))


def idle(package, layer, seconds, gpu):
    # Only count new presentations. A fresh SurfaceFlinger query can include
    # old buffers, and an empty history on a destroyed surface isn't idleness.
    period, shown = measure.timings(layer)
    last = shown[-1]
    pid, cpu, clock = process_time(package)
    meter = HostGPU(gpu)
    meter.sample()
    frames = 0
    for _ in range(seconds * 4):
        time.sleep(.25)
        meter.sample()
        hz, shown = measure.timings(layer)
        if not shown or shown[-1] < last or (len(shown) >= 126 and shown[0] > last):
            raise RuntimeError('lost idle presentation history')
        frames += sum(t > last for t in shown)
        last = shown[-1]
    current, end, stop = process_time(package)
    if current != pid or end < cpu or stop <= clock:
        raise RuntimeError('lost idle CPU counter')
    return dict(frames=frames, duration_s=round(stop - clock, 2), cpu_ms=round(1000 * (end - cpu)),
                start_period_ns=period, end_period_ns=hz, **meter.finish())


def run_one(args, pulse, component):
    pkg = component.split('/')[0]
    shell = measure.shell
    launch = shell(f'am force-stop {pkg}; cat /proc/uptime; am start -W -n {component}')
    if 'Status: ok' not in launch or 'LaunchState: COLD' not in launch:
        raise RuntimeError(launch)
    home = measure.controls()
    find(home, '$2450.00')
    find(home, '$344380.00')
    layer, period, initial = measure.surface(component)
    result = dict(activity_ms=int(re.search(r'TotalTime: (\d+)', launch)[1]),
                  first_buffer_ms=round(initial[0] / 1e6 - float(launch.split()[0]) * 1000),
                  home_pss_kib=measure.pss_kib(pkg))
    if args.idle:
        result['idle'] = idle(pkg, layer, args.idle, args.host_gpu)
    # Timed second pass: the data already exists and the worker pool has run.
    tap(pulse, find(home, 'Recalculate'))
    nodes = measure.controls()
    result['sum_cpu_ns'] = measure.elapsed(nodes, 'Worker', 'ns')
    find(nodes, '$344380.00')
    if result['sum_cpu_ns'] <= 0:
        raise RuntimeError('clock unavailable or work not completed')
    start = tap(pulse, find(nodes, 'Activity'))
    items = measure.controls()
    find(items, '30000 purchases')
    rate, shown = measure.timings(layer)
    if rate != period or not any(t >= start for t in shown):
        raise RuntimeError('no comparable tap presentation')
    result['tap_to_buffer_ms'] = round((next(t for t in shown if t >= start) - start) / 1e6, 2)
    # Two adjacent rows define density-independent gesture coordinates.
    box = find(items, '#1 ')
    lower = find(items, '#4 ')
    x, y = (box[0] + box[2]) // 2, (box[1] + box[3]) // 2
    bottom = (lower[1] + lower[3]) // 2
    if bottom <= y:
        raise RuntimeError('four visible rows required')
    meter = HostGPU(args.host_gpu)
    mem = [measure.pss_kib(pkg)]
    before = None if args.emulator else measure.thermal()
    windows = []
    for i in range(args.windows):
        command = f'{pulse} {bottom} {y} {x} scroll {args.seconds}'
        pid, cpu, clock = process_time(pkg)
        data = measure.presentations(command, layer, period, args.seconds, meter.sample)
        current, end, stop = process_time(pkg)
        if pid != current or end < cpu or stop <= clock:
            raise RuntimeError('lost process or CPU counter')
        data['cpu_one_core_pct'] = round(100 * (end - cpu) / (stop - clock), 2)
        windows.append(data)
        mem.append(measure.pss_kib(pkg))
    if not any('#' in text for text in measure.controls()):
        raise RuntimeError('list no longer visible')
    result.update(windows=windows, pss_kib=mem, thermal_before=before,
                  thermal_after=None if args.emulator else measure.thermal(), **meter.finish())
    # PSS can grow on cache warm-up. Flag sustained growth only across
    # multiple later windows. This is a leak signal, not proof of a leak.
    if len(mem) >= 5 and all(b > a for a, b in zip(mem[1:], mem[2:])) and mem[-1] - mem[1] > args.max_growth_kib:
        raise RuntimeError(f'sustained PSS growth (KiB): {mem}')
    if args.max_p99_ms and any(w['interval_p99_ms'] > args.max_p99_ms for w in windows):
        raise RuntimeError(f'frame interval budget exceeded: {windows}')
    return result


def run(work, args):
    report = json.loads((work / 'build.json').read_text())
    measure.args = args
    adb = ['adb', '-s', args.serial]
    abi = measure.shell('getprop ro.product.cpu.abi').strip()
    args.emulator = emulator = measure.shell('getprop ro.kernel.qemu').strip() == '1'
    if abi != report['abi'] or args.host_gpu and not emulator:
        raise ValueError('use the primary ABI; host GPU sampling is only for an emulator')
    device = dict(abi=abi, emulator=emulator, model=measure.shell('getprop ro.product.model').strip(),
                  sdk=measure.shell('getprop ro.build.version.sdk').strip(), uid=measure.shell('id -u').strip())
    print(json.dumps(device), flush=True)
    remote = '/data/local/tmp/pulse-' + secrets.token_hex(8) + '.jar'
    runner = f'CLASSPATH={remote} app_process /system/bin Pulse'
    with ExitStack() as cleanup:
        if digest(work / 'pulse.jar') != report['pulse']:
            raise ValueError('Pulse changed since build')
        subprocess.run([*adb, 'push', work / 'pulse.jar', remote], check=True)
        cleanup.callback(measure.shell, 'rm -f ' + remote)
        measure.shell('chmod 400 ' + remote)
        for name, component in APPS.items():
            apk = work / (name + '.apk')
            pkg = component.split('/')[0]
            installed = measure.shell(f'pm list packages {pkg}').splitlines()
            if digest(apk) != report[name]['sha256'] or f'package:{pkg}' in installed:
                raise ValueError(f'checksum mismatch or already installed: {pkg}')
            subprocess.run([*adb, 'install', '--no-incremental', apk], check=True, timeout=120)
            cleanup.callback(subprocess.run, [*adb, 'uninstall', pkg], check=True, timeout=30)
        for i in range(args.runs):
            for name in (reversed(APPS) if i % 2 else APPS):
                component = APPS[name]
                package = component.split('/')[0]
                if measure.shell(f'pm clear {package}').strip() != 'Success':
                    raise RuntimeError('could not reset benchmark package')
                data = run_one(args, runner, component)
                measure.shell(f'am force-stop {package}')
                print(json.dumps(dict(app=name, run=i+1, **data)), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='mode', required=True)
    stage = commands.add_parser('build')
    stage.add_argument('work', type=Path)
    stage.add_argument('--gradle', default='gradle')
    stage.add_argument('--abi', choices=['arm64-v8a', 'x86_64'], default='arm64-v8a')
    trial = commands.add_parser('run')
    trial.add_argument('work', type=Path)
    trial.add_argument('serial')
    trial.add_argument('--runs', type=int, default=3)
    trial.add_argument('--windows', type=int, default=1)
    trial.add_argument('--seconds', type=int, default=5)
    trial.add_argument('--max-growth-kib', type=int, default=16384)
    trial.add_argument('--max-p99-ms', type=float)
    trial.add_argument('--host-gpu', type=Path)
    trial.add_argument('--idle', type=int, default=0, help='measure settled home in seconds before input')
    options = parser.parse_args()
    if options.mode == 'build':
        build(options.work.resolve(), options)
    elif options.idle < 0 or options.runs < 1 or options.windows < 1 or options.seconds not in range(1, 600, 2):
        parser.error('use positive runs/windows and odd seconds from 1 through 599')
    else:
        run(options.work.resolve(), options)
