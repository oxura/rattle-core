#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Time a source edit through a signed APK, without touching the original projects."""
import argparse
import hashlib
import os
from pathlib import Path
import secrets
import select
import shutil
import signal
from statistics import median
import subprocess
import tempfile
import time
from zipfile import ZipFile

BENCH = Path(__file__).resolve().parent


def payload(apk):
    with ZipFile(apk) as z:
        digest = hashlib.sha256()
        for name in sorted(z.namelist()):
            if name.endswith(('.dex', '/librattle.so')):
                with z.open(name) as member:
                    digest.update(hashlib.file_digest(member, 'sha256').digest())
        return digest.digest()


def wait_for(process, marker):
    log = bytearray()
    while marker not in log:
        if not select.select([process.stdout], [], [], 120)[0]:
            raise TimeoutError(log[-3000:].decode(errors='replace'))
        chunk = os.read(process.stdout.fileno(), 16384)
        if not chunk:
            raise RuntimeError(log[-3000:].decode(errors='replace'))
        log.extend(chunk)
    if b'BUILD FAILED' in log or b'rattle: ' in log:
        raise RuntimeError(log[-3000:].decode(errors='replace'))


def measure(runs, folder, source, apk, command, signer, marker=None, env=None):
    original = source.read_text()
    if original.count('"Reset"') != 1:
        raise ValueError(f'expected a single Reset action in {source}')
    process = None
    try:
        if marker:
            process = subprocess.Popen(command, cwd=folder, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                       stderr=subprocess.STDOUT, start_new_session=True)
        samples = []
        previous = None
        # Untimed initial build and one warm-up edit (including the compiler and signer).
        for n in range(runs + 2):
            start = time.monotonic_ns()
            if n:
                source.write_text(original.replace('"Reset"', f'"Reset {n}"'))
            if process:
                wait_for(process, marker)
            else:
                result = subprocess.run(command, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                        timeout=180, env=env)
                if result.returncode:
                    raise RuntimeError(result.stdout[-3000:].decode(errors='replace'))
            elapsed = (time.monotonic_ns() - start) / 1e6
            current = payload(apk)
            if previous == current:
                raise ValueError(f'{apk}: edit did not change the app payload')
            previous = current
            subprocess.run([signer, 'verify', apk], check=True, stdout=subprocess.DEVNULL)
            if n >= 2:
                samples.append(round(elapsed, 1))
        print(f'{apk.name:29} {"watch" if marker else "CLI":5} {median(samples):7.1f} ms {samples}', flush=True)
    finally:
        if process and process.poll() is None:
            # A non-interactive Gradle client does not always notice EOF.
            os.killpg(process.pid, signal.SIGINT)
            process.communicate(timeout=20)
        source.write_text(original)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--gradle', default='gradle')
    p.add_argument('--rattle', type=Path, default=BENCH.parents[2] / 'rattle')
    p.add_argument('--runs', type=int, default=5)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--watch', action='store_true', help='compare continuous builds instead of new CLI invocations')
    mode.add_argument('--release', action='store_true', help='use optimized signed Release instead of Debug')
    p.add_argument('--only', choices=['rattle', 'javaViews', 'views', 'compose'])
    args = p.parse_args()
    if args.runs < 1:
        p.error('expected positive --runs')
    signer = Path(os.environ['ANDROID_HOME']) / 'build-tools/36.0.0/apksigner'
    variant = 'release' if args.release else 'debug'
    with tempfile.TemporaryDirectory() as work:
        bench = Path(work) / 'bench'
        shutil.copytree(BENCH, bench, ignore=shutil.ignore_patterns('build', '.gradle', '.kotlin', 'local.properties'))
        if args.only in (None, 'rattle'):
            app = Path(work) / 'level'
            cli = args.rattle.resolve()
            subprocess.run([cli, 'new', app], check=True)
            shutil.copyfile(bench / 'level.rt', app / 'main.rt')
            command = [cli, 'build', 'apk'] + (['--watch'] if args.watch else [])
            env = None
            if args.release:
                key = Path(work) / 'bench.p12'
                env = {**os.environ, 'RATTLE_STORE_PASSWORD': secrets.token_hex(16)}
                env.pop('RATTLE_KEY_PASSWORD', None)
                subprocess.run(['keytool', '-genkeypair', '-keystore', key, '-storetype', 'PKCS12',
                                '-storepass:env', 'RATTLE_STORE_PASSWORD', '-alias', 'bench', '-keyalg', 'RSA',
                                '-keysize', '2048', '-validity', '1', '-dname', 'CN=Benchmark'], env=env, check=True)
                command.extend(['--release', '--keystore', key, '--alias', 'bench'])
            measure(args.runs, app, app / 'main.rt', app / f'build/level-arm64-v8a-{variant}.apk', command, signer,
                    b'Watching for changes' if args.watch else None, env)
        for module in ('javaViews', 'views', 'compose'):
            if args.only not in (None, module):
                continue
            app = bench / module
            source, = app.glob('src/main/java/org/oxura/bench/Level.*')
            apk = app / f'build/outputs/apk/{variant}/{module}-{variant}.apk'
            command = [args.gradle, '--console=plain', '--offline', '--daemon', '--configuration-cache',
                       f':{module}:assemble{variant.title()}']
            if args.watch:
                command.extend(['--continuous', '--watch-fs', '-Dorg.gradle.continuous.quietperiod=0'])
            measure(args.runs, bench, source, apk, command, signer,
                    b'Waiting for changes' if args.watch else None)


if __name__ == '__main__':
    main()
