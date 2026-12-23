# SPDX-License-Identifier: Apache-2.0
"""Stage two signed Atlas workloads. Never modify the examples or contact Open-Meteo."""
import argparse
import os
from pathlib import Path
import secrets
import shutil
import subprocess

BENCH = Path(__file__).resolve().parent
ROOT = BENCH.parents[2]
APPS = ('org.oxura.compare.rattle/org.oxura.rattle.DeviceActivity', 'org.oxura.compare.compose/org.oxura.bench.Atlas')
PORT = 18928


def replace(path, old, new):
    code = path.read_text()
    if code.count(old) != 1:
        raise ValueError(f'unexpected fixture in {path}: {old}')
    path.write_text(code.replace(old, new))


def stage(work):
    if work.exists():
        raise ValueError('choose a new directory for the benchmark')
    app = work / 'examples/atlas'
    bench = work / 'ports/android/bench'
    shutil.copytree(ROOT / 'examples/atlas', app, ignore=shutil.ignore_patterns('build'))
    shutil.copytree(ROOT / 'examples/fieldbook-images', work / 'examples/fieldbook-images')
    shutil.copytree(BENCH, bench, ignore=shutil.ignore_patterns('build', '.gradle', '.kotlin', 'local.properties'))
    module = bench / 'atlasCompose'
    replace(module / 'build.gradle', 'org.oxura.bench.atlas', APPS[1].split('/')[0])
    replace(module / 'src/main/AndroidManifest.xml', '<application ', '<application android:usesCleartextTraffic="true" ')
    replace(app / 'rattle.toml', 'org.oxura.atlas', APPS[0].split('/')[0])
    with (app / 'rattle.toml').open('a') as config:
        config.write('\ncleartext = true\n')
    kotlin = module / 'src/main/java/org/oxura/bench/Atlas.kt'
    # The local fixture is plain HTTP. The original production URL and
    # HTTPS-only connection type stay untouched in the source project.
    replace(kotlin, 'as HttpsURLConnection', 'as java.net.HttpURLConnection')
    for source in (app / 'weather.rt', kotlin):
        replace(source, 'https://api.open-meteo.com', f'http://127.0.0.1:{PORT}')


def build(work, abi, gradle):
    bench = work / 'ports/android/bench'
    signing = {**os.environ, 'RATTLE_STORE_PASSWORD': secrets.token_hex(16)}
    signing.pop('RATTLE_KEY_PASSWORD', None)
    key = work / (secrets.token_hex(8) + '.p12')
    subprocess.run(['keytool', '-genkeypair', '-keystore', key, '-storetype', 'PKCS12', '-storepass:env',
                    'RATTLE_STORE_PASSWORD', '-alias', 'bench', '-keyalg', 'RSA', '-keysize', '2048',
                    '-validity', '1', '-dname', 'CN=Atlas comparison'], env=signing, check=True)
    try:
        subprocess.run([ROOT / 'rattle', 'build', 'apk', '--abi', abi, '--images', '../fieldbook-images',
                        '--release', '--keystore', key, '--alias', 'bench'], cwd=work / 'examples/atlas',
                       env=signing, check=True)
    finally:
        key.unlink(missing_ok=True)
    subprocess.run([gradle, '--offline', '-p', bench, ':atlasCompose:assembleRelease'], check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('work', type=Path)
    parser.add_argument('--abi', choices=('x86_64', 'arm64-v8a'), default='arm64-v8a')
    parser.add_argument('--gradle', default='gradle')
    args = parser.parse_args()
    stage(args.work.resolve())
    build(args.work.resolve(), args.abi, args.gradle)
