#!/usr/bin/env -S python3 -I -S -B
# SPDX-License-Identifier: Apache-2.0
"""Exercise the project CLI and actual Android signing tools without installing an app."""

import hashlib
import os
import secrets
import select
import signal
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import apk


def cli(*args, reject=None, password=None):
    env = {k: v for k, v in os.environ.items() if k not in ('RATTLE_STORE_PASSWORD', 'RATTLE_KEY_PASSWORD')}
    if password:
        env['RATTLE_STORE_PASSWORD'] = password
    result = subprocess.run([apk.ROOT / 'rattle', *args], cwd=folder, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
    if password and password in result.stdout:
        raise AssertionError('CLI disclosed the signing password')
    if reject is None:
        if result.returncode:
            raise AssertionError(result.stdout)
    elif not result.returncode or reject not in result.stdout or 'Traceback' in result.stdout:
        raise AssertionError((args, result.stdout))
    return result.stdout


def check(mode, package, signer):
    path = folder / 'build' / f'my-app-arm64-v8a-{mode}.apk'
    with ZipFile(path) as archive:
        if b'rattle_reload_v1' in archive.read('lib/arm64-v8a/librattle.so'):
            raise AssertionError('reload code exported by a regular build')
        if any(name.endswith(('.dex', '.p12', '.jks')) for name in archive.namelist()):
            raise AssertionError('unexpected application DEX or keystore')
    manifest = subprocess.check_output([apk.TOOLS / 'aapt2', 'dump', 'badging', path], text=True)
    if 'application-debuggable' in manifest or f"name='{package}' versionCode='42' versionName='2.1-beta'" not in manifest:
        raise AssertionError(manifest)
    apk.run(apk.TOOLS / 'zipalign', '-c', '-P', '16', '4', path)
    verify = subprocess.run([apk.TOOLS / 'apksigner', 'verify', '--print-certs', path], text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if signer is None:
        if not verify.returncode or 'DOES NOT VERIFY' not in verify.stdout:
            raise AssertionError('expected an unsigned release: ' + verify.stdout)
    elif verify.returncode or f'certificate DN: CN={signer}' not in verify.stdout:
        raise AssertionError(verify.stdout)
    print(f'{mode}: {package}, {path.stat().st_size} bytes, signer: {signer}')
    return path


with TemporaryDirectory(prefix='rattle app ') as workspace:
    folder = Path(workspace)
    cli('new', 'Bad!', reject='name')
    cli('new', 'my-app')
    folder /= 'my-app'
    config = folder / 'rattle.toml'
    settings = 'name = "my-app"\npackage = "dev.example.reader"\nversion_code = 42\nversion_name = "2.1-beta"\n'
    config.write_text(settings)
    cli('new', folder, reject='File exists')
    if config.read_text() != settings:
        raise AssertionError('project overwritten')
    for old, bad, reason in [('dev.example.reader', 'dev.invalid/other', 'package'), ('42', 'true', 'version_code'),
                             ('2.1-beta', '@string/title', 'version_name'), ('my-app', '../escape', 'name')]:
        config.write_text(settings.replace(old, bad))
        cli('build', 'apk', reject=reason)
    for field, reason in [('sqlite = 1', 'boolean'), ('internet = "false"', 'boolean'),
                          ('camera = 0', 'boolean'), ('gallery = "true"', 'boolean'),
                          ('cleartext = true', 'requires internet'), ('unknown = true', 'rattle.toml')]:
        config.write_text(settings + field)
        cli('build', 'apk', reject=reason)
    config.write_text(settings + 'internet = true\n')
    cli('build', 'apk')
    debug = folder / 'build' / 'my-app-arm64-v8a-debug.apk'
    def permissions():
        return subprocess.check_output([apk.TOOLS / 'aapt2', 'dump', 'permissions', debug], text=True)
    assert 'android.permission.INTERNET' in permissions()
    config.write_text(settings + 'camera = true\ngallery = true\nnotifications = true\nlocation = true\nmaps = true\n')
    cli('build', 'apk')
    enabled = permissions()
    assert all('android.permission.' + p in enabled for p in ('ACCESS_COARSE_LOCATION', 'ACCESS_FINE_LOCATION', 'POST_NOTIFICATIONS'))
    assert not any(p in enabled for p in ('INTERNET', 'CAMERA', 'EXTERNAL_STORAGE', 'READ_MEDIA_IMAGES'))
    with ZipFile(debug) as archive:
        assert b'DeviceActivity' in archive.read('classes.dex')
    config.write_text(settings)
    cli('build', 'apk', '--alias', 'signer', reject='requires --release')
    cli('build', 'apk')
    check('debug', 'dev.example.reader.debug', 'Rattle local debug')
    assert 'android.permission.INTERNET' not in permissions()
    release = ['build', 'apk', '--release']
    cli(*release, '--watch', reject='only for debug builds')
    cli(*release)
    unsigned = check('release-unsigned', 'dev.example.reader', None)
    original = hashlib.sha256(unsigned.read_bytes()).digest()
    cli(*release, '--no-cache')
    if hashlib.sha256(unsigned.read_bytes()).digest() != original:
        raise AssertionError('warm and clean native builds differ')

    # An edit can preserve file length and mtime. Metadata alone cannot
    # authorize a hit, and bad input must not silently reuse a good APK.
    source = folder / 'main.rt'
    before = source.read_bytes()
    timestamp = source.stat().st_mtime_ns
    source.write_bytes(before.replace(b'Reading log', b'Reading now'))
    os.utime(source, ns=(timestamp, timestamp))
    cli(*release)
    edited = hashlib.sha256(unsigned.read_bytes()).digest()
    if edited == original:
        raise AssertionError('a changed screen returned the previous application')
    cli(*release, '--no-cache')
    if hashlib.sha256(unsigned.read_bytes()).digest() != edited:
        raise AssertionError('incremental and clean APKs differ after a screen edit')
    source.write_bytes(before + b'\npub fn broken() -> bool { 7u32 }\n')
    cli(*release, reject='bool')
    if hashlib.sha256(unsigned.read_bytes()).digest() != edited:
        raise AssertionError('invalid Rattle input replaced a working APK')
    source.write_bytes(before)
    debug = folder / 'build/my-app-arm64-v8a-debug.apk'
    initial = debug.read_bytes()
    # The root stays unchanged across edits to a nested, imported constant.
    child = folder / 'goals' / 'limits.rt'
    child.parent.mkdir()
    child.write_text('pub const GOAL: u32 = 45;\n')
    (folder / 'goals.rt').write_text('pub mod limits;\n')
    with subprocess.Popen([apk.ROOT / 'rattle', 'build', 'apk', '--watch'], cwd=folder,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as watcher:
        def rebuilt():
            log = bytearray()
            while b'Watching for changes' not in log:
                if not select.select([watcher.stdout], [], [], 25)[0]:
                    raise AssertionError(log.decode())
                data = os.read(watcher.stdout.fileno(), 4096)
                if not data:
                    raise AssertionError(log.decode())
                log.extend(data)
            return log

        try:
            rebuilt()
            if initial != debug.read_bytes():
                raise AssertionError('watch and CLI debug builds differ')
            source.write_bytes(before + b'\npub fn broken() -> bool { 7u32 }\n')
            if b'bool' not in rebuilt() or initial != debug.read_bytes():
                raise AssertionError('invalid input replaced the signed debug APK')
            temp = source.with_suffix('.tmp')
            temp.write_bytes(before.replace(b'Reading log', b'Reading now'))
            temp.replace(source)
            rebuilt()
            if initial == debug.read_bytes():
                raise AssertionError('atomic save was ignored after a frontend failure')
            check('debug', 'dev.example.reader.debug', 'Rattle local debug')
            label_edit = debug.read_bytes()
            source.write_bytes(source.read_bytes().replace(b'GOAL: u32 = 30', b'GOAL: u32 = 45'))
            rebuilt()
            if label_edit == debug.read_bytes():
                raise AssertionError('the resident compiler missed a changed constant')
            # Same-size data and instructions can reuse placement, not
            # relocated bytes or a stale build ID. Compare the signed APK.
            changed = debug.read_bytes()
            cli('build', 'apk', '--no-cache')
            if changed != debug.read_bytes():
                raise AssertionError('layout reuse changed the signed APK')
            # The resident graph gains both a new allocator edge and a panic path.
            body = b'let v: Vec<u8> = vec![42; self.minutes as usize]; assert!(v.len() <= 1440);'
            source.write_bytes(before.replace(b'match event {', body + b' match event {'))
            log = rebuilt()
            if b'rattle: ' in log or debug.read_bytes() == changed:
                raise AssertionError(('Android std not linked after an edit', log))
            repeated = debug.read_bytes()
            cli('build', 'apk', '--no-cache')
            if repeated != debug.read_bytes():
                raise AssertionError('resident and clean Android std builds differ')
            source.write_bytes(before.replace(b'Reading log', b'The long reading list'))
            rebuilt()
            resized = debug.read_bytes()
            cli('build', 'apk', '--no-cache')
            if resized == changed or resized != debug.read_bytes():
                raise AssertionError('resized model did not match a fresh link')
            source.write_bytes(before.replace(b'const GOAL: u32 = 30;', b'mod goals;\nuse goals::limits::GOAL;'))
            attached = rebuilt()
            if b'rattle: ' in attached:
                raise AssertionError(('failed to attach a module tree', attached))
            nested = debug.read_bytes()
            child.unlink()
            missing = rebuilt()
            if b'limits.rt' not in missing or nested != debug.read_bytes():
                raise AssertionError(('deleted module returned a stale program', missing))
            child.write_text('pub const GOAL: u32 = false;\n')
            broken = rebuilt()
            if b'bool' not in broken or nested != debug.read_bytes():
                raise AssertionError(('error in a child was lost', broken))
            temp.write_text('pub const GOAL: u32 = 60;\n')
            temp.replace(child)
            if b'rattle: ' in rebuilt() or nested == debug.read_bytes():
                raise AssertionError('an atomic edit to a child did not update main')
            valid = debug.read_bytes()
            rival = child.with_suffix('.rs')
            rival.write_text('pub const GOAL: u32 = 70;\n')
            conflict = rebuilt()
            if b'rattle: ' not in conflict or valid != debug.read_bytes():
                raise AssertionError(('ambiguous module resolution', conflict))
            rival.unlink()
            if b'rattle: ' in rebuilt() or valid != debug.read_bytes():
                raise AssertionError('module resolution did not recover')
            config.write_text(settings.replace('2.1-beta', '2.2-beta'))
            if b'rattle: ' in rebuilt() or valid == debug.read_bytes():
                raise AssertionError('watch reused stale manifest resources')
            manifest = subprocess.check_output([apk.TOOLS / 'aapt2', 'dump', 'badging', debug], text=True)
            if "versionName='2.2-beta'" not in manifest:
                raise AssertionError(manifest)
            config.write_text(settings)
            if b'rattle: ' in rebuilt() or valid != debug.read_bytes():
                raise AssertionError('restored manifest did not reproduce the original APK')
        finally:
            watcher.send_signal(signal.SIGINT)
    incremental_debug = debug.read_bytes()
    cli('build', 'apk', '--no-cache')
    if incremental_debug != debug.read_bytes():
        raise AssertionError('clean and incremental debug APKs differ')
    cli(*release, '--no-cache')
    external = folder.parent / 'outside.rt'
    external.write_text('pub const GOAL: u32 = 10;\n')
    child.unlink()
    child.symlink_to(external)
    cli('build', 'apk', reject='regular source file')
    child.unlink()
    source.write_bytes(before)
    cli(*release, '--keystore', apk.OUT / 'debug.p12', '--alias', 'debug', reject='debug keystore')
    key = folder.parent / 'release.p12'
    password = secrets.token_hex(16)
    subprocess.run(['keytool', '-genkeypair', '-storetype', 'PKCS12', '-keyalg', 'RSA', '-keystore', key,
                    '-storepass:env', 'TEST_PASS', '-alias', 'test', '-validity', '1', '-dname', 'CN=CLI Test'],
                   env={**os.environ, 'TEST_PASS': password}, check=True)
    release.extend(['--keystore', key, '--alias', 'test'])
    cli(*release, reject='RATTLE_STORE_PASSWORD')
    cli(*release, password=password)
    signed = check('release', 'dev.example.reader', 'CLI Test')
    before = hashlib.sha256(signed.read_bytes()).digest()
    cli(*release, password=secrets.token_hex(16), reject='apksigner failed')
    if before != hashlib.sha256(signed.read_bytes()).digest():
        raise AssertionError('failed signing replaced a previous release')
    print('Passed: external project, manifest validation, incremental builds, signing and failure isolation')
