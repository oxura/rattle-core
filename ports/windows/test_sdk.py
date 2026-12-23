# SPDX-License-Identifier: Apache-2.0
"""Run with Windows Python x64 and Google's Windows SDK, not the source checkout."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile


def run(*args, data=b'', reject=False):
    result = subprocess.run(args, input=data, stdout=subprocess.PIPE, timeout=150)
    if bool(result.returncode) != reject:
        raise RuntimeError(f'{args}: exit {result.returncode}: {result.stdout[-800:]!r}')
    return result.stdout


def cli(*args, **options):
    return run('cmd.exe', '/d', '/c', 'rattle', *args, **options)


def request(method, params, **fields):
    body = json.dumps(dict(jsonrpc='2.0', method=method, params=params, **fields)).encode()
    return f'Content-Length: {len(body)}\r\n\r\n'.encode() + body


kit = Path(sys.argv[1]).resolve()
installer = [sys.executable, '-ISB', kit / 'install-android.py']
sdk = Path(os.environ['ANDROID_HOME'])
verify = [Path(os.environ['JAVA_HOME']) / 'bin/java.exe', '-jar', sdk / 'build-tools/36.0.0/lib/apksigner.jar', 'verify']
home = Path.cwd()
with TemporaryDirectory() as tmp:
    root = Path(tmp)
    prefix = root / 'SDK with spaces'
    os.environ['RATTLE_PREFIX'] = str(prefix)
    os.environ['PATH'] = str(prefix / 'bin') + ';' + os.environ['PATH']
    bad = root / 'broken.zip'
    bad.write_bytes(b'broken')
    run(*installer, bad, reject=True)
    assert not (prefix / 'bin/rattle.cmd').exists()
    run(*installer, '--setup')
    project = root / 'My приложения'
    project.mkdir()
    os.chdir(project)
    try:
        cli('doctor')
        cli('new', 'trail', '--template', 'pulse')
        os.chdir('trail')
        assert json.loads(cli('check'))['total'] == 0
        packets = (request('initialize', {'rootUri': Path.cwd().as_uri(), 'capabilities': {}}, id=1)
                   + request('initialized', {}) + request('shutdown', None, id=2) + request('exit', None))
        response = cli('lsp', data=packets)
        assert b'Content-Length:' in response and b'"hoverProvider":true' in response, response[:800]
        source = Path('main.rt')
        update = b'fn update(&mut self, event: Event<Action>) -> Reply {'
        original = source.read_bytes()
        assert update in original
        original = original.replace(update, update +
            b' let v: Vec<u8> = vec![42; self.minutes as usize]; assert!(v.len() == self.minutes as usize);')
        source.write_bytes(original)
        previous = source.stat()
        cli('build', 'apk')
        apk = Path('build/trail-arm64-v8a-debug.apk')
        run(*verify, apk)
        with ZipFile(apk) as archive:
            assert 'classes.dex' not in archive.namelist()
            assert 'lib/arm64-v8a/librattle.so' in archive.namelist()
            assert 'lib/arm64-v8a/librattle_host.so' in archive.namelist()
        good = apk.read_bytes()
        source.write_bytes(original + b'\npub fn broken() -> bool { 7u32 }\n')
        assert b'bool' in cli('check', reject=True)
        cli('build', 'apk', reject=True)
        assert apk.read_bytes() == good
        # Editors often publish a sibling file with a rename. Keep both
        # size and mtime unchanged; the installed model must still change.
        edited = original.replace(b'"Pulse"', b'"Tempo"')
        assert edited != original
        saved = source.with_suffix('.tmp')
        saved.write_bytes(edited)
        os.utime(saved, ns=(previous.st_atime_ns, previous.st_mtime_ns))
        saved.replace(source)
        cli('build', 'apk')
        with ZipFile(apk) as archive:
            assert b'Tempo' in archive.read('lib/arm64-v8a/librattle.so')
        run(*installer)
        cli('build', 'apk', '--release', '--vulkan')
        unsigned = Path('build/trail-arm64-v8a-release-unsigned.apk')
        run(*verify, unsigned, reject=True)
        with open('rattle.toml', 'ab') as file:
            file.write(b'gallery = true\r\n')
        cli('doctor', '--full')
        cli('build', 'apk', '--vulkan')
        run(*verify, apk)
        with ZipFile(apk) as archive:
            assert b'DeviceActivity' in archive.read('classes.dex')
        print('Passed: Windows install, LSP, diagnostics, failed edit, signed ARM64 APK, unsigned release and Vulkan with DEX')
    finally:
        os.chdir(home)
