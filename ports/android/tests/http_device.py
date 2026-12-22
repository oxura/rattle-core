# SPDX-License-Identifier: Apache-2.0
"""Exercise native HTTP on a disposable, rooted emulator. No external network or app DEX."""
import argparse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from queue import Empty, Queue
import re
import secrets
import subprocess
from tempfile import TemporaryDirectory
from threading import Event, Thread
from zipfile import ZipFile


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('serial')
parser.add_argument('--abi', choices=('arm64-v8a', 'x86_64'))
parser.add_argument('--llvm', type=Path)
args = parser.parse_args()
if not re.fullmatch(r'emulator-\d+', args.serial):
    parser.error('use a disposable emulator')
adb = ['adb', '-s', args.serial]
tests = Path(__file__).resolve().parent
cli = tests.parents[2] / 'rattle'
name = 'http' + secrets.token_hex(5)
package = f'com.example.{name}.debug'
folder = f'/data/data/{package}/files/downloads'
data = bytes(range(256)) * 512
requests = Queue()
release = Event()
parallel = Event()


def shell(command):
    return subprocess.check_output([*adb, 'shell', command], text=True, timeout=15).strip()


class Server(BaseHTTPRequestHandler):
    def reply(self, status, body, *, length=None, location=None):
        self.send_response(status)
        self.send_header('Content-Length', str(len(body) if length is None else length))
        if location:
            self.send_header('Location', location)
        self.end_headers()
        self.wfile.write(body)

    def do_POST(self):
        body = self.rfile.read(int(self.headers['Content-Length']))
        if self.path == '/echo' and self.headers['Content-Type'] == 'application/octet-stream':
            requests.put(self.path)
            self.reply(201, body)
        else:
            self.send_error(400)

    def do_GET(self):
        if self.path not in ('/cancel', '/parallel', '/abort'):
            requests.put(self.path)
        try:
            if self.path == '/abort':
                parallel.set()
                release.wait(10)
                self.reply(200, b'aborted')
            elif self.path == '/parallel':
                if not parallel.wait(3):
                    requests.put('missing concurrent request')
                self.reply(200, b'parallel')
            elif self.path == '/utf8':
                self.reply(200, r'["café\ud834\udd1e",true,-0.25e+2]'.encode())
            elif self.path == '/missing':
                self.reply(404, b'missing')
            elif self.path == '/redirect':
                self.reply(302, b'', location='/forbidden')
            elif self.path == '/large':
                # No declared size: enforce the cap during the read.
                self.send_response(200)
                self.end_headers()
                self.wfile.write(data)
            elif self.path == '/file':
                self.reply(200, data)
            elif self.path == '/short':
                self.reply(200, b'incomplete', length=10000)
            elif self.path == '/timeout':
                # Each individual read is fast, but the whole request expires.
                self.reply(200, b'x', length=31)
                for _ in range(30):
                    release.wait(0.05)
                    self.wfile.write(b'x')
            elif self.path == '/cancel':
                self.reply(200, b'x' * 16384, length=16385)
                requests.put(self.path)
                if release.wait(15):
                    self.wfile.write(b'x')
            else:
                self.reply(204, b'')
        except (BrokenPipeError, ConnectionResetError):
            # Cancelling, timing out or rejecting an oversized body closes the connection.
            pass


def expect(path):
    try:
        actual = requests.get(timeout=10)
    except Empty:
        raise AssertionError('timed out waiting for ' + path) from None
    if actual != path:
        raise AssertionError(f'expected {path}, received {actual}')


def exercise():
    shell(f'am start -W -n {package}/android.app.NativeActivity')
    shell('uiautomator dump /dev/tty >/dev/null; input tap 240 160')
    for path in ('/utf8', '/echo', '/missing', '/redirect', '/large', '/file', '/short', '/timeout', '/cancel'):
        expect(path)
    shell('uiautomator dump /dev/tty >/dev/null')
    if not re.search(r'^\.part-', shell(f'ls -A1 {folder}'), re.M):
        raise AssertionError('expected a download still in progress')
    shell('input tap 240 160')
    release.set()
    # Give the server a chance to finish the cancelled response before
    # starting another job. Replacement alone must not mask a broken cancel.
    shell('uiautomator dump /dev/tty >/dev/null')
    if shell(f'ls -A1 {folder}') != 'example.bin':
        raise AssertionError('unexpected file or uncollected partial download')
    saved = subprocess.check_output([*adb, 'exec-out', 'cat', folder + '/example.bin'], timeout=10)
    if saved != data:
        raise AssertionError('a short or cancelled transfer replaced the original file')
    shell('input tap 240 160')
    expect('/passed')


if shell('id -u') != '0':
    parser.error('run adb root on the disposable emulator to inspect app-private downloads')
abi = args.abi or shell('getprop ro.product.cpu.abi')
with TemporaryDirectory() as tmp, ThreadingHTTPServer(('127.0.0.1', 0), Server) as server:
    port = server.server_port
    project = Path(tmp) / name
    subprocess.run([cli, 'new', project], check=True)
    with (project / 'rattle.toml').open('a') as config:
        config.write('internet = true\ncleartext = true\n')
    source = (tests / 'http.rt').read_text().replace('8080', str(port))
    (project / 'main.rt').write_text(source)
    cmd = [cli, 'build', 'apk', '--abi', abi]
    if args.llvm:
        cmd.extend(['--llvm', args.llvm.resolve()])
    subprocess.run(cmd, cwd=project, check=True, timeout=120)
    apk = project / 'build' / f'{name}-{abi}-debug.apk'
    with ZipFile(apk) as archive:
        archive.getinfo(f'lib/{abi}/librattle.so')
        if any(path.endswith('.dex') for path in archive.namelist()):
            raise AssertionError('unexpected DEX in NativeActivity package')
    address = f'tcp:{port}'
    subprocess.run([*adb, 'reverse', '--no-rebind', address, address], check=True, timeout=10)
    try:
        Thread(target=server.serve_forever, daemon=True).start()
        subprocess.run([*adb, 'install', '--no-incremental', apk], check=True, timeout=60)
        try:
            exercise()
        finally:
            release.set()
            subprocess.run([*adb, 'uninstall', package], check=True, timeout=20)
    finally:
        server.shutdown()
        subprocess.run([*adb, 'reverse', '--remove', address], check=True, timeout=10)
print('Passed: GET/POST, status, redirect policy, response bounds, private download, timeout, cancel, ordinary work')
