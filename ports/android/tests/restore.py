# SPDX-License-Identifier: Apache-2.0
"""Exercise Android instance-state restoration on a disposable, unlocked emulator."""

import argparse
import re
import subprocess
import xml.etree.ElementTree as ET


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('serial', help='emulator serial with tasks.apk installed; restarts the sample')
args = parser.parse_args()
if not re.fullmatch(r'emulator-\d+', args.serial):
    parser.error('use a disposable emulator')

adb = ['adb', '-s', args.serial]
package = 'org.oxura.rattle.tasks'


def shell(command):
    return subprocess.check_output([*adb, 'shell', command], text=True, timeout=15).strip()


def views():
    data = subprocess.check_output([*adb, 'exec-out', 'uiautomator', 'dump', '/dev/tty'], timeout=15)
    xml = ET.fromstring(data[:data.index(b'</hierarchy>') + len(b'</hierarchy>')])
    return [n for n in xml.iter('node') if n.get('package') == package]


def launch():
    shell(f'am start -W -a android.intent.action.MAIN -c android.intent.category.LAUNCHER '
          f'-f 0x10200000 -n {package}/org.oxura.rattle.RattleActivity')


def check_form():
    nodes = views()
    for kind, label in [('TextView', 'New task'), ('EditText', 'Courier'), ('CheckBox', 'Pickup')]:
        if not any(n.get('class') == 'android.widget.' + kind and n.get('text') == label for n in nodes):
            raise AssertionError((kind, label, [n.get('text') for n in nodes]))


shell(f'am force-stop {package}')
launch()
# Persistent models open on the I/O executor. Wait for the mounted field, not a fixed delay.
field = None
for _ in range(4):
    field = next((n for n in views() if n.get('class') == 'android.widget.EditText'), None)
    if field is not None:
        break
if field is None:
    raise AssertionError('the checklist did not open')
x, y, right, bottom = map(int, re.findall(r'\d+', field.get('bounds')))
shell(f'input tap {(x + right) // 2} {(y + bottom) // 2}; input text Pickup; input keyevent ENTER; input text Courier')
check_form()
pid = shell(f'pidof {package}')
shell('input keyevent HOME')
if views():
    raise AssertionError('expected the launcher before killing the background process')
shell(f'am kill {package}')
launch()
if shell(f'pidof {package}') == pid:
    raise AssertionError('Android kept the original process alive')
check_form()
print('Passed: task, draft and field caption restored in a new process')
