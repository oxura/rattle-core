# SPDX-License-Identifier: Apache-2.0
"""Cold-launch, filter, inspect two parcels and return via system Back on a dedicated device.

Install the four release catalogs and rebuild /data/local/tmp/pulse.jar first.
*_present_ms is injection to the next app buffer (possibly press feedback),
not time to changed pixels. Validate the resulting UI separately, outside timing.
"""
import argparse
import json
import re
from statistics import median

import measure


APPS = (*measure.CATALOGS[:2], 'org.oxura.bench.catalogviews/org.oxura.bench.Level', measure.CATALOGS[2])
RESULTS = ('2475 parcels', 'Show all', 'Open Parcel 42', 'Parcel 42', 'Parcel 142')


def expect(nodes, *labels):
    missing = set(labels) - nodes.keys()
    if missing:
        raise RuntimeError(f'missing {missing}; found {list(nodes)}')


def journey(component):
    package = component.split('/')[0]
    out = measure.shell(f'am force-stop {package}; cat /proc/uptime; am start -W -n {component}')
    if 'LaunchState: COLD' not in out:
        raise RuntimeError(out)
    nodes = measure.controls()
    expect(nodes, '50000 parcels', 'Find 42', 'Parcel 1')
    layer, period, initial = measure.surface(component)
    sample = dict(period_ns=period, activity_ms=int(re.search(r'TotalTime: (\d+)', out)[1]),
                  first_surface_ms=round(initial[0] / 1e6 - float(out.split()[0]) * 1000),
                  pss_kib=measure.pss_kib(package))

    def step(name, target, *labels):
        nonlocal nodes
        action = 'back'
        if target is not None:
            left, top, right, bottom = nodes[target]
            action = f'tap {(left + right) // 2} {(top + bottom) // 2}'
        stamp = int(measure.shell(f'CLASSPATH=/data/local/tmp/pulse.jar app_process /system/bin Pulse {action}'))
        nodes = measure.controls()
        expect(nodes, *labels)
        refresh, frames = measure.timings(layer)
        responses = [t for t in frames if t >= stamp]
        if refresh != period or not responses:
            raise RuntimeError(f'{package}: no comparable response to {name}; check refresh rate and app layer')
        sample[name + '_present_ms'] = round((responses[0] - stamp) / 1e6, 2)

    step('find', 'Find 42', *RESULTS)
    sample['scan_us'] = measure.elapsed(nodes, 'Scan')
    step('open', 'Open Parcel 42', 'Parcel 42', '1 of 2475', 'Sorting lane 43', 'Next parcel', 'Back')
    step('next', 'Next parcel', 'Parcel 142', '2 of 2475', 'Sorting lane 46', 'Previous parcel', 'Back')
    sample['detail_pss_kib'] = measure.pss_kib(package)
    step('back', None, *RESULTS)
    if 'Next parcel' in nodes or measure.elapsed(nodes, 'Scan') != sample['scan_us']:
        raise RuntimeError(f'{package}: Back did not restore the same results')
    return sample


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('serial')
    parser.add_argument('--runs', type=int, default=3)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error('--runs must be positive')
    measure.args = args
    props = ('ro.product.model', 'ro.build.version.sdk', 'ro.product.cpu.abi', 'ro.kernel.qemu',
             'ro.boot.qemu', 'ro.dalvik.vm.native.bridge')
    device = {key: measure.shell(f'getprop {key}').strip() for key in props}
    package = APPS[0].split('/')[0]
    abi = re.search(r'\bprimaryCpuAbi=(\S+)', measure.shell(f'dumpsys package {package}'))
    if not abi or abi[1] not in ('arm64-v8a', 'x86_64'):
        parser.error(f'could not identify the installed ABI of {package}')
    print(json.dumps(dict(device=device, rattle_abi=abi[1], size=measure.shell('wm size').strip(),
                          density=measure.shell('wm density').strip())), flush=True)
    samples = {app: [] for app in APPS}
    for run in range(args.runs):
        for i in range(len(APPS)):
            app = APPS[(run + i) % len(APPS)]
            sample = journey(app)
            samples[app].append(sample)
            print(json.dumps(dict(activity=app, run=run + 1, **sample)), flush=True)
    for app, rows in samples.items():
        medians = {key: median(row[key] for row in rows) for key in rows[0]}
        print(json.dumps(dict(activity=app, median=medians)))


if __name__ == '__main__':
    main()
