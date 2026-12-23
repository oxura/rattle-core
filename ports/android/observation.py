# SPDX-License-Identifier: Apache-2.0
"""Opt-in, ephemeral comparisons of one Android checkpoint on one transport."""

from hashlib import sha256
import re
import struct
import subprocess

import agent_device as device
from plan_client import require


def validate(options, steps):
    limits = {'step', 'max_changed_tiles', 'max_launch_delta_ms', 'max_pss_delta_kib'}
    require(isinstance(options, dict) and not options.keys() - limits, 'unknown audit option')
    require(all(type(n) is int and n >= 0 for n in options.values()) and options.get('step', 0) < len(steps)
            and options.get('max_changed_tiles', 0) <= 64, 'invalid audit checkpoint or budget')


def tiles(raw, box):
    # Same RGBA layout as bench/measure.py. Cover the app's accessibility
    # bounds, not the system clock. Do not persist or transmit screen pixels.
    if len(raw) < 12:
        return None
    width, height, fmt = struct.unpack_from('<III', raw)
    offset = len(raw) - width * height * 4
    left, top, right, bottom = box
    if (fmt != 1 or offset not in (12, 16) or not 0 <= left < right <= width or not 0 <= top < bottom <= height
            or right - left < 8 or bottom - top < 8):
        return None
    data = memoryview(raw)[offset:]
    xs = [(left + i * (right-left) // 8) * 4 for i in range(9)]
    ys = [top + i * (bottom-top) // 8 for i in range(9)]
    result = []
    for y in range(8):
        for x in range(8):
            digest = sha256()
            for row in range(ys[y] * width * 4, ys[y+1] * width * 4, width * 4):
                digest.update(data[row + xs[x]:row + xs[x+1]])
            result.append(digest.digest())
    return result


def sample(adb, package, nodes, launch, step):
    pid = device.foreground(adb, package)
    left, top, right, bottom = zip(*(node['bounds'] for node in nodes))
    box = [min(left), min(top), max(right), max(bottom)]
    frames = [tiles(subprocess.check_output([*adb, 'exec-out', 'screencap'], timeout=10), box) for _ in range(2)]
    require(device.foreground(adb, package) == pid, 'process changed during screen capture')
    # Only stable tiles are comparable. A missing sample is never a zero.
    stable = [a if a == b else None for a, b in zip(*frames)] if all(frames) else []
    memory = device.shell(adb, f'dumpsys meminfo {package}')
    pss = re.search(r'TOTAL PSS:\s+(\d+)', memory)
    elapsed = re.search(r'^TotalTime: (\d+)', launch, re.M)
    return dict(step=step, bounds=box, stable_tiles=sum(t is not None for t in stable),
                launch_ms=int(elapsed[1]) if elapsed else None, pss_kib=int(pss[1]) if pss else None), stable


def compare(base, candidate, budgets):
    before, grid = base
    after, other = candidate
    values = {}
    for key in ('launch_ms', 'pss_kib'):
        a, b = before.get(key), after.get(key)
        metric, unit = key.split('_')
        values[f'{metric}_delta_{unit}'] = None if a is None or b is None else b - a
    comparable = []
    if before.get('bounds') == after.get('bounds') and before.get('step') == after.get('step'):
        comparable = [i for i, (a, b) in enumerate(zip(grid, other)) if a is not None and b is not None]
    changed = [i for i in comparable if grid[i] != other[i]]
    values['changed_tiles'] = len(changed) if comparable else None
    exceeded, missing = [], []
    for limit, budget in budgets.items():
        if limit == 'step':
            continue
        name = limit.removeprefix('max_')
        if values[name] is not None and values[name] > budget:
            exceeded.append(name)
        elif values[name] is None or (name == 'changed_tiles' and len(comparable) != 64):
            missing.append(name)
    status = 'over_budget' if exceeded else 'inconclusive' if missing else 'within_budget' if budgets.keys() - {'step'} else 'observed'
    return dict(status=status, **values, comparable_tiles=len(comparable), changed_indices=changed,
                exceeded=exceeded, incomplete=missing)
