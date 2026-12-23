# SPDX-License-Identifier: Apache-2.0
"""Bounded breadth-first exploration by replaying guarded paths from a clean install."""

from collections import Counter, deque
from hashlib import sha256

from plan_client import canonical, require


def options(data):
    require(isinstance(data, dict) and not data.keys() - {'depth', 'max_actions', 'only'}, 'expected depth, max_actions or only')
    depth, budget = data.get('depth', 2), data.get('max_actions', 8)
    require(type(depth) is int and 1 <= depth <= 5 and type(budget) is int and 1 <= budget <= 32,
            'depth must be 1–5 and max_actions 1–32')
    only = data.get('only')
    if 'only' in data:
        require(isinstance(only, list) and 1 <= len(only) <= 64 and
                all(isinstance(x, str) and 0 < len(x.encode()) <= 1024 for x in only), 'only needs explicit labels')
    return dict(depth=depth, max_actions=budget, only=only)


def identity(nodes):
    # Include multiplicity, layout and checked/selected state but not package,
    # PID or keyboard focus. Identity means observable equality only.
    return sha256(canonical([[n['label'], n['role'], n['bounds'], n['enabled'],
                              [f for f in n['flags'] if f != 'focused']] for n in nodes])).hexdigest()


def explore(settings, probe, locate):
    states, edges, findings, indices = [], [], [], {}
    queue = deque()
    limited = False
    allow = settings['only']

    def visit(nodes, path):
        nonlocal limited
        key = identity(nodes)
        if key in indices:
            return indices[key]
        number = len(states)
        indices[key] = number
        controls = [n for n in nodes if 'clickable' in n['flags'] and n['enabled']]
        counts = Counter(n['label'] for n in controls)
        seen = set()
        depth = len(path) // 2
        states.append(dict(id=number, state=key, depth=depth, labels=[n['label'][:160] for n in nodes[:16]],
                           nodes=len(nodes), enabled_controls=len(controls)))
        for n in controls:
            label = n['label']
            if label in seen:
                continue
            seen.add(label)
            if counts[label] > 1:
                findings.append(dict(state=number, issue='ambiguous_label', label=label[:160], matches=counts[label]))
                continue
            if n['role'] not in ('Button', 'CheckBox', 'Switch') or (allow is not None and label not in allow):
                continue
            if depth >= settings['depth'] or len(label.encode()) > 1024 or len(queue) >= settings['max_actions']:
                limited = True
                continue
            queue.append((number, [*path, {'expect_state': key}, {'tap': label}]))
        return number

    start, initial = probe([{'expect_screen': True}])
    if start['status'] != 'passed':
        return dict(status=start['status'], initial=start, context=locate(start), states=[], edges=[], limited=True)
    visit(initial, [])
    while queue and len(edges) < settings['max_actions']:
        source, path = queue.popleft()
        steps = [*path, {'expect_screen': True}]
        result, nodes = probe(steps)
        status = result['status']
        label = path[-1]['tap']
        edge = dict(source=source, tap=label, target=None, status=status)
        edges.append(edge)
        # A divergent prefix gives no evidence about the requested final tap.
        if status != 'passed' and result['step'] < len(path):
            edge.update(status='unstable_prefix', step=result['step'])
            continue
        if status == 'passed':
            target = visit(nodes, path)
            edge.update(target=target, status='transition')
            if source == target:
                edge.update(status='no_observable_change', evidence='hypothesis')
                steps[-1] = {'expect_change': True}
            else:
                steps[-1] = {'expect_state': states[target]['state']}
        elif status == 'runtime_error':
            edge.update(evidence='fatal_log', faults=result['faults']['locations'])
        else:
            edge.update(evidence='unavailable')
            continue
        edge['scenario'] = dict(steps=steps)
        if edge['status'] != 'transition':
            edge['context'] = locate(result)
    return dict(status='explored', states=states, edges=edges, findings=findings, limited=limited or bool(queue),
                scope='observed_accessible_controls', initial=0)
