#!/usr/bin/env python3
"""Critical-path analysis of the BorrowCheck import DAG.

Usage:
  python3 scripts/build_time/dag.py <log> [--path] [--slack N]
                                          [--cut Mod Imported] [--set Mod Secs]

Reads per-module times from a lake build log and the import graph from the
working tree. Reports the time-weighted critical path, per-module slack, and
lets you simulate edits — `--set` changes a module's time, `--cut` removes an
import edge — without building.
"""
import re, sys, os

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lean')


def load_times(log):
    times = {}
    for line in open(log):
        m = re.search(r'Built (BorrowCheck[\w.]*) \((\d+(?:\.\d+)?)(m?s)\)', line)
        if not m:
            continue
        name, val, unit = m.group(1), float(m.group(2)), m.group(3)
        secs = val / 1000.0 if unit == 'ms' else val
        if name.endswith(':c.o'):
            continue
        times[name] = times.get(name, 0.0) + secs
    return times


def load_imports():
    imports = {}
    for dirpath, _, files in os.walk(os.path.join(ROOT, 'BorrowCheck')):
        for f in files:
            if not f.endswith('.lean'):
                continue
            p = os.path.join(dirpath, f)
            rel = os.path.relpath(p, ROOT)[:-5].replace(os.sep, '.')
            imports[rel] = read_imports(p)
    top = os.path.join(ROOT, 'BorrowCheck.lean')
    if os.path.exists(top):
        imports['BorrowCheck'] = read_imports(top)
    return imports


def read_imports(p):
    deps = []
    for line in open(p):
        m = re.match(r'\s*(?:public )?(?:meta )?import\s+(BorrowCheck[\w.]*)', line)
        if m:
            deps.append(m.group(1))
    return deps


def finish_times(imports, times):
    memo = {}

    def cost(n):
        if n in memo:
            return memo[n]
        memo[n] = (0.0, [])
        best = (0.0, [])
        for d in imports.get(n, []):
            c = cost(d)
            if c[0] > best[0]:
                best = c
        t = times.get(n, 0.0)
        memo[n] = (best[0] + t, best[1] + [n])
        return memo[n]

    for n in list(set(imports) | set(times)):
        cost(n)
    return memo


def critical(imports, times):
    memo = finish_times(imports, times)
    top = max(memo, key=lambda n: memo[n][0])
    return memo[top][0], memo[top][1], memo


def slack(imports, times):
    """latest-start analysis: how much each module could grow before it matters"""
    memo = finish_times(imports, times)
    total = max(memo[n][0] for n in memo)
    # reverse graph
    users = {n: [] for n in memo}
    for n, ds in imports.items():
        for d in ds:
            if d in users:
                users[d].append(n)
    # latest finish
    latest = {n: None for n in memo}
    order = sorted(memo, key=lambda n: -memo[n][0])
    for n in order:
        if not users[n]:
            latest[n] = total
        else:
            latest[n] = min(latest[u] - times.get(u, 0.0) for u in users[n])
    return {n: latest[n] - memo[n][0] for n in memo}, memo, total


def main():
    log = sys.argv[1]
    args = sys.argv[2:]
    times = load_times(log)
    imports = load_imports()

    # --what-if edits
    i = 0
    while i < len(args):
        a = args[i]
        if a == '--set':          # --set Module 3.0
            times[args[i + 1]] = float(args[i + 2]); i += 3; continue
        if a == '--cut':          # --cut Module ImportedModule
            imports[args[i + 1]] = [d for d in imports[args[i + 1]] if d != args[i + 2]]
            i += 3; continue
        i += 1

    total, path, memo = critical(imports, times)
    print(f'modules with times: {len(times)}   total module work: {sum(times.values()):.1f}s')
    print(f'critical path: {total:.1f}s over {len(path)} modules')
    if '--path' in args:
        acc = 0.0
        for n in path:
            acc += times.get(n, 0.0)
            print(f'  {times.get(n,0.0):7.2f}s  (fin {acc:7.1f}s)  {n}')
    if '--slack' in args:
        k = int(args[args.index('--slack') + 1])
        sl, memo2, tot = slack(imports, times)
        print(f'\nmodules by slack (< {k}s), i.e. near-critical:')
        for n in sorted(sl, key=lambda n: sl[n]):
            if sl[n] < k:
                print(f'  slack {sl[n]:7.2f}s   t={times.get(n,0.0):6.2f}s  fin={memo2[n][0]:7.1f}s  {n}')


main()
