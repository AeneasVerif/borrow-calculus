#!/usr/bin/env python3
"""Profile a list of modules and rank them by leaf tactic time.

usage: python3 scripts/build_time/profsweep.py <Mod.Name> [...]
"""
import os, re, subprocess, sys, collections
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lean')


def prof(mod):
    f = os.path.join('BorrowCheck', *mod.split('.')[1:]) + '.lean'
    if not os.path.exists(os.path.join(ROOT, f)):
        return mod, 0.0, []
    r = subprocess.run(['lake', 'env', 'lean', '-Dtrace.profiler=true',
                        '-Dtrace.profiler.threshold=25', f],
                       cwd=ROOT, capture_output=True, text=True)
    rows = []
    for line in (r.stdout + r.stderr).split('\n'):
        m = re.match(r'^(\s*)\[([\w.]+)\] \[(\d+\.\d+)\] (.*)$', line)
        if m:
            rows.append((len(m.group(1)), m.group(2), float(m.group(3)), m.group(4)[:60]))
    agg = collections.Counter(); cnt = collections.Counter()
    for j, (d, cat, t, msg) in enumerate(rows):
        nxt = rows[j + 1][0] if j + 1 < len(rows) else -1
        if nxt <= d:
            key = cat if cat != 'Elab.step' else 'step: ' + re.sub(r'\s+', ' ', msg.replace('✅️', '').strip())[:45]
            agg[key] += t; cnt[key] += 1
    return mod, sum(agg.values()), agg.most_common(4)


mods = sys.argv[1:]
res = []
with ThreadPoolExecutor(max_workers=4) as ex:
    for r in ex.map(prof, mods):
        res.append(r)
res.sort(key=lambda x: -x[1])
for mod, tot, top in res:
    if tot < 0.8:
        continue
    print(f'{tot:7.2f}s  {mod}')
    for k, v in top:
        print(f'           {v:6.2f}s  n={cnt if False else ""}{k}')
