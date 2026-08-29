#!/usr/bin/env python3
"""Find import edges that are not needed by the importing module.

usage: python3 scripts/build_time/deadimports.py <Mod.Name> [...]
Each module's imports are removed one at a time and the file is type-checked;
edges whose removal leaves the file clean are reported (they still have to be
validated by a full build, since downstream modules may rely on re-export).
"""
import os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lean')


def path_of(mod):
    return os.path.join('BorrowCheck', *mod.split('.')[1:]) + '.lean'


def scan(mod):
    f = path_of(mod)
    p = os.path.join(ROOT, f)
    if not os.path.exists(p):
        return []
    orig = open(p).read()
    imps = re.findall(r'^(?:public )?(?:meta )?import (BorrowCheck[\w.]*)$', orig, re.M)
    out = []
    for imp in imps:
        stripped = re.sub(r'^(?:public )?(?:meta )?import ' + re.escape(imp) + r'\n', '', orig, count=1, flags=re.M)
        open(p, 'w').write(stripped)
        r = subprocess.run(['lake', 'env', 'lean', f], cwd=ROOT,
                           capture_output=True, text=True)
        if not (r.stdout + r.stderr).strip():
            out.append((mod, imp))
        open(p, 'w').write(orig)
    return out


mods = sys.argv[1:]
with ThreadPoolExecutor(max_workers=6) as ex:
    for res in ex.map(scan, mods):
        for mod, imp in res:
            print(f'UNUSED  {mod}  -/->  {imp}', flush=True)
