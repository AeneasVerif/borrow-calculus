#!/usr/bin/env python3
"""For one import edge, report *what* the importer actually uses from it.

usage: python3 scripts/build_time/edgeuse.py <Importer.Module> <Imported.Module>

Removes the import, type-checks, extracts the names Lean then cannot find, and
locates the module that declares each one. A short list whose names all live in
an earlier module means the edge can be narrowed.
"""
import os, re, subprocess, sys, collections

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lean')


def path_of(mod):
    return os.path.join('BorrowCheck', *mod.split('.')[1:]) + '.lean'


def declaring_module(name):
    """crude but effective: grep for a declaration of the last component"""
    short = name.split('.')[-1]
    hits = []
    pat = re.compile(r'^\s*(?:private |protected |@\[[^\]]*\]\s*)*'
                     r'(theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+'
                     + r'[\w.]*' + re.escape(short) + r'\b')
    for dirpath, _, files in os.walk(os.path.join(ROOT, 'BorrowCheck')):
        for f in files:
            if not f.endswith('.lean'):
                continue
            p = os.path.join(dirpath, f)
            for line in open(p):
                if pat.match(line):
                    rel = os.path.relpath(p, ROOT)[:-5].replace(os.sep, '.')
                    hits.append(rel)
                    break
    return hits


imp_mod = sys.argv[2]
f = path_of(sys.argv[1])
p = os.path.join(ROOT, f)
orig = open(p).read()
open(p, 'w').write(re.sub(r'^(?:public )?(?:meta )?import ' + re.escape(imp_mod) + r'\n', '', orig,
                          count=1, flags=re.M))
r = subprocess.run(['lake', 'env', 'lean', f], cwd=ROOT, capture_output=True, text=True)
open(p, 'w').write(orig)
out = r.stdout + r.stderr
if not out.strip():
    print(f'UNUSED: {sys.argv[1]} does not need {imp_mod}')
    sys.exit()
names = collections.Counter()
for m in re.finditer(r"[Uu]nknown (?:identifier|constant) '([\w.✝]+)'", out):
    names[m.group(1)] += 1
for m in re.finditer(r"environment does not contain `([\w.]+)`", out):
    names[m.group(1)] += 1
for m in re.finditer(r"[Uu]nknown constant `([\w.]+)`", out):
    names[m.group(1)] += 1
print(f'{sys.argv[1]}  ->  {imp_mod}: {len(names)} distinct names used')
for n, c in names.most_common():
    print(f'  {c:3d}x  {n}   [{", ".join(declaring_module(n)) or "?"}]')
other = [l for l in out.split('\n') if 'error' in l and 'unknown' not in l.lower()
         and 'does not contain' not in l]
if other:
    print(f'  ...plus {len(other)} other errors, e.g.: {other[0][:150]}')
