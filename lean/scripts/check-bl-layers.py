#!/usr/bin/env python3
# The layer of every file under BorrowCheck/BL and the direction of every import between them:
# a file imports its own layer and the layers above it in the README's table; the model (L3) is imported by the
# model and by adequacy (L7) only.
import os, re, sys, fnmatch
B = 'BorrowCheck/BL'
LAYERS = [
  (0, ['Spec/*']),
  (1, ['Algebra/Graded', 'Logic/World', 'Logic/WorldI', 'Logic/Timed', 'Sem/World',
       'Sem/Mem', 'Sem/MemSub', 'Sem/Crossed', 'Typing/HeapPL', 'Typing/HeapPLSub', 'Typing/EntryPL', 'Typing/CrossedPL', 'Typing/Inst',
       'Typing/Invariants', 'Typing/InvFormed', 'Typing/InvShape', 'Typing/ConLayPL', 'Typing/InvWf', 'Typing/FnLeafI']),
  (3, ['Logic/Model*', 'Logic/RegI*', 'Logic/IslandsModel']),
  (2, ['Logic/Islands*']),
  (7, ['Typing/Adequacy*I', 'Typing/FragOfBCI', 'Sem/RealI']),
  (4, ['Sem/*I', 'Sem/*Loc*', 'Sem/IslandsReal']),
  (5, ['Typing/ClockI', 'Typing/ClockReadI', 'Typing/View', 'Typing/ViewAtom', 'Typing/ClockPtrI', 'Typing/ClockCsqI', 'Typing/ClockCopyI', 'Typing/Sim', 'Typing/BCLevel', 'Typing/CallStep', 'Typing/CallStepPtr', 'Typing/SoundType', 'Typing/SoundTypeHf']),
  (8, ['Typing/FragTac/*', 'Typing/FragProg*I', 'Typing/FragTeethI', 'Typing/FragExampleI', 'Corpus/*']),
  (6, ['Typing/FieldsI*', 'Typing/Rule*I', 'Typing/CopyZI', 'Typing/FragI', 'Typing/FragNamesI', 'Typing/FragPlaceI',
       'Typing/FragSoundI', 'Typing/PlaceOracleI']),
]
def layer(m):
    for n, pats in LAYERS:
        if any(fnmatch.fnmatchcase(m, p) for p in pats): return n
    return None
mods = []
for d, _, fs in os.walk(B):
    for f in fs:
        if f.endswith('.lean'): mods.append(os.path.relpath(os.path.join(d, f), B)[:-5])
bad = 0
L = {}
for m in sorted(mods):
    L[m] = layer(m)
    if L[m] is None: print('NO LAYER:', m); bad = 1
edges = 0
for m in sorted(mods):
    for line in open(f'{B}/{m}.lean'):
        g = re.match(r'(?:public )?(?:meta )?import BorrowCheck\.BL\.(\S+)', line)
        if not g: continue
        t = g.group(1).replace('.', '/')
        if t not in L: print(f'MISSING IMPORT TARGET: {m} -> {t}'); bad = 1; continue
        if L[m] is None or L[t] is None: continue
        edges += 1
        if L[t] > L[m]: print(f'IMPORT OF A LOWER LAYER: {m} (L{L[m]}) -> {t} (L{L[t]})'); bad = 1
        elif L[t] == 3 and L[m] not in (3, 7): print(f'MODEL IMPORTED OUTSIDE ADEQUACY: {m} (L{L[m]}) -> {t}'); bad = 1
count = {}
for m in mods: count[L[m]] = count.get(L[m], 0) + 1
if bad: sys.exit(1)
print('BL layer map: ok (%d files, %d imports; %s)' % (len(mods), edges, ', '.join(f'L{k} {count[k]}' for k in sorted(k for k in count if k is not None))))
