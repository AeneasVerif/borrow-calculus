#!/bin/bash
# The fragment (Typing/FragPlaceI.lean, Typing/FragI.lean): per judgement, BC's rules, the fragment's constructors
# without / with an added condition (more premises than BC's rule), BC's rules without a constructor. Fails if
# `bc_sound_frag_closed` mentions an open record or its axioms are not the standard three.
set -e
cd "$(dirname "$0")/.."
python3 - <<'PY'
import re
def ctors(path, name):
    s = open(path).read()
    m = re.search(r'(?m)^inductive ' + re.escape(name) + r'\b.*?$', s)
    if not m: return None
    rest = s[m.end():]
    stop = re.search(r'(?m)^(?:inductive |theorem |def |end|/-!|attribute |mutual)', rest)
    body = rest[:stop.start()] if stop else rest
    out = {}
    for cm in re.finditer(r'(?ms)^  \| (?:«)?([A-Za-z0-9_]+)(?:»)? :(.*?)(?=^  \| |\Z)', body):
        txt = re.sub(r'/--.*?-/', '', cm.group(2), flags=re.S)
        out[cm.group(1)] = txt.count('→')
    return out
J = [("Ty.PlaceProj", "BorrowCheck/BC/Place.lean", "Ty.PlaceProjF", "BorrowCheck/BL/Typing/FragPlaceI.lean"),
     ("Env.PlaceProj", "BorrowCheck/BC/Place.lean", "Env.PlaceProjF", "BorrowCheck/BL/Typing/FragPlaceI.lean"),
     ("EvalOp", "BorrowCheck/BC/EvalOperand.lean", "EvalOpF", "BorrowCheck/BL/Typing/FragI.lean"),
     ("EvalRv", "BorrowCheck/BC/EvalRvalue.lean", "EvalRvF", "BorrowCheck/BL/Typing/FragI.lean"),
     ("Reorg", "BorrowCheck/BC/Reorganization.lean", "ReorgF", "BorrowCheck/BL/Typing/FragI.lean"),
     ("EvalStmt", "BorrowCheck/BC/EvalStatement.lean", "EvalStmtF", "BorrowCheck/BL/Typing/FragI.lean"),
     ("EvalBlock", "BorrowCheck/BC/EvalStatement.lean", "EvalBlockF", "BorrowCheck/BL/Typing/FragI.lean")]
print("%-14s %6s %8s %8s  %s" % ("judgement", "rules", "as-is", "cond", "no constructor"))
T = [0, 0, 0]
for bn, bp, fn, fp in J:
    b, f = ctors(bp, bn), ctors(fp, fn)
    if b is None or f is None: raise SystemExit("missing inductive " + (bn if b is None else fn))
    plain = [c for c in f if c in b and f[c] <= b[c]]
    cond = [c for c in f if c in b and f[c] > b[c]]
    miss = [c for c in b if c not in f]
    print("%-14s %6d %8d %8d  %s" % (fn, len(b), len(plain), len(cond), " ".join(miss)))
    T[0] += len(b); T[1] += len(plain); T[2] += len(cond)
print("%-14s %6d %8d %8d" % ("total", T[0], T[1], T[2]))
PY
f=$(mktemp -t blfrag).lean
cat > "$f" <<'LEAN'
import BorrowCheck.BL.Typing.AdequacyFragI
import BorrowCheck.BL.Typing.AdequacyEntryI
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut msg : Array String := #[]
  for nm in [`BorrowCheck.BL.AdequacyI.bc_sound_frag_closed, `BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed] do
    let some ci := env.find? nm | throwError "BL frag: no {nm}"
    let bad := ci.type.getUsedConstants.filter fun c =>
      c.toString.endsWith "LawsOpenR" || c.toString.endsWith "ForgettableLawsOpen" || c.toString.endsWith "ForgClean"
    unless bad.isEmpty do throwError "BL frag: the statement of {nm} mentions {bad}"
    let ax ← Lean.collectAxioms nm
    unless ax.all (· ∈ #[``propext, ``Classical.choice, ``Quot.sound]) do throwError "BL frag: axioms of {nm}: {ax}"
    msg := msg.push s!"{nm.components.getLast!}"
  logInfo m!"BL frag: ok ({msg.toList}, axioms [propext, Classical.choice, Quot.sound])"
LEAN
out=$(lake env lean "$f" 2>&1) || { echo "$out" | tail -5; rm -f "$f"; exit 1; }
rm -f "$f"
echo "$out" | grep -o "BL frag: ok.*" || { echo "$out" | tail -5; exit 1; }
