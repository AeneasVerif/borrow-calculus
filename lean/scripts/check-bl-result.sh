#!/bin/bash
# The results (Typing/ResultI.lean, BorrowCheck/Sim.lean): their statements mention no open record and their axioms
# are exactly [propext, Classical.choice, Quot.sound].
set -e
cd "$(dirname "$0")/.."
f=$(mktemp -t blresult).lean
cat > "$f" <<'LEAN'
import BorrowCheck.Sim
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut msg : Array String := #[]
  for nm in [`BorrowCheck.BL.AdequacyI.bc_sound_closed, `BorrowCheck.BL.AdequacyI.bc_sound_entry_closed,
      `BorrowCheck.BL.AdequacyI.program_eval, `BorrowCheck.Sim.program_does_not_go_wrong] do
    let some ci := env.find? nm | throwError "BL result: no {nm}"
    let bad := ci.type.getUsedConstants.filter fun c =>
      c.toString.endsWith "LawsOpenR" || c.toString.endsWith "ForgettableLawsOpen" || c.toString.endsWith "ForgClean"
    unless bad.isEmpty do throwError "BL result: the statement of {nm} mentions {bad}"
    let ax ← Lean.collectAxioms nm
    let ax := ax.qsort (·.toString < ·.toString)
    logInfo m!"{nm}: {ax}"
    unless ax == #[``Classical.choice, ``Quot.sound, ``propext].qsort (·.toString < ·.toString) do
      throwError "BL result: axioms of {nm}: {ax}"
    msg := msg.push s!"{nm.components.getLast!}"
  logInfo m!"BL result: ok ({", ".intercalate msg.toList}; axioms [propext, Classical.choice, Quot.sound])"
LEAN
out=$(lake env lean "$f" 2>&1) || { echo "$out" | tail -8; rm -f "$f"; exit 1; }
rm -f "$f"
echo "$out" | grep -E "^BorrowCheck\.|depends|: \[" || true
echo "$out" | grep -o "BL result: ok.*" || { echo "$out" | tail -5; exit 1; }
