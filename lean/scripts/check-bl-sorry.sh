#!/bin/bash
# Fails if a constant of any module under BorrowCheck/BL (the corpus included) uses sorryAx, or if an axiom is declared.
# `grep sorry` does not see a `sorry` produced by elaboration.
set -e
cd "$(dirname "$0")/.."
f=$(mktemp -t blaudit).lean
find BorrowCheck/BL -name "*.lean" | sed 's/\.lean$//; s#/#.#g' | sort \
  | sed 's/^/import /' > "$f"
cat >> "$f" <<'LEAN'
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let mut n := 0
  for (nm, ci) in env.constants.toList do
    if (`BorrowCheck).isPrefixOf nm then
      n := n + 1
      if ci.getUsedConstantsAsSet.contains ``sorryAx || ci matches .axiomInfo _ then bad := bad.push nm
  if bad.isEmpty then logInfo m!"BL sorry audit: ok ({n} constants)"
  else throwError "BL sorry audit: FAILED {bad.toList.take 40}"
LEAN
out=$(lake env lean "$f" 2>&1) || { echo "$out" | tail -5; rm -f "$f"; exit 1; }
rm -f "$f"
echo "$out" | grep -o "BL sorry audit: ok ([0-9]* constants)" || { echo "$out" | tail -5; exit 1; }
