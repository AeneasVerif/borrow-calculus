import BorrowCheck.BC.Proofs.Transitivity

/-! Throwaway: dump every declaration name known to the environment, so the
    phantom-citation audit can distinguish "does not exist" from "exists in
    Mathlib / core". Deleted after use. -/

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut out : Array String := #[]
  for (n, _) in env.constants.toList do
    if !n.isInternal then out := out.push n.toString
  IO.FS.writeFile "phantom-audit-decls.txt" (String.intercalate "\n" out.toList)
  Lean.logInfo s!"wrote {out.size} names"
