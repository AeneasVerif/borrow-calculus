import BorrowCheck.RustGen.ToRust

/-!
# `subtype-trans` executable

Emits `subtype-trans/src/lean_facts.rs` from the Lean development: the
constructor sets, measure clauses, measure keys and dispatch arm orders that the
hand-written Rust model has to agree with.

The path is relative to the current working directory, which the `Makefile` sets
to `lean/` — the same convention `bcdoc` uses.
-/

open Lean BorrowCheck.RustGen

/-- Output path for the generated Rust facts module. -/
def outputPath : System.FilePath := "../subtype-trans/src/lean_facts.rs"

unsafe def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let env ← importModules #[{ module := `BorrowCheck.RustGen.ToRust }]
    {} (trustLevel := 1024) (loadExts := true)
  let coreCtx : Core.Context :=
    -- Unlimited: this is a batch generator, and `SubtypeT.consAdt`'s
    -- nineteen dependent fields exceed the default heartbeat budget during
    -- premise extraction.
    { fileName := "subtype-trans", fileMap := default, maxHeartbeats := 0 }
  let coreState : Core.State := { env }
  let coreAction : CoreM String := render.run'
  let (out, _) ← coreAction.toIO coreCtx coreState
  if args.contains "--check" then
    -- Enforcement mode. Deliberately does *not* go through `git diff`: the
    -- generated file is only tracked once someone commits it, and an untracked
    -- file makes `git diff --quiet` succeed vacuously — a check that passes
    -- because the thing it checks is absent is exactly the "built but not
    -- wired" failure this generator exists to avoid.
    let existing ← try IO.FS.readFile outputPath catch _ => pure ""
    if existing == out then
      IO.println s!"{outputPath} is up to date"
    else
      IO.eprintln s!"ERROR: {outputPath} is stale or missing."
      IO.eprintln "       Lean changed; run `make lean-rust` and review the diff."
      throw (IO.userError "lean_facts.rs is out of date")
  else
    IO.FS.createDirAll (outputPath.parent.getD ".")
    IO.FS.writeFile outputPath out
    IO.println s!"Wrote {outputPath}"
