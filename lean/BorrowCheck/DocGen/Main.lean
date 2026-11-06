import BorrowCheck.DocGen.Sections
import BorrowCheck.DocGen.ToTypst

/-!
# `bcdoc` executable

Loads judgements marked with `@[rules ...]` and definitions marked with
`@[equations ...]`, renders the ones listed in
`documentSections` (in that order, grouped into typst sections) to a typst document, and
writes it to `documents/bc.typ` (relative to the current working directory,
which the Makefile sets to `lean/`). Registrations live beside their
declarations; proof modules are loaded only for canonical presentation
theorems whose primitive Lean constructors do not match the reference layout.
-/

open Lean BorrowCheck.DocGen

/-- Output path for the generated typst document. -/
def outputPath : System.FilePath := "documents/bc.typ"

unsafe def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let env ← importModules
    #[{ module := `BorrowCheck.BC.Defs },
      { module := `BorrowCheck.BC.Proofs.Lifetime },
      { module := `BorrowCheck.BC.Proofs.Basic },
      { module := `BorrowCheck.LLBC.Defs },
      { module := `BorrowCheck.LLBCA.Defs },
      { module := `BorrowCheck.LLBCA.Proofs.Subtyping },
      { module := `BorrowCheck.PL.Defs },
      { module := `BorrowCheck.DocGen.Sections },
      { module := `BorrowCheck.DocGen.ToTypst }]
    {} (trustLevel := 1024) (loadExts := true)
  let coreCtx : Core.Context := { fileName := "bcdoc", fileMap := default }
  let coreState : Core.State := { env }
  let coreAction : CoreM (String × Array Name) := (renderDocument documentSections).run'
  let ((doc, warnings), _) ← coreAction.toIO coreCtx coreState
  IO.FS.createDirAll (outputPath.parent.getD ".")
  IO.FS.writeFile outputPath doc
  IO.println s!"Wrote {outputPath}"
  if !warnings.isEmpty then
    IO.eprintln s!"Warning: {warnings.size} unmapped constant(s):"
    for w in warnings do
      IO.eprintln s!"  - {w}"
