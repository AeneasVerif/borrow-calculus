import BorrowCheck.DocGen.Mappings
import BorrowCheck.DocGen.MappingsLLBCA
import BorrowCheck.DocGen.Figures
import BorrowCheck.DocGen.FiguresLLBCA
import BorrowCheck.DocGen.Sections
import BorrowCheck.DocGen.ToTypst

/-!
# `bcdoc` executable

Loads all inductives marked with `@[rules ...]`, renders the ones listed in
`documentSections` (in that order, grouped into typst sections) to a typst document, and
writes it to `documents/bc.typ` (relative to the current working directory, which the
Makefile sets to `lean/`). Only depends on the BC and LLBC^α definitions, not the proofs.
-/

open Lean BorrowCheck.DocGen

/-- Output path for the generated typst document. -/
def outputPath : System.FilePath := "documents/bc.typ"

unsafe def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let env ← importModules
    #[{ module := `BorrowCheck.DocGen.Mappings }, { module := `BorrowCheck.DocGen.MappingsLLBCA },
      { module := `BorrowCheck.DocGen.Figures }, { module := `BorrowCheck.DocGen.FiguresLLBCA },
      { module := `BorrowCheck.DocGen.Sections }, { module := `BorrowCheck.DocGen.ToTypst }]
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
