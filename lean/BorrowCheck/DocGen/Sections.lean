import BorrowCheck.BC.Defs
import BorrowCheck.BC.Proofs.Lifetime
import BorrowCheck.LLBC.Defs
import BorrowCheck.LLBCA.Defs
import BorrowCheck.LLBCA.Proofs.Subtyping
import BorrowCheck.PL.Defs

/-!
# Document structure: ordered sections

`documentSections` fixes the typst output structure: an ordered list of sections, each a
title paired with the ordered list of `@[rules ...]` judgements or `@[equations ...]`
definitions to emit under it.

The order within each section follows the hand-written Typst reference:
* the Borrow Calculus section follows `doc/BC/*.typ`;
* the LLBC section follows `doc/Proofs/llbc.typ`;
* the LLBC^α section follows `doc/Proofs/llbca.typ`;
* the PL section follows `doc/PL.typ`.
-/

namespace BorrowCheck.DocGen

open BorrowCheck Lean

/-- The ordered, sectioned table of contents for the generated typst document. -/
def documentSections : List (String × List Lean.Name) :=
  [ ("Borrow Calculus (BC)",
      [ ``BC.TyVarCopy,
        ``BC.LftLe, ``BC.LftDead,
        ``BC.Value.AllValidLifetimes, ``BC.Value.AllLiveLifetimes,
        /- `BC.SubtypeMV` is deliberately omitted: the reference only introduces
           the variance-indexed comparisons as abbreviations. `BC.SubtypeM` renders
           as two figures: the subtyping rules and, from `@[docFigure]` on, the
           additional rules for shared subtyping. -/
        ``BC.Compat, ``BC.SubtypeM, ``BC.Forgettable,
        /- `BC.ExtSubtypeV` is deliberately omitted, as `BC.SubtypeMV`. `BC.ExtSubtype`
           renders as two figures, as `BC.SubtypeM`. -/
        ``BC.ExtSubtype, ``BC.ExtForgettable,
        ``BC.Read, ``BC.Write,
        ``BC.Access,
        ``BC.Copyable, ``BC.Copy, ``BC.Value.isMoveable,
        ``BC.EvalOp, ``BC.EvalRv, ``BC.EvalStmt, ``BC.EvalBlock,
        ``BC.InSharedLoans, ``BC.PathModeTy, ``BC.InstExists,
        ``BC.Value.EndLifetimes, ``BC.Value.Endable, ``BC.Value.StrongEndLifetimes,
        ``BC.Value.HasDeadBorrow, ``BC.Value.StrongEndable,
        ``BC.DirectReorg,
        ``BC.Value.WellFormed,
        ``BC.WfVariance, ``BC.Value.InFnVars, ``BC.Value.InFnLfts,
        ``BC.SharedVariance ])
  , ("Low-Level Borrow Calculus (LLBC)",
      [ ``LLBCA.ToLLBC, ``LLBCA.EnvToLLBC, ``LLBCA.OutcomeToLLBC,
        ``LLBC.Read, ``LLBC.Write, ``LLBC.PlaceEval,
        ``LLBC.Overwritable, ``LLBC.Subtype, ``LLBC.Copy, ``LLBC.Moveable,
        ``LLBC.EvalOp, ``LLBC.EvalRv, ``LLBC.Reorg,
        ``LLBC.CallInit, ``LLBC.EvalStmt, ``LLBC.EvalBlock ])
  , ("LLBC#super[$alpha$]",
      [ ``LLBCA.Read, ``LLBCA.Write,
        ``LLBCA.PlaceEval,
        ``LLBCA.OuterSharedLoans,
        ``LLBCA.Literal.toBC,
        ``LLBCA.Value.toBC,
        ``LLBCA.Value.sharedCore,
        ``LLBCA.Value.Bindable,
        ``LLBCA.HasTypeY,
        ``LLBCA.SharedSubtypeVT,
        ``LLBCA.Subtype,
        ``LLBCA.ForgettableU, ``LLBCA.Overwritable, ``LLBCA.Copy,
        ``LLBCA.Moveable,
        ``LLBCA.EqModComp, ``LLBCA.RawRefine,
        ``LLBCA.EvalOp, ``LLBCA.EvalRv, ``LLBCA.InstExists, ``LLBCA.EvalStmt,
        ``LLBCA.EvalBlock,
        ``BC.Value.noLifetimeFor,
        ``LLBCA.Value.EndLifetimes,
        ``LLBCA.DirectEnlargeCyclicSets,
        ``LLBCA.DirectReorg, ``LLBCA.DirectReorgEnd ])
  , ("Pointer Language (PL)",
      [ ``PL.Value.Compatible, ``PL.Read, ``PL.Write,
        ``PL.StateRead, ``PL.StateWrite, ``PL.PlaceEval, ``PL.IsPointerOf,
        ``PL.EvalOp, ``PL.EvalRv,
        ``PL.EvalStmt, ``PL.EvalBlock,
        ``PL.AllocFrame, ``PL.PopFrame, ``PL.CallInit,
        ``PL.ProgramInit, ``PL.EvalProgram ]) ]

end BorrowCheck.DocGen
