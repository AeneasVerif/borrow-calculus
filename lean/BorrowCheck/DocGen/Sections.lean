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
        /- `BC.SharedSubtypeV` and `BC.SubtypeV` are deliberately omitted: the
           reference only introduces them as abbreviations. -/
        ``BC.Compat, ``BC.SharedSubtype, ``BC.Subtype, ``BC.Forgettable,
        ``BC.Read, ``BC.Write,
        ``BC.Access,
        ``BC.Copyable, ``BC.Copy, ``BC.Value.isMoveable,
        ``BC.EvalOp, ``BC.Value.CallableAt, ``BC.EvalRv, ``BC.EvalStmt, ``BC.EvalBlock,
        ``BC.Value.EndLifetimes, ``BC.Value.Endable, ``BC.Value.StrongEndLifetimes,
        ``BC.Value.HasDeadBorrow, ``BC.Value.StrongEndable,
        ``BC.DirectReorg,
        ``BC.Value.WellFormed,
        ``BC.WfVariance ])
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
        ``LLBCA.SharedSubtypeVTP,
        ``LLBCA.Subtype,
        ``LLBCA.ForgettablePol, ``LLBCA.Overwritable, ``LLBCA.Copy,
        ``LLBCA.Moveable,
        ``LLBCA.EqModComp, ``LLBCA.RawRefine,
        ``LLBCA.PureType,
        ``LLBCA.GuardedTyVar,
        ``LLBCA.PosLifetime,
        ``LLBCA.PosOccurrence,
        ``LLBCA.Safe,
        /- `LLBCA.SubtypeMixedV` and `LLBCA.SharedSubtypeMixedV` are deliberately
           omitted: the reference only introduces them as abbreviations. -/
        ``LLBCA.SubtypeMixed, ``LLBCA.ForgettableMixed, ``LLBCA.SharedSubtypeMixed,
        ``LLBCA.EvalOp, ``LLBCA.EvalRv, ``LLBCA.EvalStmt, ``LLBCA.EvalBlock,
        ``BC.Value.noLifetimeFor,
        ``LLBCA.Value.EndLifetimes,
        ``LLBCA.DirectEnlargeCyclicSets,
        ``LLBCA.DirectReorg, ``LLBCA.DirectReorgEnd ])
  , ("Pointer Language (PL)",
      [ ``PL.Value.Compatible, ``PL.Read, ``PL.Write,
        ``PL.StateRead, ``PL.StateWrite, ``PL.PlaceEval, ``PL.IsPointerOf,
        ``PL.EvalOp, ``PL.EvalRv,
        ``PL.EvalStmt, ``PL.EvalBlock,
        ``PL.AllocFrame, ``PL.PopFrame, ``PL.CallInit ]) ]

end BorrowCheck.DocGen
