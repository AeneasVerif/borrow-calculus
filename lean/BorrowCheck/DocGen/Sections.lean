import BorrowCheck.BC.Defs
import BorrowCheck.BC.Proofs.Lifetime
import BorrowCheck.BC.Proofs.Basic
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

/- The reference presents the lifetime constraints in two figures: the rules of
   `Γ ⊢ α? ≤ β?` (Lft-Refl, Lft-Assum, Lft-Trans, Lft-Eq), then the direct
   deadness cases (`BC.LftDead`) together with Lft-Dead-Le. Lft-Eq
   (`BC.lftEqRule`, `BC/Proofs/Basic.lean`, an import, hence merged first) is
   inserted after Lft-Trans; the deadness rules are merged after Lft-Eq, before
   Lft-Dead-Le, and start the second figure. -/
attribute [rules_ext LftLe "Lft" 4] BC.LftDead
attribute [docFigure "Direct deadness cases and lifetime comparison"] BC.LftDead.dead

/- `LLBCA.accumulatedLoanSet Λ vs i`: the loan set of step `i` of
   `subtyped_val_sequence` (Subtype-VirtualMutableLoan-Dead-Left, inlined). -/
attribute [typst "paccloans" [true, true, true] false] LLBCA.accumulatedLoanSet

/-- The ordered, sectioned table of contents for the generated typst document. -/
def documentSections : List (String × List Lean.Name) :=
  [ ("Borrow Calculus (BC)",
      [ ``BC.TyVarCopy,
        ``BC.LftLe,
        /- `BC.SubtypeMV` is deliberately omitted: the reference only introduces
           the variance-indexed comparisons as abbreviations. `BC.SubtypeM` renders
           as two figures: the subtyping rules and, from `@[docFigure]` on, the
           additional rules for shared subtyping. -/
        ``BC.Compat, ``BC.SubtypeM, ``BC.Forgettable,
        ``BC.Ty.Read, ``BC.Ty.Write,
        ``BC.Ty.PlaceProj,
        ``BC.Copyable, ``BC.Copy, ``BC.Ty.Moveable,
        ``BC.EvalOp, ``BC.EvalRv, ``BC.EvalStmt, ``BC.EvalBlock, ``BC.NoShared,
        ``BC.Ty.EndLifetimes, ``BC.Ty.Endable, ``BC.Ty.StrongEndLifetimes,
        ``BC.Ty.HasDeadBorrow, ``BC.Ty.StrongEndable,
        ``BC.Fold, ``BC.NoBorrowLoanPath, ``BC.Reorg,
        ``BC.Ty.WellFormed,
        ``BC.WfVariance, ``BC.Ty.FnVars ])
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
        ``LLBCA.SharedSubtypeVT,
        ``LLBCA.Subtype,
        ``LLBCA.Forgettable, ``LLBCA.Overwritable, ``LLBCA.Copy,
        ``LLBCA.Moveable,
        ``LLBCA.EqModComp, ``LLBCA.RawRefine,
        ``LLBCA.EvalOp, ``LLBCA.EvalRv, ``LLBCA.EvalStmt, ``LLBCA.EvalBlock,
        ``BC.Ty.NoLifetimeFor,
        ``LLBCA.Value.EndLifetimes,
        ``LLBCA.DirectEnlargeCyclicSets,
        ``LLBCA.FoldValue,
        ``LLBCA.Reorg, ``LLBCA.DirectReorgEnd ])
  , ("Pointer Language (PL)",
      [ ``PL.Value.Compatible, ``PL.Read, ``PL.Write,
        ``PL.StateRead, ``PL.StateWrite, ``PL.PlaceEval, ``PL.IsPointerOf,
        ``PL.EvalOp, ``PL.EvalRv,
        ``PL.EvalStmt, ``PL.EvalBlock,
        ``PL.AllocFrame, ``PL.PopFrame, ``PL.CallInit,
        ``PL.ProgramInit, ``PL.EvalProgram ]) ]

end BorrowCheck.DocGen
