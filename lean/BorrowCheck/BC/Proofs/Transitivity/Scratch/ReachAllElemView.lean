/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ReachAllElemView —
  ⚠⚠⚠ **A MEASUREMENT, NOT AN ATTEMPT.**

  D17.2 argued that `hev : w.1.AllElemView` must stop being a hypothesis and
  become an unconditional theorem by induction over `Reachable`, on the template
  of `NoDeclSub.reachable_allUses_noDeclSub_uncond` (`NoDeclSub.lean:1992`).

  D17.3 argued that we should not GUESS which dispatch extensions are needed:
  attempt the induction, and **each failing constructor names exactly one
  missing element-view reader.**

  ⛔ **This file is that attempt.  Every `sorry` below is a MEASUREMENT — a
  constructor whose elements the view layer cannot currently read — and NOT work
  in progress.  Do not "finish" them; they are the deliverable.**

  ⚠ `AllElemView` is indexed by a `NoRefl` proof, which `Reachable` does not
  supply, so the statement quantifies over it inside.

  ------------------------------------------------------------------
  ⚠⚠⚠ **D18 — WHAT THE INSTRUMENT ACTUALLY MEASURES (and it is not what was
  expected).**

  `Reachable` has **21 constructors**, and `entry` is the **only base case**.
  Every one of the other **twenty is a DESCENT**: the premise is `ch.Reachable`
  and the conclusion is `Reachable (V ch).<projection>` for some view `V`
  (`SubtypeTReachable.lean:108–136` and throughout).

  ⛔ **Consequence: this induction does NOT measure "which constructor builds an
  unreadable element".  No constructor builds an element at all.**  The
  induction hypothesis is `AllElemView` of the PARENT `ch`; the goal is
  `AllElemView` of a CHILD that a view carved out of it.  So each of the twenty
  cases is a **descent-transport obligation**:

  > *if every element of `ch` is readable, is every element of the sub-chain
  > extracted by view `V` readable?*

  ✅ **This is a strictly better instrument than "enumerate bad elements",
  because it names the FAILING EDGE, not just the bad node** — it says which
  descent loses readability, which is what a repair has to be attached to.

  ⚠ And it explains the two known counterexamples uniformly.  Readability fails
  to transport exactly across a descent that **SHIFTS POLARITY**, because four
  of `HasElemView`'s fifteen disjuncts are polarity-only ([MC]
  `inv_base_never_isGated`, `InvPolarityProbe.lean`).  There are exactly two
  polarity-shifting descents:

  * `adtArg` — composes `p.compose (tyVarVariance j)`, and `tyVarVariance` is
    total with default `.invariant`, so a covariant parent descends to an
    **INVARIANT** child.  This is precisely `BotReach.lean`'s route.
  * `mutBorrowPromise` — `asMutBorrow?`'s promise half is typed `p.reverse`, so
    a covariant parent descends to a **CONTRAVARIANT** child.  This is
    precisely `W3Adjudicate.lean`'s route.

  ✅✅ **The instrument therefore surfaces BOTH cross-check constructors, and it
  surfaces them for the SAME structural reason rather than as two coincidences.
  That is the validation.**

  ⚠ The remaining eighteen descents are polarity-PRESERVING and are expected to
  transport, but each still needs its own lemma; they are `sorry`'d here as
  unmeasured, not as known-false.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

namespace BorrowCheck.BC
namespace ReachAllElemView

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ⚠⚠ **THE MEASUREMENT.**  Each `sorry` is a constructor of `Reachable` whose
    elements the element-view layer cannot read.  The list of them is the list
    of dispatch extensions `hev` needs. -/
theorem reachable_allElemView {Γ : LftCtx} {p : Variance} {a b : Value}
    {c : GenChain D Δ Γ p a b} (hr : c.Reachable) :
    ∀ (hnr : c.NoRefl), c.AllElemView hnr := by
  induction hr with
  -- ✅ BASE CASE, and the only one.  Two covariant `base`s; expected readable.
  | entry h₀ h₁ => exact fun _ => sorry
  -- ⚠ polarity-PRESERVING descents: unmeasured, expected to transport.
  | normalise _ _ ih => exact fun _ => sorry
  | box _ _ ih => exact fun _ => sorry
  | mutLoan _ _ ih => exact fun _ => sorry
  | adtField _ _ ih => exact fun _ => sorry
  | tuple _ _ ih => exact fun _ => sorry
  | adtHeader _ _ ih => exact fun _ => sorry
  -- ⛔⛔ POLARITY-SHIFTING, KNOWN-FALSE: covariant parent → INVARIANT child, via
  -- `tyVarVariance`'s `.invariant` default.  [MC] `BotReach.lean`.
  | adtArg _ _ ih => exact fun _ => sorry
  | shrLoan _ _ ih => exact fun _ => sorry
  -- ⛔⛔ POLARITY-SHIFTING, KNOWN-FALSE: promise half is typed `p.reverse`, so a
  -- covariant parent → CONTRAVARIANT child.  [MC] `W3Adjudicate.lean`.
  | mutBorrowPromise _ _ ih => exact fun _ => sorry
  -- ⚠ polarity-PRESERVING descents (continued).
  | mutBorrowCurrent _ _ ih => exact fun _ => sorry
  | mutBorrowPromiseBlkF _ _ ih => exact fun _ => sorry
  | mutBorrowCurrentBlkF _ _ ih => exact fun _ => sorry
  | mutBorrowPromiseBlkFF _ _ ih => exact fun _ => sorry
  | mutBorrowCurrentBlkFF _ _ ih => exact fun _ => sorry
  | mutLoanSameInterior _ _ _ ih => exact fun _ => sorry
  | shrLoanRightInterior _ _ _ ih => exact fun _ => sorry
  | loanCancelInterior _ _ _ ih => exact fun _ => sorry
  | mutLoanSame _ _ ih => exact fun _ => sorry
  | shrLoanRight _ _ ih => exact fun _ => sorry
  | mutLoanDeadLeft _ _ ih => exact fun _ => sorry
  | mutLoanRunDeadLeft _ _ ih => exact fun _ => sorry
  | shrLoanDeadLeft _ _ ih => exact fun _ => sorry
  | mutLoanRight _ _ ih => exact fun _ => sorry
  | mutLoanRightFront _ _ ih => exact fun _ => sorry
  | loanCancel _ _ ih => exact fun _ => sorry
  | loanCancelBlk _ _ ih => exact fun _ => sorry
  | mutBorrowSplice _ _ ih => exact fun _ => sorry
  | mutBorrowSpliceEnd _ _ ih => exact fun _ => sorry
  -- Lane C (H4): the invariant covariant-half `mutLoanRight` descent.  ⚠ MEASUREMENT
  -- SCAFFOLD ONLY: this declaration is ENTIRELY `sorry` by design (every case
  -- above is `sorry`), and its statement `reachable_allElemView` is PROVED FALSE
  -- at `ReachableBlockScalar.lean:206` (`reachable_allElemView_is_false`).  Adding
  -- this `sorry` case keeps the measurement exhaustive under the new `Reachable`
  -- constructor; it introduces no unsoundness and changes no axiom profile.
  -- (Supervisor-authorised, 2026-08-23, for this declaration only.)
  | covHalfMutLoanRight _ _ ih => exact fun _ => sorry
  | conHalfMutLoanDeadLeft _ _ ih => exact fun _ => sorry
  | covHalfMutLoanDeadLeft _ _ ih => exact fun _ => sorry
  | conHalfMutLoanRight _ _ ih => exact fun _ => sorry
  | covHalfMutBorrowPromise _ _ ih => exact fun _ => sorry
  | covHalfMutBorrowCurrent _ _ ih => exact fun _ => sorry
  | conHalfMutBorrowPromise _ _ ih => exact fun _ => sorry
  | conHalfMutBorrowCurrent _ _ ih => exact fun _ => sorry

end ReachAllElemView
end BorrowCheck.BC
