/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Reach —
  ⭐ laneBlock1's FOURTH working module (UNREGISTERED — do not add to `Scratch.lean`).

  ⭐⭐ THE decisive block-1 question: **is a `subst`-over-`.mutBorrow` block ever in a
  reachable normalisation output `s.w.1`?**  (Option (a) — the only path compatible
  with the pinned `V := Block1Empty.blockView` and `Residual.HevQuantN ∧ h3 ∧ h4 ⟹
  trans`; option (b), a new `composeMutBorrowBlk` arm, changes `AdmittedState.Covered`.)

  This module settles the **"survives normalisation"** half, machine-checked and
  `sorry`-free: NO normalisation pass eliminates a `subst`@`.mutBorrow`.
  * `handOut?` — the pass that removes `subst` blocks — fires ONLY on
    `subst`@`.var`/`.lit`/`.bot` (`Step/Normalise.lean:200`, then catch-all `none`);
    a `.mutBorrow` payload hits the catch-all ⇒ `substMutBorrow_handOut_none`.
  * `isRefl?` — a `subst` is not a reflexivity ⇒ survives `dropRefls`.
  * `pushFlip?` — a `subst` is not a `flip`/`both` redex ⇒ survives `pushFlipStep`.
  ⇒ `single_substMutBorrow_normal`: the block IS `Normal` (and `NoRefl`, `FlipFree`).

  Combined with `Block1Residue.substMutBorrow_hasElemViewQWide` (only the *widened*
  view reads it) and the machine-verified repoint-impossibility (fourth pass), this
  shows the block is a **stuck terminal**: born at a well-formed `.mutBorrow` ADT
  field (`WfVariance-MutBorrow`, `Step/Adt.lean:1650`), un-decomposable by the strict
  `asMutBorrow?` family, and eliminated by NO normalisation pass. ⇒ if any reachable
  composition descends into a `.mutBorrow` field, the block IS in `s.w.1`.

  ⚠ The ONE remaining gap to a full **REACHABLE** verdict is a concrete end-to-end
  `Reachable` witness (a `DeclCtx` with a `.mutBorrow` constructor field + a reachable
  composition). See `reports/report-laneBlock1-empty.md` (fifth pass) for the verdict
  and the smallest settling statement.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Residue

namespace BorrowCheck.BC
namespace Block1Reach

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §F — a `subst`@`.mutBorrow` block survives every normalisation pass -/

/-- ⭐ **`handOut?` does NOT fire on a `subst`@`.mutBorrow`.**  Its `subst` arms
    match only `.var`/`.lit`/`.bot`; a `.mutBorrow` payload hits the catch-all
    `| _ => none`. ⇒ the pass that removes `subst` blocks leaves this one. -/
theorem substMutBorrow_handOut_none {p : Variance} (T_d : TypeDecl)
    (α : Option Lifetime) (σp σc : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (hv hwf har hα hτsh hok ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow α σp σc)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).handOut? = none := rfl

/-- ⭐ **Hence a single `subst`@`.mutBorrow` chain is `Normal`.**  It is not
    eliminated by the `handOut` normalisation pass. -/
theorem single_substMutBorrow_normal {p : Variance} (T_d : TypeDecl)
    (α : Option Lifetime) (σp σc : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (hv hwf har hα hτsh hok ps) :
    (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow α σp σc) αs αs' τs τs' hv hwf har hα hτsh hok ps)).Normal :=
  substMutBorrow_handOut_none T_d α σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps

/-- ⭐ **`pushFlip?` does NOT fire on a `subst`@`.mutBorrow`** (a `subst` is not a
    `flip`/`both` redex) ⇒ it survives the `pushFlipStep` pass; the single chain is
    `FlipFree`. -/
theorem single_substMutBorrow_flipFree {p : Variance} (T_d : TypeDecl)
    (α : Option Lifetime) (σp σc : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (hv hwf har hα hτsh hok ps) :
    (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow α σp σc) αs αs' τs τs' hv hwf har hα hτsh hok ps)).FlipFree := by
  rfl

/-- ⭐ **`isRefl?` does NOT fire on a `subst`** (`Gen.isRefl?`'s `subst` arm is
    `none`, `Step/Normalise.lean:494`) ⇒ it survives `dropRefls`; the single chain
    is `NoRefl`. -/
theorem single_substMutBorrow_noRefl {p : Variance} (T_d : TypeDecl)
    (α : Option Lifetime) (σp σc : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (hv hwf har hα hτsh hok ps) :
    (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow α σp σc) αs αs' τs τs' hv hwf har hα hτsh hok ps)).NoRefl := rfl

/-- ⭐ **A `subst` is `declSub`-free** (`Gen.Uses (.subst …) NDS = NDS.subst = True`)
    ⇒ the single chain satisfies `AllUses NDS`, the reachability certificate. -/
theorem single_substMutBorrow_allUses_nds {p : Variance} (T_d : TypeDecl)
    (α : Option Lifetime) (σp σc : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (hv hwf har hα hτsh hok ps) :
    (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow α σp σc) αs αs' τs τs' hv hwf har hα hτsh hok ps)).AllUses
      NoDeclSub.NDS := trivial

/-! # §G — ⭐⭐ THE REUSABLE HEADLINE (for `laneBlock23`'s `GapArm19` and any
    `HevQuantN`-residue consumer): a `subst`@`.mutBorrow` single chain satisfies
    **every** normalisation certificate `s.w.1` carries. -/

/-- ⭐⭐ **A `subst`@`.mutBorrow` chain is a legitimate normalisation-output shape.**
    It satisfies all four certificates `Block1Empty` established for `s.w.1`
    (`Normal`, `NoRefl`, `FlipFree`, `AllUses NDS`) — so no normalisation invariant
    excludes it. This is the standalone shape fact the `[gate, subst/both]`
    adjacency of `GapArm19` (and `HevQuantN`'s `subst` residue) can consume:
    the `subst` side's stuck case is *not* ruled out by any certificate. -/
theorem single_substMutBorrow_all_certificates {p : Variance} (T_d : TypeDecl)
    (α : Option Lifetime) (σp σc : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (hv hwf har hα hτsh hok ps) :
    let c := GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow α σp σc) αs αs' τs τs' hv hwf har hα hτsh hok ps)
    c.Normal ∧ c.NoRefl ∧ c.FlipFree ∧ c.AllUses NoDeclSub.NDS :=
  ⟨single_substMutBorrow_normal T_d α σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps,
   single_substMutBorrow_noRefl T_d α σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps,
   single_substMutBorrow_flipFree T_d α σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps,
   single_substMutBorrow_allUses_nds T_d α σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps⟩

/-- ⭐ **The shipped mutBorrow view declines the block** — the 6th disjunct of
    `Gen.HasElemView` (`asMutBorrowB?`) is `none` on it (`Gen.asMutBorrowBlk?_fires_on_block`).
    Standalone form of the "stuck / un-read by shipped views" fact, for reuse. -/
theorem substMutBorrow_asMutBorrowB_none {p : Variance} (T_d : TypeDecl)
    (β₀ : Option Lifetime) (σp σc : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (hv hwf har hα hτsh hok ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).asMutBorrowB? = none :=
  (Gen.asMutBorrowBlk?_fires_on_block T_d β₀ σp σc αs αs' τs τs'
    hv hwf har hα hτsh hok ps).1

end Block1Reach
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1Reach.substMutBorrow_handOut_none
#print axioms BorrowCheck.BC.Block1Reach.single_substMutBorrow_normal
#print axioms BorrowCheck.BC.Block1Reach.single_substMutBorrow_flipFree
#print axioms BorrowCheck.BC.Block1Reach.single_substMutBorrow_noRefl
#print axioms BorrowCheck.BC.Block1Reach.single_substMutBorrow_allUses_nds
#print axioms BorrowCheck.BC.Block1Reach.single_substMutBorrow_all_certificates
#print axioms BorrowCheck.BC.Block1Reach.substMutBorrow_asMutBorrowB_none
-- ⭐ wrap-exercising positive control (defect 7).
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
