/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RBorrowPeel —
  ⭐ laneIntegrate module (UNREGISTERED — do not add to `Scratch.lean`; tell the
  supervisor to register `BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RBorrowPeel`).

  ⭐⭐ **`GapHeadBorrow` — the arms-7/8 head peel, the borrow analogue of
  `Block1Arm.GapHeadStructural` (arms 1–6).**

  `Block1Arm.GapHeadStructural` (`Block1Arm.lean:79`) peels the six structural
  congruence heads — `composeBox`, `composeTuple`, `composeAdt`, `composeField`,
  `composeMutLoan`, `composeShrLoan` — off `AdmittedState.Covered` by pure
  re-injection into the raw 19-way disjunction (`FallThrough.lean:570`).  The two
  **borrow** congruence heads — `composeMutBorrow` (disjunct 7) and
  `composeShrBorrow` (disjunct 8) — were left out.  This module adds them, again
  by pure re-injection, so it is landable **without touching `AdmittedState.Covered`**.

  ⭐ Consequence: `GapHeadStructural ∨ GapHeadBorrow` peels **all seven congruence
  heads** (every `IsCmp` element, `elem_quintichotomy`).  What remains in
  `H4RResidueBorrow` is precisely the states whose head is a loan **intro**
  (`composeMutLoanSame`/`composeShrLoanRight`), a loan **elim**
  (`composeMutLoanDeadLeft`/`composeShrLoanDeadLeft`), or **mutLoanRight**
  (`composeMutLoanRight`/`composeMutLoanRightContra`) — the arms 9–14 whose firing
  is a `rec`/transport question (tied to `composeFuel`), not a structural one.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RReduce

namespace BorrowCheck.BC
namespace H4RBorrowPeel

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ⭐ **`GapHeadBorrow`** — an admitted state served by one of the two **borrow**
    congruence arms (`composeMutBorrow` = disjunct 7, `composeShrBorrow` =
    disjunct 8 of `AdmittedState.Covered`).  The borrow analogue of
    `Block1Arm.GapHeadStructural`. -/
def GapHeadBorrow (s : AdmittedState D Δ) : Prop :=
  (composeMutBorrow s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeShrBorrow s.hD s.hwa s.c s.w).isSome = true

/-- ✅ **`GapHeadBorrow → Covered`** — a borrow head serves the whole state; the
    tail never needs to be viewable.  Pure re-injection into the raw 19-way
    disjunction (arm 7 at depth 6, arm 8 at depth 7), so it is landable without
    touching `AdmittedState.Covered`. -/
theorem covered_of_gapHeadBorrow (s : AdmittedState D Δ)
    (h : GapHeadBorrow s) : s.Covered := by
  rcases h with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))

/-- ⭐ **`GapHeadCong`** — the combined structural + borrow head peel: an admitted
    state served by any of the **seven** congruence arms (arms 1–8;
    `composeField` is the ADT-field congruence).  This is exactly the `IsCmp`
    portion of `elem_quintichotomy` at the head. -/
def GapHeadCong (s : AdmittedState D Δ) : Prop :=
  Block1Arm.GapHeadStructural s ∨ GapHeadBorrow s

/-- ✅ **`GapHeadCong → Covered`.** -/
theorem covered_of_gapHeadCong (s : AdmittedState D Δ)
    (h : GapHeadCong s) : s.Covered := by
  rcases h with h | h
  · exact Block1Arm.covered_of_gapHeadStructural s h
  · exact covered_of_gapHeadBorrow s h

/-- ⭐⭐ **`H4RResidueBorrow`** — the smallest residue of `h4R` after peeling all
    seven congruence heads.  A block-4 (`blockView`), gate-free (`¬ GateBlockR`)
    state on which **no** structural arm (`¬ GapHeadStructural`) and **no** borrow
    arm (`¬ GapHeadBorrow`) fires, is `Covered`.

    By `elem_quintichotomy` its head is therefore a loan **intro**, a loan
    **elim**, or **mutLoanRight** — the arms 9–14 whose serving is a
    `rec`/transport (`composeFuel`) question, not a structural one.  This is the
    genuine irreducible residue: it cannot be peeled further without invoking
    `s.recur` non-trivially (the `composeFuel` `sorry`). -/
def H4RResidueBorrow : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → ¬ s.GateBlockR →
    ¬ Block1Arm.GapHeadStructural s → ¬ GapHeadBorrow s →
    s.Covered

/-- ⭐⭐ **`H4RResidue` FROM `H4RResidueBorrow`** — a borrow head serves the state
    directly (`covered_of_gapHeadBorrow`, no stranding); otherwise the smaller
    residue applies.  ⇒ `H4RResidue` is reduced by peeling the two borrow arms,
    exactly as `h4R_of_residue` peeled the six structural arms. -/
theorem h4RResidue_of_residueBorrow (HR : H4RResidueBorrow) :
    H4RReduce.H4RResidue := by
  intro D Δ s hv hg hstr
  by_cases hb : GapHeadBorrow s
  · exact covered_of_gapHeadBorrow s hb
  · exact HR s hv hg hstr hb

/-- ⭐⭐⭐ **The fully-peeled canonical headline.**  `H4RResidueBorrow` (the loan
    intro/elim/mutLoanRight residue) is a drop-in for `H4RResidue` in
    `trans_of_current_residual_peeled`: every congruence head — structural **and**
    borrow — is served without `viewFires`. -/
theorem trans_of_residualBorrow_peeled
    (HQ : ∀ {D : DeclCtx} {Δ : TyVarCtx}, QuantProvider.HevQuantN D Δ)
    (Hserve : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
        (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
    (HR4 : H4RResidueBorrow) (HRI : GapInvConsReduce.GapInvConsResidue)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  H4RReduce.trans_of_current_residual_peeled HQ Hserve
    (h4RResidue_of_residueBorrow HR4) HRI hD hwa h₀ h₁

end H4RBorrowPeel
end BorrowCheck.BC

/-! ## AUDIT — scope BY FILE PATH; wrapping control (defect 7). -/

section Audit
#print axioms BorrowCheck.BC.H4RBorrowPeel.GapHeadBorrow
#print axioms BorrowCheck.BC.H4RBorrowPeel.covered_of_gapHeadBorrow
#print axioms BorrowCheck.BC.H4RBorrowPeel.GapHeadCong
#print axioms BorrowCheck.BC.H4RBorrowPeel.covered_of_gapHeadCong
#print axioms BorrowCheck.BC.H4RBorrowPeel.H4RResidueBorrow
#print axioms BorrowCheck.BC.H4RBorrowPeel.h4RResidue_of_residueBorrow
#print axioms BorrowCheck.BC.H4RBorrowPeel.trans_of_residualBorrow_peeled
-- ⭐ wrap-exercising positive control (defect 7): carries a wrapped sorryAx.
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
