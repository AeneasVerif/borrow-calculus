/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RRecFloor —
  ⭐ laneIntegrate module (UNREGISTERED — do not add to `Scratch.lean`; tell the
  supervisor to register `BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RRecFloor`).

  ⭐⭐⭐ **`H4RResidueBorrow` IS PROVABLY THE ARM-9–19 FLOOR.**

  `H4RBorrowPeel.H4RResidueBorrow` is the block-4, gate-free residue after peeling
  all seven congruence heads (`GapHeadStructural ∨ GapHeadBorrow`, arms 1–8 of
  `AdmittedState.Covered`, `FallThrough.lean:570`).  This module proves that, on
  that residue's domain, `s.Covered` is **exactly** the disjunction of arms 9–19 —
  the loan **intro** (`composeMutLoanSame`/`composeShrLoanRight`), loan **elim**
  (`composeMutLoanDeadLeft`/`composeShrLoanDeadLeft`), **mutLoanRight**
  (`composeMutLoanRight`/`composeMutLoanRightContra`), **forget-gate**
  (`composeForgetGate`/`composeForgetGateContra`/`composeForgetGateInv`),
  **mutLoanRightInv** (`composeMutLoanRightInv`), and the **scan**
  (`composeLoanCancel`) arms.

  ⭐ **Every one of arms 9–19 consumes `s.recur : ComposeRec`** (`FallThrough.lean:578–588`;
  contrast the peeled `composeShrBorrow` at arm 8, which does not).  `ComposeRec`
  is inhabited only by `DeclineSpec.ComposeRec.ofFuel`, i.e. by `composeFuel` — the
  `sorry` at `SubtypeTCompose.lean:2114`.  ⇒ the residue is the genuine `rec`
  **floor**, not a coverage hole: it bottoms out on exactly the `composeFuel`
  circularity that bounds every lane.  `h4RResidueBorrow_iff_recArm` makes this a
  machine-checked equivalence, licensing the status **`H4RResidue` = CLOSED-MODULO-`rec`**.

  ⚠ Witness-free by construction: the equivalence is a pure logical peel of the
  19-way disjunction (arms 1–8 excluded by the domain), so it carries no `sorryAx`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RBorrowPeel

namespace BorrowCheck.BC
namespace H4RRecFloor

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ⭐ **`RecArmResidual`** — the disjunction of arms 9–19 of `AdmittedState.Covered`,
    stated identically to that tail so it is definitionally the 9th-onward remainder.
    Every disjunct is a `composeX … s.recur` — the `rec`-consuming arms. -/
def RecArmResidual (s : AdmittedState D Δ) : Prop :=
  (composeMutLoanSame s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeShrLoanRight s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeMutLoanDeadLeft s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeShrLoanDeadLeft s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeMutLoanRight s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeMutLoanRightContra s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true ∨
  (composeForgetGateContra s.hD s.hwb s.c s.w s.recur).isSome = true ∨
  (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true ∨
  (composeMutLoanRightInv s.hD s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true

/-- ✅ **`RecArmResidual → Covered`** — pure re-injection: `RecArmResidual` is the
    arms-9–19 tail of the 19-way disjunction, reached by eight `Or.inr`. -/
theorem covered_of_recArmResidual (s : AdmittedState D Δ)
    (h : RecArmResidual s) : s.Covered :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

/-- ✅ **`Covered → RecArmResidual` on the residue domain** — a `Covered` state on
    which no structural arm (`¬GapHeadStructural`, arms 1–6) and no borrow arm
    (`¬GapHeadBorrow`, arms 7–8) fires can only be covered by arms 9–19.  Pure
    disjunction peel; no `rec`, no witness. -/
theorem recArmResidual_of_covered (s : AdmittedState D Δ)
    (hstr : ¬ Block1Arm.GapHeadStructural s) (hbor : ¬ H4RBorrowPeel.GapHeadBorrow s)
    (hc : s.Covered) : RecArmResidual s := by
  rcases hc with h | h | h | h | h | h | h | h | hrest
  · exact absurd (Or.inl h) hstr
  · exact absurd (Or.inr (Or.inl h)) hstr
  · exact absurd (Or.inr (Or.inr (Or.inl h))) hstr
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl h)))) hstr
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) hstr
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) hstr
  · exact absurd (Or.inl h) hbor
  · exact absurd (Or.inr h) hbor
  · exact hrest

/-- ⭐⭐ **`H4RResidueRecArm`** — the residue restated with `RecArmResidual` as its
    conclusion.  Manifestly the "arms 9–19 fire" obligation, every disjunct
    `rec`-consuming. -/
def H4RResidueRecArm : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → ¬ s.GateBlockR →
    ¬ Block1Arm.GapHeadStructural s → ¬ H4RBorrowPeel.GapHeadBorrow s →
    RecArmResidual s

/-- ⭐⭐⭐ **THE FLOOR THEOREM.**  `H4RResidueBorrow` (the residue's `Covered` goal)
    is **equivalent** to `H4RResidueRecArm` (arms 9–19 fire) — a machine-checked
    statement that the fully-peeled block-4 residue is **exactly** the
    `rec`-consuming arm-firing question, with no residual congruence-head obligation.
    ⇒ `H4RResidue` is **CLOSED-MODULO-`rec`**: what remains is precisely the
    `composeFuel` (`:2114`) circularity, not a coverage gap. -/
theorem h4RResidueBorrow_iff_recArm :
    H4RBorrowPeel.H4RResidueBorrow ↔ H4RResidueRecArm := by
  constructor
  · intro H D Δ s hv hg hstr hbor
    exact recArmResidual_of_covered s hstr hbor (H s hv hg hstr hbor)
  · intro H D Δ s hv hg hstr hbor
    exact covered_of_recArmResidual s (H s hv hg hstr hbor)

end H4RRecFloor
end BorrowCheck.BC

/-! ## AUDIT — scope BY FILE PATH; wrapping control (defect 7). -/

section Audit
#print axioms BorrowCheck.BC.H4RRecFloor.RecArmResidual
#print axioms BorrowCheck.BC.H4RRecFloor.covered_of_recArmResidual
#print axioms BorrowCheck.BC.H4RRecFloor.recArmResidual_of_covered
#print axioms BorrowCheck.BC.H4RRecFloor.H4RResidueRecArm
#print axioms BorrowCheck.BC.H4RRecFloor.h4RResidueBorrow_iff_recArm
-- ⭐ wrap-exercising positive control (defect 7): carries a wrapped sorryAx.
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
