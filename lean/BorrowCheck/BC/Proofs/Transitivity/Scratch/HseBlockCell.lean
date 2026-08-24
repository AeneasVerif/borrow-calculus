import BorrowCheck.BC.Proofs.Transitivity.Scratch.RouteHeadMoves
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Hole6And10
import BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantRemeasureStranded

/-!
  Scratch.HseBlockCell — **laneShr's successor module (3).**

  ⛔ `GatedContraContract` is REGISTERED and FROZEN; `RouteHeadMoves` carries
  item 1's landed-state facts.  New work lives here.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.

  ## ⭐⭐ WHAT THIS IS — the INHABITATION step for item 2

  `RouteHeadMoves` §6 decided the *calculus*: for **any** `subst`/`declSub` block
  immediately left of **any** elimination, all three `QElim` disjuncts fail.
  ⛔ What remained was **inhabitation**, and `report-laneShr-contravariant.md`
  §19.1 named the obstacle exactly:

  > `GatedShrBlockDecline.blockW`'s right endpoint is a **borrow**; a loan
  > elimination's left endpoint must be a **loan**.  *That endpoint mismatch is
  > the whole of the remaining work.*

  ⭐ This module builds the **loan-typed sibling** of `blockW` — `σl` is
  `mutLoan` where `σw` was `shrBorrow` — and runs the four-way test on it.

  ⚠⚠ **WHICH `hse`.**  This is `QuantRemeasureStranded.HseCell`, the
  `…QuantN`-strength pair-cell.  ⛔ It is **NOT** the `hse` of
  `Scratch/HseCompute.lean:51` (*"`hse` is REFUTED"*), which is
  `reachable_noStrandedElim` for a specific **ADT** witness.  Two obligations,
  one name, opposite verdicts.
-/

namespace BorrowCheck.BC
namespace HseBlockCell

open GatedShrBlockDecline

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the loan-typed sibling of `blockW`

⚠ **One deliberate difference from `Tw`, and it is forced.**  `WfVariance.mutLoan`
demands `p.reverse ≤ variance` where `WfVariance.shrBorrow` demands
`p ≤ variance`.  At `p = .contravariant` that flips the requirement, so `Tl`'s
lifetime is declared **covariant** where `Tw`'s was contravariant. -/

/-- A one-lifetime, zero-type-variable declaration.  ⚠ Not required to be in `D`. -/
def Tl : TypeDecl where
  lifetimes := [⟨⟨"w"⟩, .covariant⟩]
  typeVars := []
  constructors := []
  move := none
  forget := none
  «end» := []
  lifetimeConstraints := ∅

/-- The block's **declared** type: a mutable *loan* at the bound lifetime. -/
def σl : Value := .mutLoan (some ⟨"w"⟩) (.lit .i32)

/-- …and its instantiation at the empty argument lists. -/
def al : Value := .mutLoan none (.lit .i32)

theorem substDecl_σl : σl.substDecl Tl [] [] = al := by
  simp [σl, al, Value.substDecl, TypeDecl.lftArg, Tl]

/-- ⭐ **THE LOAN-TYPED BLOCK.**  Structurally identical to
    `GatedShrBlockDecline.blockW`; only the declared type and the lifetime's
    variance differ. -/
noncomputable def blockL (hD : D.WellFormed) :
    Gen D Δ Γ .contravariant (σl.substDecl Tl [] []) (σl.substDecl Tl [] []) :=
  Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := .contravariant) Tl σl [] [] [] []
    (WfVariance.mutLoan (i := 0) (by simp [Tl]) rfl rfl rfl (WfVariance.lit rfl))
    (by simp [σl, Value.WellFormed]) (by simp [σl, Value.ArityOk])
    (by intro l hl
        have hl0 : l = 0 := by
          simp only [Tl, List.length_cons, List.length_nil] at hl; omega
        subst hl0
        exact LftLe.refl rfl)
    (by intro j hj; simp [Tl] at hj)
    ⟨hD, rfl, rfl, by simp, by simp, rfl⟩
    (by intro i hi; simp [Tl] at hi)

/-- ⭐ **The loan ELIMINATION sitting to its right**, at exactly the block's own
    right endpoint — which is what `blockW` could not supply.

    Same shape as `Hole6And10.ceElim`: a contravariant `base` `mutLoanSame`, the
    contravariant firing arm of `SubtypeVT.descMutLoanDeadLeft?`. -/
noncomputable def elimL : Gen D Δ Γ .contravariant (σl.substDecl Tl [] [])
    (.lit .i32) :=
  Gen.base (SubtypeVT.contravariant
    (SubtypeT.mutLoanSame (v₀ := .lit .i32) (v₁ := σl.substDecl Tl [] [])
      (α := none) (τ := .lit .i32) (τ' := .lit .i32)
      rfl substDecl_σl (SubtypeT.refl rfl)))

/-! ## §2 — the four-way `QElim` test.

⛔ Every step below **refutes a proposition**.  Not one term is reduced. -/

/-- ✅ **The right element IS an elimination** — so the test is not vacuous. -/
theorem elimL_isElim : Gen.IsElim (elimL (D := D) (Δ := Δ) (Γ := Γ)) :=
  Or.inl rfl

/-- ⛔ **(a) fails** — `blockL` is a `Gen.subst`, and only a `base` can be an
    elimination (`isElim_isBase`). -/
theorem not_isElim_blockL (hD : D.WellFormed) :
    ¬ Gen.IsElim (blockL (D := D) (Δ := Δ) (Γ := Γ) hD) := by
  rintro (h | h) <;> exact Bool.noConfusion h

/-- ⛔ **(c) fails** — a `Gen.subst` is not a `Gen.IsFlip`, so the
    admit-and-serve certificate `endElimFires` does not apply. -/
theorem not_endElimFires_blockL (hD : D.WellFormed) :
    ¬ (GenChain.cons (blockL (D := D) (Δ := Δ) (Γ := Γ) hD)
        (GenChain.single elimL)).endElimFires :=
  fun hc => hc.1

/-- ⛔ **The STEP half of (b) fails** — `Gen.pairStep?` declines on a block. -/
theorem pairStep_none_blockL (hD : D.WellFormed) :
    (blockL (D := D) (Δ := Δ) (Γ := Γ) hD).pairStep? elimL = none := rfl

/-- ⛔ **The CONTRACTION half of (b) fails** — and ⭐ **this is the half that
    matters, because item 1 has LANDED**: `GenChain.headMoves` now reads
    `Gen.pairContractBlk?`, so this is not an artefact of the narrow view.

    ⚠ Read off the guard's PROPOSITION: `elimL` is a `mutLoanSame` base, hence
    invisible to `Gen.asShrBorrowF?`, so
    `Gen.pairContractBlk?_eq_none_of_noShrBorrow` applies. -/
theorem pairContract_none_blockL (hD : D.WellFormed) :
    (blockL (D := D) (Δ := Δ) (Γ := Γ) hD).pairContract? elimL = none := by
  unfold Gen.pairContract?
  split <;> rfl

theorem pairContractBlk_none_blockL (hD : D.WellFormed) :
    (blockL (D := D) (Δ := Δ) (Γ := Γ) hD).pairContractBlk? elimL = none :=
  -- ⭐ laneShr, post-landing: the fifth argument is the symmetric LEFT-side
  -- fact.  `blockL` is a block over a **mutLoan**, so it reads no shared borrow
  -- either — which is exactly why the contravariant row cannot rescue this cell.
  -- ⭐ laneShr (mutable landing): a sixth argument.  `blockL` is a block over a
  -- **mutLoan**, so it reads no borrow of EITHER kind — which is exactly why
  -- neither contravariant row can rescue this `hse` cell.
  Gen.pairContractBlk?_eq_none_of_noShrBorrow _ _
    (pairContract_none_blockL hD) rfl rfl rfl

/-- ⛔ **(b) fails.** -/
theorem not_headMoves_blockL (hD : D.WellFormed) :
    ¬ GenChain.headMoves (blockL (D := D) (Δ := Δ) (Γ := Γ) hD)
        (GenChain.single elimL) :=
  RouteHeadMoves.not_headMoves_block_elim _ _
    (pairStep_none_blockL hD) (pairContractBlk_none_blockL hD)

/-- ⛔⛔⛔ **`QElim` IS FALSE ON AN INHABITED PAIR.** -/
theorem qElim_false_blockL (hD : D.WellFormed) :
    ¬ ReachStrandedTransport.QElim (blockL (D := D) (Δ := Δ) (Γ := Γ) hD)
        (GenChain.single elimL) := by
  intro hq
  rcases hq elimL_isElim with h₁ | h₂ | h₃
  · exact not_isElim_blockL hD h₁
  · exact not_headMoves_blockL hD h₂
  · exact not_endElimFires_blockL hD h₃

/-! ## §3 — ⭐⭐⭐ **THE VERDICT: `HseCell` IS FALSE.**

`HseCell`'s five side conditions are discharged below, all by `rfl`, so the
counterexample is **in domain** — the RULE 59 obligation. -/

theorem blockL_handOut (hD : D.WellFormed) :
    (blockL (D := D) (Δ := Δ) (Γ := Γ) hD).handOut? = none := rfl

theorem blockL_isRefl (hD : D.WellFormed) :
    (blockL (D := D) (Δ := Δ) (Γ := Γ) hD).isRefl? = none := rfl

theorem tail_normal : (GenChain.single (elimL (D := D) (Δ := Δ) (Γ := Γ))).Normal :=
  rfl

theorem tail_noRefl : (GenChain.single (elimL (D := D) (Δ := Δ) (Γ := Γ))).NoRefl :=
  rfl

theorem tail_flipFree :
    (GenChain.single (elimL (D := D) (Δ := Δ) (Γ := Γ))).FlipFree := rfl

/-- ⛔⛔⛔ **`QuantRemeasureStranded.HseCell` IS FALSE.**

    ⭐ Every hypothesis is discharged **by `rfl` on the witness itself**, so
    RULE 59 is satisfied by construction: the counterexample cannot be out of
    domain.

    ⚠⚠ **WHICH `hse`:** this refutes `HseCell`, the `…QuantN`-strength pair-cell
    of `QuantRemeasureStranded`.  ⛔ It is a **different** obligation from
    `Scratch/HseCompute.lean:51`'s ADT `reachable_noStrandedElim`. -/
theorem hseCell_false (hD : D.WellFormed) :
    ¬ QuantRemeasureStranded.HseCell D Δ Γ .contravariant := by
  intro H
  exact qElim_false_blockL hD
    (H (blockL hD) (GenChain.single elimL) (blockL_handOut hD)
      (blockL_isRefl hD) tail_normal tail_noRefl tail_flipFree)

/-! ## §4 — ⭐ **THE FIX, per admit-and-serve.**

⛔ **ADD a disjunct the witness already satisfies; NEVER narrow the admitted
set.**  Precedent: `GenChain.endElimFires` was added as `QElim`'s **third**
disjunct precisely to convert Lane B's `hse` refutation into a satisfaction.

⭐ The block-left cell wants the same treatment.  The certificate below is
**satisfied by the very witness that refutes `HseCell`**, which is the
admit-and-serve test. -/

/-- ⭐ **THE PROPOSED FOURTH DISJUNCT** — the block-left elimination certificate.
    ⚠ Deliberately shaped like `GenChain.endElimFires`: a head predicate on the
    left element and `Gen.IsElim` on the tail's head. -/
def endElimBlockFires {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b) : Prop :=
  Gen.IsBlock g ∧ t.headIsElim

/-- ✅ **The refuting witness SATISFIES the proposed disjunct** — so adding it
    is admit-and-serve, not a narrowing. -/
theorem endElimBlockFires_blockL (hD : D.WellFormed) :
    endElimBlockFires (blockL (D := D) (Δ := Δ) (Γ := Γ) hD)
      (GenChain.single elimL) :=
  ⟨trivial, elimL_isElim⟩

/-- ✅ **…and the widened cell is then satisfied on it.**  This is the shape
    `QElim` should take; the residual obligation it introduces is served exactly
    as `Hendelim`/`EndElimResidual` already serves `endElimFires`. -/
theorem qElimWide_blockL (hD : D.WellFormed) :
    Gen.IsElim (blockL (D := D) (Δ := Δ) (Γ := Γ) hD) ∨
      GenChain.headMoves (blockL (D := D) (Δ := Δ) (Γ := Γ) hD)
        (GenChain.single elimL) ∨
      (GenChain.cons (blockL (D := D) (Δ := Δ) (Γ := Γ) hD)
        (GenChain.single elimL)).endElimFires ∨
      endElimBlockFires (blockL (D := D) (Δ := Δ) (Γ := Γ) hD)
        (GenChain.single elimL) :=
  Or.inr (Or.inr (Or.inr (endElimBlockFires_blockL hD)))

/-- ⛔ **AND THE WIDENING IS STRICT** — it is not a no-op dressed up as a fix.
    The witness satisfies the fourth disjunct and **none** of the other three. -/
theorem widening_strict_blockL (hD : D.WellFormed) :
    ¬ (Gen.IsElim (blockL (D := D) (Δ := Δ) (Γ := Γ) hD) ∨
        GenChain.headMoves (blockL (D := D) (Δ := Δ) (Γ := Γ) hD)
          (GenChain.single elimL) ∨
        (GenChain.cons (blockL (D := D) (Δ := Δ) (Γ := Γ) hD)
          (GenChain.single elimL)).endElimFires) := by
  rintro (h | h | h)
  · exact not_isElim_blockL hD h
  · exact not_headMoves_blockL hD h
  · exact not_endElimFires_blockL hD h

end HseBlockCell
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.HseBlockCell.Tl
#print axioms BorrowCheck.BC.HseBlockCell.σl
#print axioms BorrowCheck.BC.HseBlockCell.al
#print axioms BorrowCheck.BC.HseBlockCell.substDecl_σl
#print axioms BorrowCheck.BC.HseBlockCell.blockL
#print axioms BorrowCheck.BC.HseBlockCell.elimL
#print axioms BorrowCheck.BC.HseBlockCell.elimL_isElim
#print axioms BorrowCheck.BC.HseBlockCell.not_isElim_blockL
#print axioms BorrowCheck.BC.HseBlockCell.not_endElimFires_blockL
#print axioms BorrowCheck.BC.HseBlockCell.pairStep_none_blockL
#print axioms BorrowCheck.BC.HseBlockCell.pairContract_none_blockL
#print axioms BorrowCheck.BC.HseBlockCell.pairContractBlk_none_blockL
#print axioms BorrowCheck.BC.HseBlockCell.not_headMoves_blockL
#print axioms BorrowCheck.BC.HseBlockCell.qElim_false_blockL
#print axioms BorrowCheck.BC.HseBlockCell.blockL_handOut
#print axioms BorrowCheck.BC.HseBlockCell.blockL_isRefl
#print axioms BorrowCheck.BC.HseBlockCell.tail_normal
#print axioms BorrowCheck.BC.HseBlockCell.tail_noRefl
#print axioms BorrowCheck.BC.HseBlockCell.tail_flipFree
#print axioms BorrowCheck.BC.HseBlockCell.hseCell_false
#print axioms BorrowCheck.BC.HseBlockCell.endElimBlockFires
#print axioms BorrowCheck.BC.HseBlockCell.endElimBlockFires_blockL
#print axioms BorrowCheck.BC.HseBlockCell.qElimWide_blockL
#print axioms BorrowCheck.BC.HseBlockCell.widening_strict_blockL
end Audit
