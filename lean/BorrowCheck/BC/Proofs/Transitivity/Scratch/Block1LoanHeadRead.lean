/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LoanHeadRead — laneThird.

  ⭐⭐ **The HEAD-read / LAST-read law, and the loan-ELIM case of `HgfFiring`
  discharged tail-independently.**

  ⭐⭐⭐ **THE LAW (sharper than "chain views demand uniformity"):**
  a **HEAD-read** chain view (`.cons g _` scrutinises only the head `g`, tail
  universally quantified) is **tail-independent** — it fires iff the head fires,
  so it CANNOT be obstructed by a mixed tail.  A **LAST-read** (or whole-chain)
  view spans the chain and CAN be obstructed.  Every uniformity obstruction found
  this session sits at a view that reads beyond the head (`GenChain.asMutLoan?`'s
  whole-chain `.cons`, the whole-block chain view, the both-ends `EndsInGate` scan);
  **HEAD-reads have never obstructed.**

  Machine-checked at source (`Step/Loans.lean:3347`): the loan-ELIM chain views
  `asMutLoanDeadLeft?` / `asShrLoanDeadLeft?` are HEAD-reads.  So a loan-ELIM head
  fires `LoanChainViewFires` **regardless of tail** — this module proves the `cons`
  bridges (the `single` bridges are `HoleWalk.as*DeadLeft?_single`) and the
  chain-level discharge.

  ⇒ `HgfFiring`'s loan-ELIM sub-case is CLOSED; the residue is the loan-INTRO /
  right (LAST-read) sub-case — the uniformity seam.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1GateFreeLeg
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleWalk

namespace BorrowCheck.BC
namespace Block1LoanHeadRead

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! # §1 — the `cons` head-read bridges (loan ELIM), tail-independent -/

/-- ✅ **`asMutLoanDeadLeft?` HEAD-read `cons` bridge.**  Mirrors
    `HoleWalk.asMutLoanDeadLeft?_single`; the `.cons` arm reads only the head. -/
theorem asMutLoanDeadLeft?_cons {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hg : g.asMutLoanDeadLeftFirst?.isSome = true) :
    (GenChain.cons g t).asMutLoanDeadLeft?.isSome = true := by
  simp only [GenChain.asMutLoanDeadLeft?]
  cases hw : g.asMutLoanDeadLeftFirst? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w => rfl

/-- ✅ **`asShrLoanDeadLeft?` HEAD-read `cons` bridge.** -/
theorem asShrLoanDeadLeft?_cons {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hg : g.asShrLoanDeadLeftFirst?.isSome = true) :
    (GenChain.cons g t).asShrLoanDeadLeft?.isSome = true := by
  simp only [GenChain.asShrLoanDeadLeft?]
  cases hw : g.asShrLoanDeadLeftFirst? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w => rfl

/-! # §2 — chain-level: a loan-ELIM head fires `LoanChainViewFires`, tail-free -/

/-- **The head of the chain fires the mutable loan-elim (dead-left) element view.** -/
def GenChain.headMutDeadLeft : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.asMutLoanDeadLeftFirst?.isSome = true
  | _, _, .cons g _ => g.asMutLoanDeadLeftFirst?.isSome = true

/-- **The head fires the shared loan-elim (dead-left) element view.** -/
def GenChain.headShrDeadLeft : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.asShrLoanDeadLeftFirst?.isSome = true
  | _, _, .cons g _ => g.asShrLoanDeadLeftFirst?.isSome = true

/-- ✅ **A mutable loan-ELIM head fires `asMutLoanDeadLeft?`** (tail-independent). -/
theorem asMutLoanDeadLeft?_isSome_of_headMutDeadLeft :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → GenChain.headMutDeadLeft c →
      (GenChain.asMutLoanDeadLeft? c).isSome = true
  | _, _, .single g, h => HoleWalk.asMutLoanDeadLeft?_single g h
  | _, _, .cons g t, h => asMutLoanDeadLeft?_cons g t h

/-- ✅ **A shared loan-ELIM head fires `asShrLoanDeadLeft?`** (tail-independent). -/
theorem asShrLoanDeadLeft?_isSome_of_headShrDeadLeft :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → GenChain.headShrDeadLeft c →
      (GenChain.asShrLoanDeadLeft? c).isSome = true
  | _, _, .single g, h => HoleWalk.asShrLoanDeadLeft?_single g h
  | _, _, .cons g t, h => asShrLoanDeadLeft?_cons g t h

/-! # §3 — the loan-ELIM sub-case of `HgfFiring`, discharged `sorry`-free -/

/-- ⭐⭐⭐ **`HgfFiring`'s loan-ELIM case: a dead-left head ⟹ `LoanChainViewFires`,
    tail-independently.**  ⇒ `HgfFiring` reduces to states whose head is NOT a
    loan-elim — the loan-INTRO / right (LAST-read) residue. -/
theorem loanChainViewFires_of_headDeadLeft {D : DeclCtx} {Δ : TyVarCtx}
    (s : AdmittedState D Δ)
    (h : GenChain.headMutDeadLeft s.w.1 ∨ GenChain.headShrDeadLeft s.w.1) :
    H4RLoanView.LoanChainViewFires s := by
  rcases h with h | h
  · exact Or.inr (Or.inr (Or.inl (asMutLoanDeadLeft?_isSome_of_headMutDeadLeft s.w.1 h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (asShrLoanDeadLeft?_isSome_of_headShrDeadLeft s.w.1 h))))

end Block1LoanHeadRead
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1LoanHeadRead.asMutLoanDeadLeft?_cons
#print axioms BorrowCheck.BC.Block1LoanHeadRead.loanChainViewFires_of_headDeadLeft
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
