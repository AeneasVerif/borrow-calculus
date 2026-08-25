/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LoanLastRead — laneThird.

  ⭐⭐ **The LAST-read dual of `Block1LoanHeadRead`: a loan-INTRO at the chain's LAST
  element fires `LoanChainViewFires`, front-independently.**

  ⭐ **Semantic account of the head-read law (T13/T14):** *a view reads where its
  rule acts.*  A loan-ELIM **consumes** the loan at the chain's LEFT end ⇒ HEAD-read,
  tail-independent (`Block1LoanHeadRead`).  A loan-INTRO **creates** the loan at the
  chain's RIGHT end (`b = mutLoan`) ⇒ LAST-read, **front-independent**: it propagates
  up any `cons` prefix (`GenChain.asMutLoanSame?_isSome_cons`, `Step/Loans.lean:4597`).

  ⇒ `LoanChainViewFires` fires whenever **either** the head is a loan-ELIM (T13)
  **or** the LAST element is a loan-INTRO (here) — each independent of the other end.
  So `HgfFiring`'s residue is precisely: **head NOT loan-elim AND last NOT loan-intro**
  (plus `.both`) — the genuine mixed-position core (the loan slice of the shared
  `AllElemViewQ → ViewFires` bridge / HOLE-6 pair matrix).
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1GateFreeLeg
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleWalk

namespace BorrowCheck.BC
namespace Block1LoanLastRead

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-- **The chain's LAST element fires the mutable loan-intro (same) element view.** -/
def GenChain.lastMutSame : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.asMutLoanSameLast?.isSome = true
  | _, _, .cons _ t => GenChain.lastMutSame t

/-- **The chain's LAST element fires the shared loan-intro (right) element view.** -/
def GenChain.lastShrRight : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.asShrLoanRightLast?.isSome = true
  | _, _, .cons _ t => GenChain.lastShrRight t

/-- ✅ **A mutable loan-INTRO last element fires `asMutLoanSame?`** (front-independent). -/
theorem asMutLoanSame?_isSome_of_lastMutSame :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → GenChain.lastMutSame c →
      (GenChain.asMutLoanSame? c).isSome = true
  | _, _, .single g, h => HoleWalk.asMutLoanSame?_single g h
  | _, _, .cons g t, h =>
      GenChain.asMutLoanSame?_isSome_cons g t
        (asMutLoanSame?_isSome_of_lastMutSame t h)

/-- ✅ **A shared loan-INTRO last element fires `asShrLoanRight?`** (front-independent). -/
theorem asShrLoanRight?_isSome_of_lastShrRight :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → GenChain.lastShrRight c →
      (GenChain.asShrLoanRight? c).isSome = true
  | _, _, .single g, h => HoleWalk.asShrLoanRight?_single g h
  | _, _, .cons g t, h =>
      GenChain.asShrLoanRight?_isSome_cons g t
        (asShrLoanRight?_isSome_of_lastShrRight t h)

/-- ⭐⭐⭐ **`HgfFiring`'s loan-INTRO case: a loan-intro LAST element ⟹ `LoanChainViewFires`,
    front-independently.**  Dual to `loanChainViewFires_of_headDeadLeft`. -/
theorem loanChainViewFires_of_lastIntro {D : DeclCtx} {Δ : TyVarCtx}
    (s : AdmittedState D Δ)
    (h : GenChain.lastMutSame s.w.1 ∨ GenChain.lastShrRight s.w.1) :
    H4RLoanView.LoanChainViewFires s := by
  rcases h with h | h
  · exact Or.inl (asMutLoanSame?_isSome_of_lastMutSame s.w.1 h)
  · exact Or.inr (Or.inl (asShrLoanRight?_isSome_of_lastShrRight s.w.1 h))

end Block1LoanLastRead
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1LoanLastRead.asMutLoanSame?_isSome_of_lastMutSame
#print axioms BorrowCheck.BC.Block1LoanLastRead.loanChainViewFires_of_lastIntro
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
