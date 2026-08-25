/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LoanDeclineFacts — laneThird.

  ⭐⭐ **The gate-free arm-decline INTERFACE for laneBoth's joint `HasContractiblePair`
  descent.**

  laneBoth owns the joint target
    `∀ s, blockView → ¬GapHeadStructural → ⟨no direct arm serves⟩ → length ≥ 2 →
          s.w.1.HasContractiblePair`
  and needs, for the **gate-free loan family**, the facts that the loan-ELIM head-read
  views DECLINE on `laneThird`'s residue.  This module packages exactly those, as clean
  importable `iff`s (HEAD-reads are tail-independent, so the decline is exact), plus a
  pointer to the closures/reduction that make up laneThird's half of the contract:

    * forward (fires): `Block1LoanHeadRead.loanChainViewFires_of_headDeadLeft` (head ELIM),
      `Block1LoanLastRead.loanChainViewFires_of_lastIntro` (last INTRO),
      `Block1MixedCore.loanChainViewFires_of_scan` (scan);
    * reduction: `Block1MixedCore.mixedScanCore_of_myDomainHasContractiblePair`
      (`MyDomainHasContractiblePair → MixedScanCore`, via laneBoth's proven bridge);
    * decline (this module): `asMutLoanDeadLeft?` / `asShrLoanDeadLeft?` fire **iff** the
      head is the corresponding loan-elim — so `¬headDeadLeft ⇒ the view declines`.

  ⚠ The loan-INTRO views (`asMutLoanSame?`/`asShrLoanRight?`) are LAST-reads with an
  `endReadArm?` fold, so their decline is NOT a clean head/last `iff`; only the FORWARD
  (fires-when-last-intro) is packaged.  If laneBoth needs an intro-decline fact, report it.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LoanHeadRead
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LoanLastRead

namespace BorrowCheck.BC
namespace Block1LoanDeclineFacts

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-- ✅ **HEAD-read exactness (mut):** `asMutLoanDeadLeft?` fires **iff** the head fires the
    loan-elim element view.  ⇒ `¬headMutDeadLeft ⟹ asMutLoanDeadLeft? declines`. -/
theorem asMutLoanDeadLeft?_isSome_iff_headMutDeadLeft :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
      ((GenChain.asMutLoanDeadLeft? c).isSome = true ↔
        Block1LoanHeadRead.GenChain.headMutDeadLeft c)
  | _, _, .single g => by
      show (GenChain.asMutLoanDeadLeft? (GenChain.single g)).isSome = true ↔
        g.asMutLoanDeadLeftFirst?.isSome = true
      cases hg : g.asMutLoanDeadLeftFirst? with
      | none => simp only [GenChain.asMutLoanDeadLeft?, hg, Option.isSome_none]
      | some w => simp only [GenChain.asMutLoanDeadLeft?, hg, Option.isSome_some]
  | _, _, .cons g t => by
      show (GenChain.asMutLoanDeadLeft? (GenChain.cons g t)).isSome = true ↔
        g.asMutLoanDeadLeftFirst?.isSome = true
      cases hg : g.asMutLoanDeadLeftFirst? with
      | none => simp only [GenChain.asMutLoanDeadLeft?, hg, Option.isSome_none]
      | some w => simp only [GenChain.asMutLoanDeadLeft?, hg, Option.isSome_some]

/-- ✅ **HEAD-read exactness (shr):** `asShrLoanDeadLeft?` fires **iff** the head fires the
    shared loan-elim element view. -/
theorem asShrLoanDeadLeft?_isSome_iff_headShrDeadLeft :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
      ((GenChain.asShrLoanDeadLeft? c).isSome = true ↔
        Block1LoanHeadRead.GenChain.headShrDeadLeft c)
  | _, _, .single g => by
      show (GenChain.asShrLoanDeadLeft? (GenChain.single g)).isSome = true ↔
        g.asShrLoanDeadLeftFirst?.isSome = true
      cases hg : g.asShrLoanDeadLeftFirst? with
      | none => simp only [GenChain.asShrLoanDeadLeft?, hg, Option.isSome_none]
      | some w => simp only [GenChain.asShrLoanDeadLeft?, hg, Option.isSome_some]
  | _, _, .cons g t => by
      show (GenChain.asShrLoanDeadLeft? (GenChain.cons g t)).isSome = true ↔
        g.asShrLoanDeadLeftFirst?.isSome = true
      cases hg : g.asShrLoanDeadLeftFirst? with
      | none => simp only [GenChain.asShrLoanDeadLeft?, hg, Option.isSome_none]
      | some w => simp only [GenChain.asShrLoanDeadLeft?, hg, Option.isSome_some]

/-- ✅ **The loan-elim decline facts, packaged** — `¬(head loan-elim) ⟹ both dead-left
    chain views decline.**  This is the gate-free arm-decline fact laneBoth's descent
    consumes for the loan family. -/
theorem deadLeft_views_decline_of_not_headElim
    {a b : Value} (c : GenChain D Δ Γ p a b)
    (h : ¬ (Block1LoanHeadRead.GenChain.headMutDeadLeft c ∨
            Block1LoanHeadRead.GenChain.headShrDeadLeft c)) :
    (GenChain.asMutLoanDeadLeft? c).isSome = false ∧
      (GenChain.asShrLoanDeadLeft? c).isSome = false := by
  refine ⟨?_, ?_⟩
  · rw [Bool.eq_false_iff, Ne, asMutLoanDeadLeft?_isSome_iff_headMutDeadLeft c]
    exact fun hh => h (Or.inl hh)
  · rw [Bool.eq_false_iff, Ne, asShrLoanDeadLeft?_isSome_iff_headShrDeadLeft c]
    exact fun hh => h (Or.inr hh)

/-! # §2 — the loan-INTRO DECLINE facts (for laneBoth's `AnyGate` dispatch)

  ⚠⚠ **VERIFIED KEYING, per the trap.**  laneBoth's dispatch needs "the intro is not the
  chain's last loan element".  This is the **contrapositive of the FORWARD last-read lemma**
  (`Block1LoanLastRead.asMutLoanSame?_isSome_of_lastMutSame`), which is free — the
  `endReadArm?` fold blocks only the *converse* (`iff`), NOT this direction.

  ⛔ **DO NOT route this through `composeMutLoanRight = none` (arm 13).**  Arm 13's view is
  `asMutLoanRight?`, which is a DIFFERENT view from the INTRO views `asMutLoanSame?` /
  `asShrLoanRight?` (arms 9/10) that `LoanChainViewFires` and `lastMutSame`/`lastShrRight`
  are keyed on.  `composeMutLoanRight = none` does **NOT** imply `¬LoanChainViewFires` —
  they read different rules.  The correct hypothesis is that the **intro views themselves
  decline** (`asMutLoanSame?`/`asShrLoanRight? = none`), i.e. arms 9/10, not 13. -/

/-- ✅ **Intro-decline (mut):** if `asMutLoanSame?` does not fire, the chain's last element is
    not a `MutableLoan-Same` intro.  Contrapositive of the T15 forward last-read lemma. -/
theorem not_lastMutSame_of_asMutLoanSame?_none {a b : Value} (c : GenChain D Δ Γ p a b)
    (h : (GenChain.asMutLoanSame? c).isSome = false) :
    ¬ Block1LoanLastRead.GenChain.lastMutSame c := fun hl => by
  rw [Block1LoanLastRead.asMutLoanSame?_isSome_of_lastMutSame c hl] at h
  exact Bool.noConfusion h

/-- ✅ **Intro-decline (shr):** if `asShrLoanRight?` does not fire, the chain's last element is
    not a `ShrLoan-Right` intro. -/
theorem not_lastShrRight_of_asShrLoanRight?_none {a b : Value} (c : GenChain D Δ Γ p a b)
    (h : (GenChain.asShrLoanRight? c).isSome = false) :
    ¬ Block1LoanLastRead.GenChain.lastShrRight c := fun hl => by
  rw [Block1LoanLastRead.asShrLoanRight?_isSome_of_lastShrRight c hl] at h
  exact Bool.noConfusion h

/-- ⭐⭐ **The packaged intro-decline for laneBoth** — if BOTH intro chain views decline
    (arms 9/10), then NEITHER end of the chain is a loan intro.  This is the exact
    complement fact `GatedDescentLoanGlue`'s dispatch consumes; keyed on the intro views,
    NOT on `composeMutLoanRight`. -/
theorem no_last_intro_of_intro_views_decline {a b : Value} (c : GenChain D Δ Γ p a b)
    (hm : (GenChain.asMutLoanSame? c).isSome = false)
    (hs : (GenChain.asShrLoanRight? c).isSome = false) :
    ¬ (Block1LoanLastRead.GenChain.lastMutSame c ∨
       Block1LoanLastRead.GenChain.lastShrRight c) := by
  rintro (hl | hl)
  · exact not_lastMutSame_of_asMutLoanSame?_none c hm hl
  · exact not_lastShrRight_of_asShrLoanRight?_none c hs hl

end Block1LoanDeclineFacts
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1LoanDeclineFacts.deadLeft_views_decline_of_not_headElim
#print axioms BorrowCheck.BC.Block1LoanDeclineFacts.no_last_intro_of_intro_views_decline
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
