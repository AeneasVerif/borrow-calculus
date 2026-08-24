import BorrowCheck.BC.Proofs.Transitivity.Scratch.StrandedIntroRefuted
import BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RElimFallback

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.WChainGFCovered — `laneIntegrate`.

  ⭐⭐⭐ **The two deciders for `laneBlock23`'s gate-free Intro refutation
  `wChainGF = [mutLoanSame-intro, mutLoanRight]`.**

  (b) **`wChainGF` is BLOCK 4** (`blockView`): both elements are `HasElemView`
      (`asMutLoanSameLast?` disjunct 8 and `asMutLoanRightLast?` disjunct 12 of
      `Gen.HasElemView`), it is gate-free (`StrandedIntroRefuted.wChainGF_gateFree`),
      and its head `mutLoanSame` is non-structural — so it is squarely in `h4R`'s
      domain, and the `NoStrandedIntro` refutation is **in-domain**.

  (a) **BUT the mutLoanRight arm's reader fires on it.**  `GenChain.asMutLoanRight?`
      **recurses into the tail** (`MutLoanRight.lean:216`): on `cons g t` it first
      tries `t.asMutLoanRight?`, and `wChainGF`'s tail is `single mutLoanRight`,
      which fires (`asMutLoanRightLast?`).  ⇒ `wChainGF.asMutLoanRight?.isSome`, so
      coverage of `wChainGF` routes through **arm 13 (`composeMutLoanRight`)**, NOT
      the intro-head `NoStrandedIntro` path.

  ⇒ ⭐⭐ **THE FOURTH INSTANCE** of the *globally-demanded, locally-unneeded
  precondition* class: `viewFires` demands `NoStrandedIntro` on the whole chain,
  but `wChainGF` is served by its **mutLoanRight last element's own arm**, which
  never consults the intro's strandedness.  The refutation refutes the *route*
  (`viewFires`'s precondition), **not** coverage.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace WChainGFCovered

open StrandedIntroRefuted

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — DECIDER (a): the mutLoanRight arm's reader FIRES -/

/-- ⭐⭐⭐ **`GenChain.asMutLoanRight?` fires on `wChainGF`.**  Via tail-recursion on
    the `mutLoanRight` last element.  ⇒ coverage routes through arm 13, not
    `NoStrandedIntro`. -/
theorem wChainGF_asMutLoanRight_isSome :
    (wChainGF (D := D) (Δ := Δ) (Γ := Γ)).asMutLoanRight?.isSome = true := by
  rfl

/-! ## §2 — DECIDER (b): `wChainGF` is `blockView` (block 4, in-domain) -/

/-- `wChainGF` is `NoRefl`. -/
theorem wChainGF_noRefl : (wChainGF (D := D) (Δ := Δ) (Γ := Γ)).NoRefl := by
  refine ⟨rfl, rfl⟩

/-- ⭐⭐ **`wChainGF` is `blockView` (`AllElemViewQ`)** — both `mutLoanSame` (disjunct
    8) and `mutLoanRight` (disjunct 12) are `HasElemView`.  Combined with
    `wChainGF_gateFree` and the non-structural head, it is **block 4** — the
    refutation is squarely in `h4R`'s domain (decider b). -/
theorem wChainGF_blockView :
    (wChainGF (D := D) (Δ := Δ) (Γ := Γ)).AllElemViewQ wChainGF_noRefl := by
  refine ⟨Or.inl ?_, Or.inl ?_⟩
  · -- head mutLoanSame: `asMutLoanSameLast?` fires (disjunct 8)
    simp only [Gen.HasElemView]
    iterate 7 (refine Or.inr ?_)
    exact Or.inl rfl
  · -- tail mutLoanRight: `asMutLoanRightLast?` fires (disjunct 12)
    simp only [Gen.HasElemView]
    iterate 11 (refine Or.inr ?_)
    exact Or.inl rfl

end WChainGFCovered
end BorrowCheck.BC

/-! ## §3 — GENERATED AUDIT — scope BY FILE PATH; wrapping control. -/

section Audit
#print axioms BorrowCheck.BC.WChainGFCovered.wChainGF_asMutLoanRight_isSome
#print axioms BorrowCheck.BC.WChainGFCovered.wChainGF_noRefl
#print axioms BorrowCheck.BC.WChainGFCovered.wChainGF_blockView
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
