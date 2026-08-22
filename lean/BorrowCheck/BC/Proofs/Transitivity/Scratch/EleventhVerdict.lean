/-
  Scratch.EleventhVerdict — `NoStrandedElim` on the eleventh chain.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ No shipped file edited.

  The chain (`EleventhChain.target`): `[mutLoan, mutLoanRight]` at
  `contravariant`, both `base`, **[MC]** `Reachable ∧ Fresh`.

  `GenChain.NoStrandedElim (cons g (single h))` is
  `(Gen.IsElim h → Gen.IsElim g ∨ GenChain.headMoves g (single h)) ∧ True`
  (`GlobalCoverage.lean:585-589`).

  ⚠ The polarity of the outcome is inverted: `Gen.IsElim h` **failing** makes the
  implication vacuously true, hence the hypothesis **suppliable**, hence the
  chain a genuine counterexample rather than an excluded one.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

namespace BorrowCheck.BC
namespace EleventhVerdict

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

section Chain
variable {x y z : Value} {α β : Option Lifetime}
variable (hle : LftLe Γ α β) (hinL : SubtypeT D Δ Γ y z)
variable (hinR : SubtypeT D Δ (Γ.kill α) x y) (hfR : ForgettableT D Δ Γ true x)

/-- The promise premise that is element 0's rule (inlined from
    `EleventhChain.pLoan`, so this module stands alone). -/
noncomputable abbrev pLoan (hle : LftLe Γ α β) (hinL : SubtypeT D Δ Γ y z) :
    SubtypeT D Δ Γ (.mutLoan α y) (.mutLoan β z) :=
  SubtypeT.mutLoan rfl rfl hle hinL

/-- …and element 1's: the `Subtype-MutableLoan-Right` gate. -/
noncomputable abbrev pGate (hinR : SubtypeT D Δ (Γ.kill α) x y)
    (hfR : ForgettableT D Δ Γ true x) :
    SubtypeT D Δ Γ x (.mutLoan α y) :=
  SubtypeT.mutLoanRight rfl rfl hinR hfR

/-- Element 0: the contravariant `Subtype-MutableLoan` comparison. -/
noncomputable abbrev e0 : Gen D Δ Γ .contravariant (.mutLoan β z) (.mutLoan α y) :=
  Gen.base (SubtypeVT.contravariant (pLoan (Γ := Γ) hle hinL))

/-- Element 1: the contravariant `Subtype-MutableLoan-Right` gate — the TAIL. -/
noncomputable abbrev e1 : Gen D Δ Γ .contravariant (.mutLoan α y) x :=
  Gen.base (SubtypeVT.contravariant (pGate (Γ := Γ) hinR hfR))

/-! ## 1. ⚠⚠ `Gen.IsElim` FAILS on the tail — with the swap accounted for

`Gen.IsElim g := g.asMutLoanDeadLeftFirst?.isSome ∨ g.asShrLoanDeadLeftFirst?.isSome`
(`GlobalCoverage.lean:541-543`).  ⚠ At `contravariant` `descMutLoanDeadLeft?`
reads the **dual** rule (`Step/Loans.lean:2255`), so the covariant intuition is
not used here — the two views are simply evaluated. -/

/-- ⛔⛔ **The tail element is NOT an elimination.** -/
theorem not_isElim_e1 : ¬ Gen.IsElim (e1 (Γ := Γ) hinR hfR) := by
  intro h
  rcases h with h | h <;> exact Bool.noConfusion h

/-- …and neither is the head, for the record. -/
theorem not_isElim_e0 : ¬ Gen.IsElim (e0 (Γ := Γ) hle hinL) := by
  intro h
  rcases h with h | h <;> exact Bool.noConfusion h

/-- ⛔ **The head is not an introduction either**, so `NoStrandedIntro`'s
    implication is vacuous too. -/
theorem not_isIntro_e0 : ¬ Gen.IsIntro (e0 (Γ := Γ) hle hinL) := by
  intro h
  rcases h with h | h <;> exact Bool.noConfusion h

/-! ## 2. ⛔ `¬ PairMoves` — closing the `cancel?` route the brief flagged

`Gen.pairStep?` tries `Gen.cancel?` **first** and only then
`Gen.pairRewriteStep?` (`Step/Loans.lean:3094-3096`), so
`pairRewrite? = none` alone is **not** enough.  Both routes are closed here, and
`Gen.pairContract?` as well. -/

/-- ✅ `Gen.cancel?` declines: `cancelMut?` is gated on `asMutLoanSameLast?` and
    `cancelShr?` on `asShrLoanRightLast?`, and the head is neither. -/
theorem cancel?_none :
    (e0 (Γ := Γ) hle hinL).cancel? (e1 (Γ := Γ) hinR hfR) = none := rfl

/-- ✅ `Gen.pairRewriteStep?` declines — this is
    `SectionB.pairRewrite?_none_mutLoanRight_mutLoan` lifted through the
    contravariant **swap** and the two `.map`s. -/
theorem pairRewriteStep?_none :
    (e0 (Γ := Γ) hle hinL).pairRewriteStep? (e1 (Γ := Γ) hinR hfR) = none := rfl

/-- ✅ Hence `Gen.pairStep?` declines. -/
theorem pairStep?_none :
    (e0 (Γ := Γ) hle hinL).pairStep? (e1 (Γ := Γ) hinR hfR) = none := rfl

/-- ✅ And `Gen.pairContract?` declines — its `SubtypeT` layer admits only the
    two dead-right **borrow** rules. -/
theorem pairContract?_none :
    (e0 (Γ := Γ) hle hinL).pairContract? (e1 (Γ := Γ) hinR hfR) = none := by
  simp only [Gen.pairContract?]
  split
  · rfl
  · rfl

/-- ⛔⛔ **THE PAIR DOES NOT MOVE.**  Both routes closed. -/
theorem not_pairMoves :
    ¬ Gen.PairMoves (e0 (Γ := Γ) hle hinL) (e1 (Γ := Γ) hinR hfR) := by
  rintro (h | h)
  · rw [pairStep?_none hle hinL hinR hfR] at h; exact Bool.noConfusion h
  · rw [pairContract?_none hle hinL hinR hfR] at h; exact Bool.noConfusion h

/-! ## 3. ⛔⛔⛔ THE VERDICT -/

/-- ⛔⛔ **`NoStrandedElim` HOLDS — vacuously.**  `Gen.IsElim` fails on the tail,
    so the implication has a false antecedent, and the `single` case is `True`.

    ⚠ **This is the BAD outcome**: the hypothesis is *suppliable*, so the
    antecedent does **not** exclude the chain. -/
theorem noStrandedElim_holds :
    (GenChain.cons (e0 (Γ := Γ) hle hinL)
      (GenChain.single (e1 (Γ := Γ) hinR hfR))).NoStrandedElim :=
  ⟨fun h => absurd h (not_isElim_e1 hinR hfR), trivial⟩

/-- ⛔⛔ **`NoStrandedIntro` HOLDS — also vacuously.** -/
theorem noStrandedIntro_holds :
    (GenChain.cons (e0 (Γ := Γ) hle hinL)
      (GenChain.single (e1 (Γ := Γ) hinR hfR))).NoStrandedIntro :=
  ⟨fun h => absurd h (not_isIntro_e0 hle hinL), trivial⟩

/-- ✅ **`AllElemView` HOLDS — post-step-1.**  The head is read by
    `asMutLoanB?`; the tail is read by `asMutLoanRightFirst?`, which step 1
    wired into `Gen.HasElemView` (`GlobalCoverage.lean:430`). -/
theorem allElemView_holds
    (hnr : (GenChain.cons (e0 (Γ := Γ) hle hinL)
      (GenChain.single (e1 (Γ := Γ) hinR hfR))).NoRefl) :
    (GenChain.cons (e0 (Γ := Γ) hle hinL)
      (GenChain.single (e1 (Γ := Γ) hinR hfR))).AllElemView hnr :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))),
   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
     (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))))⟩


/-- ⛔ **The head is not gated either** — so the fifteenth disjunct, the
    `gatedAtClaimedEnd` marker, fails: at `contravariant` it reads the HEAD. -/
theorem not_isGated_e0 : ¬ Gen.IsGated (e0 (Γ := Γ) hle hinL) := by
  intro h
  rcases h with h | h | h | h <;> exact Bool.noConfusion h

end Chain
end EleventhVerdict
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.EleventhVerdict.not_isElim_e1
#print axioms BorrowCheck.BC.EleventhVerdict.not_isElim_e0
#print axioms BorrowCheck.BC.EleventhVerdict.not_isIntro_e0
#print axioms BorrowCheck.BC.EleventhVerdict.cancel?_none
#print axioms BorrowCheck.BC.EleventhVerdict.pairRewriteStep?_none
#print axioms BorrowCheck.BC.EleventhVerdict.pairStep?_none
#print axioms BorrowCheck.BC.EleventhVerdict.pairContract?_none
#print axioms BorrowCheck.BC.EleventhVerdict.not_pairMoves
#print axioms BorrowCheck.BC.EleventhVerdict.noStrandedElim_holds
#print axioms BorrowCheck.BC.EleventhVerdict.noStrandedIntro_holds
#print axioms BorrowCheck.BC.EleventhVerdict.allElemView_holds
#print axioms BorrowCheck.BC.EleventhVerdict.not_isGated_e0
end Audit
