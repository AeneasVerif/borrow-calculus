/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.IntroResidualD —
  **Residual D (`IntroResidual`) resolved contextually, like residual C.**

  The supervisor's `IntroResidual` (in `Assembly.lean`) is

  ```
  ∀ t, t.headIsIntro → t.asMutLoanSame?.isSome ∨ t.asShrLoanRight?.isSome
  ```

  `bc-hole8` refuted it with `t = cons g' (single blk)` (`g'` intro, `blk` a
  block) and proposes widening the shipped `GenChain.asMutLoanSame?` view.

  ⚠⚠ **That widening is not needed.**  This file shows:

  * §1 — the residual **restricted to `t.NoStrandedIntro`** (the hypothesis the
    consumer actually has) is STILL FALSE, by a *different* counterexample
    `t = [mutLoanSame, mutLoanDeadLeft]` that DOES satisfy `NoStrandedIntro` (its
    head pair *moves*, satisfying the `headMoves` disjunct).  ⚠ The witness was
    `[mutLoanSame, mutLoan]` until `lanefg2`'s R1 fold extended
    `GenChain.asMutLoanSame?` past a trailing mutable-loan block — which serves
    that shape.  See §1's note;
  * §2 — but the residual with a **third disjunct `asLoanCancel?`** — which is
    already one of `ViewFires`' fifteen disjuncts — is TRUE from
    `NoStrandedIntro` **alone** (no exclusivity, no shipped-view change);
  * §3 — a restated `hole13` consumes the 3-way conclusion, calling the shipped
    `endRead_cons` / `vf_loanCancel`; and the intro branch of `viewFiresA` then
    discharges with **only `NoStrandedIntro` in scope** — residual D disappears.

  Semantics fixed at source: `GenChain.asMutLoanSame?`/`asShrLoanRight?` read the
  chain's **LAST** element (`Step/Loans.lean:2280,2305`, `cons` arm recurses into
  the tail); `headIsIntro`/`headMoves`/`NoStrandedIntro` read the **FIRST**
  (`GlobalCoverage.lean:681,691,715`); `Gen.IsIntro g =
  asMutLoanSameLast?.isSome ∨ asShrLoanRightLast?.isSome` (`:667`).

  House style follows `Scratch/W3Adjudicate.lean`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleCompare

namespace BorrowCheck.BC
namespace IntroResidualD

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b m : Value}

/-! ## §2 — the 3-way discharge, TRUE from `NoStrandedIntro` alone

An introduction at the chain's front walks rightwards under `NoStrandedIntro`
until either it reaches the last element (which then fires the end-read
`asMutLoanSame?`/`asShrLoanRight?`) or a pair along the way *moves* (which fires
`asLoanCancel?`), **or** it strands left of a block and fires the extended end
read (`endReadFires`, Lane A's admit-and-serve disjunct). -/
theorem introResidual_loanCancel :
    {a b : Value} → (t : GenChain D Δ Γ p a b) →
    t.NoStrandedIntro → t.headIsIntro →
    t.asMutLoanSame?.isSome = true ∨ t.asShrLoanRight?.isSome = true ∨
      t.asLoanCancelBlk?.isSome = true ∨ t.endReadFires
  | _, _, .single g, _, hi => by
      rcases (hi : Gen.IsIntro g) with h | h
      · exact Or.inl (GenChain.asMutLoanSame?_isSome_single g h)
      · exact Or.inr (Or.inl (GenChain.asShrLoanRight?_isSome_single g h))
  | _, _, .cons g t, hns, hi => by
      rcases (hns.1 (hi : Gen.IsIntro g) :
          t.headIsIntro ∨ GenChain.headMoves g t ∨
            (GenChain.cons g t).endReadFires) with hh | hm | her
      · rcases introResidual_loanCancel t hns.2 hh with h | h | h | h
        · exact Or.inl (GenChain.asMutLoanSame?_isSome_cons g t h)
        · exact Or.inr (Or.inl (GenChain.asShrLoanRight?_isSome_cons g t h))
        · exact Or.inr (Or.inr (Or.inl (GenChain.asLoanCancelBlk?_isSome_cons g t h)))
        · exact Or.inr (Or.inr (Or.inr (GenChain.endReadFires_cons g t h)))
      · exact Or.inr (Or.inr (Or.inl (HoleCompare.loanCancel_of_headMoves g t hm)))
      · exact Or.inr (Or.inr (Or.inr her))

/-! ## §3 — the restated `hole13`, consuming the 4-way conclusion

Identical to `HoleCompare.hole13` except its intro-residual argument carries the
extra `asLoanCancel?` and `endReadFires` disjuncts; the `asLoanCancel?` is
discharged by the shipped `vf_loanCancel`, and `endReadFires` by the caller's
`EndReadResidual` witness `Hendread` (Lane A's admit-and-serve residual). -/
theorem hole13'
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hD : D.WellFormed) (ctor : Nat) (hnr : (GenChain.cons g t).NoRefl)
    (hn : (GenChain.cons g t).Normal)
    (Hendread : EndReadResidual D Δ Γ p hD ctor)
    (hi : Gen.IsIntro g)
    (hsi : Gen.IsIntro g → t.headIsIntro ∨ GenChain.headMoves g t ∨
      (GenChain.cons g t).endReadFires)
    (hIntro : t.headIsIntro →
      t.asMutLoanSame?.isSome = true ∨ t.asShrLoanRight?.isSome = true ∨
        t.asLoanCancelBlk?.isSome = true ∨ t.endReadFires) :
    (GenChain.cons g t).ViewFires hnr hD ctor := by
  rcases hsi hi with hh | hm | her
  · rcases hIntro hh with h | h | h | h
    · exact GlobalCoverage.endRead_cons g t hD ctor hnr (Or.inl h)
    · exact GlobalCoverage.endRead_cons g t hD ctor hnr (Or.inr h)
    · exact HoleCompare.vf_loanCancelBlk (GenChain.asLoanCancelBlk?_isSome_cons g t h)
    · exact Hendread (GenChain.cons g t) hnr hn (GenChain.endReadFires_cons g t h)
  · exact HoleCompare.vf_loanCancelBlk (HoleCompare.loanCancel_of_headMoves g t hm)
  · exact Hendread (GenChain.cons g t) hnr hn her

/-! ## §3b — the consumer check: `viewFiresA`'s intro branch closes with only
`NoStrandedIntro` and the `EndReadResidual` in scope. -/
theorem introBranch_discharged
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hD : D.WellFormed) (ctor : Nat) (hnr : (GenChain.cons g t).NoRefl)
    (hn : (GenChain.cons g t).Normal)
    (Hendread : EndReadResidual D Δ Γ p hD ctor)
    (hi : Gen.IsIntro g)
    (hsi : Gen.IsIntro g → t.headIsIntro ∨ GenChain.headMoves g t ∨
      (GenChain.cons g t).endReadFires)
    (hns : t.NoStrandedIntro) :
    (GenChain.cons g t).ViewFires hnr hD ctor :=
  hole13' g t hD ctor hnr hn Hendread hi hsi (fun h => introResidual_loanCancel t hns h)

/-! ## §1 — the restricted residual (original 2-way conclusion) is FALSE

  Even with `t.NoStrandedIntro` in hand, the shipped conclusion fails:
  `t = [mutLoanSame, mutLoanDeadLeft]` — a loan introduction followed by a
  dead-left **elimination**.  `NoStrandedIntro` holds because the pair *moves*
  (it is `pairStep`'s row 1, the cancellation); but the chain's LAST element is
  the elimination, so both end-read views decline.

  ⚠⚠ **THE WITNESS CHANGED, AND WHY.**  This section originally used
  `t = [mutLoanSame, mutLoan]` — an introduction followed by a loan-to-loan
  *comparison*.  `lanefg2`'s R1 fold added the trailing-block arm
  `GenChain.endReadArm?` to `GenChain.asMutLoanSame?`, and that arm fires on
  exactly `[introduction, mutable-loan block]` — of which the old witness is an
  instance (`Gen.asMutLoanBlk?` fires on a loan-to-loan comparison).  So the old
  witness is **served** by the extended view and no longer refutes anything: with
  it, `asMutLoanSame?.isSome = true`.  The refutation itself survives, because
  the arm needs the *trailing* element's `Gen.asMutLoanBlk?` to fire, and a
  dead-left elimination `&mutᵒ τ ≤ τ` has a non-loan right end, so it declines.
  (This is exactly the `LoanGap.cG` / `LoanGap.cH` split.) -/

section Counterexample
variable (D Δ Γ) (t : Literal.Ty)

/-- Head: a covariant loan **introduction** `lit t ≤ &mutᵒ (lit t)`. -/
noncomputable def irHead : Gen D Δ Γ .covariant (.lit t) (.mutLoan none (.lit t)) :=
  Gen.base (SubtypeVT.covariant
    (SubtypeT.mutLoanSame (α := none) (τ := .lit t) (τ' := .lit t)
      rfl rfl (SubtypeT.refl rfl)))

/-- Tail element: a covariant dead-left **elimination** `&mutᵒ (lit t) ≤ lit t`
    — NOT an introduction, and NOT a mutable-loan block either (its right end is
    not a loan), so R1's trailing-block arm declines on it. -/
noncomputable def irElim : Gen D Δ Γ .covariant
    (.mutLoan none (.lit t)) (.lit t) :=
  Gen.base (SubtypeVT.covariant
    (SubtypeT.mutLoanDeadLeft (α := none) (τ := .lit t) (τ' := .lit t)
      rfl rfl LftDead.empty (SubtypeT.refl rfl)))

/-- `t = [irHead, irElim]`. -/
noncomputable def irChain : GenChain D Δ Γ .covariant (.lit t) (.lit t) :=
  GenChain.cons (irHead D Δ Γ t) (GenChain.single (irElim D Δ Γ t))

/-- The head is an introduction, so the chain's `headIsIntro` holds. -/
theorem irChain_headIsIntro : (irChain D Δ Γ t).headIsIntro := Or.inl rfl

/-- The head pair moves (`mutLoanSame` then `mutLoanDeadLeft` — `pairStep`'s row
    1), so `NoStrandedIntro` holds via the `headMoves` disjunct, NOT the
    end-read. -/
theorem irChain_noStrandedIntro : (irChain D Δ Γ t).NoStrandedIntro :=
  ⟨fun _ => Or.inr (Or.inl (Or.inl
    (Gen.pairStep?_isSome_row1 (Γ := Γ) rfl rfl (SubtypeT.refl rfl) rfl rfl
      LftDead.empty (SubtypeT.refl rfl)))), trivial⟩

/-- ✅ Both end-read views decline: the LAST element is an elimination, and R1's
    trailing-block arm declines on it too. -/
theorem irChain_asMutLoanSame_none :
    (irChain D Δ Γ t).asMutLoanSame?.isSome = false := rfl

/-- ⚠⚠ **WRONG-FAMILY — do NOT quote this as shared-loan-gap evidence.**  It is
    exactly the second disjunct `introResidual_restricted_false'` needs, and in
    that role it is correct and load-bearing.  ⛔ But `irChain` is a **mutable**
    chain — `irHead` is `Subtype-MutableLoan-Same` and `irElim` is
    `Subtype-MutableLoan-Dead-Left` — so `asShrLoanRight?` declines here for the
    trivial reason that there is no shared loan anywhere in it, **not** because
    the shared view has a coverage gap.  It says nothing whatever about
    `GenChain.asShrLoanRight?`'s reach; for that, see
    `Coverage.shrIntroBlock_reaches_fallthrough`, whose tenth conjunct is a
    *positive* `isSome` since the shared fold landed. -/
theorem irChain_asShrLoanRight_none :
    (irChain D Δ Γ t).asShrLoanRight?.isSome = false := rfl

/-- ⚠⚠ **The refutation.**  `t` satisfies `NoStrandedIntro` and `headIsIntro`,
    yet the shipped 2-way conclusion fails. -/
theorem introResidual_restricted_false' :
    (irChain D Δ Γ t).asMutLoanSame?.isSome = true ∨
      (irChain D Δ Γ t).asShrLoanRight?.isSome = true → False := by
  rintro (hms | hsr)
  · rw [irChain_asMutLoanSame_none] at hms; exact absurd hms (by simp)
  · rw [irChain_asShrLoanRight_none] at hsr; exact absurd hsr (by simp)

/-- ✅ …but the discharge handles it: the chain fires `asLoanCancel?`.  (Its
    `endReadFires` disjunct is vacuous here — the tail `irElim` is a `base`, not a
    block.) -/
theorem irChain_asLoanCancel_isSome :
    (irChain D Δ Γ t).asLoanCancel?.isSome = true := by
  rcases introResidual_loanCancel (irChain D Δ Γ t)
      (irChain_noStrandedIntro D Δ Γ t) (irChain_headIsIntro D Δ Γ t) with h | h | h | h
  · rw [irChain_asMutLoanSame_none] at h; exact absurd h (by simp)
  · rw [irChain_asShrLoanRight_none] at h; exact absurd h (by simp)
  · exact h
  · exact h.2.elim

end Counterexample

/-- ⚠⚠ **Residual D restricted to `NoStrandedIntro` (2-way conclusion) is FALSE.**
    `irChain` satisfies both hypotheses (`irChain_noStrandedIntro`,
    `irChain_headIsIntro`) but not the conclusion. -/
theorem introResidual_restricted_false (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) :
    ¬ (∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b),
         c.NoStrandedIntro → c.headIsIntro →
         c.asMutLoanSame?.isSome = true ∨ c.asShrLoanRight?.isSome = true) :=
  fun h => introResidual_restricted_false' D Δ Γ t
    (h (irChain D Δ Γ t) (irChain_noStrandedIntro D Δ Γ t)
      (irChain_headIsIntro D Δ Γ t))

/-! ## Axiom audit -/

#print axioms introResidual_loanCancel
#print axioms hole13'
#print axioms introBranch_discharged
#print axioms irChain_headIsIntro
#print axioms irChain_noStrandedIntro
#print axioms introResidual_restricted_false'
#print axioms introResidual_restricted_false
#print axioms irChain_asLoanCancel_isSome

end IntroResidualD
end BorrowCheck.BC
