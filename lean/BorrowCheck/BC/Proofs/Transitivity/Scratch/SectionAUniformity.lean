import BorrowCheck.BC.Proofs.Transitivity.SubtypeTReachable

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.SectionAUniformity —
  **the §A landing gate.**  ⚠⚠ **REPAIRED AFTER A REFUTATION. READ §0 FIRST.**

  ## §0 — what was false, and what is void

  An earlier version asserted

  > ⛔ *"`(Gen.flip g).asMutBorrowB? = none` for **arbitrary** `g`"*

  and derived from it that `GenChain.asMutBorrow?` declines **any** chain
  containing **any** `Gen.flip`.  ⛔⛔ **That lemma is FALSE against the shipped
  `Step/Loans.lean` and has been DELETED outright, not weakened, so it cannot be
  cited again.**

  **Why it was false.**  `Gen.asMutBorrowB?`'s catch-all is
  `| g => g.asMutBorrowF?`, and `Gen.asMutBorrowF?` has a **real `flip` arm**:

  ```lean
  | .flip g₀ => match g₀.asMutBorrow? with
                | none => none
                | some w => some ⟨…⟩      -- both children re-`flip`ped
  ```

  So `(Gen.flip g).asMutBorrowB?` is **`some` whenever `g.asMutBorrow?` is
  `some`** — e.g. for `g` a `base` at `Subtype-MutableBorrow`.  ⚠ The false
  lemma reduced by `rfl` only against a **stale** `Step/Loans.lean` whose
  catch-all was `| g => g.asMutBorrow?`.

  **Void in their former, general form** — all four: `asMutBorrowB?_flip_eq_none`
  (deleted), and the three that rested on it, `asMutBorrowB?_eq_none_of_isSectionA`,
  `asMutBorrow?_eq_none_of_hasSectionA`, `composeMutBorrow_guard_declines`.
  ⚠ **The latter three are re-proved below on a DIFFERENT foundation** — the
  block obstruction, not any property of `flip`.  The three controls and the
  three definitions were never affected.

  ## §0.1 — the one evaluation, settled against the shipped source

  > ⚠⚠⚠ **Does `Gen.asMutBorrow?` read a `subst` over a declared `mutBorrow`?**
  > ⛔ **NO — it DECLINES.**  Shipped `Gen.asMutBorrow?` carries
  > `| subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none`, unconditionally in `σ`.
  > §70.3's block obstruction is intact — it is precisely what the block view
  > exists to fix.

  Hence, for the §A shape:

  ```
  (flip (subst at mutBorrow)).asMutBorrowB?
    = asMutBorrowF? (flip (subst …))          -- asMutBorrowB? catch-all
    = match (subst …).asMutBorrow? with …     -- asMutBorrowF?'s flip arm
    = match none with | none => none          -- ⚠ THE BLOCK OBSTRUCTION
    = none
  ```

  ⚠⚠ **So the verdict survives — but on a narrow claim about BLOCKS, and it is
  now stated only for the §A shape, never for an arbitrary flip.**

  ## §0.2 — version-robustness, deliberately

  Every reduction below is on a **concrete** term and yields `none` under
  *both* routings: the stale one (`asMutBorrow?`'s own `flip` arm) and the
  shipped one (`asMutBorrowF?` + the block obstruction).  ⚠ A **general** lemma
  is what made the previous version fragile; there is none here.
-/

namespace BorrowCheck.BC
namespace SectionAUniformity

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the §A element marker (self-contained) -/

/-- A `Gen.subst` block standing at a `mutBorrow`. -/
def Gen.IsSubstMutBorrow {p : Variance} {a b : Value} :
    Gen D Δ Γ p a b → Prop
  | .subst _ (.mutBorrow _ _ _) _ _ _ _ _ _ _ _ _ _ _ => True
  | _ => False

/-- The §A element shape: a `Gen.flip` over such a block. -/
def Gen.IsSectionA {p : Variance} {a b : Value} :
    Gen D Δ Γ p a b → Prop
  | .flip g => Gen.IsSubstMutBorrow g
  | _ => False

/-- A chain holds a §A element. -/
def GenChain.HasSectionA {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => Gen.IsSectionA g
  | _, _, .cons g t => Gen.IsSectionA g ∨ GenChain.HasSectionA t

/-! ## §2 — the element fact, on the BLOCK foundation

⛔ Not stated for an arbitrary `Gen.flip`.  The `flip` case below is discharged
because its **body is a `subst`**, and `Gen.asMutBorrow?` declines every `subst`
— the block obstruction — not because of anything about `flip`.
-/

/-- ✅ **The walk's element reader declines a `flip` over a block**, for any
    declared `σ`.  Concrete term; the `none` comes from `Gen.asMutBorrow?`'s
    `subst` arm. -/
theorem asMutBorrowB?_flip_subst_eq_none {p : Variance}
    (T_d : TypeDecl) (σ : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    (Gen.flip (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ αs αs' τs τs'
      hv hwf har hα hτsh hok ps)).asMutBorrowB? = none := rfl

/-- ✅ …hence every §A element is declined.  ⚠ Note the `.flip (.subst …)` arm
    does **not** inspect `σ`: §A's `mutBorrow` restriction is not needed for the
    refusal, only the **block**. -/
theorem asMutBorrowB?_eq_none_of_isSectionA {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) → Gen.IsSectionA g → g.asMutBorrowB? = none
  | .flip (.subst _ _ _ _ _ _ _ _ _ _ _ _ _), _ => rfl
  | .flip (.base _), h => h.elim
  | .flip (.declSub _ _ _ _ _ _ _ _ _ _ _ _ _), h => h.elim
  | .flip (.flip _), h => h.elim
  | .flip (.both _ _), h => h.elim
  | .base _, h => h.elim
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _, h => h.elim
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, h => h.elim
  | .both _ _, h => h.elim

/-! ## §3 — ⚠⚠ THE VERDICT, re-derived on the block foundation -/

/-- ⚠⚠⚠ **A chain holding a §A element is declined by `GenChain.asMutBorrow?`**
    — whatever its other elements are.  The walk pushes *every* element through
    `Gen.asMutBorrowB?`, and §2 refuses the §A one. -/
theorem asMutBorrow?_eq_none_of_hasSectionA {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → GenChain.HasSectionA c →
    c.asMutBorrow? = none
  | _, _, .single g, h => by
      simp only [GenChain.asMutBorrow?,
        asMutBorrowB?_eq_none_of_isSectionA g h]
  | _, _, .cons g t, h => by
      cases h with
      | inl hg =>
          simp only [GenChain.asMutBorrow?,
            asMutBorrowB?_eq_none_of_isSectionA g hg]
      | inr ht =>
          have h2 := asMutBorrow?_eq_none_of_hasSectionA t ht
          cases hgb : g.asMutBorrowB? with
          | none => simp only [GenChain.asMutBorrow?, hgb]
          | some w => simp only [GenChain.asMutBorrow?, hgb, h2]

/-- ⚠⚠ **`composeMutBorrow`'s guard therefore declines it.**  So of the chains
    the block-aware view newly admits, **none** is uniform in the `mutBorrow`
    view: the split is `0 / all`, and each is a new counterexample once
    `AllElemView` starts holding. -/
theorem composeMutBorrow_guard_declines {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (h : GenChain.HasSectionA c) :
    ¬ (c.asMutBorrow?).isSome = true := by
  rw [asMutBorrow?_eq_none_of_hasSectionA c h]
  simp

/-! ## §4 — ⚠ CONTROLS -/

/-- ⚠ **NON-VACUITY, by construction** — `HasSectionA` is inhabited. -/
theorem control_hasSectionA_inhabited {p : Variance}
    (T_d : TypeDecl) (β : Option Lifetime) (σp σc : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    GenChain.HasSectionA (D := D) (Δ := Δ) (Γ := Γ)
      (GenChain.single
        (Gen.flip (Gen.subst (p := p) T_d (.mutBorrow β σp σc) αs αs' τs τs'
          hv hwf har hα hτsh hok ps))) := trivial

/-- ⚠⚠ **THE CONTROL THAT SHOULD HAVE CAUGHT THE REFUTED LEMMA.**  A `flip` over
    a **`base`** is not §A — and `flip (base …)` is exactly the shape on which
    `Gen.asMutBorrowB?` returns **`some`** while the deleted general lemma
    claimed `none`.  Keeping it here pins the boundary of §3's hypothesis. -/
theorem control_flip_base_not_sectionA {p : Variance} {a b : Value}
    (h : SubtypeVT D Δ Γ p a b) :
    ¬ GenChain.HasSectionA (GenChain.single (Gen.flip (Gen.base h))) := id

/-- ⚠ **OPPOSING CONTROL** — a block at a **`box`** is not §A, so "at a
    `mutBorrow`" is load-bearing in the marker. -/
theorem control_flip_subst_box_not_sectionA {p : Variance}
    (T_d : TypeDecl) (σ₀ : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    ¬ GenChain.HasSectionA (D := D) (Δ := Δ) (Γ := Γ)
      (GenChain.single
        (Gen.flip (Gen.subst (p := p) T_d (.box σ₀) αs αs' τs τs' hv hwf har hα
          hτsh hok ps))) := id

end SectionAUniformity
end BorrowCheck.BC

/-! ## §5 — axiom audit (every declaration in this module) -/

#print axioms BorrowCheck.BC.SectionAUniformity.Gen.IsSubstMutBorrow
#print axioms BorrowCheck.BC.SectionAUniformity.Gen.IsSectionA
#print axioms BorrowCheck.BC.SectionAUniformity.GenChain.HasSectionA
#print axioms BorrowCheck.BC.SectionAUniformity.asMutBorrowB?_flip_subst_eq_none
#print axioms BorrowCheck.BC.SectionAUniformity.asMutBorrowB?_eq_none_of_isSectionA
#print axioms BorrowCheck.BC.SectionAUniformity.asMutBorrow?_eq_none_of_hasSectionA
#print axioms BorrowCheck.BC.SectionAUniformity.composeMutBorrow_guard_declines
#print axioms BorrowCheck.BC.SectionAUniformity.control_hasSectionA_inhabited
#print axioms BorrowCheck.BC.SectionAUniformity.control_flip_base_not_sectionA
#print axioms BorrowCheck.BC.SectionAUniformity.control_flip_subst_box_not_sectionA
