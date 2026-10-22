/-
  BorrowCheck.BC.Proofs.DeepTF.Basic — elementary facts about the deep trans-free
  forms: retargeting the shared-loan index, compatibility and well-formedness
  through soundness, the composition package at variance-indexed premises, and
  variance-indexed smart constructors. Deep counterparts of the corresponding
  sections of `TransFree.lean`.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.HeightExists

@[expose] public section

namespace BorrowCheck.BC

/-- **Weakening in `Α`.** -/
private theorem SubtypeDTF.mono_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Value}
    (h : SubtypeDTF D Δ Γ Α v₀ v₁) (hsub : Α ⊆ Α') :
    SubtypeDTF D Δ Γ Α' v₀ v₁ :=
  h.retarget_alpha (AlphaRetarget.of_subset hsub)

/-- A derivation with no enclosing shared loan is a derivation at any `Α`. -/
theorem SubtypeDTF.of_empty_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeDTF D Δ Γ ∅ v₀ v₁) :
    SubtypeDTF D Δ Γ Α v₀ v₁ :=
  h.mono_alpha (Finset.empty_subset Α)

/-- Moving the innermost element of the index up the lifetime order. -/
theorem SubtypeDTF.relax_insert {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {β β' : Option Lifetime} {v₀ v₁ : Value}
    (h : SubtypeDTF D Δ Γ (insert β Α) v₀ v₁) (hle : LftLe Γ β β') :
    SubtypeDTF D Δ Γ (insert β' Α) v₀ v₁ :=
  h.retarget_alpha (AlphaRetarget.same.insert_le hle)

/-! ### Variance-indexed projections for `SharedVDTF` -/

theorem SharedVDTF.out_cov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SharedVDTF D Δ Γ .covariant τ τ') : SharedDTF D Δ Γ τ τ' := by
  cases h with | covariant h₀ => exact h₀

theorem SharedVDTF.out_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SharedVDTF D Δ Γ .contravariant τ τ') : SharedDTF D Δ Γ τ' τ := by
  cases h with | contravariant h₀ => exact h₀

theorem SharedVDTF.out_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SharedVDTF D Δ Γ .invariant τ τ') :
    SharedDTF D Δ Γ τ τ' ∧ SharedDTF D Δ Γ τ' τ := by
  cases h with | invariant h₀ h₁ => exact ⟨h₀, h₁⟩

theorem SharedVDTF.of_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {τ τ' : Value}
    (hpq : p ≤ q) (h : SharedVDTF D Δ Γ q τ τ') : SharedVDTF D Δ Γ p τ τ' := by
  rcases Variance.le_elim hpq with rfl | rfl
  · cases h with
    | invariant h₀ h₁ =>
        cases p
        · exact .covariant h₀
        · exact .contravariant h₁
        · exact .invariant h₀ h₁
  · exact h

theorem SharedVDTF.of_reverse {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : SharedVDTF D Δ Γ p.reverse τ τ') : SharedVDTF D Δ Γ p τ' τ := by
  cases p
  · cases h with | contravariant h₀ => exact .covariant h₀
  · cases h with | covariant h₀ => exact .contravariant h₀
  · cases h with | invariant h₀ h₁ => exact .invariant h₁ h₀

theorem SharedVDTF.of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : SharedDTF D Δ Γ τ τ') (h' : SharedDTF D Δ Γ τ' τ) :
    SharedVDTF D Δ Γ p τ τ' := by
  cases p
  · exact .covariant h
  · exact .contravariant h'
  · exact .invariant h h'

theorem SharedVDTF.refl_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ : Value} : SharedVDTF D Δ Γ p τ τ :=
  SharedVDTF.of_both (.refl rfl) (.refl rfl)

/-! ### Compatibility and well-formedness, routed through soundness -/

theorem SubtypeDTF.toCompat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeDTF D Δ Γ Α v₀ v₁)
    (h₀ : v₀.WellFormedL D Δ) (hc : v₀.Closed := by lcv_close) : Compat D v₀ v₁ :=
  h.toSubtype.toCompatRec hD h₀ hc

/-- `SubtypeDTF.toCompat` read from the target. -/
theorem SubtypeDTF.toCompat_target {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeDTF D Δ Γ Α v₀ v₁)
    (h₁ : v₁.WellFormedL D Δ) (hc : v₁.Closed := by lcv_close) : Compat D v₀ v₁ :=
  h.toSubtype.toCompatRec_target hD h₁ hc

/-- Trans-free subtyping preserves recursive well-formedness. -/
theorem SubtypeDTF.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeDTF D Δ Γ Α v₀ v₁)
    (hc : v₀.Closed := by lcv_close) :
    v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ :=
  h.toSubtype.wellFormedL_iff hD hc

/-! ### The composition package carried at variance-indexed premises

Mirror of `SharedSubtypeV.Comp`: at a variance-indexed premise `a ≤_q b` the
four one-sided compositions are recorded separately, each guarded by the
polarity that makes it available. This is the shape the `Subtype-Adt` case
composes. -/

/-- The composition package for a variance-indexed trans-free premise. The
    premise itself sits at the empty index — that is where `SubtypeV`'s three
    constructors put theirs — but the *partner* is arbitrary: composing against
    a derivation at `∅` imposes no constraint on the ambient index, since
    `AlphaRetarget Γ ∅ Α` holds for every `Α`. `SubstHdrDTF` needs that
    generality. A composition whose source is the partner needs the `callable` part
    of the partner's well-formedness. -/
def SubtypeVDTF.Comp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (q : Variance)
    (a b : Value) : Prop :=
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {z : Value}, Ctx.Le Γ Γ' →
      a.Closed → z.Closed → SubtypeDTF D Δ Γ' Α b z → SubtypeDTF D Δ Γ' Α a z) ∧
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      w.Closed → b.Closed → SubtypeDTF D Δ Γ' Α w a →
      (hcs : w.WellFormedCS D Δ := by cs_close) → SubtypeDTF D Δ Γ' Α w b) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {z : Value}, Ctx.Le Γ Γ' →
      b.Closed → z.Closed → SubtypeDTF D Δ Γ' Α a z → SubtypeDTF D Δ Γ' Α b z) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      w.Closed → a.Closed → SubtypeDTF D Δ Γ' Α w b →
      (hcs : w.WellFormedCS D Δ := by cs_close) → SubtypeDTF D Δ Γ' Α w a)

/-- The composition package for a variance-indexed deep shared premise. -/
def SharedVDTF.Comp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (q : Variance)
    (a b : Value) : Prop :=
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {z : Value}, Ctx.Le Γ Γ' →
      a.Closed → z.Closed → SharedDTF D Δ Γ' b z → SharedDTF D Δ Γ' a z) ∧
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      w.Closed → b.Closed → SharedDTF D Δ Γ' w a → SharedDTF D Δ Γ' w b) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {z : Value}, Ctx.Le Γ Γ' →
      b.Closed → z.Closed → SharedDTF D Δ Γ' a z → SharedDTF D Δ Γ' b z) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      w.Closed → a.Closed → SharedDTF D Δ Γ' w b → SharedDTF D Δ Γ' w a)

/-- `Z` avoids the live lifetimes of `Γ` and the two compared types. -/
def AvoidX (Z : Finset Lifetime) (Γ : LftCtx) (a b : Value) : Prop :=
  (∀ z ∈ Z, z ∉ Γ.live) ∧ (∀ z ∈ Z, z ∉ a.allLifetimes) ∧ (∀ z ∈ Z, z ∉ b.allLifetimes)

theorem AvoidX.empty {Γ : LftCtx} {a b : Value} : AvoidX ∅ Γ a b :=
  ⟨by simp, by simp, by simp⟩

/-- `SubtypeVDTF.Comp` in every weakening of the context *except on* lifetimes
    avoiding the context and the compared types. A composition whose source is the
    partner needs the `callable` part of the partner's well-formedness. -/
def SubtypeVDTF.CompX (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (q : Variance)
    (a b : Value) : Prop :=
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {z : Value} {Z : Finset Lifetime},
      Ctx.LeExcept Z Γ Γ' → AvoidX Z Γ a b →
      a.Closed → z.Closed → SubtypeDTF D Δ Γ' Α b z → SubtypeDTF D Δ Γ' Α a z) ∧
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value} {Z : Finset Lifetime},
      Ctx.LeExcept Z Γ Γ' → AvoidX Z Γ a b →
      w.Closed → b.Closed → SubtypeDTF D Δ Γ' Α w a →
      (hcs : w.WellFormedCS D Δ := by cs_close) → SubtypeDTF D Δ Γ' Α w b) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {z : Value} {Z : Finset Lifetime},
      Ctx.LeExcept Z Γ Γ' → AvoidX Z Γ a b →
      b.Closed → z.Closed → SubtypeDTF D Δ Γ' Α a z → SubtypeDTF D Δ Γ' Α b z) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value} {Z : Finset Lifetime},
      Ctx.LeExcept Z Γ Γ' → AvoidX Z Γ a b →
      w.Closed → a.Closed → SubtypeDTF D Δ Γ' Α w b →
      (hcs : w.WellFormedCS D Δ := by cs_close) → SubtypeDTF D Δ Γ' Α w a)

/-- `SharedVDTF.Comp` in every weakening of the context except on avoided lifetimes. -/
def SharedVDTF.CompX (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (q : Variance)
    (a b : Value) : Prop :=
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {z : Value} {Z : Finset Lifetime},
      Ctx.LeExcept Z Γ Γ' → AvoidX Z Γ a b →
      a.Closed → z.Closed → SharedDTF D Δ Γ' b z → SharedDTF D Δ Γ' a z) ∧
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {w : Value} {Z : Finset Lifetime},
      Ctx.LeExcept Z Γ Γ' → AvoidX Z Γ a b →
      w.Closed → b.Closed → SharedDTF D Δ Γ' w a → SharedDTF D Δ Γ' w b) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {z : Value} {Z : Finset Lifetime},
      Ctx.LeExcept Z Γ Γ' → AvoidX Z Γ a b →
      b.Closed → z.Closed → SharedDTF D Δ Γ' a z → SharedDTF D Δ Γ' b z) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {w : Value} {Z : Finset Lifetime},
      Ctx.LeExcept Z Γ Γ' → AvoidX Z Γ a b →
      w.Closed → a.Closed → SharedDTF D Δ Γ' w b → SharedDTF D Δ Γ' w a)

/-- Compose the package on the left of a variance-indexed partner. -/
private theorem SubtypeVDTF.Comp.compL {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {a b c : Value}
    (h : SubtypeVDTF.Comp D Δ Γ q a b) (hΓ : Ctx.Le Γ Γ') (ha : a.Closed) (hc : c.Closed)
    (hcs : c.WellFormedCS D Δ)
    (g : SubtypeVDTF D Δ Γ' q b c) : SubtypeVDTF D Δ Γ' q a c := by
  cases g with
  | covariant g => exact .covariant (h.1 Variance.le_refl hΓ ha hc g)
  | contravariant g => exact .contravariant (h.2.2.2 Variance.le_refl hΓ hc ha g)
  | invariant g g' =>
      exact .invariant (h.1 Variance.le_invariant hΓ ha hc g)
        (h.2.2.2 Variance.le_invariant hΓ hc ha g')

/-- Compose the package on the right of a variance-indexed partner. -/
private theorem SubtypeVDTF.Comp.compR {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {a b c : Value}
    (h : SubtypeVDTF.Comp D Δ Γ q a b) (hΓ : Ctx.Le Γ Γ') (hb : b.Closed) (hc : c.Closed)
    (hcs : c.WellFormedCS D Δ)
    (g : SubtypeVDTF D Δ Γ' q c a) : SubtypeVDTF D Δ Γ' q c b := by
  cases g with
  | covariant g => exact .covariant (h.2.1 Variance.le_refl hΓ hc hb g)
  | contravariant g => exact .contravariant (h.2.2.1 Variance.le_refl hΓ hb hc g)
  | invariant g g' =>
      exact .invariant (h.2.1 Variance.le_invariant hΓ hc hb g)
        (h.2.2.1 Variance.le_invariant hΓ hb hc g')

/-! ### Variance-indexed smart constructors for `SubtypeVDTF`

Trans-free mirrors of the `SubtypeV.*` congruence combinators in
`BC/Proofs/Variance.lean`. These are the building blocks of the trans-free
declared-field-type transport `WfVariance.substDeclDTF` below. -/

theorem SubtypeVDTF.of_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {τ τ' : Value}
    (hpq : p ≤ q) (h : SubtypeVDTF D Δ Γ q τ τ') : SubtypeVDTF D Δ Γ p τ τ' := by
  rcases Variance.le_elim hpq with rfl | rfl
  · cases h with
    | invariant h₀ h₁ =>
        cases p
        · exact .covariant h₀
        · exact .contravariant h₁
        · exact .invariant h₀ h₁
  · exact h

theorem SubtypeVDTF.of_reverse {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : SubtypeVDTF D Δ Γ p.reverse τ τ') : SubtypeVDTF D Δ Γ p τ' τ := by
  cases p
  · cases h with | contravariant h₀ => exact .covariant h₀
  · cases h with | covariant h₀ => exact .contravariant h₀
  · cases h with | invariant h₀ h₁ => exact .invariant h₁ h₀

theorem SubtypeVDTF.out_cov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SubtypeVDTF D Δ Γ .covariant τ τ') : SubtypeDTF D Δ Γ ∅ τ τ' := by
  cases h with | covariant h₀ => exact h₀

theorem SubtypeVDTF.out_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SubtypeVDTF D Δ Γ .contravariant τ τ') : SubtypeDTF D Δ Γ ∅ τ' τ := by
  cases h with | contravariant h₀ => exact h₀

theorem SubtypeVDTF.out_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SubtypeVDTF D Δ Γ .invariant τ τ') :
    SubtypeDTF D Δ Γ ∅ τ τ' ∧ SubtypeDTF D Δ Γ ∅ τ' τ := by
  cases h with | invariant h₀ h₁ => exact ⟨h₀, h₁⟩

private theorem SubtypeVDTF.of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : SubtypeDTF D Δ Γ ∅ τ τ') (h' : SubtypeDTF D Δ Γ ∅ τ' τ) :
    SubtypeVDTF D Δ Γ p τ τ' := by
  cases p
  · exact .covariant h
  · exact .contravariant h'
  · exact .invariant h h'

theorem SubtypeVDTF.refl_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ : Value} : SubtypeVDTF D Δ Γ p τ τ :=
  SubtypeVDTF.of_both (.refl rfl) (.refl rfl)

theorem SubtypeVDTF.botV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (hc : Compat D a b) (wa : a.WellFormed D Δ) (wb : b.WellFormed D Δ) :
    SubtypeVDTF D Δ Γ p (.bot a) (.bot b) :=
  SubtypeVDTF.of_both
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl hc)) wb)
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl (Compat.symm hc))) wa)

theorem SubtypeVDTF.boxV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Value} (h : SubtypeVDTF D Δ Γ p τ τ') :
    SubtypeVDTF D Δ Γ p (.box τ) (.box τ') := by
  cases p
  · exact .covariant (.box rfl rfl h.out_cov)
  · exact .contravariant (.box rfl rfl h.out_contra)
  · exact .invariant (.box rfl rfl h.out_inv.1) (.box rfl rfl h.out_inv.2)

theorem SubtypeVDTF.tupleV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), SubtypeVDTF D Δ Γ p τs[i] τs'[i]) :
    SubtypeVDTF D Δ Γ p (.tuple τs) (.tuple τs') := by
  cases p
  · exact .covariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_cov)
  · exact .contravariant
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_contra)
  · exact .invariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_inv.1)
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_inv.2)

theorem SubtypeVDTF.mutBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (hlft : LftComp Γ p α β)
    (hp : SubtypeVDTF D Δ Γ p.reverse τ_p τ'_p)
    (hc : SubtypeVDTF D Δ Γ p τ_c τ'_c)
    (wp : τ_p.WellFormed D Δ) (wp' : τ'_p.WellFormed D Δ) :
    SubtypeVDTF D Δ Γ p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p
  · exact .covariant (.mutBorrow rfl rfl hlft hp.out_contra hc.out_cov.of_empty_alpha wp')
  · exact .contravariant (.mutBorrow rfl rfl hlft hp.out_cov hc.out_contra.of_empty_alpha wp)
  · exact .invariant
      (.mutBorrow rfl rfl hlft.2 hp.out_inv.2 hc.out_inv.1.of_empty_alpha wp')
      (.mutBorrow rfl rfl hlft.1 hp.out_inv.1 hc.out_inv.2.of_empty_alpha wp)

theorem SubtypeVDTF.resLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
    (hα : LftComp Γ p α α') (hβ : LftComp Γ p.reverse β β')
    (hp : SubtypeVDTF D Δ Γ p.reverse τ_p τ'_p)
    (hc : SubtypeVDTF D Δ Γ p τ_c τ'_c) (hf : SubtypeVDTF D Δ Γ p τ_f τ'_f)
    (wp : τ_p.WellFormed D Δ) (wp' : τ'_p.WellFormed D Δ) :
    SubtypeVDTF D Δ Γ p (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ'_p τ'_c β' τ'_f) := by
  cases p with
  | covariant =>
      exact .covariant
        (.resLoan rfl rfl hα hβ hp.out_contra hc.out_cov.of_empty_alpha hf.out_cov wp')
  | contravariant =>
      exact .contravariant
        (.resLoan rfl rfl hα hβ hp.out_cov hc.out_contra.of_empty_alpha hf.out_contra wp)
  | invariant =>
      exact .invariant
        (.resLoan rfl rfl hα.2 hβ.1 hp.out_inv.2 hc.out_inv.1.of_empty_alpha hf.out_inv.1 wp')
        (.resLoan rfl rfl hα.1 hβ.2 hp.out_inv.1 hc.out_inv.2.of_empty_alpha hf.out_inv.2 wp)

theorem SubtypeVDTF.resBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value}
    (hα : LftComp Γ p.reverse α α') (hβ : LftComp Γ p β β')
    (hp : SubtypeVDTF D Δ Γ p τ_p τ'_p) (hf : SubtypeVDTF D Δ Γ p.reverse τ_f τ'_f)
    (wf : τ_f.WellFormed D Δ) (wf' : τ'_f.WellFormed D Δ) :
    SubtypeVDTF D Δ Γ p (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f) := by
  cases p with
  | covariant =>
      exact .covariant (.resBorrow rfl rfl hα hβ hp.out_cov.of_empty_alpha hf.out_contra wf')
  | contravariant =>
      exact .contravariant (.resBorrow rfl rfl hα hβ hp.out_contra.of_empty_alpha hf.out_cov wf)
  | invariant =>
      exact .invariant (.resBorrow rfl rfl hα.1 hβ.2 hp.out_inv.1.of_empty_alpha hf.out_inv.2 wf')
        (.resBorrow rfl rfl hα.2 hβ.1 hp.out_inv.2.of_empty_alpha hf.out_inv.1 wf)

theorem SubtypeVDTF.shrBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p α β) (h : SharedVDTF D Δ Γ p τ τ') :
    SubtypeVDTF D Δ Γ p (.shrBorrow α τ) (.shrBorrow β τ') := by
  cases p
  · exact .covariant (.shrBorrow rfl rfl hlft h.out_cov)
  · exact .contravariant (.shrBorrow rfl rfl hlft h.out_contra)
  · exact .invariant (.shrBorrow rfl rfl hlft.2 h.out_inv.1)
      (.shrBorrow rfl rfl hlft.1 h.out_inv.2)

theorem SubtypeVDTF.mutLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : SubtypeVDTF D Δ Γ p τ τ') :
    SubtypeVDTF D Δ Γ p (.mutLoan α τ) (.mutLoan β τ') := by
  cases p
  · exact .covariant (.mutLoan rfl rfl hlft h.out_cov)
  · exact .contravariant (.mutLoan rfl rfl hlft h.out_contra)
  · exact .invariant (.mutLoan rfl rfl hlft.1 h.out_inv.1)
      (.mutLoan rfl rfl hlft.2 h.out_inv.2)

theorem SubtypeVDTF.shrLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : SubtypeVDTF D Δ Γ p τ τ') :
    SubtypeVDTF D Δ Γ p (.shrLoan α τ) (.shrLoan β τ') := by
  /- `Subtype-SharedLoan` recurses under the *target*'s shared loan, so its
     premise sits at `insert β ∅`; `SubtypeDTF.of_empty_alpha` puts it there. -/
  cases p
  · exact .covariant (.shrLoan rfl rfl hlft h.out_cov.of_empty_alpha)
  · exact .contravariant (.shrLoan rfl rfl hlft h.out_contra.of_empty_alpha)
  · exact .invariant (.shrLoan rfl rfl hlft.1 h.out_inv.1.of_empty_alpha)
      (.shrLoan rfl rfl hlft.2 h.out_inv.2.of_empty_alpha)

theorem SubtypeVDTF.adt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {U_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ (p.compose (U_d.lftVariance i)) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVDTF D Δ Γ (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), U_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ τs'[j].Callable D Δ)
    (w : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ)
    (w' : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ) :
    SubtypeVDTF D Δ Γ p (.adt U (αs.map LftVar.ofOpt) τs) (.adt U (αs'.map LftVar.ofOpt) τs') := by
  have hcall' := Value.Callable.adtArgs_symm hlenτ hcall
  cases p
  · exact .covariant (.adt rfl rfl hd hlenα hα hlenτ hτ hcall w' w)
  · refine .contravariant (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_ hcall' w w')
    · intro i hi
      exact LftComp.of_reverse (hα i (by omega))
    · intro j hj
      exact SubtypeVDTF.of_reverse (hτ j (by omega))
  · refine .invariant (.adt rfl rfl hd hlenα ?_ hlenτ ?_ hcall w' w)
      (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_ hcall' w w')
    · exact fun i hi => LftComp.of_le Variance.le_invariant (hα i hi)
    · exact fun j hj => SubtypeVDTF.of_le Variance.le_invariant (hτ j hj)
    · exact fun i hi =>
        LftComp.of_reverse (p := U_d.lftVariance i)
          (LftComp.of_le Variance.le_invariant (hα i (by omega)))
    · exact fun j hj =>
        SubtypeVDTF.of_reverse (p := U_d.tyVarVariance j)
          (SubtypeVDTF.of_le Variance.le_invariant (hτ j (by omega)))

theorem SubtypeVDTF.consV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {n : Nat}
    {τs τs' υs υs' : List Value}
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), SubtypeVDTF D Δ Γ p υs[k] υs'[k])
    (w : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ)
    (w' : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ) :
    SubtypeVDTF D Δ Γ p (.cons U n τs υs) (.cons U n τs' υs') := by
  cases p with
  | covariant =>
      exact .covariant (.cons rfl rfl hlenτ hτ hlen (fun k hk => (h k hk).out_cov) w')
  | contravariant =>
      exact .contravariant (.cons rfl rfl hlenτ.symm
        (fun j hj => (hτ j (by omega)).symm) hlen.symm
        (fun k hk => (h k (by omega)).out_contra) w)
  | invariant =>
      exact .invariant
        (.cons rfl rfl hlenτ hτ hlen (fun k hk => (h k hk).out_inv.1) w')
        (.cons rfl rfl hlenτ.symm (fun j hj => (hτ j (by omega)).symm)
          hlen.symm (fun k hk => (h k (by omega)).out_inv.2) w)

theorem SubtypeVDTF.map_shape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ps : Nat → Variance} {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVDTF D Δ Γ (ps j) τs[j] (τs'[j]'(by omega))) :
    τs.map Value.shape = τs'.map Value.shape := by
  refine List.ext_getElem (by simp [hlen]) (fun i h₀ h₁ => ?_)
  simp only [List.length_map] at h₀ h₁
  simp only [List.getElem_map]
  exact (hτ i h₀).toSubtypeV.toShape


end BorrowCheck.BC

end
