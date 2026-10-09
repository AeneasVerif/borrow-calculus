/-
  BorrowCheck.BC.Proofs.Variance — soundness of the declared variances.

  The main results, `WfVariance.substDecl` and `WfVariance.substDeclShared`, say
  that instantiating a *declared* type is monotone in the declared variances:
  comparing the lifetime and type arguments at the variance declared for the
  corresponding binder is enough to compare the instantiated types.
  `TypeDecl.fieldTypes_sharedSubtype` specialises them to the field types of a
  constructor, which is what `SharedSubtype-Cons-Adt` and
  `SharedSubtype-Adt-Struct` compare against; its plain-subtyping counterpart
  `TypeDecl.fieldTypes_subtype` lives in `BC.Proofs.ToShared`, because it needs
  the shared bridge.
-/
module

public import BorrowCheck.BC.DeclWellFormed
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.FnVars
public import BorrowCheck.BC.Proofs.SubtypeToShared

@[expose] public section

namespace BorrowCheck.BC

/-! ### Elementary facts about the variance ordering -/

theorem Variance.le_invariant {p : Variance} : p ≤ Variance.invariant := trivial

/-- The variance ordering is reflexive. -/
theorem Variance.le_refl {p : Variance} : p ≤ p := by
  cases p with
  | covariant => trivial
  | contravariant => trivial
  | invariant => trivial

/-- `p ≤ q` holds exactly when `q` is invariance or the two coincide. -/
theorem Variance.le_elim {p q : Variance} (h : p ≤ q) :
    q = .invariant ∨ p = q := by
  cases q
  · exact Or.inr h
  · exact Or.inr h
  · exact Or.inl rfl

/-- `invariant` is the bottom of `Variance.Le`, so only invariance is above it. -/
theorem Variance.eq_invariant_of_le {p : Variance}
    (h : (Variance.invariant : Variance) ≤ p) : p = .invariant := by
  cases p
  · exact absurd h (by simp [LE.le, Variance.Le])
  · exact absurd h (by simp [LE.le, Variance.Le])
  · rfl

/-- Covariance and contravariance are incomparable. -/
theorem Variance.contravariant_not_le_covariant :
    ¬ ((Variance.contravariant : Variance) ≤ Variance.covariant) := by
  simp [LE.le, Variance.Le]

/-- Covariance and contravariance are incomparable. -/
theorem Variance.covariant_not_le_contravariant :
    ¬ ((Variance.covariant : Variance) ≤ Variance.contravariant) := by
  simp [LE.le, Variance.Le]

/-- Variance-indexed subtyping is preserved by context weakening. -/
theorem SubtypeV.mono {Γ Γ' : LftCtx} {p : Variance} {a b : Value}
    (hΓ : Ctx.Le Γ Γ') (h : SubtypeV D Δ Γ p a b) :
    SubtypeV D Δ Γ' p a b := by
  cases h with
  | covariant h => exact .covariant (h.mono hΓ)
  | contravariant h => exact .contravariant (h.mono hΓ)
  | invariant h₀ h₁ => exact .invariant (h₀.mono hΓ) (h₁.mono hΓ)

/-- Variance-indexed shared subtyping is preserved by context weakening. -/
theorem SharedSubtypeV.mono {Γ Γ' : LftCtx} {p : Variance} {a b : Value}
    (hΓ : Ctx.Le Γ Γ') (h : SharedSubtypeV D Δ Γ p a b) :
    SharedSubtypeV D Δ Γ' p a b := by
  cases h with
  | covariant h => exact .covariant (h.mono hΓ)
  | contravariant h => exact .contravariant (h.mono hΓ)
  | invariant h₀ h₁ => exact .invariant (h₀.mono hΓ) (h₁.mono hΓ)

theorem Variance.le_trans {p q r : Variance} (h₀ : p ≤ q) (h₁ : q ≤ r) : p ≤ r := by
  rcases Variance.le_elim h₁ with rfl | rfl
  · exact Variance.le_invariant
  · exact h₀

theorem Variance.reverse_le_reverse {p q : Variance} (h : p ≤ q) :
    p.reverse ≤ q.reverse := by
  rcases Variance.le_elim h with rfl | rfl
  · exact Variance.le_invariant
  · exact Variance.le_refl

/-- Entering a `q`-position from a polarity that supplies the forward direction
    leaves the comparison at least as strong as `q`. -/
theorem Variance.le_compose {p q : Variance} (hp : Variance.covariant ≤ p) :
    q ≤ p.compose q := by
  cases p with
  | covariant => exact Variance.le_refl
  | contravariant => exact absurd hp (by simp [LE.le, Variance.Le])
  | invariant => exact Variance.le_invariant

theorem Variance.reverse_le_compose {p q : Variance} (hp : Variance.contravariant ≤ p) :
    q.reverse ≤ p.compose q := by
  cases p with
  | covariant => exact absurd hp (by simp [LE.le, Variance.Le])
  | contravariant => exact Variance.le_refl
  | invariant => exact Variance.le_invariant

theorem Variance.compose_le_compose {p q : Variance} (h : p ≤ q) (v : Variance) :
    p.compose v ≤ q.compose v := by
  rcases Variance.le_elim h with rfl | rfl
  · exact Variance.le_invariant
  · exact Variance.le_refl

theorem Variance.compose_assoc (p q v : Variance) :
    (p.compose q).compose v = p.compose (q.compose v) := by
  cases p with
  | covariant => rfl
  | invariant => rfl
  | contravariant =>
      cases q with
      | covariant => rfl
      | invariant => rfl
      | contravariant =>
          cases v with
          | covariant => rfl
          | contravariant => rfl
          | invariant => rfl

theorem Variance.compose_reverse (p q : Variance) :
    (p.compose q).reverse = p.compose q.reverse := by
  cases p with
  | covariant => rfl
  | contravariant => rfl
  | invariant => rfl

theorem Variance.compose_le_compose_right {q v : Variance} (h : q ≤ v) (p : Variance) :
    p.compose q ≤ p.compose v := by
  rcases Variance.le_elim h with rfl | rfl
  · cases p
    · exact Variance.le_invariant
    · exact Variance.le_invariant
    · exact Variance.le_refl
  · exact Variance.le_refl

theorem Variance.compose_covariant (p : Variance) : p.compose .covariant = p := by
  cases p with
  | covariant => rfl
  | contravariant => rfl
  | invariant => rfl

/-! ### Transporting the variance-indexed comparisons -/

/-- A comparison at a *stronger* variance entails the comparison at a weaker one:
    invariance gives both directions, so it entails everything. -/
theorem LftComp.of_le {Γ : LftCtx} {p q : Variance} {α β : Option Lifetime}
    (hpq : p ≤ q) (h : LftComp Γ q α β) : LftComp Γ p α β := by
  rcases Variance.le_elim hpq with rfl | rfl
  · cases p
    · exact h.2
    · exact h.1
    · exact h
  · exact h

/-- Reversing the variance swaps the two compared lifetimes. -/
theorem LftComp.of_reverse {Γ : LftCtx} {p : Variance} {α β : Option Lifetime}
    (h : LftComp Γ p.reverse α β) : LftComp Γ p β α := by
  cases p
  · exact h
  · exact h
  · exact ⟨h.2, h.1⟩

theorem SubtypeV.of_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {τ τ' : Value}
    (hpq : p ≤ q) (h : SubtypeV D Δ Γ q τ τ') : SubtypeV D Δ Γ p τ τ' := by
  rcases Variance.le_elim hpq with rfl | rfl
  · cases h with
    | invariant h₀ h₁ =>
        cases p
        · exact .covariant h₀
        · exact .contravariant h₁
        · exact .invariant h₀ h₁
  · exact h

private theorem SubtypeV.of_reverse {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : SubtypeV D Δ Γ p.reverse τ τ') : SubtypeV D Δ Γ p τ' τ := by
  cases p
  · cases h with | contravariant h₀ => exact .covariant h₀
  · cases h with | covariant h₀ => exact .contravariant h₀
  · cases h with | invariant h₀ h₁ => exact .invariant h₁ h₀

theorem SharedSubtypeV.of_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {τ τ' : Value}
    (hpq : p ≤ q) (h : SharedSubtypeV D Δ Γ q τ τ') :
    SharedSubtypeV D Δ Γ p τ τ' := by
  rcases Variance.le_elim hpq with rfl | rfl
  · cases h with
    | invariant h₀ h₁ =>
        cases p
        · exact .covariant h₀
        · exact .contravariant h₁
        · exact .invariant h₀ h₁
  · exact h

private theorem SharedSubtypeV.of_reverse {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : SharedSubtypeV D Δ Γ p.reverse τ τ') : SharedSubtypeV D Δ Γ p τ' τ := by
  cases p
  · cases h with | contravariant h₀ => exact .covariant h₀
  · cases h with | covariant h₀ => exact .contravariant h₀
  · cases h with | invariant h₀ h₁ => exact .invariant h₁ h₀

/-! ### Building a variance-indexed comparison out of composed premises

The premises of `Subtype-Adt` compare the `i`-th argument at the variance
declared for the `i`-th binder of the ADT. To conclude
`subtype(𝒟, Δ, Γ, p, Υ⟨…⟩, Υ⟨…⟩)` it is therefore enough to have each argument
compared at `compose(p, declared variance)`. -/

private theorem SubtypeV.adt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {U_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ (p.compose (U_d.lftVariance i)) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeV D Δ Γ (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j]) :
    SubtypeV D Δ Γ p (.adt U αs τs) (.adt U αs' τs') := by
  cases p
  · exact .covariant (.adt rfl rfl hd hlenα hα hlenτ hτ)
  · refine .contravariant (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_)
    · intro i hi
      exact LftComp.of_reverse (hα i (by omega))
    · intro j hj
      exact SubtypeV.of_reverse (hτ j (by omega))
  · refine .invariant (.adt rfl rfl hd hlenα ?_ hlenτ ?_)
      (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_)
    · exact fun i hi => LftComp.of_le Variance.le_invariant (hα i hi)
    · exact fun j hj => SubtypeV.of_le Variance.le_invariant (hτ j hj)
    · exact fun i hi =>
        LftComp.of_reverse (p := U_d.lftVariance i)
          (LftComp.of_le Variance.le_invariant (hα i (by omega)))
    · exact fun j hj =>
        SubtypeV.of_reverse (p := U_d.tyVarVariance j)
          (SubtypeV.of_le Variance.le_invariant (hτ j (by omega)))

private theorem SharedSubtypeV.adt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {U_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ (p.compose (U_d.lftVariance i)) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτc : ∀ j (hj : j < τs.length), U_d.callableClause j = true →
      SubtypeV D Δ Γ (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j])
    (hτ : ∀ j (hj : j < τs.length), U_d.callableClause j = false →
      SharedSubtypeV D Δ Γ (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j]) :
    SharedSubtypeV D Δ Γ p (.adt U αs τs) (.adt U αs' τs') := by
  cases p
  · exact .covariant (.adt rfl rfl hd hlenα hα hlenτ hτc hτ)
  · refine .contravariant (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_ ?_)
    · intro i hi
      exact LftComp.of_reverse (hα i (by omega))
    · intro j hj hc
      exact SubtypeV.of_reverse (hτc j (by omega) hc)
    · intro j hj hc
      exact SharedSubtypeV.of_reverse (hτ j (by omega) hc)
  · refine .invariant (.adt rfl rfl hd hlenα ?_ hlenτ ?_ ?_)
      (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_ ?_)
    · exact fun i hi => LftComp.of_le Variance.le_invariant (hα i hi)
    · exact fun j hj hc => SubtypeV.of_le Variance.le_invariant (hτc j hj hc)
    · exact fun j hj hc => SharedSubtypeV.of_le Variance.le_invariant (hτ j hj hc)
    · exact fun i hi =>
        LftComp.of_reverse (p := U_d.lftVariance i)
          (LftComp.of_le Variance.le_invariant (hα i (by omega)))
    · exact fun j hj hc =>
        SubtypeV.of_reverse (p := U_d.tyVarVariance j)
          (SubtypeV.of_le Variance.le_invariant (hτc j (by omega) hc))
    · exact fun j hj hc =>
        SharedSubtypeV.of_reverse (p := U_d.tyVarVariance j)
          (SharedSubtypeV.of_le Variance.le_invariant (hτ j (by omega) hc))

theorem SubtypeV.out_cov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SubtypeV D Δ Γ .covariant τ τ') : Subtype D Δ Γ ∅ τ τ' := by
  cases h with | covariant h₀ => exact h₀

theorem SubtypeV.out_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SubtypeV D Δ Γ .contravariant τ τ') : Subtype D Δ Γ ∅ τ' τ := by
  cases h with | contravariant h₀ => exact h₀

private theorem SubtypeV.out_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SubtypeV D Δ Γ .invariant τ τ') :
    Subtype D Δ Γ ∅ τ τ' ∧ Subtype D Δ Γ ∅ τ' τ := by
  cases h with | invariant h₀ h₁ => exact ⟨h₀, h₁⟩

theorem SharedSubtypeV.out_cov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SharedSubtypeV D Δ Γ .covariant τ τ') : SharedSubtype D Δ Γ τ τ' := by
  cases h with | covariant h₀ => exact h₀

theorem SharedSubtypeV.out_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SharedSubtypeV D Δ Γ .contravariant τ τ') : SharedSubtype D Δ Γ τ' τ := by
  cases h with | contravariant h₀ => exact h₀

theorem SharedSubtypeV.out_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SharedSubtypeV D Δ Γ .invariant τ τ') :
    SharedSubtype D Δ Γ τ τ' ∧ SharedSubtype D Δ Γ τ' τ := by
  cases h with | invariant h₀ h₁ => exact ⟨h₀, h₁⟩

/-! ### Variance-indexed versions of the congruence rules

Each of these is the variance-indexed reading of one subtyping rule. The variance
at which a *lifetime* premise has to be supplied is the composition of the
polarity with the variance of the position: `p` for the lifetime of a borrow
(covariant) and `reverse(p)` for the lifetime of a loan (contravariant). -/

private theorem SubtypeV.tupleV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), SubtypeV D Δ Γ p τs[i] τs'[i]) :
    SubtypeV D Δ Γ p (.tuple τs) (.tuple τs') := by
  cases p
  · exact .covariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_cov)
  · exact .contravariant
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_contra)
  · exact .invariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_inv.1)
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_inv.2)

private theorem SharedSubtypeV.tupleV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), SharedSubtypeV D Δ Γ p τs[i] τs'[i]) :
    SharedSubtypeV D Δ Γ p (.tuple τs) (.tuple τs') := by
  cases p
  · exact .covariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_cov)
  · exact .contravariant
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_contra)
  · exact .invariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_inv.1)
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_inv.2)

private theorem SubtypeV.boxV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Value} (h : SubtypeV D Δ Γ p τ τ') :
    SubtypeV D Δ Γ p (.box τ) (.box τ') := by
  cases p
  · exact .covariant (.box rfl rfl h.out_cov)
  · exact .contravariant (.box rfl rfl h.out_contra)
  · exact .invariant (.box rfl rfl h.out_inv.1) (.box rfl rfl h.out_inv.2)

private theorem SharedSubtypeV.boxV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Value} (h : SharedSubtypeV D Δ Γ p τ τ') :
    SharedSubtypeV D Δ Γ p (.box τ) (.box τ') := by
  cases p
  · exact .covariant (.box rfl rfl h.out_cov)
  · exact .contravariant (.box rfl rfl h.out_contra)
  · exact .invariant (.box rfl rfl h.out_inv.1) (.box rfl rfl h.out_inv.2)

private theorem SubtypeV.fnPtrV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τs τs' : List Value} {τ τ' : Value} (hlen : τs.length = τs'.length)
    (hs : ∀ k (hk : k < τs.length), SubtypeV D Δ Γ p.reverse τs[k] τs'[k])
    (h : SubtypeV D Δ Γ p τ τ') :
    SubtypeV D Δ Γ p (.fnPtr τs τ) (.fnPtr τs' τ') := by
  cases p
  · exact .covariant (.fnPtr rfl rfl hlen (fun k hk => (hs k hk).out_contra) h.out_cov)
  · exact .contravariant
      (.fnPtr rfl rfl hlen.symm (fun k hk => (hs k (by omega)).out_cov) h.out_contra)
  · exact .invariant (.fnPtr rfl rfl hlen (fun k hk => (hs k hk).out_inv.2) h.out_inv.1)
      (.fnPtr rfl rfl hlen.symm (fun k hk => (hs k (by omega)).out_inv.1) h.out_inv.2)

private theorem SharedSubtypeV.fnPtrV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τs τs' : List Value} {τ τ' : Value} (hlen : τs.length = τs'.length)
    (hs : ∀ k (hk : k < τs.length), SubtypeV D Δ Γ p.reverse τs[k] τs'[k])
    (h : SubtypeV D Δ Γ p τ τ') :
    SharedSubtypeV D Δ Γ p (.fnPtr τs τ) (.fnPtr τs' τ') := by
  cases p
  · exact .covariant (.fnPtr rfl rfl hlen (fun k hk => (hs k hk).out_contra) h.out_cov)
  · exact .contravariant
      (.fnPtr rfl rfl hlen.symm (fun k hk => (hs k (by omega)).out_cov) h.out_contra)
  · exact .invariant (.fnPtr rfl rfl hlen (fun k hk => (hs k hk).out_inv.2) h.out_inv.1)
      (.fnPtr rfl rfl hlen.symm (fun k hk => (hs k (by omega)).out_inv.1) h.out_inv.2)

private theorem SubtypeV.mutBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (hlft : LftComp Γ p α β)
    (hp : SubtypeV D Δ Γ p.reverse τ_p τ'_p)
    (hc : SubtypeV D Δ Γ p τ_c τ'_c) :
    SubtypeV D Δ Γ p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p
  · exact .covariant (.mutBorrow rfl rfl hlft hp.out_contra hc.out_cov.of_empty_alpha)
  · exact .contravariant (.mutBorrow rfl rfl hlft hp.out_cov hc.out_contra.of_empty_alpha)
  · exact .invariant
      (.mutBorrow rfl rfl hlft.2 hp.out_inv.2 hc.out_inv.1.of_empty_alpha)
      (.mutBorrow rfl rfl hlft.1 hp.out_inv.1 hc.out_inv.2.of_empty_alpha)

private theorem SharedSubtypeV.mutBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (hlft : LftComp Γ p α β)
    (hp : SharedSubtypeV D Δ Γ p.reverse τ_p τ'_p)
    (hc : SharedSubtypeV D Δ Γ p τ_c τ'_c) :
    SharedSubtypeV D Δ Γ p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p
  · exact .covariant (.mutBorrow rfl rfl hlft hp.out_contra hc.out_cov)
  · exact .contravariant (.mutBorrow rfl rfl hlft hp.out_cov hc.out_contra)
  · exact .invariant
      (.mutBorrow rfl rfl hlft.2 hp.out_inv.2 hc.out_inv.1)
      (.mutBorrow rfl rfl hlft.1 hp.out_inv.1 hc.out_inv.2)

private theorem SubtypeV.resLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
    (hα : LftComp Γ p α α') (hβ : LftComp Γ p.reverse β β')
    (hp : SubtypeV D Δ Γ p.reverse τ_p τ'_p)
    (hc : SubtypeV D Δ Γ p τ_c τ'_c) (hf : SubtypeV D Δ Γ p τ_f τ'_f) :
    SubtypeV D Δ Γ p (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ'_p τ'_c β' τ'_f) := by
  cases p with
  | covariant => exact .covariant (.resLoan rfl rfl hα hβ hp.out_contra hc.out_cov.of_empty_alpha hf.out_cov)
  | contravariant => exact .contravariant (.resLoan rfl rfl hα hβ hp.out_cov hc.out_contra.of_empty_alpha hf.out_contra)
  | invariant =>
      exact .invariant
        (.resLoan rfl rfl hα.2 hβ.1 hp.out_inv.2 hc.out_inv.1.of_empty_alpha hf.out_inv.1)
        (.resLoan rfl rfl hα.1 hβ.2 hp.out_inv.1 hc.out_inv.2.of_empty_alpha hf.out_inv.2)

private theorem SharedSubtypeV.resLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
    (hα : LftComp Γ p α α') (hβ : LftComp Γ p.reverse β β')
    (hp : Compat D τ_p τ'_p)
    (hc : SharedSubtypeV D Δ Γ p τ_c τ'_c) (hf : SharedSubtypeV D Δ Γ p τ_f τ'_f) :
    SharedSubtypeV D Δ Γ p (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ'_p τ'_c β' τ'_f) := by
  cases p with
  | covariant => exact .covariant (.resLoan rfl rfl hα hβ hp hc.out_cov hf.out_cov)
  | contravariant => exact .contravariant (.resLoan rfl rfl hα hβ hp.symm hc.out_contra hf.out_contra)
  | invariant =>
      exact .invariant
        (.resLoan rfl rfl hα.2 hβ.1 hp hc.out_inv.1 hf.out_inv.1)
        (.resLoan rfl rfl hα.1 hβ.2 hp.symm hc.out_inv.2 hf.out_inv.2)

private theorem SubtypeV.resBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value}
    (hα : LftComp Γ p.reverse α α') (hβ : LftComp Γ p β β')
    (hp : SubtypeV D Δ Γ p τ_p τ'_p) (hf : SubtypeV D Δ Γ p.reverse τ_f τ'_f) :
    SubtypeV D Δ Γ p (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f) := by
  cases p with
  | covariant =>
      exact .covariant (.resBorrow rfl rfl hα hβ hp.out_cov.of_empty_alpha hf.out_contra)
  | contravariant =>
      exact .contravariant (.resBorrow rfl rfl hα hβ hp.out_contra.of_empty_alpha hf.out_cov)
  | invariant =>
      exact .invariant (.resBorrow rfl rfl hα.1 hβ.2 hp.out_inv.1.of_empty_alpha hf.out_inv.2)
        (.resBorrow rfl rfl hα.2 hβ.1 hp.out_inv.2.of_empty_alpha hf.out_inv.1)

private theorem SharedSubtypeV.resBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value}
    (hα : LftComp Γ p.reverse α α') (hβ : LftComp Γ p β β')
    (hp : SharedSubtypeV D Δ Γ p τ_p τ'_p) (hf : SharedSubtypeV D Δ Γ p.reverse τ_f τ'_f) :
    SharedSubtypeV D Δ Γ p (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f) := by
  cases p with
  | covariant => exact .covariant (.resBorrow rfl rfl hα hβ hp.out_cov hf.out_contra)
  | contravariant => exact .contravariant (.resBorrow rfl rfl hα hβ hp.out_contra hf.out_cov)
  | invariant =>
      exact .invariant (.resBorrow rfl rfl hα.1 hβ.2 hp.out_inv.1 hf.out_inv.2)
        (.resBorrow rfl rfl hα.2 hβ.1 hp.out_inv.2 hf.out_inv.1)

private theorem SubtypeV.shrBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p α β) (h : SharedSubtypeV D Δ Γ p τ τ') :
    SubtypeV D Δ Γ p (.shrBorrow α τ) (.shrBorrow β τ') := by
  cases p
  · exact .covariant (.shrBorrow rfl rfl hlft h.out_cov)
  · exact .contravariant (.shrBorrow rfl rfl hlft h.out_contra)
  · exact .invariant (.shrBorrow rfl rfl hlft.2 h.out_inv.1)
      (.shrBorrow rfl rfl hlft.1 h.out_inv.2)

private theorem SharedSubtypeV.shrBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p α β) (h : SharedSubtypeV D Δ Γ p τ τ') :
    SharedSubtypeV D Δ Γ p (.shrBorrow α τ) (.shrBorrow β τ') := by
  cases p
  · exact .covariant (.shrBorrow rfl rfl hlft h.out_cov)
  · exact .contravariant (.shrBorrow rfl rfl hlft h.out_contra)
  · exact .invariant (.shrBorrow rfl rfl hlft.2 h.out_inv.1)
      (.shrBorrow rfl rfl hlft.1 h.out_inv.2)

private theorem SubtypeV.mutLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : SubtypeV D Δ Γ p τ τ') :
    SubtypeV D Δ Γ p (.mutLoan α τ) (.mutLoan β τ') := by
  cases p
  · exact .covariant (.mutLoan rfl rfl hlft h.out_cov)
  · exact .contravariant (.mutLoan rfl rfl hlft h.out_contra)
  · exact .invariant (.mutLoan rfl rfl hlft.1 h.out_inv.1)
      (.mutLoan rfl rfl hlft.2 h.out_inv.2)

private theorem SharedSubtypeV.mutLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : SharedSubtypeV D Δ Γ p τ τ') :
    SharedSubtypeV D Δ Γ p (.mutLoan α τ) (.mutLoan β τ') := by
  cases p
  · exact .covariant (.mutLoan rfl rfl hlft h.out_cov)
  · exact .contravariant (.mutLoan rfl rfl hlft h.out_contra)
  · exact .invariant (.mutLoan rfl rfl hlft.1 h.out_inv.1)
      (.mutLoan rfl rfl hlft.2 h.out_inv.2)

private theorem SubtypeV.shrLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : SubtypeV D Δ Γ p τ τ') :
    SubtypeV D Δ Γ p (.shrLoan α τ) (.shrLoan β τ') := by
  /- `Subtype-SharedLoan` recurses under the *target*'s shared loan, so its
     premise sits at `insert β ∅`; `Subtype.of_empty_alpha` puts it there. -/
  cases p
  · exact .covariant (.shrLoan rfl rfl hlft h.out_cov.of_empty_alpha)
  · exact .contravariant (.shrLoan rfl rfl hlft h.out_contra.of_empty_alpha)
  · exact .invariant (.shrLoan rfl rfl hlft.1 h.out_inv.1.of_empty_alpha)
      (.shrLoan rfl rfl hlft.2 h.out_inv.2.of_empty_alpha)

/-- `SharedSubtype-SharedLoan` leaves the lifetimes of the two shared loans
    unconstrained, so no variance premise is needed. -/
private theorem SharedSubtypeV.shrLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α β : Option Lifetime} {τ τ' : Value}
    (h : SharedSubtypeV D Δ Γ p τ τ') :
    SharedSubtypeV D Δ Γ p (.shrLoan α τ) (.shrLoan β τ') := by
  cases p
  · exact .covariant (.shrLoan rfl rfl h.out_cov)
  · exact .contravariant (.shrLoan rfl rfl h.out_contra)
  · exact .invariant (.shrLoan rfl rfl h.out_inv.1) (.shrLoan rfl rfl h.out_inv.2)

private theorem SubtypeV.consV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {n : Nat}
    {τs τs' υs υs' : List Value}
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), SubtypeV D Δ Γ p υs[k] υs'[k]) :
    SubtypeV D Δ Γ p (.cons U n τs υs) (.cons U n τs' υs') := by
  cases p with
  | covariant =>
      exact .covariant (.cons rfl rfl hlenτ hτ hlen fun k hk => (h k hk).out_cov)
  | contravariant =>
      exact .contravariant (.cons rfl rfl hlenτ.symm
        (fun j hj => (hτ j (by omega)).symm) hlen.symm
        fun k hk => (h k (by omega)).out_contra)
  | invariant =>
      exact .invariant
        (.cons rfl rfl hlenτ hτ hlen fun k hk => (h k hk).out_inv.1)
        (.cons rfl rfl hlenτ.symm (fun j hj => (hτ j (by omega)).symm)
          hlen.symm fun k hk => (h k (by omega)).out_inv.2)

private theorem SharedSubtypeV.consV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {n : Nat}
    {τs τs' υs υs' : List Value}
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), SharedSubtypeV D Δ Γ p υs[k] υs'[k]) :
    SharedSubtypeV D Δ Γ p (.cons U n τs υs) (.cons U n τs' υs') := by
  cases p with
  | covariant =>
      exact .covariant (.cons rfl rfl hlenτ hτ hlen fun k hk => (h k hk).out_cov)
  | contravariant =>
      exact .contravariant (.cons rfl rfl hlenτ.symm
        (fun j hj => (hτ j (by omega)).symm) hlen.symm
        fun k hk => (h k (by omega)).out_contra)
  | invariant =>
      exact .invariant
        (.cons rfl rfl hlenτ hτ hlen fun k hk => (h k hk).out_inv.1)
        (.cons rfl rfl hlenτ.symm (fun j hj => (hτ j (by omega)).symm)
          hlen.symm fun k hk => (h k (by omega)).out_inv.2)

theorem SubtypeV.botV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (hc : Compat D a b) :
    SubtypeV D Δ Γ p (.bot a) (.bot b) :=
  SubtypeV.of_both
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl hc)))
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl (Compat.symm hc))))

private theorem SharedSubtypeV.botV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (hc : Compat D a b) :
    SharedSubtypeV D Δ Γ p (.bot a) (.bot b) :=
  SharedSubtypeV.of_both
    (.bot rfl rfl (Compat.bot rfl hc))
    (.bot rfl rfl (Compat.bot rfl (Compat.symm hc)))

private theorem SubtypeV.refl_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ : Value} : SubtypeV D Δ Γ p τ τ :=
  SubtypeV.of_both (.refl rfl) (.refl rfl)

private theorem SharedSubtypeV.refl_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ : Value} : SharedSubtypeV D Δ Γ p τ τ :=
  SharedSubtypeV.of_both (.refl rfl) (.refl rfl)

/-! ### Variance soundness

Instantiating a type that uses the binders of `T_d` consistently with their
declared variance is monotone in those variances. The instantiation arguments
and the hypotheses about them are quantified *inside* the conclusion so that the
induction on `WfVariance` — whose `𝒟` and `T_d` are indices — does not have to
revert them.

The two statements below are the *shared* and the *regular* half. The shared one
comes first because it does not depend on the regular one, whereas
`WfVariance-SharedBorrow` makes the regular one appeal to it. -/

/-- The binder-indexed shared-subtyping hypothesis on the type arguments. -/
def VarSharedHyp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (τs τs' : List Value) : Prop :=
  ∀ j (hj : j < T_d.typeVars.length),
    SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))

/-- The binder-indexed subtyping hypothesis on the type arguments of the type
    variables in `X`. -/
def VarSubHyp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (τs τs' : List Value) (X : Finset String) : Prop :=
  ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ X →
    SubtypeV D Δ Γ (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))

theorem VarSubHyp.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Value} {X Y : Finset String} (h : VarSubHyp D Δ Γ T_d τs τs' X)
    (hXY : Y ⊆ X) : VarSubHyp D Δ Γ T_d τs τs' Y :=
  fun j hj hm => h j hj (hXY hm)

/-- The shared half of variance soundness: instantiating `τ` with type
    arguments related by shared subtyping — and by regular subtyping for the
    type variables used inside a function pointer — is monotone. -/
def SubstDeclSharedStmt (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (p : Variance) (τ : Value) : Prop :=
  ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
    τs.map Value.shape = τs'.map Value.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    VarSharedHyp D Δ Γ T_d τs τs' →
    VarSubHyp D Δ Γ T_d τs τs' (τ.fnVars D) →
    SubstWfOk D T_d Δ τs τs' →
    τ.WellFormed D T_d.boundTyVarCtx →
    τ.ArityOk D →
    SharedSubtypeV D Δ Γ p (τ.substDecl T_d αs τs) (τ.substDecl T_d αs' τs')

/-- The regular half of variance soundness: the type variables of `τ` must be
    related by regular subtyping. -/
def SubstDeclStmt (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (p : Variance) (τ : Value) : Prop :=
  ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
    τs.map Value.shape = τs'.map Value.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    VarSubHyp D Δ Γ T_d τs τs' τ.tyvars →
    VarSharedHyp D Δ Γ T_d τs τs' →
    SubstWfOk D T_d Δ τs τs' →
    τ.WellFormed D T_d.boundTyVarCtx →
    τ.ArityOk D →
    SubtypeV D Δ Γ p (τ.substDecl T_d αs τs) (τ.substDecl T_d αs' τs')

private theorem mem_fnVars_union_left {D : DeclCtx} {a : String} {τ₀ τ₁ : Value}
    (h : a ∈ τ₀.fnVars D) : a ∈ τ₀.fnVars D ∪ τ₁.fnVars D :=
  Finset.mem_union_left _ h

/-- Variance soundness, both halves at once: the shared half of a function
    pointer, and of the arguments an ADT marks as callable, needs the regular
    half, which needs the shared half below a shared borrow. -/
theorem WfVariance.substDeclBoth {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {τ : Value}
    (h : WfVariance D shared p T_d τ) :
    SubstDeclSharedStmt D Δ Γ T_d p τ ∧
      (shared = false → SubstDeclStmt D Δ Γ T_d p τ) := by
  induction h with
  | @resLoan _ _ _ _ α β τ_p τ_c τ_f i j hi hj heq hαname hβname hαle hβle _ _ _ ihp ihc ihf =>
      subst heq; subst hαname; subst hβname
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hw ha
        rw [Value.WellFormed.resLoan_iff] at hw
        simp only [Value.substDecl, Option.bind_some]
        exact SharedSubtypeV.resLoanV (LftComp.of_le hαle (hα i hi))
          (LftComp.of_le hβle (hα j hj))
          (Value.compat_substDecl hok hw.2.2.1 ha.1)
          (ihc.1 hs hα hτsh (hτc.mono fun _ hm => by
            simp only [Value.fnVars, Finset.mem_union]; exact .inl (.inr hm))
            hok hw.2.2.2.1 ha.2.1)
          (ihf.1 hs hα hτsh (hτc.mono fun _ hm => by
            simp only [Value.fnVars, Finset.mem_union]; exact .inr hm)
            hok hw.2.2.2.2 ha.2.2)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hw ha
        rw [Value.WellFormed.resLoan_iff] at hw
        simp only [Value.substDecl, Option.bind_some]
        exact SubtypeV.resLoanV (LftComp.of_le hαle (hα i hi))
          (LftComp.of_le hβle (hα j hj))
          ((ihp hsh).2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inl hm))
            hτsh hok hw.2.2.1 ha.1)
          (ihc.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inr hm))
            hτsh hok hw.2.2.2.1 ha.2.1)
          (ihf.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm)
            hτsh hok hw.2.2.2.2 ha.2.2)
  | @resBorrow _ _ _ _ α β τ_p τ_f i j hi hj heq hαname hβname hαle hβle _ _ ihp ihf =>
      subst heq; subst hαname; subst hβname
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hw ha
        rw [Value.WellFormed.resBorrow_iff] at hw
        simp only [Value.substDecl, Option.bind_some]
        exact SharedSubtypeV.resBorrowV (LftComp.of_le hαle (hα i hi))
          (LftComp.of_le hβle (hα j hj))
          (ihp.1 hs hα hτsh (hτc.mono fun _ hm => by
            simp only [Value.fnVars, Finset.mem_union]; exact .inl hm) hok hw.2.1 ha.1)
          (ihf.1 hs hα hτsh (hτc.mono fun _ hm => by
            simp only [Value.fnVars, Finset.mem_union]; exact .inr hm) hok hw.2.2 ha.2)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hw ha
        rw [Value.WellFormed.resBorrow_iff] at hw
        simp only [Value.substDecl, Option.bind_some]
        exact SubtypeV.resBorrowV (LftComp.of_le hαle (hα i hi))
          (LftComp.of_le hβle (hα j hj))
          (ihp.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hτsh hok hw.2.1 ha.1)
          (ihf.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hτsh hok hw.2.2 ha.2)
  | lit heq =>
      subst heq
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ _ _ _ _ _ _ _
        simp only [Value.substDecl]
        exact SharedSubtypeV.refl_self
      · intro _ _ _ _ _ _ _ _ _ _ _ _
        simp only [Value.substDecl]
        exact SubtypeV.refl_self
  | bot heq =>
      subst heq
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ _ _ _ _ hok hwfτ haτ
        rw [Value.WellFormed.bot_iff] at hwfτ
        simp only [Value.substDecl]
        exact SharedSubtypeV.botV (Value.compat_substDecl hok hwfτ haτ)
      · intro _ _ _ _ _ _ _ _ _ hok hwfτ haτ
        rw [Value.WellFormed.bot_iff] at hwfτ
        simp only [Value.substDecl]
        exact SubtypeV.botV (Value.compat_substDecl hok hwfτ haτ)
  | @var _ _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ _ _ hτsh _ _ _ _
        simp only [Value.substDecl]
        exact SharedSubtypeV.of_le hle (hτsh i hi)
      · intro _ _ _ _ _ _ _ hτ _ _ _ _
        simp only [Value.substDecl]
        exact SubtypeV.of_le hle (hτ i hi (by simp [Value.tyvars]))
  | @tuple _ _ _ _ vs heq _ ih =>
      subst heq
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hwfτ haτ
        rw [Value.WellFormed.tuple_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        simp only [Value.substDecl]
        refine SharedSubtypeV.tupleV (by simp) ?_
        intro i hi
        have hi' : i < vs.length := by simpa using hi
        simp only [List.getElem_map]
        exact (ih i hi').1 hs hα hτsh
          (hτc.mono (by
            simp only [Value.fnVars]
            exact Values.fnVars_sub (List.getElem_mem hi')))
          hok (hwfτ vs[i] (List.getElem_mem hi')) (haτ.get i hi')
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ
        rw [Value.WellFormed.tuple_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        simp only [Value.substDecl]
        refine SubtypeV.tupleV (by simp) ?_
        intro i hi
        have hi' : i < vs.length := by simpa using hi
        simp only [List.getElem_map]
        exact (ih i hi').2 hsh hs hα
          (hτ.mono (Value.tyvars_tuple_sub (List.getElem_mem hi')))
          hτsh hok (hwfτ vs[i] (List.getElem_mem hi')) (haτ.get i hi')
  | @fnPtr _ _ _ _ vs v₀ heq _ _ ihs ih =>
      subst heq
      have hfn : (Value.fnPtr vs v₀).fnVars D = (Value.fnPtr vs v₀).tyvars := by
        simp only [Value.fnVars]
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hwfτ haτ
        rw [hfn] at hτc
        rw [Value.WellFormed.fnPtr_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        simp only [Value.substDecl]
        refine SharedSubtypeV.fnPtrV (by simp) (fun k hk => ?_)
          ((ih.2 rfl) hs hα (hτc.mono Value.tyvars_fnPtr_out_sub) hτsh hok hwfτ.2 haτ.2)
        have hk' : k < vs.length := by simpa using hk
        simp only [List.getElem_map]
        exact (ihs k hk').2 rfl hs hα
          (hτc.mono (Value.tyvars_fnPtr_in_sub (List.getElem_mem hk'))) hτsh hok
          (hwfτ.1 vs[k] (List.getElem_mem hk')) (haτ.1.get k hk')
      · intro _ _ _ _ _ hs hα hτ hτsh hok hwfτ haτ
        rw [Value.WellFormed.fnPtr_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        simp only [Value.substDecl]
        refine SubtypeV.fnPtrV (by simp) (fun k hk => ?_)
          ((ih.2 rfl) hs hα (hτ.mono Value.tyvars_fnPtr_out_sub) hτsh hok hwfτ.2 haτ.2)
        have hk' : k < vs.length := by simpa using hk
        simp only [List.getElem_map]
        exact (ihs k hk').2 rfl hs hα
          (hτ.mono (Value.tyvars_fnPtr_in_sub (List.getElem_mem hk'))) hτsh hok
          (hwfτ.1 vs[k] (List.getElem_mem hk')) (haτ.1.get k hk')
  | @box _ _ _ _ v₀ heq _ ih =>
      subst heq
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hwfτ haτ
        simp only [Value.substDecl]
        rw [Value.WellFormed.box_iff] at hwfτ
        exact SharedSubtypeV.boxV (ih.1 hs hα hτsh hτc hok hwfτ haτ)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ
        simp only [Value.substDecl]
        rw [Value.WellFormed.box_iff] at hwfτ
        exact SubtypeV.boxV (ih.2 hsh hs hα (hτ.mono (by simp only [Value.tyvars]; rfl))
          hτsh hok hwfτ haτ)
  | @mutBorrow _ _ _ _ α τ_p τ_c i hi heq hname hle _ _ ihp ihc =>
      subst heq; subst hname
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hwfτ haτ
        simp only [Value.substDecl, Option.bind_some]
        rw [Value.WellFormed.mutBorrow_iff] at hwfτ
        exact SharedSubtypeV.mutBorrowV (LftComp.of_le hle (hα i hi))
          (ihp.1 hs hα hτsh (hτc.mono fun _ hm => by
            simp only [Value.fnVars, Finset.mem_union]; exact .inl hm) hok hwfτ.2.1 haτ.1)
          (ihc.1 hs hα hτsh (hτc.mono fun _ hm => by
            simp only [Value.fnVars, Finset.mem_union]; exact .inr hm) hok hwfτ.2.2 haτ.2)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ
        simp only [Value.substDecl, Option.bind_some]
        rw [Value.WellFormed.mutBorrow_iff] at hwfτ
        exact SubtypeV.mutBorrowV (LftComp.of_le hle (hα i hi))
          (ihp.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hτsh hok hwfτ.2.1 haτ.1)
          (ihc.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hτsh hok hwfτ.2.2 haτ.2)
  | @shrBorrow _ _ _ _ α τ₀ i hi heq hname hle _ ih =>
      subst heq; subst hname
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hwfτ haτ
        simp only [Value.substDecl, Option.bind_some]
        rw [Value.WellFormed.shrBorrow_iff] at hwfτ
        exact SharedSubtypeV.shrBorrowV (LftComp.of_le hle (hα i hi))
          (ih.1 hs hα hτsh hτc hok hwfτ haτ)
      · intro _ _ _ _ _ hs hα hτ hτsh hok hwfτ haτ
        simp only [Value.substDecl, Option.bind_some]
        rw [Value.WellFormed.shrBorrow_iff] at hwfτ
        exact SubtypeV.shrBorrowV (LftComp.of_le hle (hα i hi))
          (ih.1 hs hα hτsh (hτ.mono (by
            simp only [Value.tyvars]; exact Value.fnVars_sub_tyvars τ₀)) hok hwfτ haτ)
  | @mutLoan _ _ _ _ α τ₀ i hi heq hname hle _ ih =>
      subst heq; subst hname
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hwfτ haτ
        simp only [Value.substDecl, Option.bind_some]
        rw [Value.WellFormed.mutLoan_iff] at hwfτ
        exact SharedSubtypeV.mutLoanV (LftComp.of_le hle (hα i hi))
          (ih.1 hs hα hτsh hτc hok hwfτ haτ)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ
        simp only [Value.substDecl, Option.bind_some]
        rw [Value.WellFormed.mutLoan_iff] at hwfτ
        exact SubtypeV.mutLoanV (LftComp.of_le hle (hα i hi))
          (ih.2 hsh hs hα (hτ.mono (by simp only [Value.tyvars]; rfl)) hτsh hok hwfτ haτ)
  | @shrLoanRegular _ _ _ α τ₀ i hi heq hname hle _ ih =>
      subst heq; subst hname
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hwfτ haτ
        simp only [Value.substDecl, Option.bind_some]
        rw [Value.WellFormed.shrLoan_iff] at hwfτ
        exact SharedSubtypeV.shrLoanV (ih.1 hs hα hτsh hτc hok hwfτ haτ)
      · intro _ _ _ _ _ hs hα hτ hτsh hok hwfτ haτ
        simp only [Value.substDecl, Option.bind_some]
        rw [Value.WellFormed.shrLoan_iff] at hwfτ
        exact SubtypeV.shrLoanV (LftComp.of_le hle (hα i hi))
          (ih.2 rfl hs hα (hτ.mono (by simp only [Value.tyvars]; rfl)) hτsh hok hwfτ haτ)
  | @shrLoanShared _ _ _ α τ₀ heq _ ih =>
      subst heq
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hwfτ haτ
        simp only [Value.substDecl]
        rw [Value.WellFormed.shrLoan_iff] at hwfτ
        exact SharedSubtypeV.shrLoanV (ih.1 hs hα hτsh hτc hok hwfτ haτ)
      · intro hsh
        exact absurd hsh (by simp)
  | @adt shared p T_d _ U U_d as ts heq hd _ hlftarg _ _ ihf =>
      subst heq
      refine ⟨?_, ?_⟩
      · intro αs αs' τs τs' hs hα hτsh hτc hok hwfτ haτ
        rw [Value.WellFormed.adt_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        obtain ⟨⟨U_d', hd', _, _⟩, hwfArgs⟩ := hwfτ
        have heq := hd.unique hd'
        subst U_d'
        obtain ⟨U_d', hd', _, hArityArgs⟩ := haτ
        have heq := hd.unique hd'
        subst U_d'
        simp only [Value.substDecl]
        refine SharedSubtypeV.adt hd (by simp) ?_ (by simp) ?_ ?_
        · intro i hi
          simp only [List.length_map] at hi
          obtain ⟨l, hl, hasi, hlei⟩ := hlftarg i hi
          simp only [List.getElem_map, hasi, Option.bind_some]
          exact LftComp.of_le hlei (hα l hl)
        · intro j hj hc
          have hj' : j < ts.length := by simpa using hj
          simp only [List.getElem_map]
          exact (ihf j hj').2 (by simp only [hc, Bool.not_true, Bool.and_false]) hs hα
            (hτc.mono (Value.tyvars_sub_fnVars_adt hd hj' hc)) hτsh hok
            (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
        · intro j hj hc
          have hj' : j < ts.length := by simpa using hj
          simp only [List.getElem_map]
          exact (ihf j hj').1 hs hα hτsh
            (hτc.mono (Value.fnVars_sub_fnVars_adt hd hj' hc)) hok
            (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
      · intro hsh αs αs' τs τs' hs hα hτ hτsh hok hwfτ haτ
        rw [Value.WellFormed.adt_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        obtain ⟨⟨U_d', hd', _, _⟩, hwfArgs⟩ := hwfτ
        have heq := hd.unique hd'
        subst U_d'
        obtain ⟨U_d', hd', _, hArityArgs⟩ := haτ
        have heq := hd.unique hd'
        subst U_d'
        simp only [Value.substDecl]
        refine SubtypeV.adt hd (by simp) ?_ (by simp) ?_
        · intro i hi
          simp only [List.length_map] at hi
          obtain ⟨l, hl, hasi, hlei⟩ := hlftarg i hi
          simp only [List.getElem_map, hasi, Option.bind_some]
          exact LftComp.of_le hlei (hα l hl)
        · intro j hj
          have hj' : j < ts.length := by simpa using hj
          simp only [List.getElem_map]
          exact (ihf j hj').2 (by simp only [hsh, Bool.false_and]) hs hα
            (hτ.mono (Value.tyvars_adt_sub (List.getElem_mem hj'))) hτsh hok
            (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
  | @cons _ _ _ _ _ _ _ υs heq _ ihf =>
      subst heq
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hwfτ haτ
        rw [Value.WellFormed.cons_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        obtain ⟨U_d, hd, harity, hArityArgs, hArityFields⟩ := haτ
        simp only [Value.substDecl]
        refine SharedSubtypeV.consV (by simp) ?_ (by simp) ?_
        · intro j hj
          simp only [List.getElem_map]
          exact Value.compat_substDecl hok
            (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))
            (hArityArgs.get j (by simpa using hj))
        · intro k hk
          have hk' : k < υs.length := by simpa using hk
          simp only [List.getElem_map]
          exact (ihf k hk').1 hs hα hτsh
            (hτc.mono (by
              simp only [Value.fnVars]
              exact Values.fnVars_sub (List.getElem_mem hk'))) hok
            (hwfτ.2.2 _ (List.getElem_mem hk')) (hArityFields.get k hk')
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ
        rw [Value.WellFormed.cons_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        obtain ⟨U_d, hd, harity, hArityArgs, hArityFields⟩ := haτ
        simp only [Value.substDecl]
        refine SubtypeV.consV (by simp) ?_ (by simp) ?_
        · intro j hj
          simp only [List.getElem_map]
          exact Value.compat_substDecl hok
            (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))
            (hArityArgs.get j (by simpa using hj))
        · intro k hk
          have hk' : k < υs.length := by simpa using hk
          simp only [List.getElem_map]
          exact (ihf k hk').2 hsh hs hα
            (hτ.mono (Value.tyvars_cons_sub (List.getElem_mem hk'))) hτsh hok
            (hwfτ.2.2 _ (List.getElem_mem hk')) (hArityFields.get k hk')

/-- Variance soundness for shared subtyping: the type variables used inside a
    function pointer must be related by regular subtyping. -/
theorem WfVariance.substDeclShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {τ : Value}
    (h : WfVariance D shared p T_d τ) : SubstDeclSharedStmt D Δ Γ T_d p τ :=
  h.substDeclBoth.1

/-- Variance soundness for subtyping. -/
theorem WfVariance.substDecl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {τ : Value}
    (h : WfVariance D shared p T_d τ) :
    ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      τs.map Value.shape = τs'.map Value.shape →
      (∀ l (hl : l < T_d.lifetimes.length),
        LftComp Γ (T_d.lifetimes[l]).variance
          (T_d.lftArg αs (T_d.lifetimes[l]).name)
          (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
      (∀ j (hj : j < T_d.typeVars.length),
        SubtypeV D Δ Γ (T_d.typeVars[j]).variance
          ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name))) →
      (∀ j (hj : j < T_d.typeVars.length),
        SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
          ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name))) →
      shared = false →
      SubstWfOk D T_d Δ τs τs' →
      τ.WellFormed D T_d.boundTyVarCtx →
      τ.ArityOk D →
      SubtypeV D Δ Γ p (τ.substDecl T_d αs τs) (τ.substDecl T_d αs' τs') := by
  intro _ _ _ _ hs hα hτ hτsh hsh hok hw ha
  exact h.substDeclBoth.2 hsh hs hα (fun j hj _ => hτ j hj) hτsh hok hw ha

/-! ### From positional to binder-indexed hypotheses

The subtyping rules compare the argument lists *positionally*, whereas
`Value.substDecl` looks the arguments up *by binder name*. The two agree as soon
as the binder names are pairwise distinct, which is part of `TypeDecl.Consistent`. -/

private theorem findIdx?_map_nodup {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ {l : Nat} (hl : l < xs.length),
      xs.findIdx? (fun b => f b = f (xs[l]'hl)) = some l := by
  intro xs
  induction xs with
  | nil => intro _ l hl; simp at hl
  | cons x xs ih =>
      intro hnd l hl
      simp only [List.map_cons, List.nodup_cons] at hnd
      cases l with
      | zero => simp [List.findIdx?_cons]
      | succ l =>
          have hl' : l < xs.length := by simpa using hl
          have hne : ¬ (f x = f (xs[l]'hl')) := fun heq =>
            hnd.1 (by rw [heq]; exact List.mem_map_of_mem (List.getElem_mem hl'))
          show List.findIdx? (fun b => f b = f (xs[l]'hl')) (x :: xs) = some (l + 1)
          simp only [List.findIdx?_cons, decide_eq_true_eq, if_neg hne,
            ih hnd.2 hl']
          rfl

/-- Under distinct binder names, the by-name lifetime lookup is the positional
    one. -/
theorem TypeDecl.lftArg_getElem {T_d : TypeDecl}
    (hnd : (T_d.lifetimes.map LftBinder.name).Nodup)
    {αs : List (Option Lifetime)} {l : Nat} (hl : l < T_d.lifetimes.length) :
    T_d.lftArg αs (T_d.lifetimes[l]).name = (αs[l]?).getD none := by
  simp only [TypeDecl.lftArg, findIdx?_map_nodup LftBinder.name hnd hl]

/-- Under distinct binder names, the by-name type-argument lookup is the
    positional one. -/
theorem TypeDecl.tyArg_getElem {T_d : TypeDecl}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs : List Value} {j : Nat} (hj : j < T_d.typeVars.length) :
    T_d.tyArg τs (T_d.typeVars[j]).name = τs[j]? := by
  simp only [TypeDecl.tyArg, findIdx?_map_nodup TyVarBinder.name hnd hj]

theorem TypeDecl.lftVariance_getElem {T_d : TypeDecl} {l : Nat}
    (hl : l < T_d.lifetimes.length) :
    T_d.lftVariance l = (T_d.lifetimes[l]).variance := by
  simp only [TypeDecl.lftVariance, List.getElem?_eq_getElem hl, Option.map_some,
    Option.getD_some]

theorem TypeDecl.tyVarVariance_getElem {T_d : TypeDecl} {j : Nat}
    (hj : j < T_d.typeVars.length) :
    T_d.tyVarVariance j = (T_d.typeVars[j]).variance := by
  simp only [TypeDecl.tyVarVariance, List.getElem?_eq_getElem hj, Option.map_some,
    Option.getD_some]

theorem TypeDecl.lftArg_bridge {Γ : LftCtx} {T_d : TypeDecl}
    (hnd : (T_d.lifetimes.map LftBinder.name).Nodup)
    {αs αs' : List (Option Lifetime)} (hlen : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) :
    ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name) := by
  intro l hl
  rw [TypeDecl.lftArg_getElem hnd hl, TypeDecl.lftArg_getElem hnd hl,
    ← TypeDecl.lftVariance_getElem hl]
  by_cases hlt : l < αs.length
  · rw [List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem (show l < αs'.length by omega)]
    exact hα l hlt
  · rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (show αs'.length ≤ l by omega)]
    exact LftComp.refl_self

theorem TypeDecl.tyArg_bridge {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ j (hj : j < T_d.typeVars.length),
      SubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
          (.var (T_d.typeVars[j]).name)) := by
  intro j hj
  rw [TypeDecl.tyArg_getElem hnd hj, TypeDecl.tyArg_getElem hnd hj,
    ← TypeDecl.tyVarVariance_getElem hj]
  by_cases hlt : j < τs.length
  · rw [List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem (show j < τs'.length by omega)]
    exact hτ j hlt
  · rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (show τs'.length ≤ j by omega)]
    exact SubtypeV.refl_self

theorem TypeDecl.tyArg_bridgeShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SharedSubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
          (.var (T_d.typeVars[j]).name)) := by
  intro j hj
  rw [TypeDecl.tyArg_getElem hnd hj, TypeDecl.tyArg_getElem hnd hj,
    ← TypeDecl.tyVarVariance_getElem hj]
  by_cases hlt : j < τs.length
  · rw [List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem (show j < τs'.length by omega)]
    exact hτ j hlt
  · rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (show τs'.length ≤ j by omega)]
    exact SharedSubtypeV.refl_self

theorem SubtypeV.toShape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Value} (h : SubtypeV D Δ Γ p τ τ') : τ.shape = τ'.shape := by
  cases h with
  | covariant h => exact h.toShape
  | contravariant h => exact h.toShape.symm
  | invariant h _ => exact h.toShape

theorem SharedSubtypeV.toShape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value} (h : SharedSubtypeV D Δ Γ p τ τ') :
    τ.shape = τ'.shape := by
  cases h with
  | covariant h => exact h.toShape
  | contravariant h => exact h.toShape.symm
  | invariant h _ => exact h.toShape

/-- A declared field of a constructor in range is a declared field of the
    declaration. -/
theorem TypeDecl.ctor_mem {T_d : TypeDecl} {n : Nat}
    (hn : n < T_d.constructors.length) : T_d.ctor n ∈ T_d.constructors := by
  simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
  exact List.getElem_mem hn

/-! ### Variance soundness for the instantiated field types

Explicit variance comparisons transport `𝒟[Υ].fieldTypes n ᾱ? τ̄` between
instantiations. Constructor subtyping instead supplies layout compatibility,
so it does not in general recover these variance premises. -/

/-- An empty structure can unfold and refold with a live lifetime that does not
    satisfy the old folded-header variance inversion. -/
private theorem Subtype.emptyStruct_lifetime_change
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {T : String} {T_d : TypeDecl} {α : Lifetime}
    (hd : D.HasTypeDecl T T_d) (hone : T_d.constructors.length = 1)
    (hfields : (T_d.ctor 0).fields = []) (hlen : T_d.lifetimes.length = 1)
    (hvariance : T_d.lftVariance 0 = .covariant) (hlive : LftLive Γ α) :
    Subtype D Δ Γ Α (.adt T [none] []) (.adt T [some α] []) ∧
      ¬ LftComp Γ (T_d.lftVariance 0) none (some α) := by
  constructor
  · apply Subtype.transRule (v₁ := .cons T 0 [] [])
    · refine .adtStruct rfl rfl hd (by simpa using hlen.symm) hone rfl ?_ ?_ rfl ?_
      · intro j hj
        simp at hj
      · simp [TypeDecl.fieldTypes, hfields]
      · intro k hk
        simp at hk
    · refine .consAdt rfl rfl hd (by simpa using hlen.symm) rfl ?_ (by omega) ?_ rfl ?_
      · intro j hj
        simp at hj
      · simp [TypeDecl.fieldTypes, hfields]
      · intro k hk
        simp at hk
  · rw [hvariance]
    exact LftLe.not_le_none hlive

/-- Inverting a well-formed ADT subtyping step gives equal argument arities and
    compatible layout arguments. Lifetime variance comparisons cannot be
    recovered after a derivation unfolds and refolds a constructor.
    Unlike the old variance inversion, this holds at any enclosing-loan set. -/
theorem Subtype.adt_inv {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (h : Subtype D Δ Γ Α (.adt T αs τs) (.adt T αs' τs'))
    (hw : (Value.adt T αs τs).WellFormed D Δ) :
    ∃ _ : αs.length = αs'.length, ∃ _ : τs.length = τs'.length,
      ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j] := by
  obtain ⟨-, hlenα, hlenτ⟩ := h.adt_arity
  have hw' := (h.wellFormed_iff hD).mp hw
  have hshape := h.toShape
  simp only [Value.shape, Shape.adt.injEq, true_and] at hshape
  refine ⟨hlenα, hlenτ, fun j hj => ?_⟩
  exact Compat.ofShape
    ((Value.WellFormed.adt_iff.mp hw).2 _ (List.getElem_mem hj))
    ((Value.WellFormed.adt_iff.mp hw').2 _ (List.getElem_mem (by omega)))
    (Values.shape_map_getElem hshape j hj (by omega))

/-- The type-argument bridge at a single binder, for regular subtyping. -/
theorem TypeDecl.tyArg_bridgeAt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    {j : Nat} (hj : j < T_d.typeVars.length)
    (hτ : ∀ hj' : j < τs.length,
      SubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega))) :
    SubtypeV D Δ Γ (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
        (.var (T_d.typeVars[j]).name)) := by
  rw [TypeDecl.tyArg_getElem hnd hj, TypeDecl.tyArg_getElem hnd hj,
    ← TypeDecl.tyVarVariance_getElem hj]
  by_cases hlt : j < τs.length
  · rw [List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem (show j < τs'.length by omega)]
    exact hτ hlt
  · rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (show τs'.length ≤ j by omega)]
    exact SubtypeV.refl_self

/-- The type-argument bridge at a single binder, for shared subtyping. -/
theorem TypeDecl.tyArg_bridgeSharedAt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    {j : Nat} (hj : j < T_d.typeVars.length)
    (hτ : ∀ hj' : j < τs.length,
      SharedSubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega))) :
    SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
        (.var (T_d.typeVars[j]).name)) := by
  rw [TypeDecl.tyArg_getElem hnd hj, TypeDecl.tyArg_getElem hnd hj,
    ← TypeDecl.tyVarVariance_getElem hj]
  by_cases hlt : j < τs.length
  · rw [List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem (show j < τs'.length by omega)]
    exact hτ hlt
  · rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (show τs'.length ≤ j by omega)]
    exact SharedSubtypeV.refl_self

/-- The premises of `SharedSubtype-Adt` (regular subtyping for the type
    arguments marked as callable, shared subtyping for the others) give the
    shared hypothesis on every type argument. -/
theorem TypeDecl.varSharedHyp_of_split {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Value} (hok : SubstWfOk D T_d Δ τs τs')
    (hlenτ : τs.length = τs'.length)
    (hτc : ∀ j (hj : j < τs.length), T_d.callableClause j = true →
      SubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hτ : ∀ j (hj : j < τs.length), T_d.callableClause j = false →
      SharedSubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    VarSharedHyp D Δ Γ T_d τs τs' := by
  intro j hj
  refine TypeDecl.tyArg_bridgeSharedAt hnd hlenτ hj (fun hj' => ?_)
  cases hc : T_d.callableClause j with
  | true =>
      exact (hτc j hj' hc).toShared hok.decls (hok.args _ (List.getElem_mem hj'))
  | false => exact hτ j hj' hc

/-- The premises of `SharedSubtype-Adt` give the regular hypothesis on the type
    variables used inside a function pointer in a field, by the well-formed
    callability condition. -/
theorem TypeDecl.varSubHyp_of_split {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Value} (hlenτ : τs.length = τs'.length)
    {X : Finset String}
    (hX : ∀ j (hj : j < T_d.typeVars.length),
      (T_d.typeVars[j]).name ∈ X → T_d.callableClause j = true)
    (hτc : ∀ j (hj : j < τs.length), T_d.callableClause j = true →
      SubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    VarSubHyp D Δ Γ T_d τs τs' X :=
  fun j hj hm => TypeDecl.tyArg_bridgeAt hnd hlenτ hj (fun hj' => hτc j hj' (hX j hj hm))

theorem TypeDecl.fieldTypes_sharedSubtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hcons : T_d.Consistent) (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D)
    (hcall : ∀ Ctor ∈ T_d.constructors, ∀ τ ∈ Ctor.fields,
      ∀ j (hj : j < T_d.typeVars.length),
        (T_d.typeVars[j]).name ∈ τ.fnVars D → T_d.callableClause j = true)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτc : ∀ j (hj : j < τs.length), T_d.callableClause j = true →
      SubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hτ : ∀ j (hj : j < τs.length), T_d.callableClause j = false →
      SharedSubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      SharedSubtype D Δ Γ (T_d.fieldTypes n αs τs)[k]
        ((T_d.fieldTypes n αs' τs')[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  intro k hk
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hn : n < T_d.constructors.length := by
    by_contra hn
    have hempty : T_d.ctor n = ⟨[]⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hk
    simp at hk
  have hwf : WfVariance D false .covariant T_d ((T_d.ctor n).fields[k]'hk) :=
    hvar _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk)
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.boundTyVarCtx :=
    hctors _ (TypeDecl.ctor_mem hn) k hk
  have hsh : VarSharedHyp D Δ Γ T_d τs τs' :=
    TypeDecl.varSharedHyp_of_split hcons.2.2.2.2.1 hok hlenτ hτc hτ
  have hsub : VarSubHyp D Δ Γ T_d τs τs' (((T_d.ctor n).fields[k]'hk).fnVars D) :=
    TypeDecl.varSubHyp_of_split hcons.2.2.2.2.1 hlenτ
      (hcall _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk)) hτc
  exact (hwf.substDeclShared hok.shape
    (TypeDecl.lftArg_bridge hcons.2.2.2.1 hlenα hα) hsh hsub hok hwff
    (Value.WellFormed.arityOk hwff)).out_cov

/-- The first half of the well-formed callability condition of a declared
    type: the type variables used inside a function pointer in a field are
    marked as callable. -/
theorem DeclCtx.WellFormed.fnVars_callable {D : DeclCtx} (h : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) :
    ∀ Ctor ∈ T_d.constructors, ∀ τ ∈ Ctor.fields,
      ∀ j (hj : j < T_d.typeVars.length),
        (T_d.typeVars[j]).name ∈ τ.fnVars D → T_d.callableClause j = true :=
  (h.1 T T_d hd).2.2.2.2.1.1

/-! ### Properties of a declared type -/

theorem DeclCtx.WellFormed.consistent {D : DeclCtx} (h : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) :
    T_d.Consistent :=
  (h.1 T T_d hd).1

theorem DeclCtx.WellFormed.wfVarianceCond {D : DeclCtx} (h : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) :
    T_d.WfVarianceCond D :=
  (h.1 T T_d hd).2.2.1


end BorrowCheck.BC

end
