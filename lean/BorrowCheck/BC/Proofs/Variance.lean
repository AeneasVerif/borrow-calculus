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

@[expose] public section

namespace BorrowCheck.BC

/-! ### Elementary facts about the variance ordering -/

theorem Variance.le_invariant {p : Variance} : p ≤ Variance.invariant := trivial

/-- The variance ordering is reflexive. -/
theorem Variance.le_refl {p : Variance} : p ≤ p := by
  cases p <;> trivial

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
    (hτ : ∀ j (hj : j < τs.length),
      SharedSubtypeV D Δ Γ (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j]) :
    SharedSubtypeV D Δ Γ p (.adt U αs τs) (.adt U αs' τs') := by
  cases p
  · exact .covariant (.adt rfl rfl hd hlenα hα hlenτ hτ)
  · refine .contravariant (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_)
    · intro i hi
      exact LftComp.of_reverse (hα i (by omega))
    · intro j hj
      exact SharedSubtypeV.of_reverse (hτ j (by omega))
  · refine .invariant (.adt rfl rfl hd hlenα ?_ hlenτ ?_)
      (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_)
    · exact fun i hi => LftComp.of_le Variance.le_invariant (hα i hi)
    · exact fun j hj => SharedSubtypeV.of_le Variance.le_invariant (hτ j hj)
    · exact fun i hi =>
        LftComp.of_reverse (p := U_d.lftVariance i)
          (LftComp.of_le Variance.le_invariant (hα i (by omega)))
    · exact fun j hj =>
        SharedSubtypeV.of_reverse (p := U_d.tyVarVariance j)
          (SharedSubtypeV.of_le Variance.le_invariant (hτ j (by omega)))

/-! ### Destructing a variance-indexed comparison -/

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

private theorem SubtypeV.mutBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (hlft : LftComp Γ p α β)
    (hp : SubtypeV D Δ Γ p.reverse τ_p τ'_p)
    (hc : SubtypeV D Δ Γ p τ_c τ'_c) :
    SubtypeV D Δ Γ p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p
  · exact .covariant (.mutBorrow rfl rfl hlft hp.out_contra hc.out_cov)
  · exact .contravariant (.mutBorrow rfl rfl hlft hp.out_cov hc.out_contra)
  · exact .invariant
      (.mutBorrow rfl rfl hlft.2 hp.out_inv.2 hc.out_inv.1)
      (.mutBorrow rfl rfl hlft.1 hp.out_inv.1 hc.out_inv.2)

private theorem SharedSubtypeV.mutBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (hlft : LftComp Γ p α β)
    (hp : Compat D τ_p τ'_p)
    (hc : SharedSubtypeV D Δ Γ p τ_c τ'_c) :
    SharedSubtypeV D Δ Γ p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p
  · exact .covariant (.mutBorrow rfl rfl hlft hp hc.out_cov)
  · exact .contravariant (.mutBorrow rfl rfl hlft hp.symm hc.out_contra)
  · exact .invariant
      (.mutBorrow rfl rfl hlft.2 hp hc.out_inv.1)
      (.mutBorrow rfl rfl hlft.1 hp.symm hc.out_inv.2)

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
    {U : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs υs' : List Value}
    (hadt : SubtypeV D Δ Γ p (.adt U αs τs) (.adt U αs' τs'))
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), SubtypeV D Δ Γ p υs[k] υs'[k]) :
    SubtypeV D Δ Γ p (.cons U n αs τs υs) (.cons U n αs' τs' υs') := by
  cases p
  · exact .covariant
      (.cons rfl rfl hadt.out_cov hlen fun k hk => (h k hk).out_cov)
  · exact .contravariant
      (.cons rfl rfl hadt.out_contra hlen.symm fun k hk => (h k (by omega)).out_contra)
  · exact .invariant
      (.cons rfl rfl hadt.out_inv.1 hlen fun k hk => (h k hk).out_inv.1)
      (.cons rfl rfl hadt.out_inv.2 hlen.symm fun k hk => (h k (by omega)).out_inv.2)

private theorem SharedSubtypeV.consV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs υs' : List Value}
    (hadt : SharedSubtypeV D Δ Γ p (.adt U αs τs) (.adt U αs' τs'))
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), SharedSubtypeV D Δ Γ p υs[k] υs'[k]) :
    SharedSubtypeV D Δ Γ p (.cons U n αs τs υs) (.cons U n αs' τs' υs') := by
  cases p
  · exact .covariant
      (.cons rfl rfl hadt.out_cov hlen fun k hk => (h k hk).out_cov)
  · exact .contravariant
      (.cons rfl rfl hadt.out_contra hlen.symm fun k hk => (h k (by omega)).out_contra)
  · exact .invariant
      (.cons rfl rfl hadt.out_inv.1 hlen fun k hk => (h k hk).out_inv.1)
      (.cons rfl rfl hadt.out_inv.2 hlen.symm fun k hk => (h k (by omega)).out_inv.2)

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

/-- Variance soundness for shared subtyping. The `shared` flag plays no role
    here: the shared conclusion is available at every node. -/
theorem WfVariance.substDeclShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {τ : Value}
    (h : WfVariance D shared p T_d τ) :
    ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      τs.map Value.shape = τs'.map Value.shape →
      (∀ l (hl : l < T_d.lifetimes.length),
        LftComp Γ (T_d.lifetimes[l]).variance
          (T_d.lftArg αs (T_d.lifetimes[l]).name)
          (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
      (∀ j (hj : j < T_d.typeVars.length),
        SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
          ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name))) →
      SubstWfOk D T_d Δ τs τs' →
      τ.WellFormed D T_d.boundTyVarCtx →
      τ.ArityOk D →
      SharedSubtypeV D Δ Γ p (τ.substDecl T_d αs τs)
        (τ.substDecl T_d αs' τs') := by
  induction h with
  | lit heq =>
      subst heq
      intro _ _ _ _ _ _ _ hok hwfτ haτ
      simp only [Value.substDecl]
      exact SharedSubtypeV.refl_self
  | bot heq =>
      subst heq
      intro _ _ _ _ _ _ _ hok hwfτ haτ
      rw [Value.WellFormed.bot_iff] at hwfτ
      simp only [Value.substDecl]
      exact SharedSubtypeV.botV (Value.compat_substDecl hok hwfτ haτ)
  | @var _ _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      intro _ _ _ _ _ _ hτ hok hwfτ haτ
      simp only [Value.substDecl]
      exact SharedSubtypeV.of_le hle (hτ i hi)
  | @tuple _ _ _ _ vs heq _ ih =>
      subst heq
      intro _ _ _ _ hs hα hτ hok hwfτ haτ
      rw [Value.WellFormed.tuple_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.substDecl]
      refine SharedSubtypeV.tupleV (by simp) ?_
      intro i hi
      have hi' : i < vs.length := by simpa using hi
      simp only [List.getElem_map]
      exact ih i hi' hs hα hτ hok (hwfτ vs[i] (List.getElem_mem hi'))
        (haτ.get i hi')
  | @box _ _ _ _ v₀ heq _ ih =>
      subst heq
      intro _ _ _ _ hs hα hτ hok hwfτ haτ
      simp only [Value.substDecl]
      rw [Value.WellFormed.box_iff] at hwfτ
      exact SharedSubtypeV.boxV (ih hs hα hτ hok hwfτ haτ)
  | @mutBorrow _ _ _ _ α τ_p τ_c i hi heq hname hle _ _ _ ihc =>
      subst heq; subst hname
      intro _ _ _ _ hs hα hτ hok hwfτ haτ
      simp only [Value.substDecl, Option.bind_some]
      rw [Value.WellFormed.mutBorrow_iff] at hwfτ
      exact SharedSubtypeV.mutBorrowV (LftComp.of_le hle (hα i hi))
        (Value.compat_substDecl hok hwfτ.2.1 haτ.1)
        (ihc hs hα hτ hok hwfτ.2.2 haτ.2)
  | @shrBorrow _ _ _ _ α τ₀ i hi heq hname hle _ ih =>
      subst heq; subst hname
      intro _ _ _ _ hs hα hτ hok hwfτ haτ
      simp only [Value.substDecl, Option.bind_some]
      rw [Value.WellFormed.shrBorrow_iff] at hwfτ
      exact SharedSubtypeV.shrBorrowV (LftComp.of_le hle (hα i hi))
        (ih hs hα hτ hok hwfτ haτ)
  | @mutLoan _ _ _ _ α τ₀ i hi heq hname hle _ ih =>
      subst heq; subst hname
      intro _ _ _ _ hs hα hτ hok hwfτ haτ
      simp only [Value.substDecl, Option.bind_some]
      rw [Value.WellFormed.mutLoan_iff] at hwfτ
      exact SharedSubtypeV.mutLoanV (LftComp.of_le hle (hα i hi))
        (ih hs hα hτ hok hwfτ haτ)
  | @shrLoanRegular _ _ _ α τ₀ i hi heq hname hle _ ih =>
      subst heq; subst hname
      intro _ _ _ _ hs hα hτ hok hwfτ haτ
      simp only [Value.substDecl, Option.bind_some]
      rw [Value.WellFormed.shrLoan_iff] at hwfτ
      exact SharedSubtypeV.shrLoanV (ih hs hα hτ hok hwfτ haτ)
  | @shrLoanShared _ _ _ α τ₀ heq _ ih =>
      subst heq
      intro _ _ _ _ hs hα hτ hok hwfτ haτ
      simp only [Value.substDecl]
      rw [Value.WellFormed.shrLoan_iff] at hwfτ
      exact SharedSubtypeV.shrLoanV (ih hs hα hτ hok hwfτ haτ)
  | @adt shared p T_d _ U U_d as ts heq hd _ hlftarg _ _ ihf =>
      subst heq
      intro αs αs' τs τs' hs hα hτ hok hwfτ haτ
      rw [Value.WellFormed.adt_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      obtain ⟨⟨U_d', hd', _, _⟩, hwfArgs⟩ := hwfτ
      have heq := hd.unique hd'
      subst U_d'
      obtain ⟨U_d', hd', _, hArityArgs⟩ := haτ
      have heq := hd.unique hd'
      subst U_d'
      simp only [Value.substDecl]
      refine SharedSubtypeV.adt hd (by simp) ?_ (by simp) ?_
      · intro i hi
        simp only [List.length_map] at hi
        obtain ⟨l, hl, hasi, hlei⟩ := hlftarg i hi
        simp only [List.getElem_map, hasi, Option.bind_some]
        exact LftComp.of_le hlei (hα l hl)
      · intro j hj
        have hj' : j < ts.length := by simpa using hj
        simp only [List.getElem_map]
        exact ihf j hj' hs hα hτ hok (hwfArgs ts[j] (List.getElem_mem hj'))
          (hArityArgs.get j hj')
  | @cons _ _ _ _ _ _ _ _ _ heq _ _ ihadt ihf =>
      subst heq
      intro _ _ _ _ hs hα hτ hok hwfτ haτ
      rw [Value.WellFormed.cons_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      obtain ⟨U_d, hd, harity, hArityArgs, hArityFields⟩ := haτ
      simp only [Value.substDecl] at ihadt ⊢
      refine SharedSubtypeV.consV
        (ihadt hs hα hτ hok hwfτ.1 ⟨U_d, hd, harity, hArityArgs⟩) (by simp) ?_
      intro k hk
      simp only [List.getElem_map]
      exact ihf k (by simpa using hk) hs hα hτ hok
        (hwfτ.2.2 _ (List.getElem_mem (by simpa using hk)))
        (hArityFields.get k (by simpa using hk))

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
  induction h with
  | lit heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ hok hwfτ haτ
      simp only [Value.substDecl]
      exact SubtypeV.refl_self
  | bot heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ hok hwfτ haτ
      rw [Value.WellFormed.bot_iff] at hwfτ
      simp only [Value.substDecl]
      exact SubtypeV.botV (Value.compat_substDecl hok hwfτ haτ)
  | @var _ _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      intro _ _ _ _ _ _ hτ _ _ hok hwfτ haτ
      simp only [Value.substDecl]
      exact SubtypeV.of_le hle (hτ i hi)
  | @tuple _ _ _ _ vs heq _ ih =>
      subst heq
      intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ
      rw [Value.WellFormed.tuple_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.substDecl]
      refine SubtypeV.tupleV (by simp) ?_
      intro i hi
      have hi' : i < vs.length := by simpa using hi
      simp only [List.getElem_map]
      exact ih i hi' hs hα hτ hτsh hsh hok (hwfτ vs[i] (List.getElem_mem hi'))
        (haτ.get i hi')
  | @box _ _ _ _ v₀ heq _ ih =>
      subst heq
      intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ
      simp only [Value.substDecl]
      rw [Value.WellFormed.box_iff] at hwfτ
      exact SubtypeV.boxV (ih hs hα hτ hτsh hsh hok hwfτ haτ)
  | @mutBorrow _ _ _ _ α τ_p τ_c i hi heq hname hle _ _ ihp ihc =>
      subst heq; subst hname
      intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ
      simp only [Value.substDecl, Option.bind_some]
      rw [Value.WellFormed.mutBorrow_iff] at hwfτ
      exact SubtypeV.mutBorrowV (LftComp.of_le hle (hα i hi))
        (ihp hsh hs hα hτ hτsh hsh hok hwfτ.2.1 haτ.1)
        (ihc hs hα hτ hτsh hsh hok hwfτ.2.2 haτ.2)
  | @shrBorrow _ _ _ _ α τ₀ i hi heq hname hle hwf _ =>
      subst heq; subst hname
      intro _ _ _ _ hs hα hτ hτsh _ hok hwfτ haτ
      simp only [Value.substDecl, Option.bind_some]
      rw [Value.WellFormed.shrBorrow_iff] at hwfτ
      exact SubtypeV.shrBorrowV (LftComp.of_le hle (hα i hi))
        (hwf.substDeclShared hs hα hτsh hok hwfτ haτ)
  | @mutLoan _ _ _ _ α τ₀ i hi heq hname hle _ ih =>
      subst heq; subst hname
      intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ
      simp only [Value.substDecl, Option.bind_some]
      rw [Value.WellFormed.mutLoan_iff] at hwfτ
      exact SubtypeV.mutLoanV (LftComp.of_le hle (hα i hi))
        (ih hs hα hτ hτsh hsh hok hwfτ haτ)
  | @shrLoanRegular _ _ _ α τ₀ i hi heq hname hle _ ih =>
      subst heq; subst hname
      intro _ _ _ _ hs hα hτ hτsh _ hok hwfτ haτ
      simp only [Value.substDecl, Option.bind_some]
      rw [Value.WellFormed.shrLoan_iff] at hwfτ
      exact SubtypeV.shrLoanV (LftComp.of_le hle (hα i hi))
        (ih hs hα hτ hτsh rfl hok hwfτ haτ)
  | @shrLoanShared _ _ _ α τ₀ heq _ _ =>
      intro _ _ _ _ _ _ _ _ hsh hok hwfτ haτ
      exact absurd hsh (by simp)
  | @adt shared p T_d _ U U_d as ts heq hd _ hlftarg _ _ ihf =>
      subst heq
      intro αs αs' τs τs' hs hα hτ hτsh hsh hok hwfτ haτ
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
        exact ihf j hj' hs hα hτ hτsh hsh hok (hwfArgs ts[j] (List.getElem_mem hj'))
          (hArityArgs.get j hj')
  | @cons _ _ _ _ _ _ _ _ _ heq _ _ ihadt ihf =>
      subst heq
      intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ
      rw [Value.WellFormed.cons_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      obtain ⟨U_d, hd, harity, hArityArgs, hArityFields⟩ := haτ
      simp only [Value.substDecl] at ihadt ⊢
      refine SubtypeV.consV
        (ihadt hs hα hτ hτsh hsh hok hwfτ.1
          ⟨U_d, hd, harity, hArityArgs⟩) (by simp) ?_
      intro k hk
      simp only [List.getElem_map]
      exact ihf k (by simpa using hk) hs hα hτ hτsh hsh hok
        (hwfτ.2.2 _ (List.getElem_mem (by simpa using hk)))
        (hArityFields.get k (by simpa using hk))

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

This is the form the ADT subtyping rules need: `Subtype-Cons-Adt` and
`Subtype-Adt-Struct` compare the constructor fields against
`𝒟[Υ].fieldTypes n ᾱ? τ̄`, and the argument comparisons they have available are
exactly the premises of `Subtype-Adt`. -/

/-- The ADT header a value exposes through *dead* loan wrappers: `AdtHdr Γ T αs τs v`
    says that `v` is `Υ⟨ᾱ?, τ̄⟩` or one of its constructor applications, possibly
    buried under mutable and shared loans whose lifetimes are all dead in `Γ`.

    This is the shape that both sides of an ADT comparison can take once
    `Subtype-Trans` is a rule of the judgement: the intermediate value of a
    transitivity step need not be a bare ADT, but the loans it may carry are the
    ones `Subtype-MutableLoan-Dead-Left` and friends can strip again. -/
inductive AdtHdr (Γ : LftCtx) (T : String) (αs : List (Option Lifetime))
    (τs : List Value) : Value → Prop where
  | adt : ∀ {v : Value},
      v = .adt T αs τs →
      AdtHdr Γ T αs τs v
  | cons : ∀ {v : Value} {n : Nat} {υs : List Value},
      v = .cons T n αs τs υs →
      AdtHdr Γ T αs τs v
  | mutLoan : ∀ {v w : Value} {α : Option Lifetime},
      v = .mutLoan α w →
      LftDead Γ α →
      AdtHdr Γ T αs τs w →
      AdtHdr Γ T αs τs v
  | shrLoan : ∀ {v w : Value} {α : Option Lifetime},
      v = .shrLoan α w →
      LftDead Γ α →
      AdtHdr Γ T αs τs w →
      AdtHdr Γ T αs τs v

/-- An ADT header is preserved by context weakening: weakening only kills more
    lifetimes, and the wrappers' lifetimes are already dead. -/
private theorem AdtHdr.mono {Γ Γ' : LftCtx} {T : String} {αs : List (Option Lifetime)}
    {τs : List Value} {v : Value} (hΓ : Ctx.Le Γ Γ') (h : AdtHdr Γ T αs τs v) :
    AdtHdr Γ' T αs τs v := by
  induction h with
  | adt he => exact .adt he
  | cons he => exact .cons he
  | mutLoan he hdead _ ih => exact .mutLoan he (hΓ.lftDead hdead) ih
  | shrLoan he hdead _ ih => exact .shrLoan he (hΓ.lftDead hdead) ih

/-- Reading an ADT header off a bare ADT value pins down its arguments. -/
private theorem AdtHdr.adt_inv {Γ : LftCtx} {T T' : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (h : AdtHdr Γ T αs τs (.adt T' αs' τs')) :
    T = T' ∧ αs = αs' ∧ τs = τs' := by
  cases h with
  | adt he => injection he with hT hα hτ; exact ⟨hT.symm, hα.symm, hτ.symm⟩
  | cons he => simp at he
  | mutLoan he _ _ => simp at he
  | shrLoan he _ _ => simp at he

/-- Variance-indexed subtyping is transitive: at each polarity it is built out of
    `Subtype`, which `Subtype-Trans` composes. -/
private theorem SubtypeV.trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b c : Value} (h : SubtypeV D Δ Γ p a b) (h' : SubtypeV D Δ Γ p b c) :
    SubtypeV D Δ Γ p a c := by
  cases h with
  | covariant h₀ =>
      cases h' with
      | covariant h₁ => exact .covariant (.transRule h₀ h₁)
  | contravariant h₀ =>
      cases h' with
      | contravariant h₁ => exact .contravariant (.transRule h₁ h₀)
  | invariant h₀ h'₀ =>
      cases h' with
      | invariant h₁ h'₁ =>
          exact .invariant (.transRule h₀ h₁) (.transRule h'₁ h'₀)

/-- The premises of `Subtype-Adt`, packaged so that they can be composed along a
    `Subtype-Trans` step. -/
def AdtRel (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T : String)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) : Prop :=
  (αs = αs' ∧ τs = τs') ∨
  ∃ T_d, D.HasTypeDecl T T_d ∧
    ∃ _ : αs.length = αs'.length, ∃ _ : τs.length = τs'.length,
    (∀ i (hi : i < αs.length) (hi' : i < αs'.length),
      LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) ∧
    (∀ j (hj : j < τs.length) (hj' : j < τs'.length),
      SubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])

private theorem AdtRel.refl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value} :
    AdtRel D Δ Γ T αs αs τs τs :=
  Or.inl ⟨rfl, rfl⟩

private theorem AdtRel.trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T : String}
    {αs αs' αs'' : List (Option Lifetime)} {τs τs' τs'' : List Value}
    (h : AdtRel D Δ Γ T αs αs' τs τs') (h' : AdtRel D Δ Γ T αs' αs'' τs' τs'') :
    AdtRel D Δ Γ T αs αs'' τs τs'' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨T_d, hd, hlenα, hlenτ, hα, hτ⟩
  · exact h'
  · rcases h' with ⟨rfl, rfl⟩ | ⟨T_d', hd', hlenα', hlenτ', hα', hτ'⟩
    · exact Or.inr ⟨T_d, hd, hlenα, hlenτ, hα, hτ⟩
    · have heq := hd.unique hd'
      subst T_d'
      refine Or.inr ⟨T_d, hd, hlenα.trans hlenα', hlenτ.trans hlenτ', ?_, ?_⟩
      · exact fun i hi hi' =>
          (hα i hi (by omega)).trans (hα' i (by omega) hi')
      · exact fun j hj hj' =>
          ((hτ j hj (by omega)).trans (hτ' j (by omega) hj'))

private theorem AdtRel.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hΓ : Ctx.Le Γ Γ') (h : AdtRel D Δ Γ T αs αs' τs τs') :
    AdtRel D Δ Γ' T αs αs' τs τs' := by
  rcases h with heq | ⟨T_d, hd, hlenα, hlenτ, hα, hτ⟩
  · exact Or.inl heq
  · exact Or.inr ⟨T_d, hd, hlenα, hlenτ,
      (fun i hi hi' => LftComp.mono hΓ (hα i hi hi')),
      (fun j hj hj' => (hτ j hj hj').mono hΓ)⟩

/-- **Inverting a subtyping step at an ADT header.**

`Subtype-Trans` lets a derivation between two ADTs run through arbitrary
intermediate values, so the variance premises cannot be read off a single
rule. They are recovered from this invariant instead: whenever the *target* of a
derivation exposes an ADT header, so does its source, and the two headers are
related by the premises of `Subtype-Adt`.

The statement is generalized over a weakening `Ctx.Le Γ Γ'` so that
`Subtype-MutableLoan-Right`, whose premise lives at `Γ.kill α`, can re-enter at
the ambient context: the header hypothesis supplies exactly the deadness of `α`
that makes `Γ.kill α` a weakening of `Γ'`.

The subtyping index is pinned at `∅`, and for good reason: with a *live* `β ∈ Α`
and `α ≤ β`, `Subtype-SharedLoan-Subsumed` derives
`Γ; Α ⊢ shrLoan α (Υ⟨ᾱ?, τ̄⟩) ≤ Υ⟨ᾱ?, τ̄⟩` while `AdtHdr` refuses to strip a
shared loan whose lifetime is live. The induction therefore carries the
invariant `∀ β ∈ Α, LftDead Γ' β`, which is vacuous at `∅` and is *maintained*
by `Subtype-SharedLoan` / `Subtype-SharedLoan-Right`: those two grow `Α` by the
lifetime of a target-side shared loan that the header hypothesis has just
stripped, and stripping it required that lifetime to be dead. -/
private theorem Subtype.adtHdr_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} (h : Subtype D Δ Γ ∅ v₀ v₁) :
    ∀ {Γ' : LftCtx}, Ctx.Le Γ Γ' →
      ∀ {T : String} {αs' : List (Option Lifetime)} {τs' : List Value},
        AdtHdr Γ' T αs' τs' v₁ →
        ∃ αs τs, AdtHdr Γ' T αs τs v₀ ∧ AdtRel D Δ Γ' T αs αs' τs τs' := by
  intro Γ' hΓΓ' T αs' τs' hhdr₀
  have hempty : ∀ β ∈ (∅ : LftSet), LftDead Γ' β := by simp
  refine Subtype.rec
    (motive_1 := fun Γ Α v₀ v₁ _ =>
      ∀ {Γ' : LftCtx}, Ctx.Le Γ Γ' → (∀ β ∈ Α, LftDead Γ' β) →
        ∀ {T : String} {αs' : List (Option Lifetime)} {τs' : List Value},
          AdtHdr Γ' T αs' τs' v₁ →
          ∃ αs τs, AdtHdr Γ' T αs τs v₀ ∧ AdtRel D Δ Γ' T αs αs' τs τs')
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot h hΓΓ' hempty hhdr₀
  case refl =>
      intro _ _ _ _ he₀ _ _ _ _ _ _ hhdr
      subst he₀
      exact ⟨_, _, hhdr, AdtRel.refl⟩
  case transRule =>
      intro _ _ _ _ _ _ _ ih₀ ih₁ _ hΓ hdΑ _ _ _ hhdr
      obtain ⟨αs₁, τs₁, hhdr₁, hrel₁⟩ := ih₁ hΓ hdΑ hhdr
      obtain ⟨αs₀, τs₀, hhdr₀, hrel₀⟩ := ih₀ hΓ hdΑ hhdr₁
      exact ⟨αs₀, τs₀, hhdr₀, hrel₀.trans hrel₁⟩
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ _ _ hhdr
      subst he₁
      cases hhdr with
      | adt he => simp at he
      | cons he => simp at he
      | mutLoan he _ _ => simp at he
      | shrLoan he _ _ => simp at he
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ hhdr
      subst he₁
      cases hhdr with
      | adt he => simp at he
      | cons he => simp at he
      | mutLoan he _ _ => simp at he
      | shrLoan he _ _ => simp at he
  case box =>
      intro _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ hhdr
      subst he₁
      cases hhdr with
      | adt he => simp at he
      | cons he => simp at he
      | mutLoan he _ _ => simp at he
      | shrLoan he _ _ => simp at he
  case tuple =>
      intro _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ hhdr
      subst he₁
      cases hhdr with
      | adt he => simp at he
      | cons he => simp at he
      | mutLoan he _ _ => simp at he
      | shrLoan he _ _ => simp at he
  case bot =>
      intro _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ hhdr
      subst he₁
      cases hhdr with
      | adt he => simp at he
      | cons he => simp at he
      | mutLoan he _ _ => simp at he
      | shrLoan he _ _ => simp at he
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ _ _ hhdr
      subst he₁
      cases hhdr with
      | adt he => simp at he
      | cons he => simp at he
      | mutLoan he _ _ => simp at he
      | shrLoan he _ _ => simp at he
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ _ hhdr
      subst he₁
      cases hhdr with
      | adt he => simp at he
      | cons he => simp at he
      | mutLoan he _ _ => simp at he
      | shrLoan he _ _ => simp at he
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih _ hΓ hdΑ _ _ _ hhdr
      subst he₀; subst he₁
      cases hhdr with
      | mutLoan he hdead hinner =>
          injection he with hlft hw
          subst hlft; subst hw
          obtain ⟨αs, τs, hhdr₀, hrel⟩ := ih hΓ hdΑ hinner
          exact ⟨αs, τs,
            .mutLoan rfl (LftDead.leDead hdead (hΓ.lftLe hle)) hhdr₀, hrel⟩
      | adt he => simp at he
      | cons he => simp at he
      | shrLoan he _ _ => simp at he
  case shrLoan =>
      /- The header hypothesis has just stripped the target's shared loan, so
         its lifetime `β` is dead: the invariant survives the growth of `Α`. -/
      intro _ Α _ _ _ β _ _ he₀ he₁ hle _ ih Γ'' hΓ hdΑ _ _ _ hhdr
      subst he₀; subst he₁
      cases hhdr with
      | shrLoan he hdead hinner =>
          injection he with hlft hw
          subst hlft; subst hw
          have hdβ : ∀ γ ∈ insert β Α, LftDead Γ'' γ := by
            intro γ hγ
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact hdead
            · exact hdΑ γ hγ
          obtain ⟨αs, τs, hhdr₀, hrel⟩ := ih hΓ hdβ hinner
          exact ⟨αs, τs,
            .shrLoan rfl (LftDead.leDead hdead (hΓ.lftLe hle)) hhdr₀, hrel⟩
      | adt he => simp at he
      | cons he => simp at he
      | mutLoan he _ _ => simp at he
  case shrLoanSubsumed =>
      /- The source's shared loan is dropped against an enclosing target-side
         shared loan of lifetime `β ∈ Α`; the invariant makes `β`, hence `α`,
         dead, which is exactly what `AdtHdr` needs to strip it again. -/
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hle _ ih _ hΓ hdΑ _ _ _ hhdr
      subst he₀; subst he₁
      obtain ⟨αs, τs, hhdr₀, hrel⟩ := ih hΓ hdΑ hhdr
      exact ⟨αs, τs,
        .shrLoan rfl (LftDead.leDead (hdΑ _ hmem) (hΓ.lftLe hle)) hhdr₀, hrel⟩
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih _ hΓ hdΑ _ _ _ hhdr
      subst he₀; subst he₁
      obtain ⟨αs, τs, hhdr₀, hrel⟩ := ih hΓ hdΑ hhdr
      exact ⟨αs, τs, .mutLoan rfl (hΓ.lftDead hdead) hhdr₀, hrel⟩
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih _ hΓ hdΑ _ _ _ hhdr
      subst he₀; subst he₁
      obtain ⟨αs, τs, hhdr₀, hrel⟩ := ih hΓ hdΑ hhdr
      exact ⟨αs, τs, .shrLoan rfl (hΓ.lftDead hdead) hhdr₀, hrel⟩
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ _ ih _ _ hΓ hdΑ _ _ _ hhdr
      subst he₀; subst he₁
      cases hhdr with
      | mutLoan he hdead hinner =>
          injection he with hlft hw
          subst hlft; subst hw
          /- The header hypothesis makes `α` dead in `Γ'`, so the premise's
             context `Γ.kill α` is itself a weakening of `Γ'`. -/
          exact ih ((hΓ.kill _).trans (Ctx.Le.kill_dead hdead)) hdΑ hinner
      | adt he => simp at he
      | cons he => simp at he
      | shrLoan he _ _ => simp at he
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ hdΑ _ _ _ hhdr
      subst he₀; subst he₁
      cases hhdr with
      | mutLoan he _ hinner =>
          injection he with hlft hw
          subst hlft; subst hw
          exact ih hΓ hdΑ hinner
      | adt he => simp at he
      | cons he => simp at he
      | shrLoan he _ _ => simp at he
  case shrLoanRight =>
      /- Same as `Subtype-SharedLoan`: the stripped target-side loan's lifetime
         is dead, so the invariant survives the growth of `Α`. -/
      intro _ Α _ _ α _ _ he₀ he₁ _ ih Γ'' hΓ hdΑ _ _ _ hhdr
      subst he₀; subst he₁
      cases hhdr with
      | shrLoan he hdead hinner =>
          injection he with hlft hw
          subst hlft; subst hw
          have hdα : ∀ γ ∈ insert α Α, LftDead Γ'' γ := by
            intro γ hγ
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact hdead
            · exact hdΑ γ hγ
          exact ih hΓ hdα hinner
      | adt he => simp at he
      | cons he => simp at he
      | mutLoan he _ _ => simp at he
  case adt =>
      intros
      rename_i he₀ he₁ hd hlenα hα hlenτ hτ _ _ hΓ _ _ _ _ hhdr
      subst he₀; subst he₁
      obtain ⟨hT, hα', hτ'⟩ := hhdr.adt_inv
      subst hT; subst hα'; subst hτ'
      exact ⟨_, _, .adt rfl,
        AdtRel.mono hΓ (Or.inr ⟨_, hd, hlenα, hlenτ,
          (fun i hi _ => hα i hi), (fun j hj _ => hτ j hj)⟩)⟩
  case cons =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ihhdr _ _ hΓ hdΑ _ _ _ hhdr
      subst he₀; subst he₁
      cases hhdr with
      | cons he =>
          injection he with hT _ hα hτ _
          subst hT; subst hα; subst hτ
          obtain ⟨αs, τs, hhdr₀, hrel⟩ := ihhdr hΓ hdΑ (.adt rfl)
          obtain ⟨_, hα', hτ'⟩ := hhdr₀.adt_inv
          subst hα'; subst hτ'
          exact ⟨_, _, .cons rfl, hrel⟩
      | adt he => simp at he
      | mutLoan he _ _ => simp at he
      | shrLoan he _ _ => simp at he
  case consAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ ihhdr _ _ hΓ hdΑ _ _ _ hhdr
      subst he₀; subst he₁
      obtain ⟨hT, hα, hτ⟩ := hhdr.adt_inv
      subst hT; subst hα; subst hτ
      obtain ⟨αs, τs, hhdr₀, hrel⟩ := ihhdr hΓ hdΑ (.adt rfl)
      obtain ⟨_, hα', hτ'⟩ := hhdr₀.adt_inv
      subst hα'; subst hτ'
      exact ⟨_, _, .cons rfl, hrel⟩
  case adtStruct =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ ihhdr _ _ hΓ hdΑ _ _ _ hhdr
      subst he₀; subst he₁
      cases hhdr with
      | cons he =>
          injection he with hT _ hα hτ _
          subst hT; subst hα; subst hτ
          obtain ⟨αs, τs, hhdr₀, hrel⟩ := ihhdr hΓ hdΑ (.adt rfl)
          obtain ⟨_, hα', hτ'⟩ := hhdr₀.adt_inv
          subst hα'; subst hτ'
          exact ⟨_, _, .adt rfl, hrel⟩
      | adt he => simp at he
      | mutLoan he _ _ => simp at he
      | shrLoan he _ _ => simp at he
  case covariant | contravariant | invariant => intros; trivial
  case fVar | fBox | fTuple | fLit | fMutBorrow
    | fShrBorrow | fMutLoan | fShrLoan | fAdt | fCons | fStruct | fBot =>
      intros; trivial

/-- Inverting an ADT-to-ADT subtyping step into the variance premises of
    `Subtype-Adt`. With `Subtype-Trans` in the judgement the derivation may run
    through arbitrary intermediate values, so this is read off
    `Subtype.adtHdr_inv` rather than off a single rule. -/
theorem Subtype.adt_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d)
    (h : Subtype D Δ Γ ∅ (.adt T αs τs) (.adt T αs' τs')) :
    ∃ _ : αs.length = αs'.length, ∃ _ : τs.length = τs'.length,
      (∀ i (hi : i < αs.length) (hi' : i < αs'.length),
        LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) ∧
      (∀ j (hj : j < τs.length) (hj' : j < τs'.length),
        SubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) := by
  obtain ⟨αs₀, τs₀, hhdr, hrel⟩ := h.adtHdr_inv (Ctx.Le.refl Γ) (.adt rfl)
  obtain ⟨_, hα, hτ⟩ := hhdr.adt_inv
  subst hα; subst hτ
  rcases hrel with ⟨rfl, rfl⟩ | ⟨T_d', hd', hlenα, hlenτ, hα, hτ⟩
  · exact ⟨rfl, rfl, (fun _ _ _ => LftComp.refl_self),
      (fun _ _ _ => SubtypeV.refl_self)⟩
  · have heq := hd.unique hd'
    subst T_d'
    exact ⟨hlenα, hlenτ, hα, hτ⟩

theorem TypeDecl.fieldTypes_sharedSubtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hcons : T_d.Consistent) (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SharedSubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      SharedSubtype D Δ Γ (T_d.fieldTypes n αs τs)[k]
        ((T_d.fieldTypes n αs' τs')[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hshape : τs.map Value.shape = τs'.map Value.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact (hτ j (by simpa using hj)).toShape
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
  have hwf : WfVariance D false .covariant T_d ((T_d.ctor n).fields[k]'hk) :=
    hvar _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk)
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.boundTyVarCtx :=
    hctors _ (TypeDecl.ctor_mem hn) k hk
  exact (hwf.substDeclShared hshape
    (TypeDecl.lftArg_bridge hcons.2.2.2.1 hlenα hα)
    (TypeDecl.tyArg_bridgeShared hcons.2.2.2.2.1 hlenτ hτ) hok hwff
    (Value.WellFormed.arityOk hwff)).out_cov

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
