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
public import BorrowCheck.BC.Proofs.TyVars
public import BorrowCheck.BC.Proofs.SubtypeToShared
public import BorrowCheck.BC.Proofs.HR.Open
public import BorrowCheck.BC.Proofs.HR.VarianceOpen
public import BorrowCheck.BC.Proofs.HR.Shift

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
theorem LftComp.of_le {Γ : LftCtx} {p q : Variance} {α β : Option LftVar}
    (hpq : p ≤ q) (h : LftComp Γ q α β) : LftComp Γ p α β := by
  rcases Variance.le_elim hpq with rfl | rfl
  · cases p
    · exact h.2
    · exact h.1
    · exact h
  · exact h

/-- Reversing the variance swaps the two compared lifetimes. -/
theorem LftComp.of_reverse {Γ : LftCtx} {p : Variance} {α β : Option LftVar}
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
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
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
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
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
    {α β : Option LftVar} {τ_p τ'_p τ_c τ'_c : Value}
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
    {p : Variance} {α β : Option LftVar} {τ_p τ'_p τ_c τ'_c : Value}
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
    {p : Variance} {α α' β β' : Option LftVar} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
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
    {p : Variance} {α α' β β' : Option LftVar} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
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
    {p : Variance} {α α' β β' : Option LftVar} {τ_p τ'_p τ_f τ'_f : Value}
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
    {p : Variance} {α α' β β' : Option LftVar} {τ_p τ'_p τ_f τ'_f : Value}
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
    {α β : Option LftVar} {τ τ' : Value}
    (hlft : LftComp Γ p α β) (h : SharedSubtypeV D Δ Γ p τ τ') :
    SubtypeV D Δ Γ p (.shrBorrow α τ) (.shrBorrow β τ') := by
  cases p
  · exact .covariant (.shrBorrow rfl rfl hlft h.out_cov)
  · exact .contravariant (.shrBorrow rfl rfl hlft h.out_contra)
  · exact .invariant (.shrBorrow rfl rfl hlft.2 h.out_inv.1)
      (.shrBorrow rfl rfl hlft.1 h.out_inv.2)

private theorem SharedSubtypeV.shrBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α β : Option LftVar} {τ τ' : Value}
    (hlft : LftComp Γ p α β) (h : SharedSubtypeV D Δ Γ p τ τ') :
    SharedSubtypeV D Δ Γ p (.shrBorrow α τ) (.shrBorrow β τ') := by
  cases p
  · exact .covariant (.shrBorrow rfl rfl hlft h.out_cov)
  · exact .contravariant (.shrBorrow rfl rfl hlft h.out_contra)
  · exact .invariant (.shrBorrow rfl rfl hlft.2 h.out_inv.1)
      (.shrBorrow rfl rfl hlft.1 h.out_inv.2)

private theorem SubtypeV.mutLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option LftVar} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : SubtypeV D Δ Γ p τ τ') :
    SubtypeV D Δ Γ p (.mutLoan α τ) (.mutLoan β τ') := by
  cases p
  · exact .covariant (.mutLoan rfl rfl hlft h.out_cov)
  · exact .contravariant (.mutLoan rfl rfl hlft h.out_contra)
  · exact .invariant (.mutLoan rfl rfl hlft.1 h.out_inv.1)
      (.mutLoan rfl rfl hlft.2 h.out_inv.2)

private theorem SharedSubtypeV.mutLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α β : Option LftVar} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : SharedSubtypeV D Δ Γ p τ τ') :
    SharedSubtypeV D Δ Γ p (.mutLoan α τ) (.mutLoan β τ') := by
  cases p
  · exact .covariant (.mutLoan rfl rfl hlft h.out_cov)
  · exact .contravariant (.mutLoan rfl rfl hlft h.out_contra)
  · exact .invariant (.mutLoan rfl rfl hlft.1 h.out_inv.1)
      (.mutLoan rfl rfl hlft.2 h.out_inv.2)

private theorem SubtypeV.shrLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option LftVar} {τ τ' : Value}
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
    {p : Variance} {α β : Option LftVar} {τ τ' : Value}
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
induction does not have to revert them.

The two statements below are the *shared* and the *regular* half. The shared one
comes first because it does not depend on the regular one, whereas
`WfVariance-SharedBorrow` makes the regular one appeal to it.

The lifetime arguments of one of the two instantiations must be locally closed
(`SubstArgsLC`). This is necessary: in a function pointer whose constraint
relates a declared lifetime `α` to one of its own bound lifetimes, the same
dangling argument `⟨d, i⟩` for `α` on both sides yields a constraint between two
bound lifetimes once the binder is opened, which no context entails
(`LftLe.bound_left`, and `LftCtx.extend` records no constraint with a bound
endpoint). With one side closed, a bound endpoint on the other side is below
(resp. above) a closed endpoint only if that endpoint is dead (resp. never).
The type arguments need no closedness: the shift that instantiation applies to
them under a binder preserves subtyping (`subtypeBlock_shiftLft`). -/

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

/-- The lifetime arguments of one of the two instantiations are locally
    closed. -/
def SubstArgsLC (αs αs' : List (Option LftVar)) : Prop :=
  (∀ α ∈ αs, LftVar.LC [] α) ∨ (∀ α ∈ αs', LftVar.LC [] α)

/-- The shared half of variance soundness: instantiating `τ` with type
    arguments related by shared subtyping is monotone. -/
def SubstDeclSharedStmt (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (p : Variance) (τ : Value) : Prop :=
  ∀ {αs αs' : List (Option LftVar)} {τs τs' : List Value},
    τs.map Value.shape = τs'.map Value.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    VarSharedHyp D Δ Γ T_d τs τs' →
    SubstWfOk D T_d Δ τs τs' →
    SubstArgsLC αs αs' →
    τ.WellFormed D T_d.boundTyVarCtx →
    τ.ArityOk D →
    τ.noEmptyLifetime →
    SharedSubtypeV D Δ Γ p (τ.substDecl T_d αs τs) (τ.substDecl T_d αs' τs')

/-- The regular half of variance soundness: the type variables of `τ` must be
    related by regular subtyping. -/
def SubstDeclStmt (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (p : Variance) (τ : Value) : Prop :=
  ∀ {αs αs' : List (Option LftVar)} {τs τs' : List Value},
    τs.map Value.shape = τs'.map Value.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    VarSubHyp D Δ Γ T_d τs τs' τ.tyvars →
    VarSharedHyp D Δ Γ T_d τs τs' →
    SubstWfOk D T_d Δ τs τs' →
    SubstArgsLC αs αs' →
    τ.WellFormed D T_d.boundTyVarCtx →
    τ.ArityOk D →
    τ.noEmptyLifetime →
    SubtypeV D Δ Γ p (τ.substDecl T_d αs τs) (τ.substDecl T_d αs' τs')

/-- Both halves of variance soundness at `τ`, for every declaration, context,
    flag and polarity. -/
def SubstDeclBothStmt (D : DeclCtx) (Δ : TyVarCtx) (τ : Value) : Prop :=
  ∀ {Γ : LftCtx} {T_d : TypeDecl} {shared : Bool} {p : Variance},
    WfVariance D shared p T_d τ →
    SubstDeclSharedStmt D Δ Γ T_d p τ ∧ (shared = false → SubstDeclStmt D Δ Γ T_d p τ)

/-- A lifetime used consistently with the declared variances, and locally
    closed (so not bound by a function pointer), is compared at the polarity it
    occupies once the binders of `T_d` are instantiated. -/
theorem WfVarLft.lftComp {Γ : LftCtx} {T_d : TypeDecl} {ℓ : LftVar}
    {q : Variance} {αs αs' : List (Option LftVar)} (h : WfVarLft T_d ℓ q)
    (hlc : LftVar.LC [] (some ℓ))
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) :
    LftComp Γ q (T_d.substLftVar αs (some ℓ)) (T_d.substLftVar αs' (some ℓ)) := by
  rcases h with ⟨d, i, rfl⟩ | ⟨i, hi, hname, hle⟩
  · simp [LftVar.LC] at hlc
  · subst hname
    exact LftComp.of_le hle (hα i hi)

/-! #### Function pointers

The components of a function pointer are compared once its binder is opened at
fresh lifetimes `β⃗`. The opened body is a declared type of the extension
`T_d.extendLfts β⃗` (`HR/DeclExtend.lean`, `HR/VarianceOpen.lean`), instantiated
by the arguments extended with `β⃗` themselves, in the context extended with the
opened constraints of the target. -/

/-- A type argument of a declared type variable is one of the arguments. -/
theorem TypeDecl.tyArg_typeVar_mem {T_d : TypeDecl} {τs : List Value} {j : Nat}
    (hj : j < T_d.typeVars.length) (hlen : T_d.typeVars.length = τs.length) :
    ∃ v ∈ τs, T_d.tyArg τs (T_d.typeVars[j]).name = some v := by
  obtain ⟨i, hi⟩ : ∃ i,
      T_d.typeVars.findIdx? (fun b => b.name = (T_d.typeVars[j]).name) = some i := by
    cases h : T_d.typeVars.findIdx? (fun b => b.name = (T_d.typeVars[j]).name) with
    | none =>
        simp only [List.findIdx?_eq_none_iff, decide_eq_false_iff_not] at h
        exact absurd rfl (h _ (List.getElem_mem hj))
    | some i => exact ⟨i, rfl⟩
  have hil : i < τs.length := hlen ▸ (List.findIdx?_eq_some_iff_getElem.mp hi).1
  exact ⟨τs[i], List.getElem_mem hil, by simp [TypeDecl.tyArg, hi, hil]⟩

/-- Closed lifetime arguments are unchanged by the shift under a binder. -/
private theorem map_shift_of_closed {αs : List (Option LftVar)}
    (h : ∀ α ∈ αs, LftVar.LC [] α) : αs.map (·.map (LftVar.shift 0)) = αs :=
  (List.map_congr_left (fun α hα => LftVar.map_shift_of_LC (h α hα) (Nat.le_refl _))).trans
    (List.map_id' αs)

/-- Instantiating under a binder and opening it at fresh lifetimes is opening
    first and instantiating the extended declaration. -/
private theorem Value.openBody_substDecl_shift {T_d : TypeDecl} {βs : List Lifetime}
    (hT : ∀ β ∈ βs, β ∉ T_d.boundLifetimes) {g : Value}
    (hg : ∀ β ∈ βs, β ∉ g.allLifetimes) (αs : List (Option LftVar)) (τs : List Value) :
    (g.substDecl T_d (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0))).openBody
        (βs.map some) =
      (g.openLft 0 (βs.map some)).substDecl (T_d.extendLfts βs)
        (T_d.extendArgs (αs.map (·.map (LftVar.shift 0))) βs) (τs.map (Value.shiftLft 0)) :=
  Value.substDecl_openLft_extend hT g 0 αs τs hg

/-- The extended arguments of closed lifetime arguments are closed. -/
private theorem TypeDecl.extendArgs_LC {T_d : TypeDecl} {αs : List (Option LftVar)}
    (h : ∀ α ∈ αs, LftVar.LC [] α) (βs : List Lifetime) :
    ∀ α ∈ T_d.extendArgs αs βs, LftVar.LC [] α := by
  intro α hα
  simp only [TypeDecl.extendArgs, List.mem_append, List.mem_map, List.mem_range] at hα
  rcases hα with ⟨i, -, rfl⟩ | ⟨β, -, rfl⟩
  · cases hi : αs[i]? with
    | none => trivial
    | some a => exact h a (List.mem_of_getElem? hi)
  · trivial

/-- A shifted lifetime argument, fresh for `β⃗`, is fixed by opening and by the
    free part of `openK`. -/
private theorem TypeDecl.lftArg_shift_fresh {T_d : TypeDecl} {xs : List (Option LftVar)}
    {a : Lifetime} {βs : List Lifetime}
    (hfr : ∀ β ∈ βs, ∀ α ∈ xs, β ∉ LftVar.freeLifetimes α) :
    ((T_d.lftArg xs a).map (LftVar.shift 0)).bind (LftVar.openLft 0 (βs.map some)) =
        (T_d.lftArg xs a).map (LftVar.shift 0) ∧
      LftVar.mapFree (Lifetime.killFree βs) ((T_d.lftArg xs a).map (LftVar.shift 0)) =
        (T_d.lftArg xs a).map (LftVar.shift 0) := by
  refine ⟨LftVar.bind_openLft_map_shift 0 _ _, ?_⟩
  rcases TypeDecl.lftArg_eq_none_or_mem (T_d := T_d) (αs := xs) (α := a) with h | h
  · rw [h]
    rfl
  · exact LftVar.mapFree_killFree_of_fresh (fun β hβ => by
      rw [LftVar.freeLifetimes_map_shift]
      exact hfr β hβ _ h)

/-- The shifted lifetime arguments of a closed side are closed. -/
private theorem SubstArgsLC.shift {αs αs' : List (Option LftVar)} (h : SubstArgsLC αs αs') :
    SubstArgsLC (αs.map (·.map (LftVar.shift 0))) (αs'.map (·.map (LftVar.shift 0))) :=
  Or.imp (fun h => by rwa [map_shift_of_closed h]) (fun h => by rwa [map_shift_of_closed h]) h

/-- The extended shifted lifetime arguments of a closed side are closed. -/
private theorem SubstArgsLC.extend {T_d : TypeDecl} {αs αs' : List (Option LftVar)}
    (h : SubstArgsLC αs αs') (βs : List Lifetime) :
    SubstArgsLC (T_d.extendArgs (αs.map (·.map (LftVar.shift 0))) βs)
      (T_d.extendArgs (αs'.map (·.map (LftVar.shift 0))) βs) :=
  Or.imp (fun h => TypeDecl.extendArgs_LC h βs) (fun h => TypeDecl.extendArgs_LC h βs) h.shift

/-- Instantiating a lifetime of a locally closed constraint with closed
    arguments keeps it locally closed. -/
private theorem TypeDecl.substLftVar_LC {T_d : TypeDecl} {αs : List (Option LftVar)}
    {A : List Nat} {a : Option LftVar} (ha : LftVar.LC A a)
    (hαs : ∀ α ∈ αs, LftVar.LC [] α) : LftVar.LC A (T_d.substLftVar αs a) := by
  rcases a with _ | ⟨x⟩ | b
  · trivial
  · show LftVar.LC A (T_d.lftArg αs x)
    rcases TypeDecl.lftArg_eq_none_or_mem (T_d := T_d) (αs := αs) (α := x) with h | h
    · rw [h]
      trivial
    · have hc := hαs _ h
      rcases hy : T_d.lftArg αs x with _ | ⟨y⟩ | ⟨d, i⟩
      · trivial
      · trivial
      · rw [hy] at hc
        simp [LftVar.LC] at hc
  · exact ha

/-- The lifetimes of the extension are compared as the declared ones, the fresh
    ones being instantiated by themselves. -/
private theorem lftComp_extendArgs {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option LftVar)} {βs : List Lifetime}
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name) (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hK : KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ')
    (hT : ∀ β ∈ βs, β ∉ T_d.boundLifetimes)
    (hfr : ∀ β ∈ βs, ∀ α ∈ αs ++ αs', β ∉ LftVar.freeLifetimes α) :
    ∀ l (hl : l < (T_d.extendLfts βs).lifetimes.length),
      LftComp Γ' ((T_d.extendLfts βs).lifetimes[l]).variance
        ((T_d.extendLfts βs).lftArg (T_d.extendArgs (αs.map (·.map (LftVar.shift 0))) βs)
          ((T_d.extendLfts βs).lifetimes[l]).name)
        ((T_d.extendLfts βs).lftArg (T_d.extendArgs (αs'.map (·.map (LftVar.shift 0))) βs)
          ((T_d.extendLfts βs).lifetimes[l]).name) := by
  intro l hl
  by_cases hlt : l < T_d.lifetimes.length
  · obtain ⟨hl', heq⟩ := TypeDecl.extendLfts_getElem_left (βs := βs) hlt
    have hb : (T_d.lifetimes[l]).name ∈ T_d.boundLifetimes := by
      simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
      exact ⟨_, List.getElem_mem hlt, rfl⟩
    have hfix := TypeDecl.lftArg_shift_fresh (T_d := T_d) (a := (T_d.lifetimes[l]).name)
      (fun β hβ α h => hfr β hβ α (List.mem_append_left _ h))
    have hfix' := TypeDecl.lftArg_shift_fresh (T_d := T_d) (a := (T_d.lifetimes[l]).name)
      (fun β hβ α h => hfr β hβ α (List.mem_append_right _ h))
    have h := hK.lftComp ((hα l hlt).shift 0)
    rw [hfix.2, hfix'.2] at h
    simp only [heq, TypeDecl.lftArg_extend_of_bound hb]
    rw [← TypeDecl.lftArg_map (f := fun x => x.map (LftVar.shift 0)) rfl,
      ← TypeDecl.lftArg_map (f := fun x => x.map (LftVar.shift 0)) rfl]
    exact h
  · obtain ⟨i, rfl⟩ : ∃ i, l = T_d.lifetimes.length + i := ⟨l - T_d.lifetimes.length, by omega⟩
    have hi : i < βs.length := by
      simp only [TypeDecl.extendLfts, List.length_append, List.length_map] at hl
      omega
    have heq : (T_d.extendLfts βs).lifetimes[T_d.lifetimes.length + i] =
        (⟨βs[i], .invariant⟩ : LftBinder) := by
      simp [TypeDecl.extendLfts, List.getElem_append_right]
    simp only [heq, TypeDecl.lftArg_extend_of_fresh (hT _ (List.getElem_mem hi))
      (List.getElem_mem hi)]
    exact LftComp.refl_self

/-- `SharedSubtype.extend_fresh` at a polarity. -/
private theorem SharedSubtypeV.extend_fresh {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {βs : List Lifetime} (hβ : ∀ β ∈ βs, β ∉ Γ.live) (C : List LftVarConstraint)
    {q : Variance} {a b : Value} (h : SharedSubtypeV D Δ Γ q a b)
    (hwa : a.WellFormedRec D Δ) (hwb : b.WellFormedRec D Δ)
    (hoa : a.openLft 0 (βs.map some) = a) (hob : b.openLft 0 (βs.map some) = b)
    (hfa : ∀ β ∈ βs, β ∉ a.allLifetimes) (hfb : ∀ β ∈ βs, β ∉ b.allLifetimes) :
    SharedSubtypeV D Δ (Γ.extend βs C) q a b := by
  cases h with
  | covariant h => exact .covariant (SharedSubtype.extend_fresh hD hβ C h hwa hwb hoa hob hfa hfb)
  | contravariant h =>
      exact .contravariant (SharedSubtype.extend_fresh hD hβ C h hwb hwa hob hoa hfb hfa)
  | invariant h₁ h₂ =>
      exact .invariant (SharedSubtype.extend_fresh hD hβ C h₁ hwa hwb hoa hob hfa hfb)
        (SharedSubtype.extend_fresh hD hβ C h₂ hwb hwa hob hoa hfb hfa)

/-- `Subtype.extend_fresh` at a polarity. -/
private theorem SubtypeV.extend_fresh {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {βs : List Lifetime} (hβ : ∀ β ∈ βs, β ∉ Γ.live) (C : List LftVarConstraint)
    {q : Variance} {a b : Value} (h : SubtypeV D Δ Γ q a b)
    (hwa : a.WellFormedRec D Δ) (hwb : b.WellFormedRec D Δ)
    (hoa : a.openLft 0 (βs.map some) = a) (hob : b.openLft 0 (βs.map some) = b)
    (hfa : ∀ β ∈ βs, β ∉ a.allLifetimes) (hfb : ∀ β ∈ βs, β ∉ b.allLifetimes) :
    SubtypeV D Δ (Γ.extend βs C) q a b := by
  cases h with
  | covariant h => exact .covariant (Subtype.extend_fresh hD hβ C h hwa hwb hoa hob hfa hfb)
  | contravariant h =>
      exact .contravariant (Subtype.extend_fresh hD hβ C h hwb hwa hob hoa hfb hfa)
  | invariant h₁ h₂ =>
      exact .invariant (Subtype.extend_fresh hD hβ C h₁ hwa hwb hoa hob hfa hfb)
        (Subtype.extend_fresh hD hβ C h₂ hwb hwa hob hoa hfb hfa)

/-- Shared subtyping at a polarity survives shifting the bound lifetimes. -/
private theorem SharedSubtypeV.shiftLft {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {q : Variance} {a b : Value} (h : SharedSubtypeV D Δ Γ q a b) (c : Nat) :
    SharedSubtypeV D Δ Γ q (a.shiftLft c) (b.shiftLft c) := by
  cases h with
  | covariant h => exact .covariant ((subtypeBlock_shiftLft hD).1 h c)
  | contravariant h => exact .contravariant ((subtypeBlock_shiftLft hD).1 h c)
  | invariant h₁ h₂ =>
      exact .invariant ((subtypeBlock_shiftLft hD).1 h₁ c) ((subtypeBlock_shiftLft hD).1 h₂ c)

/-- Subtyping survives shifting the bound lifetimes. -/
private theorem Subtype.shiftLft_empty {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {a b : Value} (h : Subtype D Δ Γ ∅ a b) (c : Nat) :
    Subtype D Δ Γ ∅ (a.shiftLft c) (b.shiftLft c) := by
  have h' := (subtypeBlock_shiftLft hD).2.1 h c
  rwa [Finset.image_empty] at h'

/-- Subtyping at a polarity survives shifting the bound lifetimes. -/
private theorem SubtypeV.shiftLft {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {q : Variance} {a b : Value} (h : SubtypeV D Δ Γ q a b) (c : Nat) :
    SubtypeV D Δ Γ q (a.shiftLft c) (b.shiftLft c) := by
  cases h with
  | covariant h => exact .covariant (Subtype.shiftLft_empty hD h c)
  | contravariant h => exact .contravariant (Subtype.shiftLft_empty hD h c)
  | invariant h₁ h₂ =>
      exact .invariant (Subtype.shiftLft_empty hD h₁ c) (Subtype.shiftLft_empty hD h₂ c)

/-- The shared type-argument hypothesis survives the shift under a binder and
    opening that binder at lifetimes fresh for the context and the arguments. -/
private theorem VarSharedHyp.extend_shift {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {τs τs' : List Value} {βs : List Lifetime}
    (h : VarSharedHyp D Δ Γ T_d τs τs') (hok : SubstWfOk D T_d Δ τs τs')
    (hβ : ∀ β ∈ βs, β ∉ Γ.live)
    (hfr : ∀ β ∈ βs, ∀ v ∈ (τs ++ τs').map (Value.shiftLft 0), β ∉ v.allLifetimes)
    (C : List LftVarConstraint) :
    VarSharedHyp D Δ (Γ.extend βs C) (T_d.extendLfts βs)
      (τs.map (Value.shiftLft 0)) (τs'.map (Value.shiftLft 0)) := by
  intro j hj
  obtain ⟨v, hv, he⟩ := TypeDecl.tyArg_typeVar_mem (T_d := T_d) hj hok.len
  obtain ⟨v', hv', he'⟩ := TypeDecl.tyArg_typeVar_mem (T_d := T_d) hj hok.len'
  have hj' := h j hj
  rw [he, he'] at hj'
  show SharedSubtypeV D Δ (Γ.extend βs C) (T_d.typeVars[j]).variance
    ((T_d.tyArg (τs.map (Value.shiftLft 0)) (T_d.typeVars[j]).name).getD
      (.var (T_d.typeVars[j]).name))
    ((T_d.tyArg (τs'.map (Value.shiftLft 0)) (T_d.typeVars[j]).name).getD
      (.var (T_d.typeVars[j]).name))
  rw [TypeDecl.tyArg_map_ext, TypeDecl.tyArg_map_ext, he, he']
  have hw := Value.WellFormedRec.shiftLft hok.decls v 0 (hok.args v hv)
  have hw' := Value.WellFormedRec.shiftLft hok.decls v' 0 (hok.args' v' hv')
  exact SharedSubtypeV.extend_fresh hok.decls hβ C (hj'.shiftLft hok.decls 0)
    hw hw' (Value.openLft_shiftLft _ v 0) (Value.openLft_shiftLft _ v' 0)
    (fun β hb => hfr β hb _ (List.mem_map_of_mem (List.mem_append_left _ hv)))
    (fun β hb => hfr β hb _ (List.mem_map_of_mem (List.mem_append_right _ hv')))

/-- The regular type-argument hypothesis survives the shift under a binder and
    opening that binder at lifetimes fresh for the context and the arguments. -/
private theorem VarSubHyp.extend_shift {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {τs τs' : List Value} {X : Finset String} {βs : List Lifetime}
    (h : VarSubHyp D Δ Γ T_d τs τs' X) (hok : SubstWfOk D T_d Δ τs τs')
    (hβ : ∀ β ∈ βs, β ∉ Γ.live)
    (hfr : ∀ β ∈ βs, ∀ v ∈ (τs ++ τs').map (Value.shiftLft 0), β ∉ v.allLifetimes)
    (C : List LftVarConstraint) :
    VarSubHyp D Δ (Γ.extend βs C) (T_d.extendLfts βs)
      (τs.map (Value.shiftLft 0)) (τs'.map (Value.shiftLft 0)) X := by
  intro j hj hX
  obtain ⟨v, hv, he⟩ := TypeDecl.tyArg_typeVar_mem (T_d := T_d) hj hok.len
  obtain ⟨v', hv', he'⟩ := TypeDecl.tyArg_typeVar_mem (T_d := T_d) hj hok.len'
  have hj' := h j hj hX
  rw [he, he'] at hj'
  show SubtypeV D Δ (Γ.extend βs C) (T_d.typeVars[j]).variance
    ((T_d.tyArg (τs.map (Value.shiftLft 0)) (T_d.typeVars[j]).name).getD
      (.var (T_d.typeVars[j]).name))
    ((T_d.tyArg (τs'.map (Value.shiftLft 0)) (T_d.typeVars[j]).name).getD
      (.var (T_d.typeVars[j]).name))
  rw [TypeDecl.tyArg_map_ext, TypeDecl.tyArg_map_ext, he, he']
  have hw := Value.WellFormedRec.shiftLft hok.decls v 0 (hok.args v hv)
  have hw' := Value.WellFormedRec.shiftLft hok.decls v' 0 (hok.args' v' hv')
  exact SubtypeV.extend_fresh hok.decls hβ C (hj'.shiftLft hok.decls 0)
    hw hw' (Value.openLft_shiftLft _ v 0) (Value.openLft_shiftLft _ v' 0)
    (fun β hb => hfr β hb _ (List.mem_map_of_mem (List.mem_append_left _ hv)))
    (fun β hb => hfr β hb _ (List.mem_map_of_mem (List.mem_append_right _ hv')))

/-- A lifetime of a function-pointer constraint accepted by `wf_var_lft` is
    compared at its polarity once instantiated under the binder, opened at
    lifetimes fresh for the arguments and carried into the opened context. -/
private theorem WfVarLft.lftComp_open {Γ Γ' : LftCtx} {T_d : TypeDecl} {ℓ : LftVar}
    {q : Variance} {αs αs' : List (Option LftVar)} {βs : List Lifetime}
    (h : WfVarLft T_d ℓ q)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name) (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hK : KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ')
    (hfr : ∀ β ∈ βs, ∀ α ∈ αs ++ αs', β ∉ LftVar.freeLifetimes α) :
    LftComp Γ' q
      ((T_d.substLftVar (αs.map (·.map (LftVar.shift 0))) (some ℓ)).bind
        (LftVar.openLft 0 (βs.map some)))
      ((T_d.substLftVar (αs'.map (·.map (LftVar.shift 0))) (some ℓ)).bind
        (LftVar.openLft 0 (βs.map some))) := by
  rcases h with ⟨d, i, rfl⟩ | ⟨i, hi, hname, hle⟩
  · exact LftComp.refl_self
  · subst hname
    have hfix := TypeDecl.lftArg_shift_fresh (T_d := T_d) (a := (T_d.lifetimes[i]).name)
      (fun β hβ α h => hfr β hβ α (List.mem_append_left _ h))
    have hfix' := TypeDecl.lftArg_shift_fresh (T_d := T_d) (a := (T_d.lifetimes[i]).name)
      (fun β hβ α h => hfr β hβ α (List.mem_append_right _ h))
    have hc := hK.lftComp ((LftComp.of_le hle (hα i hi)).shift 0)
    rw [hfix.2, hfix'.2] at hc
    show LftComp Γ' q
      ((T_d.lftArg (αs.map (·.map (LftVar.shift 0))) (T_d.lifetimes[i]).name).bind _)
      ((T_d.lftArg (αs'.map (·.map (LftVar.shift 0))) (T_d.lifetimes[i]).name).bind _)
    rw [← TypeDecl.lftArg_map (f := fun x => x.map (LftVar.shift 0)) rfl,
      ← TypeDecl.lftArg_map (f := fun x => x.map (LftVar.shift 0)) rfl, hfix.1, hfix'.1]
    exact hc

/-- An endpoint of a locally closed constraint, instantiated with closed
    arguments and opened, is not bound. -/
private theorem TypeDecl.substLftVar_open_ne_bound {T_d : TypeDecl}
    {αs : List (Option LftVar)} {n : Nat} {βs : List Lifetime} (hn : βs.length = n)
    {a : Option LftVar} (ha : LftVar.LC [n] a) (hαs : ∀ α ∈ αs, LftVar.LC [] α)
    (b : BoundLft) :
    (T_d.substLftVar αs a).bind (LftVar.openLft 0 (βs.map some)) ≠ some (.bound b) :=
  LftVar.openLft_zero_ne_bound (by rw [List.length_map]; exact hn)
    (TypeDecl.substLftVar_LC ha hαs) b

/-- The lifetimes the fresh lifetimes opening a function pointer must avoid:
    those of the context, of the declaration, of the declared type and of the
    arguments. -/
private def fnPtrAvoid (Γ : LftCtx) (T_d : TypeDecl) (τ : Value)
    (αs αs' : List (Option LftVar)) (τs τs' : List Value) : Finset Lifetime :=
  Γ.live ∪ T_d.boundLifetimes ∪ τ.allLifetimes ∪
    ((αs ++ αs').flatMap (fun α => (LftVar.toFree? α).toList)).toFinset ∪
    ((τs ++ τs').map (Value.shiftLft 0)).foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅

/-- The freshness facts of the function-pointer case, from a single cofinite
    set. -/
private theorem substDecl_fnPtr_fresh {Γ : LftCtx} {T_d : TypeDecl} {n : Nat}
    {C : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    {αs αs' : List (Option LftVar)} {τs τs' : List Value} {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ fnPtrAvoid Γ T_d (.fnPtr n C fs f₀) αs αs' τs τs') :
    (∀ β ∈ βs, β ∉ Γ.live) ∧ (∀ β ∈ βs, β ∉ T_d.boundLifetimes) ∧
      (∀ g ∈ fs, ∀ β ∈ βs, β ∉ g.allLifetimes) ∧ (∀ β ∈ βs, β ∉ f₀.allLifetimes) ∧
      (∀ β ∈ βs, ∀ α ∈ αs ++ αs', β ∉ LftVar.freeLifetimes α) ∧
      (∀ β ∈ βs, ∀ v ∈ (τs ++ τs').map (Value.shiftLft 0), β ∉ v.allLifetimes) := by
  simp only [fnPtrAvoid] at hβ
  refine ⟨fun β hb hm => hβ β hb (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))),
    fun β hb hm => hβ β hb (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))),
    fun g hg β hb hm => hβ β hb (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (by
        simp only [Value.allLifetimes, Finset.mem_union]
        exact .inl (.inr (Values.mem_foldl_allLifetimes hg hm)))))),
    fun β hb hm => hβ β hb (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (by
        simp only [Value.allLifetimes, Finset.mem_union]
        exact .inr hm)))),
    fun β hb α hα hm => hβ β hb (Finset.mem_union_left _ (Finset.mem_union_right _
      (List.mem_toFinset.mpr (List.mem_flatMap.mpr
        ⟨α, hα, by simpa [LftVar.freeLifetimes] using hm⟩)))),
    fun β hb v hv hm => hβ β hb (Finset.mem_union_right _
      (Values.mem_foldl_allLifetimes hv hm))⟩

/-- `SharedSubtype-FnPtr` between two instantiations of a declared function
    pointer, one of them with closed lifetime arguments, from the comparisons of
    its opened components and of the lifetimes of its constraints. -/
private theorem SharedSubtype.fnPtr_substDecl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {n : Nat} {C : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    {αa αb : List (Option LftVar)} {τa τb : List Value} (L : Finset Lifetime)
    (hCLC : ∀ c ∈ C, LftVar.LC [n] c.shorter ∧ LftVar.LC [n] c.longer)
    (hCne : ∀ c ∈ C, c.shorter ≠ none ∧ c.longer ≠ none)
    (hone : (∀ α ∈ αa, LftVar.LC [] α) ∨ (∀ α ∈ αb, LftVar.LC [] α))
    (hcon : ∀ βs : List Lifetime, βs.length = n → βs.Nodup → (∀ β ∈ βs, β ∉ L) →
      ∀ c ∈ C, ∀ ℓ ℓ', c.shorter = some ℓ → c.longer = some ℓ' →
        LftLe (Γ.extend βs (LftVarConstraint.openBody (βs.map some)
            (T_d.substConstraints αb C)))
          ((T_d.substLftVar αa (some ℓ)).bind (LftVar.openLft 0 (βs.map some)))
          ((T_d.substLftVar αb (some ℓ)).bind (LftVar.openLft 0 (βs.map some))) ∧
        LftLe (Γ.extend βs (LftVarConstraint.openBody (βs.map some)
            (T_d.substConstraints αb C)))
          ((T_d.substLftVar αb (some ℓ')).bind (LftVar.openLft 0 (βs.map some)))
          ((T_d.substLftVar αa (some ℓ')).bind (LftVar.openLft 0 (βs.map some))))
    (hin : ∀ βs : List Lifetime, βs.length = n → βs.Nodup → (∀ β ∈ βs, β ∉ L) →
      ∀ k (hk : k < fs.length),
        SharedSubtype D Δ (Γ.extend βs (LftVarConstraint.openBody (βs.map some)
            (T_d.substConstraints αb C)))
          ((fs[k].substDecl T_d αb τb).openBody (βs.map some))
          ((fs[k].substDecl T_d αa τa).openBody (βs.map some)))
    (hout : ∀ βs : List Lifetime, βs.length = n → βs.Nodup → (∀ β ∈ βs, β ∉ L) →
        SharedSubtype D Δ (Γ.extend βs (LftVarConstraint.openBody (βs.map some)
            (T_d.substConstraints αb C)))
          ((f₀.substDecl T_d αa τa).openBody (βs.map some))
          ((f₀.substDecl T_d αb τb).openBody (βs.map some))) :
    SharedSubtype D Δ Γ
      (.fnPtr n (T_d.substConstraints αa C) (fs.map (Value.substDecl T_d αa τa))
        (f₀.substDecl T_d αa τa))
      (.fnPtr n (T_d.substConstraints αb C) (fs.map (Value.substDecl T_d αb τb))
        (f₀.substDecl T_d αb τb)) := by
  refine .fnPtr rfl rfl (by simp) L (fun βs hn hnd hL => ?_)
    (fun βs hn hnd hL k hk => ?_) hout
  · intro c hc
    simp only [LftVarConstraint.openBody, LftVarConstraint.openLft, TypeDecl.substConstraints,
      List.map_map, List.mem_map, Function.comp_apply] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    obtain ⟨ℓ, hs⟩ := Option.ne_none_iff_exists'.mp (hCne c₀ hc₀).1
    obtain ⟨ℓ', hl⟩ := Option.ne_none_iff_exists'.mp (hCne c₀ hc₀).2
    obtain ⟨h₁, h₃⟩ := hcon βs hn hnd hL c₀ hc₀ ℓ ℓ' hs hl
    have hsLC := (hCLC c₀ hc₀).1
    have hlLC := (hCLC c₀ hc₀).2
    rw [hs] at hsLC
    rw [hl] at hlLC
    have hnb : ∀ {a : Option LftVar}, LftVar.LC [n] a → ∀ b,
        (T_d.substLftVar αa a).bind (LftVar.openLft 0 (βs.map some)) = some (.bound b) →
        (T_d.substLftVar αb a).bind (LftVar.openLft 0 (βs.map some)) = some (.bound b) →
          False := by
      intro a ha b hA hB
      rcases hone with h | h
      · exact TypeDecl.substLftVar_open_ne_bound hn ha h b hA
      · exact TypeDecl.substLftVar_open_ne_bound hn ha h b hB
    have hmem : (⟨(T_d.substLftVar αb c₀.shorter).bind (LftVar.openLft 0 (βs.map some)),
        (T_d.substLftVar αb c₀.longer).bind (LftVar.openLft 0 (βs.map some))⟩ :
          LftVarConstraint) ∈
        LftVarConstraint.openBody (βs.map some) (T_d.substConstraints αb C) := by
      simp only [LftVarConstraint.openBody, LftVarConstraint.openLft,
        TypeDecl.substConstraints, List.map_map, List.mem_map, Function.comp_apply]
      exact ⟨c₀, hc₀, rfl⟩
    rw [hs, hl] at hmem ⊢
    by_cases hbs : ∃ b, (T_d.substLftVar αb (some ℓ)).bind (LftVar.openLft 0 (βs.map some)) =
        some (.bound b)
    · obtain ⟨b, hb⟩ := hbs
      rcases h₁.bound_right hb with hA | hd
      · exact (hnb hsLC b hA hb).elim
      · exact .deadLe hd
    · by_cases hbl : ∃ b,
          (T_d.substLftVar αb (some ℓ')).bind (LftVar.openLft 0 (βs.map some)) =
            some (.bound b)
      · obtain ⟨b, hb⟩ := hbl
        exact (hnb hlLC b (h₃.bound_left hb) hb).elim
      · have h₂ := LftCtx.extend_satisfies_of_mem Γ βs hmem (fun b hb => hbs ⟨b, hb⟩)
          (fun b hb => hbl ⟨b, hb⟩)
        exact (h₁.trans h₂).trans h₃
  · have hk' : k < fs.length := by simpa using hk
    simpa only [List.getElem_map] using hin βs hn hnd hL k hk'

/-- `Subtype-FnPtr` between two instantiations of a declared function pointer
    (see `SharedSubtype.fnPtr_substDecl`). -/
private theorem Subtype.fnPtr_substDecl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {n : Nat} {C : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    {αa αb : List (Option LftVar)} {τa τb : List Value} (L : Finset Lifetime)
    (hCLC : ∀ c ∈ C, LftVar.LC [n] c.shorter ∧ LftVar.LC [n] c.longer)
    (hCne : ∀ c ∈ C, c.shorter ≠ none ∧ c.longer ≠ none)
    (hone : (∀ α ∈ αa, LftVar.LC [] α) ∨ (∀ α ∈ αb, LftVar.LC [] α))
    (hcon : ∀ βs : List Lifetime, βs.length = n → βs.Nodup → (∀ β ∈ βs, β ∉ L) →
      ∀ c ∈ C, ∀ ℓ ℓ', c.shorter = some ℓ → c.longer = some ℓ' →
        LftLe (Γ.extend βs (LftVarConstraint.openBody (βs.map some)
            (T_d.substConstraints αb C)))
          ((T_d.substLftVar αa (some ℓ)).bind (LftVar.openLft 0 (βs.map some)))
          ((T_d.substLftVar αb (some ℓ)).bind (LftVar.openLft 0 (βs.map some))) ∧
        LftLe (Γ.extend βs (LftVarConstraint.openBody (βs.map some)
            (T_d.substConstraints αb C)))
          ((T_d.substLftVar αb (some ℓ')).bind (LftVar.openLft 0 (βs.map some)))
          ((T_d.substLftVar αa (some ℓ')).bind (LftVar.openLft 0 (βs.map some))))
    (hin : ∀ βs : List Lifetime, βs.length = n → βs.Nodup → (∀ β ∈ βs, β ∉ L) →
      ∀ k (hk : k < fs.length),
        Subtype D Δ (Γ.extend βs (LftVarConstraint.openBody (βs.map some)
            (T_d.substConstraints αb C))) ∅
          ((fs[k].substDecl T_d αb τb).openBody (βs.map some))
          ((fs[k].substDecl T_d αa τa).openBody (βs.map some)))
    (hout : ∀ βs : List Lifetime, βs.length = n → βs.Nodup → (∀ β ∈ βs, β ∉ L) →
        Subtype D Δ (Γ.extend βs (LftVarConstraint.openBody (βs.map some)
            (T_d.substConstraints αb C))) ∅
          ((f₀.substDecl T_d αa τa).openBody (βs.map some))
          ((f₀.substDecl T_d αb τb).openBody (βs.map some))) :
    Subtype D Δ Γ ∅
      (.fnPtr n (T_d.substConstraints αa C) (fs.map (Value.substDecl T_d αa τa))
        (f₀.substDecl T_d αa τa))
      (.fnPtr n (T_d.substConstraints αb C) (fs.map (Value.substDecl T_d αb τb))
        (f₀.substDecl T_d αb τb)) := by
  refine .fnPtr rfl rfl (by simp) L (fun βs hn hnd hL => ?_)
    (fun βs hn hnd hL k hk => ?_) hout
  · intro c hc
    simp only [LftVarConstraint.openBody, LftVarConstraint.openLft, TypeDecl.substConstraints,
      List.map_map, List.mem_map, Function.comp_apply] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    obtain ⟨ℓ, hs⟩ := Option.ne_none_iff_exists'.mp (hCne c₀ hc₀).1
    obtain ⟨ℓ', hl⟩ := Option.ne_none_iff_exists'.mp (hCne c₀ hc₀).2
    obtain ⟨h₁, h₃⟩ := hcon βs hn hnd hL c₀ hc₀ ℓ ℓ' hs hl
    have hsLC := (hCLC c₀ hc₀).1
    have hlLC := (hCLC c₀ hc₀).2
    rw [hs] at hsLC
    rw [hl] at hlLC
    have hnb : ∀ {a : Option LftVar}, LftVar.LC [n] a → ∀ b,
        (T_d.substLftVar αa a).bind (LftVar.openLft 0 (βs.map some)) = some (.bound b) →
        (T_d.substLftVar αb a).bind (LftVar.openLft 0 (βs.map some)) = some (.bound b) →
          False := by
      intro a ha b hA hB
      rcases hone with h | h
      · exact TypeDecl.substLftVar_open_ne_bound hn ha h b hA
      · exact TypeDecl.substLftVar_open_ne_bound hn ha h b hB
    have hmem : (⟨(T_d.substLftVar αb c₀.shorter).bind (LftVar.openLft 0 (βs.map some)),
        (T_d.substLftVar αb c₀.longer).bind (LftVar.openLft 0 (βs.map some))⟩ :
          LftVarConstraint) ∈
        LftVarConstraint.openBody (βs.map some) (T_d.substConstraints αb C) := by
      simp only [LftVarConstraint.openBody, LftVarConstraint.openLft,
        TypeDecl.substConstraints, List.map_map, List.mem_map, Function.comp_apply]
      exact ⟨c₀, hc₀, rfl⟩
    rw [hs, hl] at hmem ⊢
    by_cases hbs : ∃ b, (T_d.substLftVar αb (some ℓ)).bind (LftVar.openLft 0 (βs.map some)) =
        some (.bound b)
    · obtain ⟨b, hb⟩ := hbs
      rcases h₁.bound_right hb with hA | hd
      · exact (hnb hsLC b hA hb).elim
      · exact .deadLe hd
    · by_cases hbl : ∃ b,
          (T_d.substLftVar αb (some ℓ')).bind (LftVar.openLft 0 (βs.map some)) =
            some (.bound b)
      · obtain ⟨b, hb⟩ := hbl
        exact (hnb hlLC b (h₃.bound_left hb) hb).elim
      · have h₂ := LftCtx.extend_satisfies_of_mem Γ βs hmem (fun b hb => hbs ⟨b, hb⟩)
          (fun b hb => hbl ⟨b, hb⟩)
        exact (h₁.trans h₂).trans h₃
  · have hk' : k < fs.length := by simpa using hk
    simpa only [List.getElem_map] using hin βs hn hnd hL k hk'

/-- The induction hypothesis at an opened component of a function pointer, for
    shared subtyping. -/
private theorem openBody_sharedV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {shared : Bool} {q : Variance} {n : Nat} {g : Value} {βs : List Lifetime}
    (ih : SubstDeclBothStmt D Δ (g.openLft 0 (βs.map some)))
    (hg : WfVariance D shared q T_d g) (hgLC : g.LC [n])
    (hgW : g.WellFormedRec D T_d.boundTyVarCtx) (hgA : g.ArityOk D)
    (hgne : g.noEmptyLifetime)
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (hs : τs.map Value.shape = τs'.map Value.shape)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name) (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : VarSharedHyp D Δ Γ T_d τs τs') (hok : SubstWfOk D T_d Δ τs τs')
    (hlc : SubstArgsLC αs αs') (hn : βs.length = n)
    (hβΓ : ∀ β ∈ βs, β ∉ Γ.live) (hβT : ∀ β ∈ βs, β ∉ T_d.boundLifetimes)
    (hβg : ∀ β ∈ βs, β ∉ g.allLifetimes)
    (hβα : ∀ β ∈ βs, ∀ α ∈ αs ++ αs', β ∉ LftVar.freeLifetimes α)
    (hβτ : ∀ β ∈ βs, ∀ v ∈ (τs ++ τs').map (Value.shiftLft 0), β ∉ v.allLifetimes)
    (C' : List LftVarConstraint) :
    SharedSubtypeV D Δ (Γ.extend βs C') q
      ((g.substDecl T_d (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0))).openBody
        (βs.map some))
      ((g.substDecl T_d (αs'.map (·.map (LftVar.shift 0))) (τs'.map (Value.shiftLft 0))).openBody
        (βs.map some)) := by
  have hs' : (τs.map (Value.shiftLft 0)).map Value.shape =
      (τs'.map (Value.shiftLft 0)).map Value.shape := by
    simp only [List.map_map, Function.comp_def, Value.shape_shiftLft]
    exact hs
  have hok' : SubstWfOk D (T_d.extendLfts βs) Δ (τs.map (Value.shiftLft 0))
      (τs'.map (Value.shiftLft 0)) :=
    ⟨hok.decls, by rw [List.length_map]; exact hok.len, by rw [List.length_map]; exact hok.len',
      fun v hv => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact Value.WellFormedRec.shiftLft hok.decls u 0 (hok.args u hu),
      fun v hv => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact Value.WellFormedRec.shiftLft hok.decls u 0 (hok.args' u hu),
      hs'⟩
  have hK := KMorph.extend_fresh hβΓ C'
  have hlen : (βs.map some).length = n := by rw [List.length_map]; exact hn
  have hV := hg.openLft_extend (βs := βs) (A := [n]) (k := 0) hgLC (by simp [hn])
  have hres := (ih hV).1 hs' (lftComp_extendArgs hα hK hβT hβα)
    (hτsh.extend_shift hok hβΓ hβτ C') hok' (hlc.extend βs)
    ⟨Value.LC_openBody hlen hgLC, (Value.WellFormedRec.openLft_iff hok.decls _ g 0).mpr hgW⟩
    ((Value.ArityOk.openLft_iff _ g 0).mpr hgA) (Value.noEmptyLifetime_openLft βs g 0 hgne)
  rw [Value.openBody_substDecl_shift hβT hβg αs τs,
    Value.openBody_substDecl_shift hβT hβg αs' τs']
  exact hres

/-- The induction hypothesis at an opened component of a function pointer, for
    subtyping. -/
private theorem openBody_subtypeV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {shared : Bool} {q : Variance} {n : Nat} {g : Value} {βs : List Lifetime}
    (ih : SubstDeclBothStmt D Δ (g.openLft 0 (βs.map some)))
    (hg : WfVariance D shared q T_d g) (hsh : shared = false) (hgLC : g.LC [n])
    (hgW : g.WellFormedRec D T_d.boundTyVarCtx) (hgA : g.ArityOk D)
    (hgne : g.noEmptyLifetime)
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (hs : τs.map Value.shape = τs'.map Value.shape)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name) (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτ : VarSubHyp D Δ Γ T_d τs τs' g.tyvars)
    (hτsh : VarSharedHyp D Δ Γ T_d τs τs') (hok : SubstWfOk D T_d Δ τs τs')
    (hlc : SubstArgsLC αs αs') (hn : βs.length = n)
    (hβΓ : ∀ β ∈ βs, β ∉ Γ.live) (hβT : ∀ β ∈ βs, β ∉ T_d.boundLifetimes)
    (hβg : ∀ β ∈ βs, β ∉ g.allLifetimes)
    (hβα : ∀ β ∈ βs, ∀ α ∈ αs ++ αs', β ∉ LftVar.freeLifetimes α)
    (hβτ : ∀ β ∈ βs, ∀ v ∈ (τs ++ τs').map (Value.shiftLft 0), β ∉ v.allLifetimes)
    (C' : List LftVarConstraint) :
    SubtypeV D Δ (Γ.extend βs C') q
      ((g.substDecl T_d (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0))).openBody
        (βs.map some))
      ((g.substDecl T_d (αs'.map (·.map (LftVar.shift 0))) (τs'.map (Value.shiftLft 0))).openBody
        (βs.map some)) := by
  have hs' : (τs.map (Value.shiftLft 0)).map Value.shape =
      (τs'.map (Value.shiftLft 0)).map Value.shape := by
    simp only [List.map_map, Function.comp_def, Value.shape_shiftLft]
    exact hs
  have hok' : SubstWfOk D (T_d.extendLfts βs) Δ (τs.map (Value.shiftLft 0))
      (τs'.map (Value.shiftLft 0)) :=
    ⟨hok.decls, by rw [List.length_map]; exact hok.len, by rw [List.length_map]; exact hok.len',
      fun v hv => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact Value.WellFormedRec.shiftLft hok.decls u 0 (hok.args u hu),
      fun v hv => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact Value.WellFormedRec.shiftLft hok.decls u 0 (hok.args' u hu),
      hs'⟩
  have hK := KMorph.extend_fresh hβΓ C'
  have hlen : (βs.map some).length = n := by rw [List.length_map]; exact hn
  have hV := hg.openLft_extend (βs := βs) (A := [n]) (k := 0) hgLC (by simp [hn])
  have hτ' : VarSubHyp D Δ (Γ.extend βs C') (T_d.extendLfts βs) (τs.map (Value.shiftLft 0))
      (τs'.map (Value.shiftLft 0)) (g.openLft 0 (βs.map some)).tyvars :=
    (hτ.extend_shift hok hβΓ hβτ C').mono
      (fun x hx => by rwa [Value.tyvars_openLft] at hx)
  have hres := (ih hV).2 hsh hs' (lftComp_extendArgs hα hK hβT hβα) hτ'
    (hτsh.extend_shift hok hβΓ hβτ C') hok' (hlc.extend βs)
    ⟨Value.LC_openBody hlen hgLC, (Value.WellFormedRec.openLft_iff hok.decls _ g 0).mpr hgW⟩
    ((Value.ArityOk.openLft_iff _ g 0).mpr hgA) (Value.noEmptyLifetime_openLft βs g 0 hgne)
  rw [Value.openBody_substDecl_shift hβT hβg αs τs,
    Value.openBody_substDecl_shift hβT hβg αs' τs']
  exact hres

/-- The components of a well-formed function pointer. -/
private theorem fnPtr_component {D : DeclCtx} {Δ : TyVarCtx} {n : Nat}
    {C : List LftVarConstraint} {fs : List Value} {f₀ g : Value}
    (hw : (Value.fnPtr n C fs f₀).WellFormed D Δ) (ha : (Value.fnPtr n C fs f₀).ArityOk D)
    (hne : (Value.fnPtr n C fs f₀).noEmptyLifetime) (hg : g ∈ f₀ :: fs) :
    g.LC [n] ∧ g.WellFormedRec D Δ ∧ g.ArityOk D ∧ g.noEmptyLifetime := by
  rw [Value.WellFormed.fnPtr_iff] at hw
  simp only [Value.ArityOk] at ha
  simp only [Value.noEmptyLifetime] at hne
  rcases List.mem_cons.mp hg with rfl | hg
  · exact ⟨hw.1.2.2, hw.2.2, ha.2, hne.2.2⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    exact ⟨Values.LC_iff.mp hw.1.2.1 _ hg, hw.2.1 _ hg, ha.1.get i hi, hne.2.1 _ hg⟩

/-- The function-pointer case of the shared half of variance soundness. -/
private theorem WfVariance.substDecl_fnPtrShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {n : Nat} {C : List LftVarConstraint}
    {fs : List Value} {f₀ : Value}
    (ih : ∀ {βs : List Lifetime} {g : Value}, g ∈ f₀ :: fs →
      SubstDeclBothStmt D Δ (g.openLft 0 (βs.map some)))
    (hfs : ∀ k (hk : k < fs.length), WfVariance D shared p.reverse T_d fs[k])
    (hf₀ : WfVariance D shared p T_d f₀)
    (hC : ∀ c ∈ C, ∀ ℓ ℓ', c.shorter = some ℓ → c.longer = some ℓ' →
      WfVarLft T_d ℓ p.reverse ∧ WfVarLft T_d ℓ' p) :
    SubstDeclSharedStmt D Δ Γ T_d p (.fnPtr n C fs f₀) := by
  intro αs αs' τs τs' hs hα hτsh hok hlc hw ha hne
  have hCLC := (Value.WellFormed.fnPtr_iff.mp hw).1.1
  have hCne : ∀ c ∈ C, c.shorter ≠ none ∧ c.longer ≠ none := by
    simp only [Value.noEmptyLifetime] at hne
    exact hne.1
  have hbody : ∀ {q : Variance} {g : Value}, g ∈ f₀ :: fs → WfVariance D shared q T_d g →
      ∀ βs : List Lifetime, βs.length = n →
      (∀ β ∈ βs, β ∉ fnPtrAvoid Γ T_d (.fnPtr n C fs f₀) αs αs' τs τs') →
      ∀ C' : List LftVarConstraint,
      SharedSubtypeV D Δ (Γ.extend βs C') q
        ((g.substDecl T_d (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0))).openBody
          (βs.map some))
        ((g.substDecl T_d (αs'.map (·.map (LftVar.shift 0))) (τs'.map (Value.shiftLft 0))).openBody
          (βs.map some)) := by
    intro q g hg hgV βs hn hL C'
    obtain ⟨hβΓ, hβT, hβfs, hβf₀, hβα, hβτ⟩ := substDecl_fnPtr_fresh hL
    obtain ⟨hgLC, hgW, hgA, hgne⟩ := fnPtr_component hw ha hne hg
    have hβg : ∀ β ∈ βs, β ∉ g.allLifetimes := by
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hβf₀
      · exact hβfs g hg
    exact openBody_sharedV (ih hg) hgV hgLC hgW hgA hgne hs hα hτsh hok hlc hn hβΓ hβT hβg
      hβα hβτ C'
  have hf₀m : f₀ ∈ f₀ :: fs := List.mem_cons.mpr (.inl rfl)
  have hfsm : ∀ k (hk : k < fs.length), fs[k] ∈ f₀ :: fs :=
    fun k hk => List.mem_cons_of_mem _ (List.getElem_mem hk)
  simp only [Value.substDecl]
  have hfwd : Variance.covariant ≤ p → SharedSubtype D Δ Γ
      (.fnPtr n (T_d.substConstraints (αs.map (·.map (LftVar.shift 0))) C)
        (fs.map (Value.substDecl T_d (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0))))
        (f₀.substDecl T_d (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0))))
      (.fnPtr n (T_d.substConstraints (αs'.map (·.map (LftVar.shift 0))) C)
        (fs.map (Value.substDecl T_d (αs'.map (·.map (LftVar.shift 0))) (τs'.map (Value.shiftLft 0))))
        (f₀.substDecl T_d (αs'.map (·.map (LftVar.shift 0))) (τs'.map (Value.shiftLft 0)))) := by
    intro hp
    have hpr : Variance.contravariant ≤ p.reverse := Variance.reverse_le_reverse hp
    refine SharedSubtype.fnPtr_substDecl (fnPtrAvoid Γ T_d (.fnPtr n C fs f₀) αs αs' τs τs')
      hCLC hCne hlc.shift (fun βs hn _ hL c hc ℓ ℓ' hsc hlc' => ?_)
      (fun βs hn _ hL k hk => ((hbody (hfsm k hk) (hfs k hk) βs hn hL _).of_le hpr).out_contra)
      (fun βs hn _ hL => ((hbody hf₀m hf₀ βs hn hL _).of_le hp).out_cov)
    obtain ⟨hβΓ, -, -, -, hβα, -⟩ := substDecl_fnPtr_fresh hL
    have hK := KMorph.extend_fresh hβΓ
      (LftVarConstraint.openBody (βs.map some)
        (T_d.substConstraints (αs'.map (·.map (LftVar.shift 0))) C))
    obtain ⟨hw₁, hw₂⟩ := hC c hc ℓ ℓ' hsc hlc'
    exact ⟨LftComp.of_le hpr (hw₁.lftComp_open hα hK hβα),
      LftComp.of_le hp (hw₂.lftComp_open hα hK hβα)⟩
  have hbwd : Variance.contravariant ≤ p → SharedSubtype D Δ Γ
      (.fnPtr n (T_d.substConstraints (αs'.map (·.map (LftVar.shift 0))) C)
        (fs.map (Value.substDecl T_d (αs'.map (·.map (LftVar.shift 0))) (τs'.map (Value.shiftLft 0))))
        (f₀.substDecl T_d (αs'.map (·.map (LftVar.shift 0))) (τs'.map (Value.shiftLft 0))))
      (.fnPtr n (T_d.substConstraints (αs.map (·.map (LftVar.shift 0))) C)
        (fs.map (Value.substDecl T_d (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0))))
        (f₀.substDecl T_d (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0)))) := by
    intro hp
    have hpr : Variance.covariant ≤ p.reverse := Variance.reverse_le_reverse hp
    refine SharedSubtype.fnPtr_substDecl (fnPtrAvoid Γ T_d (.fnPtr n C fs f₀) αs αs' τs τs')
      hCLC hCne (Or.symm hlc.shift) (fun βs hn _ hL c hc ℓ ℓ' hsc hlc' => ?_)
      (fun βs hn _ hL k hk => ((hbody (hfsm k hk) (hfs k hk) βs hn hL _).of_le hpr).out_cov)
      (fun βs hn _ hL => ((hbody hf₀m hf₀ βs hn hL _).of_le hp).out_contra)
    obtain ⟨hβΓ, -, -, -, hβα, -⟩ := substDecl_fnPtr_fresh hL
    have hK := KMorph.extend_fresh hβΓ
      (LftVarConstraint.openBody (βs.map some)
        (T_d.substConstraints (αs.map (·.map (LftVar.shift 0))) C))
    obtain ⟨hw₁, hw₂⟩ := hC c hc ℓ ℓ' hsc hlc'
    exact ⟨LftComp.of_le hpr (hw₁.lftComp_open hα hK hβα),
      LftComp.of_le hp (hw₂.lftComp_open hα hK hβα)⟩
  cases p with
  | covariant => exact .covariant (hfwd Variance.le_refl)
  | contravariant => exact .contravariant (hbwd Variance.le_refl)
  | invariant => exact .invariant (hfwd Variance.le_invariant) (hbwd Variance.le_invariant)

/-- The function-pointer case of the regular half of variance soundness. -/
private theorem WfVariance.substDecl_fnPtrReg {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {n : Nat} {C : List LftVarConstraint}
    {fs : List Value} {f₀ : Value}
    (ih : ∀ {βs : List Lifetime} {g : Value}, g ∈ f₀ :: fs →
      SubstDeclBothStmt D Δ (g.openLft 0 (βs.map some)))
    (hfs : ∀ k (hk : k < fs.length), WfVariance D shared p.reverse T_d fs[k])
    (hf₀ : WfVariance D shared p T_d f₀)
    (hC : ∀ c ∈ C, ∀ ℓ ℓ', c.shorter = some ℓ → c.longer = some ℓ' →
      WfVarLft T_d ℓ p.reverse ∧ WfVarLft T_d ℓ' p)
    (hsh : shared = false) :
    SubstDeclStmt D Δ Γ T_d p (.fnPtr n C fs f₀) := by
  intro αs αs' τs τs' hs hα hτ hτsh hok hlc hw ha hne
  have hCLC := (Value.WellFormed.fnPtr_iff.mp hw).1.1
  have hCne : ∀ c ∈ C, c.shorter ≠ none ∧ c.longer ≠ none := by
    simp only [Value.noEmptyLifetime] at hne
    exact hne.1
  have hbody : ∀ {q : Variance} {g : Value}, g ∈ f₀ :: fs → WfVariance D shared q T_d g →
      ∀ βs : List Lifetime, βs.length = n →
      (∀ β ∈ βs, β ∉ fnPtrAvoid Γ T_d (.fnPtr n C fs f₀) αs αs' τs τs') →
      ∀ C' : List LftVarConstraint,
      SubtypeV D Δ (Γ.extend βs C') q
        ((g.substDecl T_d (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0))).openBody
          (βs.map some))
        ((g.substDecl T_d (αs'.map (·.map (LftVar.shift 0))) (τs'.map (Value.shiftLft 0))).openBody
          (βs.map some)) := by
    intro q g hg hgV βs hn hL C'
    obtain ⟨hβΓ, hβT, hβfs, hβf₀, hβα, hβτ⟩ := substDecl_fnPtr_fresh hL
    obtain ⟨hgLC, hgW, hgA, hgne⟩ := fnPtr_component hw ha hne hg
    have hβg : ∀ β ∈ βs, β ∉ g.allLifetimes := by
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hβf₀
      · exact hβfs g hg
    have hτg : VarSubHyp D Δ Γ T_d τs τs' g.tyvars := by
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hτ.mono Value.tyvars_fnPtr_out_sub
      · exact hτ.mono (Value.tyvars_fnPtr_in_sub hg)
    exact openBody_subtypeV (ih hg) hgV hsh hgLC hgW hgA hgne hs hα hτg hτsh hok hlc hn hβΓ
      hβT hβg hβα hβτ C'
  have hf₀m : f₀ ∈ f₀ :: fs := List.mem_cons.mpr (.inl rfl)
  have hfsm : ∀ k (hk : k < fs.length), fs[k] ∈ f₀ :: fs :=
    fun k hk => List.mem_cons_of_mem _ (List.getElem_mem hk)
  simp only [Value.substDecl]
  have hfwd : Variance.covariant ≤ p → Subtype D Δ Γ ∅
      (.fnPtr n (T_d.substConstraints (αs.map (·.map (LftVar.shift 0))) C)
        (fs.map (Value.substDecl T_d (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0))))
        (f₀.substDecl T_d (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0))))
      (.fnPtr n (T_d.substConstraints (αs'.map (·.map (LftVar.shift 0))) C)
        (fs.map (Value.substDecl T_d (αs'.map (·.map (LftVar.shift 0))) (τs'.map (Value.shiftLft 0))))
        (f₀.substDecl T_d (αs'.map (·.map (LftVar.shift 0))) (τs'.map (Value.shiftLft 0)))) := by
    intro hp
    have hpr : Variance.contravariant ≤ p.reverse := Variance.reverse_le_reverse hp
    refine Subtype.fnPtr_substDecl (fnPtrAvoid Γ T_d (.fnPtr n C fs f₀) αs αs' τs τs')
      hCLC hCne hlc.shift (fun βs hn _ hL c hc ℓ ℓ' hsc hlc' => ?_)
      (fun βs hn _ hL k hk => ((hbody (hfsm k hk) (hfs k hk) βs hn hL _).of_le hpr).out_contra)
      (fun βs hn _ hL => ((hbody hf₀m hf₀ βs hn hL _).of_le hp).out_cov)
    obtain ⟨hβΓ, -, -, -, hβα, -⟩ := substDecl_fnPtr_fresh hL
    have hK := KMorph.extend_fresh hβΓ
      (LftVarConstraint.openBody (βs.map some)
        (T_d.substConstraints (αs'.map (·.map (LftVar.shift 0))) C))
    obtain ⟨hw₁, hw₂⟩ := hC c hc ℓ ℓ' hsc hlc'
    exact ⟨LftComp.of_le hpr (hw₁.lftComp_open hα hK hβα),
      LftComp.of_le hp (hw₂.lftComp_open hα hK hβα)⟩
  have hbwd : Variance.contravariant ≤ p → Subtype D Δ Γ ∅
      (.fnPtr n (T_d.substConstraints (αs'.map (·.map (LftVar.shift 0))) C)
        (fs.map (Value.substDecl T_d (αs'.map (·.map (LftVar.shift 0))) (τs'.map (Value.shiftLft 0))))
        (f₀.substDecl T_d (αs'.map (·.map (LftVar.shift 0))) (τs'.map (Value.shiftLft 0))))
      (.fnPtr n (T_d.substConstraints (αs.map (·.map (LftVar.shift 0))) C)
        (fs.map (Value.substDecl T_d (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0))))
        (f₀.substDecl T_d (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0)))) := by
    intro hp
    have hpr : Variance.covariant ≤ p.reverse := Variance.reverse_le_reverse hp
    refine Subtype.fnPtr_substDecl (fnPtrAvoid Γ T_d (.fnPtr n C fs f₀) αs αs' τs τs')
      hCLC hCne (Or.symm hlc.shift) (fun βs hn _ hL c hc ℓ ℓ' hsc hlc' => ?_)
      (fun βs hn _ hL k hk => ((hbody (hfsm k hk) (hfs k hk) βs hn hL _).of_le hpr).out_cov)
      (fun βs hn _ hL => ((hbody hf₀m hf₀ βs hn hL _).of_le hp).out_contra)
    obtain ⟨hβΓ, -, -, -, hβα, -⟩ := substDecl_fnPtr_fresh hL
    have hK := KMorph.extend_fresh hβΓ
      (LftVarConstraint.openBody (βs.map some)
        (T_d.substConstraints (αs.map (·.map (LftVar.shift 0))) C))
    obtain ⟨hw₁, hw₂⟩ := hC c hc ℓ ℓ' hsc hlc'
    exact ⟨LftComp.of_le hpr (hw₁.lftComp_open hα hK hβα),
      LftComp.of_le hp (hw₂.lftComp_open hα hK hβα)⟩
  cases p with
  | covariant => exact .covariant (hfwd Variance.le_refl)
  | contravariant => exact .contravariant (hbwd Variance.le_refl)
  | invariant => exact .invariant (hfwd Variance.le_invariant) (hbwd Variance.le_invariant)

/-- Variance soundness, both halves at once, by induction on the number of
    nodes: the components of a function pointer are compared opened, at the
    extended declaration, and an opened component is not a subterm. -/
private theorem WfVariance.substDeclBoth_nodes {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (N : Nat) (τ : Value), τ.nodes < N → SubstDeclBothStmt D Δ τ := by
  intro N
  induction N with
  | zero => intro τ hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
  intro τ hN Γ T_d shared p h
  cases h with
  | @resLoan _ _ _ _ ℓ ℓ' τ_p τ_c τ_f heq hℓ hℓ' hp hc hf =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp := fun hs => IH τ_p (by omega) (Γ := Γ) (hp hs)
      have ihc := IH τ_c (by omega) (Γ := Γ) hc
      have ihf := IH τ_f (by omega) (Γ := Γ) hf
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hlc hw ha hne
        rw [Value.WellFormed.resLoan_iff] at hw
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.substDecl]
        exact SharedSubtypeV.resLoanV (hℓ.lftComp hw.2.2.2.2.2.1 hα)
          (hℓ'.lftComp hw.2.2.2.2.2.2 hα)
          (Value.compat_substDecl hok hw.2.2.1 ha.1)
          (ihc.1 hs hα hτsh hok hlc hw.2.2.2.1 ha.2.1 hne.2.2.2.1)
          (ihf.1 hs hα hτsh hok hlc hw.2.2.2.2.1 ha.2.2 hne.2.2.2.2)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hlc hw ha hne
        rw [Value.WellFormed.resLoan_iff] at hw
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.substDecl]
        exact SubtypeV.resLoanV (hℓ.lftComp hw.2.2.2.2.2.1 hα)
          (hℓ'.lftComp hw.2.2.2.2.2.2 hα)
          ((ihp hsh).2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inl hm))
            hτsh hok hlc hw.2.2.1 ha.1 hne.2.2.1)
          (ihc.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inr hm))
            hτsh hok hlc hw.2.2.2.1 ha.2.1 hne.2.2.2.1)
          (ihf.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm)
            hτsh hok hlc hw.2.2.2.2.1 ha.2.2 hne.2.2.2.2)
  | @resBorrow _ _ _ _ ℓ ℓ' τ_p τ_f heq hℓ hℓ' hp hf =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp := IH τ_p (by omega) (Γ := Γ) hp
      have ihf := IH τ_f (by omega) (Γ := Γ) hf
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hlc hw ha hne
        rw [Value.WellFormed.resBorrow_iff] at hw
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.substDecl]
        exact SharedSubtypeV.resBorrowV (hℓ.lftComp hw.2.2.2.1 hα)
          (hℓ'.lftComp hw.2.2.2.2 hα)
          (ihp.1 hs hα hτsh hok hlc hw.2.1 ha.1 hne.2.2.1)
          (ihf.1 hs hα hτsh hok hlc hw.2.2.1 ha.2 hne.2.2.2)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hlc hw ha hne
        rw [Value.WellFormed.resBorrow_iff] at hw
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.substDecl]
        exact SubtypeV.resBorrowV (hℓ.lftComp hw.2.2.2.1 hα)
          (hℓ'.lftComp hw.2.2.2.2 hα)
          (ihp.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hτsh hok hlc hw.2.1 ha.1
            hne.2.2.1)
          (ihf.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hτsh hok hlc hw.2.2.1 ha.2
            hne.2.2.2)
  | lit heq =>
      subst heq
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ _ _ _ _ _ _ _ _
        simp only [Value.substDecl]
        exact SharedSubtypeV.refl_self
      · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
        simp only [Value.substDecl]
        exact SubtypeV.refl_self
  | bot heq =>
      subst heq
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ _ _ _ hok _ hwfτ haτ _
        rw [Value.WellFormed.bot_iff] at hwfτ
        simp only [Value.substDecl]
        exact SharedSubtypeV.botV (Value.compat_substDecl hok hwfτ haτ)
      · intro _ _ _ _ _ _ _ _ _ hok _ hwfτ haτ _
        rw [Value.WellFormed.bot_iff] at hwfτ
        simp only [Value.substDecl]
        exact SubtypeV.botV (Value.compat_substDecl hok hwfτ haτ)
  | @var _ _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ _ _ hτsh _ _ _ _ _
        simp only [Value.substDecl]
        exact SharedSubtypeV.of_le hle (hτsh i hi)
      · intro _ _ _ _ _ _ _ hτ _ _ _ _ _ _
        simp only [Value.substDecl]
        exact SubtypeV.of_le hle (hτ i hi (by simp [Value.tyvars]))
  | @tuple _ _ _ _ vs heq hvs =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : ∀ i (hi : i < vs.length), _ := fun i hi =>
        IH vs[i] (by have := Values.nodes_getElem_le vs i hi; omega) (Γ := Γ) (hvs i hi)
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hlc hwfτ haτ hne
        rw [Value.WellFormed.tuple_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.substDecl]
        refine SharedSubtypeV.tupleV (by simp) ?_
        intro i hi
        have hi' : i < vs.length := by simpa using hi
        simp only [List.getElem_map]
        exact (ih i hi').1 hs hα hτsh
          hok hlc (hwfτ vs[i] (List.getElem_mem hi')) (haτ.get i hi')
          (hne _ (List.getElem_mem hi'))
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hlc hwfτ haτ hne
        rw [Value.WellFormed.tuple_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.substDecl]
        refine SubtypeV.tupleV (by simp) ?_
        intro i hi
        have hi' : i < vs.length := by simpa using hi
        simp only [List.getElem_map]
        exact (ih i hi').2 hsh hs hα
          (hτ.mono (Value.tyvars_tuple_sub (List.getElem_mem hi')))
          hτsh hok hlc (hwfτ vs[i] (List.getElem_mem hi')) (haτ.get i hi')
          (hne _ (List.getElem_mem hi'))
  | @fnPtr _ _ _ _ n C fs f₀ heq hfs hf₀ hC =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : ∀ {βs : List Lifetime} {g : Value}, g ∈ f₀ :: fs →
          SubstDeclBothStmt D Δ (g.openLft 0 (βs.map some)) := by
        intro βs g hg
        refine IH _ ?_
        rw [Value.nodes_openLft]
        rcases List.mem_cons.mp hg with rfl | hg
        · omega
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
          have := Values.nodes_getElem_le fs i hi
          omega
      exact ⟨WfVariance.substDecl_fnPtrShared ih hfs hf₀ hC,
        fun hsh => WfVariance.substDecl_fnPtrReg ih hfs hf₀ hC hsh⟩
  | @box _ _ _ _ v₀ heq hv₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH v₀ (by omega) (Γ := Γ) hv₀
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hlc hwfτ haτ hne
        simp only [Value.substDecl]
        rw [Value.WellFormed.box_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedSubtypeV.boxV (ih.1 hs hα hτsh hok hlc hwfτ haτ hne)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hlc hwfτ haτ hne
        simp only [Value.substDecl]
        rw [Value.WellFormed.box_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeV.boxV (ih.2 hsh hs hα (hτ.mono (by simp only [Value.tyvars]; rfl))
          hτsh hok hlc hwfτ haτ hne)
  | @mutBorrow _ _ _ _ ℓ τ_p τ_c heq hℓ hp hc =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp := IH τ_p (by omega) (Γ := Γ) hp
      have ihc := IH τ_c (by omega) (Γ := Γ) hc
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hlc hwfτ haτ hne
        simp only [Value.substDecl]
        rw [Value.WellFormed.mutBorrow_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedSubtypeV.mutBorrowV (hℓ.lftComp hwfτ.2.2.2 hα)
          (ihp.1 hs hα hτsh hok hlc hwfτ.2.1 haτ.1 hne.2.1)
          (ihc.1 hs hα hτsh hok hlc hwfτ.2.2.1 haτ.2 hne.2.2)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hlc hwfτ haτ hne
        simp only [Value.substDecl]
        rw [Value.WellFormed.mutBorrow_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeV.mutBorrowV (hℓ.lftComp hwfτ.2.2.2 hα)
          (ihp.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hτsh hok hlc hwfτ.2.1
            haτ.1 hne.2.1)
          (ihc.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hτsh hok hlc hwfτ.2.2.1
            haτ.2 hne.2.2)
  | @shrBorrow _ _ _ _ ℓ τ₀ heq hℓ h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH τ₀ (by omega) (Γ := Γ) h₀
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hlc hwfτ haτ hne
        simp only [Value.substDecl]
        rw [Value.WellFormed.shrBorrow_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedSubtypeV.shrBorrowV (hℓ.lftComp hwfτ.2 hα)
          (ih.1 hs hα hτsh hok hlc hwfτ.1 haτ hne.2)
      · intro _ _ _ _ _ hs hα _ hτsh hok hlc hwfτ haτ hne
        simp only [Value.substDecl]
        rw [Value.WellFormed.shrBorrow_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeV.shrBorrowV (hℓ.lftComp hwfτ.2 hα)
          (ih.1 hs hα hτsh hok hlc hwfτ.1 haτ hne.2)
  | @mutLoan _ _ _ _ ℓ τ₀ heq hℓ h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH τ₀ (by omega) (Γ := Γ) h₀
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hlc hwfτ haτ hne
        simp only [Value.substDecl]
        rw [Value.WellFormed.mutLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedSubtypeV.mutLoanV (hℓ.lftComp hwfτ.2 hα)
          (ih.1 hs hα hτsh hok hlc hwfτ.1 haτ hne.2)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hlc hwfτ haτ hne
        simp only [Value.substDecl]
        rw [Value.WellFormed.mutLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeV.mutLoanV (hℓ.lftComp hwfτ.2 hα)
          (ih.2 hsh hs hα (hτ.mono (by simp only [Value.tyvars]; rfl)) hτsh hok hlc hwfτ.1 haτ
            hne.2)
  | @shrLoanRegular _ _ _ ℓ τ₀ heq hℓ h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH τ₀ (by omega) (Γ := Γ) h₀
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hlc hwfτ haτ hne
        simp only [Value.substDecl]
        rw [Value.WellFormed.shrLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedSubtypeV.shrLoanV (ih.1 hs hα hτsh hok hlc hwfτ.1 haτ hne.2)
      · intro _ _ _ _ _ hs hα hτ hτsh hok hlc hwfτ haτ hne
        simp only [Value.substDecl]
        rw [Value.WellFormed.shrLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeV.shrLoanV (hℓ.lftComp hwfτ.2 hα)
          (ih.2 rfl hs hα (hτ.mono (by simp only [Value.tyvars]; rfl)) hτsh hok hlc hwfτ.1 haτ
            hne.2)
  | @shrLoanShared _ _ _ α τ₀ heq h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH τ₀ (by omega) (Γ := Γ) h₀
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hlc hwfτ haτ hne
        simp only [Value.substDecl]
        rw [Value.WellFormed.shrLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedSubtypeV.shrLoanV (ih.1 hs hα hτsh hok hlc hwfτ.1 haτ hne.2)
      · intro hsh
        exact absurd hsh (by simp)
  | @adt _ _ _ _ U U_d as ts heq hd _ hlftarg _ hts =>
      subst heq
      simp only [Value.nodes] at hN
      have ihf : ∀ j (hj : j < ts.length), _ := fun j hj =>
        IH ts[j] (by have := Values.nodes_getElem_le ts j hj; omega) (Γ := Γ) (hts j hj)
      refine ⟨?_, ?_⟩
      · intro αs αs' τs τs' hs hα hτsh hok hlc hwfτ haτ hne
        rw [Value.WellFormed.adt_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        simp only [Value.noEmptyLifetime] at hne
        obtain ⟨⟨U_d', hd', _, _⟩, hwfArgs, hαLC⟩ := hwfτ
        have heq := hd.unique hd'
        subst U_d'
        obtain ⟨U_d', hd', _, hArityArgs⟩ := haτ
        have heq := hd.unique hd'
        subst U_d'
        simp only [Value.substDecl]
        refine SharedSubtypeV.adt hd (by simp) ?_ (by simp) ?_
        · intro i hi
          simp only [List.length_map] at hi
          obtain ⟨ℓ, hasi, hvl⟩ := hlftarg i hi
          have hlcℓ : LftVar.LC [] (some ℓ) := hasi ▸ hαLC _ (List.getElem_mem hi)
          simp only [List.getElem_map, hasi]
          exact hvl.lftComp hlcℓ hα
        · intro j hj
          have hj' : j < ts.length := by simpa using hj
          simp only [List.getElem_map]
          exact (ihf j hj').1 hs hα hτsh hok hlc
            (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
            (hne.2 _ (List.getElem_mem hj'))
      · intro hsh αs αs' τs τs' hs hα hτ hτsh hok hlc hwfτ haτ hne
        rw [Value.WellFormed.adt_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        simp only [Value.noEmptyLifetime] at hne
        obtain ⟨⟨U_d', hd', _, _⟩, hwfArgs, hαLC⟩ := hwfτ
        have heq := hd.unique hd'
        subst U_d'
        obtain ⟨U_d', hd', _, hArityArgs⟩ := haτ
        have heq := hd.unique hd'
        subst U_d'
        simp only [Value.substDecl]
        refine SubtypeV.adt hd (by simp) ?_ (by simp) ?_
        · intro i hi
          simp only [List.length_map] at hi
          obtain ⟨ℓ, hasi, hvl⟩ := hlftarg i hi
          have hlcℓ : LftVar.LC [] (some ℓ) := hasi ▸ hαLC _ (List.getElem_mem hi)
          simp only [List.getElem_map, hasi]
          exact hvl.lftComp hlcℓ hα
        · intro j hj
          have hj' : j < ts.length := by simpa using hj
          simp only [List.getElem_map]
          exact (ihf j hj').2 hsh hs hα
            (hτ.mono (Value.tyvars_adt_sub (List.getElem_mem hj'))) hτsh hok hlc
            (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
            (hne.2 _ (List.getElem_mem hj'))
  | @cons _ _ _ _ _ _ _ υs heq hυs =>
      subst heq
      simp only [Value.nodes] at hN
      have ihf : ∀ k (hk : k < υs.length), _ := fun k hk =>
        IH υs[k] (by have := Values.nodes_getElem_le υs k hk; omega) (Γ := Γ) (hυs k hk)
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hlc hwfτ haτ hne
        rw [Value.WellFormed.cons_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        simp only [Value.noEmptyLifetime] at hne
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
          exact (ihf k hk').1 hs hα hτsh hok hlc
            (hwfτ.2.2 _ (List.getElem_mem hk')) (hArityFields.get k hk')
            (hne.2 _ (List.getElem_mem hk'))
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hlc hwfτ haτ hne
        rw [Value.WellFormed.cons_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        simp only [Value.noEmptyLifetime] at hne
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
            (hτ.mono (Value.tyvars_cons_sub (List.getElem_mem hk'))) hτsh hok hlc
            (hwfτ.2.2 _ (List.getElem_mem hk')) (hArityFields.get k hk')
            (hne.2 _ (List.getElem_mem hk'))

/-- Variance soundness, both halves at once: the regular half needs the shared
    half below a shared borrow. -/
theorem WfVariance.substDeclBoth {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {τ : Value}
    (h : WfVariance D shared p T_d τ) :
    SubstDeclSharedStmt D Δ Γ T_d p τ ∧
      (shared = false → SubstDeclStmt D Δ Γ T_d p τ) :=
  WfVariance.substDeclBoth_nodes (τ.nodes + 1) τ (Nat.lt_succ_self _) h

/-- Variance soundness for shared subtyping. -/
theorem WfVariance.substDeclShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {τ : Value}
    (h : WfVariance D shared p T_d τ) : SubstDeclSharedStmt D Δ Γ T_d p τ :=
  h.substDeclBoth.1

/-- Variance soundness for subtyping. -/
theorem WfVariance.substDecl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {τ : Value}
    (h : WfVariance D shared p T_d τ) :
    ∀ {αs αs' : List (Option LftVar)} {τs τs' : List Value},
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
      SubstArgsLC αs αs' →
      τ.WellFormed D T_d.boundTyVarCtx →
      τ.ArityOk D →
      τ.noEmptyLifetime →
      SubtypeV D Δ Γ p (τ.substDecl T_d αs τs) (τ.substDecl T_d αs' τs') := by
  intro _ _ _ _ hs hα hτ hτsh hsh hok hlc hw ha hne
  exact h.substDeclBoth.2 hsh hs hα (fun j hj _ => hτ j hj) hτsh hok hlc hw ha hne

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
    {αs : List (Option LftVar)} {l : Nat} (hl : l < T_d.lifetimes.length) :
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
    {αs αs' : List (Option LftVar)} (hlen : αs.length = αs'.length)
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
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (h : Subtype D Δ Γ Α (.adt T αs τs) (.adt T αs' τs'))
    (hw : (Value.adt T αs τs).WellFormed D Δ) :
    ∃ _ : αs.length = αs'.length, ∃ _ : τs.length = τs'.length,
      ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j] := by
  obtain ⟨-, hlenα, hlenτ⟩ := h.adt_arity
  have hw' := (h.wellFormedRec_iff hD).mp hw.toRec
  have hshape := h.toShape
  simp only [Value.shape, Shape.adt.injEq, true_and] at hshape
  refine ⟨hlenα, hlenτ, fun j hj => ?_⟩
  exact Compat.ofShapeRec
    ((Value.WellFormedRec.adt_iff.mp hw.toRec).2 _ (List.getElem_mem hj))
    ((Value.WellFormedRec.adt_iff.mp hw').2 _ (List.getElem_mem (by omega)))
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

theorem TypeDecl.fieldTypes_sharedSubtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hcons : T_d.Consistent) (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D)
    {n : Nat} {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs') (hlc : SubstArgsLC αs αs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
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
    TypeDecl.tyArg_bridgeShared hcons.2.2.2.2.1 hlenτ hτ
  exact (hwf.substDeclShared hok.shape
    (TypeDecl.lftArg_bridge hcons.2.2.2.1 hlenα hα) hsh hok hlc hwff
    (Value.WellFormed.arityOk hwff)
    (hcons.2.1 _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk))).out_cov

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
