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

  At a function pointer the components are compared after `replace_dead(Γ, γ, ·)`, i.e.
  instantiated at the replaced arguments in `Γ.freshBelow γ`
  (`WfVariance.substDeclBoth_fnPtr`, mirror of the deep `WfVariance.substDeclBothD_fnPtr`);
  the hypotheses on the type arguments move there at the `callable` type variables of the
  pointer (`ReplClosed`): for the core hypotheses by `SharedSubtypeV.replaceDead` /
  `SubtypeV.replaceDead`, which need the instance `CoreRD` (proved downstream, in
  `DeepTF/CoreReplaceDead.lean`); for equal argument lists trivially
  (`ReplClosed.eq`). Hence the shared
  hypothesis, like the regular one, is only on the type variables outside the layout
  annotations (`VarSharedHyp … τ.tyvars`).
-/
module

public import BorrowCheck.BC.DeclWellFormed
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.TyVars
public import BorrowCheck.BC.Proofs.SubtypeToShared
public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.VarianceFnPtr
public import BorrowCheck.BC.Proofs.CallableShapeSubst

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
      SubtypeV D Δ Γ (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), U_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ τs'[j].Callable D Δ)
    (w : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ)
    (w' : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ) :
    SubtypeV D Δ Γ p (.adt U (αs.map LftVar.ofOpt) τs) (.adt U (αs'.map LftVar.ofOpt) τs') := by
  have hcall' := Value.Callable.adtArgs_symm hlenτ hcall
  cases p
  · exact .covariant (.adt rfl rfl hd hlenα hα hlenτ hτ (fun j hj => w' j hj) hcall)
  · refine .contravariant (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_
      (fun j hj => w j hj) hcall')
    · intro i hi
      exact LftComp.of_reverse (hα i (by omega))
    · intro j hj
      exact SubtypeV.of_reverse (hτ j (by omega))
  · refine .invariant (.adt rfl rfl hd hlenα ?_ hlenτ ?_ (fun j hj => w' j hj) hcall)
      (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_ (fun j hj => w j hj) hcall')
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
      SharedSubtypeV D Δ Γ (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), U_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ τs'[j].Callable D Δ)
    (w : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ)
    (w' : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ) :
    SharedSubtypeV D Δ Γ p (.adt U (αs.map LftVar.ofOpt) τs) (.adt U (αs'.map LftVar.ofOpt) τs') := by
  have hcall' := Value.Callable.adtArgs_symm hlenτ hcall
  cases p
  · exact .covariant (.adt rfl rfl hd hlenα hα hlenτ hτ (fun j hj => w' j hj) hcall)
  · refine .contravariant (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_
      (fun j hj => w j hj) hcall')
    · intro i hi
      exact LftComp.of_reverse (hα i (by omega))
    · intro j hj
      exact SharedSubtypeV.of_reverse (hτ j (by omega))
  · refine .invariant (.adt rfl rfl hd hlenα ?_ hlenτ ?_ (fun j hj => w' j hj) hcall)
      (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_ (fun j hj => w j hj) hcall')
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
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (hlft : LftComp Γ p α β)
    (hp : SubtypeV D Δ Γ p.reverse τ_p τ'_p)
    (hc : SubtypeV D Δ Γ p τ_c τ'_c)
    (wp : τ_p.WellFormed D Δ) (wp' : τ'_p.WellFormed D Δ) :
    SubtypeV D Δ Γ p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p
  · exact .covariant (.mutBorrow rfl rfl hlft hp.out_contra wp' hc.out_cov.of_empty_alpha)
  · exact .contravariant (.mutBorrow rfl rfl hlft hp.out_cov wp hc.out_contra.of_empty_alpha)
  · exact .invariant
      (.mutBorrow rfl rfl hlft.2 hp.out_inv.2 wp' hc.out_inv.1.of_empty_alpha)
      (.mutBorrow rfl rfl hlft.1 hp.out_inv.1 wp hc.out_inv.2.of_empty_alpha)

private theorem SharedSubtypeV.mutBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (hlft : LftComp Γ p α β)
    (hp : SharedSubtypeV D Δ Γ p.reverse τ_p τ'_p)
    (hc : SharedSubtypeV D Δ Γ p τ_c τ'_c)
    (wp : τ_p.WellFormed D Δ) (wp' : τ'_p.WellFormed D Δ) :
    SharedSubtypeV D Δ Γ p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p
  · exact .covariant (.mutBorrow rfl rfl hlft hp.out_contra wp' hc.out_cov.of_empty_alpha)
  · exact .contravariant (.mutBorrow rfl rfl hlft hp.out_cov wp hc.out_contra.of_empty_alpha)
  · exact .invariant
      (.mutBorrow rfl rfl hlft.2 hp.out_inv.2 wp' hc.out_inv.1.of_empty_alpha)
      (.mutBorrow rfl rfl hlft.1 hp.out_inv.1 wp hc.out_inv.2.of_empty_alpha)

private theorem SubtypeV.resLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
    (hα : LftComp Γ p α α') (hβ : LftComp Γ p.reverse β β')
    (hp : SubtypeV D Δ Γ p.reverse τ_p τ'_p)
    (hc : SubtypeV D Δ Γ p τ_c τ'_c) (hf : SubtypeV D Δ Γ p τ_f τ'_f)
    (wp : τ_p.WellFormed D Δ) (wp' : τ'_p.WellFormed D Δ) :
    SubtypeV D Δ Γ p (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ'_p τ'_c β' τ'_f) := by
  cases p with
  | covariant =>
      exact .covariant
        (.resLoan rfl rfl hα hβ hp.out_contra wp' hc.out_cov.of_empty_alpha hf.out_cov)
  | contravariant =>
      exact .contravariant
        (.resLoan rfl rfl hα hβ hp.out_cov wp hc.out_contra.of_empty_alpha hf.out_contra)
  | invariant =>
      exact .invariant
        (.resLoan rfl rfl hα.2 hβ.1 hp.out_inv.2 wp' hc.out_inv.1.of_empty_alpha hf.out_inv.1)
        (.resLoan rfl rfl hα.1 hβ.2 hp.out_inv.1 wp hc.out_inv.2.of_empty_alpha hf.out_inv.2)

private theorem SharedSubtypeV.resLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
    (hα : LftComp Γ p α α') (hβ : LftComp Γ p.reverse β β')
    (hp : Compat D τ_p τ'_p)
    (hc : SharedSubtypeV D Δ Γ p τ_c τ'_c) (hf : SharedSubtypeV D Δ Γ p τ_f τ'_f)
    (wp : τ_p.WellFormed D Δ) (wp' : τ'_p.WellFormed D Δ) :
    SharedSubtypeV D Δ Γ p (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ'_p τ'_c β' τ'_f) := by
  cases p with
  | covariant => exact .covariant (.sharedResLoan rfl rfl rfl hα hβ hp wp'
      hc.out_cov.of_empty_alpha hf.out_cov)
  | contravariant =>
      exact .contravariant (.sharedResLoan rfl rfl rfl hα hβ hp.symm wp
          hc.out_contra.of_empty_alpha hf.out_contra)
  | invariant =>
      exact .invariant
        (.sharedResLoan rfl rfl rfl hα.2 hβ.1 hp wp' hc.out_inv.1.of_empty_alpha hf.out_inv.1)
        (.sharedResLoan rfl rfl rfl hα.1 hβ.2 hp.symm wp hc.out_inv.2.of_empty_alpha hf.out_inv.2)

private theorem SubtypeV.resBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value}
    (hα : LftComp Γ p.reverse α α') (hβ : LftComp Γ p β β')
    (hp : SubtypeV D Δ Γ p τ_p τ'_p) (hf : SubtypeV D Δ Γ p.reverse τ_f τ'_f)
    (wf : τ_f.WellFormed D Δ) (wf' : τ'_f.WellFormed D Δ) :
    SubtypeV D Δ Γ p (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f) := by
  cases p with
  | covariant =>
      exact .covariant (.resBorrow rfl rfl hα hβ hp.out_cov.of_empty_alpha hf.out_contra wf')
  | contravariant =>
      exact .contravariant (.resBorrow rfl rfl hα hβ hp.out_contra.of_empty_alpha hf.out_cov wf)
  | invariant =>
      exact .invariant
        (.resBorrow rfl rfl hα.1 hβ.2 hp.out_inv.1.of_empty_alpha hf.out_inv.2 wf')
        (.resBorrow rfl rfl hα.2 hβ.1 hp.out_inv.2.of_empty_alpha hf.out_inv.1 wf)

private theorem SharedSubtypeV.resBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value}
    (hα : LftComp Γ p.reverse α α') (hβ : LftComp Γ p β β')
    (hp : SharedSubtypeV D Δ Γ p τ_p τ'_p) (hf : SharedSubtypeV D Δ Γ p.reverse τ_f τ'_f)
    (wf : τ_f.WellFormed D Δ) (wf' : τ'_f.WellFormed D Δ) :
    SharedSubtypeV D Δ Γ p (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f) := by
  cases p with
  | covariant => exact .covariant (.resBorrow rfl rfl hα hβ hp.out_cov.of_empty_alpha
      hf.out_contra wf')
  | contravariant => exact .contravariant (.resBorrow rfl rfl hα hβ hp.out_contra.of_empty_alpha
      hf.out_cov wf)
  | invariant =>
      exact .invariant (.resBorrow rfl rfl hα.1 hβ.2 hp.out_inv.1.of_empty_alpha hf.out_inv.2 wf')
        (.resBorrow rfl rfl hα.2 hβ.1 hp.out_inv.2.of_empty_alpha hf.out_inv.1 wf)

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

/-- In shared mode the lifetimes of the two shared loans are unconstrained
    (`SubtypeM.shrLoan_shared`), so no variance premise is needed. -/
private theorem SharedSubtypeV.shrLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α β : Option Lifetime} {τ τ' : Value}
    (h : SharedSubtypeV D Δ Γ p τ τ') :
    SharedSubtypeV D Δ Γ p (.shrLoan α τ) (.shrLoan β τ') := by
  cases p
  · exact .covariant (SubtypeM.shrLoan_shared h.out_cov)
  · exact .contravariant (SubtypeM.shrLoan_shared h.out_contra)
  · exact .invariant (SubtypeM.shrLoan_shared h.out_inv.1)
      (SubtypeM.shrLoan_shared h.out_inv.2)

private theorem SubtypeV.consV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {n : Nat}
    {τs τs' υs υs' : List Value}
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), SubtypeV D Δ Γ p υs[k] υs'[k])
    (w : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ)
    (w' : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ) :
    SubtypeV D Δ Γ p (.cons U n τs υs) (.cons U n τs' υs') := by
  cases p with
  | covariant =>
      exact .covariant (.cons rfl rfl hlenτ hτ w' hlen fun k hk => (h k hk).out_cov)
  | contravariant =>
      exact .contravariant (.cons rfl rfl hlenτ.symm
        (fun j hj => (hτ j (by omega)).symm) w hlen.symm
        fun k hk => (h k (by omega)).out_contra)
  | invariant =>
      exact .invariant
        (.cons rfl rfl hlenτ hτ w' hlen fun k hk => (h k hk).out_inv.1)
        (.cons rfl rfl hlenτ.symm (fun j hj => (hτ j (by omega)).symm) w
          hlen.symm fun k hk => (h k (by omega)).out_inv.2)

private theorem SharedSubtypeV.consV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {n : Nat}
    {τs τs' υs υs' : List Value}
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), SharedSubtypeV D Δ Γ p υs[k] υs'[k])
    (w : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ)
    (w' : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ) :
    SharedSubtypeV D Δ Γ p (.cons U n τs υs) (.cons U n τs' υs') := by
  cases p with
  | covariant =>
      exact .covariant (.cons rfl rfl hlenτ hτ w' hlen fun k hk => (h k hk).out_cov)
  | contravariant =>
      exact .contravariant (.cons rfl rfl hlenτ.symm
        (fun j hj => (hτ j (by omega)).symm) w hlen.symm
        fun k hk => (h k (by omega)).out_contra)
  | invariant =>
      exact .invariant
        (.cons rfl rfl hlenτ hτ w' hlen fun k hk => (h k hk).out_inv.1)
        (.cons rfl rfl hlenτ.symm (fun j hj => (hτ j (by omega)).symm) w
          hlen.symm fun k hk => (h k (by omega)).out_inv.2)

theorem SubtypeV.botV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (hc : Compat D a b) (wa : a.WellFormed D Δ) (wb : b.WellFormed D Δ) :
    SubtypeV D Δ Γ p (.bot a) (.bot b) :=
  SubtypeV.of_both
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl hc)) wb)
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl (Compat.symm hc))) wa)

private theorem SharedSubtypeV.botV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (hc : Compat D a b) (wa : a.WellFormed D Δ) (wb : b.WellFormed D Δ) :
    SharedSubtypeV D Δ Γ p (.bot a) (.bot b) :=
  SharedSubtypeV.of_both
    (.sharedBot rfl rfl rfl (Compat.bot rfl hc) wb)
    (.sharedBot rfl rfl rfl (Compat.bot rfl (Compat.symm hc)) wa)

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

The lifetime arguments are optional *free* lifetimes, as the lifetime
metavariables of the rules (`doc/BC/01-grammar.typ`, ⚠ Convention). -/

/-- The binder-indexed shared-subtyping hypothesis on the type arguments of the type
    variables in `X` (those outside the layout annotations: a variable occurring only in an
    annotation may be instantiated by a type with loans, which `replace_dead` does not
    transport). -/
def VarSharedHyp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (τs τs' : List Value) (X : Finset String) : Prop :=
  ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ X →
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

theorem VarSharedHyp.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Value} {X Y : Finset String} (h : VarSharedHyp D Δ Γ T_d τs τs' X)
    (hXY : Y ⊆ X) : VarSharedHyp D Δ Γ T_d τs τs' Y :=
  fun j hj hm => h j hj (hXY hm)

theorem VarSubHyp.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Value} {X Y : Finset String} (h : VarSubHyp D Δ Γ T_d τs τs' X)
    (hXY : Y ⊆ X) : VarSubHyp D Δ Γ T_d τs τs' Y :=
  fun j hj hm => h j hj (hXY hm)

/-- An invariant `P` of the argument lists along which the hypotheses on the type arguments
    are transported by `replace_dead(Γ, γ, ·)`, as the function-pointer case of variance
    soundness needs: the core subtyping hypotheses (`P` trivial) through the core transport
    `SubtypeV.replaceDead` (`ReplClosed.core`), and equal argument lists trivially
    (`ReplClosed.eq`). -/
def ReplClosed (D : DeclCtx) (Δ : TyVarCtx) (P : List Value → List Value → Prop) : Prop :=
  ∀ {Γ : LftCtx} {T_d : TypeDecl} {τs τs' : List Value} {X : Finset String} {γ : Lifetime},
    P τs τs' → (∀ a ∈ X, TyVarCallable T_d.tyVarCtx a) → SubstWfOkC D T_d Δ τs τs' →
    γ ∉ Γ.lifetimes → (∀ v ∈ τs, γ ∉ v.allLifetimes) → (∀ v ∈ τs', γ ∉ v.allLifetimes) →
    ∀ ηs : List Lifetime,
      P (τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
        (τs'.map (Value.mapOptLifetimes (Γ.substDead γ))) ∧
      (VarSharedHyp D Δ Γ T_d τs τs' X →
        VarSharedHyp D Δ (Γ.freshBelow γ) (T_d.extendLfts ηs)
          (τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
          (τs'.map (Value.mapOptLifetimes (Γ.substDead γ))) X) ∧
      (VarSubHyp D Δ Γ T_d τs τs' X →
        VarSubHyp D Δ (Γ.freshBelow γ) (T_d.extendLfts ηs)
          (τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
          (τs'.map (Value.mapOptLifetimes (Γ.substDead γ))) X)

/-- `SubstDeclSharedStmt` for argument lists satisfying `P`. -/
def SubstDeclSharedStmtP (D : DeclCtx) (Δ : TyVarCtx) (P : List Value → List Value → Prop)
    (Γ : LftCtx) (T_d : TypeDecl) (p : Variance) (τ : Value) : Prop :=
  ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
    P τs τs' →
    τs.map Value.shape = τs'.map Value.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    VarSharedHyp D Δ Γ T_d τs τs' τ.tyvars →
    SubstWfOkC D T_d Δ τs τs' →
    τ.WellFormed D T_d.tyVarCtx →
    τ.ArityOk D →
    τ.noEmptyLifetime →
    SharedSubtypeV D Δ Γ p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs')

/-- `SubstDeclStmt` for argument lists satisfying `P`. -/
def SubstDeclStmtP (D : DeclCtx) (Δ : TyVarCtx) (P : List Value → List Value → Prop)
    (Γ : LftCtx) (T_d : TypeDecl) (p : Variance) (τ : Value) : Prop :=
  ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
    P τs τs' →
    τs.map Value.shape = τs'.map Value.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    VarSubHyp D Δ Γ T_d τs τs' τ.tyvars →
    VarSharedHyp D Δ Γ T_d τs τs' τ.tyvars →
    SubstWfOkC D T_d Δ τs τs' →
    τ.WellFormed D T_d.tyVarCtx →
    τ.ArityOk D →
    τ.noEmptyLifetime →
    SubtypeV D Δ Γ p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs')

/-- `SubstDeclBothStmt` for argument lists satisfying `P`. -/
def SubstDeclBothStmtP (D : DeclCtx) (Δ : TyVarCtx) (P : List Value → List Value → Prop)
    (τ : Value) : Prop :=
  ∀ {Γ : LftCtx} {T_d : TypeDecl} {shared : Bool} {p : Variance},
    WfVariance D shared p T_d τ → τ.OutermostCS D T_d.tyVarCtx →
    SubstDeclSharedStmtP D Δ P Γ T_d p τ ∧ (shared = false → SubstDeclStmtP D Δ P Γ T_d p τ)

/-- The shared half of variance soundness: instantiating `τ` with type
    arguments related by shared subtyping is monotone. -/
def SubstDeclSharedStmt (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (p : Variance) (τ : Value) : Prop :=
  ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
    τs.map Value.shape = τs'.map Value.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    VarSharedHyp D Δ Γ T_d τs τs' τ.tyvars →
    SubstWfOkC D T_d Δ τs τs' →
    τ.WellFormed D T_d.tyVarCtx →
    τ.ArityOk D →
    τ.noEmptyLifetime →
    SharedSubtypeV D Δ Γ p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs')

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
    VarSharedHyp D Δ Γ T_d τs τs' τ.tyvars →
    SubstWfOkC D T_d Δ τs τs' →
    τ.WellFormed D T_d.tyVarCtx →
    τ.ArityOk D →
    τ.noEmptyLifetime →
    SubtypeV D Δ Γ p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs')

/-- Both halves of variance soundness at `τ`, for every declaration, context,
    flag and polarity. -/
def SubstDeclBothStmt (D : DeclCtx) (Δ : TyVarCtx) (τ : Value) : Prop :=
  ∀ {Γ : LftCtx} {T_d : TypeDecl} {shared : Bool} {p : Variance},
    WfVariance D shared p T_d τ → τ.OutermostCS D T_d.tyVarCtx →
    SubstDeclSharedStmt D Δ Γ T_d p τ ∧ (shared = false → SubstDeclStmt D Δ Γ T_d p τ)


/-- A lifetime of a declared type at a position of polarity `q` is compared at
    `q` by the instantiations of the header: it is empty, not a binder of `T_d`
    (both instantiations send it to `∅`), or a binder whose declared variance
    accommodates `q`. -/
theorem WfVarLft.lftComp {Γ : LftCtx} {T_d : TypeDecl} {α : Option Lifetime}
    {q : Variance} {αs αs' : List (Option Lifetime)} (h : WfVarLft T_d α q)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) :
    LftComp Γ q (α.bind (T_d.lftArg αs)) (α.bind (T_d.lftArg αs')) := by
  rcases α with _ | a
  · exact LftComp.refl_self
  · simp only [WfVarLft] at h
    rcases h with ha | ⟨i, hi, hname, hle⟩
    · have hnone : ∀ (ls : List (Option Lifetime)), T_d.lftArg ls a = none := by
        intro ls
        simp only [TypeDecl.lftArg]
        have : T_d.lifetimes.findIdx? (fun b => b.name = a) = none := by
          rw [List.findIdx?_eq_none_iff]
          intro x hx
          rw [decide_eq_false_iff_not]
          intro hxa
          apply ha
          simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
          exact ⟨x, hx, hxa⟩
        rw [this]
      simp only [Option.bind_some, hnone]
      exact LftComp.refl_self
    · subst hname
      exact LftComp.of_le hle (hα i hi)

/-- Shared subtyping between `callable`, well-formed types is regular subtyping, at any
    index. -/
def SharedRegCStmt (D : DeclCtx) : Prop :=
  D.WellFormed → ∀ {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}, SharedSubtype D Δ Γ a b →
    a.Callable D Δ → b.Callable D Δ → a.WellFormed D Δ → b.WellFormed D Δ →
    ∀ Α : LftSet, Subtype D Δ Γ Α a b

/-- The core transport along `replace_dead(Γ, γ, ·)` of shared and regular subtyping
    between `callable`, well-formed types (R4), for a well-formed declaration context. -/
def CoreRDStmt (D : DeclCtx) : Prop :=
  D.WellFormed →
    (∀ {Δ : TyVarCtx} {Γ : LftCtx} {q : Variance} {a b : Value} {γ : Lifetime},
      SharedSubtypeV D Δ Γ q a b → γ ∉ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes →
      a.Callable D Δ → b.Callable D Δ → a.WellFormed D Δ → b.WellFormed D Δ →
      SharedSubtypeV D Δ (Γ.freshBelow γ) q (a.mapOptLifetimes (Γ.substDead γ))
        (b.mapOptLifetimes (Γ.substDead γ))) ∧
    (∀ {Δ : TyVarCtx} {Γ : LftCtx} {q : Variance} {a b : Value} {γ : Lifetime},
      SubtypeV D Δ Γ q a b → γ ∉ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes →
      a.Callable D Δ → b.Callable D Δ → a.WellFormed D Δ → b.WellFormed D Δ →
      SubtypeV D Δ (Γ.freshBelow γ) q (a.mapOptLifetimes (Γ.substDead γ))
        (b.mapOptLifetimes (Γ.substDead γ)))

/-- `CoreRDStmt` and `SharedRegCStmt`, as an instance. They hold for every declaration context
    (`CoreRDStmt.holds`, `SharedRegCStmt.holds`, `DeepTF/CoreReplaceDead.lean`), but their
    proofs go through the
    completeness of the deep trans-free shared subtyping, which is downstream of this
    module: a core derivation between `callable` types may pass, by `Subtype-Trans`,
    through types that are not `callable` (with dead loans, which `replace_dead` makes
    live), so it is first made trans-free. The declarations that depend on it here carry
    the instance argument; it is resolved by the global instance
    (`DeepTF/CoreReplaceDead.lean`) wherever they are used downstream. -/
class CoreRD (D : DeclCtx) : Prop where
  holds : CoreRDStmt D
  /-- Shared subtyping between `callable`, well-formed types is regular subtyping
      (`SharedRegCStmt`; used by `Subtype.substDeclCS`). -/
  sharedReg : SharedRegCStmt D

/-- **Core shared subtyping along `replace_dead`** (R4): a derivation between `callable`,
    well-formed types at `Γ` gives one between their images under `replace_dead(Γ, γ, ·)` in
    `Γ.freshBelow γ`, for `γ` fresh. -/
theorem SharedSubtypeV.replaceDead {D : DeclCtx} [CoreRD D] {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {q : Variance} {a b : Value} {γ : Lifetime} (h : SharedSubtypeV D Δ Γ q a b)
    (hγ : γ ∉ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes) (hca : a.Callable D Δ)
    (hcb : b.Callable D Δ) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ) :
    SharedSubtypeV D Δ (Γ.freshBelow γ) q (a.mapOptLifetimes (Γ.substDead γ))
      (b.mapOptLifetimes (Γ.substDead γ)) :=
  (CoreRD.holds hD).1 h hγ hca hcb hwa hwb

/-- `SharedSubtypeV.replaceDead`, for regular subtyping. -/
theorem SubtypeV.replaceDead {D : DeclCtx} [CoreRD D] {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {q : Variance} {a b : Value} {γ : Lifetime} (h : SubtypeV D Δ Γ q a b)
    (hγ : γ ∉ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes) (hca : a.Callable D Δ)
    (hcb : b.Callable D Δ) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ) :
    SubtypeV D Δ (Γ.freshBelow γ) q (a.mapOptLifetimes (Γ.substDead γ))
      (b.mapOptLifetimes (Γ.substDead γ)) :=
  (CoreRD.holds hD).2 h hγ hca hcb hwa hwb

/-- The shared hypothesis on the arguments at `Callable` type variables, along
    `replace_dead(Γ, γ, ·)` (`SharedSubtypeV.replaceDead`). -/
theorem VarSharedHyp.replaceDead {D : DeclCtx} [CoreRD D] {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Value} {X : Finset String} (h : VarSharedHyp D Δ Γ T_d τs τs' X)
    (hX : ∀ a ∈ X, TyVarCallable T_d.tyVarCtx a) (hok : SubstWfOkC D T_d Δ τs τs')
    {γ : Lifetime} (hγ : γ ∉ Γ.lifetimes) (hγs : ∀ v ∈ τs, γ ∉ v.allLifetimes)
    (hγs' : ∀ v ∈ τs', γ ∉ v.allLifetimes) (ηs : List Lifetime) :
    VarSharedHyp D Δ (Γ.freshBelow γ) (T_d.extendLfts ηs)
      (τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
      (τs'.map (Value.mapOptLifetimes (Γ.substDead γ))) X := by
  intro j hj hm
  have hj' : j < T_d.typeVars.length := hj
  show SharedSubtypeV D Δ (Γ.freshBelow γ) (T_d.typeVars[j]).variance
    ((T_d.tyArg (τs.map (Value.mapOptLifetimes (Γ.substDead γ))) (T_d.typeVars[j]).name).getD
      (.var (T_d.typeVars[j]).name))
    ((T_d.tyArg (τs'.map (Value.mapOptLifetimes (Γ.substDead γ))) (T_d.typeVars[j]).name).getD
      (.var (T_d.typeVars[j]).name))
  rw [TypeDecl.tyArg_map_ext, TypeDecl.tyArg_map_ext, Option.getD_map_mapOpt,
    Option.getD_map_mapOpt]
  obtain ⟨v, hv⟩ := TypeDecl.tyArg_isSome_of_lt hj' hok.len
  obtain ⟨v', hv'⟩ := TypeDecl.tyArg_isSome_of_lt hj' hok.len'
  have hm' : (T_d.typeVars[j]'hj').name ∈ X := hm
  have hc := hok.callable _ (hX _ hm')
  have hc' := hok.callable' _ (hX _ hm')
  have h₀ := h j hj' hm'
  rw [hv, Option.getD_some] at hc h₀ ⊢
  rw [hv', Option.getD_some] at hc' h₀ ⊢
  exact SharedSubtypeV.replaceDead hok.decls h₀
    (fresh_join hγ (hγs v (TypeDecl.tyArg_some_mem hv)) (hγs' v' (TypeDecl.tyArg_some_mem hv')))
    hc hc' (hok.argsWF v (TypeDecl.tyArg_some_mem hv)) (hok.argsWF' v' (TypeDecl.tyArg_some_mem hv'))

/-- `VarSharedHyp.replaceDead`, for regular subtyping. -/
theorem VarSubHyp.replaceDead {D : DeclCtx} [CoreRD D] {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Value} {X : Finset String} (h : VarSubHyp D Δ Γ T_d τs τs' X)
    (hX : ∀ a ∈ X, TyVarCallable T_d.tyVarCtx a) (hok : SubstWfOkC D T_d Δ τs τs')
    {γ : Lifetime} (hγ : γ ∉ Γ.lifetimes) (hγs : ∀ v ∈ τs, γ ∉ v.allLifetimes)
    (hγs' : ∀ v ∈ τs', γ ∉ v.allLifetimes) (ηs : List Lifetime) :
    VarSubHyp D Δ (Γ.freshBelow γ) (T_d.extendLfts ηs)
      (τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
      (τs'.map (Value.mapOptLifetimes (Γ.substDead γ))) X := by
  intro j hj hm
  have hj' : j < T_d.typeVars.length := hj
  show SubtypeV D Δ (Γ.freshBelow γ) (T_d.typeVars[j]).variance
    ((T_d.tyArg (τs.map (Value.mapOptLifetimes (Γ.substDead γ))) (T_d.typeVars[j]).name).getD
      (.var (T_d.typeVars[j]).name))
    ((T_d.tyArg (τs'.map (Value.mapOptLifetimes (Γ.substDead γ))) (T_d.typeVars[j]).name).getD
      (.var (T_d.typeVars[j]).name))
  rw [TypeDecl.tyArg_map_ext, TypeDecl.tyArg_map_ext, Option.getD_map_mapOpt,
    Option.getD_map_mapOpt]
  obtain ⟨v, hv⟩ := TypeDecl.tyArg_isSome_of_lt hj' hok.len
  obtain ⟨v', hv'⟩ := TypeDecl.tyArg_isSome_of_lt hj' hok.len'
  have hm' : (T_d.typeVars[j]'hj').name ∈ X := hm
  have hc := hok.callable _ (hX _ hm')
  have hc' := hok.callable' _ (hX _ hm')
  have h₀ := h j hj' hm'
  rw [hv, Option.getD_some] at hc h₀ ⊢
  rw [hv', Option.getD_some] at hc' h₀ ⊢
  exact SubtypeV.replaceDead hok.decls h₀
    (fresh_join hγ (hγs v (TypeDecl.tyArg_some_mem hv)) (hγs' v' (TypeDecl.tyArg_some_mem hv')))
    hc hc' (hok.argsWF v (TypeDecl.tyArg_some_mem hv)) (hok.argsWF' v' (TypeDecl.tyArg_some_mem hv'))

/-- The old-shape premises of the function-pointer case of `WfVariance.substDeclBoth_nodes`
    in a context `Γ`: the components are compared opened, at the extended declaration, at
    every opening fresh for the arguments. -/
private theorem WfVariance.substDeclBoth_fnPtrAt {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    {P : List Value → List Value → Prop}
    (IH : ∀ τ : Value, τ.nodes < N → SubstDeclBothStmtP D Δ P τ)
    {n : Nat} {C : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    (hN : (Value.fnPtr n C fs f₀).nodes < N + 1) {Γ : LftCtx} {T_d : TypeDecl}
    {shared : Bool} {p : Variance} (hwv : WfVariance D shared p T_d (.fnPtr n C fs f₀))
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value} (hP : P τs τs')
    (hs : τs.map Value.shape = τs'.map Value.shape)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : VarSharedHyp D Δ Γ T_d τs τs' (Value.fnPtr n C fs f₀).tyvars)
    (hok : SubstWfOkC D T_d Δ τs τs')
    (hw : (Value.fnPtr n C fs f₀).WellFormed D T_d.tyVarCtx)
    (ha : (Value.fnPtr n C fs f₀).ArityOk D)
    (hne : (Value.fnPtr n C fs f₀).noEmptyLifetime) :
    let L : Finset Lifetime := T_d.boundLifetimes ∪ (Value.fnPtr n C fs f₀).allLifetimes ∪
      (αs.filterMap id).toFinset ∪ (αs'.filterMap id).toFinset ∪
      (τs.flatMap (fun v => v.allLifetimes.toList)).toFinset ∪
      (τs'.flatMap (fun v => v.allLifetimes.toList)).toFinset
    ∀ γs, Fresh n γs (L ∪ Γ.lifetimes) →
      (∀ γ ∈ γs, γ ∉ T_d.boundLifetimes) ∧
      (∀ γ ∈ γs, γ ∉ (Value.fnPtr n C fs f₀).allLifetimes) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some) C) ∧
      (∀ (C'' : List LftOptConstraint) c,
        c ∈ LftVarConstraint.openFree (γs.map some) C →
        LftComp (Γ.extend γs C'') p.reverse
            (c.shorter.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs γs)))
            (c.shorter.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs' γs))) ∧
          LftComp (Γ.extend γs C'') p
            (c.longer.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs γs)))
            (c.longer.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs' γs)))) ∧
      (∀ (C'' : List LftOptConstraint) k (hk : k < fs.length),
        SharedSubtypeV D Δ (Γ.extend γs C'') p.reverse
            ((fs[k].openBody (γs.map some)).substDecl (T_d.extendLfts γs)
              ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs)
            ((fs[k].openBody (γs.map some)).substDecl (T_d.extendLfts γs)
              ((T_d.extendArgsOpt αs' γs).map LftVar.ofOpt) τs') ∧
          (shared = false → VarSubHyp D Δ Γ T_d τs τs' fs[k].tyvars →
            SubtypeV D Δ (Γ.extend γs C'') p.reverse
              ((fs[k].openBody (γs.map some)).substDecl (T_d.extendLfts γs)
                ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs)
              ((fs[k].openBody (γs.map some)).substDecl (T_d.extendLfts γs)
                ((T_d.extendArgsOpt αs' γs).map LftVar.ofOpt) τs'))) ∧
      (∀ (C'' : List LftOptConstraint),
        SharedSubtypeV D Δ (Γ.extend γs C'') p
            ((f₀.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
              ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs)
            ((f₀.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
              ((T_d.extendArgsOpt αs' γs).map LftVar.ofOpt) τs') ∧
          (shared = false → VarSubHyp D Δ Γ T_d τs τs' f₀.tyvars →
            SubtypeV D Δ (Γ.extend γs C'') p
              ((f₀.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
                ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs)
              ((f₀.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
                ((T_d.extendArgsOpt αs' γs).map LftVar.ofOpt) τs'))) := by
  simp only [Value.nodes] at hN
  intro L
  simp only [Value.ArityOk] at ha
  simp only [Value.noEmptyLifetime] at hne
  have hsubF : ∀ k (hk : k < fs.length), fs[k].tyvars ⊆ (Value.fnPtr n C fs f₀).tyvars :=
    fun k hk => by
      simp only [Value.tyvars]
      exact fun x hx => Finset.mem_union_left _ (foldl_union_sub (List.getElem_mem hk) hx)
  have hsubR : f₀.tyvars ⊆ (Value.fnPtr n C fs f₀).tyvars := by
    simp only [Value.tyvars]
    exact Finset.subset_union_right
  intro γs hγ
  have hγT : ∀ γ ∈ γs, γ ∉ T_d.boundLifetimes := fun γ hb hm =>
    hγ.not_mem hb (by simp only [L, Finset.mem_union]; tauto)
  have hγP : ∀ γ ∈ γs, γ ∉ (Value.fnPtr n C fs f₀).allLifetimes := fun γ hb hm =>
    hγ.not_mem hb (by simp only [L, Finset.mem_union]; tauto)
  have hγΓ : ∀ γ ∈ γs, γ ∉ Γ.live := fun γ hb hm =>
    hγ.not_mem hb (by
      have := LftCtx.live_sub_lifetimes Γ γ hm
      simp only [Finset.mem_union]; tauto)
  have hγα : ∀ γ ∈ γs, some γ ∉ αs := fun γ hb hm =>
    hγ.not_mem hb (by
      have : γ ∈ (αs.filterMap id).toFinset :=
        List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
      simp only [L, Finset.mem_union]; tauto)
  have hγα' : ∀ γ ∈ γs, some γ ∉ αs' := fun γ hb hm =>
    hγ.not_mem hb (by
      have : γ ∈ (αs'.filterMap id).toFinset :=
        List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
      simp only [L, Finset.mem_union]; tauto)
  have hγτ : ∀ γ ∈ γs, ∀ v ∈ τs, γ ∉ v.allLifetimes := fun γ hb v hv hm =>
    hγ.not_mem hb (by
      have : γ ∈ (τs.flatMap (fun v => v.allLifetimes.toList)).toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, Finset.mem_toList.mpr hm⟩)
      simp only [L, Finset.mem_union]; tauto)
  have hγτ' : ∀ γ ∈ γs, ∀ v ∈ τs', γ ∉ v.allLifetimes := fun γ hb v hv hm =>
    hγ.not_mem hb (by
      have : γ ∈ (τs'.flatMap (fun v => v.allLifetimes.toList)).toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, Finset.mem_toList.mpr hm⟩)
      simp only [L, Finset.mem_union]; tauto)
  obtain ⟨hfs', hf₀', hcl', hC'⟩ := WfVariance.fnPtr_forall hwv (βs' := γs)
    (hγ.mono fun x hx => by simp only [L, Finset.mem_union] at hx ⊢; tauto)
  obtain ⟨-, hwfs, hwf₀⟩ := Value.WellFormed.fnPtr_at hok.decls hw hγ.1
  have hαE : ∀ (C'' : List LftOptConstraint) l
      (hl : l < (T_d.extendLfts γs).lifetimes.length),
      LftComp (Γ.extend γs C'') ((T_d.extendLfts γs).lifetimes[l]).variance
        ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs γs)
          ((T_d.extendLfts γs).lifetimes[l]).name)
        ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs' γs)
          ((T_d.extendLfts γs).lifetimes[l]).name) := by
    intro C'' l hl
    have hle := Ctx.LeExcept.extend_self Γ (βs := γs) C''
    by_cases hl₀ : l < T_d.lifetimes.length
    · have hget : (T_d.extendLfts γs).lifetimes[l] = T_d.lifetimes[l] := by
        simp only [TypeDecl.extendLfts, List.getElem_append_left hl₀]
      have hb : (T_d.lifetimes[l]).name ∈ T_d.boundLifetimes := by
        simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
        exact ⟨_, List.getElem_mem hl₀, rfl⟩
      rw [hget, TypeDecl.lftArg_extendArgsOpt, TypeDecl.lftArg_extendArgsOpt, if_pos hb,
        if_pos hb]
      refine LftComp.leExcept hle (hα l hl₀) ?_ ?_
      · intro z hz heq
        exact hγα z (List.mem_toFinset.mp hz) (TypeDecl.lftArg_some_mem heq)
      · intro z hz heq
        exact hγα' z (List.mem_toFinset.mp hz) (TypeDecl.lftArg_some_mem heq)
    · have hl' : l < T_d.lifetimes.length + γs.length := by
        simpa [TypeDecl.extendLfts] using hl
      have hj : l - T_d.lifetimes.length < γs.length := by omega
      have hget : (T_d.extendLfts γs).lifetimes[l] =
          ⟨γs[l - T_d.lifetimes.length], .invariant⟩ := by
        simp only [TypeDecl.extendLfts,
          List.getElem_append_right (Nat.le_of_not_lt hl₀), List.getElem_map]
      have hmem := List.getElem_mem hj
      rw [hget, TypeDecl.lftArg_extendArgsOpt, TypeDecl.lftArg_extendArgsOpt]
      simp only [if_neg (hγT _ hmem), if_pos hmem]
      exact LftComp.refl_self
  have hgetD : ∀ {ρs : List Value}, (∀ γ ∈ γs, ∀ v ∈ ρs, γ ∉ v.allLifetimes) →
      ∀ γ ∈ γs, ∀ a, γ ∉ ((T_d.tyArg ρs a).getD (.var a)).allLifetimes := by
    intro ρs hρ γ hb a
    cases h : T_d.tyArg ρs a with
    | none => simp [Value.allLifetimes]
    | some v => simpa using hρ γ hb v (TypeDecl.tyArg_some_mem h)
  have hshE : ∀ C'' : List LftOptConstraint,
      VarSharedHyp D Δ (Γ.extend γs C'') (T_d.extendLfts γs) τs τs'
        (Value.fnPtr n C fs f₀).tyvars :=
    fun C'' j hj hm => (hτsh j hj hm).weaken_extend (fun β hβ =>
      ⟨hγΓ β hβ, hgetD hγτ β hβ _, hgetD hγτ' β hβ _⟩) C''
  have hsubE : ∀ (C'' : List LftOptConstraint) (X : Finset String),
      VarSubHyp D Δ Γ T_d τs τs' X →
      VarSubHyp D Δ (Γ.extend γs C'') (T_d.extendLfts γs) τs τs' X :=
    fun C'' X hX j hj hm => (hX j hj hm).weaken_extend (fun β hβ =>
      ⟨hγΓ β hβ, hgetD hγτ β hβ _, hgetD hγτ' β hβ _⟩) C''
  have ihc : ∀ (x : Value) (q : Variance) (C'' : List LftOptConstraint), x.nodes < N →
      x.tyvars ⊆ (Value.fnPtr n C fs f₀).tyvars →
      WfVariance D shared q T_d (x.openBody (γs.map some)) →
      (x.openBody (γs.map some)).WellFormed D T_d.tyVarCtx →
      x.ArityOk D → x.noEmptyLifetime →
      SharedSubtypeV D Δ (Γ.extend γs C'') q
          ((x.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
            ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs)
          ((x.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
            ((T_d.extendArgsOpt αs' γs).map LftVar.ofOpt) τs') ∧
        (shared = false → VarSubHyp D Δ Γ T_d τs τs' x.tyvars →
          SubtypeV D Δ (Γ.extend γs C'') q
            ((x.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
              ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs)
            ((x.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
              ((T_d.extendArgsOpt αs' γs).map LftVar.ofOpt) τs')) := by
    intro x q C'' hxN hxsub hxv hxw hxa hxe
    have hN' : (x.openBody (γs.map some)).nodes < N := by
      rw [Value.nodes_openBody]; exact hxN
    have hocsx : (x.openBody (γs.map some)).OutermostCS D
        (T_d.extendLfts γs).tyVarCtx :=
      hxw.toCS.outermostCS
    have ih := IH _ hN' (Γ := Γ.extend γs C'')
      (WfVariance.extendLfts (γs := γs) _ _ (Nat.lt_succ_self _) hxv) hocsx
    have hxa' : (x.openBody (γs.map some)).ArityOk D :=
      (Value.ArityOk.openLft_iff _ x 0).mpr hxa
    have hxe' : (x.openBody (γs.map some)).noEmptyLifetime :=
      Value.noEmptyLifetime_openLft γs x 0 hxe
    have hokE : SubstWfOkC D (T_d.extendLfts γs) Δ τs τs' :=
      ⟨⟨hok.decls, hok.len, hok.len', hok.args, hok.args', hok.shape, hok.closed, hok.closed'⟩,
        hok.callable, hok.callable', hok.argsWF, hok.argsWF'⟩
    have hsh' : VarSharedHyp D Δ (Γ.extend γs C'') (T_d.extendLfts γs) τs τs'
        (x.openBody (γs.map some)).tyvars :=
      (hshE C'').mono (by rw [Value.openBody, Value.tyvars_openLft_eq]; exact hxsub)
    refine ⟨ih.1 hP hs (hαE C'') hsh' hokE hxw hxa' hxe', fun hsh hX => ?_⟩
    have hX' := hsubE C'' _ hX
    rw [← Value.tyvars_openLft_eq (γs.map some) x 0] at hX'
    exact (ih.2 hsh) hP hs (hαE C'') hX' hsh' hokE hxw hxa' hxe'
  refine ⟨hγT, hγP, hcl', fun C'' c hc => ⟨WfVarLft.lftComp (hC' c hc).1.extendLfts (hαE C''),
      WfVarLft.lftComp (hC' c hc).2.extendLfts (hαE C'')⟩,
    fun C'' k hk => ihc fs[k] p.reverse C''
      (by have := Values.nodes_getElem_le fs k hk; omega) (hsubF k hk) (hfs' k hk)
      (hwfs _ (List.getElem_mem hk)) (ha.1.get k hk) (hne.2.1 _ (List.getElem_mem hk)),
    fun C'' => ihc f₀ p C'' (by omega) hsubR hf₀' hwf₀ ha.2 hne.2.2⟩

/-- The function-pointer case of `WfVariance.substDeclBoth_nodes` (R4). At a fresh `γ` the
    hypotheses on the arguments are transported along `replace_dead(Γ, γ, ·)` (the arguments
    at the type variables of the pointer are `callable`: `VarSharedHyp.replaceDead`), and the
    old-shape premises are obtained at the replaced arguments in `Γ.freshBelow γ`, in `T_d`
    extended by the other free lifetimes `η⃗` of the pointer
    (`WfVariance.substDeclBoth_fnPtrAt`); `{Shared,}Subtype.fnPtr_substDecl` conclude. -/
private theorem WfVariance.substDeclBoth_fnPtr {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    {P : List Value → List Value → Prop} (hPR : ReplClosed D Δ P)
    (IH : ∀ τ : Value, τ.nodes < N → SubstDeclBothStmtP D Δ P τ)
    {n : Nat} {C : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    (hN : (Value.fnPtr n C fs f₀).nodes < N + 1) {Γ : LftCtx} {T_d : TypeDecl}
    {shared : Bool} {p : Variance} (hwv : WfVariance D shared p T_d (.fnPtr n C fs f₀)) :
    SubstDeclSharedStmtP D Δ P Γ T_d p (.fnPtr n C fs f₀) ∧
      (shared = false → SubstDeclStmtP D Δ P Γ T_d p (.fnPtr n C fs f₀)) := by
  have hsubF : ∀ k (hk : k < fs.length), fs[k].tyvars ⊆ (Value.fnPtr n C fs f₀).tyvars :=
    fun k hk => by
      simp only [Value.tyvars]
      exact fun x hx => Finset.mem_union_left _ (foldl_union_sub (List.getElem_mem hk) hx)
  have hsubR : f₀.tyvars ⊆ (Value.fnPtr n C fs f₀).tyvars := by
    simp only [Value.tyvars]
    exact Finset.subset_union_right
  have key : ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      P τs τs' →
      τs.map Value.shape = τs'.map Value.shape →
      (∀ l (hl : l < T_d.lifetimes.length),
        LftComp Γ (T_d.lifetimes[l]).variance
          (T_d.lftArg αs (T_d.lifetimes[l]).name)
          (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
      VarSharedHyp D Δ Γ T_d τs τs' (Value.fnPtr n C fs f₀).tyvars →
      SubstWfOkC D T_d Δ τs τs' →
      (Value.fnPtr n C fs f₀).WellFormed D T_d.tyVarCtx →
      (Value.fnPtr n C fs f₀).ArityOk D →
      (Value.fnPtr n C fs f₀).noEmptyLifetime →
      SharedSubtypeV D Δ Γ p ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs)
          ((Value.fnPtr n C fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs') ∧
        (shared = false → VarSubHyp D Δ Γ T_d τs τs' (Value.fnPtr n C fs f₀).tyvars →
          SubtypeV D Δ Γ p ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs)
            ((Value.fnPtr n C fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs')) := by
    intro αs αs' τs τs' hP hs hα hτsh hok hw ha hne
    -- the free lifetimes of the pointer outside the binders of `T_d`
    let ηs : List Lifetime := ((Value.fnPtr n C fs f₀).allLifetimes \ T_d.boundLifetimes).toList
    have hηT : ∀ η ∈ ηs, η ∉ T_d.boundLifetimes :=
      fun η hη => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hη)).2
    have hηP : ∀ η ∈ ηs, η ∈ (Value.fnPtr n C fs f₀).allLifetimes :=
      fun η hη => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hη)).1
    have hS : (Value.fnPtr n C fs f₀).allLifetimes ⊆ T_d.boundLifetimes ∪ ηs.toFinset := by
      intro x hx
      by_cases hb : x ∈ T_d.boundLifetimes
      · exact Finset.mem_union_left _ hb
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
          (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hx, hb⟩)))
    have hcallF : (Value.fnPtr n C fs f₀).Callable D T_d.tyVarCtx :=
      hw.toCS.outermostCS.fnPtr
    have hXc := hcallF.tyVarCallable_of_mem
    have hc₀ := hcallF.substDeclHyp αs hok.closed hok.callable
    have hc₁ := hcallF.substDeclHyp αs' hok.closed' hok.callable'
    have hw₀ := hok.wfInst (αs := αs) hw
    have hw₁ := hok.wfInst' (αs := αs') hw
    let L' : Finset Lifetime := T_d.boundLifetimes ∪ (Value.fnPtr n C fs f₀).allLifetimes ∪
      (αs.filterMap id).toFinset ∪ (αs'.filterMap id).toFinset ∪
      (τs.flatMap (fun v => v.allLifetimes.toList)).toFinset ∪
      (τs'.flatMap (fun v => v.allLifetimes.toList)).toFinset
    have hτL : ∀ v ∈ τs, ∀ x ∈ v.allLifetimes, x ∈ L' := fun v hv x hx => by
      have : x ∈ (τs.flatMap (fun v => v.allLifetimes.toList)).toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, Finset.mem_toList.mpr hx⟩)
      simp only [L', Finset.mem_union]; tauto
    have hτL' : ∀ v ∈ τs', ∀ x ∈ v.allLifetimes, x ∈ L' := fun v hv x hx => by
      have : x ∈ (τs'.flatMap (fun v => v.allLifetimes.toList)).toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, Finset.mem_toList.mpr hx⟩)
      simp only [L', Finset.mem_union]; tauto
    -- the replaced arguments at a fresh `γ`
    have hα₁ : ∀ γ, ∀ l (hl : l < (T_d.extendLfts ηs).lifetimes.length),
        LftComp (Γ.freshBelow γ) ((T_d.extendLfts ηs).lifetimes[l]).variance
          ((T_d.extendLfts ηs).lftArg (T_d.replArgs ηs (Γ.substDead γ) αs)
            ((T_d.extendLfts ηs).lifetimes[l]).name)
          ((T_d.extendLfts ηs).lftArg (T_d.replArgs ηs (Γ.substDead γ) αs')
            ((T_d.extendLfts ηs).lifetimes[l]).name) := by
      intro γ l hl
      by_cases hl₀ : l < T_d.lifetimes.length
      · have hget : (T_d.extendLfts ηs).lifetimes[l] = T_d.lifetimes[l] := by
          simp only [TypeDecl.extendLfts, List.getElem_append_left hl₀]
        have hb : (T_d.lifetimes[l]).name ∈ T_d.boundLifetimes := by
          simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
          exact ⟨_, List.getElem_mem hl₀, rfl⟩
        rw [hget, TypeDecl.lftArg_replArgs _ _ (.inl hb), TypeDecl.lftArg_replArgs _ _ (.inl hb)]
        exact LftComp.replaceDead (hα l hl₀) γ
      · have hl' : l < T_d.lifetimes.length + ηs.length := by
          simpa [TypeDecl.extendLfts] using hl
        have hj : l - T_d.lifetimes.length < ηs.length := by omega
        have hget : (T_d.extendLfts ηs).lifetimes[l] =
            ⟨ηs[l - T_d.lifetimes.length], .invariant⟩ := by
          simp only [TypeDecl.extendLfts,
            List.getElem_append_right (Nat.le_of_not_lt hl₀), List.getElem_map]
        have hmem := List.getElem_mem hj
        rw [hget, TypeDecl.lftArg_replArgs _ _ (.inr ⟨hmem, hηT _ hmem⟩),
          TypeDecl.lftArg_replArgs _ _ (.inr ⟨hmem, hηT _ hmem⟩),
          TypeDecl.lftArg_none_of_not_bound (hηT _ hmem),
          TypeDecl.lftArg_none_of_not_bound (hηT _ hmem)]
        exact LftComp.refl_self
    have hfresh : ∀ γ, γ ∉ L' ∪ Γ.lifetimes →
        γ ∉ Γ.lifetimes ∧ (∀ v ∈ τs, γ ∉ v.allLifetimes) ∧ (∀ v ∈ τs', γ ∉ v.allLifetimes) :=
      fun γ hγ => ⟨fun hm => hγ (Finset.mem_union_right _ hm),
        fun v hv hm => hγ (Finset.mem_union_left _ (hτL v hv γ hm)),
        fun v hv hm => hγ (Finset.mem_union_left _ (hτL' v hv γ hm))⟩
    have GEN := fun (γ : Lifetime) (hγ : γ ∉ L' ∪ Γ.lifetimes) =>
      WfVariance.substDeclBoth_fnPtrAt IH hN (Γ := Γ.freshBelow γ) (T_d := T_d.extendLfts ηs)
        (WfVariance.extendLfts (γs := ηs) _ _ (Nat.lt_succ_self _) hwv)
        (αs := T_d.replArgs ηs (Γ.substDead γ) αs) (αs' := T_d.replArgs ηs (Γ.substDead γ) αs')
        (hPR hP hXc hok (hfresh γ hγ).1 (hfresh γ hγ).2.1 (hfresh γ hγ).2.2 ηs).1
        (by simp only [List.map_map, Function.comp_def, Value.shape_mapOptLifetimes]; exact hs)
        (hα₁ γ) ((hPR hP hXc hok (hfresh γ hγ).1 (hfresh γ hγ).2.1 (hfresh γ hγ).2.2 ηs).2.1 hτsh)
        (hok.mapOpt (Γ.substDead γ) ηs) hw ha hne
    have hsubX : ∀ γ, γ ∉ L' ∪ Γ.lifetimes → shared = false →
        VarSubHyp D Δ Γ T_d τs τs' (Value.fnPtr n C fs f₀).tyvars →
        VarSubHyp D Δ (Γ.freshBelow γ) (T_d.extendLfts ηs)
          (τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
          (τs'.map (Value.mapOptLifetimes (Γ.substDead γ))) (Value.fnPtr n C fs f₀).tyvars :=
      fun γ hγ _ hX =>
        (hPR hP hXc hok (hfresh γ hγ).1 (hfresh γ hγ).2.1 (hfresh γ hγ).2.2 ηs).2.2 hX
    -- freshness of an opening for the replaced data
    have hL₁ : ∀ γ, ∀ x, x ∈ (T_d.extendLfts ηs).boundLifetimes ∪ (Value.fnPtr n C fs f₀).allLifetimes ∪
            ((T_d.replArgs ηs (Γ.substDead γ) αs).filterMap id).toFinset ∪
            ((T_d.replArgs ηs (Γ.substDead γ) αs').filterMap id).toFinset ∪
            ((τs.map (Value.mapOptLifetimes (Γ.substDead γ))).flatMap
              (fun v => v.allLifetimes.toList)).toFinset ∪
            ((τs'.map (Value.mapOptLifetimes (Γ.substDead γ))).flatMap
              (fun v => v.allLifetimes.toList)).toFinset ∪ (Γ.freshBelow γ).lifetimes →
        x ∈ L' ∪ (Γ.freshBelow γ).lifetimes := by
      intro γ x hx
      have hγΓ := LftCtx.mem_lifetimes_freshBelow Γ γ
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_filterMap, id, List.mem_flatMap,
        Finset.mem_toList, List.mem_map] at hx
      simp only [L', Finset.mem_union, List.mem_toFinset, List.mem_filterMap, id,
        List.mem_flatMap, Finset.mem_toList]
      rcases hx with (((((hx | hx) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨_, ⟨v, hv, rfl⟩, hx⟩) |
          ⟨_, ⟨v, hv, rfl⟩, hx⟩) | hx
      · simp only [TypeDecl.boundLifetimes, TypeDecl.extendLfts, List.map_append, List.map_map,
          List.mem_toFinset, List.mem_append, List.mem_map, Function.comp_def] at hx
        rcases hx with ⟨b, hb, rfl⟩ | ⟨η, hη, rfl⟩
        · exact .inl (.inl (.inl (.inl (.inl (.inl (by
            simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
            exact ⟨b, hb, rfl⟩))))))
        · exact .inl (.inl (.inl (.inl (.inl (.inr (hηP _ hη))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inr hx)))))
      · rcases TypeDecl.mem_replArgs_substDead ha with h | h
        · exact .inr (h ▸ hγΓ)
        · exact .inl (.inl (.inl (.inl (.inr ⟨_, h, rfl⟩))))
      · rcases TypeDecl.mem_replArgs_substDead ha with h | h
        · exact .inr (h ▸ hγΓ)
        · exact .inl (.inl (.inl (.inr ⟨_, h, rfl⟩)))
      · rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ γ v hx) with
          h | h
        · exact .inr (h ▸ hγΓ)
        · exact .inl (.inl (.inr ⟨v, hv, h⟩))
      · rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ γ v hx) with
          h | h
        · exact .inr (h ▸ hγΓ)
        · exact .inl (.inr ⟨v, hv, h⟩)
      · exact .inr hx
    have hfr : ∀ γ {γs : List Lifetime} {A B : Finset Lifetime},
        Fresh n γs (L' ∪ (Γ.freshBelow γ).lifetimes ∪ A ∪ B) →
        Fresh n γs ((T_d.extendLfts ηs).boundLifetimes ∪ (Value.fnPtr n C fs f₀).allLifetimes ∪
            ((T_d.replArgs ηs (Γ.substDead γ) αs).filterMap id).toFinset ∪
            ((T_d.replArgs ηs (Γ.substDead γ) αs').filterMap id).toFinset ∪
            ((τs.map (Value.mapOptLifetimes (Γ.substDead γ))).flatMap
              (fun v => v.allLifetimes.toList)).toFinset ∪
            ((τs'.map (Value.mapOptLifetimes (Γ.substDead γ))).flatMap
              (fun v => v.allLifetimes.toList)).toFinset ∪ (Γ.freshBelow γ).lifetimes) :=
      fun γ _ _ _ h => h.mono fun x hx => by
        have := hL₁ γ x hx
        simp only [Finset.mem_union] at this ⊢
        tauto
    have hγL : ∀ {γ : Lifetime} {A B : Finset Lifetime}, γ ∉ L' ∪ Γ.lifetimes ∪ A ∪ B →
        γ ∉ L' ∪ Γ.lifetimes := fun h hm => h (by
      simp only [Finset.mem_union] at hm ⊢
      tauto)
    simp only [Value.ArityOk] at ha
    cases p with
    | covariant =>
        refine ⟨.covariant (SharedSubtype.fnPtr_substDecl L' hok.closed hok.closed' hS hne hc₀ hc₁ hw₁
            fun γ hγ γs hγs => ?_),
          fun hsh hX => .covariant (Subtype.fnPtr_substDecl L' hok.closed hok.closed' hS hne
            hc₀ hc₁ hw₁ fun γ hγ γs hγs => ?_)⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ := GEN γ (hγL hγ) γs (hfr γ hγs)
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1, (hcmp _ c hc).2⟩,
            fun k hk => (ihfs _ k hk).1.out_contra, (ihf₀ _).1.out_cov⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ := GEN γ (hγL hγ) γs (hfr γ hγs)
          have hX₁ := hsubX γ (hγL hγ) hsh hX
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1, (hcmp _ c hc).2⟩,
            fun k hk => ((ihfs _ k hk).2 hsh (hX₁.mono (hsubF k hk))).out_contra,
            ((ihf₀ _).2 hsh (hX₁.mono hsubR)).out_cov⟩
    | contravariant =>
        refine ⟨.contravariant (SharedSubtype.fnPtr_substDecl L' hok.closed' hok.closed hS hne hc₁ hc₀
            hw₀ fun γ hγ γs hγs => ?_),
          fun hsh hX => .contravariant (Subtype.fnPtr_substDecl L' hok.closed' hok.closed hS
            hne hc₁ hc₀ hw₀ fun γ hγ γs hγs => ?_)⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ :=
            GEN γ (hγL hγ) γs (hfr γ (hγs.mono fun x hx => by
              simp only [Finset.mem_union] at hx ⊢; tauto))
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1, (hcmp _ c hc).2⟩,
            fun k hk => (ihfs _ k hk).1.out_cov, (ihf₀ _).1.out_contra⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ :=
            GEN γ (hγL hγ) γs (hfr γ (hγs.mono fun x hx => by
              simp only [Finset.mem_union] at hx ⊢; tauto))
          have hX₁ := hsubX γ (hγL hγ) hsh hX
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1, (hcmp _ c hc).2⟩,
            fun k hk => ((ihfs _ k hk).2 hsh (hX₁.mono (hsubF k hk))).out_cov,
            ((ihf₀ _).2 hsh (hX₁.mono hsubR)).out_contra⟩
    | invariant =>
        refine ⟨.invariant (SharedSubtype.fnPtr_substDecl L' hok.closed hok.closed' hS hne hc₀ hc₁ hw₁
              fun γ hγ γs hγs => ?_)
            (SharedSubtype.fnPtr_substDecl L' hok.closed' hok.closed hS hne hc₁ hc₀ hw₀
              fun γ hγ γs hγs => ?_),
          fun hsh hX => .invariant
            (Subtype.fnPtr_substDecl L' hok.closed hok.closed' hS hne hc₀ hc₁ hw₁
              fun γ hγ γs hγs => ?_)
            (Subtype.fnPtr_substDecl L' hok.closed' hok.closed hS hne hc₁ hc₀ hw₀
              fun γ hγ γs hγs => ?_)⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ := GEN γ (hγL hγ) γs (hfr γ hγs)
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1.1, (hcmp _ c hc).2.2⟩,
            fun k hk => (ihfs _ k hk).1.out_inv.2, (ihf₀ _).1.out_inv.1⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ :=
            GEN γ (hγL hγ) γs (hfr γ (hγs.mono fun x hx => by
              simp only [Finset.mem_union] at hx ⊢; tauto))
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1.2, (hcmp _ c hc).2.1⟩,
            fun k hk => (ihfs _ k hk).1.out_inv.1, (ihf₀ _).1.out_inv.2⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ := GEN γ (hγL hγ) γs (hfr γ hγs)
          have hX₁ := hsubX γ (hγL hγ) hsh hX
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1.1, (hcmp _ c hc).2.2⟩,
            fun k hk => ((ihfs _ k hk).2 hsh (hX₁.mono (hsubF k hk))).out_inv.2,
            ((ihf₀ _).2 hsh (hX₁.mono hsubR)).out_inv.1⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ :=
            GEN γ (hγL hγ) γs (hfr γ (hγs.mono fun x hx => by
              simp only [Finset.mem_union] at hx ⊢; tauto))
          have hX₁ := hsubX γ (hγL hγ) hsh hX
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1.2, (hcmp _ c hc).2.1⟩,
            fun k hk => ((ihfs _ k hk).2 hsh (hX₁.mono (hsubF k hk))).out_inv.1,
            ((ihf₀ _).2 hsh (hX₁.mono hsubR)).out_inv.2⟩
  refine ⟨?_, ?_⟩
  · intro _ _ _ _ hP hs hα hτsh hok hw ha hne
    exact (key hP hs hα hτsh hok hw ha hne).1
  · intro hsh _ _ _ _ hP hs hα hτ hτsh hok hw ha hne
    exact (key hP hs hα hτsh hok hw ha hne).2 hsh hτ

/-- Variance soundness, both halves at once, by induction on the number of
    nodes: the components of a function pointer are compared opened, at the
    extended declaration, and an opened component is not a subterm. -/
private theorem WfVariance.substDeclBoth_nodes {D : DeclCtx} {Δ : TyVarCtx}
    {P : List Value → List Value → Prop} (hPR : ReplClosed D Δ P) :
    ∀ (N : Nat) (τ : Value), τ.nodes < N → SubstDeclBothStmtP D Δ P τ := by
  intro N
  induction N with
  | zero => intro τ hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
  intro τ hN Γ T_d shared p h hocs
  cases h with
  | @resLoan _ _ _ _ ℓ ℓ' τ_p τ_c τ_f heq hℓ hℓ' hp hc hf =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp := fun hs => IH τ_p (by omega) (Γ := Γ) (hp hs) (hocs.child (by simp [Value.outermostChildren]))
      have ihc := IH τ_c (by omega) (Γ := Γ) hc (hocs.child (by simp [Value.outermostChildren]))
      have ihf := IH τ_f (by omega) (Γ := Γ) hf (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hP hs hα hτsh hok hw ha hne
        rw [Value.WellFormed.resLoan_iff] at hw
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        exact SharedSubtypeV.resLoanV (hℓ.lftComp hα)
          (hℓ'.lftComp hα)
          (Value.compat_substDecl hok.toSubstWfOk hw.2.2.1.toLayoutBound)
          (ihc.1 hP hs hα (hτsh.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inr hm)) hok hw.2.2.2.1 ha.2.1 hne.2.2.2.1)
          (ihf.1 hP hs hα (hτsh.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hok hw.2.2.2.2.1 ha.2.2 hne.2.2.2.2)
          (hok.wfInst hw.2.2.1) (hok.wfInst' hw.2.2.1)
      · intro hsh _ _ _ _ hP hs hα hτ hτsh hok hw ha hne
        rw [Value.WellFormed.resLoan_iff] at hw
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        exact SubtypeV.resLoanV (hℓ.lftComp hα)
          (hℓ'.lftComp hα)
          ((ihp hsh).2 hsh hP hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inl hm))
            (hτsh.mono fun _ hm => by simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inl hm)) hok hw.2.2.1 ha.1 hne.2.2.1)
          (ihc.2 hsh hP hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inr hm))
            (hτsh.mono fun _ hm => by simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inr hm)) hok hw.2.2.2.1 ha.2.1 hne.2.2.2.1)
          (ihf.2 hsh hP hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm)
            (hτsh.mono fun _ hm => by simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hok hw.2.2.2.2.1 ha.2.2 hne.2.2.2.2)
          (hok.wfInst hw.2.2.1) (hok.wfInst' hw.2.2.1)
  | @resBorrow _ _ _ _ ℓ ℓ' τ_p τ_f heq hℓ hℓ' hp hf =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp := IH τ_p (by omega) (Γ := Γ) hp (hocs.child (by simp [Value.outermostChildren]))
      have ihf := IH τ_f (by omega) (Γ := Γ) hf (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hP hs hα hτsh hok hw ha hne
        rw [Value.WellFormed.resBorrow_iff] at hw
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        exact SharedSubtypeV.resBorrowV (hℓ.lftComp hα)
          (hℓ'.lftComp hα)
          (ihp.1 hP hs hα (hτsh.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hok hw.2.1 ha.1 hne.2.2.1)
          (ihf.1 hP hs hα (hτsh.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hok hw.2.2.1 ha.2 hne.2.2.2)
          (hok.wfInst hw.2.2.1) (hok.wfInst' hw.2.2.1)
      · intro hsh _ _ _ _ hP hs hα hτ hτsh hok hw ha hne
        rw [Value.WellFormed.resBorrow_iff] at hw
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        exact SubtypeV.resBorrowV (hℓ.lftComp hα)
          (hℓ'.lftComp hα)
          (ihp.2 hsh hP hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) (hτsh.mono fun _ hm => by simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hok hw.2.1 ha.1
            hne.2.2.1)
          (ihf.2 hsh hP hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) (hτsh.mono fun _ hm => by simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hok hw.2.2.1 ha.2
            hne.2.2.2)
          (hok.wfInst hw.2.2.1) (hok.wfInst' hw.2.2.1)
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
      · intro _ _ _ _ _ _ _ _ hok hwfτ haτ _
        rw [Value.WellFormed.bot_iff] at hwfτ
        simp only [Value.substDecl]
        exact SharedSubtypeV.botV (Value.compat_substDecl hok.toSubstWfOk hwfτ.toLayout.toBound)
          (hok.wfInst hwfτ) (hok.wfInst' hwfτ)
      · intro _ _ _ _ _ _ _ _ _ _ hok hwfτ haτ _
        rw [Value.WellFormed.bot_iff] at hwfτ
        simp only [Value.substDecl]
        exact SubtypeV.botV (Value.compat_substDecl hok.toSubstWfOk hwfτ.toLayout.toBound)
          (hok.wfInst hwfτ) (hok.wfInst' hwfτ)
  | @var _ _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ _ _ _ hτsh _ _ _ _
        simp only [Value.substDecl]
        exact SharedSubtypeV.of_le hle (hτsh i hi (by simp [Value.tyvars]))
      · intro _ _ _ _ _ _ _ _ hτ _ _ _ _ _
        simp only [Value.substDecl]
        exact SubtypeV.of_le hle (hτ i hi (by simp [Value.tyvars]))
  | @tuple _ _ _ _ vs heq hvs =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : ∀ i (hi : i < vs.length), _ := fun i hi =>
        IH vs[i] (by have := Values.nodes_getElem_le vs i hi; omega) (Γ := Γ) (hvs i hi) (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hP hs hα hτsh hok hwfτ haτ hne
        rw [Value.WellFormed.tuple_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.ArityOk] at haτ
        simp only [Value.substDecl]
        refine SharedSubtypeV.tupleV (by simp) ?_
        intro i hi
        have hi' : i < vs.length := by simpa using hi
        simp only [List.getElem_map]
        exact (ih i hi').1 hP hs hα (hτsh.mono (Value.tyvars_tuple_sub (List.getElem_mem hi')))
          hok (hwfτ vs[i] (List.getElem_mem hi')) (haτ.get i hi')
          (hne _ (List.getElem_mem hi'))
      · intro hsh _ _ _ _ hP hs hα hτ hτsh hok hwfτ haτ hne
        rw [Value.WellFormed.tuple_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.ArityOk] at haτ
        simp only [Value.substDecl]
        refine SubtypeV.tupleV (by simp) ?_
        intro i hi
        have hi' : i < vs.length := by simpa using hi
        simp only [List.getElem_map]
        exact (ih i hi').2 hsh hP hs hα
          (hτ.mono (Value.tyvars_tuple_sub (List.getElem_mem hi')))
          (hτsh.mono (Value.tyvars_tuple_sub (List.getElem_mem hi'))) hok (hwfτ vs[i] (List.getElem_mem hi')) (haτ.get i hi')
          (hne _ (List.getElem_mem hi'))
  | @fnPtr _ _ _ _ n C fs f₀ βs₀ heq hfr₀ hfs hf₀ hcl₀ hC₀ =>
      subst heq
      exact WfVariance.substDeclBoth_fnPtr hPR IH hN (.fnPtr rfl hfr₀ hfs hf₀ hcl₀ hC₀)
  | @box _ _ _ _ v₀ heq hv₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH v₀ (by omega) (Γ := Γ) hv₀ (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hP hs hα hτsh hok hwfτ haτ hne
        simp only [Value.substDecl]
        rw [Value.WellFormed.box_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedSubtypeV.boxV (ih.1 hP hs hα (hτsh.mono (by simp only [Value.tyvars]; rfl)) hok hwfτ haτ hne)
      · intro hsh _ _ _ _ hP hs hα hτ hτsh hok hwfτ haτ hne
        simp only [Value.substDecl]
        rw [Value.WellFormed.box_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeV.boxV (ih.2 hsh hP hs hα (hτ.mono (by simp only [Value.tyvars]; rfl))
          (hτsh.mono (by simp only [Value.tyvars]; rfl)) hok hwfτ haτ hne)
  | @mutBorrow _ _ _ _ ℓ τ_p τ_c heq hℓ hp hc =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp := IH τ_p (by omega) (Γ := Γ) hp (hocs.child (by simp [Value.outermostChildren]))
      have ihc := IH τ_c (by omega) (Γ := Γ) hc (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hP hs hα hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.mutBorrow_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedSubtypeV.mutBorrowV (hℓ.lftComp hα)
          (ihp.1 hP hs hα (hτsh.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hok hwfτ.2.1 haτ.1 hne.2.1)
          (ihc.1 hP hs hα (hτsh.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hok hwfτ.2.2.1 haτ.2 hne.2.2)
          (hok.wfInst hwfτ.2.1) (hok.wfInst' hwfτ.2.1)
      · intro hsh _ _ _ _ hP hs hα hτ hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.mutBorrow_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeV.mutBorrowV (hℓ.lftComp hα)
          (ihp.2 hsh hP hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) (hτsh.mono fun _ hm => by simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hok hwfτ.2.1
            haτ.1 hne.2.1)
          (ihc.2 hsh hP hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) (hτsh.mono fun _ hm => by simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hok hwfτ.2.2.1
            haτ.2 hne.2.2)
          (hok.wfInst hwfτ.2.1) (hok.wfInst' hwfτ.2.1)
  | @shrBorrow _ _ _ _ ℓ τ₀ heq hℓ h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH τ₀ (by omega) (Γ := Γ) h₀ (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hP hs hα hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.shrBorrow_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedSubtypeV.shrBorrowV (hℓ.lftComp hα)
          (ih.1 hP hs hα (hτsh.mono (by simp only [Value.tyvars]; rfl)) hok hwfτ.1 haτ hne.2)
      · intro _ _ _ _ _ hP hs hα _ hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.shrBorrow_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeV.shrBorrowV (hℓ.lftComp hα)
          (ih.1 hP hs hα (hτsh.mono (by simp only [Value.tyvars]; rfl)) hok hwfτ.1 haτ hne.2)
  | @mutLoan _ _ _ _ ℓ τ₀ heq hℓ h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH τ₀ (by omega) (Γ := Γ) h₀ (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hP hs hα hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.mutLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedSubtypeV.mutLoanV (hℓ.lftComp hα)
          (ih.1 hP hs hα (hτsh.mono (by simp only [Value.tyvars]; rfl)) hok hwfτ.1 haτ hne.2)
      · intro hsh _ _ _ _ hP hs hα hτ hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.mutLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeV.mutLoanV (hℓ.lftComp hα)
          (ih.2 hsh hP hs hα (hτ.mono (by simp only [Value.tyvars]; rfl)) (hτsh.mono (by simp only [Value.tyvars]; rfl)) hok hwfτ.1 haτ
            hne.2)
  | @shrLoanRegular _ _ _ ℓ τ₀ heq hℓ h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH τ₀ (by omega) (Γ := Γ) h₀ (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hP hs hα hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.shrLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedSubtypeV.shrLoanV (ih.1 hP hs hα (hτsh.mono (by simp only [Value.tyvars]; rfl)) hok hwfτ.1 haτ hne.2)
      · intro _ _ _ _ _ hP hs hα hτ hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.shrLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeV.shrLoanV (hℓ.lftComp hα)
          (ih.2 rfl hP hs hα (hτ.mono (by simp only [Value.tyvars]; rfl)) (hτsh.mono (by simp only [Value.tyvars]; rfl)) hok hwfτ.1 haτ
            hne.2)
  | @shrLoanShared _ _ _ α τ₀ heq h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH τ₀ (by omega) (Γ := Γ) h₀ (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hP hs hα hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.shrLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedSubtypeV.shrLoanV (ih.1 hP hs hα (hτsh.mono (by simp only [Value.tyvars]; rfl)) hok hwfτ.1 haτ hne.2)
      · intro hsh
        exact absurd hsh (by simp)
  | @adt _ _ _ _ U U_d as ts heq hd _ _ hlftarg hts =>
      subst heq
      simp only [Value.nodes] at hN
      have ihf : ∀ j (hj : j < ts.length), _ := fun j hj =>
        IH ts[j] (by have := Values.nodes_getElem_le ts j hj; omega) (Γ := Γ) (hts j hj) (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro αs αs' τs τs' hP hs hα hτsh hok hwfτ haτ hne
        rw [Value.WellFormed.adt_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.ArityOk] at haτ
        obtain ⟨⟨U_d', hd', _, _⟩, hwfArgs, hαLC⟩ := hwfτ
        have heq := hd.unique hd'
        subst U_d'
        obtain ⟨U_d', hd', _, hArityArgs⟩ := haτ
        have heq := hd.unique hd'
        subst U_d'
        simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
        refine SharedSubtypeV.adt hd (by simp) ?_ (by simp) ?_ ?_ ?_ ?_
        rotate_right 3
        · intro j hj hcj
          have hj' : j < ts.length := by simpa using hj
          simp only [List.getElem_map]
          have hcs := hocs.adt hd hj' hcj
          exact ⟨hcs.substDeclHyp αs hok.closed hok.callable,
            hcs.substDeclHyp αs' hok.closed' hok.callable'⟩
        · intro j hj
          simpa only [List.getElem_map] using
            hok.wfInst (αs := αs) (hwfArgs _ (List.getElem_mem (by simpa using hj)))
        · intro j hj
          simpa only [List.getElem_map] using
            hok.wfInst' (αs := αs') (hwfArgs _ (List.getElem_mem (by simpa using hj)))
        · intro i hi
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact (hlftarg i hi).lftComp hα
        · intro j hj
          have hj' : j < ts.length := by simpa using hj
          simp only [List.getElem_map]
          exact (ihf j hj').1 hP hs hα (hτsh.mono (Value.tyvars_adt_sub (List.getElem_mem hj'))) hok
            (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
            (hne.2 _ (List.getElem_mem hj'))
      · intro hsh αs αs' τs τs' hP hs hα hτ hτsh hok hwfτ haτ hne
        rw [Value.WellFormed.adt_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.ArityOk] at haτ
        obtain ⟨⟨U_d', hd', _, _⟩, hwfArgs, hαLC⟩ := hwfτ
        have heq := hd.unique hd'
        subst U_d'
        obtain ⟨U_d', hd', _, hArityArgs⟩ := haτ
        have heq := hd.unique hd'
        subst U_d'
        simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
        refine SubtypeV.adt hd (by simp) ?_ (by simp) ?_ ?_ ?_ ?_
        rotate_right 3
        · intro j hj hcj
          have hj' : j < ts.length := by simpa using hj
          simp only [List.getElem_map]
          have hcs := hocs.adt hd hj' hcj
          exact ⟨hcs.substDeclHyp αs hok.closed hok.callable,
            hcs.substDeclHyp αs' hok.closed' hok.callable'⟩
        · intro j hj
          simpa only [List.getElem_map] using
            hok.wfInst (αs := αs) (hwfArgs _ (List.getElem_mem (by simpa using hj)))
        · intro j hj
          simpa only [List.getElem_map] using
            hok.wfInst' (αs := αs') (hwfArgs _ (List.getElem_mem (by simpa using hj)))
        · intro i hi
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact (hlftarg i hi).lftComp hα
        · intro j hj
          have hj' : j < ts.length := by simpa using hj
          simp only [List.getElem_map]
          exact (ihf j hj').2 hsh hP hs hα
            (hτ.mono (Value.tyvars_adt_sub (List.getElem_mem hj'))) (hτsh.mono (Value.tyvars_adt_sub (List.getElem_mem hj'))) hok
            (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
            (hne.2 _ (List.getElem_mem hj'))
  | @cons _ _ _ _ _ _ _ υs heq hυs =>
      subst heq
      simp only [Value.nodes] at hN
      have ihf : ∀ k (hk : k < υs.length), _ := fun k hk =>
        IH υs[k] (by have := Values.nodes_getElem_le υs k hk; omega) (Γ := Γ) (hυs k hk) (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hP hs hα hτsh hok hwfτ haτ hne
        rw [Value.WellFormed.cons_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.ArityOk] at haτ
        obtain ⟨U_d, hd, harity, hArityArgs, hArityFields⟩ := haτ
        simp only [Value.substDecl]
        refine SharedSubtypeV.consV (by simp) ?_ (by simp) ?_ ?_ ?_
        · intro j hj
          simp only [List.getElem_map]
          exact Value.compat_substDecl hok.toSubstWfOk
            (hwfτ.1 _ (List.getElem_mem (by simpa using hj))).toLayout.toBound
        · intro k hk
          have hk' : k < υs.length := by simpa using hk
          simp only [List.getElem_map]
          exact (ihf k hk').1 hP hs hα (hτsh.mono (Value.tyvars_cons_sub (List.getElem_mem hk')))
            hok
            (hwfτ.2.2 _ (List.getElem_mem hk')) (hArityFields.get k hk')
            (hne.2 _ (List.getElem_mem hk'))
        · intro j hj
          simpa only [List.getElem_map] using
            hok.wfInst (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))
        · intro j hj
          simpa only [List.getElem_map] using
            hok.wfInst' (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))
      · intro hsh _ _ _ _ hP hs hα hτ hτsh hok hwfτ haτ hne
        rw [Value.WellFormed.cons_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.ArityOk] at haτ
        obtain ⟨U_d, hd, harity, hArityArgs, hArityFields⟩ := haτ
        simp only [Value.substDecl]
        refine SubtypeV.consV (by simp) ?_ (by simp) ?_ ?_ ?_
        · intro j hj
          simp only [List.getElem_map]
          exact Value.compat_substDecl hok.toSubstWfOk
            (hwfτ.1 _ (List.getElem_mem (by simpa using hj))).toLayout.toBound
        · intro k hk
          have hk' : k < υs.length := by simpa using hk
          simp only [List.getElem_map]
          exact (ihf k hk').2 hsh hP hs hα
            (hτ.mono (Value.tyvars_cons_sub (List.getElem_mem hk'))) (hτsh.mono (Value.tyvars_cons_sub (List.getElem_mem hk'))) hok
            (hwfτ.2.2 _ (List.getElem_mem hk')) (hArityFields.get k hk')
            (hne.2 _ (List.getElem_mem hk'))
        · intro j hj
          simpa only [List.getElem_map] using
            hok.wfInst (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))
        · intro j hj
          simpa only [List.getElem_map] using
            hok.wfInst' (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))

/-- Variance soundness, both halves at once: the regular half needs the shared
    half below a shared borrow. -/
theorem WfVariance.substDeclBothP {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {τ : Value}
    {P : List Value → List Value → Prop} (hPR : ReplClosed D Δ P)
    (h : WfVariance D shared p T_d τ) (hocs : τ.OutermostCS D T_d.tyVarCtx) :
    SubstDeclSharedStmtP D Δ P Γ T_d p τ ∧
      (shared = false → SubstDeclStmtP D Δ P Γ T_d p τ) :=
  WfVariance.substDeclBoth_nodes hPR (τ.nodes + 1) τ (Nat.lt_succ_self _) h hocs

/-- Equal argument lists are transported along `replace_dead` trivially: their
    hypotheses are reflexive. -/
theorem ReplClosed.eq (D : DeclCtx) (Δ : TyVarCtx) :
    ReplClosed D Δ (fun τs τs' => τs = τs') := by
  intro _ _ _ _ _ _ hP _ _ _ _ _ _
  subst hP
  exact ⟨rfl, fun _ _ _ _ => SharedSubtypeV.refl_self, fun _ _ _ _ => SubtypeV.refl_self⟩

/-- The core subtyping hypotheses are transported along `replace_dead`
    (`VarSharedHyp.replaceDead`). -/
theorem ReplClosed.core (D : DeclCtx) [CoreRD D] (Δ : TyVarCtx) :
    ReplClosed D Δ (fun _ _ => True) :=
  fun _ hX hok hγ hγs hγs' ηs =>
    ⟨trivial, fun h => h.replaceDead hX hok hγ hγs hγs' ηs,
      fun h => h.replaceDead hX hok hγ hγs hγs' ηs⟩

theorem WfVariance.substDeclBoth {D : DeclCtx} [CoreRD D] {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {τ : Value}
    (h : WfVariance D shared p T_d τ) (hocs : τ.OutermostCS D T_d.tyVarCtx) :
    SubstDeclSharedStmt D Δ Γ T_d p τ ∧
      (shared = false → SubstDeclStmt D Δ Γ T_d p τ) := by
  have hb := WfVariance.substDeclBothP (Δ := Δ) (Γ := Γ) (ReplClosed.core D Δ) h hocs
  refine ⟨?_, ?_⟩
  · intro _ _ _ _ hs hα hτsh hok hw ha hne
    exact hb.1 trivial hs hα hτsh hok hw ha hne
  · intro hsh _ _ _ _ hs hα hτ hτsh hok hw ha hne
    exact hb.2 hsh trivial hs hα hτ hτsh hok hw ha hne

/-- Variance soundness for shared subtyping. -/
theorem WfVariance.substDeclShared {D : DeclCtx} [CoreRD D] {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {τ : Value}
    (h : WfVariance D shared p T_d τ) (hocs : τ.OutermostCS D T_d.tyVarCtx) :
    SubstDeclSharedStmt D Δ Γ T_d p τ :=
  (h.substDeclBoth hocs).1

/-- Variance soundness for subtyping. -/
theorem WfVariance.substDecl {D : DeclCtx} [CoreRD D] {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {τ : Value}
    (h : WfVariance D shared p T_d τ) (hocs : τ.OutermostCS D T_d.tyVarCtx) :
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
      SubstWfOkC D T_d Δ τs τs' →
        τ.WellFormed D T_d.tyVarCtx →
      τ.ArityOk D →
      τ.noEmptyLifetime →
      SubtypeV D Δ Γ p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs') := by
  intro _ _ _ _ hs hα hτ hτsh hsh hok hw ha hne
  exact (h.substDeclBoth hocs).2 hsh hs hα (fun j hj _ => hτ j hj) (fun j hj _ => hτsh j hj) hok hw
    ha hne

/-! ### From positional to binder-indexed hypotheses

The subtyping rules compare the argument lists *positionally*, whereas
`Value.substDecl` looks the arguments up *by binder name*. The two agree as soon
as the binder names are pairwise distinct, which is part of `TypeDecl.Consistent`. -/

/-- `VarCallableHyp` from the positional `callable` premise of Subtype-Adt. -/
theorem VarCallableHyp.of_positional {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup) {τs : List Value}
    (hlen : T_d.typeVars.length ≤ τs.length)
    (h : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true → τs[j].Callable D Δ) :
    VarCallableHyp D Δ T_d τs := by
  intro a ha
  simp only [TyVarCallable, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at ha
  rcases ha with ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, heq⟩ | ⟨i, hi, hci, heq⟩
  · exact absurd heq (by simp)
  · exact absurd heq (by simp)
  injection heq with hname
  subst hname
  have hlt : i < τs.length := by omega
  rw [TypeDecl.tyArg_getElem hnd hi, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact (h i hlt hci)

/-- The instantiations of all the type variables of `T_d` (the `Callable`
    constraints of `TypeDecl.tyVarCtxAllCallable`) are `callable` when every
    argument is. -/
theorem TypeDecl.tyVarCtxAllCallable_args {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup) {τs : List Value}
    (hlen : T_d.typeVars.length ≤ τs.length)
    (h : ∀ j (hj : j < τs.length), τs[j].Callable D Δ) :
    ∀ a, TyVarCallable T_d.tyVarCtxAllCallable a →
      ((T_d.tyArg τs a).getD (.var a)).Callable D Δ := by
  intro a ha
  simp only [TyVarCallable, TypeDecl.tyVarCtxAllCallable, Set.mem_ofPred_eq] at ha
  obtain ⟨i, hi, heq⟩ := ha
  injection heq with hname
  subst hname
  have hlt : i < τs.length := by omega
  rw [TypeDecl.tyArg_getElem hnd hi, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact h i hlt

/-- `SubstWfOkC` from `SubstWfOk`, the positional `callable` premise of
    Subtype-Adt and the well-formedness of both argument lists. -/
theorem SubstWfOkC.of_positional {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup) {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs') (hlenτ : τs.length = τs'.length)
    (h : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ τs'[j].Callable D Δ)
    (hwf : ∀ v ∈ τs, v.WellFormed D Δ) (hwf' : ∀ v ∈ τs', v.WellFormed D Δ) :
    SubstWfOkC D T_d Δ τs τs' :=
  ⟨hok, VarCallableHyp.of_positional hnd (le_of_eq hok.len) (fun j hj hc => (h j hj hc).1),
    VarCallableHyp.of_positional hnd (le_of_eq hok.len')
      (fun j hj hc => (h j (by omega) hc).2), hwf, hwf'⟩

/-- The well-formed callability conditions of a declared type. -/
theorem DeclCtx.WellFormed.wfCallable {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) : T_d.WfCallable D :=
  (hD.1 T T_d hd).2.2.2.2.1

/-- The well-formed callability conditions (i′) of a declared type, at its fields. -/
theorem DeclCtx.WellFormed.fieldOutermostCS {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {Ctor : Constructor}
    (hC : Ctor ∈ T_d.constructors) {τ_k : Value} (hk : τ_k ∈ Ctor.fields) :
    τ_k.OutermostCS D T_d.tyVarCtx := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
  exact ((hD.wellFormedCtors hd) Ctor hC i hi).toCS.outermostCS

/-- A component occurring outermost is smaller. -/
theorem Value.size_lt_of_mem_outermostChildren {g c : Value} (hc : c ∈ g.outermostChildren) :
    c.size < g.size := by
  cases g with
  | lit => simp [Value.outermostChildren] at hc
  | var => simp [Value.outermostChildren] at hc
  | tuple vs =>
    have := Values.size_lt_of_mem (τs := vs) hc
    simp only [Value.size]; omega
  | mutBorrow α τ_p τ_c =>
    simp only [Value.outermostChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [Value.size]
    rcases hc with rfl | rfl
    · omega
    · omega
  | shrBorrow α τ =>
    simp only [Value.outermostChildren, List.mem_singleton] at hc
    subst hc; simp only [Value.size]; omega
  | mutLoan α τ =>
    simp only [Value.outermostChildren, List.mem_singleton] at hc
    subst hc; simp only [Value.size]; omega
  | shrLoan α τ =>
    simp only [Value.outermostChildren, List.mem_singleton] at hc
    subst hc; simp only [Value.size]; omega
  | resBorrow α τ_p β τ_f =>
    simp only [Value.outermostChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [Value.size]
    rcases hc with rfl | rfl
    · omega
    · omega
  | resLoan α τ_p τ_c β τ_f =>
    simp only [Value.outermostChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [Value.size]
    rcases hc with rfl | rfl | rfl
    · omega
    · omega
    · omega
  | box τ =>
    simp only [Value.outermostChildren, List.mem_singleton] at hc
    subst hc; simp only [Value.size]; omega
  | adt U βs vs =>
    have := Values.size_lt_of_mem (τs := vs) hc
    simp only [Value.size]; omega
  | cons U n τs υs =>
    simp only [Value.outermostChildren] at hc
    simp only [Value.size]
    have := Values.size_lt_of_mem hc
    omega
  | bot τ => simp [Value.outermostChildren] at hc
  | fnPtr => simp [Value.outermostChildren] at hc
  | symbolic => simp [Value.outermostChildren] at hc
  | ifThenElse s τ₀ τ₁ =>
    simp only [Value.outermostChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [Value.size]
    rcases hc with rfl | rfl
    · omega
    · omega

/-- Instantiating a type that is not a variable instantiates its outermost
    components. -/
theorem Value.outermostChildren_substDecl {T_d : TypeDecl} {αs : List (Option LftVar)}
    {τs : List Value} {g : Value} (hv : ∀ a, g ≠ .var a) :
    (g.substDecl T_d αs τs).outermostChildren =
      g.outermostChildren.map (Value.substDecl T_d αs τs) := by
  cases g with
  | var a => exact absurd rfl (hv a)
  | cons U n τs₀ υs => simp [Value.substDecl, Value.outermostChildren]
  | fnPtr => simp [Value.substDecl, Value.outermostChildren]
  | lit => simp [Value.substDecl, Value.outermostChildren]
  | tuple => simp [Value.substDecl, Value.outermostChildren]
  | mutBorrow => simp [Value.substDecl, Value.outermostChildren]
  | shrBorrow => simp [Value.substDecl, Value.outermostChildren]
  | mutLoan => simp [Value.substDecl, Value.outermostChildren]
  | shrLoan => simp [Value.substDecl, Value.outermostChildren]
  | resBorrow => simp [Value.substDecl, Value.outermostChildren]
  | resLoan => simp [Value.substDecl, Value.outermostChildren]
  | box => simp [Value.substDecl, Value.outermostChildren]
  | adt => simp [Value.substDecl, Value.outermostChildren]
  | bot => simp [Value.substDecl, Value.outermostChildren]
  | symbolic => simp [Value.substDecl, Value.outermostChildren]
  | ifThenElse => simp [Value.substDecl, Value.outermostChildren]

/-- Lifetime arguments instantiated into optional free lifetimes were optional free
    lifetimes (a bound lifetime is left unchanged by the instantiation). -/
theorem LftVar.exists_ofOpt_of_map_substLftVar {T_d : TypeDecl} {αs₀ : List (Option Lifetime)} :
    ∀ {cs : List (Option LftVar)} {αs : List (Option Lifetime)},
      cs.map (T_d.substLftVar (αs₀.map LftVar.ofOpt)) = αs.map LftVar.ofOpt →
      ∃ cs₀ : List (Option Lifetime), cs = cs₀.map LftVar.ofOpt
  | [], _, _ => ⟨[], rfl⟩
  | c :: cs, αs, h => by
    cases αs with
    | nil => simp at h
    | cons a αs =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨cs₀, rfl⟩ := LftVar.exists_ofOpt_of_map_substLftVar h.2
      rcases c with _ | ⟨x | b⟩
      · exact ⟨none :: cs₀, rfl⟩
      · exact ⟨some x :: cs₀, rfl⟩
      · rcases a with _ | a
        · simp [TypeDecl.substLftVar, LftVar.ofOpt] at h
        · simp [TypeDecl.substLftVar, LftVar.ofOpt] at h

/-- **`Value.OutermostCS` is stable under instantiation** (nested ADT unfolding): the
    instantiated field of a declaration `U_d` at arguments occurring outermost in a type
    satisfying `Value.OutermostCS`. -/
theorem Value.OutermostCS.substDecl {D : DeclCtx} {Δ_U Δ : TyVarCtx} {U_d : TypeDecl}
    (βs : List (Option Lifetime)) {υs : List Value} (hυc : ∀ v ∈ υs, v.Closed)
    (hargs : ∀ a, TyVarCallable Δ_U a →
      ((U_d.tyArg υs a).getD (.var a)).Callable D Δ)
    (hυ : ∀ v ∈ υs, v.OutermostCS D Δ) :
    ∀ (N : Nat) (g : Value), g.size < N → g.OutermostCS D Δ_U →
      (g.substDecl U_d (βs.map LftVar.ofOpt) υs).OutermostCS D Δ
  | 0, _, hN, _ => absurd hN (Nat.not_lt_zero _)
  | N + 1, g, hN, hg => by
    by_cases hvar : ∃ a, g = .var a
    · obtain ⟨a, rfl⟩ := hvar
      simp only [Value.substDecl]
      cases ht : U_d.tyArg υs a with
      | some v => exact hυ v (TypeDecl.tyArg_some_mem ht)
      | none =>
        refine Value.OutermostCS.of_children ⟨fun _ _ _ _ he => ?_, fun _ _ _ _ he => ?_⟩
          (fun c hc => ?_)
        · cases he
        · cases he
        · simp [Value.outermostChildren] at hc
    · have hv : ∀ a, g ≠ .var a := fun a he => hvar ⟨a, he⟩
      refine Value.OutermostCS.of_children ⟨fun n C τs τ' he => ?_,
        fun T' T'_d αs τs' he hd l hl hc => ?_⟩ (fun c hc => ?_)
      · cases g with
        | fnPtr n₀ C₀ τs₀ τ₀ =>
          exact hg.fnPtr.substDecl βs hυc hargs
        | var a => exact absurd rfl (hv a)
        | lit => simp [Value.substDecl] at he
        | tuple => simp [Value.substDecl] at he
        | mutBorrow => simp [Value.substDecl] at he
        | shrBorrow => simp [Value.substDecl] at he
        | mutLoan => simp [Value.substDecl] at he
        | shrLoan => simp [Value.substDecl] at he
        | resBorrow => simp [Value.substDecl] at he
        | resLoan => simp [Value.substDecl] at he
        | box => simp [Value.substDecl] at he
        | adt => simp [Value.substDecl] at he
        | cons => simp [Value.substDecl] at he
        | bot => simp [Value.substDecl] at he
        | symbolic => simp [Value.substDecl] at he
        | ifThenElse => simp [Value.substDecl] at he
      · cases g with
        | adt U cs ws =>
          simp only [Value.substDecl, Value.adt.injEq] at he
          obtain ⟨rfl, hcs, rfl⟩ := he
          obtain ⟨cs₀, rfl⟩ := LftVar.exists_ofOpt_of_map_substLftVar hcs
          have hl' : l < ws.length := by simpa using hl
          simp only [List.getElem_map]
          exact (hg.adt hd hl' hc).substDecl βs hυc hargs
        | var a => exact absurd rfl (hv a)
        | lit => simp [Value.substDecl] at he
        | tuple => simp [Value.substDecl] at he
        | mutBorrow => simp [Value.substDecl] at he
        | shrBorrow => simp [Value.substDecl] at he
        | mutLoan => simp [Value.substDecl] at he
        | shrLoan => simp [Value.substDecl] at he
        | resBorrow => simp [Value.substDecl] at he
        | resLoan => simp [Value.substDecl] at he
        | box => simp [Value.substDecl] at he
        | fnPtr => simp [Value.substDecl] at he
        | cons => simp [Value.substDecl] at he
        | bot => simp [Value.substDecl] at he
        | symbolic => simp [Value.substDecl] at he
        | ifThenElse => simp [Value.substDecl] at he
      · rw [Value.outermostChildren_substDecl hv] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        exact Value.OutermostCS.substDecl βs hυc hargs hυ N c₀
          (by have := Value.size_lt_of_mem_outermostChildren hc₀; omega) (hg.child hc₀)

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

theorem TypeDecl.fieldTypes_sharedSubtype {D : DeclCtx} [CoreRD D] {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hcons : T_d.Consistent) (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SharedSubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ τs'[j].Callable D Δ)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ) :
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
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.tyVarCtx :=
    hctors _ (TypeDecl.ctor_mem hn) k hk
  have hsh : VarSharedHyp D Δ Γ T_d τs τs' ((T_d.ctor n).fields[k]'hk).tyvars :=
    fun j hj _ => TypeDecl.tyArg_bridgeShared hcons.2.2.2.2.1 hlenτ hτ j hj
  exact (hwf.substDeclShared hwff.toCS.outermostCS
    hok.shape (TypeDecl.lftArg_bridge hcons.2.2.2.1 hlenα hα) hsh
    (SubstWfOkC.of_positional hcons.2.2.2.2.1 hok hlenτ hcall hargs hargs') hwff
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
