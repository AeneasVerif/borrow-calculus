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

  Subtype-Adt compares the arguments at `Call` parameters in the `fnptr` mode
  (`TypeDecl.adtMode`), so the hypotheses on the type arguments (`VarSubHyp`,
  `VarSharedHyp`) are taken in those modes, and the instantiated type must only compare
  `Call`-marked type variables in the `fnptr` mode (`TypeDecl.WfCall` at the fields,
  `TypeDecl.callVars`).
-/
module

public import BorrowCheck.BC.FunDeclWellFormed
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.TyVars
public import BorrowCheck.BC.Proofs.SubtypeToShared
public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.VarianceFnPtr
public import BorrowCheck.BC.Proofs.SubstDeclOpen
public import BorrowCheck.BC.Proofs.FnPtrRStable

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
theorem SubtypeV.mono {Γ Γ' : LftCtx} {p : Variance} {a b : Ty}
    (hΓ : Ctx.Le Γ Γ') (h : SubtypeV D Δ Γ p a b) :
    SubtypeV D Δ Γ' p a b := by
  cases h with
  | covariant h => exact .covariant (h.mono hΓ)
  | contravariant h => exact .contravariant (h.mono hΓ)
  | invariant h₀ h₁ => exact .invariant (h₀.mono hΓ) (h₁.mono hΓ)

/-- Variance-indexed shared subtyping is preserved by context weakening. -/
theorem SharedSubtypeV.mono {Γ Γ' : LftCtx} {p : Variance} {a b : Ty}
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
    {p q : Variance} {τ τ' : Ty}
    (hpq : p ≤ q) (h : SubtypeV D Δ Γ q τ τ') : SubtypeV D Δ Γ p τ τ' := by
  rcases Variance.le_elim hpq with rfl | rfl
  · cases h with
    | invariant h₀ h₁ =>
        cases p
        · exact .covariant h₀
        · exact .contravariant h₁
        · exact .invariant h₀ h₁
  · exact h

theorem SharedSubtypeV.of_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {τ τ' : Ty}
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

/-! ### Building a variance-indexed comparison out of composed premises

The premises of `Subtype-Adt` compare the `i`-th argument at the variance
declared for the `i`-th binder of the ADT. To conclude
`subtype(𝒟, Δ, Γ, p, Υ⟨…⟩, Υ⟨…⟩)` it is therefore enough to have each argument
compared at `compose(p, declared variance)`. -/

theorem SubtypeV.out_cov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Ty}
    (h : SubtypeV D Δ Γ .covariant τ τ') : Subtype D Δ Γ ∅ τ τ' := by
  cases h with | covariant h₀ => exact h₀

theorem SubtypeV.out_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Ty}
    (h : SubtypeV D Δ Γ .contravariant τ τ') : Subtype D Δ Γ ∅ τ' τ := by
  cases h with | contravariant h₀ => exact h₀

theorem SharedSubtypeV.out_cov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Ty}
    (h : SharedSubtypeV D Δ Γ .covariant τ τ') : SharedSubtype D Δ Γ τ τ' := by
  cases h with | covariant h₀ => exact h₀

theorem SharedSubtypeV.out_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Ty}
    (h : SharedSubtypeV D Δ Γ .contravariant τ τ') : SharedSubtype D Δ Γ τ' τ := by
  cases h with | contravariant h₀ => exact h₀

theorem SharedSubtypeV.out_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Ty}
    (h : SharedSubtypeV D Δ Γ .invariant τ τ') :
    SharedSubtype D Δ Γ τ τ' ∧ SharedSubtype D Δ Γ τ' τ := by
  cases h with | invariant h₀ h₁ => exact ⟨h₀, h₁⟩

/-! ### Variance-indexed versions of the congruence rules

Each of these is the variance-indexed reading of one subtyping rule. The variance
at which a *lifetime* premise has to be supplied is the composition of the
polarity with the variance of the position: `p` for the lifetime of a borrow
(covariant) and `reverse(p)` for the lifetime of a loan (contravariant). -/

theorem SubtypeV.botV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Ty} (hc : Compat D a b) :
    SubtypeV D Δ Γ p (.bot a) (.bot b) :=
  SubtypeV.of_both
    (.botOld rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl hc)) nofun)
    (.botOld rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl (Compat.symm hc))) nofun)

private theorem SubtypeV.refl_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ : Ty} : SubtypeV D Δ Γ p τ τ :=
  SubtypeV.of_both (.refl) (.refl)

private theorem SharedSubtypeV.refl_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ : Ty} : SharedSubtypeV D Δ Γ p τ τ :=
  SharedSubtypeV.of_both (.refl) (.refl)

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

/-- The `Call`-marked type variables of a declaration (proof-only). -/
def TypeDecl.callVars (T_d : TypeDecl) : Set String :=
  { a | ∃ j, ∃ hj : j < T_d.typeVars.length, (T_d.typeVars[j]).name = a ∧
      T_d.varIsCall j = true }

/-- The binder-indexed hypothesis on the type arguments of the type variables in `X`, in
    the modes of Subtype-Adt at mode `m` (`fnptr` at the `Call` type variables). -/
def VarHyp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl) (m : SubtypeMode)
    (τs τs' : List Ty) (X : Finset String) : Prop :=
  ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ X →
    SubtypeMV D Δ Γ (T_d.adtMode j m) (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))

/-- `VarHyp` in the shared mode. -/
abbrev VarSharedHyp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (τs τs' : List Ty) (X : Finset String) : Prop :=
  VarHyp D Δ Γ T_d .shared τs τs' X

/-- `VarHyp` in the regular mode. -/
abbrev VarSubHyp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (τs τs' : List Ty) (X : Finset String) : Prop :=
  VarHyp D Δ Γ T_d .regular τs τs' X

theorem VarSharedHyp.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Ty} {X Y : Finset String} (h : VarSharedHyp D Δ Γ T_d τs τs' X)
    (hXY : Y ⊆ X) : VarSharedHyp D Δ Γ T_d τs τs' Y :=
  fun j hj hm => h j hj (hXY hm)

theorem VarSubHyp.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Ty} {X Y : Finset String} (h : VarSubHyp D Δ Γ T_d τs τs' X)
    (hXY : Y ⊆ X) : VarSubHyp D Δ Γ T_d τs τs' Y :=
  fun j hj hm => h j hj (hXY hm)

/-- Variance soundness in mode `m`: instantiating `τ` with type arguments related in the
    modes of Subtype-Adt at `m` is monotone. -/
def SubstDeclStmtM (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (m : SubtypeMode) (p : Variance) (τ : Ty) : Prop :=
  ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Ty},
    τs.map Ty.shape = τs'.map Ty.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    VarHyp D Δ Γ T_d m τs τs' τ.typeVars →
    SubstWfOkC D T_d Δ τs τs' →
    τ.WellFormed D T_d.tyVarCtx →
    τ.ArityOk D →
    τ.noEmptyLifetime →
    SubtypeMV D Δ Γ m p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs')

/-- The shared half of variance soundness: instantiating `τ` with type
    arguments related by shared subtyping is monotone. -/
def SubstDeclSharedStmt (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (p : Variance) (τ : Ty) : Prop :=
  ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Ty},
    τs.map Ty.shape = τs'.map Ty.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    VarSharedHyp D Δ Γ T_d τs τs' τ.typeVars →
    SubstWfOkC D T_d Δ τs τs' →
    τ.WellFormed D T_d.tyVarCtx →
    τ.ArityOk D →
    τ.noEmptyLifetime →
    SharedSubtypeV D Δ Γ p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs')

/-- The regular half of variance soundness: the type variables of `τ` must be
    related by regular subtyping. -/
def SubstDeclStmt (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (p : Variance) (τ : Ty) : Prop :=
  ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Ty},
    τs.map Ty.shape = τs'.map Ty.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    VarSubHyp D Δ Γ T_d τs τs' τ.typeVars →
    VarSharedHyp D Δ Γ T_d τs τs' τ.typeVars →
    SubstWfOkC D T_d Δ τs τs' →
    τ.WellFormed D T_d.tyVarCtx →
    τ.ArityOk D →
    τ.noEmptyLifetime →
    SubtypeV D Δ Γ p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs')

/-- A lifetime of a declared type at a position of polarity `q` is compared at
    `q` by the instantiations of the header: it is empty, not a binder of `T_d`
    (both instantiations send it to `∅`), or a binder whose declared variance
    accommodates `q`. -/
theorem LftVariance.lftComp {Γ : LftCtx} {T_d : TypeDecl} {α : Option Lifetime}
    {q : Variance} {αs αs' : List (Option Lifetime)} (h : LftVariance T_d α q)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) :
    LftComp Γ q (α.bind (T_d.lftArg αs)) (α.bind (T_d.lftArg αs')) := by
  rcases α with _ | a
  · exact LftComp.refl_self
  · simp only [LftVariance] at h
    rcases h with ha | ⟨i, hi, var, hname, hle⟩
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
    · have h' := hα i hi
      simp only [hname] at h'
      simp only [Option.bind_some]
      exact LftComp.of_le hle h'

/-! ### Modes of the variance-indexed comparisons -/

/-- Mode monotonicity of the variance-indexed comparisons (`SubtypeM.mode_mono`). -/
theorem SubtypeMV.mode_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m₀ m : SubtypeMode}
    {p : Variance} {τ τ' : Ty} (h : SubtypeMV D Δ Γ m₀ p τ τ') (hm : m₀.Le m) :
    SubtypeMV D Δ Γ m p τ τ' := by
  cases h with
  | covariant h => exact .covariant (h.mode_mono hm)
  | contravariant h => exact .contravariant (h.mode_mono hm)
  | invariant h h' => exact .invariant (h.mode_mono hm) (h'.mode_mono hm)

theorem SubtypeMode.Le.refl : (m : SubtypeMode) → m.Le m
  | .fnptr => trivial
  | .regular => trivial
  | .shared => trivial

/-- The mode under a shared borrow is at least the current one. -/
theorem SubtypeMode.le_share : (m : SubtypeMode) → m.Le m.share
  | .fnptr => trivial
  | .regular => trivial
  | .shared => trivial

/-- The mode of an ADT argument is at most the mode of the comparison. -/
theorem TypeDecl.adtMode_le (T_d : TypeDecl) (j : Nat) (m : SubtypeMode) :
    (T_d.adtMode j m).Le m := by
  unfold TypeDecl.adtMode
  by_cases hc : T_d.varIsCall j = true
  · rw [ite_eq_left hc]
    trivial
  · rw [ite_eq_right hc]
    exact SubtypeMode.Le.refl m

/-- A Subtype-Adt argument premise, read in the mode of the comparison. -/
theorem SubtypeMV.of_adtMode {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {j : Nat} {m : SubtypeMode} {p : Variance} {τ τ' : Ty}
    (h : SubtypeMV D Δ Γ (T_d.adtMode j m) p τ τ') : SubtypeMV D Δ Γ m p τ τ' :=
  h.mode_mono (T_d.adtMode_le j m)

/-- A Subtype-Adt argument premise at a `Call` parameter is in the `fnptr` mode. -/
theorem SubtypeMV.fnptr_of_adtMode {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {j : Nat} {m : SubtypeMode} {p : Variance} {τ τ' : Ty}
    (hc : T_d.varIsCall j = true) (h : SubtypeMV D Δ Γ (T_d.adtMode j m) p τ τ') :
    SubtypeMV D Δ Γ .fnptr p τ τ' := by
  unfold TypeDecl.adtMode at h
  rwa [ite_eq_left hc] at h

/-- Reflexivity of `SubtypeMV`, in every mode and variance. -/
theorem SubtypeMV.refl_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode}
    {p : Variance} {τ : Ty} : SubtypeMV D Δ Γ m p τ τ := by
  cases p
  · exact .covariant (.refl)
  · exact .contravariant (.refl)
  · exact .invariant (.refl) (.refl)

/-- A type variable compared in the `fnptr` mode occurs in the type. -/
theorem Ty.InFnVars.mem_tyvars {D : DeclCtx} {τ : Ty} {a : String}
    (h : Ty.InFnVars D τ a) : a ∈ τ.typeVars := by
  induction h with
  | tuple hv hi _ ih =>
      subst hv
      simp only [Ty.typeVars, foldl_union_mem]
      exact .inr ⟨_, List.getElem_mem hi, ih⟩
  | box hv _ ih => subst hv; simpa only [Ty.typeVars] using ih
  | shrBorrow hv _ ih => subst hv; simpa only [Ty.typeVars] using ih
  | mutLoan hv _ ih => subst hv; simpa only [Ty.typeVars] using ih
  | shrLoan hv _ ih => subst hv; simpa only [Ty.typeVars] using ih
  | mutBorrowPromised hv _ ih =>
      subst hv; simp only [Ty.typeVars, Finset.mem_union]; exact .inl ih
  | mutBorrowCurrent hv _ ih =>
      subst hv; simp only [Ty.typeVars, Finset.mem_union]; exact .inr ih
  | resBorrowPromised hv _ ih =>
      subst hv; simp only [Ty.typeVars, Finset.mem_union]; exact .inl ih
  | resBorrowFuture hv _ ih =>
      subst hv; simp only [Ty.typeVars, Finset.mem_union]; exact .inr ih
  | resLoanPromised hv _ ih =>
      subst hv; simp only [Ty.typeVars, Finset.mem_union]; exact .inl (.inl ih)
  | resLoanCurrent hv _ ih =>
      subst hv; simp only [Ty.typeVars, Finset.mem_union]; exact .inl (.inr ih)
  | resLoanFuture hv _ ih =>
      subst hv; simp only [Ty.typeVars, Finset.mem_union]; exact .inr ih
  | ifThenElseLeft hv _ ih =>
      subst hv; simp only [Ty.typeVars, Finset.mem_union]; exact .inl ih
  | ifThenElseRight hv _ ih =>
      subst hv; simp only [Ty.typeVars, Finset.mem_union]; exact .inr ih
  | adtCall hv _ hj _ ha =>
      subst hv
      simp only [Ty.typeVars, foldl_union_mem]
      exact .inr ⟨_, List.getElem_mem hj, ha⟩
  | adtNotCall hv _ hj _ _ ih =>
      subst hv
      simp only [Ty.typeVars, foldl_union_mem]
      exact .inr ⟨_, List.getElem_mem hj, ih⟩
  | cons hv hk _ ih =>
      subst hv
      simp only [Ty.typeVars, foldl_union_mem]
      exact .inr ⟨_, List.getElem_mem hk, ih⟩
  | fnPtr hv ha => subst hv; exact ha
  | variants hv hn hk _ ih =>
      subst hv
      exact Ty.mem_typeVars_variants.mpr
        ⟨_, Variants.lookup_mem hn, _, List.getElem_mem hk, ih⟩

/-- A `Call`-marked name of a declaration with distinct type-variable names marks the
    type variable of that name. -/
theorem TypeDecl.call_of_mem_callVars {T_d : TypeDecl}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup) {j : Nat}
    (hj : j < T_d.typeVars.length) (h : (T_d.typeVars[j]).name ∈ T_d.callVars) :
    T_d.varIsCall j = true := by
  obtain ⟨j', hj', hname, hc⟩ := h
  have hjj : j' = j := by
    have hl : j' < (T_d.typeVars.map TyVarBinder.name).length := by simpa using hj'
    have hl' : j < (T_d.typeVars.map TyVarBinder.name).length := by simpa using hj
    exact (hnd.getElem_inj_iff (hi := hl) (hj := hl')).mp (by simpa using hname)
  subst hjj
  exact hc

/-! ### Variance-indexed congruences, in every mode -/

theorem SubtypeMV.covM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode}
    {a b : Ty} (h : SubtypeMV D Δ Γ m .covariant a b) : SubtypeM D Δ Γ ∅ m a b := by
  cases h with | covariant h => exact h

theorem SubtypeMV.contraM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode}
    {a b : Ty} (h : SubtypeMV D Δ Γ m .contravariant a b) : SubtypeM D Δ Γ ∅ m b a := by
  cases h with | contravariant h => exact h

theorem SubtypeMV.invM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode}
    {a b : Ty} (h : SubtypeMV D Δ Γ m .invariant a b) :
    SubtypeM D Δ Γ ∅ m a b ∧ SubtypeM D Δ Γ ∅ m b a := by
  cases h with | invariant h₀ h₁ => exact ⟨h₀, h₁⟩

theorem SubtypeMV.of_bothM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode}
    {p : Variance} {a b : Ty} (h₀ : SubtypeM D Δ Γ ∅ m a b) (h₁ : SubtypeM D Δ Γ ∅ m b a) :
    SubtypeMV D Δ Γ m p a b := by
  cases p
  · exact .covariant h₀
  · exact .contravariant h₁
  · exact .invariant h₀ h₁

theorem SubtypeMV.of_leM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode}
    {p q : Variance} {τ τ' : Ty} (hpq : p ≤ q) (h : SubtypeMV D Δ Γ m q τ τ') :
    SubtypeMV D Δ Γ m p τ τ' := by
  rcases Variance.le_elim hpq with rfl | rfl
  · cases h with
    | invariant h₀ h₁ =>
        cases p
        · exact .covariant h₀
        · exact .contravariant h₁
        · exact .invariant h₀ h₁
  · exact h

theorem SubtypeMV.of_reverseM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode}
    {p : Variance} {τ τ' : Ty} (h : SubtypeMV D Δ Γ m p.reverse τ τ') :
    SubtypeMV D Δ Γ m p τ' τ := by
  cases p
  · cases h with | contravariant h₀ => exact .covariant h₀
  · cases h with | covariant h₀ => exact .contravariant h₀
  · cases h with | invariant h₀ h₁ => exact .invariant h₁ h₀

private theorem SubtypeMV.tupleM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : SubtypeMode} {p : Variance} {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), SubtypeMV D Δ Γ m p τs[i] τs'[i]) :
    SubtypeMV D Δ Γ m p (.tuple τs) (.tuple τs') := by
  cases p
  · exact .covariant (.tuple rfl rfl hlen fun i hi => (h i hi).covM)
  · exact .contravariant
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).contraM)
  · exact .invariant (.tuple rfl rfl hlen fun i hi => (h i hi).invM.1)
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).invM.2)

private theorem SubtypeMV.boxM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : SubtypeMode} {p : Variance} {τ τ' : Ty} (h : SubtypeMV D Δ Γ m p τ τ') :
    SubtypeMV D Δ Γ m p (.box τ) (.box τ') := by
  cases p
  · exact .covariant (.box rfl rfl h.covM)
  · exact .contravariant (.box rfl rfl h.contraM)
  · exact .invariant (.box rfl rfl h.invM.1) (.box rfl rfl h.invM.2)

private theorem SubtypeMV.mutBorrowM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : SubtypeMode} {p : Variance} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Ty}
    (hlft : LftComp Γ p α β) (hp : SubtypeMV D Δ Γ m p.reverse τ_p τ'_p)
    (hc : SubtypeMV D Δ Γ m p τ_c τ'_c) :
    SubtypeMV D Δ Γ m p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p
  · exact .covariant (.mutBorrow rfl rfl hlft hp.contraM hc.covM.of_empty_alpha)
  · exact .contravariant (.mutBorrow rfl rfl hlft hp.covM hc.contraM.of_empty_alpha)
  · exact .invariant
      (.mutBorrow rfl rfl hlft.2 hp.invM.2 hc.invM.1.of_empty_alpha)
      (.mutBorrow rfl rfl hlft.1 hp.invM.1 hc.invM.2.of_empty_alpha)

private theorem SubtypeMV.shrBorrowM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : SubtypeMode} {p : Variance} {α β : Option Lifetime} {τ τ' : Ty}
    (hlft : LftComp Γ p α β) (h : SubtypeMV D Δ Γ m.share p τ τ') :
    SubtypeMV D Δ Γ m p (.shrBorrow α τ) (.shrBorrow β τ') := by
  cases p
  · exact .covariant (.shrBorrow rfl rfl hlft h.covM)
  · exact .contravariant (.shrBorrow rfl rfl hlft h.contraM)
  · exact .invariant (.shrBorrow rfl rfl hlft.2 h.invM.1)
      (.shrBorrow rfl rfl hlft.1 h.invM.2)

private theorem SubtypeMV.mutLoanM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : SubtypeMode} {p : Variance} {α β : Option Lifetime} {τ τ' : Ty}
    (hlft : LftComp Γ p.reverse α β) (h : SubtypeMV D Δ Γ m p τ τ') :
    SubtypeMV D Δ Γ m p (.mutLoan α τ) (.mutLoan β τ') := by
  cases p
  · exact .covariant (.mutLoan rfl rfl hlft h.covM)
  · exact .contravariant (.mutLoan rfl rfl hlft h.contraM)
  · exact .invariant (.mutLoan rfl rfl hlft.1 h.invM.1)
      (.mutLoan rfl rfl hlft.2 h.invM.2)

private theorem SubtypeMV.shrLoanM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : SubtypeMode} {p : Variance} {α β : Option Lifetime} {τ τ' : Ty}
    (hlft : LftComp Γ p.reverse α β) (h : SubtypeMV D Δ Γ m p τ τ') :
    SubtypeMV D Δ Γ m p (.shrLoan α τ) (.shrLoan β τ') := by
  cases p
  · exact .covariant (.shrLoan rfl rfl hlft h.covM.of_empty_alpha)
  · exact .contravariant (.shrLoan rfl rfl hlft h.contraM.of_empty_alpha)
  · exact .invariant (.shrLoan rfl rfl hlft.1 h.invM.1.of_empty_alpha)
      (.shrLoan rfl rfl hlft.2 h.invM.2.of_empty_alpha)

private theorem SubtypeMV.resBorrowM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : SubtypeMode} {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Ty}
    (hα : LftComp Γ p.reverse α α') (hβ : LftComp Γ p β β')
    (hp : SubtypeMV D Δ Γ m p τ_p τ'_p) (hf : SubtypeMV D Δ Γ m p.reverse τ_f τ'_f) :
    SubtypeMV D Δ Γ m p (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f) := by
  cases p with
  | covariant =>
      exact .covariant (.resBorrow rfl rfl hα hβ hp.covM.of_empty_alpha hf.contraM)
  | contravariant =>
      exact .contravariant (.resBorrow rfl rfl hα hβ hp.contraM.of_empty_alpha hf.covM)
  | invariant =>
      exact .invariant
        (.resBorrow rfl rfl hα.1 hβ.2 hp.invM.1.of_empty_alpha hf.invM.2)
        (.resBorrow rfl rfl hα.2 hβ.1 hp.invM.2.of_empty_alpha hf.invM.1)

private theorem SubtypeMV.resLoanM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : SubtypeMode} {p : Variance} {α α' β β' : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty}
    (hα : LftComp Γ p α α') (hβ : LftComp Γ p.reverse β β')
    (hp : SubtypeMV D Δ Γ m p.reverse τ_p τ'_p)
    (hc : SubtypeMV D Δ Γ m p τ_c τ'_c) (hf : SubtypeMV D Δ Γ m p τ_f τ'_f) :
    SubtypeMV D Δ Γ m p (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ'_p τ'_c β' τ'_f) := by
  cases p with
  | covariant =>
      exact .covariant (.resLoan rfl rfl hα hβ hp.contraM hc.covM.of_empty_alpha hf.covM)
  | contravariant =>
      exact .contravariant
        (.resLoan rfl rfl hα hβ hp.covM hc.contraM.of_empty_alpha hf.contraM)
  | invariant =>
      exact .invariant
        (.resLoan rfl rfl hα.2 hβ.1 hp.invM.2 hc.invM.1.of_empty_alpha hf.invM.1)
        (.resLoan rfl rfl hα.1 hβ.2 hp.invM.1 hc.invM.2.of_empty_alpha hf.invM.2)

private theorem SubtypeMV.consM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : SubtypeMode} {p : Variance} {U : String} {n : Nat} {τs τs' υs υs' : List Ty}
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), SubtypeMV D Δ Γ m p υs[k] υs'[k]) :
    SubtypeMV D Δ Γ m p (.cons U n τs υs) (.cons U n τs' υs') := by
  cases p with
  | covariant =>
      exact .covariant (.cons rfl rfl hlenτ hτ hlen fun k hk => (h k hk).covM)
  | contravariant =>
      exact .contravariant (.cons rfl rfl hlenτ.symm
        (fun j hj => (hτ j (by omega)).symm) hlen.symm
        fun k hk => (h k (by omega)).contraM)
  | invariant =>
      exact .invariant
        (.cons rfl rfl hlenτ hτ hlen fun k hk => (h k hk).invM.1)
        (.cons rfl rfl hlenτ.symm (fun j hj => (hτ j (by omega)).symm)
          hlen.symm fun k hk => (h k (by omega)).invM.2)

private theorem SubtypeMV.adtM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : SubtypeMode} {p : Variance} {U : String} {U_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hd : D.HasTypeDecl U U_d) (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ (p.compose (U_d.lftVariance i)) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMV D Δ Γ (U_d.adtMode j m) (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j]) :
    SubtypeMV D Δ Γ m p (.adt U (αs.map LftVar.ofOpt) τs)
      (.adt U (αs'.map LftVar.ofOpt) τs') := by
  cases p
  · exact .covariant (.adtOld rfl rfl hd hlenα hα hlenτ hτ)
  · refine .contravariant (.adtOld rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_)
    · intro i hi
      exact LftComp.of_reverse (hα i (by omega))
    · intro j hj
      exact SubtypeMV.of_reverseM (hτ j (by omega))
  · refine .invariant (.adtOld rfl rfl hd hlenα ?_ hlenτ ?_)
      (.adtOld rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_)
    · exact fun i hi => LftComp.of_le Variance.le_invariant (hα i hi)
    · exact fun j hj => SubtypeMV.of_leM Variance.le_invariant (hτ j hj)
    · exact fun i hi =>
        LftComp.of_reverse (p := U_d.lftVariance i)
          (LftComp.of_le Variance.le_invariant (hα i (by omega)))
    · exact fun j hj =>
        SubtypeMV.of_reverseM (p := U_d.tyVarVariance j)
          (SubtypeMV.of_leM Variance.le_invariant (hτ j (by omega)))

private theorem SubtypeMV.botM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : SubtypeMode} {p : Variance} {a b : Ty} (hc : Compat D a b) :
    SubtypeMV D Δ Γ m p (.bot a) (.bot b) :=
  SubtypeMV.of_bothM
    (.botOld rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl hc)) fun _ => ⟨a, rfl⟩)
    (.botOld rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl (Compat.symm hc))) fun _ => ⟨b, rfl⟩)

/-! ### The hypotheses on the type arguments -/

theorem VarHyp.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {m : SubtypeMode} {τs τs' : List Ty} {X Y : Finset String}
    (h : VarHyp D Δ Γ T_d m τs τs' X) (hXY : Y ⊆ X) : VarHyp D Δ Γ T_d m τs τs' Y :=
  fun j hj hm => h j hj (hXY hm)

/-- The hypotheses under a shared borrow. -/
theorem VarHyp.share {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {m : SubtypeMode} {τs τs' : List Ty} {X : Finset String}
    (h : VarHyp D Δ Γ T_d m τs τs' X) : VarHyp D Δ Γ T_d m.share τs τs' X := by
  intro j hj hm
  have h₀ := h j hj hm
  unfold TypeDecl.adtMode at h₀ ⊢
  by_cases hc : T_d.varIsCall j = true
  · rw [ite_eq_left hc] at h₀ ⊢
    exact h₀
  · rw [ite_eq_right hc] at h₀ ⊢
    exact h₀.mode_mono (SubtypeMode.le_share m)

/-- The hypotheses at `Call`-marked type variables are in the `fnptr` mode. -/
theorem VarHyp.fnptrOf {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {m : SubtypeMode} {τs τs' : List Ty} {X : Finset String}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup) (h : VarHyp D Δ Γ T_d m τs τs' X)
    (hX : ∀ a ∈ X, a ∈ T_d.callVars) : VarHyp D Δ Γ T_d .fnptr τs τs' X := by
  intro j hj hm
  rw [TypeDecl.adtMode_fnptr]
  exact SubtypeMV.fnptr_of_adtMode
    (TypeDecl.call_of_mem_callVars hnd hj (hX _ hm)) (h j hj hm)

/-! ### The induction -/

/-- Variance soundness at `τ`, for every context, declaration, polarity and mode
    (proof-only). -/
def SubstDeclAll (D : DeclCtx) (Δ : TyVarCtx) (τ : Ty) : Prop :=
  ∀ {Γ : LftCtx} {T_d : TypeDecl} {p : Variance}, WfVariance D p T_d τ →
    Ty.fnVars D τ ⊆ T_d.callVars → ∀ m : SubtypeMode, SubstDeclStmtM D Δ Γ T_d m p τ

/-- The comparisons of the opened components of a declared function pointer in the `fnptr`
    mode, in a context `Γ` extended by an opening `γ⃗` fresh for the arguments. -/
private theorem WfVariance.substDeclM_fnPtrAt {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    (IH : ∀ τ : Ty, τ.nodes < N → SubstDeclAll D Δ τ)
    {n : Nat} {C : List LftVarConstraint} {fs : List Ty} {f₀ : Ty}
    (hN : (Ty.fnPtr n C fs f₀).nodes < N + 1) {Γ : LftCtx} {T_d : TypeDecl}
    {p : Variance} (hwv : WfVariance D p T_d (.fnPtr n C fs f₀))
    (hfv : Ty.fnVars D (.fnPtr n C fs f₀) ⊆ T_d.callVars)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hs : τs.map Ty.shape = τs'.map Ty.shape)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτ : VarHyp D Δ Γ T_d .fnptr τs τs' (Ty.fnPtr n C fs f₀).typeVars)
    (hok : SubstWfOkC D T_d Δ τs τs')
    (hw : (Ty.fnPtr n C fs f₀).WellFormed D T_d.tyVarCtx)
    (ha : (Ty.fnPtr n C fs f₀).ArityOk D)
    (hne : (Ty.fnPtr n C fs f₀).noEmptyLifetime) :
    let L : Finset Lifetime := T_d.boundLifetimes ∪ (Ty.fnPtr n C fs f₀).fullLifetimes ∪
      (αs.filterMap id).toFinset ∪ (αs'.filterMap id).toFinset ∪
      (τs.flatMap (fun v => v.fullLifetimes.toList)).toFinset ∪
      (τs'.flatMap (fun v => v.fullLifetimes.toList)).toFinset
    ∀ γs, Fresh n γs (L ∪ Γ.lifetimes) →
      (∀ γ ∈ γs, γ ∉ T_d.boundLifetimes) ∧
      (∀ γ ∈ γs, γ ∉ (Ty.fnPtr n C fs f₀).fullLifetimes) ∧
      LftVarConstraint.Closed (LftVarConstraint.open (γs.map some) 0 C) ∧
      (∀ (C'' : List LftOptConstraint) c,
        c ∈ LftVarConstraint.openFree (γs.map some) C →
        LftComp (Γ.extend γs C'') p.reverse
            (c.shorter.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs γs)))
            (c.shorter.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs' γs))) ∧
          LftComp (Γ.extend γs C'') p
            (c.longer.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs γs)))
            (c.longer.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs' γs)))) ∧
      (∀ (C'' : List LftOptConstraint) k (hk : k < fs.length),
        SubtypeMV D Δ (Γ.extend γs C'') .fnptr p.reverse (fnFx T_d fs[k] γs αs τs)
          (fnFx T_d fs[k] γs αs' τs')) ∧
      (∀ (C'' : List LftOptConstraint),
        SubtypeMV D Δ (Γ.extend γs C'') .fnptr p (fnFx T_d f₀ γs αs τs)
          (fnFx T_d f₀ γs αs' τs')) := by
  simp only [Ty.nodes] at hN
  intro L
  simp only [Ty.ArityOk] at ha
  simp only [Ty.noEmptyLifetime] at hne
  have hsubF : ∀ k (hk : k < fs.length), fs[k].typeVars ⊆ (Ty.fnPtr n C fs f₀).typeVars :=
    fun k hk => by
      simp only [Ty.typeVars]
      exact fun x hx => Finset.mem_union_left _ (foldl_union_sub (List.getElem_mem hk) hx)
  have hsubR : f₀.typeVars ⊆ (Ty.fnPtr n C fs f₀).typeVars := by
    simp only [Ty.typeVars]
    exact Finset.subset_union_right
  intro γs hγ
  have hγT : ∀ γ ∈ γs, γ ∉ T_d.boundLifetimes := fun γ hb hm =>
    hγ.not_mem hb (by simp only [L, Finset.mem_union]; tauto)
  have hγP : ∀ γ ∈ γs, γ ∉ (Ty.fnPtr n C fs f₀).fullLifetimes := fun γ hb hm =>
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
  have hγτ : ∀ γ ∈ γs, ∀ v ∈ τs, γ ∉ v.fullLifetimes := fun γ hb v hv hm =>
    hγ.not_mem hb (by
      have : γ ∈ (τs.flatMap (fun v => v.fullLifetimes.toList)).toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, Finset.mem_toList.mpr hm⟩)
      simp only [L, Finset.mem_union]; tauto)
  have hγτ' : ∀ γ ∈ γs, ∀ v ∈ τs', γ ∉ v.fullLifetimes := fun γ hb v hv hm =>
    hγ.not_mem hb (by
      have : γ ∈ (τs'.flatMap (fun v => v.fullLifetimes.toList)).toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, Finset.mem_toList.mpr hm⟩)
      simp only [L, Finset.mem_union]; tauto)
  obtain ⟨hfs', hf₀', hcl', hC'⟩ := WfVariance.fnPtr_forall hwv (βs' := γs)
    (hγ.mono fun x hx => by
      simp only [L, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · tauto
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          (Ty.lifetimes_subset_fullLifetimes _ hx)))))))
  obtain ⟨-, hwfs, hwf₀⟩ := Ty.WellFormed.fnPtr_at hok.decls hw hγ.1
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
      rw [hget, TypeDecl.lftArg_extendArgsOpt, TypeDecl.lftArg_extendArgsOpt, ite_eq_left hb,
        ite_eq_left hb]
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
      simp only [ite_eq_right (hγT _ hmem), ite_eq_left hmem]
      exact LftComp.refl_self
  have hgetD : ∀ {ρs : List Ty}, (∀ γ ∈ γs, ∀ v ∈ ρs, γ ∉ v.fullLifetimes) →
      ∀ γ ∈ γs, ∀ a, γ ∉ ((T_d.tyArg ρs a).getD (.var a)).fullLifetimes := by
    intro ρs hρ γ hb a
    cases h : T_d.tyArg ρs a with
    | none => simp [Ty.fullLifetimes]
    | some v => simpa using hρ γ hb v (TypeDecl.tyArg_some_mem h)
  have hτE : ∀ (C'' : List LftOptConstraint),
      VarHyp D Δ (Γ.extend γs C'') (T_d.extendLfts γs) .fnptr τs τs'
        (Ty.fnPtr n C fs f₀).typeVars :=
    fun C'' j hj hm => (hτ j hj hm).weaken_extend (fun β hβ =>
      ⟨hγΓ β hβ, hgetD hγτ β hβ _, hgetD hγτ' β hβ _⟩) C''
  have ihc : ∀ (x : Ty) (q : Variance) (C'' : List LftOptConstraint), x.nodes < N →
      x.typeVars ⊆ (Ty.fnPtr n C fs f₀).typeVars →
      WfVariance D q T_d (x.open (γs.map some)) →
      (x.open (γs.map some)).WellFormed D T_d.tyVarCtx →
      x.ArityOk D → x.noEmptyLifetime →
      SubtypeMV D Δ (Γ.extend γs C'') .fnptr q (fnFx T_d x γs αs τs) (fnFx T_d x γs αs' τs') := by
    intro x q C'' hxN hxsub hxv hxw hxa hxe
    have hN' : (x.open (γs.map some)).nodes < N := by
      rw [Ty.nodes_openBody]; exact hxN
    have hxa' : (x.open (γs.map some)).ArityOk D :=
      (Ty.ArityOk.openLft_iff _ x 0).mpr hxa
    have hxe' : (x.open (γs.map some)).noEmptyLifetime :=
      Ty.noEmptyLifetime_openLft γs x 0 hxe
    have hfvx : Ty.fnVars D (x.open (γs.map some)) ⊆
        (T_d.extendLfts γs).callVars := by
      intro a ha'
      have hax : a ∈ x.typeVars := by
        have := Ty.InFnVars.mem_tyvars ha'
        rwa [Ty.typeVars_openLft_eq] at this
      exact hfv (Ty.InFnVars.fnPtr rfl (hxsub hax))
    have hokE : SubstWfOkC D (T_d.extendLfts γs) Δ τs τs' :=
      ⟨⟨hok.decls, hok.len, hok.len', hok.args, hok.args', hok.shape, hok.closed, hok.closed'⟩,
        hok.argsWF, hok.argsWF', hok.nodup⟩
    have hτx : VarHyp D Δ (Γ.extend γs C'') (T_d.extendLfts γs) .fnptr τs τs'
        (x.open (γs.map some)).typeVars :=
      (hτE C'').mono (by rw [Ty.typeVars_openLft_eq]; exact hxsub)
    exact IH _ hN' (Γ := Γ.extend γs C'')
      (WfVariance.extendLfts (γs := γs) _ _ (Nat.lt_succ_self _) hxv) hfvx .fnptr hs
      (hαE C'') hτx hokE hxw hxa' hxe'
  refine ⟨hγT, hγP, hcl', fun C'' c hc => ⟨LftVariance.lftComp (hC' c hc).1.extendLfts (hαE C''),
      LftVariance.lftComp (hC' c hc).2.extendLfts (hαE C'')⟩,
    fun C'' k hk => ihc fs[k] p.reverse C''
      (by have := Tys.nodes_getElem_le fs k hk; omega) (hsubF k hk) (hfs' k hk)
      (hwfs _ (List.getElem_mem hk)) (ha.1.get k hk) (hne.2.1 _ (List.getElem_mem hk)),
    fun C'' => ihc f₀ p C'' (by omega) hsubR hf₀' hwf₀ ha.2 hne.2.2⟩

/-- The function-pointer case of `WfVariance.substDeclM_nodes`. At a fresh `γ` the hypotheses
    on the arguments are transported along `replace_dead(Γ, γ, ·)` (the type variables of
    the pointer are `Call`-marked, so their hypotheses are in the `fnptr` mode, which is
    R-stable: `SubtypeMV.fnptr_replaceDead`), and the old-shape premises are obtained at the
    replaced arguments in `Γ.freshBelow γ`, in `T_d` extended by the other free lifetimes `η⃗`
    of the pointer (`WfVariance.substDeclM_fnPtrAt`); `SubtypeM.fnPtr_substDecl`
    concludes. -/
private theorem WfVariance.substDeclM_fnPtr {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    (IH : ∀ τ : Ty, τ.nodes < N → SubstDeclAll D Δ τ)
    {n : Nat} {C : List LftVarConstraint} {fs : List Ty} {f₀ : Ty}
    (hN : (Ty.fnPtr n C fs f₀).nodes < N + 1) {Γ : LftCtx} {T_d : TypeDecl}
    {p : Variance} (hwv : WfVariance D p T_d (.fnPtr n C fs f₀))
    (hfv : Ty.fnVars D (.fnPtr n C fs f₀) ⊆ T_d.callVars) (m : SubtypeMode) :
    SubstDeclStmtM D Δ Γ T_d m p (.fnPtr n C fs f₀) := by
  intro αs αs' τs τs' hs hα hτ hok hw ha hne
  -- the free lifetimes of the pointer outside the binders of `T_d`
  let ηs : List Lifetime := ((Ty.fnPtr n C fs f₀).fullLifetimes \ T_d.boundLifetimes).toList
  have hηT : ∀ η ∈ ηs, η ∉ T_d.boundLifetimes :=
    fun η hη => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hη)).2
  have hηP : ∀ η ∈ ηs, η ∈ (Ty.fnPtr n C fs f₀).fullLifetimes :=
    fun η hη => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hη)).1
  have hS : (Ty.fnPtr n C fs f₀).fullLifetimes ⊆ T_d.boundLifetimes ∪ ηs.toFinset := by
    intro x hx
    by_cases hb : x ∈ T_d.boundLifetimes
    · exact Finset.mem_union_left _ hb
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
        (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hx, hb⟩)))
  let L' : Finset Lifetime := T_d.boundLifetimes ∪ (Ty.fnPtr n C fs f₀).fullLifetimes ∪
    (αs.filterMap id).toFinset ∪ (αs'.filterMap id).toFinset ∪
    (τs.flatMap (fun v => v.fullLifetimes.toList)).toFinset ∪
    (τs'.flatMap (fun v => v.fullLifetimes.toList)).toFinset
  -- the replaced arguments at a fresh `γ`
  have hα₁ : ∀ γ, ∀ l (hl : l < (T_d.extendLfts ηs).lifetimes.length),
      LftComp (Γ.freshBelow γ) ((T_d.extendLfts ηs).lifetimes[l]).variance
        ((T_d.extendLfts ηs).lftArg (T_d.replArgs ηs (Γ.replaceDead γ) αs)
          ((T_d.extendLfts ηs).lifetimes[l]).name)
        ((T_d.extendLfts ηs).lftArg (T_d.replArgs ηs (Γ.replaceDead γ) αs')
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
  -- the hypotheses on the arguments, in the `fnptr` mode, along `replace_dead`
  have hτR : ∀ γ, γ ∉ Γ.live →
      VarHyp D Δ (Γ.freshBelow γ) (T_d.extendLfts ηs) .fnptr
        (τs.map (Ty.mapOptLifetimes (Γ.replaceDead γ)))
        (τs'.map (Ty.mapOptLifetimes (Γ.replaceDead γ))) (Ty.fnPtr n C fs f₀).typeVars := by
    intro γ hγ j hj hm
    have hj' : j < T_d.typeVars.length := hj
    have h₀ := SubtypeMV.fnptr_of_adtMode
      (TypeDecl.call_of_mem_callVars hok.nodup hj' (hfv (Ty.InFnVars.fnPtr rfl hm)))
      (hτ j hj' hm)
    rw [TypeDecl.adtMode_fnptr]
    show SubtypeMV D Δ (Γ.freshBelow γ) .fnptr (T_d.typeVars[j]).variance
      ((T_d.tyArg (τs.map (Ty.mapOptLifetimes (Γ.replaceDead γ)))
        (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg (τs'.map (Ty.mapOptLifetimes (Γ.replaceDead γ)))
        (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
    rw [TypeDecl.tyArg_map_ext, TypeDecl.tyArg_map_ext, Option.getD_map_mapOpt,
      Option.getD_map_mapOpt]
    have hwArg : ∀ vs : List Ty, (∀ v ∈ vs, v.WellFormed D Δ) →
        T_d.typeVars.length = vs.length →
        ((T_d.tyArg vs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)).WellFormed
          D Δ := by
      intro vs hvs hlen
      obtain ⟨v, hv⟩ := TypeDecl.tyArg_isSome_of_lt hj' hlen
      rw [hv]
      exact hvs v (TypeDecl.tyArg_some_mem hv)
    exact h₀.fnptr_replaceDead hok.decls (hwArg τs hok.argsWF hok.len)
      (hwArg τs' hok.argsWF' hok.len') hγ
  have hγL : ∀ {γ : Lifetime} {A B : Finset Lifetime}, γ ∉ L' ∪ Γ.lifetimes ∪ A ∪ B →
      γ ∉ L' ∪ Γ.lifetimes := fun h hm => h (by
    simp only [Finset.mem_union] at hm ⊢
    tauto)
  have hγlive : ∀ {γ : Lifetime}, γ ∉ L' ∪ Γ.lifetimes → γ ∉ Γ.live := fun h hm =>
    h (Finset.mem_union_right _ (LftCtx.live_sub_lifetimes _ _ hm))
  have GEN := fun (γ : Lifetime) (hγ : γ ∉ L' ∪ Γ.lifetimes) =>
    WfVariance.substDeclM_fnPtrAt IH hN (Γ := Γ.freshBelow γ) (T_d := T_d.extendLfts ηs)
      (WfVariance.extendLfts (γs := ηs) _ _ (Nat.lt_succ_self _) hwv) hfv
      (αs := T_d.replArgs ηs (Γ.replaceDead γ) αs) (αs' := T_d.replArgs ηs (Γ.replaceDead γ) αs')
      (by simp only [List.map_map, Function.comp_def, Ty.shape_mapOptLifetimes]; exact hs)
      (hα₁ γ) (hτR γ (hγlive hγ)) (hok.mapOpt (Γ.replaceDead γ) ηs) hw ha hne
  -- freshness of an opening for the replaced data
  have hL₁ : ∀ γ, ∀ x, x ∈ (T_d.extendLfts ηs).boundLifetimes ∪
            (Ty.fnPtr n C fs f₀).fullLifetimes ∪
            ((T_d.replArgs ηs (Γ.replaceDead γ) αs).filterMap id).toFinset ∪
            ((T_d.replArgs ηs (Γ.replaceDead γ) αs').filterMap id).toFinset ∪
            ((τs.map (Ty.mapOptLifetimes (Γ.replaceDead γ))).flatMap
              (fun v => v.fullLifetimes.toList)).toFinset ∪
            ((τs'.map (Ty.mapOptLifetimes (Γ.replaceDead γ))).flatMap
              (fun v => v.fullLifetimes.toList)).toFinset ∪ (Γ.freshBelow γ).lifetimes →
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
    · rcases Finset.mem_insert.mp (Ty.fullLifetimes_mapOpt_substDead_subset Γ γ v hx) with
        h | h
      · exact .inr (h ▸ hγΓ)
      · exact .inl (.inl (.inr ⟨v, hv, h⟩))
    · rcases Finset.mem_insert.mp (Ty.fullLifetimes_mapOpt_substDead_subset Γ γ v hx) with
        h | h
      · exact .inr (h ▸ hγΓ)
      · exact .inl (.inr ⟨v, hv, h⟩)
    · exact .inr hx
  have hfr : ∀ γ {γs : List Lifetime} {A B : Finset Lifetime},
      Fresh n γs (L' ∪ (Γ.freshBelow γ).lifetimes ∪ A ∪ B) →
      Fresh n γs ((T_d.extendLfts ηs).boundLifetimes ∪ (Ty.fnPtr n C fs f₀).fullLifetimes ∪
          ((T_d.replArgs ηs (Γ.replaceDead γ) αs).filterMap id).toFinset ∪
          ((T_d.replArgs ηs (Γ.replaceDead γ) αs').filterMap id).toFinset ∪
          ((τs.map (Ty.mapOptLifetimes (Γ.replaceDead γ))).flatMap
            (fun v => v.fullLifetimes.toList)).toFinset ∪
          ((τs'.map (Ty.mapOptLifetimes (Γ.replaceDead γ))).flatMap
            (fun v => v.fullLifetimes.toList)).toFinset ∪ (Γ.freshBelow γ).lifetimes) :=
    fun γ _ _ _ h => h.mono fun x hx => by
      have := hL₁ γ x hx
      simp only [Finset.mem_union] at this ⊢
      tauto
  cases p with
  | covariant =>
      refine .covariant (SubtypeM.fnPtr_substDecl L' hok.closed hok.closed' hS hne
        fun γ hγ γs hγs => ?_)
      obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ := GEN γ (hγL hγ) γs (hfr γ hγs)
      exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1, (hcmp _ c hc).2⟩,
        fun k hk => (ihfs _ k hk).contraM, (ihf₀ _).covM⟩
  | contravariant =>
      refine .contravariant (SubtypeM.fnPtr_substDecl L' hok.closed' hok.closed hS hne
        fun γ hγ γs hγs => ?_)
      obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ :=
        GEN γ (hγL hγ) γs (hfr γ hγs)
      exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1, (hcmp _ c hc).2⟩,
        fun k hk => (ihfs _ k hk).covM, (ihf₀ _).contraM⟩
  | invariant =>
      refine .invariant
        (SubtypeM.fnPtr_substDecl L' hok.closed hok.closed' hS hne fun γ hγ γs hγs => ?_)
        (SubtypeM.fnPtr_substDecl L' hok.closed' hok.closed hS hne fun γ hγ γs hγs => ?_)
      · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ := GEN γ (hγL hγ) γs (hfr γ hγs)
        exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1.1, (hcmp _ c hc).2.2⟩,
          fun k hk => (ihfs _ k hk).invM.2, (ihf₀ _).invM.1⟩
      · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ :=
          GEN γ (hγL hγ) γs (hfr γ hγs)
        exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1.2, (hcmp _ c hc).2.1⟩,
          fun k hk => (ihfs _ k hk).invM.1, (ihf₀ _).invM.2⟩

/-- Variance soundness, by induction on the number of nodes: the components of a function
    pointer are compared opened, at the extended declaration, and an opened component is not
    a subterm. -/
private theorem WfVariance.substDeclM_nodes {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (N : Nat) (τ : Ty), τ.nodes < N → SubstDeclAll D Δ τ := by
  intro N
  induction N with
  | zero => intro τ hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
  intro τ hN Γ T_d p h hfv m
  cases h with
  | lit heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ _ _
      simp only [Ty.substDecl]
      exact SubtypeMV.refl_self
  | bot heq =>
      subst heq
      intro _ _ _ _ _ _ _ hok hw _ _
      rw [Ty.WellFormed.bot_iff] at hw
      simp only [Ty.substDecl]
      exact SubtypeMV.botM (Ty.compat_substDecl hok.toSubstWfOk hw.toLayout.toBound)
  | @var _ _ _ a i hi heq hname hle =>
      subst heq hname
      intro _ _ _ _ _ _ hτ _ _ _ _
      simp only [Ty.substDecl]
      exact SubtypeMV.of_leM hle (SubtypeMV.of_adtMode (hτ i hi (by simp [Ty.typeVars])))
  | @tuple _ _ _ vs heq hvs =>
      subst heq
      simp only [Ty.nodes] at hN
      intro _ _ _ _ hs hα hτ hok hw ha hne
      rw [Ty.WellFormed.tuple_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      simp only [Ty.ArityOk] at ha
      simp only [Ty.substDecl]
      refine SubtypeMV.tupleM (by simp) fun i hi => ?_
      have hi' : i < vs.length := by simpa using hi
      simp only [List.getElem_map]
      exact IH vs[i] (by have := Tys.nodes_getElem_le vs i hi'; omega) (hvs i hi')
        (fun a ha' => hfv (Ty.InFnVars.tuple rfl hi' ha')) m hs hα
        (hτ.mono (Ty.typeVars_tuple_sub (List.getElem_mem hi'))) hok
        (hw vs[i] (List.getElem_mem hi')) (ha.get i hi') (hne _ (List.getElem_mem hi'))
  | @box _ _ _ v₀ heq hv₀ =>
      subst heq
      simp only [Ty.nodes] at hN
      intro _ _ _ _ hs hα hτ hok hw ha hne
      simp only [Ty.substDecl]
      rw [Ty.WellFormed.box_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      exact SubtypeMV.boxM (IH v₀ (by omega) hv₀
        (fun a ha' => hfv (Ty.InFnVars.box rfl ha')) m hs hα
        (hτ.mono (by simp only [Ty.typeVars]; rfl)) hok hw ha hne)
  | @mutBorrow _ _ _ ℓ τ_p τ_c heq hℓ hp hc =>
      subst heq
      simp only [Ty.nodes] at hN
      intro _ _ _ _ hs hα hτ hok hw ha hne
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      rw [Ty.WellFormed.mutBorrow_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      exact SubtypeMV.mutBorrowM (hℓ.lftComp hα)
        (IH τ_p (by omega) hp (fun a ha' => hfv (Ty.InFnVars.mutBorrowPromised rfl ha')) m
          hs hα (hτ.mono fun _ hm => by
            simp only [Ty.typeVars, Finset.mem_union]; exact .inl hm) hok hw.2.1 ha.1
          hne.2.1)
        (IH τ_c (by omega) hc (fun a ha' => hfv (Ty.InFnVars.mutBorrowCurrent rfl ha')) m
          hs hα (hτ.mono fun _ hm => by
            simp only [Ty.typeVars, Finset.mem_union]; exact .inr hm) hok hw.2.2.1 ha.2
          hne.2.2)
  | @shrBorrow _ _ _ ℓ τ₀ heq hℓ h₀ =>
      subst heq
      simp only [Ty.nodes] at hN
      intro _ _ _ _ hs hα hτ hok hw ha hne
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      rw [Ty.WellFormed.shrBorrow_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      exact SubtypeMV.shrBorrowM (hℓ.lftComp hα)
        (IH τ₀ (by omega) h₀ (fun a ha' => hfv (Ty.InFnVars.shrBorrow rfl ha')) m.share
          hs hα (hτ.share.mono (by simp only [Ty.typeVars]; rfl)) hok hw.1 ha hne.2)
  | @mutLoan _ _ _ ℓ τ₀ heq hℓ h₀ =>
      subst heq
      simp only [Ty.nodes] at hN
      intro _ _ _ _ hs hα hτ hok hw ha hne
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      rw [Ty.WellFormed.mutLoan_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      exact SubtypeMV.mutLoanM (hℓ.lftComp hα)
        (IH τ₀ (by omega) h₀ (fun a ha' => hfv (Ty.InFnVars.mutLoan rfl ha')) m
          hs hα (hτ.mono (by simp only [Ty.typeVars]; rfl)) hok hw.1 ha hne.2)
  | @shrLoan _ _ _ ℓ τ₀ heq hℓ h₀ =>
      subst heq
      simp only [Ty.nodes] at hN
      intro _ _ _ _ hs hα hτ hok hw ha hne
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      rw [Ty.WellFormed.shrLoan_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      exact SubtypeMV.shrLoanM (hℓ.lftComp hα)
        (IH τ₀ (by omega) h₀ (fun a ha' => hfv (Ty.InFnVars.shrLoan rfl ha')) m
          hs hα (hτ.mono (by simp only [Ty.typeVars]; rfl)) hok hw.1 ha hne.2)
  | @resBorrow _ _ _ ℓ ℓ' τ_p τ_f heq hℓ hℓ' hp hf =>
      subst heq
      simp only [Ty.nodes] at hN
      intro _ _ _ _ hs hα hτ hok hw ha hne
      rw [Ty.WellFormed.resBorrow_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      exact SubtypeMV.resBorrowM (hℓ.lftComp hα) (hℓ'.lftComp hα)
        (IH τ_p (by omega) hp (fun a ha' => hfv (Ty.InFnVars.resBorrowPromised rfl ha')) m
          hs hα (hτ.mono fun _ hm => by
            simp only [Ty.typeVars, Finset.mem_union]; exact .inl hm) hok hw.2.1 ha.1
          hne.2.2.1)
        (IH τ_f (by omega) hf (fun a ha' => hfv (Ty.InFnVars.resBorrowFuture rfl ha')) m
          hs hα (hτ.mono fun _ hm => by
            simp only [Ty.typeVars, Finset.mem_union]; exact .inr hm) hok hw.2.2.1 ha.2
          hne.2.2.2)
  | @resLoan _ _ _ ℓ ℓ' τ_p τ_c τ_f heq hℓ hℓ' hp hc hf =>
      subst heq
      simp only [Ty.nodes] at hN
      intro _ _ _ _ hs hα hτ hok hw ha hne
      rw [Ty.WellFormed.resLoan_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      exact SubtypeMV.resLoanM (hℓ.lftComp hα) (hℓ'.lftComp hα)
        (IH τ_p (by omega) hp (fun a ha' => hfv (Ty.InFnVars.resLoanPromised rfl ha')) m
          hs hα (hτ.mono fun _ hm => by
            simp only [Ty.typeVars, Finset.mem_union]; exact .inl (.inl hm)) hok hw.2.2.1
          ha.1 hne.2.2.1)
        (IH τ_c (by omega) hc (fun a ha' => hfv (Ty.InFnVars.resLoanCurrent rfl ha')) m
          hs hα (hτ.mono fun _ hm => by
            simp only [Ty.typeVars, Finset.mem_union]; exact .inl (.inr hm)) hok
          hw.2.2.2.1 ha.2.1 hne.2.2.2.1)
        (IH τ_f (by omega) hf (fun a ha' => hfv (Ty.InFnVars.resLoanFuture rfl ha')) m
          hs hα (hτ.mono fun _ hm => by
            simp only [Ty.typeVars, Finset.mem_union]; exact .inr hm) hok
          hw.2.2.2.2.1 ha.2.2 hne.2.2.2.2)
  | @adt _ _ _ U U_d as ts heq hd _ _ hlftarg hts =>
      subst heq
      simp only [Ty.nodes] at hN
      intro αs αs' τs τs' hs hα hτ hok hw ha hne
      rw [Ty.WellFormed.adt_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      simp only [Ty.ArityOk] at ha
      obtain ⟨⟨U_d', hd', _, _⟩, hwfArgs, -⟩ := hw
      have heq := hd.unique hd'
      subst U_d'
      obtain ⟨U_d', hd', _, hArityArgs⟩ := ha
      have heq := hd.unique hd'
      subst U_d'
      simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine SubtypeMV.adtM hd (by simp) ?_ (by simp) ?_
      · intro i hi
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact (hlftarg i hi).lftComp hα
      · intro j hj
        have hj' : j < ts.length := by simpa using hj
        simp only [List.getElem_map]
        have hsub := Ty.typeVars_adt_sub (T := U) (αs := as.map LftVar.ofOpt)
          (List.getElem_mem hj')
        by_cases hcj : U_d.varIsCall j = true
        · have hfvj : Ty.fnVars D ts[j] ⊆ T_d.callVars := fun a ha' =>
            hfv (Ty.InFnVars.adtCall rfl hd hj' hcj (Ty.InFnVars.mem_tyvars ha'))
          have hτj : VarHyp D Δ Γ T_d (U_d.adtMode j m) τs τs' ts[j].typeVars := by
            unfold TypeDecl.adtMode
            rw [ite_eq_left hcj]
            exact VarHyp.fnptrOf hok.nodup (hτ.mono hsub)
              (fun a ha' => hfv (Ty.InFnVars.adtCall rfl hd hj' hcj ha'))
          exact IH ts[j] (by have := Tys.nodes_getElem_le ts j hj'; omega) (hts j hj')
            hfvj (U_d.adtMode j m) hs hα hτj hok (hwfArgs ts[j] (List.getElem_mem hj'))
            (hArityArgs.get j hj') (hne.2 _ (List.getElem_mem hj'))
        · have hfvj : Ty.fnVars D ts[j] ⊆ T_d.callVars := fun a ha' =>
            hfv (Ty.InFnVars.adtNotCall rfl hd hj' hcj ha')
          have hτj : VarHyp D Δ Γ T_d (U_d.adtMode j m) τs τs' ts[j].typeVars := by
            unfold TypeDecl.adtMode
            rw [ite_eq_right hcj]
            exact hτ.mono hsub
          exact IH ts[j] (by have := Tys.nodes_getElem_le ts j hj'; omega) (hts j hj')
            hfvj (U_d.adtMode j m) hs hα hτj hok (hwfArgs ts[j] (List.getElem_mem hj'))
            (hArityArgs.get j hj') (hne.2 _ (List.getElem_mem hj'))
  | @cons _ _ _ _ _ _ υs heq hυs =>
      subst heq
      simp only [Ty.nodes] at hN
      intro _ _ _ _ hs hα hτ hok hw ha hne
      rw [Ty.WellFormed.cons_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      simp only [Ty.ArityOk] at ha
      obtain ⟨U_d, hd, harity, hArityArgs, hArityFields⟩ := ha
      simp only [Ty.substDecl]
      refine SubtypeMV.consM (by simp) ?_ (by simp) ?_
      · intro j hj
        simp only [List.getElem_map]
        exact Ty.compat_substDecl hok.toSubstWfOk
          (hw.1 _ (List.getElem_mem (by simpa using hj))).toLayout.toBound
      · intro k hk
        have hk' : k < υs.length := by simpa using hk
        simp only [List.getElem_map]
        exact IH υs[k] (by have := Tys.nodes_getElem_le υs k hk'; omega) (hυs k hk')
          (fun a ha' => hfv (Ty.InFnVars.cons rfl hk' ha')) m hs hα
          (hτ.mono (Ty.typeVars_cons_sub (List.getElem_mem hk'))) hok
          (hw.2.2 _ (List.getElem_mem hk')) (hArityFields.get k hk')
          (hne.2 _ (List.getElem_mem hk'))
  | @fnPtr _ _ _ n C fs f₀ βs₀ heq hfr₀ hfs hf₀ hcl₀ hC₀ =>
      subst heq
      exact WfVariance.substDeclM_fnPtr IH hN (.fnPtrOld rfl hfr₀ hfs hf₀ hcl₀ hC₀) hfv m

/-- **Variance soundness**, in every mode, for a type whose variables compared in the
    `fnptr` mode are `Call`-marked (`TypeDecl.WfCall` at the fields). -/
theorem WfVariance.substDeclM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {p : Variance} {τ : Ty}
    (h : WfVariance D p T_d τ) (hfv : Ty.fnVars D τ ⊆ T_d.callVars)
    (m : SubtypeMode) : SubstDeclStmtM D Δ Γ T_d m p τ :=
  WfVariance.substDeclM_nodes _ τ (Nat.lt_succ_self _) h hfv m

/-- **Variance soundness**, the shared and the regular half. -/
theorem WfVariance.substDeclBoth {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {p : Variance} {τ : Ty}
    (h : WfVariance D p T_d τ) (hfv : Ty.fnVars D τ ⊆ T_d.callVars) :
    SubstDeclSharedStmt D Δ Γ T_d p τ ∧ SubstDeclStmt D Δ Γ T_d p τ :=
  ⟨fun hs hα hsh hok hw ha hne => h.substDeclM hfv .shared hs hα hsh hok hw ha hne,
    fun hs hα hsub _ hok hw ha hne => h.substDeclM hfv .regular hs hα hsub hok hw ha hne⟩

/-- Variance soundness for shared subtyping. -/
theorem WfVariance.substDeclShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {p : Variance} {τ : Ty}
    (h : WfVariance D p T_d τ) (hfv : Ty.fnVars D τ ⊆ T_d.callVars) :
    SubstDeclSharedStmt D Δ Γ T_d p τ :=
  (h.substDeclBoth hfv).1

/-- Variance soundness for subtyping. -/
theorem WfVariance.substDecl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {p : Variance} {τ : Ty}
    (h : WfVariance D p T_d τ) (hfv : Ty.fnVars D τ ⊆ T_d.callVars) :
    ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Ty},
      τs.map Ty.shape = τs'.map Ty.shape →
      (∀ l (hl : l < T_d.lifetimes.length),
        LftComp Γ (T_d.lifetimes[l]).variance
          (T_d.lftArg αs (T_d.lifetimes[l]).name)
          (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
      (∀ j (hj : j < T_d.typeVars.length),
        SubtypeMV D Δ Γ (T_d.adtMode j .regular) (T_d.typeVars[j]).variance
          ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name))) →
      SubstWfOkC D T_d Δ τs τs' →
        τ.WellFormed D T_d.tyVarCtx →
      τ.ArityOk D →
      τ.noEmptyLifetime →
      SubtypeV D Δ Γ p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs') := by
  intro _ _ _ _ hs hα hτ hok hw ha hne
  exact h.substDeclM hfv .regular hs hα (fun j hj _ => hτ j hj) hok hw ha hne

/-! ### From positional to binder-indexed hypotheses

The subtyping rules compare the argument lists *positionally*, whereas
`Ty.substDecl` looks the arguments up *by binder name*. The two agree as soon
as the binder names are pairwise distinct, which is part of `TypeDecl.Consistent`. -/

/-- `SubstWfOkC` from `SubstWfOk` and the well-formedness of both argument lists. -/
theorem SubstWfOkC.of_positional {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {τs τs' : List Ty} (hok : SubstWfOk D T_d Δ τs τs')
    (hwf : ∀ v ∈ τs, v.WellFormed D Δ) (hwf' : ∀ v ∈ τs', v.WellFormed D Δ)
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup) :
    SubstWfOkC D T_d Δ τs τs' :=
  ⟨hok, hwf, hwf', hnd⟩

/-- A list of sets satisfying a pointwise condition, with a chosen set at index `i`. -/
private theorem exists_sets_at {τs : List Ty} (Q : Nat → Ty → Set String → Prop)
    (htot : ∀ j (hj : j < τs.length), ∃ B, Q j τs[j] B) {i : Nat} (hi : i < τs.length)
    {A : Set String} (hA : Q i τs[i] A) :
    ∃ As : List (Set String), ∃ hlen : As.length = τs.length,
      (∀ j (hj : j < τs.length), Q j τs[j] (As[j]'(hlen ▸ hj))) ∧ As[i]'(hlen ▸ hi) = A := by
  classical
  refine ⟨List.ofFn (fun j : Fin τs.length =>
      if j.1 = i then A else Classical.choose (htot j j.2)), by simp, fun j hj => ?_, by simp⟩
  simp only [List.getElem_ofFn]
  split
  · rename_i hji
    subst hji
    exact hA
  · exact Classical.choose_spec (htot j hj)

/-- The sets of `fn_vars` of the arguments of an ADT, at the `Call` parameters the type
    variables of the argument. -/
private def AdtFnVarsSets (D : DeclCtx) (T_d : TypeDecl) (j : Nat) (τ : Ty) (B : Set String) :
    Prop :=
  (T_d.varIsCall j = true → B = (τ.typeVars : Set String)) ∧
    (¬ T_d.varIsCall j = true → Ty.FnVars D τ B)

private theorem AdtFnVarsSets.exists {D : DeclCtx} {T_d : TypeDecl} (j : Nat) {τ : Ty}
    (h : ∃ A, Ty.FnVars D τ A) : ∃ B, AdtFnVarsSets D T_d j τ B := by
  by_cases hc : T_d.varIsCall j = true
  · exact ⟨_, fun _ => rfl, fun hn => absurd hc hn⟩
  · obtain ⟨A, hA⟩ := h
    exact ⟨A, fun hc' => absurd hc' hc, fun _ => hA⟩

/-- `fn_vars(𝒟, τ)` is defined for every well-formed type. -/
theorem Ty.FnVars.exists_of_wellFormed {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {τ : Ty}, τ.WellFormed D Δ → ∃ A, Ty.FnVars D τ A := by
  have hlist : ∀ τs : List Ty, (∀ τ ∈ τs, τ.WellFormed D Δ → ∃ A, Ty.FnVars D τ A) →
      (∀ τ ∈ τs, τ.WellFormed D Δ) →
      ∃ As : List (Set String), ∃ hlen : As.length = τs.length,
        ∀ j (hj : j < τs.length), Ty.FnVars D τs[j] (As[j]'(hlen ▸ hj)) := by
    intro τs ih hw
    refine ⟨List.ofFn (fun j : Fin τs.length =>
        Classical.choose (ih τs[j] (List.getElem_mem j.2) (hw _ (List.getElem_mem j.2)))),
      by simp, fun j hj => ?_⟩
    simp only [List.getElem_ofFn]
    exact Classical.choose_spec (ih τs[j] (List.getElem_mem hj) (hw _ (List.getElem_mem hj)))
  intro τ
  induction τ using Ty.induct with
  | lit => exact fun _ => ⟨_, .lit rfl rfl⟩
  | var => exact fun _ => ⟨_, .var rfl rfl⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hw
      obtain ⟨-, hwp, hwc, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hw
      obtain ⟨A_p, hp⟩ := ihp hwp
      obtain ⟨A_c, hc⟩ := ihc hwc
      exact ⟨_, .mutBorrow (α := LftVar.toFree? α) (by
        rw [LftVar.monadLift_eq_ofOpt, LftVar.Closed.ofOpt_toFree? hcl]) hp hc rfl⟩
  | mutLoan α τ ih =>
      intro hw
      obtain ⟨hwτ, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hw
      obtain ⟨A, h⟩ := ih hwτ
      exact ⟨A, .mutLoan (α := LftVar.toFree? α) (by
        rw [LftVar.monadLift_eq_ofOpt, LftVar.Closed.ofOpt_toFree? hcl]) h⟩
  | shrBorrow α τ ih =>
      intro hw
      obtain ⟨hwτ, hcl⟩ := Ty.WellFormed.shrBorrow_iff.mp hw
      obtain ⟨A, h⟩ := ih hwτ
      exact ⟨A, .shrBorrow (α := LftVar.toFree? α) (by
        rw [LftVar.monadLift_eq_ofOpt, LftVar.Closed.ofOpt_toFree? hcl]) h⟩
  | shrLoan α τ ih =>
      intro hw
      obtain ⟨hwτ, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hw
      obtain ⟨A, h⟩ := ih hwτ
      exact ⟨A, .shrLoan (α := LftVar.toFree? α) (by
        rw [LftVar.monadLift_eq_ofOpt, LftVar.Closed.ofOpt_toFree? hcl]) h⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro hw
      obtain ⟨-, hwp, hwf, hclα, hclβ⟩ := Ty.WellFormed.resBorrow_iff.mp hw
      obtain ⟨A_p, hp⟩ := ihp hwp
      obtain ⟨A_f, hf⟩ := ihf hwf
      exact ⟨_, .resBorrow (α := LftVar.toFree? α) (β := LftVar.toFree? β)
        (by
          simp only [LftVar.monadLift_eq_ofOpt, LftVar.Closed.ofOpt_toFree? hclα,
            LftVar.Closed.ofOpt_toFree? hclβ]) hp hf rfl⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro hw
      obtain ⟨-, -, hwp, hwc, hwf, hclα, hclβ⟩ := Ty.WellFormed.resLoan_iff.mp hw
      obtain ⟨A_p, hp⟩ := ihp hwp
      obtain ⟨A_c, hc⟩ := ihc hwc
      obtain ⟨A_f, hf⟩ := ihf hwf
      exact ⟨_, .resLoan (α := LftVar.toFree? α) (β := LftVar.toFree? β)
        (by
          simp only [LftVar.monadLift_eq_ofOpt, LftVar.Closed.ofOpt_toFree? hclα,
            LftVar.Closed.ofOpt_toFree? hclβ]) hp hc hf rfl⟩
  | box τ ih =>
      intro hw
      obtain ⟨A, h⟩ := ih (Ty.WellFormed.box_iff.mp hw)
      exact ⟨A, .box rfl h⟩
  | tuple τs ih =>
      intro hw
      obtain ⟨As, hlen, hAs⟩ := hlist τs ih (Ty.WellFormed.tuple_iff.mp hw)
      exact ⟨_, .tuple rfl hlen hAs rfl⟩
  | adt T αs τs ih =>
      intro hw
      obtain ⟨⟨T_d, hd, -, -⟩, hwτs, hcl⟩ := Ty.WellFormed.adt_iff.mp hw
      classical
      obtain ⟨As, hlen, hAs⟩ : ∃ As : List (Set String), ∃ hlen : As.length = τs.length,
          ∀ j (hj : j < τs.length), AdtFnVarsSets D T_d j τs[j] (As[j]'(hlen ▸ hj)) := by
        refine ⟨List.ofFn (fun j : Fin τs.length => Classical.choose (AdtFnVarsSets.exists
            (T_d := T_d) j.1 (ih τs[j] (List.getElem_mem j.2) (hwτs _ (List.getElem_mem j.2))))),
          by simp, fun j hj => ?_⟩
        simp only [List.getElem_ofFn]
        exact Classical.choose_spec (AdtFnVarsSets.exists (T_d := T_d) j
          (ih τs[j] (List.getElem_mem hj) (hwτs _ (List.getElem_mem hj))))
      rw [← LftVar.map_ofOpt_toFree?_of_closed hcl]
      exact ⟨_, .adt rfl hd hlen (fun j hj => (hAs j hj).1) (fun j hj => (hAs j hj).2) rfl⟩
  | cons T n τs υs _ ihυ =>
      intro hw
      obtain ⟨-, -, hwυs⟩ := Ty.WellFormed.cons_iff.mp hw
      obtain ⟨As, hlen, hAs⟩ := hlist υs ihυ hwυs
      exact ⟨_, .cons rfl hlen hAs rfl⟩
  | bot => exact fun _ => ⟨_, .bot rfl rfl⟩
  | fnPtr n C τs τ _ _ => exact fun _ => ⟨_, .fnPtr rfl rfl⟩
  | symbolic => exact fun _ => ⟨_, .symbolic rfl rfl⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hw
      obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormed.ifThenElse_iff.mp hw
      obtain ⟨A₀, h₀⟩ := ih₀ hw₀
      obtain ⟨A₁, h₁⟩ := ih₁ hw₁
      exact ⟨_, .ifThenElse rfl h₀ h₁ rfl⟩
  | variants T τs V _ ihV =>
      intro hw
      obtain ⟨-, hwυ⟩ := hw.variants_inv
      classical
      have hex : ∀ n υs (h : Variants.lookup V n = some υs) k (hk : k < υs.length),
          ∃ A, Ty.FnVars D υs[k] A := fun n υs h k hk =>
        ihV υs (Variants.lookup_mem h) _ (List.getElem_mem hk) (hwυ n υs h k hk)
      refine ⟨_, .variants (As := fun n υs h => List.ofFn (fun k : Fin υs.length =>
          Classical.choose (hex n υs h k k.2))) rfl (fun n υs h => by simp)
        (fun n υs h k hk _ => ?_) rfl⟩
      simp only [List.getElem_ofFn]
      exact Classical.choose_spec (hex n υs h k hk)

/-- The well-formed callability conditions of a declared type. -/
theorem DeclCtx.WellFormed.wfCall {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) : T_d.WfCall D :=
  (hD.typeDecl hd).2.2.2.2.2.2.1

/-- A variable of `Ty.fnVars D τ` belongs to a `fn_vars(𝒟, τ)` set, for a well-formed
    `τ`. -/
theorem Ty.InFnVars.exists_FnVars {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty} {a : String}
    (h : Ty.InFnVars D τ a) (hw : τ.WellFormed D Δ) :
    ∃ A, Ty.FnVars D τ A ∧ a ∈ A := by
  revert hw
  induction h with
  | @tuple v a τs i he hi _ ih =>
      intro hw
      subst he
      have hwτs := Ty.WellFormed.tuple_iff.mp hw
      obtain ⟨A_i, hA_i, ha⟩ := ih (hwτs _ (List.getElem_mem hi))
      obtain ⟨As, hlen, hAs, hAi⟩ := exists_sets_at (fun _ τ B => Ty.FnVars D τ B)
        (fun j hj => Ty.FnVars.exists_of_wellFormed (hwτs _ (List.getElem_mem hj))) hi hA_i
      exact ⟨_, .tuple rfl hlen hAs rfl, Set.mem_iUnion.mpr ⟨⟨i, hlen ▸ hi⟩, hAi ▸ ha⟩⟩
  | box he _ ih =>
      intro hw
      subst he
      obtain ⟨A, hA, ha⟩ := ih (Ty.WellFormed.box_iff.mp hw)
      exact ⟨A, .box rfl hA, ha⟩
  | shrBorrow he _ ih =>
      intro hw
      subst he
      obtain ⟨A, hA, ha⟩ := ih (Ty.WellFormed.shrBorrow_iff.mp hw).1
      exact ⟨A, .shrBorrow rfl hA, ha⟩
  | mutLoan he _ ih =>
      intro hw
      subst he
      obtain ⟨A, hA, ha⟩ := ih (Ty.WellFormed.mutLoan_iff.mp hw).1
      exact ⟨A, .mutLoan rfl hA, ha⟩
  | shrLoan he _ ih =>
      intro hw
      subst he
      obtain ⟨A, hA, ha⟩ := ih (Ty.WellFormed.shrLoan_iff.mp hw).1
      exact ⟨A, .shrLoan rfl hA, ha⟩
  | mutBorrowPromised he _ ih =>
      intro hw
      subst he
      obtain ⟨-, hwp, hwc, -⟩ := Ty.WellFormed.mutBorrow_iff.mp hw
      obtain ⟨A_p, hp, ha⟩ := ih hwp
      obtain ⟨A_c, hc⟩ := Ty.FnVars.exists_of_wellFormed hwc
      exact ⟨_, .mutBorrow rfl hp hc rfl, Or.inl ha⟩
  | mutBorrowCurrent he _ ih =>
      intro hw
      subst he
      obtain ⟨-, hwp, hwc, -⟩ := Ty.WellFormed.mutBorrow_iff.mp hw
      obtain ⟨A_p, hp⟩ := Ty.FnVars.exists_of_wellFormed hwp
      obtain ⟨A_c, hc, ha⟩ := ih hwc
      exact ⟨_, .mutBorrow rfl hp hc rfl, Or.inr ha⟩
  | resBorrowPromised he _ ih =>
      intro hw
      subst he
      obtain ⟨-, hwp, hwf, -, -⟩ := Ty.WellFormed.resBorrow_iff.mp hw
      obtain ⟨A_p, hp, ha⟩ := ih hwp
      obtain ⟨A_f, hf⟩ := Ty.FnVars.exists_of_wellFormed hwf
      exact ⟨_, .resBorrow rfl hp hf rfl, Or.inl ha⟩
  | resBorrowFuture he _ ih =>
      intro hw
      subst he
      obtain ⟨-, hwp, hwf, -, -⟩ := Ty.WellFormed.resBorrow_iff.mp hw
      obtain ⟨A_p, hp⟩ := Ty.FnVars.exists_of_wellFormed hwp
      obtain ⟨A_f, hf, ha⟩ := ih hwf
      exact ⟨_, .resBorrow rfl hp hf rfl, Or.inr ha⟩
  | resLoanPromised he _ ih =>
      intro hw
      subst he
      obtain ⟨-, -, hwp, hwc, hwf, -, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
      obtain ⟨A_p, hp, ha⟩ := ih hwp
      obtain ⟨A_c, hc⟩ := Ty.FnVars.exists_of_wellFormed hwc
      obtain ⟨A_f, hf⟩ := Ty.FnVars.exists_of_wellFormed hwf
      exact ⟨_, .resLoan rfl hp hc hf rfl, Or.inl (Or.inl ha)⟩
  | resLoanCurrent he _ ih =>
      intro hw
      subst he
      obtain ⟨-, -, hwp, hwc, hwf, -, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
      obtain ⟨A_p, hp⟩ := Ty.FnVars.exists_of_wellFormed hwp
      obtain ⟨A_c, hc, ha⟩ := ih hwc
      obtain ⟨A_f, hf⟩ := Ty.FnVars.exists_of_wellFormed hwf
      exact ⟨_, .resLoan rfl hp hc hf rfl, Or.inl (Or.inr ha)⟩
  | resLoanFuture he _ ih =>
      intro hw
      subst he
      obtain ⟨-, -, hwp, hwc, hwf, -, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
      obtain ⟨A_p, hp⟩ := Ty.FnVars.exists_of_wellFormed hwp
      obtain ⟨A_c, hc⟩ := Ty.FnVars.exists_of_wellFormed hwc
      obtain ⟨A_f, hf, ha⟩ := ih hwf
      exact ⟨_, .resLoan rfl hp hc hf rfl, Or.inr ha⟩
  | ifThenElseLeft he _ ih =>
      intro hw
      subst he
      obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormed.ifThenElse_iff.mp hw
      obtain ⟨A₀, h₀, ha⟩ := ih hw₀
      obtain ⟨A₁, h₁⟩ := Ty.FnVars.exists_of_wellFormed hw₁
      exact ⟨_, .ifThenElse rfl h₀ h₁ rfl, Or.inl ha⟩
  | ifThenElseRight he _ ih =>
      intro hw
      subst he
      obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormed.ifThenElse_iff.mp hw
      obtain ⟨A₀, h₀⟩ := Ty.FnVars.exists_of_wellFormed hw₀
      obtain ⟨A₁, h₁, ha⟩ := ih hw₁
      exact ⟨_, .ifThenElse rfl h₀ h₁ rfl, Or.inr ha⟩
  | @adtCall v a T T_d αs τs j he hd hj hc hmem =>
      intro hw
      subst he
      obtain ⟨-, hwτs, -⟩ := Ty.WellFormed.adt_iff.mp hw
      obtain ⟨As, hlen, hAs, hAj⟩ := exists_sets_at (AdtFnVarsSets D T_d)
        (fun i hi => AdtFnVarsSets.exists i
          (Ty.FnVars.exists_of_wellFormed (hwτs _ (List.getElem_mem hi))))
        hj (A := (τs[j].typeVars : Set String)) ⟨fun _ => rfl, fun hn => absurd hc hn⟩
      exact ⟨_, .adt rfl hd hlen (fun i hi => (hAs i hi).1) (fun i hi => (hAs i hi).2) rfl,
        Set.mem_iUnion.mpr ⟨⟨j, hlen ▸ hj⟩, hAj ▸ Finset.mem_coe.mpr hmem⟩⟩
  | @adtNotCall v a T T_d αs τs j he hd hj hc _ ih =>
      intro hw
      subst he
      obtain ⟨-, hwτs, -⟩ := Ty.WellFormed.adt_iff.mp hw
      obtain ⟨A_j, hA_j, ha⟩ := ih (hwτs _ (List.getElem_mem hj))
      obtain ⟨As, hlen, hAs, hAj⟩ := exists_sets_at (AdtFnVarsSets D T_d)
        (fun i hi => AdtFnVarsSets.exists i
          (Ty.FnVars.exists_of_wellFormed (hwτs _ (List.getElem_mem hi))))
        hj (A := A_j) ⟨fun h => absurd h hc, fun _ => hA_j⟩
      exact ⟨_, .adt rfl hd hlen (fun i hi => (hAs i hi).1) (fun i hi => (hAs i hi).2) rfl,
        Set.mem_iUnion.mpr ⟨⟨j, hlen ▸ hj⟩, hAj ▸ ha⟩⟩
  | @cons v a T n τs υs k he hk _ ih =>
      intro hw
      subst he
      obtain ⟨-, -, hwυs⟩ := Ty.WellFormed.cons_iff.mp hw
      obtain ⟨A_k, hA_k, ha⟩ := ih (hwυs _ (List.getElem_mem hk))
      obtain ⟨As, hlen, hAs, hAk⟩ := exists_sets_at (fun _ τ B => Ty.FnVars D τ B)
        (fun j hj => Ty.FnVars.exists_of_wellFormed (hwυs _ (List.getElem_mem hj))) hk hA_k
      exact ⟨_, .cons rfl hlen hAs rfl, Set.mem_iUnion.mpr ⟨⟨k, hlen ▸ hk⟩, hAk ▸ ha⟩⟩
  | fnPtr he hmem =>
      intro _
      subst he
      exact ⟨_, .fnPtr rfl rfl, hmem⟩
  | @variants v a T τs V n υs k he hn hk _ ih =>
      intro hw
      subst he
      obtain ⟨-, hwυ⟩ := hw.variants_inv
      obtain ⟨A_k, hA_k, ha⟩ := ih (hwυ n υs hn k hk)
      obtain ⟨Bs, hlenB, hBs, hBk⟩ := exists_sets_at (fun _ τ B => Ty.FnVars D τ B)
        (fun j hj => Ty.FnVars.exists_of_wellFormed (hwυ n υs hn j hj)) hk hA_k
      classical
      have hex : ∀ n' υs' (h' : Variants.lookup V n' = some υs') k' (hk' : k' < υs'.length),
          ∃ A, Ty.FnVars D υs'[k'] A := fun n' υs' h' k' hk' =>
        Ty.FnVars.exists_of_wellFormed (hwυ n' υs' h' k' hk')
      let Cs : (n' : Nat) → (υs' : List Ty) → Variants.lookup V n' = some υs' →
          List (Set String) := fun n' υs' h' =>
        if n' = n then Bs else
          List.ofFn (fun k' : Fin υs'.length => Classical.choose (hex n' υs' h' k' k'.2))
      have hCs : ∀ n' υs' (h' : Variants.lookup V n' = some υs'),
          ∃ hlen : (Cs n' υs' h').length = υs'.length,
            ∀ k' (hk' : k' < υs'.length), Ty.FnVars D υs'[k']
                ((Cs n' υs' h')[k']'(hlen ▸ hk')) := by
        intro n' υs' h'
        by_cases hnn : n' = n
        · subst hnn
          obtain rfl : υs' = υs := Option.some.inj (h'.symm.trans hn)
          have hC : Cs n' υs' h' = Bs := ite_eq_left rfl
          refine ⟨hC ▸ hlenB, fun k' hk' => ?_⟩
          simp only [hC]
          exact hBs k' hk'
        · have hC : Cs n' υs' h' = List.ofFn (fun k' : Fin υs'.length =>
              Classical.choose (hex n' υs' h' k' k'.2)) := ite_eq_right hnn
          refine ⟨by simp [hC], fun k' hk' => ?_⟩
          simp only [hC, List.getElem_ofFn]
          exact Classical.choose_spec (hex n' υs' h' k' hk')
      refine ⟨_, .variants (As := Cs) rfl (fun n' υs' h' => (hCs n' υs' h').1)
        (fun n' υs' h' k' hk' _ => (hCs n' υs' h').2 k' hk') rfl, ?_⟩
      have hC : Cs n υs hn = Bs := ite_eq_left rfl
      simp only [Set.mem_iUnion]
      refine ⟨n, υs, hn, ⟨k, by simpa [hC, hlenB] using hk⟩, ?_⟩
      simp only [hC, Fin.getElem_fin, hBk]
      exact ha

/-- The well-formed callability conditions, at a field: the type variables compared in the
    `fnptr` mode are `Call`-marked. -/
theorem TypeDecl.WfCall.field {D : DeclCtx} {T_d : TypeDecl} (h : T_d.WfCall D)
    (hwc : T_d.WellFormedCtors D)
    {Ctor : Constructor} (hC : Ctor ∈ T_d.constructors) {τ_k : Ty}
    (hk : τ_k ∈ Ctor.types) : Ty.fnVars D τ_k ⊆ T_d.callVars := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hC
  obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hk
  intro b hb
  have hctor : T_d.ctor n = T_d.constructors[n] := by
    simp [TypeDecl.ctor, hn]
  have hkf : k < (T_d.ctor n).fields.length := by
    rw [hctor]
    simpa [Constructor.types] using hk'
  obtain ⟨A, hA, hbA⟩ := Ty.InFnVars.exists_FnVars hb (hwc.types hC k hk')
  refine h n hn k hkf A ?_ hbA
  have he : (T_d.ctor n).fields[k].type = T_d.constructors[n].types[k] := by
    simp only [hctor, Constructor.getElem_types]
  rw [he]
  exact hA

/-- The well-formed callability conditions of a declared type, at one of its fields. -/
theorem DeclCtx.WellFormed.fieldFnVars {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {Ctor : Constructor}
    (hC : Ctor ∈ T_d.constructors) {τ_k : Ty} (hk : τ_k ∈ Ctor.types) :
    Ty.fnVars D τ_k ⊆ T_d.callVars :=
  (hD.wfCall hd).field (hD.wellFormedCtors hd) hC hk

/-- A component occurring outermost is smaller. -/
theorem Ty.size_lt_of_mem_outermostChildren {g c : Ty} (hc : c ∈ g.outermostChildren) :
    c.size < g.size := by
  cases g with
  | lit => simp [Ty.outermostChildren] at hc
  | var => simp [Ty.outermostChildren] at hc
  | tuple vs =>
    have := Tys.size_lt_of_mem (τs := vs) hc
    simp only [Ty.size]; omega
  | mutBorrow α τ_p τ_c =>
    simp only [Ty.outermostChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [Ty.size]
    rcases hc with rfl | rfl
    · omega
    · omega
  | shrBorrow α τ =>
    simp only [Ty.outermostChildren, List.mem_singleton] at hc
    subst hc; simp only [Ty.size]; omega
  | mutLoan α τ =>
    simp only [Ty.outermostChildren, List.mem_singleton] at hc
    subst hc; simp only [Ty.size]; omega
  | shrLoan α τ =>
    simp only [Ty.outermostChildren, List.mem_singleton] at hc
    subst hc; simp only [Ty.size]; omega
  | resBorrow α τ_p β τ_f =>
    simp only [Ty.outermostChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [Ty.size]
    rcases hc with rfl | rfl
    · omega
    · omega
  | resLoan α τ_p τ_c β τ_f =>
    simp only [Ty.outermostChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [Ty.size]
    rcases hc with rfl | rfl | rfl
    · omega
    · omega
    · omega
  | box τ =>
    simp only [Ty.outermostChildren, List.mem_singleton] at hc
    subst hc; simp only [Ty.size]; omega
  | adt U βs vs =>
    have := Tys.size_lt_of_mem (τs := vs) hc
    simp only [Ty.size]; omega
  | cons U n τs υs =>
    simp only [Ty.outermostChildren] at hc
    simp only [Ty.size]
    have := Tys.size_lt_of_mem hc
    omega
  | bot τ => simp [Ty.outermostChildren] at hc
  | fnPtr => simp [Ty.outermostChildren] at hc
  | symbolic => simp [Ty.outermostChildren] at hc
  | ifThenElse s τ₀ τ₁ =>
    simp only [Ty.outermostChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [Ty.size]
    rcases hc with rfl | rfl
    · omega
    · omega
  | variants T τs V =>
    simp only [Ty.outermostChildren, List.mem_flatMap] at hc
    obtain ⟨υs?, hυs?, hc⟩ := hc
    cases υs? with
    | none => simp at hc
    | some υs =>
      have := Variants.size_lt_of_mem hυs?
      have := Tys.size_lt_of_mem (τs := υs) hc
      simp only [Ty.size]; omega

/-- Instantiating a type that is not a variable instantiates its outermost
    components. -/
theorem Ty.outermostChildren_substDecl {T_d : TypeDecl} {αs : List (Option LftVar)}
    {τs : List Ty} {g : Ty} (hv : ∀ a, g ≠ .var a) :
    (g.substDecl T_d αs τs).outermostChildren =
      g.outermostChildren.map (Ty.substDecl T_d αs τs) := by
  cases g with
  | var a => exact absurd rfl (hv a)
  | cons U n τs₀ υs => simp [Ty.substDecl, Ty.outermostChildren]
  | fnPtr => simp [Ty.substDecl, Ty.outermostChildren]
  | lit => simp [Ty.substDecl, Ty.outermostChildren]
  | tuple => simp [Ty.substDecl, Ty.outermostChildren]
  | mutBorrow => simp [Ty.substDecl, Ty.outermostChildren]
  | shrBorrow => simp [Ty.substDecl, Ty.outermostChildren]
  | mutLoan => simp [Ty.substDecl, Ty.outermostChildren]
  | shrLoan => simp [Ty.substDecl, Ty.outermostChildren]
  | resBorrow => simp [Ty.substDecl, Ty.outermostChildren]
  | resLoan => simp [Ty.substDecl, Ty.outermostChildren]
  | box => simp [Ty.substDecl, Ty.outermostChildren]
  | adt => simp [Ty.substDecl, Ty.outermostChildren]
  | bot => simp [Ty.substDecl, Ty.outermostChildren]
  | symbolic => simp [Ty.substDecl, Ty.outermostChildren]
  | ifThenElse => simp [Ty.substDecl, Ty.outermostChildren]
  | variants T τs V =>
    simp only [Ty.substDecl_variants, Ty.outermostChildren, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun υs? _ => ?_
    cases υs? with
    | none => rfl
    | some υs => rfl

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

/-- The positional type-argument premises at the binders, at the mode `f j` of each binder. -/
theorem TypeDecl.tyArg_bridgeAtM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Ty} (hlen : τs.length = τs'.length) (f : Nat → SubtypeMode)
    {j : Nat} (hj : j < T_d.typeVars.length)
    (hτ : ∀ hj' : j < τs.length,
      SubtypeMV D Δ Γ (f j) (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega))) :
    SubtypeMV D Δ Γ (f j) (T_d.typeVars[j]).variance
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
    exact SubtypeMV.refl_self

theorem TypeDecl.tyArg_bridge {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMV D Δ Γ (T_d.adtMode j .regular) (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ j (hj : j < T_d.typeVars.length),
      SubtypeMV D Δ Γ (T_d.adtMode j .regular) (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
          (.var (T_d.typeVars[j]).name)) :=
  fun j hj => TypeDecl.tyArg_bridgeAtM hnd hlen (T_d.adtMode · .regular) hj (hτ j)

theorem TypeDecl.tyArg_bridgeShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMV D Δ Γ (T_d.adtMode j .shared) (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ j (hj : j < T_d.typeVars.length),
      SubtypeMV D Δ Γ (T_d.adtMode j .shared) (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
          (.var (T_d.typeVars[j]).name)) :=
  fun j hj => TypeDecl.tyArg_bridgeAtM hnd hlen (T_d.adtMode · .shared) hj (hτ j)

theorem SubtypeV.toShape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Ty} (h : SubtypeV D Δ Γ p τ τ') : τ.shape = τ'.shape := by
  cases h with
  | covariant h => exact h.toShape
  | contravariant h => exact h.toShape.symm
  | invariant h _ => exact h.toShape

theorem SharedSubtypeV.toShape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Ty} (h : SharedSubtypeV D Δ Γ p τ τ') :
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
    {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    {j : Nat} (hj : j < T_d.typeVars.length)
    (hτ : ∀ hj' : j < τs.length,
      SubtypeMV D Δ Γ (T_d.adtMode j .regular) (T_d.tyVarVariance j) τs[j]
        (τs'[j]'(by omega))) :
    SubtypeMV D Δ Γ (T_d.adtMode j .regular) (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
        (.var (T_d.typeVars[j]).name)) :=
  TypeDecl.tyArg_bridgeAtM hnd hlen (T_d.adtMode · .regular) hj hτ

/-- The type-argument bridge at a single binder, for shared subtyping. -/
theorem TypeDecl.tyArg_bridgeSharedAt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    {j : Nat} (hj : j < T_d.typeVars.length)
    (hτ : ∀ hj' : j < τs.length,
      SubtypeMV D Δ Γ (T_d.adtMode j .shared) (T_d.tyVarVariance j) τs[j]
        (τs'[j]'(by omega))) :
    SubtypeMV D Δ Γ (T_d.adtMode j .shared) (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
        (.var (T_d.typeVars[j]).name)) :=
  TypeDecl.tyArg_bridgeAtM hnd hlen (T_d.adtMode · .shared) hj hτ

theorem TypeDecl.fieldTypes_sharedSubtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hcons : T_d.Consistent) (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D) (hcall : T_d.WfCall D)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMV D Δ Γ (T_d.adtMode j .shared) (T_d.tyVarVariance j) τs[j] τs'[j])
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      SharedSubtype D Δ Γ (T_d.fieldTypes n αs τs)[k]
        ((T_d.fieldTypes n αs' τs')[k]'(by
          simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk)) := by
  intro k hk
  simp only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] at hk
  simp only [TypeDecl.fieldTypes_eq_substDecl, List.getElem_map]
  have hn : n < T_d.constructors.length := by
    by_contra hn
    have hempty : T_d.ctor n = ⟨none, [], []⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hk
    simp at hk
  have hwf : WfVariance D .covariant T_d ((T_d.ctor n).types[k]'hk) :=
    hvar.types (TypeDecl.ctor_mem hn) (List.getElem_mem hk)
  have hwff : ((T_d.ctor n).types[k]'hk).WellFormed D T_d.tyVarCtx :=
    hctors.types (TypeDecl.ctor_mem hn) k hk
  have hsh : VarSharedHyp D Δ Γ T_d τs τs' ((T_d.ctor n).types[k]'hk).typeVars :=
    fun j hj _ => TypeDecl.tyArg_bridgeShared hcons.2.2.2.2.2.1 hlenτ hτ j hj
  exact (hwf.substDeclShared (hcall.field hctors (TypeDecl.ctor_mem hn) (List.getElem_mem hk))
    hok.shape (TypeDecl.lftArg_bridge hcons.2.2.2.2.1 hlenα hα) hsh
    (SubstWfOkC.of_positional hok hargs hargs' hcons.2.2.2.2.2.1) hwff
    (Ty.WellFormed.arityOk hwff)
    (hcons.2.2.1 _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk))).out_cov

/-! ### Properties of a declared type -/

theorem DeclCtx.WellFormed.consistent {D : DeclCtx} (h : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) :
    T_d.Consistent :=
  (h.typeDecl hd).1

theorem DeclCtx.WellFormed.wfVarianceCond {D : DeclCtx} (h : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) :
    T_d.WfVarianceCond D :=
  (h.typeDecl hd).2.2.1


end BorrowCheck.BC

end
