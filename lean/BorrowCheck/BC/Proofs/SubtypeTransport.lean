/-
  BorrowCheck.BC.Proofs.SubtypeTransport — composing an ADT header's variance
  transport onto one side of an arbitrary `Subtype` or `Forgettable` derivation.

  The full-subtyping twin of `SharedSubtype.substDeclTrans` follows by primitive
  transitivity. Its standalone `Forgettable` companion then uses a structural
  induction, calling the ordinary transport for mutable-borrow subtyping premises.

  The header retains its already-composed, Γ-generalized type-argument
  premises (`SubstHdrT`), including the independent forgettability transports.
  This keeps the result upstream of `Subtype.forgettable_left`, without a
  circular appeal to that later theorem.
-/
module

public import BorrowCheck.BC.Proofs.SharedTransitivity
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.VarianceTransport

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- The instantiated `j`-th type argument of `T_d`, as `WfVariance.substDecl`
    reads it. -/
def tyDT (T_d : TypeDecl) (τs : List Value) (j : Nat)
    (hj : j < T_d.typeVars.length) : Value :=
  (T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)

/-- The header data relating the two instantiations `(αs, τs)` and `(αs', τs')`
    of `T_d` at the full subtyping level.

    Besides the four composed subtyping transports of `SubstHdr` it carries two
    *forgettability* transports. Those cannot be derived from the subtyping
    ones — deriving them is exactly `Subtype.forgettable_left`, which is
    downstream of this module. At a lifetime-only header (`τs = τs'`) they are
    the identity, which is all `TypeDecl.fieldTypes_forgettableLC` needs. -/
structure SubstHdrT (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) : Prop where
  /-- `Subtype-SharedBorrow` reads its inner type with *shared* subtyping, so the
      shared header travels along. -/
  shared : SubstHdr D Δ Γ T_d αs αs' τs τs'
  lft : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name)
  post : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' Α w (tyDT T_d τs j hj) →
      Subtype D Δ Γ' Α w (tyDT T_d τs' j hj)
  postRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' Α w (tyDT T_d τs' j hj) →
      Subtype D Δ Γ' Α w (tyDT T_d τs j hj)
  pre : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' Α (tyDT T_d τs' j hj) w →
      Subtype D Δ Γ' Α (tyDT T_d τs j hj) w
  preRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' Α (tyDT T_d τs j hj) w →
      Subtype D Δ Γ' Α (tyDT T_d τs' j hj) w
  forget : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {ins : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' Α ins (tyDT T_d τs' j hj) →
      Forgettable D Δ Γ' Α ins (tyDT T_d τs j hj)
  forgetRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {ins : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' Α ins (tyDT T_d τs j hj) →
      Forgettable D Δ Γ' Α ins (tyDT T_d τs' j hj)

  /-- The variance transport of the header: the two instantiations of a declared type are
      compared according to its variance. Data rather than derived from the core variance
      (`SubstHdrT.ofCore`), so that a lifetime-only header (`SubstHdrT.ofLft`) gets it
      without transporting the core subtyping hypotheses along `replace_dead`. -/
  tr : ∀ {Γ' : LftCtx} {p : Variance} {f : Value}, Ctx.Le Γ Γ' → WfDeclTy D p T_d f →
    SubtypeV D Δ Γ' p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')

/-- The two argument lists have equal shapes. -/
private theorem SubstHdrT.shape {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs') :
    τs.map Value.shape = τs'.map Value.shape :=
  hdr.shared.shape

/-- Two instantiations of the same well-formed declared type are compatible. -/
private theorem SubstHdrT.compat {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.tyVarCtx) :
    Compat D (g.substDecl T_d (αs.map LftVar.ofOpt) τs) (g.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  hdr.shared.compat hg

/-- The header's variance transport itself. -/
private theorem SubstHdrT.transport {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {f : Value} (hf : WfDeclTy D p T_d f) :
    SubtypeV D Δ Γ' p (f.substDecl T_d (αs.map LftVar.ofOpt) τs) (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  hdr.tr hΓ hf

/-- A header whose variance transport is the core variance (`WfVariance.substDecl`), from
    its other components. -/
theorem SubstHdrT.ofCore {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (h_shared : SubstHdr D Δ Γ T_d αs αs' τs τs')
    (h_lft : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (h_post : ∀ j (hj : j < T_d.typeVars.length),
      .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' Α w (tyDT T_d τs j hj) →
      Subtype D Δ Γ' Α w (tyDT T_d τs' j hj))
    (h_postRev : ∀ j (hj : j < T_d.typeVars.length),
      .contravariant ≤ (T_d.typeVars[j]).variance →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' Α w (tyDT T_d τs' j hj) →
      Subtype D Δ Γ' Α w (tyDT T_d τs j hj))
    (h_pre : ∀ j (hj : j < T_d.typeVars.length),
      .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' Α (tyDT T_d τs' j hj) w →
      Subtype D Δ Γ' Α (tyDT T_d τs j hj) w)
    (h_preRev : ∀ j (hj : j < T_d.typeVars.length),
      .contravariant ≤ (T_d.typeVars[j]).variance →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' Α (tyDT T_d τs j hj) w →
      Subtype D Δ Γ' Α (tyDT T_d τs' j hj) w)
    (h_forget : ∀ j (hj : j < T_d.typeVars.length),
      .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ {Γ' : LftCtx} {Α : LftSet} {ins : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' Α ins (tyDT T_d τs' j hj) →
      Forgettable D Δ Γ' Α ins (tyDT T_d τs j hj))
    (h_forgetRev : ∀ j (hj : j < T_d.typeVars.length),
      .contravariant ≤ (T_d.typeVars[j]).variance →
      ∀ {Γ' : LftCtx} {Α : LftSet} {ins : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' Α ins (tyDT T_d τs j hj) →
      Forgettable D Δ Γ' Α ins (tyDT T_d τs' j hj)) :
    SubstHdrT D Δ Γ T_d αs αs' τs τs' := by
  have htyV : ∀ j (hj : j < T_d.typeVars.length),
      SubtypeV D Δ Γ (T_d.typeVars[j]).variance (tyDT T_d τs j hj) (tyDT T_d τs' j hj) := by
    intro j hj
    cases hv : (T_d.typeVars[j]).variance with
    | covariant =>
        exact .covariant
          (h_post j hj (by rw [hv]; exact Variance.le_refl) (Ctx.Le.refl _) (.refl rfl))
    | contravariant =>
        exact .contravariant
          (h_preRev j hj (by rw [hv]; exact Variance.le_refl) (Ctx.Le.refl _) (.refl rfl))
    | invariant =>
        exact .invariant
          (h_post j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl rfl))
          (h_postRev j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl rfl))
  exact ⟨h_shared, h_lft, h_post, h_postRev, h_pre, h_preRev, h_forget, h_forgetRev,
    fun hΓ hf => hf.variance.substDecl (fun a ha => hf.fnv a ha) h_shared.shape
      (fun l hl => (h_lft l hl).mono hΓ)
      (fun j hj => by
        unfold TypeDecl.adtMode
        by_cases hc : T_d.callable[j]? = some true
        · rw [if_pos hc]
          exact h_shared.fn j hj hc hΓ
        · rw [if_neg hc]
          exact (htyV j hj).mono hΓ)
      h_shared.wf hf.wf hf.arity hf.noEmpty⟩

/-- The header comparison for a lifetime binder, read at the polarity the
    position demands. -/
private theorem SubstHdrT.lftAt {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {i : Nat} (hi : i < T_d.lifetimes.length) {q : Variance}
    (hq : q ≤ (T_d.lifetimes[i]).variance) :
    LftComp Γ' q (T_d.lftArg αs (T_d.lifetimes[i]).name)
      (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
  LftComp.of_le hq ((hdr.lft i hi).mono hΓ)

/-- **The `f = .var a` case.**  No recursion at all: the composed header
    hypotheses *are* the six statements, and the `WfVariance-Var` premise
    `p ≤ variance` upgrades the polarity side condition. -/
private theorem SubstHdrT.varTrans {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {a : String} (hf : WfDeclTy D p T_d (.var a))
    {Α : LftSet} {v w : Value} (d : Subtype D Δ Γ' Α v w) :
    (.covariant ≤ p → w = (Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       Subtype D Δ Γ' Α v ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
    (.contravariant ≤ p → w = (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       Subtype D Δ Γ' Α v ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
    (.covariant ≤ p → v = (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       Subtype D Δ Γ' Α ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
    (.contravariant ≤ p → v = (Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       Subtype D Δ Γ' Α ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
  cases hf.variance with
  | @var _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option LftVar)) (ρs : List Value),
          (Value.var a).substDecl T_d βs ρs = tyDT T_d ρs i hi := by
        intro _ _
        simp only [Value.substDecl, tyDT, hname]
      simp only [hsub]
      exact ⟨fun hp he => hdr.post i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.postRev i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.pre i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.preRev i hi (Variance.le_trans hp hle) hΓ (he ▸ d)⟩
  | _ => simp only [reduceCtorEq] at *

/-- The `f = .var a` case for the forgettability half. -/
private theorem SubstHdrT.varForget {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {a : String} (hf : WfDeclTy D p T_d (.var a))
    {Α : LftSet} {ins : Bool} {g : Value} (h : Forgettable D Δ Γ' Α ins g) :
    (.covariant ≤ p → g = (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       Forgettable D Δ Γ' Α ins ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
    (.contravariant ≤ p → g = (Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       Forgettable D Δ Γ' Α ins ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs')) := by
  cases hf.variance with
  | @var _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option LftVar)) (ρs : List Value),
          (Value.var a).substDecl T_d βs ρs = tyDT T_d ρs i hi := by
        intro _ _
        simp only [Value.substDecl, tyDT, hname]
      simp only [hsub]
      exact ⟨fun hp he => hdr.forget i hi (Variance.le_trans hp hle) hΓ (he ▸ h),
        fun hp he => hdr.forgetRev i hi (Variance.le_trans hp hle) hΓ (he ▸ h)⟩
  | _ => simp only [reduceCtorEq] at *

/-- A variance that is not contravariant composes without losing a comparison.
    `TypeDecl.WfForgettable` forbids contravariant forget-selected parameters
    precisely so that `Forgettable-Adt`'s clause premise can travel along the
    header transport. -/
private theorem le_compose_of_ne_contra {p q r : Variance}
    (hq : q ≠ .contravariant) (h : r ≤ p) : r ≤ p.compose q := by
  cases q with
  | covariant => rwa [Variance.compose_covariant]
  | contravariant => exact absurd rfl hq
  | invariant =>
      have hpi : p.compose Variance.invariant = Variance.invariant := by
        cases p with
        | covariant => rfl
        | contravariant => rfl
        | invariant => rfl
      rw [hpi]
      exact Variance.le_invariant

/-- A type parameter selected by a declaration's forget clause is never declared
    contravariant. -/
theorem DeclCtx.WellFormed.forget_var_ne_contravariant {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    {j : Nat} (hj : j < U_d.typeVars.length)
    (hvj : U_d.forget[j]? = some true) :
    U_d.tyVarVariance j ≠ Variance.contravariant := by
  have h := (hD.1 U U_d hd).2.2.2.2.2.1.2 j hj hvj
  simpa only [TypeDecl.tyVarVariance, List.getElem?_eq_getElem hj, Option.map_some,
    Option.getD_some] using h

/-- A type parameter selected by a declaration's move clause is never declared
    contravariant. -/
private theorem DeclCtx.WellFormed.move_var_ne_contravariant {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    {C : List Bool} (hC : U_d.move = some C)
    {j : Nat} (hj : j < U_d.typeVars.length)
    (hvj : C[j]? = some true) :
    U_d.tyVarVariance j ≠ Variance.contravariant := by
  have h := (hD.1 U U_d hd).2.2.2.1.2 C hC j hj hvj
  simpa only [TypeDecl.tyVarVariance, List.getElem?_eq_getElem hj, Option.map_some,
    Option.getD_some] using h

/-- The header of a *lifetime-only* comparison. With the same type arguments on
    both sides every type-argument transport — subtyping and forgettability
    alike — is the identity, so only the lifetime comparisons have to be
    supplied. This is the shape `TypeDecl.fieldTypes_forgettableLC` needs, where
    `AdtLftForgettable`'s witness differs from the actual arguments in its
    lifetimes only. -/
theorem SubstHdrT.ofLft {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs : List Value}
    (hwf : SubstWfOk D T_d Δ τs τs)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    (hlft : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) :
    SubstHdrT D Δ Γ T_d αs αs' τs τs where
  shared :=
    { wf := ⟨hwf, hargs, hargs, hnd⟩
      lft := hlft
      post := by intro _ _ _ _ _ _ h; exact h
      postRev := by intro _ _ _ _ _ _ h; exact h
      pre := by intro _ _ _ _ _ _ h; exact h
      preRev := by intro _ _ _ _ _ _ h; exact h
      fn := fun _ _ _ _ _ => SubtypeMV.refl_self }
  lft := hlft
  post := by intro _ _ _ _ _ _ _ h; exact h
  postRev := by intro _ _ _ _ _ _ _ h; exact h
  pre := by intro _ _ _ _ _ _ _ h; exact h
  preRev := by intro _ _ _ _ _ _ _ h; exact h
  forget := by intro _ _ _ _ _ _ _ h; exact h
  forgetRev := by intro _ _ _ _ _ _ _ h; exact h
  tr := fun hΓ hf =>
    (hf.variance.substDeclBoth (fun a ha => hf.fnv a ha)).2 rfl
      (fun l hl => (hlft l hl).mono hΓ)
      (fun _ _ _ => SubtypeMV.refl_self)
      (fun _ _ _ => SubtypeMV.refl_self)
      ⟨hwf, hargs, hargs, hnd⟩ hf.wf hf.arity hf.noEmpty

/-- **Composing an arbitrary derivation with an ADT header's variance transport,
at the full subtyping level.**

Writing `A = σ(f)` and `B = σ'(f)` for the two instantiations of a well-varianced
declared type `f`, `WfVariance.substDecl` gives `SubtypeV p A B`. The conjuncts
below are the ways of composing that transport onto one side of an arbitrary
derivation; `.covariant ≤ p` is exactly "the transport supplies `A ≤ B`".

The one-sided conclusions compose the header's variance comparison with the
arbitrary derivation. The two-sided conclusions compose once more at the other
endpoint. Primitive transitivity avoids recursion through the derivation. -/
private theorem Subtype.substDeclTrans
    {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs')
    {Γ₀ : LftCtx} {Α : LftSet} {v₀ w₀ : Value} (d : Subtype D Δ Γ₀ Α v₀ w₀) :
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTy D p T_d f →
      ((.covariant ≤ p → w₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
          Subtype D Δ Γ₀ Α v₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
       (.contravariant ≤ p → w₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
          Subtype D Δ Γ₀ Α v₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
       (.covariant ≤ p → v₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
          Subtype D Δ Γ₀ Α (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w₀) ∧
       (.contravariant ≤ p → v₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
          Subtype D Δ Γ₀ Α (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w₀)) ∧
      (((.covariant ≤ p → w₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            Subtype D Δ Γ₀ Α v₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
         (.contravariant ≤ p → w₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            Subtype D Δ Γ₀ Α v₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
         (.covariant ≤ p → v₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            Subtype D Δ Γ₀ Α (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w₀) ∧
         (.contravariant ≤ p → v₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            Subtype D Δ Γ₀ Α (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w₀)) →
        ∀ {p₂ : Variance} {f₂ : Value}, WfDeclTy D p₂ T_d f₂ →
        ((.covariant ≤ p₂ → w₀ = f₂.substDecl T_d (αs.map LftVar.ofOpt) τs →
            Subtype D Δ Γ₀ Α v₀ (f₂.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
         (.contravariant ≤ p₂ → w₀ = f₂.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            Subtype D Δ Γ₀ Α v₀ (f₂.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
         (.covariant ≤ p₂ → v₀ = f₂.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            Subtype D Δ Γ₀ Α (f₂.substDecl T_d (αs.map LftVar.ofOpt) τs) w₀) ∧
         (.contravariant ≤ p₂ → v₀ = f₂.substDecl T_d (αs.map LftVar.ofOpt) τs →
            Subtype D Δ Γ₀ Α (f₂.substDecl T_d (αs'.map LftVar.ofOpt) τs') w₀)) →
        (.covariant ≤ p → .contravariant ≤ p₂ →
           v₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' → w₀ = f₂.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
           Subtype D Δ Γ₀ Α (f.substDecl T_d (αs.map LftVar.ofOpt) τs) (f₂.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
        (.contravariant ≤ p → .covariant ≤ p₂ →
           v₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs → w₀ = f₂.substDecl T_d (αs.map LftVar.ofOpt) τs →
           Subtype D Δ Γ₀ Α (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') (f₂.substDecl T_d (αs'.map LftVar.ofOpt) τs'))) := by
  intro hΓ p f hf
  have ht := hdr.tr hΓ hf
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro hp he
      rw [he] at d
      exact SubtypeM.transRule d (ht.of_le hp).out_cov.of_empty_alpha
    · intro hp he
      rw [he] at d
      exact SubtypeM.transRule d (ht.of_le hp).out_contra.of_empty_alpha
    · intro hp he
      rw [he] at d
      exact SubtypeM.transRule (ht.of_le hp).out_cov.of_empty_alpha d
    · intro hp he
      rw [he] at d
      exact SubtypeM.transRule (ht.of_le hp).out_contra.of_empty_alpha d
  · intro hleft p₂ f₂ hf₂ hright
    have ht₂ := hdr.tr hΓ hf₂
    constructor
    · intro hp hp₂ he₀ he₁
      have hd := hleft.2.2.1 hp he₀
      rw [he₁] at hd
      exact SubtypeM.transRule hd (ht₂.of_le hp₂).out_contra.of_empty_alpha
    · intro hp hp₂ he₀ he₁
      have hd := hright.1 hp₂ he₁
      rw [he₀] at hd
      exact SubtypeM.transRule (ht.of_le hp).out_contra.of_empty_alpha hd

/-- Inversion of `fn_vars` at a mutable borrow. -/
theorem Value.InFnVars.mutBorrow_inv {α : Option LftVar} {τ_p τ_c : Value} {a : String}
    (h : Value.InFnVars D (.mutBorrow α τ_p τ_c) a) :
    Value.InFnVars D τ_p a ∨ Value.InFnVars D τ_c a := by
  cases h with
  | tuple he => nomatch he
  | box he => nomatch he
  | shrBorrow he => nomatch he
  | mutLoan he => nomatch he
  | shrLoan he => nomatch he
  | mutBorrowPromised he h' =>
      injection he
      subst_vars
      exact .inl h'
  | mutBorrowCurrent he h' =>
      injection he
      subst_vars
      exact .inr h'
  | resBorrowPromised he => nomatch he
  | resBorrowFuture he => nomatch he
  | resLoanPromised he => nomatch he
  | resLoanCurrent he => nomatch he
  | resLoanFuture he => nomatch he
  | ifThenElseLeft he => nomatch he
  | ifThenElseRight he => nomatch he
  | adtCallable he => nomatch he
  | adtNotCallable he => nomatch he
  | cons he => nomatch he
  | fnPtr he => nomatch he

/-- Inversion of `fn_vars` at a mutable loan. -/
theorem Value.InFnVars.mutLoan_inv {α : Option LftVar} {τ : Value} {a : String}
    (h : Value.InFnVars D (.mutLoan α τ) a) : Value.InFnVars D τ a := by
  cases h with
  | tuple he => nomatch he
  | box he => nomatch he
  | shrBorrow he => nomatch he
  | mutLoan he h' =>
      injection he
      subst_vars
      exact h'
  | shrLoan he => nomatch he
  | mutBorrowPromised he => nomatch he
  | mutBorrowCurrent he => nomatch he
  | resBorrowPromised he => nomatch he
  | resBorrowFuture he => nomatch he
  | resLoanPromised he => nomatch he
  | resLoanCurrent he => nomatch he
  | resLoanFuture he => nomatch he
  | ifThenElseLeft he => nomatch he
  | ifThenElseRight he => nomatch he
  | adtCallable he => nomatch he
  | adtNotCallable he => nomatch he
  | cons he => nomatch he
  | fnPtr he => nomatch he

private theorem WfDeclTy.resLoan_components {p : Variance} {T_d : TypeDecl}
    {α β : Option LftVar} {gp gc gf : Value}
    (h : WfDeclTy D p T_d (.resLoan α gp gc β gf)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
      WfDeclTy D p T_d (.mutBorrow α gp gc) ∧
      WfDeclTy D p T_d (.mutLoan β gf) := by
  obtain ⟨hv, hw, hne, hsc, hocs⟩ := h
  rw [Value.WellFormed.resLoan_iff] at hw
  simp only [Value.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.2.2.1
  obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.2.2.2
  rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b] at hv
  cases hv with
  | resLoan he hα hβ hp hc hf =>
      injection he with ha hp' hc' hb hf'
      rw [LftVar.monadLift_inj] at ha hb
      subst ha hb hp' hc' hf'
      obtain ⟨i, hi, hname, hαle⟩ := hα.binder_of_ofOpt hne.1
        (fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union]; tauto))
      refine ⟨_, hi, hname, hαle,
        ⟨by rw [← LftVar.monadLift_eq_ofOpt]; exact .mutBorrow rfl hα hp hc,
          Value.WellFormed.mutBorrow_iff.mpr
            ⟨hw.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1⟩,
          by simp only [Value.noEmptyLifetime]; exact ⟨hne.1, hne.2.2.1, hne.2.2.2.1⟩,
          fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto),
          fun x hx => by
            rcases hx.mutBorrow_inv with h | h
            · exact hocs x (.resLoanPromised (α := a) (β := b) (τ_c := gc) (τ_f := gf) (by simp) h)
            · exact hocs x (.resLoanCurrent (α := a) (β := b) (τ_p := gp) (τ_f := gf) (by simp) h)⟩,
        ⟨by rw [← LftVar.monadLift_eq_ofOpt]; exact .mutLoan rfl hβ hf,
          Value.WellFormed.mutLoan_iff.mpr ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩,
          by simp only [Value.noEmptyLifetime]; exact ⟨hne.2.1, hne.2.2.2.2⟩,
          fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto),
          fun x hx => hocs x (.resLoanFuture (α := a) (β := b) (τ_p := gp) (τ_c := gc)
            (by simp) hx.mutLoan_inv)⟩⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfDeclTy.resBorrow_component {p : Variance} {T_d : TypeDecl}
    {α β : Option LftVar} {gp gf : Value}
    (h : WfDeclTy D p T_d (.resBorrow α gp β gf)) :
    WfDeclTy D p T_d (.mutBorrow β gf gp) := by
  obtain ⟨hv, hw, hne, hsc, hocs⟩ := h
  rw [Value.WellFormed.resBorrow_iff] at hw
  simp only [Value.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.1
  obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.2
  rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b] at hv
  cases hv with
  | resBorrow he hα hβ hp hf =>
      injection he with ha hp' hb hf'
      rw [LftVar.monadLift_inj] at ha hb
      subst ha hb hp' hf'
      exact ⟨by rw [← LftVar.monadLift_eq_ofOpt]; exact .mutBorrow rfl hβ hf hp,
        Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩,
        by simp only [Value.noEmptyLifetime]; exact ⟨hne.2.1, hne.2.2.2, hne.2.2.1⟩,
        fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto),
        fun x hx => by
          rcases hx.mutBorrow_inv with h | h
          · exact hocs x (.resBorrowFuture (α := a) (β := b) (τ_p := gp) (by simp) h)
          · exact hocs x (.resBorrowPromised (α := a) (β := b) (τ_f := gf) (by simp) h)⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.not_ifThenElse {p : Variance}
    {T_d : TypeDecl} {s : SymbolId} {τ₀ τ₁ : Value}
    (h : WfVariance D p T_d (.ifThenElse s τ₀ τ₁)) : False := by
  cases h with
  | lit he => cases he
  | var hi he hname hle => cases he
  | tuple he hfields => cases he
  | mutBorrow he hℓ hp hc => cases he
  | shrBorrow he hℓ hc => cases he
  | mutLoan he hℓ hc => cases he
  | resBorrow he hα hβ hp hf => cases he
  | resLoan he hα hβ hp hc hf => cases he
  | shrLoan he hℓ hc => cases he
  | box he hc => cases he
  | adt he hd hlenα hlft hlenτ hargs => cases he
  | cons he hfields => cases he
  | fnPtr he _ _ => cases he
  | bot he => cases he

/-- **The `Forgettable` half of `Subtype.substDeclTrans`, standalone.**

The `Forgettable` half is a self-contained induction:
`Forgettable-MutableBorrow`'s subtyping premise is
discharged by `Subtype.substDeclTrans` rather than by an induction hypothesis, so
the `Subtype` and `SubtypeV` motives can be taken trivial.

This is what lets `TypeDecl.fieldTypes_forgettableLC` — and hence
`Subtype.forgettable_left` — sit upstream of `Forgettable.substDecl`. -/
theorem Forgettable.substDeclTrans (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs')
    {Γ₀ : LftCtx} {Α₀ : LftSet} {ins₀ : Bool} {g₀ : Value}
    (d : Forgettable D Δ Γ₀ Α₀ ins₀ g₀) :
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTy D p T_d f →
      (Variance.covariant ≤ p → g₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         Forgettable D Δ Γ₀ Α₀ ins₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
      (Variance.contravariant ≤ p → g₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         Forgettable D Δ Γ₀ Α₀ ins₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) := by
  refine Forgettable.recSub
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ' Α ins g _ =>
      Ctx.Le Γ Γ' → ∀ {p : Variance} {f : Value}, WfDeclTy D p T_d f →
        (Variance.covariant ≤ p → g = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
           Forgettable D Δ Γ' Α ins (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
        (Variance.contravariant ≤ p → g = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
           Forgettable D Δ Γ' Α ins (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
    ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
    ?fsymbolic ?fifThenElse d
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fnPtr => intros; trivial
  case ffnPtr =>
      intro Γ' Α₀ ins v n C τs τ he hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .fnPtr he
      subst he
      cases f with
      | fnPtr m fC fs f₀ =>
          exact ⟨fun _ _ => by simp only [Value.substDecl]; exact .fnPtr rfl,
            fun _ _ => by simp only [Value.substDecl]; exact .fnPtr rfl⟩
      | var a => exact hdr.varForget hΓ hf d
      | lit l => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | tuple vs => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | mutBorrow α τp τc => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | shrBorrow α τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | mutLoan α τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | shrLoan α τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | resBorrow α τp β τf => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | resLoan α τp τc β τf => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | box τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | adt T αs vs => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | cons T n vs ws => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | bot τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | symbolic s l => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | ifThenElse s τ₀ τ₁ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
  case fsymbolic =>
      intro Γ' Α₀ ins v s l he hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .symbolic he
      subst he
      cases f with
      | symbolic s' l' =>
          exact ⟨fun _ _ => by simp only [Value.substDecl]; exact .symbolic rfl,
            fun _ _ => by simp only [Value.substDecl]; exact .symbolic rfl⟩
      | var a => exact hdr.varForget hΓ hf d
      | lit l => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | tuple vs => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | mutBorrow α τp τc => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | shrBorrow α τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | mutLoan α τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | shrLoan α τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | resBorrow α τp β τf => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | resLoan α τp τc β τf => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | box τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | adt T αs vs => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | cons T n vs ws => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | bot τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | fnPtr fs f₀ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | ifThenElse s τ₀ τ₁ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
  case fifThenElse =>
      intro Γ' Α₀ ins v τ₀ τ₁ s he h₀ h₁ ih₀ ih₁ hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .ifThenElse he h₀ h₁
      subst he
      cases f with
      | ifThenElse s' f₀ f₁ => exact hf.variance.not_ifThenElse.elim
      | var a => exact hdr.varForget hΓ hf d
      | lit l => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | tuple vs => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | mutBorrow α τp τc => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | shrBorrow α τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | mutLoan α τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | shrLoan α τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | resBorrow α τp β τf => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | resLoan α τp τc β τf => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | box τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | adt T αs vs => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | cons T n vs ws => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | bot τ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | fnPtr fs f₀ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
      | symbolic s l => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case resLoanActivate => intros; trivial
  case resBorrowActivate => intros; trivial
  case resLoanDeadRight => intros; trivial
  case resBorrowRight => intros; trivial
  case fresLoan =>
      intro Γ' Α₀ ins v α β τp τc τf he hcurrent hfuture ihc ihf hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .resLoan he hcurrent hfuture
      subst he
      cases f with
      | resLoan γ gp gc δ gf =>
          obtain ⟨i, hi, rfl, hq, hmb, hml⟩ := hf.resLoan_components
          obtain ⟨d, rfl⟩ := LftVar.exists_monadLift_of_closed
            (Value.WellFormed.resLoan_iff.mp hf.wf).2.2.2.2.2.2
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
            injection he with hα₁ _ _ hβ₁ _
            rw [LftVar.monadLift_inj] at hα₁ hβ₁
            subst_vars
            refine .resLoan rfl ?_ ?_
            · simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
                (ihc hΓ hmb).1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some])
            · simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
                (ihf hΓ hml).1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
            injection he with hα₁ _ _ hβ₁ _
            rw [LftVar.monadLift_inj] at hα₁ hβ₁
            subst_vars
            refine .resLoan rfl ?_ ?_
            · simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
                (ihc hΓ hmb).2 hp (by simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some])
            · simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
                (ihf hΓ hml).2 hp (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
      | var a => exact hdr.varForget hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fresBorrow =>
      intro Γ' Α₀ ins v α β τp τf he hcurrent ih hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .resBorrow he hcurrent
      subst he
      cases f with
      | resBorrow γ gp δ gf =>
          obtain ⟨c, rfl⟩ := LftVar.exists_monadLift_of_closed
            (Value.WellFormed.resBorrow_iff.mp hf.wf).2.2.2.1
          obtain ⟨d, rfl⟩ := LftVar.exists_monadLift_of_closed
            (Value.WellFormed.resBorrow_iff.mp hf.wf).2.2.2.2
          have hmb := hf.resBorrow_component
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind] at he ⊢
            injection he with hα₁ _ hβ₁ _
            rw [LftVar.monadLift_inj] at hα₁ hβ₁
            subst_vars
            apply Forgettable.resBorrow rfl
            simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
              (ih hΓ hmb).1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind] at he ⊢
            injection he with hα₁ _ hβ₁ _
            rw [LftVar.monadLift_inj] at hα₁ hβ₁
            subst_vars
            apply Forgettable.resBorrow rfl
            simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
              (ih hΓ hmb).2 hp (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
      | var a => exact hdr.varForget hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case refl => intros; trivial
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanSubsumed => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case mutLoanDeadLeft => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case mutLoanRight => intros; trivial
  case mutLoanSame => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case cons => intros; trivial
  case consAdt => intros; trivial
  case adtStruct => intros; trivial
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fvar =>
      intro Γ' Α₀ ins v name he htv hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .var he htv
      subst he
      cases f with
      | var a => exact hdr.varForget hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fbox =>
      intro Γ' Α₀ ins v τ he hfg ih hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .box he hfg
      subst he
      cases f with
      | box g =>
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with heg
            exact .box rfl ((ih hΓ hf.box_inv).1 hp heg)
          · simp only [Value.substDecl] at he ⊢
            injection he with heg
            exact .box rfl ((ih hΓ hf.box_inv).2 hp heg)
      | var a => exact hdr.varForget hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case ftuple =>
      intro Γ' Α₀ ins v σs he hfg ih hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .tuple he hfg
      subst he
      cases f with
      | tuple gs =>
          have hg := hf.tuple_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hts
            subst hts
            refine .tuple rfl ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simp only [List.length_map]; omega) hΓ (hg i hi)).1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hts
            subst hts
            refine .tuple rfl ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simp only [List.length_map]; omega) hΓ (hg i hi)).2 hp
              (by simp only [List.getElem_map])
      | var a => exact hdr.varForget hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case flit =>
      intro Γ' Α₀ ins v tl he hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .lit he
      subst he
      cases f with
      | lit l =>
          refine ⟨fun _ _ => ?_, fun _ _ => ?_⟩
          · simp only [Value.substDecl]; exact .lit rfl
          · simp only [Value.substDecl]; exact .lit rfl
      | var a => exact hdr.varForget hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fmutBorrow =>
      intro Γ' Α₀ ins v β τp τc he hsub hfc _ ihfc hΓ p f hf
      have ihsub := Subtype.substDeclTrans hdr hsub
      have d : Forgettable D Δ Γ' Α₀ ins v := .mutBorrow he hsub hfc
      subst he
      have hkill : Ctx.Le Γ (Γ'.kill β) := Ctx.Le.trans hΓ (Ctx.Le.kill_self Γ' β)
      cases f with
      | mutBorrow γ gp gc =>
          obtain ⟨i, hi, rfl, hq, hgc⟩ := hf.mutBorrow_inv
          have hgp := hf.mutBorrow_inv_promise
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
            injection he with hβ hep hec
            rw [LftVar.monadLift_inj] at hβ
            subst hβ
            exact .mutBorrow rfl
              ((((ihsub hkill hgc).2 (ihsub hkill hgc).1 hgp (ihsub hkill hgp).1).1
                hp (Variance.reverse_le_reverse hp) hec hep).mono
                  (Ctx.Le.kill_le (hdr.lftAt hΓ hi (Variance.le_trans hp hq))))
              ((ihfc hΓ hgc).1 hp hec).change_alpha_inside
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
            injection he with hβ hep hec
            rw [LftVar.monadLift_inj] at hβ
            subst hβ
            exact .mutBorrow rfl
              ((((ihsub hkill hgc).2 (ihsub hkill hgc).1 hgp (ihsub hkill hgp).1).2
                hp (Variance.reverse_le_reverse hp) hec hep).mono
                  (Ctx.Le.kill_le (hdr.lftAt hΓ hi (Variance.le_trans hp hq))))
              ((ihfc hΓ hgc).2 hp hec).change_alpha_inside
      | var a => exact hdr.varForget hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fshrBorrow =>
      intro Γ' Α₀ ins v β τ he hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .shrBorrow he
      subst he
      cases f with
      | shrBorrow γ g =>
          obtain ⟨c, rfl⟩ := LftVar.exists_monadLift_of_closed
            (Value.WellFormed.shrBorrow_iff.mp hf.wf).2
          refine ⟨fun _ _ => ?_, fun _ _ => ?_⟩
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind]; exact .shrBorrow rfl
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind]; exact .shrBorrow rfl
      | var a => exact hdr.varForget hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fmutLoan =>
      intro Γ' Α₀ ins v β τ he hfg hcond ih hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .mutLoan he hfg hcond
      subst he
      cases f with
      | mutLoan γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
            injection he with hβ hτ
            rw [LftVar.monadLift_inj] at hβ
            subst hβ
            refine .mutLoan rfl ((ih hΓ hg).1 hp hτ) ?_
            rcases hcond with h | h
            · exact Or.inl h
            · exact Or.inr (LftDead.leDead h
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
            injection he with hβ hτ
            rw [LftVar.monadLift_inj] at hβ
            subst hβ
            refine .mutLoan rfl ((ih hΓ hg).2 hp hτ) ?_
            rcases hcond with h | h
            · exact Or.inl h
            · exact Or.inr (LftDead.leDead h
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
      | var a => exact hdr.varForget hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fshrLoan =>
      intro Γ' Α₀ ins v β τ he hfg hcond ih hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .shrLoan he hfg hcond
      subst he
      cases f with
      | shrLoan γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
            injection he with hβ hτ
            rw [LftVar.monadLift_inj] at hβ
            subst hβ
            refine .shrLoan rfl
              (((ih hΓ hg).1 hp hτ).change_alpha_insert
                (hcond.imp_right (Or.imp_right fun ⟨γ₀, hmem, hle⟩ =>
                  ⟨γ₀, Finset.mem_insert_of_mem hmem, hle⟩))
                (Finset.subset_insert _ _)) ?_
            rcases hcond with h | h | ⟨γ₀, hmem, hle⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl (LftDead.leDead h
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
            · exact Or.inr (Or.inr ⟨γ₀, hmem, LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)) hle⟩)
          · simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
            injection he with hβ hτ
            rw [LftVar.monadLift_inj] at hβ
            subst hβ
            refine .shrLoan rfl
              (((ih hΓ hg).2 hp hτ).change_alpha_insert
                (hcond.imp_right (Or.imp_right fun ⟨γ₀, hmem, hle⟩ =>
                  ⟨γ₀, Finset.mem_insert_of_mem hmem, hle⟩))
                (Finset.subset_insert _ _)) ?_
            rcases hcond with h | h | ⟨γ₀, hmem, hle⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl (LftDead.leDead h
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
            · exact Or.inr (Or.inr ⟨γ₀, hmem, LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)) hle⟩)
      | var a => exact hdr.varForget hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fadt =>
      intro Γ' Α₀ ins v U U_d bs σs
        he hd hlenα hlenτ hent hfg ih hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v :=
        .adt he hd hlenα hlenτ hent hfg
      subst he
      cases f with
      | adt U' cs gs =>
          obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
            (Value.WellFormed.adt_iff.mp hf.wf).2.2
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl,
              TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hd
            refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) ?_ ?_
            · refine AdtLftForgettable.ofComp hd
                (by simp only [List.length_map]) ?_ hent
              intro i hi
              simp only [List.length_map] at hi
              simp only [List.getElem_map]
              obtain ⟨l, hl, hcli, hle⟩ := hcl i (by simpa using hi)
              have hcli' : cs[i] = some (T_d.lifetimes[l]).name :=
                LftVar.ofOpt_inj.mp (by
                  simpa only [List.getElem_map, LftVar.monadLift_eq_ofOpt] using hcli)
              rw [hcli', Option.bind_some, Option.bind_some]
              exact hdr.lftAt hΓ hl (Variance.le_trans (Variance.le_compose hp) hle)
            · intro j hj hvj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ih j (by simp only [List.length_map]; omega) hvj hΓ
                (hgl j hj)).1
                (le_compose_of_ne_contra
                  (hD.forget_var_ne_contravariant hd (by omega) hvj) hp)
                (by simp only [List.getElem_map])
          · simp only [Value.substDecl,
              TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hd
            refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) ?_ ?_
            · refine AdtLftForgettable.ofComp hd
                (by simp only [List.length_map]) ?_ hent
              intro i hi
              simp only [List.length_map] at hi
              simp only [List.getElem_map]
              obtain ⟨l, hl, hcli, hle⟩ := hcl i (by simpa using hi)
              have hcli' : cs[i] = some (T_d.lifetimes[l]).name :=
                LftVar.ofOpt_inj.mp (by
                  simpa only [List.getElem_map, LftVar.monadLift_eq_ofOpt] using hcli)
              rw [hcli', Option.bind_some, Option.bind_some]
              exact LftComp.of_reverse
                (hdr.lftAt hΓ hl (Variance.le_trans (Variance.reverse_le_compose hp) hle))
            · intro j hj hvj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ih j (by simp only [List.length_map]; omega) hvj hΓ
                (hgl j hj)).2
                (le_compose_of_ne_contra
                  (hD.forget_var_ne_contravariant hd (by omega) hvj) hp)
                (by simp only [List.getElem_map])
      | var a => exact hdr.varForget hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fcons =>
      intro Γ' Α₀ ins v U U_d m σs us
        he hd hlenτ hn hlenυ hfg ih hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .cons he hd hlenτ hn hlenυ hfg
      subst he
      cases f with
      | cons U' m' gs ws =>
          obtain ⟨_, hfw⟩ := hf.cons_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hm hg hw
            subst hU; subst hm; subst hg; subst hw
            refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
              (by simpa only [List.length_map] using hlenυ) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ih k (by simp only [List.length_map]; omega) hΓ (hfw k hk)).1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hm hg hw
            subst hU; subst hm; subst hg; subst hw
            refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
              (by simpa only [List.length_map] using hlenυ) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ih k (by simp only [List.length_map]; omega) hΓ (hfw k hk)).2 hp
              (by simp only [List.getElem_map])
      | var a => exact hdr.varForget hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fstruct =>
      intro Γ' Α₀ ins v U U_d bs σs tf
        he hd hlenα hlenτ hone hex htf hfg ih hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .struct he hd hlenα hlenτ hone hex htf hfg
      subst he
      cases f with
      | adt U' cs gs =>
          obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
            (Value.WellFormed.adt_iff.mp hf.wf).2.2
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl,
              TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl := Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl_nil hD (n := 0) hd hgl).symm] at htf
            have htfl := congrArg List.length htf
            simp only [List.length_map] at htfl
            refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) hone hex
              (TypeDecl.fieldTypes_substDecl_nil hD (n := 0) hd hgl).symm ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ih k (by omega) hΓ (WfDeclTy.fieldType hD hd hf hex hk)).1 hp
              (by simp only [← htf, List.getElem_map])
          · simp only [Value.substDecl,
              TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl := Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl_nil hD (n := 0) hd hgl).symm] at htf
            have htfl := congrArg List.length htf
            simp only [List.length_map] at htfl
            refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) hone hex
              (TypeDecl.fieldTypes_substDecl_nil hD (n := 0) hd hgl).symm ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ih k (by omega) hΓ (WfDeclTy.fieldType hD hd hf hex hk)).2 hp
              (by simp only [← htf, List.getElem_map])
      | var a => exact hdr.varForget hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fbot =>
      intro Γ' Α₀ ins v τ he hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .bot he
      subst he
      cases f with
      | bot g =>
          refine ⟨fun _ _ => ?_, fun _ _ => ?_⟩
          · simp only [Value.substDecl]; exact .bot rfl
          · simp only [Value.substDecl]; exact .bot rfl
      | var a => exact hdr.varForget hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩

/-- **Assembling a header from `Subtype-Adt`'s own premises.**

`Forgettable.of_subtype`'s `adt` case has to manufacture a transport on the side
the recursion is *not* descending on, and this is the only place that needs one.
The lifetime and type-argument premises come straight from the rule; the four
subtyping transports and the two forgettability ones come from the induction
hypotheses at the type-argument premises (the `SubtypeV.ForgetComp` package).

The *shared* sub-header needs no extra input: a `Subtype` is a `SharedSubtype`
(`Subtype.toShared`), and shared subtyping is already known to be transitive. -/
theorem SubstHdrT.ofPositional {Γ : LftCtx} {T_d : TypeDecl}
    (hndl : (T_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hwf : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMV D Δ Γ (T_d.adtMode j .regular) (T_d.tyVarVariance j) τs[j] τs'[j])
    (hpost : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        Subtype D Δ Γ' Α w τs[j] → Subtype D Δ Γ' Α w (τs'[j]'(by omega)))
    (hpostRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        Subtype D Δ Γ' Α w (τs'[j]'(by omega)) → Subtype D Δ Γ' Α w τs[j])
    (hpre : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        Subtype D Δ Γ' Α (τs'[j]'(by omega)) w → Subtype D Δ Γ' Α τs[j] w)
    (hpreRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        Subtype D Δ Γ' Α τs[j] w → Subtype D Δ Γ' Α (τs'[j]'(by omega)) w)
    (hforget : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {ins : Bool}, Ctx.Le Γ Γ' →
        Forgettable D Δ Γ' Α ins (τs'[j]'(by omega)) → Forgettable D Δ Γ' Α ins τs[j])
    (hforgetRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {ins : Bool}, Ctx.Le Γ Γ' →
        Forgettable D Δ Γ' Α ins τs[j] → Forgettable D Δ Γ' Α ins (τs'[j]'(by omega)))
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ) :
    SubstHdrT D Δ Γ T_d αs αs' τs τs' := by
  have hin : ∀ j (hj : j < T_d.typeVars.length) (hlt : j < τs.length),
      tyDT T_d τs j hj = τs[j] ∧ tyDT T_d τs' j hj = τs'[j]'(by omega) := by
    intro j hj hlt
    constructor
    · simp only [tyDT, TypeDecl.tyArg_getElem hndt hj, List.getElem?_eq_getElem hlt,
        Option.getD_some]
    · simp only [tyDT, TypeDecl.tyArg_getElem hndt hj,
        List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some]
  have hout : ∀ j (hj : j < T_d.typeVars.length), ¬ j < τs.length →
      tyDT T_d τs j hj = tyDT T_d τs' j hj := by
    intro j hj hlt
    have h₁ : τs[j]? = none := List.getElem?_eq_none (by omega)
    have h₂ : τs'[j]? = none := List.getElem?_eq_none (by omega)
    simp only [tyDT, TypeDecl.tyArg_getElem hndt hj, h₁, h₂]
  have hvar : ∀ j (hj : j < T_d.typeVars.length) (hlt : j < τs.length),
      (T_d.typeVars[j]).variance = T_d.tyVarVariance j :=
    fun j hj _ => (TypeDecl.tyVarVariance_getElem hj).symm
  have hwfj : ∀ j (hj : j < τs.length), τs[j].WellFormedL D Δ := fun j hj =>
    hwf.args τs[j] (List.getElem_mem hj)
  have hwfj' : ∀ j (hj : j < τs'.length), τs'[j].WellFormedL D Δ := fun j hj =>
    hwf.args' τs'[j] (List.getElem_mem hj)
  refine SubstHdrT.ofCore ?_ (TypeDecl.lftArg_bridge hndl hlenα hα) ?_ ?_ ?_ ?_ ?_ ?_
  · -- the shared sub-header
    refine SubstHdr.ofPositional hndl hndt hwf hlenα hα hlenτ ?_ ?_ ?_ ?_
      (fun j hj hc => (hτ j hj).fnptr_of_adtMode hc) hargs hargs'
    · exact fun j hj hp _ _ hΓ h =>
        SubtypeM.transRule h
          (((SubtypeV.of_le hp (hτ j hj).of_adtMode).out_cov.toSharedRec).mono hΓ)
    · exact fun j hj hp _ _ hΓ h =>
        SubtypeM.transRule h
          (((SubtypeV.of_le hp (hτ j hj).of_adtMode).out_contra.toSharedRec).mono hΓ)
    · exact fun j hj hp _ _ hΓ h =>
        SubtypeM.transRule
          (((SubtypeV.of_le hp (hτ j hj).of_adtMode).out_cov.toSharedRec).mono hΓ) h
    · exact fun j hj hp _ _ hΓ h =>
        SubtypeM.transRule
          (((SubtypeV.of_le hp (hτ j hj).of_adtMode).out_contra.toSharedRec).mono hΓ) h
  · intro j hj hp Γ' Α w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).1] at h
      exact hpost j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [← hout j hj hlt]; exact h
  · intro j hj hp Γ' Α w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).2] at h
      exact hpostRev j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [hout j hj hlt]; exact h
  · intro j hj hp Γ' Α w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).2] at h
      exact hpre j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [hout j hj hlt]; exact h
  · intro j hj hp Γ' Α w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).1] at h
      exact hpreRev j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [← hout j hj hlt]; exact h
  · intro j hj hp Γ' Α ins hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).2] at h
      exact hforget j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [hout j hj hlt]; exact h
  · intro j hj hp Γ' Α ins hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).1] at h
      exact hforgetRev j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [← hout j hj hlt]; exact h


end BorrowCheck.BC

end
