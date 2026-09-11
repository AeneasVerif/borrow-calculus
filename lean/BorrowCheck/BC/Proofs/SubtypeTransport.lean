/-
  BorrowCheck.BC.Proofs.SubtypeTransport — composing an ADT header's variance
  transport onto one side of an arbitrary `Subtype` or `Forgettable` derivation.

  This is the full-subtyping twin of `SharedSubtype.substDeclTrans`, proved
  simultaneously with its `Forgettable` companion. The two must be mutual:

    * `Subtype-Bot` and the two `-Dead-Right` rules carry a `Forgettable`
      premise on the source, which moves in the third and fourth conjuncts, so
      the `Subtype` transport needs the `Forgettable` one;
    * `Forgettable-MutableBorrow` and `-MutableBorrow-Endable` carry `Subtype`
      premises, so the `Forgettable` transport needs the `Subtype` one.

  Neither needs *transitivity*: both merely compose a transport onto one side of
  an arbitrary derivation, and the header's type-argument premises are taken in
  already-composed, Γ-generalized form (`SubstHdrT`). That is what lets
  `TypeDecl.fieldTypes_forgettable` be proved here rather than downstream of
  `Subtype.forgettable_left`, which is what breaks the cycle blocking
  `Forgettable.of_subtype`.
-/
module

public import BorrowCheck.BC.Proofs.SharedTransitivity
public import BorrowCheck.BC.Proofs.ToShared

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
    the identity, which is all `TypeDecl.fieldTypes_forgettable` needs. -/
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
    (hg : g.WellFormed D T_d.boundTyVarCtx) :
    Compat D (g.substDecl T_d αs τs) (g.substDecl T_d αs' τs') :=
  hdr.shared.compat hg

/-- The *raw* variance-indexed header premises, recovered by feeding
    `Subtype.refl` to the composed forms. -/
private theorem SubstHdrT.tyV {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs') :
    ∀ j (hj : j < T_d.typeVars.length),
      SubtypeV D Δ Γ (T_d.typeVars[j]).variance
        (tyDT T_d τs j hj) (tyDT T_d τs' j hj) := by
  intro j hj
  cases hv : (T_d.typeVars[j]).variance with
  | covariant =>
      exact .covariant
        (hdr.post j hj (by rw [hv]; exact Variance.le_refl) (Ctx.Le.refl _) (.refl rfl))
  | contravariant =>
      exact .contravariant
        (hdr.preRev j hj (by rw [hv]; exact Variance.le_refl) (Ctx.Le.refl _) (.refl rfl))
  | invariant =>
      exact .invariant
        (hdr.post j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl rfl))
        (hdr.postRev j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl rfl))

/-- The header's variance transport itself. -/
private theorem SubstHdrT.transport {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {f : Value} (hf : WfDeclTy D false p T_d f) :
    SubtypeV D Δ Γ' p (f.substDecl T_d αs τs) (f.substDecl T_d αs' τs') :=
  hf.variance.substDecl hdr.shape
    (fun l hl => (hdr.lft l hl).mono hΓ)
    (fun j hj => (hdr.tyV j hj).mono hΓ)
    (fun j hj => (hdr.shared.tyV j hj).mono hΓ)
    rfl hdr.shared.wf hf.wf hf.arity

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
    {p : Variance} {a : String} (hf : WfDeclTy D false p T_d (.var a))
    {Α : LftSet} {v w : Value} (d : Subtype D Δ Γ' Α v w) :
    (.covariant ≤ p → w = (Value.var a).substDecl T_d αs τs →
       Subtype D Δ Γ' Α v ((Value.var a).substDecl T_d αs' τs')) ∧
    (.contravariant ≤ p → w = (Value.var a).substDecl T_d αs' τs' →
       Subtype D Δ Γ' Α v ((Value.var a).substDecl T_d αs τs)) ∧
    (.covariant ≤ p → v = (Value.var a).substDecl T_d αs' τs' →
       Subtype D Δ Γ' Α ((Value.var a).substDecl T_d αs τs) w) ∧
    (.contravariant ≤ p → v = (Value.var a).substDecl T_d αs τs →
       Subtype D Δ Γ' Α ((Value.var a).substDecl T_d αs' τs') w) := by
  cases hf.variance with
  | @var _ _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option Lifetime)) (ρs : List Value),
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
    {p : Variance} {a : String} (hf : WfDeclTy D false p T_d (.var a))
    {Α : LftSet} {ins : Bool} {g : Value} (h : Forgettable D Δ Γ' Α ins g) :
    (.covariant ≤ p → g = (Value.var a).substDecl T_d αs' τs' →
       Forgettable D Δ Γ' Α ins ((Value.var a).substDecl T_d αs τs)) ∧
    (.contravariant ≤ p → g = (Value.var a).substDecl T_d αs τs →
       Forgettable D Δ Γ' Α ins ((Value.var a).substDecl T_d αs' τs')) := by
  cases hf.variance with
  | @var _ _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option Lifetime)) (ρs : List Value),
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
      have hpi : p.compose Variance.invariant = Variance.invariant := by cases p <;> rfl
      rw [hpi]
      exact Variance.le_invariant

/-- A type parameter selected by a declaration's forget clause is never declared
    contravariant. -/
theorem DeclCtx.WellFormed.forget_var_ne_contravariant {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    {C : ForgetClause} (hC : U_d.forget = some C)
    {j : Nat} (hj : j < U_d.typeVars.length) {inside_j : Bool}
    (hvj : C.vars[j]? = some (some inside_j)) :
    U_d.tyVarVariance j ≠ Variance.contravariant := by
  have h := (hD.1 U U_d hd).2.2.2.2.1.2 C hC j hj inside_j hvj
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

private theorem sizeOf_list_pos (l : List Value) : 0 < sizeOf l := by
  cases l with
  | nil => simp
  | cons a as => simp only [List.cons.sizeOf_spec]; omega

private theorem sizeOf_getElem_lt {l : List Value} {i : Nat} (hi : i < l.length) :
    sizeOf l[i] < sizeOf l :=
  List.sizeOf_lt_of_mem (List.getElem_mem hi)

private theorem map_getElem_eq {α β : Type} {F : α → β} {l l' : List α}
    (he : l.map F = l'.map F) {i : Nat} (hi : i < l.length) (hi' : i < l'.length) :
    F l[i] = F l'[i] := by
  have h := List.getElem_of_eq he (i := i) (by simpa only [List.length_map] using hi)
  simpa only [List.getElem_map] using h

/-- A variance-indexed comparison is exactly the two directions the variance
    licenses. -/
private theorem subtypeV_of_dirs {Γ : LftCtx} {q : Variance} {a b : Value}
    (hfwd : Variance.covariant ≤ q → Subtype D Δ Γ ∅ a b)
    (hbwd : Variance.contravariant ≤ q → Subtype D Δ Γ ∅ b a) :
    SubtypeV D Δ Γ q a b := by
  cases q with
  | covariant => exact .covariant (hfwd Variance.le_refl)
  | contravariant => exact .contravariant (hbwd Variance.le_refl)
  | invariant => exact .invariant (hfwd Variance.le_invariant) (hbwd Variance.le_invariant)

/-- **Composing the header transport with itself across an equality.**

This is the `Subtype-Refl` case of the two-sided component of
`Subtype.substDeclTrans`: there `v = w`, so the two declared types `f` and `f₂`
are unrelated apart from having the *same* instantiation at `αs'`/`τs'`, and the
recursor supplies no induction hypothesis. So it is proved separately, by
recursion on the declared types rather than on a derivation.

Note that `σ'(f) = σ'(f₂)` does **not** give `σ(f) = σ(f₂)`: two distinct type
variables may be instantiated alike by `τs'` and differently by `τs`. What
carries the argument is that at every leaf the header's own transport applies,
and that a repeated *lifetime* binder still compares correctly because the two
occurrences are related through the shared instantiated lifetime. -/
private theorem SubstHdrT.eqInst {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hD : D.WellFormed) (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ') :
    ∀ (n : Nat) {f f₂ : Value}, sizeOf f + sizeOf f₂ < n →
      ∀ {p p₂ : Variance} {Α : LftSet},
      WfDeclTy D false p T_d f → WfDeclTy D false p₂ T_d f₂ →
      ((Variance.covariant ≤ p → Variance.contravariant ≤ p₂ →
          f.substDecl T_d αs' τs' = f₂.substDecl T_d αs' τs' →
          Subtype D Δ Γ' Α (f.substDecl T_d αs τs) (f₂.substDecl T_d αs τs)) ∧
       (Variance.contravariant ≤ p → Variance.covariant ≤ p₂ →
          f.substDecl T_d αs τs = f₂.substDecl T_d αs τs →
          Subtype D Δ Γ' Α (f.substDecl T_d αs' τs') (f₂.substDecl T_d αs' τs'))) := by
  have hsh : ∀ g : Value,
      (Value.substDecl T_d αs τs g).shape = (Value.substDecl T_d αs' τs' g).shape :=
    Value.shape_substDecl hdr.shape
  intro n
  induction n with
  | zero => intro f f₂ hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro f f₂ hn p p₂ Α hf hf₂
    by_cases hv : ∃ a : String, f = .var a
    · obtain ⟨a, rfl⟩ := hv
      exact ⟨fun hp₁ hp₂ he =>
          (hdr.varTrans hΓ hf
            ((hdr.transport hΓ hf₂).of_le hp₂).out_contra.of_empty_alpha).2.2.1 hp₁ he.symm,
        fun hp₁ hp₂ he =>
          (hdr.varTrans hΓ hf
            ((hdr.transport hΓ hf₂).of_le hp₂).out_cov.of_empty_alpha).2.2.2 hp₁ he.symm⟩
    by_cases hv₂ : ∃ b : String, f₂ = .var b
    · obtain ⟨b, rfl⟩ := hv₂
      exact ⟨fun hp₁ hp₂ he =>
          (hdr.varTrans hΓ hf₂
            ((hdr.transport hΓ hf).of_le hp₁).out_cov.of_empty_alpha).2.1 hp₂ he,
        fun hp₁ hp₂ he =>
          (hdr.varTrans hΓ hf₂
            ((hdr.transport hΓ hf).of_le hp₁).out_contra.of_empty_alpha).1 hp₂ he⟩
    cases f with
    | var a => exact absurd ⟨a, rfl⟩ hv
    | lit l =>
        cases f₂ with
        | var b => exact absurd ⟨b, rfl⟩ hv₂
        | lit l₂ =>
            exact ⟨fun _ _ he => .refl (by simpa only [Value.substDecl] using he),
              fun _ _ he => .refl (by simpa only [Value.substDecl] using he)⟩
        | _ => exact ⟨fun _ _ he => by simp [Value.substDecl] at he,
                 fun _ _ he => by simp [Value.substDecl] at he⟩
    | bot g =>
        cases f₂ with
        | var b => exact absurd ⟨b, rfl⟩ hv₂
        | bot g₂ =>
            refine ⟨fun _ _ he => ?_, fun _ _ he => ?_⟩
            · simp only [Value.substDecl] at he ⊢
              injection he with heg
              have hwg := hdr.compat (Value.WellFormed.bot_iff.mp hf.wf)
              have hwg₂ := hdr.compat (Value.WellFormed.bot_iff.mp hf₂.wf)
              exact (SubtypeV.botV ((heg ▸ hwg).trans hwg₂.symm)).out_cov.of_empty_alpha
            · simp only [Value.substDecl] at he ⊢
              injection he with heg
              have hwg := hdr.compat (Value.WellFormed.bot_iff.mp hf.wf)
              have hwg₂ := hdr.compat (Value.WellFormed.bot_iff.mp hf₂.wf)
              exact (SubtypeV.botV ((heg ▸ hwg.symm).trans hwg₂)).out_cov.of_empty_alpha
        | _ => exact ⟨fun _ _ he => by simp [Value.substDecl] at he,
                 fun _ _ he => by simp [Value.substDecl] at he⟩
    | box g =>
        cases f₂ with
        | var b => exact absurd ⟨b, rfl⟩ hv₂
        | box g₂ =>
            simp only [Value.box.sizeOf_spec] at hn
            have hr := ih (f := g) (f₂ := g₂) (Α := Α) (by omega) hf.box_inv hf₂.box_inv
            refine ⟨fun hp₁ hp₂ he => ?_, fun hp₁ hp₂ he => ?_⟩
            · simp only [Value.substDecl] at he ⊢
              injection he with heg
              exact .box rfl rfl (hr.1 hp₁ hp₂ heg)
            · simp only [Value.substDecl] at he ⊢
              injection he with heg
              exact .box rfl rfl (hr.2 hp₁ hp₂ heg)
        | _ => exact ⟨fun _ _ he => by simp [Value.substDecl] at he,
                 fun _ _ he => by simp [Value.substDecl] at he⟩
    | tuple gs =>
        cases f₂ with
        | var b => exact absurd ⟨b, rfl⟩ hv₂
        | tuple g₂s =>
            have hg := hf.tuple_inv
            have hg₂ := hf₂.tuple_inv
            simp only [Value.tuple.sizeOf_spec] at hn
            refine ⟨fun hp₁ hp₂ he => ?_, fun hp₁ hp₂ he => ?_⟩
            · simp only [Value.substDecl] at he ⊢
              injection he with heg
              have hlg : gs.length = g₂s.length := by
                simpa only [List.length_map] using congrArg List.length heg
              refine .tuple rfl rfl (by simp only [List.length_map]; omega) ?_
              intro i hi
              simp only [List.length_map] at hi
              simp only [List.getElem_map]
              have h1 := sizeOf_getElem_lt (l := gs) hi
              have h2 := sizeOf_getElem_lt (l := g₂s) (show i < g₂s.length by omega)
              exact (ih (by omega) (hg i hi) (hg₂ i (by omega))).1 hp₁ hp₂
                (map_getElem_eq heg hi (by omega))
            · simp only [Value.substDecl] at he ⊢
              injection he with heg
              have hlg : gs.length = g₂s.length := by
                simpa only [List.length_map] using congrArg List.length heg
              refine .tuple rfl rfl (by simp only [List.length_map]; omega) ?_
              intro i hi
              simp only [List.length_map] at hi
              simp only [List.getElem_map]
              have h1 := sizeOf_getElem_lt (l := gs) hi
              have h2 := sizeOf_getElem_lt (l := g₂s) (show i < g₂s.length by omega)
              exact (ih (by omega) (hg i hi) (hg₂ i (by omega))).2 hp₁ hp₂
                (map_getElem_eq heg hi (by omega))
        | _ => exact ⟨fun _ _ he => by simp [Value.substDecl] at he,
                 fun _ _ he => by simp [Value.substDecl] at he⟩
    | mutBorrow γ gp gc =>
        cases f₂ with
        | var b => exact absurd ⟨b, rfl⟩ hv₂
        | mutBorrow δ g₂p g₂c =>
            obtain ⟨i, hi, rfl, hq, hgc⟩ := hf.mutBorrow_inv
            obtain ⟨i₂, hi₂, rfl, hq₂, hg₂c⟩ := hf₂.mutBorrow_inv
            have hgp := hf.mutBorrow_inv_promise
            have hg₂p := hf₂.mutBorrow_inv_promise
            simp only [Value.mutBorrow.sizeOf_spec] at hn
            refine ⟨fun hp₁ hp₂ he => ?_, fun hp₁ hp₂ he => ?_⟩
            · simp only [Value.substDecl, Option.bind_some] at he ⊢
              injection he with hα hep hec
              have h₁ := hdr.lftAt hΓ hi (Variance.le_trans hp₁ hq)
              have h₂ := hdr.lftAt hΓ hi₂ (Variance.le_trans hp₂ hq₂)
              rw [hα] at h₁
              exact .mutBorrow rfl rfl (LftLe.trans h₂ h₁)
                ((ih (by omega) hg₂p hgp).1 (Variance.reverse_le_reverse hp₂)
                  (Variance.reverse_le_reverse hp₁) hep.symm)
                ((ih (by omega) hgc hg₂c).1 hp₁ hp₂ hec)
            · simp only [Value.substDecl, Option.bind_some] at he ⊢
              injection he with hα hep hec
              have h₁ := hdr.lftAt hΓ hi (Variance.le_trans hp₁ hq)
              have h₂ := hdr.lftAt hΓ hi₂ (Variance.le_trans hp₂ hq₂)
              rw [hα] at h₁
              exact .mutBorrow rfl rfl (LftLe.trans h₂ h₁)
                ((ih (by omega) hg₂p hgp).2 (Variance.reverse_le_reverse hp₂)
                  (Variance.reverse_le_reverse hp₁) hep.symm)
                ((ih (by omega) hgc hg₂c).2 hp₁ hp₂ hec)
        | _ => exact ⟨fun _ _ he => by simp [Value.substDecl] at he,
                 fun _ _ he => by simp [Value.substDecl] at he⟩
    | shrBorrow γ g =>
        cases f₂ with
        | var b => exact absurd ⟨b, rfl⟩ hv₂
        | shrBorrow δ g₂ =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrBorrow_inv
            obtain ⟨i₂, hi₂, rfl, hq₂, hg₂⟩ := hf₂.shrBorrow_inv
            refine ⟨fun hp₁ hp₂ he => ?_, fun hp₁ hp₂ he => ?_⟩
            · simp only [Value.substDecl, Option.bind_some] at he ⊢
              injection he with hα heg
              have h₁ := hdr.lftAt hΓ hi (Variance.le_trans hp₁ hq)
              have h₂ := hdr.lftAt hΓ hi₂ (Variance.le_trans hp₂ hq₂)
              rw [hα] at h₁
              have hA := ((hdr.shared.transport hΓ hg).of_le hp₁).out_cov
              rw [heg] at hA
              exact .shrBorrow rfl rfl (LftLe.trans h₂ h₁)
                (SharedSubtype.trans hD (hdr.shared.wfInst hg.wf) hA
                  ((hdr.shared.transport hΓ hg₂).of_le hp₂).out_contra)
            · simp only [Value.substDecl, Option.bind_some] at he ⊢
              injection he with hα heg
              have h₁ := hdr.lftAt hΓ hi (Variance.le_trans hp₁ hq)
              have h₂ := hdr.lftAt hΓ hi₂ (Variance.le_trans hp₂ hq₂)
              rw [hα] at h₁
              have hA := ((hdr.shared.transport hΓ hg).of_le hp₁).out_contra
              rw [heg] at hA
              exact .shrBorrow rfl rfl (LftLe.trans h₂ h₁)
                (SharedSubtype.trans hD (hdr.shared.wfInst' hg.wf) hA
                  ((hdr.shared.transport hΓ hg₂).of_le hp₂).out_cov)
        | _ => exact ⟨fun _ _ he => by simp [Value.substDecl] at he,
                 fun _ _ he => by simp [Value.substDecl] at he⟩
    | mutLoan γ g =>
        cases f₂ with
        | var b => exact absurd ⟨b, rfl⟩ hv₂
        | mutLoan δ g₂ =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            obtain ⟨i₂, hi₂, rfl, hq₂, hg₂⟩ := hf₂.mutLoan_inv
            simp only [Value.mutLoan.sizeOf_spec] at hn
            refine ⟨fun hp₁ hp₂ he => ?_, fun hp₁ hp₂ he => ?_⟩
            · simp only [Value.substDecl, Option.bind_some] at he ⊢
              injection he with hα heg
              have h₁ := hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp₁) hq)
              have h₂ := hdr.lftAt hΓ hi₂ (Variance.le_trans (Variance.reverse_le_reverse hp₂) hq₂)
              rw [← hα] at h₂
              exact .mutLoan rfl rfl (LftLe.trans h₁ h₂)
                ((ih (by omega) hg hg₂).1 hp₁ hp₂ heg)
            · simp only [Value.substDecl, Option.bind_some] at he ⊢
              injection he with hα heg
              have h₁ := hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp₁) hq)
              have h₂ := hdr.lftAt hΓ hi₂ (Variance.le_trans (Variance.reverse_le_reverse hp₂) hq₂)
              rw [hα] at h₁
              exact .mutLoan rfl rfl (LftLe.trans h₁ h₂)
                ((ih (by omega) hg hg₂).2 hp₁ hp₂ heg)
        | _ => exact ⟨fun _ _ he => by simp [Value.substDecl] at he,
                 fun _ _ he => by simp [Value.substDecl] at he⟩
    | shrLoan γ g =>
        cases f₂ with
        | var b => exact absurd ⟨b, rfl⟩ hv₂
        | shrLoan δ g₂ =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            obtain ⟨i₂, hi₂, rfl, hq₂, hg₂⟩ := hf₂.shrLoanRegular_inv
            simp only [Value.shrLoan.sizeOf_spec] at hn
            refine ⟨fun hp₁ hp₂ he => ?_, fun hp₁ hp₂ he => ?_⟩
            · simp only [Value.substDecl, Option.bind_some] at he ⊢
              injection he with hα heg
              have h₁ := hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp₁) hq)
              have h₂ := hdr.lftAt hΓ hi₂ (Variance.le_trans (Variance.reverse_le_reverse hp₂) hq₂)
              rw [← hα] at h₂
              exact .shrLoan rfl rfl (LftLe.trans h₁ h₂)
                ((ih (by omega) hg hg₂).1 hp₁ hp₂ heg)
            · simp only [Value.substDecl, Option.bind_some] at he ⊢
              injection he with hα heg
              have h₁ := hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp₁) hq)
              have h₂ := hdr.lftAt hΓ hi₂ (Variance.le_trans (Variance.reverse_le_reverse hp₂) hq₂)
              rw [hα] at h₁
              exact .shrLoan rfl rfl (LftLe.trans h₁ h₂)
                ((ih (by omega) hg hg₂).2 hp₁ hp₂ heg)
        | _ => exact ⟨fun _ _ he => by simp [Value.substDecl] at he,
                 fun _ _ he => by simp [Value.substDecl] at he⟩
    | adt U cs gs =>
        cases f₂ with
        | var b => exact absurd ⟨b, rfl⟩ hv₂
        | adt U₂ cs₂ gs₂ =>
            obtain ⟨⟨U_d, hd, _, _⟩, _⟩ := Value.WellFormed.adt_iff.mp hf.wf
            obtain ⟨⟨U_d₂, hd₂, _, _⟩, _⟩ := Value.WellFormed.adt_iff.mp hf₂.wf
            obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hd
            obtain ⟨_, hcl₂, _, hgl₂⟩ := hf₂.adt_inv hd₂
            simp only [Value.adt.sizeOf_spec] at hn
            refine ⟨fun hp₁ hp₂ he => ?_, fun hp₁ hp₂ he => ?_⟩
            · simp only [Value.substDecl] at he ⊢
              injection he with hU hcse hgse
              subst hU
              cases hd.unique hd₂
              have hlc : cs.length = cs₂.length := by
                simpa only [List.length_map] using congrArg List.length hcse
              have hlg : gs.length = gs₂.length := by
                simpa only [List.length_map] using congrArg List.length hgse
              refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
                (by simp only [List.length_map]; omega) ?_
              · intro i hi
                simp only [List.length_map] at hi
                simp only [List.getElem_map]
                obtain ⟨l, hl, hcli, hle⟩ := hcl i hi
                obtain ⟨l₂, hl₂, hcli₂, hle₂⟩ := hcl₂ i (by omega)
                have hmid := map_getElem_eq hcse hi (show i < cs₂.length by omega)
                rw [hcli, hcli₂] at hmid ⊢
                simp only [Option.bind_some] at hmid ⊢
                have h₁ := hdr.lftAt hΓ hl (Variance.le_trans (Variance.le_compose hp₁) hle)
                have h₂ := LftComp.of_reverse
                  (hdr.lftAt hΓ hl₂ (Variance.le_trans (Variance.reverse_le_compose hp₂) hle₂))
                rw [hmid] at h₁
                exact LftComp.trans h₁ h₂
              · intro j hj
                simp only [List.length_map] at hj
                simp only [List.getElem_map]
                have h1 := sizeOf_getElem_lt (l := gs) hj
                have h2 := sizeOf_getElem_lt (l := gs₂) (show j < gs₂.length by omega)
                refine subtypeV_of_dirs (fun hc => ?_) (fun hc => ?_)
                · exact (ih (by omega) (hgl j hj) (hgl₂ j (by omega))).1
                    (Variance.le_trans hc (Variance.le_compose hp₁))
                    (Variance.le_trans (Variance.reverse_le_reverse hc)
                      (Variance.reverse_le_compose hp₂))
                    (map_getElem_eq hgse hj (by omega))
                · exact (ih (by omega) (hgl₂ j (by omega)) (hgl j hj)).1
                    (Variance.le_trans (Variance.reverse_le_reverse hc)
                      (Variance.reverse_le_compose hp₂))
                    (Variance.le_trans hc (Variance.le_compose hp₁))
                    (map_getElem_eq hgse hj (by omega)).symm
            · simp only [Value.substDecl] at he ⊢
              injection he with hU hcse hgse
              subst hU
              cases hd.unique hd₂
              have hlc : cs.length = cs₂.length := by
                simpa only [List.length_map] using congrArg List.length hcse
              have hlg : gs.length = gs₂.length := by
                simpa only [List.length_map] using congrArg List.length hgse
              refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
                (by simp only [List.length_map]; omega) ?_
              · intro i hi
                simp only [List.length_map] at hi
                simp only [List.getElem_map]
                obtain ⟨l, hl, hcli, hle⟩ := hcl i hi
                obtain ⟨l₂, hl₂, hcli₂, hle₂⟩ := hcl₂ i (by omega)
                have hmid := map_getElem_eq hcse hi (show i < cs₂.length by omega)
                rw [hcli, hcli₂] at hmid ⊢
                simp only [Option.bind_some] at hmid ⊢
                have h₁ := LftComp.of_reverse
                  (hdr.lftAt hΓ hl (Variance.le_trans (Variance.reverse_le_compose hp₁) hle))
                have h₂ := hdr.lftAt hΓ hl₂ (Variance.le_trans (Variance.le_compose hp₂) hle₂)
                rw [← hmid] at h₂
                exact LftComp.trans h₁ h₂
              · intro j hj
                simp only [List.length_map] at hj
                simp only [List.getElem_map]
                have h1 := sizeOf_getElem_lt (l := gs) hj
                have h2 := sizeOf_getElem_lt (l := gs₂) (show j < gs₂.length by omega)
                refine subtypeV_of_dirs (fun hc => ?_) (fun hc => ?_)
                · exact (ih (by omega) (hgl j hj) (hgl₂ j (by omega))).2
                    (Variance.le_trans (Variance.reverse_le_reverse hc)
                      (Variance.reverse_le_compose hp₁))
                    (Variance.le_trans hc (Variance.le_compose hp₂))
                    (map_getElem_eq hgse hj (by omega))
                · exact (ih (by omega) (hgl₂ j (by omega)) (hgl j hj)).2
                    (Variance.le_trans hc (Variance.le_compose hp₂))
                    (Variance.le_trans (Variance.reverse_le_reverse hc)
                      (Variance.reverse_le_compose hp₁))
                    (map_getElem_eq hgse hj (by omega)).symm
        | _ => exact ⟨fun _ _ he => by simp [Value.substDecl] at he,
                 fun _ _ he => by simp [Value.substDecl] at he⟩
    | cons U m cs gs ws =>
        cases f₂ with
        | var b => exact absurd ⟨b, rfl⟩ hv₂
        | cons U₂ m₂ cs₂ gs₂ ws₂ =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            obtain ⟨hfa₂, hfw₂⟩ := hf₂.cons_inv
            have hpw := sizeOf_list_pos ws
            have hpw₂ := sizeOf_list_pos ws₂
            simp only [Value.cons.sizeOf_spec] at hn
            have hszadt : sizeOf (Value.adt U cs gs) + sizeOf (Value.adt U₂ cs₂ gs₂) < n := by
              simp only [Value.adt.sizeOf_spec]; omega
            refine ⟨fun hp₁ hp₂ he => ?_, fun hp₁ hp₂ he => ?_⟩
            · simp only [Value.substDecl] at he ⊢
              injection he with hU hm hcse hgse hwse
              subst hU; subst hm
              have hlw : ws.length = ws₂.length := by
                simpa only [List.length_map] using congrArg List.length hwse
              have hadt' := (ih (Α := Α) hszadt hfa hfa₂).1 hp₁ hp₂
                (by simp only [Value.substDecl, hcse, hgse])
              simp only [Value.substDecl] at hadt'
              refine .cons rfl rfl hadt' (by simp only [List.length_map]; omega) ?_
              intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              have h1 := sizeOf_getElem_lt (l := ws) hk
              have h2 := sizeOf_getElem_lt (l := ws₂) (show k < ws₂.length by omega)
              exact (ih (by omega) (hfw k hk) (hfw₂ k (by omega))).1 hp₁ hp₂
                (map_getElem_eq hwse hk (by omega))
            · simp only [Value.substDecl] at he ⊢
              injection he with hU hm hcse hgse hwse
              subst hU; subst hm
              have hlw : ws.length = ws₂.length := by
                simpa only [List.length_map] using congrArg List.length hwse
              have hadt' := (ih (Α := Α) hszadt hfa hfa₂).2 hp₁ hp₂
                (by simp only [Value.substDecl, hcse, hgse])
              simp only [Value.substDecl] at hadt'
              refine .cons rfl rfl hadt' (by simp only [List.length_map]; omega) ?_
              intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              have h1 := sizeOf_getElem_lt (l := ws) hk
              have h2 := sizeOf_getElem_lt (l := ws₂) (show k < ws₂.length by omega)
              exact (ih (by omega) (hfw k hk) (hfw₂ k (by omega))).2 hp₁ hp₂
                (map_getElem_eq hwse hk (by omega))
        | _ => exact ⟨fun _ _ he => by simp [Value.substDecl] at he,
                 fun _ _ he => by simp [Value.substDecl] at he⟩

/-- The header of a *lifetime-only* comparison. With the same type arguments on
    both sides every type-argument transport — subtyping and forgettability
    alike — is the identity, so only the lifetime comparisons have to be
    supplied. This is the shape `TypeDecl.fieldTypes_forgettable` needs, where
    `AdtLftForgettable`'s witness differs from the actual arguments in its
    lifetimes only. -/
theorem SubstHdrT.ofLft {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs : List Value}
    (hwf : SubstWfOk D T_d Δ τs τs)
    (hlft : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) :
    SubstHdrT D Δ Γ T_d αs αs' τs τs where
  shared :=
    { wf := hwf
      lft := hlft
      post := by intro _ _ _ _ _ _ h; exact h
      postRev := by intro _ _ _ _ _ _ h; exact h
      pre := by intro _ _ _ _ _ _ h; exact h
      preRev := by intro _ _ _ _ _ _ h; exact h }
  lft := hlft
  post := by intro _ _ _ _ _ _ _ h; exact h
  postRev := by intro _ _ _ _ _ _ _ h; exact h
  pre := by intro _ _ _ _ _ _ _ h; exact h
  preRev := by intro _ _ _ _ _ _ _ h; exact h
  forget := by intro _ _ _ _ _ _ _ h; exact h
  forgetRev := by intro _ _ _ _ _ _ _ h; exact h

/-- **Composing an arbitrary derivation with an ADT header's variance transport,
at the full subtyping level.**

Writing `A = σ(f)` and `B = σ'(f)` for the two instantiations of a well-varianced
declared type `f`, `WfVariance.substDecl` gives `SubtypeV p A B`. The conjuncts
below are the ways of composing that transport onto one side of an arbitrary
derivation; `.covariant ≤ p` is exactly "the transport supplies `A ≤ B`".

Proved simultaneously for `Subtype`, `SubtypeV` and `Forgettable`: `Subtype-Bot`
and the two `-Dead-Right` rules move a `Forgettable` premise, and
`Forgettable-MutableBorrow` moves a `Subtype` premise. -/
private theorem Subtype.substDeclTrans (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs')
    {Γ₀ : LftCtx} {Α : LftSet} {v₀ w₀ : Value} (d : Subtype D Δ Γ₀ Α v₀ w₀) :
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
      ((.covariant ≤ p → w₀ = f.substDecl T_d αs τs →
          Subtype D Δ Γ₀ Α v₀ (f.substDecl T_d αs' τs')) ∧
       (.contravariant ≤ p → w₀ = f.substDecl T_d αs' τs' →
          Subtype D Δ Γ₀ Α v₀ (f.substDecl T_d αs τs)) ∧
       (.covariant ≤ p → v₀ = f.substDecl T_d αs' τs' →
          Subtype D Δ Γ₀ Α (f.substDecl T_d αs τs) w₀) ∧
       (.contravariant ≤ p → v₀ = f.substDecl T_d αs τs →
          Subtype D Δ Γ₀ Α (f.substDecl T_d αs' τs') w₀)) ∧
      (((.covariant ≤ p → w₀ = f.substDecl T_d αs τs →
            Subtype D Δ Γ₀ Α v₀ (f.substDecl T_d αs' τs')) ∧
         (.contravariant ≤ p → w₀ = f.substDecl T_d αs' τs' →
            Subtype D Δ Γ₀ Α v₀ (f.substDecl T_d αs τs)) ∧
         (.covariant ≤ p → v₀ = f.substDecl T_d αs' τs' →
            Subtype D Δ Γ₀ Α (f.substDecl T_d αs τs) w₀) ∧
         (.contravariant ≤ p → v₀ = f.substDecl T_d αs τs →
            Subtype D Δ Γ₀ Α (f.substDecl T_d αs' τs') w₀)) →
        ∀ {p₂ : Variance} {f₂ : Value}, WfDeclTy D false p₂ T_d f₂ →
        ((.covariant ≤ p₂ → w₀ = f₂.substDecl T_d αs τs →
            Subtype D Δ Γ₀ Α v₀ (f₂.substDecl T_d αs' τs')) ∧
         (.contravariant ≤ p₂ → w₀ = f₂.substDecl T_d αs' τs' →
            Subtype D Δ Γ₀ Α v₀ (f₂.substDecl T_d αs τs)) ∧
         (.covariant ≤ p₂ → v₀ = f₂.substDecl T_d αs' τs' →
            Subtype D Δ Γ₀ Α (f₂.substDecl T_d αs τs) w₀) ∧
         (.contravariant ≤ p₂ → v₀ = f₂.substDecl T_d αs τs →
            Subtype D Δ Γ₀ Α (f₂.substDecl T_d αs' τs') w₀)) →
        (.covariant ≤ p → .contravariant ≤ p₂ →
           v₀ = f.substDecl T_d αs' τs' → w₀ = f₂.substDecl T_d αs' τs' →
           Subtype D Δ Γ₀ Α (f.substDecl T_d αs τs) (f₂.substDecl T_d αs τs)) ∧
        (.contravariant ≤ p → .covariant ≤ p₂ →
           v₀ = f.substDecl T_d αs τs → w₀ = f₂.substDecl T_d αs τs →
           Subtype D Δ Γ₀ Α (f.substDecl T_d αs' τs') (f₂.substDecl T_d αs' τs'))) := by
  have hsh : ∀ g : Value,
      (Value.substDecl T_d αs τs g).shape = (Value.substDecl T_d αs' τs' g).shape :=
    Value.shape_substDecl hdr.shape
  refine Subtype.rec
    (motive_1 := fun Γ' Α v w _ =>
      Ctx.Le Γ Γ' → ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
        ((.covariant ≤ p → w = f.substDecl T_d αs τs →
            Subtype D Δ Γ' Α v (f.substDecl T_d αs' τs')) ∧
         (.contravariant ≤ p → w = f.substDecl T_d αs' τs' →
            Subtype D Δ Γ' Α v (f.substDecl T_d αs τs)) ∧
         (.covariant ≤ p → v = f.substDecl T_d αs' τs' →
            Subtype D Δ Γ' Α (f.substDecl T_d αs τs) w) ∧
         (.contravariant ≤ p → v = f.substDecl T_d αs τs →
            Subtype D Δ Γ' Α (f.substDecl T_d αs' τs') w)) ∧
        (((.covariant ≤ p → w = f.substDecl T_d αs τs →
              Subtype D Δ Γ' Α v (f.substDecl T_d αs' τs')) ∧
           (.contravariant ≤ p → w = f.substDecl T_d αs' τs' →
              Subtype D Δ Γ' Α v (f.substDecl T_d αs τs)) ∧
           (.covariant ≤ p → v = f.substDecl T_d αs' τs' →
              Subtype D Δ Γ' Α (f.substDecl T_d αs τs) w) ∧
           (.contravariant ≤ p → v = f.substDecl T_d αs τs →
              Subtype D Δ Γ' Α (f.substDecl T_d αs' τs') w)) →
          ∀ {p₂ : Variance} {f₂ : Value}, WfDeclTy D false p₂ T_d f₂ →
          ((.covariant ≤ p₂ → w = f₂.substDecl T_d αs τs →
              Subtype D Δ Γ' Α v (f₂.substDecl T_d αs' τs')) ∧
           (.contravariant ≤ p₂ → w = f₂.substDecl T_d αs' τs' →
              Subtype D Δ Γ' Α v (f₂.substDecl T_d αs τs)) ∧
           (.covariant ≤ p₂ → v = f₂.substDecl T_d αs' τs' →
              Subtype D Δ Γ' Α (f₂.substDecl T_d αs τs) w) ∧
           (.contravariant ≤ p₂ → v = f₂.substDecl T_d αs τs →
              Subtype D Δ Γ' Α (f₂.substDecl T_d αs' τs') w)) →
          (.covariant ≤ p → .contravariant ≤ p₂ →
             v = f.substDecl T_d αs' τs' → w = f₂.substDecl T_d αs' τs' →
             Subtype D Δ Γ' Α (f.substDecl T_d αs τs) (f₂.substDecl T_d αs τs)) ∧
          (.contravariant ≤ p → .covariant ≤ p₂ →
             v = f.substDecl T_d αs τs → w = f₂.substDecl T_d αs τs →
             Subtype D Δ Γ' Α (f.substDecl T_d αs' τs') (f₂.substDecl T_d αs' τs'))))
    (motive_2 := fun Γ' q a b _ =>
      Ctx.Le Γ Γ' → ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
        ((q ≤ p → b = f.substDecl T_d αs τs →
            SubtypeV D Δ Γ' q a (f.substDecl T_d αs' τs')) ∧
         (q.reverse ≤ p → b = f.substDecl T_d αs' τs' →
            SubtypeV D Δ Γ' q a (f.substDecl T_d αs τs)) ∧
         (q ≤ p → a = f.substDecl T_d αs' τs' →
            SubtypeV D Δ Γ' q (f.substDecl T_d αs τs) b) ∧
         (q.reverse ≤ p → a = f.substDecl T_d αs τs →
            SubtypeV D Δ Γ' q (f.substDecl T_d αs' τs') b)) ∧
        (((q ≤ p → b = f.substDecl T_d αs τs →
              SubtypeV D Δ Γ' q a (f.substDecl T_d αs' τs')) ∧
           (q.reverse ≤ p → b = f.substDecl T_d αs' τs' →
              SubtypeV D Δ Γ' q a (f.substDecl T_d αs τs)) ∧
           (q ≤ p → a = f.substDecl T_d αs' τs' →
              SubtypeV D Δ Γ' q (f.substDecl T_d αs τs) b) ∧
           (q.reverse ≤ p → a = f.substDecl T_d αs τs →
              SubtypeV D Δ Γ' q (f.substDecl T_d αs' τs') b)) →
          ∀ {p₂ : Variance} {f₂ : Value}, WfDeclTy D false p₂ T_d f₂ →
          ((q ≤ p₂ → b = f₂.substDecl T_d αs τs →
              SubtypeV D Δ Γ' q a (f₂.substDecl T_d αs' τs')) ∧
           (q.reverse ≤ p₂ → b = f₂.substDecl T_d αs' τs' →
              SubtypeV D Δ Γ' q a (f₂.substDecl T_d αs τs)) ∧
           (q ≤ p₂ → a = f₂.substDecl T_d αs' τs' →
              SubtypeV D Δ Γ' q (f₂.substDecl T_d αs τs) b) ∧
           (q.reverse ≤ p₂ → a = f₂.substDecl T_d αs τs →
              SubtypeV D Δ Γ' q (f₂.substDecl T_d αs' τs') b)) →
          (q ≤ p → q.reverse ≤ p₂ →
             a = f.substDecl T_d αs' τs' → b = f₂.substDecl T_d αs' τs' →
             SubtypeV D Δ Γ' q (f.substDecl T_d αs τs) (f₂.substDecl T_d αs τs)) ∧
          (q.reverse ≤ p → q ≤ p₂ →
             a = f.substDecl T_d αs τs → b = f₂.substDecl T_d αs τs →
             SubtypeV D Δ Γ' q (f.substDecl T_d αs' τs') (f₂.substDecl T_d αs' τs'))))
    (motive_3 := fun Γ' Α ins g _ =>
      Ctx.Le Γ Γ' → ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
        (.covariant ≤ p → g = f.substDecl T_d αs' τs' →
           Forgettable D Δ Γ' Α ins (f.substDecl T_d αs τs)) ∧
        (.contravariant ≤ p → g = f.substDecl T_d αs τs →
           Forgettable D Δ Γ' Α ins (f.substDecl T_d αs' τs')))
    ?refl ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
    ?fmutLoan ?fshrLoan ?fadt ?fcons ?fstruct ?fbot
    d
  case transRule =>
      /- The transported halves compose with the *untransported* other half:
         only one endpoint of each premise has to be an instantiation. -/
      intro Γ' _ _ _ _ d₀ d₁ ih₀ ih₁ hΓ p f hf
      refine ⟨⟨fun hp he => .transRule d₀ ((ih₁ hΓ hf).1.1 hp he),
          fun hp he => .transRule d₀ ((ih₁ hΓ hf).1.2.1 hp he),
          fun hp he => .transRule ((ih₀ hΓ hf).1.2.2.1 hp he) d₁,
          fun hp he => .transRule ((ih₀ hΓ hf).1.2.2.2 hp he) d₁⟩, ?_⟩
      intro _ p₂ f₂ hf₂ _
      exact ⟨fun hp hp₂ he₀ he₁ =>
          .transRule ((ih₀ hΓ hf).1.2.2.1 hp he₀) ((ih₁ hΓ hf₂).1.2.1 hp₂ he₁),
        fun hp hp₂ he₀ he₁ =>
          .transRule ((ih₀ hΓ hf).1.2.2.2 hp he₀) ((ih₁ hΓ hf₂).1.1 hp₂ he₁)⟩
  case refl =>
      intro Γ' _ v w he₀ hΓ p f hf
      subst he₀
      refine ⟨?_, ?_⟩
      exact ⟨fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov.of_empty_alpha,
        fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra.of_empty_alpha,
        fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov.of_empty_alpha,
        fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra.of_empty_alpha⟩
      intro _ p₂ f₂ hf₂ _
      exact ⟨fun hp₁ hp₂ he₁ he₂ =>
          (hdr.eqInst hD hΓ (sizeOf f + sizeOf f₂ + 1) (by omega) hf hf₂).1 hp₁ hp₂
            (he₁.symm.trans he₂),
        fun hp₁ hp₂ he₁ he₂ =>
          (hdr.eqInst hD hΓ (sizeOf f + sizeOf f₂ + 1) (by omega) hf hf₂).2 hp₁ hp₂
            (he₁.symm.trans he₂)⟩
  case mutBorrow =>
      intro Γ' Α₀ v w α β τp τ'p τc τ'c he0 he1 hle hprom hcur ihp ihc hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .mutBorrow he0 he1 hle hprom hcur
      subst he0; subst he1
      refine ⟨?_, ?_⟩
      cases f with
      | mutBorrow γ gp gc =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutBorrow_inv
          have hgp := hf.mutBorrow_inv_promise
          have hcov : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hcon : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hgpe hgce
            exact .mutBorrow rfl rfl (LftLe.trans (hcov hp) (hβ ▸ hle))
              ((ihp hΓ hgp).1.2.2.2 (Variance.reverse_le_reverse hp) hgpe)
              ((ihc hΓ hg).1.1 hp hgce)
          · injection he with hβ hgpe hgce
            exact .mutBorrow rfl rfl (LftLe.trans (hcon hp) (hβ ▸ hle))
              ((ihp hΓ hgp).1.2.2.1 (Variance.reverse_le_reverse hp) hgpe)
              ((ihc hΓ hg).1.2.1 hp hgce)
          · injection he with hα hgpe hgce
            exact .mutBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcov hp))
              ((ihp hΓ hgp).1.2.1 (Variance.reverse_le_reverse hp) hgpe)
              ((ihc hΓ hg).1.2.2.1 hp hgce)
          · injection he with hα hgpe hgce
            exact .mutBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcon hp))
              ((ihp hΓ hgp).1.1 (Variance.reverse_le_reverse hp) hgpe)
              ((ihc hΓ hg).1.2.2.2 hp hgce)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      intro hone p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.2.1 hp₂ he₂)).2.2.1 hp₁ he₁
        | mutBorrow γ gp gc =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.1 hp₁ he₁)).2.1 hp₂ he₂
            | mutBorrow δ g₂p g₂c =>
                obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutBorrow_inv
                obtain ⟨i₂, hi₂, rfl, hq₂, hg₂⟩ := hf₂.mutBorrow_inv
                have hgp := hf.mutBorrow_inv_promise
                have hg₂p := hf₂.mutBorrow_inv_promise
                simp only [Value.substDecl, Option.bind_some] at he₁ he₂ ⊢
                injection he₁ with hα hτp hτc
                injection he₂ with hβ hτ'p hτ'c
                subst hα; subst hβ
                exact .mutBorrow rfl rfl
                  (LftLe.trans (hdr.lftAt hΓ hi₂ (Variance.le_trans hp₂ hq₂))
                    (LftLe.trans hle (hdr.lftAt hΓ hi (Variance.le_trans hp₁ hq))))
                  (((ihp hΓ hg₂p).2 (ihp hΓ hg₂p).1 hgp (ihp hΓ hgp).1).1
                    (Variance.reverse_le_reverse hp₂) (Variance.reverse_le_reverse hp₁) hτ'p hτp)
                  (((ihc hΓ hg).2 (ihc hΓ hg).1 hg₂ (ihc hΓ hg₂).1).1 hp₁ hp₂ hτc hτ'c)
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.1 hp₂ he₂)).2.2.2 hp₁ he₁
        | mutBorrow γ gp gc =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.2 hp₁ he₁)).1 hp₂ he₂
            | mutBorrow δ g₂p g₂c =>
                obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutBorrow_inv
                obtain ⟨i₂, hi₂, rfl, hq₂, hg₂⟩ := hf₂.mutBorrow_inv
                have hgp := hf.mutBorrow_inv_promise
                have hg₂p := hf₂.mutBorrow_inv_promise
                simp only [Value.substDecl, Option.bind_some] at he₁ he₂ ⊢
                injection he₁ with hα hτp hτc
                injection he₂ with hβ hτ'p hτ'c
                subst hα; subst hβ
                exact .mutBorrow rfl rfl
                  (LftLe.trans (hdr.lftAt hΓ hi₂ (Variance.le_trans hp₂ hq₂))
                    (LftLe.trans hle (hdr.lftAt hΓ hi (Variance.le_trans hp₁ hq))))
                  (((ihp hΓ hg₂p).2 (ihp hΓ hg₂p).1 hgp (ihp hΓ hgp).1).2
                    (Variance.reverse_le_reverse hp₂) (Variance.reverse_le_reverse hp₁) hτ'p hτp)
                  (((ihc hΓ hg).2 (ihc hΓ hg).1 hg₂ (ihc hΓ hg₂).1).2 hp₁ hp₂ hτc hτ'c)
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
  case shrBorrow =>
      intro Γ' Α₀ v w α β τ τ' he0 he1 hle hss hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .shrBorrow he0 he1 hle hss
      subst he0; subst he1
      refine ⟨?_, ?_⟩
      cases f with
      | shrBorrow γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrBorrow_inv
          have hcov : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hcon : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hst := SharedSubtype.substDeclTrans hD hdr.shared hss hΓ hg
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hge
            exact .shrBorrow rfl rfl (LftLe.trans (hcov hp) (hβ ▸ hle)) (hst.1 hp hge)
          · injection he with hβ hge
            exact .shrBorrow rfl rfl (LftLe.trans (hcon hp) (hβ ▸ hle)) (hst.2.1 hp hge)
          · injection he with hα hge
            exact .shrBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcov hp)) (hst.2.2.1 hp hge)
          · injection he with hα hge
            exact .shrBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcon hp)) (hst.2.2.2 hp hge)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      intro hone p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.2.1 hp₂ he₂)).2.2.1 hp₁ he₁
        | shrBorrow γ g =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.1 hp₁ he₁)).2.1 hp₂ he₂
            | shrBorrow δ g₂ =>
                obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrBorrow_inv
                obtain ⟨i₂, hi₂, rfl, hq₂, hg₂⟩ := hf₂.shrBorrow_inv
                simp only [Value.substDecl, Option.bind_some] at he₁ he₂ ⊢
                injection he₁ with hα hτ
                injection he₂ with hβ hτ'
                subst hα; subst hβ; subst hτ; subst hτ'
                exact .shrBorrow rfl rfl
                  (LftLe.trans (hdr.lftAt hΓ hi₂ (Variance.le_trans hp₂ hq₂))
                    (LftLe.trans hle (hdr.lftAt hΓ hi (Variance.le_trans hp₁ hq))))
                  (SharedSubtype.trans hD (hdr.shared.wfInst hg.wf)
                    ((hdr.shared.transport hΓ hg).of_le hp₁).out_cov
                    (SharedSubtype.trans hD (hdr.shared.wfInst' hg.wf) hss
                      ((hdr.shared.transport hΓ hg₂).of_le hp₂).out_contra))
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.1 hp₂ he₂)).2.2.2 hp₁ he₁
        | shrBorrow γ g =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.2 hp₁ he₁)).1 hp₂ he₂
            | shrBorrow δ g₂ =>
                obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrBorrow_inv
                obtain ⟨i₂, hi₂, rfl, hq₂, hg₂⟩ := hf₂.shrBorrow_inv
                simp only [Value.substDecl, Option.bind_some] at he₁ he₂ ⊢
                injection he₁ with hα hτ
                injection he₂ with hβ hτ'
                subst hα; subst hβ; subst hτ; subst hτ'
                exact .shrBorrow rfl rfl
                  (LftLe.trans (hdr.lftAt hΓ hi₂ (Variance.le_trans hp₂ hq₂))
                    (LftLe.trans hle (hdr.lftAt hΓ hi (Variance.le_trans hp₁ hq))))
                  (SharedSubtype.trans hD (hdr.shared.wfInst' hg.wf)
                    ((hdr.shared.transport hΓ hg).of_le hp₁).out_contra
                    (SharedSubtype.trans hD (hdr.shared.wfInst hg.wf) hss
                      ((hdr.shared.transport hΓ hg₂).of_le hp₂).out_cov))
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
  case mutLoan =>
      intro Γ' Α₀ v w α β τ τ' he0 he1 hle hs ih hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .mutLoan he0 he1 hle hs
      subst he0; subst he1
      refine ⟨?_, ?_⟩
      cases f with
      | mutLoan γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
          have hfwd : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          have hbwd : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hge
            exact .mutLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hfwd hp)) ((ih hΓ hg).1.1 hp hge)
          · injection he with hβ hge
            exact .mutLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hbwd hp)) ((ih hΓ hg).1.2.1 hp hge)
          · injection he with hα hge
            exact .mutLoan rfl rfl (LftLe.trans (hfwd hp) (hα ▸ hle)) ((ih hΓ hg).1.2.2.1 hp hge)
          · injection he with hα hge
            exact .mutLoan rfl rfl (LftLe.trans (hbwd hp) (hα ▸ hle)) ((ih hΓ hg).1.2.2.2 hp hge)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      intro hone p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.2.1 hp₂ he₂)).2.2.1 hp₁ he₁
        | mutLoan γ g =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.1 hp₁ he₁)).2.1 hp₂ he₂
            | mutLoan δ g₂ =>
                obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
                obtain ⟨i₂, hi₂, rfl, hq₂, hg₂⟩ := hf₂.mutLoan_inv
                simp only [Value.substDecl, Option.bind_some] at he₁ he₂ ⊢
                injection he₁ with hα hτ
                injection he₂ with hβ hτ'
                subst hα; subst hβ
                exact .mutLoan rfl rfl
                  (LftLe.trans
                    (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp₁) hq))
                    (LftLe.trans hle
                      (hdr.lftAt hΓ hi₂ (Variance.le_trans (Variance.reverse_le_reverse hp₂) hq₂))))
                  (((ih hΓ hg).2 (ih hΓ hg).1 hg₂ (ih hΓ hg₂).1).1 hp₁ hp₂ hτ hτ')
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.1 hp₂ he₂)).2.2.2 hp₁ he₁
        | mutLoan γ g =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.2 hp₁ he₁)).1 hp₂ he₂
            | mutLoan δ g₂ =>
                obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
                obtain ⟨i₂, hi₂, rfl, hq₂, hg₂⟩ := hf₂.mutLoan_inv
                simp only [Value.substDecl, Option.bind_some] at he₁ he₂ ⊢
                injection he₁ with hα hτ
                injection he₂ with hβ hτ'
                subst hα; subst hβ
                exact .mutLoan rfl rfl
                  (LftLe.trans
                    (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp₁) hq))
                    (LftLe.trans hle
                      (hdr.lftAt hΓ hi₂ (Variance.le_trans (Variance.reverse_le_reverse hp₂) hq₂))))
                  (((ih hΓ hg).2 (ih hΓ hg).1 hg₂ (ih hΓ hg₂).1).2 hp₁ hp₂ hτ hτ')
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
  case shrLoan =>
      intro Γ' Α₀ v w α β τ τ' he0 he1 hle hs ih hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .shrLoan he0 he1 hle hs
      subst he0; subst he1
      refine ⟨?_, ?_⟩
      cases f with
      | shrLoan γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
          have hfwd : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          have hbwd : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hge
            exact .shrLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hfwd hp))
              (((ih hΓ hg).1.1 hp hge).relax_insert (LftLe.trans (LftLe.refl hβ) (hfwd hp)))
          · injection he with hβ hge
            exact .shrLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hbwd hp))
              (((ih hΓ hg).1.2.1 hp hge).relax_insert (LftLe.trans (LftLe.refl hβ) (hbwd hp)))
          · injection he with hα hge
            exact .shrLoan rfl rfl (LftLe.trans (hfwd hp) (hα ▸ hle)) ((ih hΓ hg).1.2.2.1 hp hge)
          · injection he with hα hge
            exact .shrLoan rfl rfl (LftLe.trans (hbwd hp) (hα ▸ hle)) ((ih hΓ hg).1.2.2.2 hp hge)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      intro hone p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.2.1 hp₂ he₂)).2.2.1 hp₁ he₁
        | shrLoan γ g =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.1 hp₁ he₁)).2.1 hp₂ he₂
            | shrLoan δ g₂ =>
                obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
                obtain ⟨i₂, hi₂, rfl, hq₂, hg₂⟩ := hf₂.shrLoanRegular_inv
                simp only [Value.substDecl, Option.bind_some] at he₁ he₂ ⊢
                injection he₁ with hα hτ
                injection he₂ with hβ hτ'
                subst hα; subst hβ
                exact .shrLoan rfl rfl
                  (LftLe.trans
                    (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp₁) hq))
                    (LftLe.trans hle
                      (hdr.lftAt hΓ hi₂ (Variance.le_trans (Variance.reverse_le_reverse hp₂) hq₂))))
                  ((((ih hΓ hg).2 (ih hΓ hg).1 hg₂ (ih hΓ hg₂).1).1 hp₁ hp₂ hτ hτ').relax_insert
                    (hdr.lftAt hΓ hi₂ (Variance.le_trans (Variance.reverse_le_reverse hp₂) hq₂)))
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.1 hp₂ he₂)).2.2.2 hp₁ he₁
        | shrLoan γ g =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.2 hp₁ he₁)).1 hp₂ he₂
            | shrLoan δ g₂ =>
                obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
                obtain ⟨i₂, hi₂, rfl, hq₂, hg₂⟩ := hf₂.shrLoanRegular_inv
                simp only [Value.substDecl, Option.bind_some] at he₁ he₂ ⊢
                injection he₁ with hα hτ
                injection he₂ with hβ hτ'
                subst hα; subst hβ
                exact .shrLoan rfl rfl
                  (LftLe.trans
                    (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp₁) hq))
                    (LftLe.trans hle
                      (hdr.lftAt hΓ hi₂ (Variance.le_trans (Variance.reverse_le_reverse hp₂) hq₂))))
                  ((((ih hΓ hg).2 (ih hΓ hg).1 hg₂ (ih hΓ hg₂).1).2 hp₁ hp₂ hτ hτ').relax_insert
                    (hdr.lftAt hΓ hi₂ (Variance.le_trans (Variance.reverse_le_reverse hp₂) hq₂)))
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
  case shrLoanSubsumed =>
      /- The target is the inner type itself, so — exactly as in
         `Subtype-SharedLoan-Dead-Left` — the source keeps its shared loan and
         `Subtype-SharedLoan-Subsumed` is re-applied at the transported source
         lifetime, which is still below the same witness `β? ∈ Α`. -/
      intro Γ' Α₀ v w α β τ τ' he0 he1 hmem hle hs ih hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .shrLoanSubsumed he0 he1 hmem hle hs
      subst he0; subst he1
      refine ⟨?_, ?_⟩
      refine ⟨fun hp he => .shrLoanSubsumed rfl rfl hmem hle ((ih hΓ hf).1.1 hp he),
        fun hp he => .shrLoanSubsumed rfl rfl hmem hle ((ih hΓ hf).1.2.1 hp he), ?_, ?_⟩
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .shrLoanSubsumed rfl rfl hmem
              (LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))
                (hα ▸ hle))
              ((ih hΓ hg).1.2.2.1 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .shrLoanSubsumed rfl rfl hmem
              (LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))
                (hα ▸ hle))
              ((ih hΓ hg).1.2.2.2 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
      intro _ p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.2.1 hp₂ he₂)).2.2.1 hp₁ he₁
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he₁ ⊢
            injection he₁ with hα hτ
            exact .shrLoanSubsumed rfl rfl hmem
              (LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp₁) hq))
                (hα ▸ hle))
              (((ih hΓ hg).2 (ih hΓ hg).1 hf₂ (ih hΓ hf₂).1).1 hp₁ hp₂ hτ he₂)
        | _ => simp [Value.substDecl] at he₁
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.1 hp₂ he₂)).2.2.2 hp₁ he₁
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he₁ ⊢
            injection he₁ with hα hτ
            exact .shrLoanSubsumed rfl rfl hmem
              (LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp₁) hq))
                (hα ▸ hle))
              (((ih hΓ hg).2 (ih hΓ hg).1 hf₂ (ih hΓ hf₂).1).2 hp₁ hp₂ hτ he₂)
        | _ => simp [Value.substDecl] at he₁
  case box =>
      intro Γ' Α₀ v w τ τ' he0 he1 hs ih hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .box he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_⟩
      cases f with
      | box g =>
          have hg := hf.box_inv
          simp only [Value.substDecl]
          exact ⟨fun hp he => .box rfl rfl ((ih hΓ hg).1.1 hp (by injection he)),
            fun hp he => .box rfl rfl ((ih hΓ hg).1.2.1 hp (by injection he)),
            fun hp he => .box rfl rfl ((ih hΓ hg).1.2.2.1 hp (by injection he)),
            fun hp he => .box rfl rfl ((ih hΓ hg).1.2.2.2 hp (by injection he))⟩
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      intro hone p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.2.1 hp₂ he₂)).2.2.1 hp₁ he₁
        | box g =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.1 hp₁ he₁)).2.1 hp₂ he₂
            | box g₂ =>
                simp only [Value.substDecl] at he₁ he₂ ⊢
                exact .box rfl rfl
                  (((ih hΓ hf.box_inv).2 (ih hΓ hf.box_inv).1 hf₂.box_inv
                    (ih hΓ hf₂.box_inv).1).1 hp₁ hp₂ (by injection he₁) (by injection he₂))
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.1 hp₂ he₂)).2.2.2 hp₁ he₁
        | box g =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.2 hp₁ he₁)).1 hp₂ he₂
            | box g₂ =>
                simp only [Value.substDecl] at he₁ he₂ ⊢
                exact .box rfl rfl
                  (((ih hΓ hf.box_inv).2 (ih hΓ hf.box_inv).1 hf₂.box_inv
                    (ih hΓ hf₂.box_inv).1).2 hp₁ hp₂ (by injection he₁) (by injection he₂))
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
  case tuple =>
      intro Γ' Α₀ v w as bs he0 he1 hlen hss ih hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .tuple he0 he1 hlen hss
      subst he0; subst he1
      refine ⟨?_, ?_⟩
      cases f with
      | tuple gs =>
          have hg := hf.tuple_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).1.1 hp (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).1.2.1 hp (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).1.2.2.1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).1.2.2.2 hp
              (by simp only [List.getElem_map])
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      intro hone p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.2.1 hp₂ he₂)).2.2.1 hp₁ he₁
        | tuple gs =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.1 hp₁ he₁)).2.1 hp₂ he₂
            | tuple g₂s =>
                have hg := hf.tuple_inv
                have hg₂ := hf₂.tuple_inv
                simp only [Value.substDecl] at he₁ he₂ ⊢
                injection he₁ with has
                injection he₂ with hbs
                subst has; subst hbs
                simp only [List.length_map] at hlen
                refine .tuple rfl rfl (by simp only [List.length_map]; omega) ?_
                intro i hi
                simp only [List.length_map] at hi
                simp only [List.getElem_map]
                exact ((ih i (by simp only [List.length_map]; omega) hΓ (hg i hi)).2
                    (ih i (by simp only [List.length_map]; omega) hΓ (hg i hi)).1
                    (hg₂ i (by omega))
                    (ih i (by simp only [List.length_map]; omega) hΓ
                      (hg₂ i (by omega))).1).1
                  hp₁ hp₂ (by simp only [List.getElem_map]) (by simp only [List.getElem_map])
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.1 hp₂ he₂)).2.2.2 hp₁ he₁
        | tuple gs =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.2 hp₁ he₁)).1 hp₂ he₂
            | tuple g₂s =>
                have hg := hf.tuple_inv
                have hg₂ := hf₂.tuple_inv
                simp only [Value.substDecl] at he₁ he₂ ⊢
                injection he₁ with has
                injection he₂ with hbs
                subst has; subst hbs
                simp only [List.length_map] at hlen
                refine .tuple rfl rfl (by simp only [List.length_map]; omega) ?_
                intro i hi
                simp only [List.length_map] at hi
                simp only [List.getElem_map]
                exact ((ih i (by simp only [List.length_map]; omega) hΓ (hg i hi)).2
                    (ih i (by simp only [List.length_map]; omega) hΓ (hg i hi)).1
                    (hg₂ i (by omega))
                    (ih i (by simp only [List.length_map]; omega) hΓ
                      (hg₂ i (by omega))).1).2
                  hp₁ hp₂ (by simp only [List.getElem_map]) (by simp only [List.getElem_map])
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
  case bot =>
      intro Γ' Α₀ v w τ τb he0 he1 hforget hcompat ihfg hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .bot he0 he1 hforget hcompat
      subst he0; subst he1
      refine ⟨?_, ?_⟩
      refine ⟨?_, ?_,
        fun hp he => .bot rfl rfl ((ihfg hΓ hf).1 hp he)
          (Compat.trans (he ▸ hcompat) ((hdr.compat hf.wf).symm)),
        fun hp he => .bot rfl rfl ((ihfg hΓ hf).2 hp he)
          (Compat.trans (he ▸ hcompat) (hdr.compat hf.wf))⟩
      · intro hp he
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl hforget
              (Compat.trans ((hdr.compat (Value.WellFormed.bot_iff.mp hf.wf)).symm) (hg ▸ hcompat))
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl hforget
              (Compat.trans (hdr.compat (Value.WellFormed.bot_iff.mp hf.wf)) (hg ▸ hcompat))
        | _ => simp [Value.substDecl] at he
      intro hone p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · cases f₂ with
        | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.1 hp₁ he₁)).2.1 hp₂ he₂
        | bot g₂ =>
            simp only [Value.substDecl] at he₂ ⊢
            injection he₂ with hb
            subst hb
            exact .bot rfl rfl ((ihfg hΓ hf).1 hp₁ he₁)
              (Compat.trans (hdr.compat (Value.WellFormed.bot_iff.mp hf₂.wf))
                (Compat.trans (he₁ ▸ hcompat) ((hdr.compat hf.wf).symm)))
        | _ => simp [Value.substDecl] at he₂
      · cases f₂ with
        | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.2 hp₁ he₁)).1 hp₂ he₂
        | bot g₂ =>
            simp only [Value.substDecl] at he₂ ⊢
            injection he₂ with hb
            subst hb
            exact .bot rfl rfl ((ihfg hΓ hf).2 hp₁ he₁)
              (Compat.trans ((hdr.compat (Value.WellFormed.bot_iff.mp hf₂.wf)).symm)
                (Compat.trans (he₁ ▸ hcompat) (hdr.compat hf.wf)))
        | _ => simp [Value.substDecl] at he₂
  case mutBorrowDeadRight =>
      intro Γ' Α₀ v w α τp τc he1 hd hforget hpc hc ihfg hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .mutBorrowDeadRight he1 hd hforget hpc hc
      subst he1
      refine ⟨?_, ?_⟩
      refine ⟨?_, ?_,
        fun hp he => .mutBorrowDeadRight rfl hd ((ihfg hΓ hf).1 hp he) hpc
          (Compat.trans (hdr.compat hf.wf) (he ▸ hc)),
        fun hp he => .mutBorrowDeadRight rfl hd ((ihfg hΓ hf).2 hp he) hpc
          (Compat.trans ((hdr.compat hf.wf).symm) (he ▸ hc))⟩
      · intro hp he
        cases f with
        | mutBorrow γ gp gc =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.mutBorrow_inv
            have hcv := Compat.trans (he ▸ hc) (hdr.compat hf.wf)
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα hgp hgc
            subst hgp; subst hgc
            exact .mutBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hforget
              (Compat.trans ((hdr.compat (Value.WellFormed.mutBorrow_iff.mp hf.wf).2.1).symm)
                (Compat.trans hpc (hdr.compat (Value.WellFormed.mutBorrow_iff.mp hf.wf).2.2))) hcv
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutBorrow γ gp gc =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.mutBorrow_inv
            have hcv := Compat.trans (he ▸ hc) ((hdr.compat hf.wf).symm)
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα hgp hgc
            subst hgp; subst hgc
            exact .mutBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hforget
              (Compat.trans (hdr.compat (Value.WellFormed.mutBorrow_iff.mp hf.wf).2.1)
                (Compat.trans hpc ((hdr.compat (Value.WellFormed.mutBorrow_iff.mp hf.wf).2.2).symm))) hcv
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
      intro hone p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · subst he₁
        cases f₂ with
        | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.1 hp₁ rfl)).2.1 hp₂ he₂
        | mutBorrow δ g₂p g₂c =>
            obtain ⟨i₂, hi₂, rfl, hq₂, _⟩ := hf₂.mutBorrow_inv
            have hcv := Compat.trans (hdr.compat hf.wf)
              (Compat.trans (he₂ ▸ hc)
                (hdr.compat hf₂.wf).symm)
            simp only [Value.substDecl, Option.bind_some] at he₂ hcv ⊢
            injection he₂ with hα hτp hτc
            subst hτp; subst hτc
            exact .mutBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd) (hdr.lftAt hΓ hi₂ (Variance.le_trans hp₂ hq₂)))
              ((ihfg hΓ hf).1 hp₁ rfl)
              (Compat.trans (hdr.compat (Value.WellFormed.mutBorrow_iff.mp hf₂.wf).2.1)
                (Compat.trans hpc ((hdr.compat (Value.WellFormed.mutBorrow_iff.mp hf₂.wf).2.2).symm))) hcv
        | _ => simp [Value.substDecl] at he₂
      · subst he₁
        cases f₂ with
        | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.2 hp₁ rfl)).1 hp₂ he₂
        | mutBorrow δ g₂p g₂c =>
            obtain ⟨i₂, hi₂, rfl, hq₂, _⟩ := hf₂.mutBorrow_inv
            have hcv := Compat.trans ((hdr.compat hf.wf).symm)
              (Compat.trans (he₂ ▸ hc)
                (hdr.compat hf₂.wf))
            simp only [Value.substDecl, Option.bind_some] at he₂ hcv ⊢
            injection he₂ with hα hτp hτc
            subst hτp; subst hτc
            exact .mutBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd) (hdr.lftAt hΓ hi₂ (Variance.le_trans hp₂ hq₂)))
              ((ihfg hΓ hf).2 hp₁ rfl)
              (Compat.trans ((hdr.compat (Value.WellFormed.mutBorrow_iff.mp hf₂.wf).2.1).symm)
                (Compat.trans hpc (hdr.compat (Value.WellFormed.mutBorrow_iff.mp hf₂.wf).2.2))) hcv
        | _ => simp [Value.substDecl] at he₂
  case shrBorrowDeadRight =>
      intro Γ' Α₀ v w α τ he1 hd hforget hc ihfg hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .shrBorrowDeadRight he1 hd hforget hc
      subst he1
      refine ⟨?_, ?_⟩
      refine ⟨?_, ?_,
        fun hp he => .shrBorrowDeadRight rfl hd ((ihfg hΓ hf).1 hp he)
          (Compat.trans (hdr.compat hf.wf) (he ▸ hc)),
        fun hp he => .shrBorrowDeadRight rfl hd ((ihfg hΓ hf).2 hp he)
          (Compat.trans ((hdr.compat hf.wf).symm) (he ▸ hc))⟩
      · intro hp he
        cases f with
        | shrBorrow γ g =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.shrBorrow_inv
            have hcv := Compat.trans (he ▸ hc) (hdr.compat hf.wf)
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα _
            exact .shrBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hforget hcv
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | shrBorrow γ g =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.shrBorrow_inv
            have hcv := Compat.trans (he ▸ hc) ((hdr.compat hf.wf).symm)
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα _
            exact .shrBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hforget hcv
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
      intro hone p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · subst he₁
        cases f₂ with
        | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.1 hp₁ rfl)).2.1 hp₂ he₂
        | shrBorrow δ g₂ =>
            obtain ⟨i₂, hi₂, rfl, hq₂, _⟩ := hf₂.shrBorrow_inv
            have hcv := Compat.trans (hdr.compat hf.wf)
              (Compat.trans (he₂ ▸ hc)
                (hdr.compat hf₂.wf).symm)
            simp only [Value.substDecl, Option.bind_some] at he₂ hcv ⊢
            injection he₂ with hα _
            exact .shrBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd) (hdr.lftAt hΓ hi₂ (Variance.le_trans hp₂ hq₂)))
              ((ihfg hΓ hf).1 hp₁ rfl) hcv
        | _ => simp [Value.substDecl] at he₂
      · subst he₁
        cases f₂ with
        | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.2 hp₁ rfl)).1 hp₂ he₂
        | shrBorrow δ g₂ =>
            obtain ⟨i₂, hi₂, rfl, hq₂, _⟩ := hf₂.shrBorrow_inv
            have hcv := Compat.trans ((hdr.compat hf.wf).symm)
              (Compat.trans (he₂ ▸ hc)
                (hdr.compat hf₂.wf))
            simp only [Value.substDecl, Option.bind_some] at he₂ hcv ⊢
            injection he₂ with hα _
            exact .shrBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd) (hdr.lftAt hΓ hi₂ (Variance.le_trans hp₂ hq₂)))
              ((ihfg hΓ hf).2 hp₁ rfl) hcv
        | _ => simp [Value.substDecl] at he₂
  case mutLoanDeadLeft =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hd hs ih hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .mutLoanDeadLeft he0 he1 hd hs
      subst he0; subst he1
      refine ⟨?_, ?_⟩
      refine ⟨fun hp he => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).1.1 hp he),
        fun hp he => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).1.2.1 hp he), ?_, ?_⟩
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).1.2.2.1 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).1.2.2.2 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
      intro _ p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.2.1 hp₂ he₂)).2.2.1 hp₁ he₁
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he₁ ⊢
            injection he₁ with hα hτ
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp₁) hq)))
              (((ih hΓ hg).2 (ih hΓ hg).1 hf₂ (ih hΓ hf₂).1).1 hp₁ hp₂ hτ he₂)
        | _ => simp [Value.substDecl] at he₁
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.1 hp₂ he₂)).2.2.2 hp₁ he₁
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he₁ ⊢
            injection he₁ with hα hτ
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp₁) hq)))
              (((ih hΓ hg).2 (ih hΓ hg).1 hf₂ (ih hΓ hf₂).1).2 hp₁ hp₂ hτ he₂)
        | _ => simp [Value.substDecl] at he₁
  case shrLoanDeadLeft =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hd hs ih hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .shrLoanDeadLeft he0 he1 hd hs
      subst he0; subst he1
      refine ⟨?_, ?_⟩
      refine ⟨fun hp he => .shrLoanDeadLeft rfl rfl hd ((ih hΓ hf).1.1 hp he),
        fun hp he => .shrLoanDeadLeft rfl rfl hd ((ih hΓ hf).1.2.1 hp he), ?_, ?_⟩
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).1.2.2.1 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).1.2.2.2 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
      intro _ p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.2.1 hp₂ he₂)).2.2.1 hp₁ he₁
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he₁ ⊢
            injection he₁ with hα hτ
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp₁) hq)))
              (((ih hΓ hg).2 (ih hΓ hg).1 hf₂ (ih hΓ hf₂).1).1 hp₁ hp₂ hτ he₂)
        | _ => simp [Value.substDecl] at he₁
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.1 hp₂ he₂)).2.2.2 hp₁ he₁
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he₁ ⊢
            injection he₁ with hα hτ
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp₁) hq)))
              (((ih hΓ hg).2 (ih hΓ hg).1 hf₂ (ih hΓ hf₂).1).2 hp₁ hp₂ hτ he₂)
        | _ => simp [Value.substDecl] at he₁
  case mutLoanRight =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hs hforget ih ihfg hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .mutLoanRight he0 he1 hs hforget
      subst he0; subst he1
      have hkill : Ctx.Le Γ (Γ'.kill α) := Ctx.Le.trans hΓ (Ctx.Le.kill_self Γ' α)
      refine ⟨?_, ?_⟩
      refine ⟨?_, ?_,
        fun hp he => .mutLoanRight rfl rfl ((ih hkill hf).1.2.2.1 hp he)
          ((ihfg hΓ hf).1 hp he),
        fun hp he => .mutLoanRight rfl rfl ((ih hkill hf).1.2.2.2 hp he)
          ((ihfg hΓ hf).2 hp he)⟩
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ'
            subst hα
            exact .mutLoanRight rfl rfl
              (((ih hkill hg).1.1 hp hτ').mono (Ctx.Le.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
              hforget
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ'
            subst hα
            exact .mutLoanRight rfl rfl
              (((ih hkill hg).1.2.1 hp hτ').mono (Ctx.Le.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
              hforget
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
      intro hone p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · cases f₂ with
        | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.1 hp₁ he₁)).2.1 hp₂ he₂
        | mutLoan δ g₂ =>
            obtain ⟨i₂, hi₂, rfl, hq₂, hg₂⟩ := hf₂.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he₂ ⊢
            injection he₂ with hα hτ'
            subst hα
            exact .mutLoanRight rfl rfl
              ((((ih hkill hf).2 (ih hkill hf).1 hg₂ (ih hkill hg₂).1).1
                hp₁ hp₂ he₁ hτ').mono (Ctx.Le.kill_le
                  (hdr.lftAt hΓ hi₂ (Variance.le_trans (Variance.reverse_le_reverse hp₂) hq₂))))
              ((ihfg hΓ hf).1 hp₁ he₁)
        | _ => simp [Value.substDecl] at he₂
      · cases f₂ with
        | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.2 hp₁ he₁)).1 hp₂ he₂
        | mutLoan δ g₂ =>
            obtain ⟨i₂, hi₂, rfl, hq₂, hg₂⟩ := hf₂.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he₂ ⊢
            injection he₂ with hα hτ'
            subst hα
            exact .mutLoanRight rfl rfl
              ((((ih hkill hf).2 (ih hkill hf).1 hg₂ (ih hkill hg₂).1).2
                hp₁ hp₂ he₁ hτ').mono (Ctx.Le.kill_le
                  (hdr.lftAt hΓ hi₂ (Variance.le_trans (Variance.reverse_le_reverse hp₂) hq₂))))
              ((ihfg hΓ hf).2 hp₁ he₁)
        | _ => simp [Value.substDecl] at he₂
  case mutLoanSame =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hs ih hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .mutLoanSame he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_⟩
      refine ⟨?_, ?_,
        fun hp he => .mutLoanSame rfl rfl ((ih hΓ hf).1.2.2.1 hp he),
        fun hp he => .mutLoanSame rfl rfl ((ih hΓ hf).1.2.2.2 hp he)⟩
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with _ hτ'
            exact .mutLoanSame rfl rfl ((ih hΓ hg).1.1 hp hτ')
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with _ hτ'
            exact .mutLoanSame rfl rfl ((ih hΓ hg).1.2.1 hp hτ')
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
      intro hone p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · cases f₂ with
        | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.1 hp₁ he₁)).2.1 hp₂ he₂
        | mutLoan δ g₂ =>
            obtain ⟨_, _, _, _, hg₂⟩ := hf₂.mutLoan_inv
            simp only [Value.substDecl] at he₂ ⊢
            injection he₂ with _ hτ'
            exact .mutLoanSame rfl rfl
              (((ih hΓ hf).2 (ih hΓ hf).1 hg₂ (ih hΓ hg₂).1).1 hp₁ hp₂ he₁ hτ')
        | _ => simp [Value.substDecl] at he₂
      · cases f₂ with
        | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.2 hp₁ he₁)).1 hp₂ he₂
        | mutLoan δ g₂ =>
            obtain ⟨_, _, _, _, hg₂⟩ := hf₂.mutLoan_inv
            simp only [Value.substDecl] at he₂ ⊢
            injection he₂ with _ hτ'
            exact .mutLoanSame rfl rfl
              (((ih hΓ hf).2 (ih hΓ hf).1 hg₂ (ih hΓ hg₂).1).2 hp₁ hp₂ he₁ hτ')
        | _ => simp [Value.substDecl] at he₂
  case shrLoanRight =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hs ih hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .shrLoanRight he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_⟩
      refine ⟨?_, ?_,
        fun hp he => .shrLoanRight rfl rfl ((ih hΓ hf).1.2.2.1 hp he),
        fun hp he => .shrLoanRight rfl rfl ((ih hΓ hf).1.2.2.2 hp he)⟩
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα' hτ'
            exact .shrLoanRight rfl rfl
              (((ih hΓ hg).1.1 hp hτ').relax_insert (LftLe.trans (LftLe.refl hα')
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα' hτ'
            exact .shrLoanRight rfl rfl
              (((ih hΓ hg).1.2.1 hp hτ').relax_insert (LftLe.trans (LftLe.refl hα')
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
      intro hone p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · cases f₂ with
        | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.1 hp₁ he₁)).2.1 hp₂ he₂
        | shrLoan δ g₂ =>
            obtain ⟨i₂, hi₂, rfl, hq₂, hg₂⟩ := hf₂.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he₂ ⊢
            injection he₂ with hα' hτ'
            exact .shrLoanRight rfl rfl
              ((((ih hΓ hf).2 (ih hΓ hf).1 hg₂ (ih hΓ hg₂).1).1 hp₁ hp₂ he₁ hτ').relax_insert
                (LftLe.trans (LftLe.refl hα')
                  (hdr.lftAt hΓ hi₂ (Variance.le_trans (Variance.reverse_le_reverse hp₂) hq₂))))
        | _ => simp [Value.substDecl] at he₂
      · cases f₂ with
        | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.2 hp₁ he₁)).1 hp₂ he₂
        | shrLoan δ g₂ =>
            obtain ⟨i₂, hi₂, rfl, hq₂, hg₂⟩ := hf₂.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he₂ ⊢
            injection he₂ with hα' hτ'
            exact .shrLoanRight rfl rfl
              ((((ih hΓ hf).2 (ih hΓ hf).1 hg₂ (ih hΓ hg₂).1).2 hp₁ hp₂ he₁ hτ').relax_insert
                (LftLe.trans (LftLe.refl hα')
                  (hdr.lftAt hΓ hi₂ (Variance.le_trans (Variance.reverse_le_reverse hp₂) hq₂))))
        | _ => simp [Value.substDecl] at he₂
  case adt =>
      intro Γ' Α₀ v w U U_d bs bs' σs σs' he0 he1 hd hlenb hlft hlenσ hsv ihv hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .adt he0 he1 hd hlenb hlft hlenσ hsv
      subst he0; subst he1
      refine ⟨?_, ?_⟩
      cases f with
      | adt U' cs gs =>
          obtain ⟨⟨U'_d, hd', _, _⟩, _⟩ := Value.WellFormed.adt_iff.mp hf.wf
          obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hd'
          /- the header comparison for the `i`-th lifetime argument of `U'`, read
             at the variance `U'` declares for that position -/
          have hlfwd : Variance.covariant ≤ p → ∀ i (hi : i < cs.length),
              LftComp Γ' (U'_d.lftVariance i)
                (cs[i].bind (T_d.lftArg αs)) (cs[i].bind (T_d.lftArg αs')) := by
            intro hp i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl i hi
            rw [hcli]
            exact hdr.lftAt hΓ hl (Variance.le_trans (Variance.le_compose hp) hle)
          have hlbwd : Variance.contravariant ≤ p → ∀ i (hi : i < cs.length),
              LftComp Γ' (U'_d.lftVariance i)
                (cs[i].bind (T_d.lftArg αs')) (cs[i].bind (T_d.lftArg αs)) := by
            intro hp i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl i hi
            rw [hcli]
            exact LftComp.of_reverse
              (hdr.lftAt hΓ hl (Variance.le_trans (Variance.reverse_le_compose hp) hle))
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            cases hd.unique hd'
            have hbc : bs.length = cs.length := by simpa only [List.length_map] using hlenb
            have hgc : σs.length = gs.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              have hprev := hlft i hi
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans hprev (hlfwd hp i (by omega))
            · intro j hj
              simp only [List.getElem_map]
              exact (ihv j hj hΓ (hgl j (by omega))).1.1 (Variance.le_compose hp)
                (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            cases hd.unique hd'
            have hbc : bs.length = cs.length := by simpa only [List.length_map] using hlenb
            have hgc : σs.length = gs.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              have hprev := hlft i hi
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans hprev (hlbwd hp i (by omega))
            · intro j hj
              simp only [List.getElem_map]
              exact (ihv j hj hΓ (hgl j (by omega))).1.2.1 (Variance.reverse_le_compose hp)
                (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            cases hd.unique hd'
            have hbc : cs.length = bs'.length := by simpa only [List.length_map] using hlenb
            have hgc : gs.length = σs'.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              simp only [List.length_map] at hi
              have hprev := hlft i (by simpa only [List.length_map] using hi)
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans (hlfwd hp i hi) hprev
            · intro j hj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ihv j (by simpa only [List.length_map] using hj) hΓ (hgl j hj)).1.2.2.1
                (Variance.le_compose hp) (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            cases hd.unique hd'
            have hbc : cs.length = bs'.length := by simpa only [List.length_map] using hlenb
            have hgc : gs.length = σs'.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              simp only [List.length_map] at hi
              have hprev := hlft i (by simpa only [List.length_map] using hi)
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans (hlbwd hp i hi) hprev
            · intro j hj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ihv j (by simpa only [List.length_map] using hj) hΓ (hgl j hj)).1.2.2.2
                (Variance.reverse_le_compose hp) (by simp only [List.getElem_map])
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      intro hone p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.2.1 hp₂ he₂)).2.2.1 hp₁ he₁
        | adt U' cs gs =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.1 hp₁ he₁)).2.1 hp₂ he₂
            | adt U'' cs₂ gs₂ =>
                simp only [Value.substDecl] at he₁ he₂ ⊢
                injection he₁ with hU hb hg
                injection he₂ with hU2 hb2 hg2
                subst hU; subst hb; subst hg
                subst hU2; subst hb2; subst hg2
                obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hd
                obtain ⟨_, hcl₂, _, hgl₂⟩ := hf₂.adt_inv hd
                simp only [List.length_map] at hlenb hlenσ
                refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
                  (by simp only [List.length_map]; omega) ?_
                · intro i hi
                  simp only [List.length_map] at hi
                  have hprev := hlft i (by simp only [List.length_map]; omega)
                  simp only [List.getElem_map] at hprev ⊢
                  obtain ⟨l, hl, hcli, hle⟩ := hcl i hi
                  obtain ⟨l₂, hl₂, hcli₂, hle₂⟩ := hcl₂ i (by omega)
                  rw [hcli, hcli₂] at hprev ⊢
                  exact LftComp.trans
                    (hdr.lftAt hΓ hl (Variance.le_trans (Variance.le_compose hp₁) hle))
                    (LftComp.trans hprev (LftComp.of_reverse
                      (hdr.lftAt hΓ hl₂ (Variance.le_trans (Variance.reverse_le_compose hp₂) hle₂))))
                · intro j hj
                  simp only [List.length_map] at hj
                  simp only [List.getElem_map]
                  exact ((ihv j (by simp only [List.length_map]; omega) hΓ (hgl j hj)).2
                      (ihv j (by simp only [List.length_map]; omega) hΓ (hgl j hj)).1
                      (hgl₂ j (by omega))
                      (ihv j (by simp only [List.length_map]; omega) hΓ
                        (hgl₂ j (by omega))).1).1
                    (Variance.le_compose hp₁) (Variance.reverse_le_compose hp₂) (by simp only [List.getElem_map])
                    (by simp only [List.getElem_map])
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.1 hp₂ he₂)).2.2.2 hp₁ he₁
        | adt U' cs gs =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.2 hp₁ he₁)).1 hp₂ he₂
            | adt U'' cs₂ gs₂ =>
                simp only [Value.substDecl] at he₁ he₂ ⊢
                injection he₁ with hU hb hg
                injection he₂ with hU2 hb2 hg2
                subst hU; subst hb; subst hg
                subst hU2; subst hb2; subst hg2
                obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hd
                obtain ⟨_, hcl₂, _, hgl₂⟩ := hf₂.adt_inv hd
                simp only [List.length_map] at hlenb hlenσ
                refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
                  (by simp only [List.length_map]; omega) ?_
                · intro i hi
                  simp only [List.length_map] at hi
                  have hprev := hlft i (by simp only [List.length_map]; omega)
                  simp only [List.getElem_map] at hprev ⊢
                  obtain ⟨l, hl, hcli, hle⟩ := hcl i hi
                  obtain ⟨l₂, hl₂, hcli₂, hle₂⟩ := hcl₂ i (by omega)
                  rw [hcli, hcli₂] at hprev ⊢
                  exact LftComp.trans (LftComp.of_reverse
                    (hdr.lftAt hΓ hl (Variance.le_trans (Variance.reverse_le_compose hp₁) hle)))
                    (LftComp.trans hprev
                      (hdr.lftAt hΓ hl₂ (Variance.le_trans (Variance.le_compose hp₂) hle₂)))
                · intro j hj
                  simp only [List.length_map] at hj
                  simp only [List.getElem_map]
                  exact ((ihv j (by simp only [List.length_map]; omega) hΓ (hgl j hj)).2
                      (ihv j (by simp only [List.length_map]; omega) hΓ (hgl j hj)).1
                      (hgl₂ j (by omega))
                      (ihv j (by simp only [List.length_map]; omega) hΓ
                        (hgl₂ j (by omega))).1).2
                    (Variance.reverse_le_compose hp₁) (Variance.le_compose hp₂) (by simp only [List.getElem_map])
                    (by simp only [List.getElem_map])
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
  case cons =>
      intro Γ' Α₀ v w U n bs bs' σs σs' us us' he0 he1 hadtp hlenu hus ihadt ihus hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .cons he0 he1 hadtp hlenu hus
      subst he0; subst he1
      refine ⟨?_, ?_⟩
      cases f with
      | cons U' n' cs gs ws =>
          obtain ⟨hfa, hfw⟩ := hf.cons_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hb hg hw
            subst hU; subst hn; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).1.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .cons rfl rfl hadt'
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            exact (ihus k hk hΓ (hfw k (by
              simp only [List.length_map] at hlenu; omega))).1.1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hb hg hw
            subst hU; subst hn; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).1.2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .cons rfl rfl hadt'
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            exact (ihus k hk hΓ (hfw k (by
              simp only [List.length_map] at hlenu; omega))).1.2.1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hb hg hw
            subst hU; subst hn; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).1.2.2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .cons rfl rfl hadt'
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).1.2.2.1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hb hg hw
            subst hU; subst hn; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).1.2.2.2 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .cons rfl rfl hadt'
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).1.2.2.2 hp
              (by simp only [List.getElem_map])
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      intro hone p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.2.1 hp₂ he₂)).2.2.1 hp₁ he₁
        | cons U' n' cs gs ws =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.1 hp₁ he₁)).2.1 hp₂ he₂
            | cons U'' n'' cs₂ gs₂ ws₂ =>
                obtain ⟨hfa, hfw⟩ := hf.cons_inv
                obtain ⟨hfa₂, hfw₂⟩ := hf₂.cons_inv
                simp only [Value.substDecl] at he₁ he₂ ⊢
                injection he₁ with hU hn hb hg hw
                injection he₂ with hU2 hn2 hb2 hg2 hw2
                subst hU; subst hn; subst hb; subst hg; subst hw
                subst hU2; subst hn2; subst hb2; subst hg2; subst hw2
                have hadt' := ((ihadt hΓ hfa).2 (ihadt hΓ hfa).1 hfa₂ (ihadt hΓ hfa₂).1).1
                  hp₁ hp₂ (by simp only [Value.substDecl]) (by simp only [Value.substDecl])
                simp only [Value.substDecl] at hadt'
                simp only [List.length_map] at hlenu
                refine .cons rfl rfl hadt' (by simp only [List.length_map]; omega) ?_
                intro k hk
                simp only [List.length_map] at hk
                simp only [List.getElem_map]
                exact ((ihus k (by simp only [List.length_map]; omega) hΓ (hfw k hk)).2
                    (ihus k (by simp only [List.length_map]; omega) hΓ (hfw k hk)).1
                    (hfw₂ k (by omega))
                    (ihus k (by simp only [List.length_map]; omega) hΓ
                      (hfw₂ k (by omega))).1).1
                  hp₁ hp₂ (by simp only [List.getElem_map]) (by simp only [List.getElem_map])
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.1 hp₂ he₂)).2.2.2 hp₁ he₁
        | cons U' n' cs gs ws =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.2 hp₁ he₁)).1 hp₂ he₂
            | cons U'' n'' cs₂ gs₂ ws₂ =>
                obtain ⟨hfa, hfw⟩ := hf.cons_inv
                obtain ⟨hfa₂, hfw₂⟩ := hf₂.cons_inv
                simp only [Value.substDecl] at he₁ he₂ ⊢
                injection he₁ with hU hn hb hg hw
                injection he₂ with hU2 hn2 hb2 hg2 hw2
                subst hU; subst hn; subst hb; subst hg; subst hw
                subst hU2; subst hn2; subst hb2; subst hg2; subst hw2
                have hadt' := ((ihadt hΓ hfa).2 (ihadt hΓ hfa).1 hfa₂ (ihadt hΓ hfa₂).1).2
                  hp₁ hp₂ (by simp only [Value.substDecl]) (by simp only [Value.substDecl])
                simp only [Value.substDecl] at hadt'
                simp only [List.length_map] at hlenu
                refine .cons rfl rfl hadt' (by simp only [List.length_map]; omega) ?_
                intro k hk
                simp only [List.length_map] at hk
                simp only [List.getElem_map]
                exact ((ihus k (by simp only [List.length_map]; omega) hΓ (hfw k hk)).2
                    (ihus k (by simp only [List.length_map]; omega) hΓ (hfw k hk)).1
                    (hfw₂ k (by omega))
                    (ihus k (by simp only [List.length_map]; omega) hΓ
                      (hfw₂ k (by omega))).1).2
                  hp₁ hp₂ (by simp only [List.getElem_map]) (by simp only [List.getElem_map])
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
  case consAdt =>
      intro Γ' Α₀ v w U U_d n bs bs' σs σs' us tf
        he0 he1 hd hadtp hn htf hlenu hus ihadt ihus hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .consAdt he0 he1 hd hadtp hn htf hlenu hus
      subst he0; subst he1
      refine ⟨?_, ?_⟩
      refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD (n := n) hd hgl).symm] at htf
            have hadt' := (ihadt hΓ hf).1.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            have hlenf : us.length = (U_d.fieldTypes n cs gs).length := by
              rw [hlenu, ← htf, List.length_map]
            refine .consAdt rfl rfl hd hadt' hn
              (TypeDecl.fieldTypes_substDecl hD (n := n) hd hgl).symm
              (by simp only [List.length_map]; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            refine (ihus k hk hΓ (WfDeclTy.fieldType_false hD hd hf (by omega))).1.1 hp ?_
            simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD (n := n) hd hgl).symm] at htf
            have hadt' := (ihadt hΓ hf).1.2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            have hlenf : us.length = (U_d.fieldTypes n cs gs).length := by
              rw [hlenu, ← htf, List.length_map]
            refine .consAdt rfl rfl hd hadt' hn
              (TypeDecl.fieldTypes_substDecl hD (n := n) hd hgl).symm
              (by simp only [List.length_map]; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            refine (ihus k hk hΓ (WfDeclTy.fieldType_false hD hd hf (by omega))).1.2.1 hp ?_
            simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' cs gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hb hg hw
            subst hU; subst hn'; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).1.2.2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .consAdt rfl rfl hd hadt' hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).1.2.2.1 hp
              (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' cs gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hb hg hw
            subst hU; subst hn'; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).1.2.2.2 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .consAdt rfl rfl hd hadt' hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).1.2.2.2 hp
              (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
      intro hone p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.2.1 hp₂ he₂)).2.2.1 hp₁ he₁
        | cons U' n' cs gs ws =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.1 hp₁ he₁)).2.1 hp₂ he₂
            | adt U'' cs₂ gs₂ =>
                obtain ⟨hfa, hfw⟩ := hf.cons_inv
                simp only [Value.substDecl] at he₁ he₂ ⊢
                injection he₁ with hU hn' hb hg hw
                injection he₂ with hU2 hb2 hg2
                subst hU; subst hn'; subst hb; subst hg; subst hw
                subst hU2; subst hb2; subst hg2
                have hgl₂ := Nat.le_of_eq (hf₂.adt_inv hd).2.2.1.symm
                rw [(TypeDecl.fieldTypes_substDecl hD (n := n) hd hgl₂).symm] at htf
                have htfl := congrArg List.length htf
                simp only [List.length_map] at htfl hlenu
                have hadt' := ((ihadt hΓ hfa).2 (ihadt hΓ hfa).1 hf₂ (ihadt hΓ hf₂).1).1
                  hp₁ hp₂ (by simp only [Value.substDecl]) (by simp only [Value.substDecl])
                simp only [Value.substDecl] at hadt'
                refine .consAdt rfl rfl hd hadt' hn
                  (TypeDecl.fieldTypes_substDecl hD (n := n) hd hgl₂).symm
                  (by simp only [List.length_map]; omega) ?_
                intro k hk
                simp only [List.length_map] at hk
                simp only [List.getElem_map]
                exact ((ihus k (by simp only [List.length_map]; omega) hΓ (hfw k hk)).2
                    (ihus k (by simp only [List.length_map]; omega) hΓ (hfw k hk)).1
                    (WfDeclTy.fieldType_false hD hd hf₂ (by omega))
                    (ihus k (by simp only [List.length_map]; omega) hΓ
                      (WfDeclTy.fieldType_false hD hd hf₂ (by omega))).1).1
                  hp₁ hp₂ (by simp only [List.getElem_map])
                  (by simp only [← htf, List.getElem_map])
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.1 hp₂ he₂)).2.2.2 hp₁ he₁
        | cons U' n' cs gs ws =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.2 hp₁ he₁)).1 hp₂ he₂
            | adt U'' cs₂ gs₂ =>
                obtain ⟨hfa, hfw⟩ := hf.cons_inv
                simp only [Value.substDecl] at he₁ he₂ ⊢
                injection he₁ with hU hn' hb hg hw
                injection he₂ with hU2 hb2 hg2
                subst hU; subst hn'; subst hb; subst hg; subst hw
                subst hU2; subst hb2; subst hg2
                have hgl₂ := Nat.le_of_eq (hf₂.adt_inv hd).2.2.1.symm
                rw [(TypeDecl.fieldTypes_substDecl hD (n := n) hd hgl₂).symm] at htf
                have htfl := congrArg List.length htf
                simp only [List.length_map] at htfl hlenu
                have hadt' := ((ihadt hΓ hfa).2 (ihadt hΓ hfa).1 hf₂ (ihadt hΓ hf₂).1).2
                  hp₁ hp₂ (by simp only [Value.substDecl]) (by simp only [Value.substDecl])
                simp only [Value.substDecl] at hadt'
                refine .consAdt rfl rfl hd hadt' hn
                  (TypeDecl.fieldTypes_substDecl hD (n := n) hd hgl₂).symm
                  (by simp only [List.length_map]; omega) ?_
                intro k hk
                simp only [List.length_map] at hk
                simp only [List.getElem_map]
                exact ((ihus k (by simp only [List.length_map]; omega) hΓ (hfw k hk)).2
                    (ihus k (by simp only [List.length_map]; omega) hΓ (hfw k hk)).1
                    (WfDeclTy.fieldType_false hD hd hf₂ (by omega))
                    (ihus k (by simp only [List.length_map]; omega) hΓ
                      (WfDeclTy.fieldType_false hD hd hf₂ (by omega))).1).2
                  hp₁ hp₂ (by simp only [List.getElem_map])
                  (by simp only [← htf, List.getElem_map])
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
  case adtStruct =>
      intro Γ' Α₀ v w U U_d bs bs' σs σs' us tf
        he0 he1 hd hcl hhdr htf hlenu hus ihadt ihus hΓ p f hf
      have d : Subtype D Δ Γ' Α₀ v w := .adtStruct he0 he1 hd hcl hhdr htf hlenu hus
      subst he0; subst he1
      refine ⟨?_, ?_⟩
      refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
      · cases f with
        | cons U' n' cs gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hb hg hw
            subst hU; subst hn'; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).1.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .adtStruct rfl rfl hd hcl hadt' htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            exact (ihus k hk hΓ (hfw k (by
              simp only [List.length_map] at hlenu; omega))).1.1 hp
              (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' cs gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hb hg hw
            subst hU; subst hn'; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).1.2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .adtStruct rfl rfl hd hcl hadt' htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            exact (ihus k hk hΓ (hfw k (by
              simp only [List.length_map] at hlenu; omega))).1.2.1 hp
              (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm] at htf
            have hadt' := (ihadt hΓ hf).1.2.2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            have hlenf : us.length = (U_d.fieldTypes 0 cs gs).length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct rfl rfl hd hcl hadt'
              (TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm
              (by simp only [List.length_map]; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            refine (ihus k (by omega) hΓ (WfDeclTy.fieldType_false hD hd hf hk)).1.2.2.1 hp ?_
            simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm] at htf
            have hadt' := (ihadt hΓ hf).1.2.2.2 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            have hlenf : us.length = (U_d.fieldTypes 0 cs gs).length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct rfl rfl hd hcl hadt'
              (TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm
              (by simp only [List.length_map]; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            refine (ihus k (by omega) hΓ (WfDeclTy.fieldType_false hD hd hf hk)).1.2.2.2 hp ?_
            simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
      intro hone p₂ f₂ hf₂ hone₂
      refine ⟨fun hp₁ hp₂ he₁ he₂ => ?_, fun hp₁ hp₂ he₁ he₂ => ?_⟩
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.2.1 hp₂ he₂)).2.2.1 hp₁ he₁
        | adt U' cs gs =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.1 hp₁ he₁)).2.1 hp₂ he₂
            | cons U'' n'' cs₂ gs₂ ws₂ =>
                obtain ⟨hfa₂, hfw₂⟩ := hf₂.cons_inv
                simp only [Value.substDecl] at he₁ he₂ ⊢
                injection he₁ with hU hb hg
                injection he₂ with hU2 hn2 hb2 hg2 hw2
                subst hU; subst hb; subst hg
                subst hU2; subst hn2; subst hb2; subst hg2; subst hw2
                have hgl := Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
                rw [(TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm] at htf
                have htfl := congrArg List.length htf
                simp only [List.length_map] at htfl hlenu
                have hadt' := ((ihadt hΓ hf).2 (ihadt hΓ hf).1 hfa₂ (ihadt hΓ hfa₂).1).1
                  hp₁ hp₂ (by simp only [Value.substDecl]) (by simp only [Value.substDecl])
                simp only [Value.substDecl] at hadt'
                refine .adtStruct rfl rfl hd hcl hadt'
                  (TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm
                  (by simp only [List.length_map]; omega) ?_
                intro k hk
                simp only [List.length_map] at hk
                simp only [List.getElem_map]
                exact ((ihus k (by omega) hΓ (WfDeclTy.fieldType_false hD hd hf hk)).2
                    (ihus k (by omega) hΓ (WfDeclTy.fieldType_false hD hd hf hk)).1
                    (hfw₂ k (by omega))
                    (ihus k (by omega) hΓ (hfw₂ k (by omega))).1).1
                  hp₁ hp₂ (by simp only [← htf, List.getElem_map])
                  (by simp only [List.getElem_map])
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf (hone₂.1 hp₂ he₂)).2.2.2 hp₁ he₁
        | adt U' cs gs =>
            cases f₂ with
            | var b => exact (hdr.varTrans hΓ hf₂ (hone.2.2.2 hp₁ he₁)).1 hp₂ he₂
            | cons U'' n'' cs₂ gs₂ ws₂ =>
                obtain ⟨hfa₂, hfw₂⟩ := hf₂.cons_inv
                simp only [Value.substDecl] at he₁ he₂ ⊢
                injection he₁ with hU hb hg
                injection he₂ with hU2 hn2 hb2 hg2 hw2
                subst hU; subst hb; subst hg
                subst hU2; subst hn2; subst hb2; subst hg2; subst hw2
                have hgl := Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
                rw [(TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm] at htf
                have htfl := congrArg List.length htf
                simp only [List.length_map] at htfl hlenu
                have hadt' := ((ihadt hΓ hf).2 (ihadt hΓ hf).1 hfa₂ (ihadt hΓ hfa₂).1).2
                  hp₁ hp₂ (by simp only [Value.substDecl]) (by simp only [Value.substDecl])
                simp only [Value.substDecl] at hadt'
                refine .adtStruct rfl rfl hd hcl hadt'
                  (TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm
                  (by simp only [List.length_map]; omega) ?_
                intro k hk
                simp only [List.length_map] at hk
                simp only [List.getElem_map]
                exact ((ihus k (by omega) hΓ (WfDeclTy.fieldType_false hD hd hf hk)).2
                    (ihus k (by omega) hΓ (WfDeclTy.fieldType_false hD hd hf hk)).1
                    (hfw₂ k (by omega))
                    (ihus k (by omega) hΓ (hfw₂ k (by omega))).1).2
                  hp₁ hp₂ (by simp only [← htf, List.getElem_map])
                  (by simp only [List.getElem_map])
            | _ => simp [Value.substDecl] at he₂
        | _ => simp [Value.substDecl] at he₁
  case covariant =>
      intro Γ' a b _ ih hΓ p f hf
      refine ⟨?_, ?_⟩
      exact ⟨fun hp he => .covariant ((ih hΓ hf).1.1 hp he),
        fun hp he => .covariant ((ih hΓ hf).1.2.1 hp he),
        fun hp he => .covariant ((ih hΓ hf).1.2.2.1 hp he),
        fun hp he => .covariant ((ih hΓ hf).1.2.2.2 hp he)⟩
      intro _ p₂ f₂ hf₂ _
      exact ⟨fun hp₁ hp₂ he₁ he₂ =>
          .covariant (((ih hΓ hf).2 (ih hΓ hf).1 hf₂ (ih hΓ hf₂).1).1 hp₁ hp₂ he₁ he₂),
        fun hp₁ hp₂ he₁ he₂ =>
          .covariant (((ih hΓ hf).2 (ih hΓ hf).1 hf₂ (ih hΓ hf₂).1).2 hp₁ hp₂ he₁ he₂)⟩
  case contravariant =>
      intro Γ' a b _ ih hΓ p f hf
      refine ⟨?_, ?_⟩
      exact ⟨fun hp he => .contravariant ((ih hΓ hf).1.2.2.2 hp he),
        fun hp he => .contravariant ((ih hΓ hf).1.2.2.1 hp he),
        fun hp he => .contravariant ((ih hΓ hf).1.2.1 hp he),
        fun hp he => .contravariant ((ih hΓ hf).1.1 hp he)⟩
      intro _ p₂ f₂ hf₂ _
      exact ⟨fun hp₁ hp₂ he₁ he₂ =>
          .contravariant (((ih hΓ hf₂).2 (ih hΓ hf₂).1 hf (ih hΓ hf).1).1 hp₂ hp₁ he₂ he₁),
        fun hp₁ hp₂ he₁ he₂ =>
          .contravariant (((ih hΓ hf₂).2 (ih hΓ hf₂).1 hf (ih hΓ hf).1).2 hp₂ hp₁ he₂ he₁)⟩
  case invariant =>
      intro Γ' a b _ _ ih₀ ih₁ hΓ p f hf
      have hco : ∀ {q r : Variance}, (Variance.invariant : Variance) ≤ q → r ≤ q := by
        intro q r hq
        rw [Variance.eq_invariant_of_le hq]
        exact Variance.le_invariant
      refine ⟨?_, ?_⟩
      exact ⟨fun hp he => .invariant ((ih₀ hΓ hf).1.1 (hco hp) he) ((ih₁ hΓ hf).1.2.2.2 (hco hp) he),
        fun hp he => .invariant ((ih₀ hΓ hf).1.2.1 (hco hp) he) ((ih₁ hΓ hf).1.2.2.1 (hco hp) he),
        fun hp he => .invariant ((ih₀ hΓ hf).1.2.2.1 (hco hp) he) ((ih₁ hΓ hf).1.2.1 (hco hp) he),
        fun hp he => .invariant ((ih₀ hΓ hf).1.2.2.2 (hco hp) he) ((ih₁ hΓ hf).1.1 (hco hp) he)⟩
      intro _ p₂ f₂ hf₂ _
      exact ⟨fun hp₁ hp₂ he₁ he₂ =>
          .invariant (((ih₀ hΓ hf).2 (ih₀ hΓ hf).1 hf₂ (ih₀ hΓ hf₂).1).1 (hco hp₁) (hco hp₂) he₁ he₂)
            (((ih₁ hΓ hf₂).2 (ih₁ hΓ hf₂).1 hf (ih₁ hΓ hf).1).1 (hco hp₂) (hco hp₁) he₂ he₁),
        fun hp₁ hp₂ he₁ he₂ =>
          .invariant (((ih₀ hΓ hf).2 (ih₀ hΓ hf).1 hf₂ (ih₀ hΓ hf₂).1).2 (hco hp₁) (hco hp₂) he₁ he₂)
            (((ih₁ hΓ hf₂).2 (ih₁ hΓ hf₂).1 hf (ih₁ hΓ hf).1).2 (hco hp₂) (hco hp₁) he₂ he₁)⟩
  case fvar =>
      intro Γ' Α₀ ins ins' v name he htv hins hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .var he htv hins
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
      intro Γ' Α₀ ins v β τp τc he hsub hfc ihsub ihfc hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .mutBorrow he hsub hfc
      subst he
      have hkill : Ctx.Le Γ (Γ'.kill β) := Ctx.Le.trans hΓ (Ctx.Le.kill_self Γ' β)
      cases f with
      | mutBorrow γ gp gc =>
          obtain ⟨i, hi, rfl, hq, hgc⟩ := hf.mutBorrow_inv
          have hgp := hf.mutBorrow_inv_promise
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hβ hep hec
            subst hβ
            exact .mutBorrow rfl
              ((((ihsub hkill hgc).2 (ihsub hkill hgc).1 hgp (ihsub hkill hgp).1).1
                hp (Variance.reverse_le_reverse hp) hec hep).mono
                  (Ctx.Le.kill_le (hdr.lftAt hΓ hi (Variance.le_trans hp hq))))
              ((ihfc hΓ hgc).1 hp hec)
          · simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hβ hep hec
            subst hβ
            exact .mutBorrow rfl
              ((((ihsub hkill hgc).2 (ihsub hkill hgc).1 hgp (ihsub hkill hgp).1).2
                hp (Variance.reverse_le_reverse hp) hec hep).mono
                  (Ctx.Le.kill_le (hdr.lftAt hΓ hi (Variance.le_trans hp hq))))
              ((ihfc hΓ hgc).2 hp hec)
      | var a => exact hdr.varForget hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fshrBorrow =>
      intro Γ' Α₀ ins v β τ he hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .shrBorrow he
      subst he
      cases f with
      | shrBorrow γ g =>
          refine ⟨fun _ _ => ?_, fun _ _ => ?_⟩
          · simp only [Value.substDecl]; exact .shrBorrow rfl
          · simp only [Value.substDecl]; exact .shrBorrow rfl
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
          · simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hβ hτ
            subst hβ
            refine .mutLoan rfl ((ih hΓ hg).1 hp hτ) ?_
            rcases hcond with h | h
            · exact Or.inl h
            · exact Or.inr (LftDead.leDead h
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
          · simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hβ hτ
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
          · simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hβ hτ
            subst hβ
            refine .shrLoan rfl ((ih hΓ hg).1 hp hτ) ?_
            rcases hcond with h | h | ⟨γ₀, hmem, hle⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl (LftDead.leDead h
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
            · exact Or.inr (Or.inr ⟨γ₀, hmem, LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)) hle⟩)
          · simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hβ hτ
            subst hβ
            refine .shrLoan rfl ((ih hΓ hg).2 hp hτ) ?_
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
      intro Γ' Α₀ ins v U U_d C bs σs
        he hd hlenα hlenτ hforget hinside hent hfg ih hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v :=
        .adt he hd hlenα hlenτ hforget hinside hent hfg
      subst he
      cases f with
      | adt U' cs gs =>
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hd
            refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) hforget hinside ?_ ?_
            · refine AdtLftForgettable.ofComp hd
                (by simp only [List.length_map]) ?_ hent
              intro i hi
              simp only [List.length_map] at hi
              simp only [List.getElem_map]
              obtain ⟨l, hl, hcli, hle⟩ := hcl i hi
              rw [hcli]
              exact hdr.lftAt hΓ hl (Variance.le_trans (Variance.le_compose hp) hle)
            · intro j hj insj hvj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ih j (by simp only [List.length_map]; omega) insj hvj hΓ
                (hgl j hj)).1
                (le_compose_of_ne_contra
                  (hD.forget_var_ne_contravariant hd hforget (by omega) hvj) hp)
                (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hd
            refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) hforget hinside ?_ ?_
            · refine AdtLftForgettable.ofComp hd
                (by simp only [List.length_map]) ?_ hent
              intro i hi
              simp only [List.length_map] at hi
              simp only [List.getElem_map]
              obtain ⟨l, hl, hcli, hle⟩ := hcl i hi
              rw [hcli]
              exact LftComp.of_reverse
                (hdr.lftAt hΓ hl (Variance.le_trans (Variance.reverse_le_compose hp) hle))
            · intro j hj insj hvj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ih j (by simp only [List.length_map]; omega) insj hvj hΓ
                (hgl j hj)).2
                (le_compose_of_ne_contra
                  (hD.forget_var_ne_contravariant hd hforget (by omega) hvj) hp)
                (by simp only [List.getElem_map])
      | var a => exact hdr.varForget hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fcons =>
      intro Γ' Α₀ ins v U U_d m bs σs us
        he hd hlenα hlenτ hn hlenυ hfg ih hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .cons he hd hlenα hlenτ hn hlenυ hfg
      subst he
      cases f with
      | cons U' m' cs gs ws =>
          obtain ⟨_, hfw⟩ := hf.cons_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hm hb hg hw
            subst hU; subst hm; subst hb; subst hg; subst hw
            refine .cons rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) hn
              (by simpa only [List.length_map] using hlenυ) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ih k (by simp only [List.length_map]; omega) hΓ (hfw k hk)).1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hm hb hg hw
            subst hU; subst hm; subst hb; subst hg; subst hw
            refine .cons rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) hn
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
        he hd hlenα hlenτ hone htf hfg ih hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .struct he hd hlenα hlenτ hone htf hfg
      subst he
      cases f with
      | adt U' cs gs =>
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl := Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm] at htf
            have htfl := congrArg List.length htf
            simp only [List.length_map] at htfl
            refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) hone
              (TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ih k (by omega) hΓ (WfDeclTy.fieldType_false hD hd hf hk)).1 hp
              (by simp only [← htf, List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl := Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm] at htf
            have htfl := congrArg List.length htf
            simp only [List.length_map] at htfl
            refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) hone
              (TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ih k (by omega) hΓ (WfDeclTy.fieldType_false hD hd hf hk)).2 hp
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

/-- **The `Forgettable` half of `Subtype.substDeclTrans`, standalone.**

The mutual recursor forces the two halves to be proved together, but only the
`Subtype` half is what the recursor's conclusion exposes. Now that the
`Subtype` half is available for *arbitrary* derivations, the `Forgettable` half
is a self-contained induction: `Forgettable-MutableBorrow`'s subtyping premise is
discharged by `Subtype.substDeclTrans` rather than by an induction hypothesis, so
the `Subtype` and `SubtypeV` motives can be taken trivial.

This is what lets `TypeDecl.fieldTypes_forgettable` — and hence
`Subtype.forgettable_left` — sit upstream of `Forgettable.substDecl`. -/
theorem Forgettable.substDeclTrans (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs')
    {Γ₀ : LftCtx} {Α₀ : LftSet} {ins₀ : Bool} {g₀ : Value}
    (d : Forgettable D Δ Γ₀ Α₀ ins₀ g₀) :
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
      (Variance.covariant ≤ p → g₀ = f.substDecl T_d αs' τs' →
         Forgettable D Δ Γ₀ Α₀ ins₀ (f.substDecl T_d αs τs)) ∧
      (Variance.contravariant ≤ p → g₀ = f.substDecl T_d αs τs →
         Forgettable D Δ Γ₀ Α₀ ins₀ (f.substDecl T_d αs' τs')) := by
  refine Forgettable.rec
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ' Α ins g _ =>
      Ctx.Le Γ Γ' → ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
        (Variance.covariant ≤ p → g = f.substDecl T_d αs' τs' →
           Forgettable D Δ Γ' Α ins (f.substDecl T_d αs τs)) ∧
        (Variance.contravariant ≤ p → g = f.substDecl T_d αs τs →
           Forgettable D Δ Γ' Α ins (f.substDecl T_d αs' τs')))
    ?refl ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
    ?fmutLoan ?fshrLoan ?fadt ?fcons ?fstruct ?fbot
    d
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
  case mutBorrowDeadRight => intros; trivial
  case shrBorrowDeadRight => intros; trivial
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
      intro Γ' Α₀ ins ins' v name he htv hins hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .var he htv hins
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
      have ihsub := Subtype.substDeclTrans hD hdr hsub
      have d : Forgettable D Δ Γ' Α₀ ins v := .mutBorrow he hsub hfc
      subst he
      have hkill : Ctx.Le Γ (Γ'.kill β) := Ctx.Le.trans hΓ (Ctx.Le.kill_self Γ' β)
      cases f with
      | mutBorrow γ gp gc =>
          obtain ⟨i, hi, rfl, hq, hgc⟩ := hf.mutBorrow_inv
          have hgp := hf.mutBorrow_inv_promise
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hβ hep hec
            subst hβ
            exact .mutBorrow rfl
              ((((ihsub hkill hgc).2 (ihsub hkill hgc).1 hgp (ihsub hkill hgp).1).1
                hp (Variance.reverse_le_reverse hp) hec hep).mono
                  (Ctx.Le.kill_le (hdr.lftAt hΓ hi (Variance.le_trans hp hq))))
              ((ihfc hΓ hgc).1 hp hec)
          · simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hβ hep hec
            subst hβ
            exact .mutBorrow rfl
              ((((ihsub hkill hgc).2 (ihsub hkill hgc).1 hgp (ihsub hkill hgp).1).2
                hp (Variance.reverse_le_reverse hp) hec hep).mono
                  (Ctx.Le.kill_le (hdr.lftAt hΓ hi (Variance.le_trans hp hq))))
              ((ihfc hΓ hgc).2 hp hec)
      | var a => exact hdr.varForget hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fshrBorrow =>
      intro Γ' Α₀ ins v β τ he hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .shrBorrow he
      subst he
      cases f with
      | shrBorrow γ g =>
          refine ⟨fun _ _ => ?_, fun _ _ => ?_⟩
          · simp only [Value.substDecl]; exact .shrBorrow rfl
          · simp only [Value.substDecl]; exact .shrBorrow rfl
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
          · simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hβ hτ
            subst hβ
            refine .mutLoan rfl ((ih hΓ hg).1 hp hτ) ?_
            rcases hcond with h | h
            · exact Or.inl h
            · exact Or.inr (LftDead.leDead h
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
          · simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hβ hτ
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
          · simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hβ hτ
            subst hβ
            refine .shrLoan rfl ((ih hΓ hg).1 hp hτ) ?_
            rcases hcond with h | h | ⟨γ₀, hmem, hle⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl (LftDead.leDead h
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
            · exact Or.inr (Or.inr ⟨γ₀, hmem, LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)) hle⟩)
          · simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hβ hτ
            subst hβ
            refine .shrLoan rfl ((ih hΓ hg).2 hp hτ) ?_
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
      intro Γ' Α₀ ins v U U_d C bs σs
        he hd hlenα hlenτ hforget hinside hent hfg ih hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v :=
        .adt he hd hlenα hlenτ hforget hinside hent hfg
      subst he
      cases f with
      | adt U' cs gs =>
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hd
            refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) hforget hinside ?_ ?_
            · refine AdtLftForgettable.ofComp hd
                (by simp only [List.length_map]) ?_ hent
              intro i hi
              simp only [List.length_map] at hi
              simp only [List.getElem_map]
              obtain ⟨l, hl, hcli, hle⟩ := hcl i hi
              rw [hcli]
              exact hdr.lftAt hΓ hl (Variance.le_trans (Variance.le_compose hp) hle)
            · intro j hj insj hvj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ih j (by simp only [List.length_map]; omega) insj hvj hΓ
                (hgl j hj)).1
                (le_compose_of_ne_contra
                  (hD.forget_var_ne_contravariant hd hforget (by omega) hvj) hp)
                (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hd
            refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) hforget hinside ?_ ?_
            · refine AdtLftForgettable.ofComp hd
                (by simp only [List.length_map]) ?_ hent
              intro i hi
              simp only [List.length_map] at hi
              simp only [List.getElem_map]
              obtain ⟨l, hl, hcli, hle⟩ := hcl i hi
              rw [hcli]
              exact LftComp.of_reverse
                (hdr.lftAt hΓ hl (Variance.le_trans (Variance.reverse_le_compose hp) hle))
            · intro j hj insj hvj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ih j (by simp only [List.length_map]; omega) insj hvj hΓ
                (hgl j hj)).2
                (le_compose_of_ne_contra
                  (hD.forget_var_ne_contravariant hd hforget (by omega) hvj) hp)
                (by simp only [List.getElem_map])
      | var a => exact hdr.varForget hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
               fun _ he => by simp [Value.substDecl] at he⟩
  case fcons =>
      intro Γ' Α₀ ins v U U_d m bs σs us
        he hd hlenα hlenτ hn hlenυ hfg ih hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .cons he hd hlenα hlenτ hn hlenυ hfg
      subst he
      cases f with
      | cons U' m' cs gs ws =>
          obtain ⟨_, hfw⟩ := hf.cons_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hm hb hg hw
            subst hU; subst hm; subst hb; subst hg; subst hw
            refine .cons rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) hn
              (by simpa only [List.length_map] using hlenυ) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ih k (by simp only [List.length_map]; omega) hΓ (hfw k hk)).1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hm hb hg hw
            subst hU; subst hm; subst hb; subst hg; subst hw
            refine .cons rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) hn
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
        he hd hlenα hlenτ hone htf hfg ih hΓ p f hf
      have d : Forgettable D Δ Γ' Α₀ ins v := .struct he hd hlenα hlenτ hone htf hfg
      subst he
      cases f with
      | adt U' cs gs =>
          refine ⟨fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl := Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm] at htf
            have htfl := congrArg List.length htf
            simp only [List.length_map] at htfl
            refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) hone
              (TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ih k (by omega) hΓ (WfDeclTy.fieldType_false hD hd hf hk)).1 hp
              (by simp only [← htf, List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl := Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm] at htf
            have htfl := congrArg List.length htf
            simp only [List.length_map] at htfl
            refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
              (by simpa only [List.length_map] using hlenτ) hone
              (TypeDecl.fieldTypes_substDecl hD (n := 0) hd hgl).symm ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ih k (by omega) hΓ (WfDeclTy.fieldType_false hD hd hf hk)).2 hp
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
theorem SubstHdrT.ofPositional (hD : D.WellFormed) {Γ : LftCtx} {T_d : TypeDecl}
    (hndl : (T_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hwf : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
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
        Forgettable D Δ Γ' Α ins τs[j] → Forgettable D Δ Γ' Α ins (τs'[j]'(by omega))) :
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
  have hwfj : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ := fun j hj =>
    hwf.args τs[j] (List.getElem_mem hj)
  have hwfj' : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ := fun j hj =>
    hwf.args' τs'[j] (List.getElem_mem hj)
  refine ⟨?_, TypeDecl.lftArg_bridge hndl hlenα hα, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the shared sub-header
    refine SubstHdr.ofPositional hndl hndt hwf hlenα hα hlenτ ?_ ?_ ?_ ?_
    · exact fun j hj hp _ _ hΓ h =>
        SharedSubtype.trans hD ((h.wellFormed_iff hD).mpr (hwfj j hj)) h
          ((((hτ j hj).of_le hp).out_cov.toShared hD (hwfj j hj)).mono hΓ)
    · exact fun j hj hp _ _ hΓ h =>
        SharedSubtype.trans hD
          ((h.wellFormed_iff hD).mpr (hwfj' j (by omega))) h
          ((((hτ j hj).of_le hp).out_contra.toShared hD (hwfj' j (by omega))).mono hΓ)
    · exact fun j hj hp _ _ hΓ h =>
        SharedSubtype.trans hD (hwfj j hj)
          ((((hτ j hj).of_le hp).out_cov.toShared hD (hwfj j hj)).mono hΓ) h
    · exact fun j hj hp _ _ hΓ h =>
        SharedSubtype.trans hD (hwfj' j (by omega))
          ((((hτ j hj).of_le hp).out_contra.toShared hD (hwfj' j (by omega))).mono hΓ) h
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
