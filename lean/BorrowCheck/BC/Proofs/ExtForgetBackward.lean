/-
  BorrowCheck.BC.Proofs.ExtForgetBackward — extended forgettability is closed under
  extended subtyping on the left, in `ext(Γ)`.

  `ExtForgettable.of_extSubtype` is the extended counterpart of `Forgettable.of_subtype`
  (`BC.Proofs.Transitivity`), and its proof follows `forgettable_backward_closedRec`: a
  structural induction on the subtyping derivation, generalized over a weakening of the
  context in which the target is forgettable. Every context reached from `ext(Γ)` by the
  rules allowed in the `regular` and `fnptr` modes binds and consumes no lifetime
  (`ExtLftCtx.Plain`), so ExtForgettable-Cons-Exists binds nothing and the forbidden-lifetime
  premises are trivial. The shared-mode rules (only reached below shared borrows, where
  ExtForgettable-SharedBorrow needs no premise) are not inspected.

  The ExtSubtype-Adt case against an ExtForgettable-Struct target transports forgettability
  of the field types across the ADT header (`ExtForgettable.substDeclTrans`, the counterpart
  of `Forgettable.substDeclTrans`), with the variance transport of the header given by
  `WfVariance.extSubstDeclRegular`. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.ExtFieldTypes
public import BorrowCheck.BC.Proofs.ExtSubstDecl
public import BorrowCheck.BC.Proofs.SubtypeTransport
public import BorrowCheck.BC.Proofs.ExtLftCtx
public import BorrowCheck.Tactics.SubstFree

@[expose] public section

namespace BorrowCheck.BC

/-! ### Contexts which neither bind nor consume a lifetime -/

theorem ExtLftCtx.Plain.kill {Γ : ExtLftCtx} (h : Γ.Plain) (α : Option Lifetime) :
    (Γ.kill α).Plain :=
  ⟨by simp [ExtLftCtx.kill, h.1], by simp [ExtLftCtx.kill, h.2]⟩

theorem ExtLftCtx.Plain.restrict_eq {Γ : ExtLftCtx} (h : Γ.Plain) (α : Option Lifetime) :
    Γ.restrict α = Γ := by
  rw [(h.restrict α).eq_ext, h.eq_ext]
  rfl

theorem ExtLftCtx.Plain.eq_of_ctx {Γ Γ' : ExtLftCtx} (h : Γ.Plain) (h' : Γ'.Plain)
    (hc : Γ.ctx = Γ'.ctx) : Γ = Γ' := by
  rw [h.eq_ext, h'.eq_ext, hc]

theorem ExtLftCtx.Plain.split_eq {Γ : ExtLftCtx} (h : Γ.Plain) {Γs : List ExtLftCtx}
    (hs : Γ.Split Γs) (k : Nat) (hk : k < Γs.length) : Γs[k] = Γ :=
  (h.split hs k hk).eq_of_ctx h (hs.ctx_eq k hk)

theorem ExtLftCtx.Plain.extendC_withExists {Γ : ExtLftCtx} (h : Γ.Plain) (X : Finset Lifetime)
    (C : List LftOptConstraint) : ((Γ.withExists (Γ.exists \ X)).extendC C).Plain :=
  ⟨by simp [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists, h.1],
    by simp [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists, h.2]⟩

theorem ExtLftCtx.ctx_extendC_leEach_nil (Γ : ExtLftCtx) (X : Finset Lifetime)
    (μ : Option Lifetime) :
    ((Γ.withExists X).extendC (LftOptConstraint.leEach μ [])).ctx = Γ.ctx :=
  LftCtx.extend_nil_leEach_none Γ.ctx []

theorem ExtLftCtx.Plain.noForbidden {Γ : ExtLftCtx} (h : Γ.Plain) (τ : Value) :
    Γ.NoForbidden τ := by
  rw [h.eq_ext]
  exact ExtLftCtx.noForbidden_ext _ τ

/-- ExtSubtype-Trans in a context which neither binds nor consumes a lifetime. -/
theorem ExtSubtype.trans_plain {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ₀ τ₁ τ₂ : Value} (hP : Γ.Plain)
    (h₀₁ : ExtSubtype D Δ Γ Α m τ₀ τ₁) (h₁₂ : ExtSubtype D Δ Γ Α m τ₁ τ₂) :
    ExtSubtype D Δ Γ Α m τ₀ τ₂ :=
  .transRule (by rwa [hP.seal_eq]) (by rwa [hP.seal_eq])

/-- A derivation at `Α = ∅` in a context which neither binds nor consumes a lifetime holds
    at every `Α`. -/
theorem ExtSubtype.of_empty_alpha_plain {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value} (hP : Γ.Plain)
    (h : ExtSubtype D Δ Γ ∅ m τ τ') : ExtSubtype D Δ Γ Α m τ τ' := by
  rw [hP.eq_ext] at h ⊢
  exact h.retarget_alpha_ext (fun _ hβ => absurd hβ (Finset.notMem_empty _))

/-- The `fnptr` mode of `ext(Γ)` is below the `regular` one. -/
theorem ExtSubtype.fnptr_toRegular_ext {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ' : Value} (h : ExtSubtype D Δ (.ext Γ) Α .fnptr τ τ') :
    ExtSubtype D Δ (.ext Γ) Α .regular τ τ' :=
  SubtypeM.toExt (h.fnptr_toPlain ⟨rfl, rfl⟩ rfl).fnptr_toRegular

/-- Context weakening for variance-indexed extended subtyping, in contexts which neither
    bind nor consume a lifetime, for well-formed values. -/
theorem ExtSubtypeV.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : ExtLftCtx}
    {m : ExtSubtypeMode} {p : Variance} {τ τ' : Value} (hD : D.WellFormed)
    (hle : Ctx.Le Γ.ctx Γ'.ctx) (hP : Γ.Plain) (hP' : Γ'.Plain) (hw : τ.WellFormed D Δ)
    (hw' : τ'.WellFormed D Δ) (h : ExtSubtypeV D Δ Γ m p τ τ') :
    ExtSubtypeV D Δ Γ' m p τ τ' := by
  cases h with
  | covariant h => exact .covariant (h.mono hD hle hP hP' hw)
  | contravariant h => exact .contravariant (h.mono hD hle hP hP' hw')
  | invariant h₀ h₁ => exact .invariant (h₀.mono hD hle hP hP' hw) (h₁.mono hD hle hP hP' hw')

/-- The counterpart of `AdtLftForgettable.ofComp`. -/
theorem ExtAdtLftForgettable.ofComp {D : DeclCtx} {Γ : ExtLftCtx} {T : String}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} (hd : D.HasTypeDecl T T_d)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ.ctx (T_d.lftVariance i) αs[i] (αs'[i]'(by omega)))
    (h : ExtAdtLftForgettable D Γ T αs') :
    ExtAdtLftForgettable D Γ T αs := by
  obtain ⟨T_d', hd', αs'', hlen, hcomp, hnf, hcons⟩ := h
  have heq : T_d = T_d' := hd.unique hd'
  subst T_d'
  exact ⟨T_d, hd, αs'', by omega,
    fun i hi => (hα i hi).trans (hcomp i (by omega)), hnf, hcons⟩

/-! ### Transporting extended forgettability across an ADT header -/

/-- The header data relating the two instantiations `(αs, τs)` and `(αs', τs')` of `T_d`
    for extended forgettability in contexts which neither bind nor consume a lifetime:
    the well-formedness of the arguments, the lifetime comparisons and the type-argument
    comparisons of ExtSubtype-Adt (in the regular mode of `ext(Γ)`), and the two
    forgettability transports of the type arguments (the counterpart of `SubstHdrT`).
    Proof-only. -/
structure ExtSubstHdrF (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) : Prop where
  ok : SubstWfOkC D T_d Δ τs τs'
  lft : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name)
  var : ∀ X : Finset String, ExtVarHypR D Δ Γ T_d τs τs' X
  forget : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γe : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {ins : Bool},
      Γe.Plain → Ctx.Le Γ Γe.ctx →
      ExtForgettable D Δ Γe μ Α ins (tyDT T_d τs' j hj) →
      ExtForgettable D Δ Γe μ Α ins (tyDT T_d τs j hj)
  forgetRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γe : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {ins : Bool},
      Γe.Plain → Ctx.Le Γ Γe.ctx →
      ExtForgettable D Δ Γe μ Α ins (tyDT T_d τs j hj) →
      ExtForgettable D Δ Γe μ Α ins (tyDT T_d τs' j hj)

namespace ExtSubstHdrF

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
  {αs αs' : List (Option Lifetime)} {τs τs' : List Value}

/-- The variance transport of the header (`WfVariance.extSubstDeclRegular`), in every
    weaker context which neither binds nor consumes a lifetime. -/
theorem tr (hdr : ExtSubstHdrF D Δ Γ T_d αs αs' τs τs') {Γe : ExtLftCtx} (hP : Γe.Plain)
    (hΓ : Ctx.Le Γ Γe.ctx) {p : Variance} {f : Value} (hf : WfDeclTy D p T_d f) :
    ExtSubtypeV D Δ Γe .regular p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  (hf.variance.extSubstDeclRegular (fun a ha => hf.fnv a ha) hdr.ok.shape hdr.lft
      (hdr.var _) hdr.ok hf.wf hf.arity hf.noEmpty).mono hdr.ok.decls hΓ ⟨rfl, rfl⟩ hP
    (hdr.ok.wfInst hf.wf) (hdr.ok.wfInst' hf.wf)

/-- The header comparison for a lifetime binder, read at the polarity the position
    demands. -/
theorem lftAt (hdr : ExtSubstHdrF D Δ Γ T_d αs αs' τs τs') {Γ' : LftCtx} (hΓ : Ctx.Le Γ Γ')
    {i : Nat} (hi : i < T_d.lifetimes.length) {q : Variance}
    (hq : q ≤ (T_d.lifetimes[i]).variance) :
    LftComp Γ' q (T_d.lftArg αs (T_d.lifetimes[i]).name)
      (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
  LftComp.of_le hq ((hdr.lft i hi).mono hΓ)

/-- The `f = .var a` case of the transport. -/
theorem varForget (hdr : ExtSubstHdrF D Δ Γ T_d αs αs' τs τs') {Γe : ExtLftCtx}
    (hP : Γe.Plain) (hΓ : Ctx.Le Γ Γe.ctx) {p : Variance} {a : String}
    (hf : WfDeclTy D p T_d (.var a)) {μ : Option Lifetime} {Α : LftSet} {ins : Bool}
    {g : Value} (h : ExtForgettable D Δ Γe μ Α ins g) :
    (.covariant ≤ p → g = (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       ExtForgettable D Δ Γe μ Α ins ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
    (.contravariant ≤ p → g = (Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       ExtForgettable D Δ Γe μ Α ins
         ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs')) := by
  cases hf.variance with
  | @var _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option LftVar)) (ρs : List Value),
          (Value.var a).substDecl T_d βs ρs = tyDT T_d ρs i hi := by
        intro _ _
        simp only [Value.substDecl, tyDT, hname]
      simp only [hsub]
      exact ⟨fun hp he => hdr.forget i hi (Variance.le_trans hp hle) hP hΓ (he ▸ h),
        fun hp he => hdr.forgetRev i hi (Variance.le_trans hp hle) hP hΓ (he ▸ h)⟩
  | _ => simp only [reduceCtorEq] at *

end ExtSubstHdrF

/-- The lifetime that ExtForgettable-SharedLoan adds to the enclosing set can be removed
    again when the loan's own side condition holds. -/
theorem ExtForgettable.change_alpha_insert {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α Α' : LftSet} {inside : Bool} {v : Value} {β : Option Lifetime}
    (h : ExtForgettable D Δ Γ μ (insert β Α) inside v)
    (hβ : inside = true ∨ LftDead Γ.ctx β ∨ ∃ γ ∈ Α', Γ.NotForbidden γ ∧ LftLe Γ.ctx β γ)
    (hsub : Α ⊆ Α') :
    ExtForgettable D Δ Γ μ Α' inside v :=
  h.change_alpha (fun b hb => by
    rcases Finset.mem_insert.mp hb with hbeq | hbΑ
    case inl =>
      subst hbeq
      exact hβ.imp_right (Or.imp_right Or.inr)
    case inr =>
      exact Or.inr (Or.inr (Or.inl (hsub hbΑ))))

private theorem WfVariance.not_ifThenElse {D : DeclCtx} {p : Variance}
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

/-- **Transporting extended forgettability across an ADT header**, in contexts which neither
    bind nor consume a lifetime: the counterpart of `Forgettable.substDeclTrans`. The
    subtyping premise of ExtForgettable-MutableBorrow is transported by composing it with
    the variance transport of the header (`ExtSubstHdrF.tr`). -/
theorem ExtForgettable.substDeclTrans {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : ExtSubstHdrF D Δ Γ T_d αs αs' τs τs')
    {Γ₀ : ExtLftCtx} {μ₀ : Option Lifetime} {Α₀ : LftSet} {ins₀ : Bool} {g₀ : Value}
    (d : ExtForgettable D Δ Γ₀ μ₀ Α₀ ins₀ g₀) :
    Γ₀.Plain → Ctx.Le Γ Γ₀.ctx → ∀ {p : Variance} {f : Value}, WfDeclTy D p T_d f →
      (Variance.covariant ≤ p → g₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         ExtForgettable D Δ Γ₀ μ₀ Α₀ ins₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
      (Variance.contravariant ≤ p → g₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         ExtForgettable D Δ Γ₀ μ₀ Α₀ ins₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) := by
  apply ExtForgettable.recF
    (motive_1 := fun Γe μ Α ins g _ =>
      Γe.Plain → Ctx.Le Γ Γe.ctx → ∀ {p : Variance} {f : Value}, WfDeclTy D p T_d f →
        (Variance.covariant ≤ p → g = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
           ExtForgettable D Δ Γe μ Α ins (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
        (Variance.contravariant ≤ p → g = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
           ExtForgettable D Δ Γe μ Α ins (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')))
    (t := d)
  case var =>
    intro Γe μ Α ins v a hv htv hP hΓ p f hf
    have d : ExtForgettable D Δ Γe μ Α ins v := .var hv htv
    subst hv
    cases f with
    | var b => exact hdr.varForget hP hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩
  case box =>
    intro Γe μ Α ins v τ hv hfg ih hP hΓ p f hf
    have d : ExtForgettable D Δ Γe μ Α ins v := .box hv hfg
    subst hv
    cases f with
    | box g =>
        refine ⟨fun hp he => ?_, fun hp he => ?_⟩
        case refine_1 =>
          simp only [Value.substDecl] at he ⊢
          injection he with heg
          exact .box rfl ((ih hP hΓ hf.box_inv).1 hp heg)
        case refine_2 =>
          simp only [Value.substDecl] at he ⊢
          injection he with heg
          exact .box rfl ((ih hP hΓ hf.box_inv).2 hp heg)
    | var a => exact hdr.varForget hP hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩
  case lit =>
    intro Γe μ Α ins v tl hv hP hΓ p f hf
    have d : ExtForgettable D Δ Γe μ Α ins v := .lit hv
    subst hv
    cases f with
    | lit l =>
        exact ⟨fun _ _ => by simp only [Value.substDecl]; exact .lit rfl,
          fun _ _ => by simp only [Value.substDecl]; exact .lit rfl⟩
    | var a => exact hdr.varForget hP hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩
  case shrBorrow =>
    intro Γe μ Α ins v β τ hv hnf hP hΓ p f hf
    have d : ExtForgettable D Δ Γe μ Α ins v := .shrBorrow hv hnf
    subst hv
    cases f with
    | shrBorrow γ g =>
        obtain ⟨c, rfl⟩ := LftVar.exists_monadLift_of_closed
          (Value.WellFormed.shrBorrow_iff.mp hf.wf).2
        exact ⟨fun _ _ => by
            simp only [Value.substDecl, TypeDecl.substLftVar_bind]
            exact .shrBorrow rfl (hP.noForbidden _),
          fun _ _ => by
            simp only [Value.substDecl, TypeDecl.substLftVar_bind]
            exact .shrBorrow rfl (hP.noForbidden _)⟩
    | var a => exact hdr.varForget hP hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩
  case bot =>
    intro Γe μ Α ins v τ hv hP hΓ p f hf
    have d : ExtForgettable D Δ Γe μ Α ins v := .bot hv
    subst hv
    cases f with
    | bot g =>
        exact ⟨fun _ _ => by simp only [Value.substDecl]; exact .bot rfl,
          fun _ _ => by simp only [Value.substDecl]; exact .bot rfl⟩
    | var a => exact hdr.varForget hP hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩
  case fnPtr =>
    intro Γe μ Α ins v n C σs τ hv hnf hP hΓ p f hf
    have d : ExtForgettable D Δ Γe μ Α ins v := .fnPtr hv hnf
    subst hv
    cases f with
    | fnPtr m fC fs f₀ =>
        exact ⟨fun _ _ => by simp only [Value.substDecl]; exact .fnPtr rfl (hP.noForbidden _),
          fun _ _ => by simp only [Value.substDecl]; exact .fnPtr rfl (hP.noForbidden _)⟩
    | var a => exact hdr.varForget hP hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩
  case tuple =>
    intro Γe μ Α ins v σs Γs hv hsplit hlenΓ hfg ih hP hΓ p f hf
    have d : ExtForgettable D Δ Γe μ Α ins v := .tuple hv hsplit hlenΓ hfg
    subst hv
    cases f with
    | tuple gs =>
        have hg := hf.tuple_inv
        refine ⟨fun hp he => ?_, fun hp he => ?_⟩
        case refine_1 =>
          simp only [Value.substDecl] at he ⊢
          injection he with hts
          subst hts
          simp only [List.length_map] at hlenΓ
          refine .tuple rfl hsplit (by simp only [List.length_map]; exact hlenΓ) ?_
          intro i hi
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact (ih i (by simp only [List.length_map]; omega) (hP.split hsplit i (by omega))
            (by rw [hsplit.ctx_eq i (by omega)]; exact hΓ) (hg i hi)).1 hp
            (by simp only [List.getElem_map])
        case refine_2 =>
          simp only [Value.substDecl] at he ⊢
          injection he with hts
          subst hts
          simp only [List.length_map] at hlenΓ
          refine .tuple rfl hsplit (by simp only [List.length_map]; exact hlenΓ) ?_
          intro i hi
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact (ih i (by simp only [List.length_map]; omega) (hP.split hsplit i (by omega))
            (by rw [hsplit.ctx_eq i (by omega)]; exact hΓ) (hg i hi)).2 hp
            (by simp only [List.getElem_map])
    | var a => exact hdr.varForget hP hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩
  case mutLoan =>
    intro Γe μ Α ins v β τ hv hnf hfg hcond ih hP hΓ p f hf
    have d : ExtForgettable D Δ Γe μ Α ins v := .mutLoan hv hnf hfg hcond
    subst hv
    cases f with
    | mutLoan γ g =>
        obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
        refine ⟨fun hp he => ?_, fun hp he => ?_⟩
        case refine_1 =>
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
          injection he with hβ hτ
          rw [LftVar.monadLift_inj] at hβ
          subst hβ
          refine .mutLoan rfl (hP.notForbidden _) ((ih hP.sealed hΓ hg).1 hp hτ) ?_
          rcases hcond with h | h
          case inl => exact Or.inl h
          case inr =>
            exact Or.inr (LftDead.leDead h
              (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
        case refine_2 =>
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
          injection he with hβ hτ
          rw [LftVar.monadLift_inj] at hβ
          subst hβ
          refine .mutLoan rfl (hP.notForbidden _) ((ih hP.sealed hΓ hg).2 hp hτ) ?_
          rcases hcond with h | h
          case inl => exact Or.inl h
          case inr =>
            exact Or.inr (LftDead.leDead h
              (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
    | var a => exact hdr.varForget hP hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩
  case shrLoan =>
    intro Γe μ Α ins v β τ hv hnf hfg hcond ih hP hΓ p f hf
    have d : ExtForgettable D Δ Γe μ Α ins v := .shrLoan hv hnf hfg hcond
    subst hv
    cases f with
    | shrLoan γ g =>
        obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
        have hcond' : ∀ x, ins = true ∨ LftDead Γe.ctx β ∨
            ∃ γ ∈ insert x Α, Γe.NotForbidden γ ∧ LftLe Γe.ctx β γ := fun _ =>
          hcond.imp_right (Or.imp_right fun ⟨γ₀, hmem, hnfγ, hle⟩ =>
            ⟨γ₀, Finset.mem_insert_of_mem hmem, hnfγ, hle⟩)
        refine ⟨fun hp he => ?_, fun hp he => ?_⟩
        case refine_1 =>
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
          injection he with hβ hτ
          rw [LftVar.monadLift_inj] at hβ
          subst hβ
          have h₁ := (ih (hP.restrict _) hΓ hg).1 hp hτ
          rw [hP.restrict_eq] at h₁
          refine .shrLoan rfl (hP.notForbidden _) (by
            rw [hP.restrict_eq]
            exact h₁.change_alpha_insert (hcond' _) (Finset.subset_insert _ _)) ?_
          rcases hcond with h | h | ⟨γ₀, hmem, hnfγ, hle⟩
          case inl => exact Or.inl h
          case inr.inl =>
            exact Or.inr (Or.inl (LftDead.leDead h
              (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
          case inr.inr =>
            exact Or.inr (Or.inr ⟨γ₀, hmem, hnfγ, LftLe.trans
              (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)) hle⟩)
        case refine_2 =>
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
          injection he with hβ hτ
          rw [LftVar.monadLift_inj] at hβ
          subst hβ
          have h₁ := (ih (hP.restrict _) hΓ hg).2 hp hτ
          rw [hP.restrict_eq] at h₁
          refine .shrLoan rfl (hP.notForbidden _) (by
            rw [hP.restrict_eq]
            exact h₁.change_alpha_insert (hcond' _) (Finset.subset_insert _ _)) ?_
          rcases hcond with h | h | ⟨γ₀, hmem, hnfγ, hle⟩
          case inl => exact Or.inl h
          case inr.inl =>
            exact Or.inr (Or.inl (LftDead.leDead h
              (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
          case inr.inr =>
            exact Or.inr (Or.inr ⟨γ₀, hmem, hnfγ, LftLe.trans
              (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)) hle⟩)
    | var a => exact hdr.varForget hP hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩
  case mutBorrow =>
    intro Γe μ Α ins v β τp τc hv hnf hsub hfc ihfc hP hΓ p f hf
    have d : ExtForgettable D Δ Γe μ Α ins v := .mutBorrow hv hnf hsub hfc
    subst hv
    cases f with
    | mutBorrow γ gp gc =>
        obtain ⟨i, hi, rfl, hq, hgc⟩ := hf.mutBorrow_inv
        have hgp := hf.mutBorrow_inv_promise
        have hPk : ∀ ρ, (Γe.kill ρ).Plain := fun ρ => hP.kill ρ
        have hkill : ∀ ρ, Ctx.Le Γ (Γe.kill ρ).ctx := fun ρ =>
          Ctx.Le.trans hΓ (Ctx.Le.kill_self Γe.ctx ρ)
        refine ⟨fun hp he => ?_, fun hp he => ?_⟩
        case refine_1 =>
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
          injection he with hβ hep hec
          rw [LftVar.monadLift_inj] at hβ
          subst hβ hep hec
          have hcc := ((hdr.tr (hPk (T_d.lftArg αs' (T_d.lifetimes[i]).name))
            (hkill _) hgc).of_le hp).cov
          have hpp := ((hdr.tr (hPk (T_d.lftArg αs' (T_d.lifetimes[i]).name)) (hkill _) hgp).of_le
            (Variance.reverse_le_reverse hp)).contra
          have hcomp := ExtSubtype.trans_plain (hPk _) (ExtSubtype.trans_plain (hPk _) hcc hsub) hpp
          refine .mutBorrow rfl (hP.notForbidden _)
            (hcomp.mono hD (Ctx.Le.kill_le (hdr.lftAt hΓ hi (Variance.le_trans hp hq)))
              (hPk _) (hPk _) (hdr.ok.wfInst hgc.wf)) ?_
          exact (((ihfc hP hΓ hgc).1 hp rfl).change_alpha_inside).mu_plain hP _
        case refine_2 =>
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
          injection he with hβ hep hec
          rw [LftVar.monadLift_inj] at hβ
          subst hβ hep hec
          have hcc := ((hdr.tr (hPk (T_d.lftArg αs (T_d.lifetimes[i]).name))
            (hkill _) hgc).of_le hp).contra
          have hpp := ((hdr.tr (hPk (T_d.lftArg αs (T_d.lifetimes[i]).name)) (hkill _) hgp).of_le
            (Variance.reverse_le_reverse hp)).cov
          have hcomp := ExtSubtype.trans_plain (hPk _) (ExtSubtype.trans_plain (hPk _) hcc hsub) hpp
          refine .mutBorrow rfl (hP.notForbidden _)
            (hcomp.mono hD (Ctx.Le.kill_le (hdr.lftAt hΓ hi (Variance.le_trans hp hq)))
              (hPk _) (hPk _) (hdr.ok.wfInst' hgc.wf)) ?_
          exact (((ihfc hP hΓ hgc).2 hp rfl).change_alpha_inside).mu_plain hP _
    | var a => exact hdr.varForget hP hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩
  case resBorrow =>
    intro Γe μ Α ins v α β τp τf hv hcurrent ih hP hΓ p f hf
    have d : ExtForgettable D Δ Γe μ Α ins v := .resBorrow hv hcurrent
    subst hv
    cases f with
    | resBorrow γ gp δ gf =>
        obtain ⟨c, rfl⟩ := LftVar.exists_monadLift_of_closed
          (Value.WellFormed.resBorrow_iff.mp hf.wf).2.2.2.1
        obtain ⟨d, rfl⟩ := LftVar.exists_monadLift_of_closed
          (Value.WellFormed.resBorrow_iff.mp hf.wf).2.2.2.2
        have hmb := hf.resBorrow_component
        refine ⟨fun hp he => ?_, fun hp he => ?_⟩
        case refine_1 =>
          simp only [Value.substDecl, TypeDecl.substLftVar_bind] at he ⊢
          injection he with hα₁ _ hβ₁ _
          rw [LftVar.monadLift_inj] at hα₁ hβ₁
          subst_vars
          apply ExtForgettable.resBorrow rfl
          simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
            (ih hP hΓ hmb).1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
        case refine_2 =>
          simp only [Value.substDecl, TypeDecl.substLftVar_bind] at he ⊢
          injection he with hα₁ _ hβ₁ _
          rw [LftVar.monadLift_inj] at hα₁ hβ₁
          subst_vars
          apply ExtForgettable.resBorrow rfl
          simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
            (ih hP hΓ hmb).2 hp (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
    | var a => exact hdr.varForget hP hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩
  case resLoan =>
    intro Γe μ Α ins v α β τp τc τf hv hcurrent hfuture ihc ihf hP hΓ p f hf
    have d : ExtForgettable D Δ Γe μ Α ins v := .resLoan hv hcurrent hfuture
    subst hv
    cases f with
    | resLoan γ gp gc δ gf =>
        obtain ⟨i, hi, rfl, hq, hmb, hml⟩ := hf.resLoan_components
        obtain ⟨d, rfl⟩ := LftVar.exists_monadLift_of_closed
          (Value.WellFormed.resLoan_iff.mp hf.wf).2.2.2.2.2.2
        refine ⟨fun hp he => ?_, fun hp he => ?_⟩
        case refine_1 =>
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
          injection he with hα₁ _ _ hβ₁ _
          rw [LftVar.monadLift_inj] at hα₁ hβ₁
          subst_vars
          refine .resLoan rfl ?_ ?_
          case refine_1 =>
            simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
              (ihc hP hΓ hmb).1 hp
                (by simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some])
          case refine_2 =>
            simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
              (ihf hP hΓ hml).1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
        case refine_2 =>
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] at he ⊢
          injection he with hα₁ _ _ hβ₁ _
          rw [LftVar.monadLift_inj] at hα₁ hβ₁
          subst_vars
          refine .resLoan rfl ?_ ?_
          case refine_1 =>
            simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
              (ihc hP hΓ hmb).2 hp
                (by simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some])
          case refine_2 =>
            simpa only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some] using
              (ihf hP hΓ hml).2 hp (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
    | var a => exact hdr.varForget hP hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩
  case adt =>
    intro Γe μ Α ins v U U_d bs σs hv hd hlenα hlenτ hnfα hnfτ hent hfg ih hP hΓ p f hf
    have d : ExtForgettable D Δ Γe μ Α ins v := .adt hv hd hlenα hlenτ hnfα hnfτ hent hfg
    subst hv
    cases f with
    | adt U' cs gs =>
        obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
          (Value.WellFormed.adt_iff.mp hf.wf).2.2
        refine ⟨fun hp he => ?_, fun hp he => ?_⟩
        case refine_1 =>
          simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
          injection he with hU hb hg
          rw [LftVar.map_ofOpt_inj] at hb
          subst hU hb hg
          obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hd
          refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
            (by simpa only [List.length_map] using hlenτ) (fun _ _ => hP.notForbidden _)
            (fun _ _ => hP.noForbidden _) ?_ ?_
          case refine_1 =>
            refine ExtAdtLftForgettable.ofComp hd (by simp only [List.length_map]) ?_ hent
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            obtain ⟨l, hl, hcli, hle⟩ := hcl i (by simpa using hi)
            have hcli' : cs[i] = some (T_d.lifetimes[l]).name :=
              LftVar.ofOpt_inj.mp (by
                simpa only [List.getElem_map, LftVar.monadLift_eq_ofOpt] using hcli)
            rw [hcli', Option.bind_some, Option.bind_some]
            exact hdr.lftAt hΓ hl (Variance.le_trans (Variance.le_compose hp) hle)
          case refine_2 =>
            intro j hj hvj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact (ih j (by simp only [List.length_map]; omega) hvj hP.sealed hΓ
              (hgl j hj)).1
              (le_compose_of_ne_contra
                (hD.forget_var_ne_contravariant hd (by omega) hvj) hp)
              (by simp only [List.getElem_map])
        case refine_2 =>
          simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
          injection he with hU hb hg
          rw [LftVar.map_ofOpt_inj] at hb
          subst hU hb hg
          obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hd
          refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
            (by simpa only [List.length_map] using hlenτ) (fun _ _ => hP.notForbidden _)
            (fun _ _ => hP.noForbidden _) ?_ ?_
          case refine_1 =>
            refine ExtAdtLftForgettable.ofComp hd (by simp only [List.length_map]) ?_ hent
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
          case refine_2 =>
            intro j hj hvj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact (ih j (by simp only [List.length_map]; omega) hvj hP.sealed hΓ
              (hgl j hj)).2
              (le_compose_of_ne_contra
                (hD.forget_var_ne_contravariant hd (by omega) hvj) hp)
              (by simp only [List.getElem_map])
    | var a => exact hdr.varForget hP hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩
  case cons =>
    intro Γe μ Α ins v U U_d m σs us Γs hv hd hlenτ hn hlenυ hsplit hlenΓ hfg ih hP hΓ p f hf
    have d : ExtForgettable D Δ Γe μ Α ins v := .cons hv hd hlenτ hn hlenυ hsplit hlenΓ hfg
    subst hv
    cases f with
    | cons U' m' gs ws =>
        obtain ⟨_, hfw⟩ := hf.cons_inv
        refine ⟨fun hp he => ?_, fun hp he => ?_⟩
        case refine_1 =>
          simp only [Value.substDecl] at he ⊢
          injection he with hU hm hg hw
          subst hU hm hg hw
          simp only [List.length_map] at hlenτ hlenυ hlenΓ
          refine .cons rfl hd (by simp only [List.length_map]; exact hlenτ) hn
            (by simp only [List.length_map]; exact hlenυ) hsplit
            (by simp only [List.length_map]; exact hlenΓ) ?_
          intro k hk
          simp only [List.length_map] at hk
          simp only [List.getElem_map]
          exact (ih k (by simp only [List.length_map]; omega) (hP.split hsplit k (by omega))
            (by rw [hsplit.ctx_eq k (by omega)]; exact hΓ) (hfw k hk)).1 hp
            (by simp only [List.getElem_map])
        case refine_2 =>
          simp only [Value.substDecl] at he ⊢
          injection he with hU hm hg hw
          subst hU hm hg hw
          simp only [List.length_map] at hlenτ hlenυ hlenΓ
          refine .cons rfl hd (by simp only [List.length_map]; exact hlenτ) hn
            (by simp only [List.length_map]; exact hlenυ) hsplit
            (by simp only [List.length_map]; exact hlenΓ) ?_
          intro k hk
          simp only [List.length_map] at hk
          simp only [List.getElem_map]
          exact (ih k (by simp only [List.length_map]; omega) (hP.split hsplit k (by omega))
            (by rw [hsplit.ctx_eq k (by omega)]; exact hΓ) (hfw k hk)).2 hp
            (by simp only [List.getElem_map])
    | var a => exact hdr.varForget hP hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩
  case consExists =>
    intro Γe Γe' μ Α ins v U U_d m σs us γs Γs hv hd hlenτ hn hlenυ hlenγ hsub hnodup hΓe'
      hsplit hlenΓ hfg ih hP hΓ p f hf
    have d : ExtForgettable D Δ Γe μ Α ins v :=
      .consExists hv hd hlenτ hn hlenυ hlenγ hsub hnodup hΓe' hsplit hlenΓ hfg
    have hP' : Γe'.Plain := by
      subst hΓe'
      exact ⟨by simp [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists, hP.1],
        by simp [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists, hP.2]⟩
    have hΓ' : Ctx.Le Γ Γe'.ctx := by
      subst hΓe'
      exact hΓ.trans (Ctx.Le.self_extend_nil _ _)
    subst hv
    cases f with
    | cons U' m' gs ws =>
        obtain ⟨_, hfw⟩ := hf.cons_inv
        refine ⟨fun hp he => ?_, fun hp he => ?_⟩
        case refine_1 =>
          simp only [Value.substDecl] at he ⊢
          injection he with hU hm hg hw
          subst hU hm hg hw
          simp only [List.length_map] at hlenτ hlenυ hlenΓ
          refine .consExists rfl hd (by simp only [List.length_map]; exact hlenτ) hn
            (by simp only [List.length_map]; exact hlenυ) hlenγ hsub hnodup hΓe' hsplit
            (by simp only [List.length_map]; exact hlenΓ) ?_
          intro k hk
          simp only [List.length_map] at hk
          simp only [List.getElem_map]
          exact (ih k (by simp only [List.length_map]; omega) (hP'.split hsplit k (by omega))
            (by rw [hsplit.ctx_eq k (by omega)]; exact hΓ') (hfw k hk)).1 hp
            (by simp only [List.getElem_map])
        case refine_2 =>
          simp only [Value.substDecl] at he ⊢
          injection he with hU hm hg hw
          subst hU hm hg hw
          simp only [List.length_map] at hlenτ hlenυ hlenΓ
          refine .consExists rfl hd (by simp only [List.length_map]; exact hlenτ) hn
            (by simp only [List.length_map]; exact hlenυ) hlenγ hsub hnodup hΓe' hsplit
            (by simp only [List.length_map]; exact hlenΓ) ?_
          intro k hk
          simp only [List.length_map] at hk
          simp only [List.getElem_map]
          exact (ih k (by simp only [List.length_map]; omega) (hP'.split hsplit k (by omega))
            (by rw [hsplit.ctx_eq k (by omega)]; exact hΓ') (hfw k hk)).2 hp
            (by simp only [List.getElem_map])
    | var a => exact hdr.varForget hP hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩
  case struct =>
    intro Γe μ Α ins v U U_d bs σs tf Γs hv hd hlenα hlenτ hone hex hnfα hnfτ htf hsplit hlenΓ
      hfg ih hP hΓ p f hf
    have d : ExtForgettable D Δ Γe μ Α ins v :=
      .struct hv hd hlenα hlenτ hone hex hnfα hnfτ htf hsplit hlenΓ hfg
    subst hv
    cases f with
    | adt U' cs gs =>
        obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
          (Value.WellFormed.adt_iff.mp hf.wf).2.2
        refine ⟨fun hp he => ?_, fun hp he => ?_⟩
        case refine_1 =>
          simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
          injection he with hU hb hg
          rw [LftVar.map_ofOpt_inj] at hb
          subst hU hb hg
          have hgl := Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
          rw [(TypeDecl.fieldTypes_substDecl_nil hD (n := 0) hd hgl).symm] at htf
          have htfl := congrArg List.length htf
          simp only [List.length_map] at htfl
          refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
            (by simpa only [List.length_map] using hlenτ) hone hex
            (fun _ _ => hP.notForbidden _) (fun _ _ => hP.noForbidden _)
            (TypeDecl.fieldTypes_substDecl_nil hD (n := 0) hd hgl).symm hsplit hlenΓ ?_
          intro k hk hk'
          simp only [List.length_map] at hk'
          simp only [List.getElem_map]
          exact (ih k hk (by omega) (hP.split hsplit k hk)
            (by rw [hsplit.ctx_eq k hk]; exact hΓ) (WfDeclTy.fieldType hD hd hf hex hk')).1 hp
            (by simp only [← htf, List.getElem_map])
        case refine_2 =>
          simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
          injection he with hU hb hg
          rw [LftVar.map_ofOpt_inj] at hb
          subst hU hb hg
          have hgl := Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
          rw [(TypeDecl.fieldTypes_substDecl_nil hD (n := 0) hd hgl).symm] at htf
          have htfl := congrArg List.length htf
          simp only [List.length_map] at htfl
          refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
            (by simpa only [List.length_map] using hlenτ) hone hex
            (fun _ _ => hP.notForbidden _) (fun _ _ => hP.noForbidden _)
            (TypeDecl.fieldTypes_substDecl_nil hD (n := 0) hd hgl).symm hsplit hlenΓ ?_
          intro k hk hk'
          simp only [List.length_map] at hk'
          simp only [List.getElem_map]
          exact (ih k hk (by omega) (hP.split hsplit k hk)
            (by rw [hsplit.ctx_eq k hk]; exact hΓ) (WfDeclTy.fieldType hD hd hf hex hk')).2 hp
            (by simp only [← htf, List.getElem_map])
    | var a => exact hdr.varForget hP hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩
  case symbolic =>
    intro Γe μ Α ins v s l hv hP hΓ p f hf
    have d : ExtForgettable D Δ Γe μ Α ins v := .symbolic hv
    subst hv
    cases f with
    | symbolic s' l' =>
        exact ⟨fun _ _ => by simp only [Value.substDecl]; exact .symbolic rfl,
          fun _ _ => by simp only [Value.substDecl]; exact .symbolic rfl⟩
    | var a => exact hdr.varForget hP hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩
  case ifThenElse =>
    intro Γe μ Α ins v τ₀ τ₁ s hv h₀ h₁ _ _ hP hΓ p f hf
    have d : ExtForgettable D Δ Γe μ Α ins v := .ifThenElse hv h₀ h₁
    subst hv
    cases f with
    | ifThenElse s' f₀ f₁ => exact hf.variance.not_ifThenElse.elim
    | var a => exact hdr.varForget hP hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩

/-! ### Assembling a header -/

/-- **Assembling a header from ExtSubtype-Adt's premises** in `ext(Γ)`: the counterpart of
    `SubstHdrT.ofPositional`. The forgettability transports come from the induction
    hypotheses at the type-argument premises. -/
theorem ExtSubstHdrF.ofPositional {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlen : T_d.typeVars.length = τs.length) (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      ExtSubtypeV D Δ (.ext Γ) (T_d.extAdtMode j .regular) (T_d.tyVarVariance j)
        τs[j] τs'[j])
    (hforget : ∀ j (hj : j < τs.length), Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γe : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {ins : Bool},
        Γe.Plain → Ctx.Le Γ Γe.ctx →
        ExtForgettable D Δ Γe μ Α ins (τs'[j]'(by omega)) → ExtForgettable D Δ Γe μ Α ins τs[j])
    (hforgetRev : ∀ j (hj : j < τs.length), Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γe : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {ins : Bool},
        Γe.Plain → Ctx.Le Γ Γe.ctx →
        ExtForgettable D Δ Γe μ Α ins τs[j] → ExtForgettable D Δ Γe μ Α ins (τs'[j]'(by omega)))
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ) :
    ExtSubstHdrF D Δ Γ T_d αs αs' τs τs' := by
  obtain ⟨hndl, hndt⟩ := hD.lookup_nodup hd
  have hshape : τs.map Value.shape = τs'.map Value.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact (hτ j (by simpa using hj)).toShape
  have hin : ∀ j (hj : j < T_d.typeVars.length) (hlt : j < τs.length),
      tyDT T_d τs j hj = τs[j] ∧ tyDT T_d τs' j hj = τs'[j]'(by omega) := by
    intro j hj hlt
    constructor
    case left =>
      simp only [tyDT, TypeDecl.tyArg_getElem hndt hj, List.getElem?_eq_getElem hlt,
        Option.getD_some]
    case right =>
      simp only [tyDT, TypeDecl.tyArg_getElem hndt hj,
        List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some]
  have hvar : ∀ j (hj : j < T_d.typeVars.length),
      (T_d.typeVars[j]).variance = T_d.tyVarVariance j :=
    fun j hj => (TypeDecl.tyVarVariance_getElem hj).symm
  refine ⟨⟨⟨hD, hlen, hlen.trans hlenτ, fun v hv => (hargs v hv).toL,
      fun v hv => (hargs' v hv).toL, hshape, fun v hv => (hargs v hv).toLayout.closed _,
      fun v hv => (hargs' v hv).toLayout.closed _⟩, hargs, hargs', hndt⟩,
    TypeDecl.lftArg_bridge hndl hlenα hα, TypeDecl.tyArg_extBridgeR hndt hlenτ hτ, ?_, ?_⟩
  case refine_1 =>
    intro j hj hp Γe μ Α ins hP hΓ h
    rw [(hin j hj (by omega)).1]
    rw [(hin j hj (by omega)).2] at h
    exact hforget j (by omega) ((hvar j hj) ▸ hp) hP hΓ h
  case refine_2 =>
    intro j hj hp Γe μ Α ins hP hΓ h
    rw [(hin j hj (by omega)).2]
    rw [(hin j hj (by omega)).1] at h
    exact hforgetRev j (by omega) ((hvar j hj) ▸ hp) hP hΓ h

/-- The header of a lifetime-only comparison: with the same type arguments on both sides
    every type-argument transport is the identity. -/
theorem ExtSubstHdrF.ofLft {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
    {αs αs' : List (Option Lifetime)} {τs : List Value}
    (hlen : T_d.typeVars.length = τs.length) (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    (hlft : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) :
    ExtSubstHdrF D Δ Γ T_d αs αs' τs τs :=
  ⟨⟨⟨hD, hlen, hlen, fun v hv => (hargs v hv).toL, fun v hv => (hargs v hv).toL, rfl,
      fun v hv => (hargs v hv).toLayout.closed _, fun v hv => (hargs v hv).toLayout.closed _⟩,
    hargs, hargs, (hD.lookup_nodup hd).2⟩, hlft, fun _ _ _ _ => ExtSubtypeV.refl_ext _,
    fun _ _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ _ _ h => h⟩

/-! ### Forgettability of the field types of a forgettable ADT -/

/-- The declared forgettability of a field type of a constructor without existential
    lifetime, instantiated at arguments which satisfy the declared lifetime constraints and
    whose selected type arguments are extended forgettable, is extended forgettability: the
    `ExtForgettable` counterpart of `Forgettable.substDeclCS_empty` read at
    `TypeDecl.WfForgettable`. -/
theorem ExtForgettable.ofDeclField {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
    {αs : List (Option Lifetime)} {τs : List Value}
    (hlen : τs.length = T_d.typeVars.length) (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    (hcons : ∀ c ∈ T_d.lifetimeConstraints,
      LftLe Γ (T_d.lftArg αs c.shorter) (T_d.lftArg αs c.longer))
    (hvars : ∀ j (hj : j < τs.length),
      T_d.forget[j]? = some true → ExtForgettable D Δ (.ext Γ) none ∅ false τs[j])
    {n : Nat} (hn : n < T_d.constructors.length) (hex : T_d.ctorExists n = [])
    {f : Value} (hf : f ∈ (T_d.ctor n).fields) :
    ExtForgettable D Δ (.ext Γ) none ∅ false (f.substDecl T_d (αs.map LftVar.ofOpt) τs) := by
  have hcon := (hD.1 T T_d hd).1
  have hdecl : Forgettable D T_d.tyVarCtx (T_d.lftCtx hcon) ∅ false f := by
    rw [← TypeDecl.ctorLftCtx_of_ctorExists_nil hcon hex]
    exact (hD.1 T T_d hd).2.2.2.2.2.1.1 n hn f hf
  have hfw : f.WellFormed D T_d.tyVarCtx := by
    have hctor : T_d.ctor n ∈ T_d.constructors := by
      simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
      exact List.getElem_mem hn
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    exact hD.wellFormedCtors hd _ hctor i hi
  have h := Forgettable.extSubstDecl (Δ := Δ) hD hdecl T_d αs τs Γ
    ⟨LftSubstOk.of_entailed hcons, ?_, le_of_eq hlen.symm, hargs,
      fun a ha => Or.inl (by simpa [TypeDecl.tyVarCtx] using ha)⟩ hfw.toLayout none
  case refine_1 =>
    intro a hb Γ' hle
    simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at hb
    rcases hb with ⟨i, hi, _, _, _, heq⟩ | ⟨i, hi, hvi, heq⟩
    case inl => exact absurd heq (by simp)
    case inr =>
      injection heq with hname hcap
      subst hname
      have hiρ : i < τs.length := by omega
      rw [TypeDecl.tyArg_getElem (hD.1 T T_d hd).1.2.2.2.2.2.2.1 hi,
        List.getElem?_eq_getElem hiρ, Option.getD_some]
      exact (hvars i hiρ hvi).mono hD hle ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        (hargs _ (List.getElem_mem hiρ))
  rwa [Finset.image_empty] at h

/-- **Every instantiated field type of a forgettable ADT is extended forgettable**, at a
    constructor without existential lifetime: the counterpart of
    `TypeDecl.fieldTypes_forgettableLC`. -/
theorem TypeDecl.fieldTypes_extForgettable {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs γs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    (hlft : ExtAdtLftForgettable D (.ext Γ) T αs)
    (hvars : ∀ j (hj : j < τs.length),
      T_d.forget[j]? = some true → ExtForgettable D Δ (.ext Γ) none ∅ false τs[j])
    (n : Nat) (hex : T_d.ctorExists n = []) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs γs) :
    ExtForgettable D Δ (.ext Γ) none ∅ false τ := by
  rw [TypeDecl.fieldTypes_of_ctorExists_nil hex] at hτ
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  have hn : n < T_d.constructors.length := by
    by_contra hn
    simp only [TypeDecl.ctor, List.getElem?_eq_none (Nat.le_of_not_lt hn),
      Option.getD_none] at hf
    simp at hf
  obtain ⟨T_dl, hdl, αs', hlenα, hcompα, _, hcons⟩ := hlft
  rw [hdl.unique hd] at hcompα hcons
  exact (ExtForgettable.substDeclTrans hD
    (ExtSubstHdrF.ofLft (Γ := Γ) (αs := αs) (αs' := αs') hD hd hlen.symm hargs
      (TypeDecl.lftArg_bridge (hD.lookup_nodup hd).1 hlenα hcompα))
    (ExtForgettable.ofDeclField hD hd hlen hargs hcons hvars hn hex hf) ⟨rfl, rfl⟩
    (Ctx.Le.refl Γ) (hD.ctor_wfDeclTy hd n hex hf)).1 Variance.le_refl rfl

private theorem TypeDecl.lftArg_eq_none_of_not_bound' {L : Type} {T_d : TypeDecl}
    {αs : List (Option L)} {x : Lifetime} (hx : x ∉ T_d.boundLifetimes) :
    T_d.lftArg αs x = none := by
  cases hfind : T_d.lifetimes.findIdx? (fun b => b.name = x) with
  | none => simp [TypeDecl.lftArg, hfind]
  | some i =>
      exfalso
      obtain ⟨hilt, hname, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
      refine hx ?_
      simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
      exact ⟨T_d.lifetimes[i], List.getElem_mem hilt, by simpa using hname⟩

/-- The binders of a constructor read a lifetime bound by the declaration at the declaration's
    own (padded) arguments. -/
theorem TypeDecl.lftArg_ctorBinders_of_bound {T_d : TypeDecl} {n : Nat}
    {αs γs : List (Option Lifetime)} {a : Lifetime} (ha : a ∈ T_d.boundLifetimes) :
    (T_d.ctorBinders n).lftArg (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs) a =
      T_d.lftArg αs a := by
  simp only [TypeDecl.lftArg, TypeDecl.ctorBinders, List.findIdx?_append]
  cases hidx : T_d.lifetimes.findIdx? (fun b => b.name = a) with
  | some i =>
      have hi : i < T_d.lifetimes.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hidx).1
      simp only [Option.some_or, List.getElem?_append_left
        (show i < (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none)).length by simpa),
        List.getElem?_mapIdx, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  | none =>
      exfalso
      simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      rw [List.findIdx?_eq_none_iff] at hidx
      simpa using hidx _ (List.getElem_mem hi)

/-- The lifetime context of a constructor (`TypeDecl.ctorLftCtx`) is simulated by any context
    entailing the declared lifetime constraints at the arguments, whatever the instantiation
    `γ⃗` of the existential lifetimes. -/
theorem LftSubstOk.ctorLftCtx {T_d : TypeDecl} {n : Nat} {hcon : T_d.Consistent} {Γ : LftCtx}
    {αs γs : List (Option Lifetime)}
    (hlft : ∀ c ∈ T_d.lifetimeConstraints,
      LftLe Γ (T_d.lftArg αs c.shorter) (T_d.lftArg αs c.longer)) :
    LftSubstOk (T_d.ctorBinders n) (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs)
      (T_d.ctorLftCtx n hcon) Γ := by
  have hdead : ∀ {α : Option Lifetime}, LftDead (T_d.ctorLftCtx n hcon) α →
      LftDead Γ (α.bind ((T_d.ctorBinders n).lftArg
        (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs))) := by
    intro α hd
    cases hd with
    | @mem x hnot =>
        have hx : x ∉ (T_d.ctorBinders n).boundLifetimes := by
          rw [TypeDecl.boundLifetimes_ctorBinders]
          exact hnot
        simp only [Option.bind_some, TypeDecl.lftArg_eq_none_of_not_bound' hx]
        exact .empty
    | empty => exact .empty
  refine ⟨fun h => ?_, hdead⟩
  induction h with
  | refl heq => exact .refl (by rw [heq])
  | @assum a b hmem =>
      have hc := (LftConstraint.mem_toFinset T_d.boundLifetimes T_d.lifetimeConstraints
        hcon.2.2.1 ⟨a, b⟩).mp hmem
      obtain ⟨ha, hb⟩ := hcon.2.2.1 ⟨a, b⟩ hc
      simp only [Option.bind_some, TypeDecl.lftArg_ctorBinders_of_bound ha,
        TypeDecl.lftArg_ctorBinders_of_bound hb]
      exact hlft ⟨a, b⟩ hc
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hdead hd)

/-- **Every instantiated field type of a forgettable ADT is extended forgettable**, at any
    constructor and any instantiation `γ⃗` of its existential lifetimes: the declared
    forgettability of the field types (`TypeDecl.WfForgettable`, in the context
    `TypeDecl.ctorLftCtx` where the existential lifetimes are live and unconstrained) is
    instantiated at the weakened arguments `α'?⃗` of `ext_adt_lft_forgettable`
    (`Forgettable.extSubstDecl`), then carried back to `α?⃗` along the declared variance
    (`ExtForgettable.substDeclTrans`). The general form of
    `TypeDecl.fieldTypes_extForgettable`: what a folded ADT forgotten by
    ExtForgettable-Adt hands down to its fields. -/
theorem TypeDecl.fieldTypes_extForgettable_exists {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs γs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    (hlft : ExtAdtLftForgettable D (.ext Γ) T αs)
    (hvars : ∀ j (hj : j < τs.length),
      T_d.forget[j]? = some true → ExtForgettable D Δ (.ext Γ) none ∅ false τs[j])
    (n : Nat) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs γs) :
    ExtForgettable D Δ (.ext Γ) none ∅ false τ := by
  unfold TypeDecl.fieldTypes at hτ
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  have hn : n < T_d.constructors.length := by
    by_contra hn
    simp only [TypeDecl.ctor, List.getElem?_eq_none (Nat.le_of_not_lt hn),
      Option.getD_none] at hf
    simp at hf
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hcon := (hD.1 T T_d hd).1
  obtain ⟨hndl, hndt⟩ := hD.lookup_nodup hd
  obtain ⟨T_dl, hdl, αs', hlenα, hcompα, _, hcons⟩ := hlft
  rw [hdl.unique hd] at hcompα hcons
  -- the binders of the constructor and their two instantiations
  set A := T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs with hA
  set A' := T_d.lifetimes.mapIdx (fun i _ => (αs'[i]?).getD none) ++ γs with hA'
  have hnd : ((T_d.ctorBinders n).lifetimes.map LftBinder.name).Nodup := by
    simp only [TypeDecl.ctorBinders, List.map_append, List.map_map]
    refine List.nodup_append.mpr ⟨hndl, ?_, ?_⟩
    · simpa [Function.comp_def, TypeDecl.ctorExists] using (hcon.2.2.2.1 _ hctor).1
    · intro a ha b hb hab
      subst hab
      simp only [List.mem_map, Function.comp_apply] at hb
      obtain ⟨b, hb, rfl⟩ := hb
      exact (hcon.2.2.2.1 _ hctor).2 _ hb (by simpa [TypeDecl.boundLifetimes] using ha)
  have hpad : ∀ (ls : List (Option Lifetime)) i, i < T_d.lifetimes.length →
      ((T_d.lifetimes.mapIdx (fun i _ => (ls[i]?).getD none) ++ γs)[i]?).getD none =
        (ls[i]?).getD none := by
    intro ls i hi
    rw [List.getElem?_append_left (by simpa using hi)]
    simp [List.getElem?_mapIdx, List.getElem?_eq_getElem hi]
  have hcomp : ∀ i (hi : i < A.length),
      LftComp Γ ((T_d.ctorBinders n).lftVariance i) A[i] (A'[i]'(by simpa [hA, hA'] using hi)) := by
    intro i hi
    have hi' : i < A'.length := by simpa [hA, hA'] using hi
    by_cases hiL : i < T_d.lifetimes.length
    case pos =>
      have h1 := hpad αs i hiL
      have h2 := hpad αs' i hiL
      rw [← hA, List.getElem?_eq_getElem hi, Option.getD_some] at h1
      rw [← hA', List.getElem?_eq_getElem hi', Option.getD_some] at h2
      rw [h1, h2]
      have hv : (T_d.ctorBinders n).lftVariance i = T_d.lftVariance i := by
        simp only [TypeDecl.lftVariance, TypeDecl.ctorBinders, List.getElem?_append_left hiL]
      rw [hv]
      by_cases hlt : i < αs.length
      case pos =>
        rw [List.getElem?_eq_getElem hlt,
          List.getElem?_eq_getElem (show i < αs'.length by omega)]
        exact hcompα i hlt
      case neg =>
        rw [List.getElem?_eq_none (by omega),
          List.getElem?_eq_none (show αs'.length ≤ i by omega)]
        exact LftComp.refl_self
    case neg =>
      simp only [hA, hA']
      rw [List.getElem_append_right (by simpa using hiL),
        List.getElem_append_right (by simpa using hiL)]
      simp only [List.length_mapIdx]
      exact LftComp.refl_self
  have hhdr : ExtSubstHdrF D Δ Γ (T_d.ctorBinders n) A A' τs τs :=
    ⟨⟨⟨hD, hlen.symm, hlen.symm, fun v hv => (hargs v hv).toL, fun v hv => (hargs v hv).toL, rfl,
        fun v hv => (hargs v hv).toLayout.closed _, fun v hv => (hargs v hv).toLayout.closed _⟩,
      hargs, hargs, hndt⟩,
      TypeDecl.lftArg_bridge hnd (by simp [hA, hA']) hcomp,
      fun _ _ _ _ => ExtSubtypeV.refl_ext _, fun _ _ _ _ _ _ _ _ _ h => h,
      fun _ _ _ _ _ _ _ _ _ h => h⟩
  have hfw : f.WellFormed D T_d.tyVarCtx := hD.ctor_wellFormed hd n hf
  have hwdecl : WfDeclTy D .covariant (T_d.ctorBinders n) f := by
    refine ⟨WfVariance.extendLfts (γs := T_d.ctorExists n) _ _ (Nat.lt_succ_self _)
        (hD.ctor_wfVariance hd n hf), hfw, hD.ctor_noEmptyLifetime hd n hf, ?_,
      hD.ctor_fnVars hd n hf⟩
    intro a ha
    rw [TypeDecl.boundLifetimes_ctorBinders]
    simpa [TypeDecl.ctorExists] using (hcon.1 _ hctor f hf).1 ha
  -- the declared forgettability, instantiated at the weakened arguments
  have hdecl : Forgettable D T_d.tyVarCtx (T_d.ctorLftCtx n hcon) ∅ false f :=
    (hD.1 T T_d hd).2.2.2.2.2.1.1 n hn f hf
  have h := Forgettable.extSubstDecl (Δ := Δ) hD hdecl (T_d.ctorBinders n) A' τs Γ
    ⟨LftSubstOk.ctorLftCtx hcons, ?_, le_of_eq hlen.symm, hargs,
      fun a ha => Or.inl (show a ∈ T_d.boundTypeVars by simpa [TypeDecl.tyVarCtx] using ha)⟩
    hfw.toLayout none
  case refine_1 =>
    intro a hb Γ' hle
    simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at hb
    rcases hb with ⟨i, hi, _, _, _, heq⟩ | ⟨i, hi, hvi, heq⟩
    case inl => exact absurd heq (by simp)
    case inr =>
      injection heq with hname hcap
      subst hname
      have hiρ : i < τs.length := by omega
      rw [show (T_d.ctorBinders n).tyArg τs (T_d.typeVars[i]).name = T_d.tyArg τs
          (T_d.typeVars[i]).name from rfl, TypeDecl.tyArg_getElem hndt hi,
        List.getElem?_eq_getElem hiρ, Option.getD_some]
      exact (hvars i hiρ hvi).mono hD hle ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        (hargs _ (List.getElem_mem hiρ))
  rw [Finset.image_empty] at h
  exact (ExtForgettable.substDeclTrans hD hhdr h ⟨rfl, rfl⟩ (Ctx.Le.refl Γ) hwdecl).1
    Variance.le_refl rfl

/-! ### Backward forgettability -/

/-- The backward-forgettability package carried at a variance-indexed premise: the two
    one-sided transports, each guarded by its polarity (the counterpart of
    `SubtypeV.ForgetComp`). Proof-only. -/
def ExtSubtypeV.ForgetComp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (q : Variance)
    (a b : Value) : Prop :=
  (Variance.covariant ≤ q → ∀ {Γe : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {ins : Bool},
      Γe.Plain → Ctx.Le Γ Γe.ctx →
      ExtForgettable D Δ Γe μ Α ins b → ExtForgettable D Δ Γe μ Α ins a) ∧
  (Variance.contravariant ≤ q → ∀ {Γe : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet}
      {ins : Bool}, Γe.Plain → Ctx.Le Γ Γe.ctx →
      ExtForgettable D Δ Γe μ Α ins a → ExtForgettable D Δ Γe μ Α ins b)

namespace ExtSubtypeMode

/-- The modes `regular` and `fnptr` are their own strict modes. -/
theorem strict_of_regFn {m : ExtSubtypeMode} (hm : m = .regular ∨ m = .fnptr) :
    m.strict = m := by
  rcases hm with h | h
  case inl => subst h; rfl
  case inr => subst h; rfl

theorem strict_regFn {m : ExtSubtypeMode} (hm : m = .regular ∨ m = .fnptr) :
    m.strict = .regular ∨ m.strict = .fnptr := by
  rw [strict_of_regFn hm]
  exact hm

theorem extAdtMode_regFn {m : ExtSubtypeMode} (hm : m = .regular ∨ m = .fnptr)
    (T_d : TypeDecl) (j : Nat) :
    T_d.extAdtMode j m = .regular ∨ T_d.extAdtMode j m = .fnptr := by
  unfold TypeDecl.extAdtMode
  by_cases hc : T_d.callable[j]? = some true
  case pos =>
    rw [if_pos hc]
    exact Or.inr rfl
  case neg =>
    rw [if_neg hc]
    exact hm

theorem not_shared_of_regFn {m : ExtSubtypeMode} (hm : m = .regular ∨ m = .fnptr)
    (hsh : m.IsShared) : False := by
  rcases hsh with h | ⟨ρ, h⟩
  case inl =>
    rcases hm with hm | hm
    case inl => rw [hm] at h; cases h
    case inr => rw [hm] at h; cases h
  case inr =>
    rcases hm with hm | hm
    case inl => rw [hm] at h; cases h
    case inr => rw [hm] at h; cases h

theorem ne_sharedExists_of_regFn {m : ExtSubtypeMode} (hm : m = .regular ∨ m = .fnptr)
    {ρ : Option Lifetime} (h : m = .sharedExists ρ) : False :=
  not_shared_of_regFn hm (Or.inr ⟨ρ, h⟩)

end ExtSubtypeMode

/-- A derivation in the `regular` or the `fnptr` mode of a context which neither binds nor
    consumes a lifetime is one in the `regular` mode. -/
theorem ExtSubtype.toRegular_plain {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {a b : Value} (hm : m = .regular ∨ m = .fnptr) (hP : Γ.Plain)
    (h : ExtSubtype D Δ Γ Α m a b) : ExtSubtype D Δ Γ Α .regular a b := by
  rcases hm with hm | hm
  case inl =>
    subst hm
    exact h
  case inr =>
    subst hm
    rw [hP.eq_ext] at h ⊢
    exact h.fnptr_toRegular_ext

/-- An ExtSubtype-Adt argument premise at `adt_mode(T_d, j, m)`, for `m` the `regular` or
    the `fnptr` mode, read at `adt_mode(T_d, j, regular)`. -/
theorem ExtSubtypeV.extAdtMode_toRegular {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : ExtSubtypeMode} (hm : m = .regular ∨ m = .fnptr) {T_d : TypeDecl} {j : Nat}
    {p : Variance} {τ τ' : Value} (h : ExtSubtypeV D Δ (.ext Γ) (T_d.extAdtMode j m) p τ τ') :
    ExtSubtypeV D Δ (.ext Γ) (T_d.extAdtMode j .regular) p τ τ' := by
  rcases hm with hm | hm
  case inl =>
    subst hm
    exact h
  case inr =>
    subst hm
    unfold TypeDecl.extAdtMode at h ⊢
    by_cases hc : T_d.callable[j]? = some true
    case pos =>
      rw [if_pos hc] at h ⊢
      exact h
    case neg =>
      rw [if_neg hc] at h ⊢
      exact h.map (fun hab => hab.fnptr_toRegular_ext)

/-- Weakening in `Α` for extended forgettability. -/
theorem ExtForgettable.mono_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α Α' : LftSet} {inside : Bool} {v : Value}
    (h : ExtForgettable D Δ Γ μ Α inside v) (hsub : Α ⊆ Α') :
    ExtForgettable D Δ Γ μ Α' inside v :=
  h.change_alpha (fun _ hβ => Or.inr (Or.inr (Or.inl (hsub hβ))))

/-- An extended forgettability derivation outside an indirection, carried to a weaker
    context, any innermost forgotten borrow, any `inside` flag and a retargeted enclosing
    set, between contexts which neither bind nor consume a lifetime. -/
theorem ExtForgettable.lift_plain {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ Γe : ExtLftCtx} {μ₀ μ : Option Lifetime} {Α Α' : LftSet} {ins : Bool} {τ : Value}
    (hP : Γ.Plain) (hPe : Γe.Plain) (hΓ : Ctx.Le Γ.ctx Γe.ctx) (hw : τ.WellFormed D Δ)
    (h : ExtForgettable D Δ Γ μ₀ Α false τ)
    (hΑ : ∀ β ∈ Α, ins = true ∨ LftDead Γe.ctx β ∨ ∃ γ ∈ Α', LftLe Γe.ctx β γ) :
    ExtForgettable D Δ Γe μ Α' ins τ := by
  have h₁ := (h.mono hD hΓ hP hPe hw).mu_plain hPe μ
  cases ins
  case false => exact h₁.change_alpha_of_notForbidden hΑ (fun _ _ => hPe.notForbidden _)
  case true => exact h₁.inside_true.change_alpha_inside

/-- The enclosing shared loans of a filtered set are dead once the borrow is killed. -/
theorem ExtSubtype.kill_filterLe_plain {D : DeclCtx} {Δ : TyVarCtx} {Γe : ExtLftCtx}
    (hPe : Γe.Plain) {Γ₀ : LftCtx} {α : Option Lifetime} {Α : LftSet} {m : ExtSubtypeMode}
    {a b : Value} (hle : ∀ {β}, LftLe Γ₀ β α → LftLe Γe.ctx β α)
    (h : ExtSubtype D Δ (Γe.kill α) (LftSet.filterLe Γ₀ α Α) m a b) :
    ExtSubtype D Δ (Γe.kill α) ∅ m a b := by
  have hPk := hPe.kill α
  rw [hPk.eq_ext] at h ⊢
  exact h.retarget_alpha_ext (fun _ hβ => Or.inl (LftDead.of_le_kill
    ((hle (LftSet.le_of_mem_filterLe hβ)).kill_mono α)))

/-- The subtyping premise of ExtForgettable-MutableBorrow, carried backwards along an
    ExtSubtype-MutableBorrow step (as in `forgettable_backward_closedRec`): the current
    values are compared in the killed context, then composed with the target's premise and
    the promises' comparison. -/
theorem ExtSubtype.killCompose {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γe Γ₁ Γ₂ : ExtLftCtx} (hPe : Γe.Plain) {α β : Option Lifetime} {Α : LftSet}
    {τ_p τ'_p τ_c τ'_c : Value}
    (hc : ExtSubtype D Δ Γ₁ (LftSet.filterLe Γ₁.ctx α Α) .regular τ_c τ'_c) (hP₁ : Γ₁.Plain)
    (hΓ₁ : Ctx.Le Γ₁.ctx Γe.ctx)
    (hp : ExtSubtype D Δ Γ₂ ∅ .regular τ'_p τ_p) (hP₂ : Γ₂.Plain) (hΓ₂ : Ctx.Le Γ₂.ctx Γe.ctx)
    (hge : LftLe Γe.ctx β α) (hpc : ExtSubtype D Δ (Γe.kill β) ∅ .regular τ'_c τ'_p)
    (hwc : τ_c.WellFormed D Δ) (hwc' : τ'_c.WellFormed D Δ) (hwp' : τ'_p.WellFormed D Δ) :
    ExtSubtype D Δ (Γe.kill α) ∅ .regular τ_c τ_p := by
  have hPk := hPe.kill α
  have h₁ : ExtSubtype D Δ (Γe.kill α) ∅ .regular τ_c τ'_c :=
    ExtSubtype.kill_filterLe_plain hPe (fun h => hΓ₁.lftLe h)
      (hc.mono hD (hΓ₁.trans (Ctx.Le.kill_self _ α)) hP₁ hPk hwc)
  have h₂ := hpc.mono hD (Ctx.Le.kill_le hge) (hPe.kill β) hPk hwc'
  have h₃ := hp.mono hD (hΓ₂.trans (Ctx.Le.kill_self _ α)) hP₂ hPk hwp'
  exact ExtSubtype.trans_plain hPk (ExtSubtype.trans_plain hPk h₁ h₂) h₃

/-- Inversion of extended forgettability at a constructor value, in a context which neither
    binds nor consumes a lifetime: ExtForgettable-Cons-Exists binds nothing there, and every
    field is forgettable in the context itself. -/
theorem ExtForgettable.cons_inv_plain {D : DeclCtx} {Δ : TyVarCtx} {Γe : ExtLftCtx}
    {μ : Option Lifetime} {Α : LftSet} {ins : Bool} {T : String} {n : Nat}
    {τs υs : List Value} (hPe : Γe.Plain)
    (h : ExtForgettable D Δ Γe μ Α ins (.cons T n τs υs)) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ T_d.typeVars.length = τs.length ∧
      n < T_d.constructors.length ∧ υs.length = (T_d.ctor n).fields.length ∧
      ∀ k (hk : k < υs.length), ExtForgettable D Δ Γe μ Α ins υs[k] := by
  cases h with
  | cons hv hd hlenτ hn hlenυ hsplit hlenΓ hfg =>
      injection hv with hT hn' hτ hυ
      subst hT hn' hτ hυ
      refine ⟨_, hd, hlenτ, hn, hlenυ, fun k hk => ?_⟩
      have h₁ := hfg k hk
      rwa [hPe.split_eq hsplit k (by omega)] at h₁
  | consExists hv hd hlenτ hn hlenυ hlenγ hsub hnodup hΓ' hsplit hlenΓ hfg =>
      injection hv with hT hn' hτ hυ
      subst hT hn' hτ hυ
      rw [hPe.1] at hsub
      have hγs := List.eq_nil_iff_forall_not_mem.mpr
        (fun γ hγ => Finset.notMem_empty γ (hsub (List.mem_toFinset.mpr hγ)))
      subst hγs hΓ'
      refine ⟨_, hd, hlenτ, hn, hlenυ, fun k hk => ?_⟩
      have h₁ := hfg k hk
      rwa [((hPe.extendC_withExists _ _).split hsplit k (by omega)).eq_of_ctx hPe
        ((hsplit.ctx_eq k (by omega)).trans (ExtLftCtx.ctx_extendC_leEach_nil _ _ _))] at h₁
  | _ => simp only [reduceCtorEq] at *

set_option maxHeartbeats 1000000 in
/-- **Backward forgettability along extended subtyping**, in contexts which neither bind nor
    consume a lifetime, for the `regular` and `fnptr` modes: the counterpart of
    `forgettable_backward_closedRec`. The motive is generalized over a weakening `Γe` of the
    context and over the enclosing set `Α'` of the target (each lifetime of the subtyping
    index `Α` being inside, dead or below a lifetime of `Α'`). -/
theorem ExtSubtype.forgetBackward {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {a b : Value}
    (h : ExtSubtype D Δ Γ Α m a b) :
    (m = .regular ∨ m = .fnptr) → Γ.Plain → a.WellFormed D Δ → b.WellFormed D Δ →
    ∀ {Γe : ExtLftCtx} {μ : Option Lifetime} {Α' : LftSet} {ins : Bool},
      Γe.Plain → Ctx.Le Γ.ctx Γe.ctx →
      (∀ β ∈ Α, ins = true ∨ LftDead Γe.ctx β ∨ ∃ γ ∈ Α', LftLe Γe.ctx β γ) →
      ExtForgettable D Δ Γe μ Α' ins b → ExtForgettable D Δ Γe μ Α' ins a := by
  apply ExtSubtype.recAll
    (motive_1 := fun Γ Α m a b _ =>
      (m = .regular ∨ m = .fnptr) → Γ.Plain → a.WellFormed D Δ → b.WellFormed D Δ →
      ∀ {Γe : ExtLftCtx} {μ : Option Lifetime} {Α' : LftSet} {ins : Bool},
        Γe.Plain → Ctx.Le Γ.ctx Γe.ctx →
        (∀ β ∈ Α, ins = true ∨ LftDead Γe.ctx β ∨ ∃ γ ∈ Α', LftLe Γe.ctx β γ) →
        ExtForgettable D Δ Γe μ Α' ins b → ExtForgettable D Δ Γe μ Α' ins a)
    (motive_2 := fun Γ m p a b _ =>
      (m = .regular ∨ m = .fnptr) → Γ.Plain → a.WellFormed D Δ → b.WellFormed D Δ →
      ExtSubtypeV.ForgetComp D Δ Γ.ctx p a b)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ Γe μ Α' ins _ _ _ hb
    rw [he₀]
    rw [he₁] at hb
    exact hb
  case literalValue =>
    intro _ _ _ _ _ _ he₀ _
    intros
    rw [he₀]
    exact .lit rfl
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ h₀ _ ih₀ ih₁ hm hP hwa hwb Γe μ Α' ins hPe hΓ hΑ hb
    have hw₁ := h₀.wf_fwd hD hwa
    exact ih₀ hm hP.sealed hwa hw₁ hPe hΓ hΑ (ih₁ hm hP.sealed hw₁ hwb hPe hΓ hΑ hb)
  case mutBorrow =>
    intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hge _ hp hc _ ihc hm hP hwa hwb Γe μ Α' ins
      hPe hΓ hΑ hb
    subst he₀ he₁
    have hm' := ExtSubtypeMode.strict_regFn hm
    rw [Value.WellFormed.mutBorrow_iff] at hwa hwb
    cases hb with
    | mutBorrow hv _ hpc hcur =>
        injection hv
        subst_free
        refine .mutBorrow rfl (hPe.notForbidden _) ?_ ?_
        case refine_1 =>
          exact ExtSubtype.killCompose hD hPe (hc.toRegular_plain hm' hP) hP hΓ
            (hp.toRegular_plain hm' hP.sealed) hP.sealed hΓ (hΓ.lftLe hge) hpc hwa.2.2.1
            hwb.2.2.1 hwb.2.1
        case refine_2 =>
          exact (ihc hm' hP hwa.2.2.1 hwb.2.2.1 hPe hΓ (fun _ _ => Or.inl rfl)
            hcur.change_alpha_inside).mu_plain hPe _
    | _ => simp only [reduceCtorEq] at *
  case shrBorrow =>
    intro _ _ _ _ _ _ _ _ _ he₀ _ _ _ _ _ _ _ _ _ _ _ _ _ hPe _ _ _
    rw [he₀]
    exact .shrBorrow rfl (hPe.noForbidden _)
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle _ _ ih hm hP hwa hwb Γe μ Α' ins hPe hΓ hΑ hb
    subst he₀ he₁
    have hm' := ExtSubtypeMode.strict_regFn hm
    rw [Value.WellFormed.mutLoan_iff] at hwa hwb
    cases hb with
    | mutLoan hv _ hforget hallow =>
        injection hv
        subst_free
        exact .mutLoan rfl (hPe.notForbidden _)
          (ih hm' hP.sealed hwa.1 hwb.1 hPe.sealed hΓ hΑ hforget)
          (hallow.imp_right fun hd => LftDead.leDead hd (hΓ.lftLe hle))
    | _ => simp only [reduceCtorEq] at *
  case resBorrow =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ _ hge _ hp hf ihp _ hm hP hwa hwb
      Γe μ Α' ins hPe hΓ hΑ hb
    subst he₀ he₁
    have hm' := ExtSubtypeMode.strict_regFn hm
    rw [Value.WellFormed.resBorrow_iff] at hwa hwb
    cases hb with
    | resBorrow hv hcur =>
        injection hv
        subst_free
        apply ExtForgettable.resBorrow rfl
        cases hcur with
        | mutBorrow hv' _ hpc hfg =>
            injection hv'
            subst_free
            refine .mutBorrow rfl (hPe.notForbidden _) ?_ ?_
            case refine_1 =>
              exact ExtSubtype.killCompose hD hPe (hp.toRegular_plain hm' hP.sealed) hP.sealed
                hΓ (hf.toRegular_plain hm' hP.sealed) hP.sealed hΓ (hΓ.lftLe hge) hpc hwa.2.1
                hwb.2.1 hwb.2.2.1
            case refine_2 =>
              exact (ihp hm' hP.sealed hwa.2.1 hwb.2.1 hPe hΓ (fun _ _ => Or.inl rfl)
                hfg.change_alpha_inside).mu_plain hPe _
        | _ => simp only [reduceCtorEq] at *
    | _ => simp only [reduceCtorEq] at *
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb
    subst he₀ he₁
    exact .resBorrow rfl hb
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ _ _ _ _ hb
    subst he₀ he₁
    cases hb with
    | resBorrow hv hcur =>
        injection hv
        subst_free
        exact hcur
    | _ => simp only [reduceCtorEq] at *
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hge hle _ hp hc hf _ ihc ihf hm
      hP hwa hwb Γe μ Α' ins hPe hΓ hΑ hb
    subst he₀ he₁
    have hm' := ExtSubtypeMode.strict_regFn hm
    rw [Value.WellFormed.resLoan_iff] at hwa hwb
    cases hb with
    | resLoan hv hcur hfut =>
        injection hv
        subst_free
        refine .resLoan rfl ?_ ?_
        case refine_1 =>
          cases hcur with
          | mutBorrow hv' _ hpc hfg =>
              injection hv'
              subst_free
              exact .mutBorrow rfl (hPe.notForbidden _)
                (ExtSubtype.killCompose hD hPe (hc.toRegular_plain hm' hP) hP hΓ
                  (hp.toRegular_plain hm' hP.sealed) hP.sealed hΓ (hΓ.lftLe hge) hpc
                  hwa.2.2.2.1 hwb.2.2.2.1 hwb.2.2.1)
                ((ihc hm' hP hwa.2.2.2.1 hwb.2.2.2.1 hPe hΓ (fun _ _ => Or.inl rfl)
                  hfg.change_alpha_inside).mu_plain hPe _)
          | _ => simp only [reduceCtorEq] at *
        case refine_2 =>
          cases hfut with
          | mutLoan hv' _ hfg hallow =>
              injection hv'
              subst_free
              exact .mutLoan rfl (hPe.notForbidden _)
                (ihf hm' hP.sealed hwa.2.2.2.2.1 hwb.2.2.2.2.1 hPe.sealed hΓ hΑ hfg)
                (hallow.imp_right fun hd => LftDead.leDead hd (hΓ.lftLe hle))
          | _ => simp only [reduceCtorEq] at *
    | _ => simp only [reduceCtorEq] at *
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ _ hle _ _ hguard _ _ ihf hm hP hwa hwb
      Γe μ Α' ins hPe hΓ hΑ hb
    subst he₀ he₁
    have hm' := ExtSubtypeMode.strict_regFn hm
    rw [Value.WellFormed.resLoan_iff] at hwa
    rw [Value.WellFormed.mutLoan_iff] at hwb
    refine .resLoan rfl ?_ ?_
    case refine_1 =>
      exact ExtForgettable.lift_plain hD hP hPe hΓ
        (Value.WellFormed.mutBorrow_iff.mpr ⟨hwa.1, hwa.2.2.1, hwa.2.2.2.1, hwa.2.2.2.2.2.1⟩)
        hguard (fun _ h => absurd h (Finset.notMem_empty _))
    case refine_2 =>
      cases hb with
      | mutLoan hv _ hfg hallow =>
          injection hv
          subst_free
          exact .mutLoan rfl (hPe.notForbidden _)
            (ihf hm' hP.sealed hwa.2.2.2.2.1 hwb.1 hPe.sealed hΓ hΑ hfg)
            (hallow.imp_right fun hd => LftDead.leDead hd (hΓ.lftLe hle))
      | _ => simp only [reduceCtorEq] at *
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb
    subst he₀ he₁
    cases hb with
    | resLoan hv _ hfut =>
        injection hv
        subst_free
        exact hfut
    | _ => simp only [reduceCtorEq] at *
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle _ _ ih hm hP hwa hwb Γe μ Α' ins hPe hΓ hΑ hb
    subst he₀ he₁
    rw [Value.WellFormed.shrLoan_iff] at hwa hwb
    cases hb with
    | shrLoan hv _ hforget hallow =>
        injection hv with hβ hτ
        rw [LftVar.monadLift_inj] at hβ
        subst hβ hτ
        rw [hPe.restrict_eq] at hforget
        have hA : ∀ γ ∈ insert β Α, ins = true ∨ LftDead Γe.ctx γ ∨
            ∃ γ' ∈ insert β Α', LftLe Γe.ctx γ γ' := by
          intro γ hγ
          rcases Finset.mem_insert.mp hγ with h | h
          case inl =>
            subst h
            exact Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, LftLe.refl rfl⟩)
          case inr => exact LftSet.allowed_insert (hΑ γ h)
        have h₁ := ih hm (hP.restrict α) hwa.1 hwb.1 hPe hΓ hA hforget
        refine .shrLoan rfl (hPe.notForbidden _) ?_ ?_
        case refine_1 =>
          rw [hPe.restrict_eq]
          exact h₁.change_alpha_insert
            (hallow.imp_right (Or.imp_right fun ⟨γ, hγ, hnfγ, hle'⟩ =>
              ⟨γ, Finset.mem_insert_of_mem hγ, hnfγ, hle'⟩)) (Finset.subset_insert _ _)
        case refine_2 =>
          exact hallow.imp_right fun hj => hj.imp (fun hd => LftDead.leDead hd (hΓ.lftLe hle))
            (fun ⟨γ, hγ, hnfγ, hγle⟩ => ⟨γ, hγ, hnfγ, LftLe.trans (hΓ.lftLe hle) hγle⟩)
    | _ => simp only [reduceCtorEq] at *
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ hmem hle _ _ ih hm hP hwa hwb Γe μ Α' ins hPe hΓ hΑ hb
    subst he₀ he₁
    rw [Value.WellFormed.shrLoan_iff] at hwa
    have h₁ := ih hm (hP.restrict α) hwa.1 hwb hPe hΓ hΑ hb
    refine .shrLoan rfl (hPe.notForbidden _) ?_ ?_
    case refine_1 =>
      rw [hPe.restrict_eq]
      exact h₁.mono_alpha (Finset.subset_insert _ _)
    case refine_2 =>
      exact (hΑ β hmem).imp_right fun hj =>
        hj.imp (fun hd => LftDead.leDead hd (hΓ.lftLe hle))
          (fun ⟨γ, hγ, hγle⟩ => ⟨γ, hγ, hPe.notForbidden _, LftLe.trans (hΓ.lftLe hle) hγle⟩)
  case box =>
    intro Γ Α m v₀ v₁ τ τ' he₀ he₁ _ ih hm hP hwa hwb Γe μ Α' ins hPe hΓ _ hb
    subst he₀ he₁
    rw [Value.WellFormed.box_iff] at hwa hwb
    cases hb with
    | box hv hfg =>
        injection hv
        subst_free
        exact .box rfl (ih hm hP hwa hwb hPe hΓ (fun _ _ => Or.inl rfl) hfg)
    | _ => simp only [reduceCtorEq] at *
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ _ hforg _ _ _ _ hP hwa _ Γe μ Α' ins hPe hΓ hΑ _
    subst he₀
    exact ExtForgettable.lift_plain hD hP hPe hΓ hwa hforg hΑ
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hdead _ ih hm hP hwa hwb Γe μ Α' ins hPe hΓ hΑ hb
    subst he₀ he₁
    have hm' := ExtSubtypeMode.strict_regFn hm
    rw [Value.WellFormed.mutLoan_iff] at hwa
    exact .mutLoan rfl (hPe.notForbidden _)
      (ih hm' hP hwa.1 hwb hPe.sealed hΓ hΑ (by rw [hPe.seal_eq]; exact hb))
      (loanAllowed_of_dead ins (hΓ.lftDead hdead))
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hdead _ ih hm hP hwa hwb Γe μ Α' ins hPe hΓ hΑ hb
    subst he₀ he₁
    rw [Value.WellFormed.shrLoan_iff] at hwa
    have h₁ := ih hm (hP.restrict α) hwa.1 hwb hPe hΓ hΑ hb
    refine .shrLoan rfl (hPe.notForbidden _) ?_
      ((loanAllowed_of_dead ins (hΓ.lftDead hdead)).imp_right Or.inl)
    rw [hPe.restrict_eq]
    exact h₁.mono_alpha (Finset.subset_insert _ _)
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ hforg ih _ hm hP hwa hwb Γe μ Α' ins hPe hΓ hΑ hb
    subst he₀ he₁
    have hm' := ExtSubtypeMode.strict_regFn hm
    rw [Value.WellFormed.mutLoan_iff] at hwb
    cases hb with
    | mutLoan hv _ hforget hallow =>
        injection hv with hα hτ
        rw [LftVar.monadLift_inj] at hα
        subst hα hτ
        rcases hallow with hins | hdead
        case inl =>
          subst hins
          exact ((hforg.mono hD hΓ hP hPe hwa).mu_plain hPe _).change_alpha_inside
        case inr =>
          have h₁ := ih hm' (hP.sealed.kill α) hwa hwb.1 hPe.sealed
            ((hΓ.kill α).trans (Ctx.Le.kill_dead hdead)) hΑ hforget
          rwa [hPe.seal_eq] at h₁
    | _ => simp only [reduceCtorEq] at *
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hm hP hwa hwb Γe μ Α' ins hPe hΓ hΑ hb
    subst he₀ he₁
    have hm' := ExtSubtypeMode.strict_regFn hm
    rw [Value.WellFormed.mutLoan_iff] at hwb
    cases hb with
    | mutLoan hv _ hforget _ =>
        injection hv
        subst_free
        have h₁ := ih hm' hP.sealed hwa hwb.1 hPe.sealed hΓ hΑ hforget
        rwa [hPe.seal_eq] at h₁
    | _ => simp only [reduceCtorEq] at *
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hm hP hwa hwb Γe μ Α' ins hPe hΓ hΑ hb
    subst he₀ he₁
    rw [Value.WellFormed.shrLoan_iff] at hwb
    cases hb with
    | shrLoan hv _ hforget hallow =>
        injection hv with hβ hτ
        rw [LftVar.monadLift_inj] at hβ
        subst hβ hτ
        rw [hPe.restrict_eq] at hforget
        have hA : ∀ γ ∈ insert α Α, ins = true ∨ LftDead Γe.ctx γ ∨
            ∃ γ' ∈ insert α Α', LftLe Γe.ctx γ γ' := by
          intro γ hγ
          rcases Finset.mem_insert.mp hγ with h | h
          case inl =>
            subst h
            exact Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, LftLe.refl rfl⟩)
          case inr => exact LftSet.allowed_insert (hΑ γ h)
        exact (ih hm (hP.restrict α) hwa hwb.1 hPe hΓ hA hforget).change_alpha_insert hallow
          (Finset.Subset.refl _)
    | _ => simp only [reduceCtorEq] at *
  case tuple =>
    intro Γ Α m v₀ v₁ τs τs' Γs he₀ he₁ _ hsplit _ _ ih hm hP hwa hwb Γe μ Α' ins hPe hΓ hΑ hb
    subst he₀ he₁
    rw [Value.WellFormed.tuple_iff] at hwa hwb
    cases hb with
    | tuple hv hsplit' hlenΓ' hfg =>
        injection hv
        subst_free
        refine .tuple rfl (ExtLftCtx.split_replicate hPe.1 τs.length)
          (List.length_replicate ..) (fun i hi => ?_)
        rw [List.getElem_replicate]
        have h₁ := hfg i (by omega)
        rw [hPe.split_eq hsplit' i (by omega)] at h₁
        exact ih i hi hm (hP.split hsplit i (by omega)) (hwa _ (List.getElem_mem _))
          (hwb _ (List.getElem_mem _)) hPe (by rw [hsplit.ctx_eq i (by omega)]; exact hΓ) hΑ h₁
    | _ => simp only [reduceCtorEq] at *
  case cons =>
    intro Γ Α m v₀ v₁ T n τs τs' υs υs' Γs he₀ he₁ hlenτ _ hlenυ hsplit _ _ ih hm hP hwa hwb
      Γe μ Α' ins hPe hΓ hΑ hb
    subst he₀ he₁
    rw [Value.WellFormed.cons_iff] at hwa hwb
    obtain ⟨T_d, hd, hlenτd, hn, hlenυd, hfields⟩ := ExtForgettable.cons_inv_plain hPe hb
    refine .cons rfl hd (by omega) hn (by omega) (ExtLftCtx.split_replicate hPe.1 υs.length)
      (List.length_replicate ..) (fun k hk => ?_)
    rw [List.getElem_replicate]
    exact ih k hk hm (hP.split hsplit k (by omega)) (hwa.2.2 _ (List.getElem_mem _))
      (hwb.2.2 _ (List.getElem_mem _)) hPe (by rw [hsplit.ctx_eq k (by omega)]; exact hΓ) hΑ
      (hfields k (by omega))
  case consAdt =>
    intro Γ Α m v₀ v₁ T T_d n αs' τs τs' υs τf γs Γs he₀ he₁ hd _ hlenτ _ hn hlenγ hsub _ _ _ hf
      hlenυ hsplit _ _ ih hm hP hwa hwb Γe μ Α' ins hPe hΓ hΑ hb
    subst he₀ he₁ hf
    rw [hP.1] at hsub
    have hγs := List.eq_nil_iff_forall_not_mem.mpr
      (fun γ hγ => Finset.notMem_empty γ (hsub (List.mem_toFinset.mpr hγ)))
    subst hγs
    have hex : T_d.ctorExists n = [] := List.eq_nil_of_length_eq_zero (by simpa using hlenγ.symm)
    have hτfw := TypeDecl.fieldTypes_wellFormed (n := n) (γs := ([] : List Lifetime).map some)
      hD hd hwb
    obtain ⟨_, ⟨T_dw, hdw, hlenτw, _⟩, hwυ⟩ := Value.WellFormed.cons_iff.mp hwa
    rw [hdw.unique hd] at hlenτw
    obtain ⟨⟨T_dw', hdw', _, hlenτw'⟩, hwτs', _⟩ := Value.WellFormed.adt_iff.mp hwb
    rw [hdw'.unique hd] at hlenτw'
    have hff : ∀ k (hk : k < (T_d.fieldTypes n αs' τs' (([] : List Lifetime).map some)).length),
        ExtForgettable D Δ Γe μ Α' ins
          (T_d.fieldTypes n αs' τs' (([] : List Lifetime).map some))[k] := by
      cases hb with
      | adt hv hdb _ _ _ _ hent hfg =>
          injection hv with hT hα hτ
          rw [LftVar.map_ofOpt_inj] at hα
          subst hT hα hτ
          have hTd := hd.unique hdb
          subst hTd
          intro k hk
          rw [hPe.eq_ext] at hent hfg ⊢
          refine ExtForgettable.lift_plain hD ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (Ctx.Le.refl _) (hτfw k hk)
            (μ₀ := none) (Α := ∅) ?_ (fun _ h => absurd h (Finset.notMem_empty _))
          exact TypeDecl.fieldTypes_extForgettable hD hd hlenτw'.symm hwτs' hent
            (fun j hj hvj => hfg j hj hvj) n hex (List.getElem_mem hk)
      | struct hv hdb _ _ hone _ _ _ htf hsplit' hlenΓ' hfg =>
          injection hv with hT hα hτ
          rw [LftVar.map_ofOpt_inj] at hα
          subst hT hα hτ
          have hTd := hd.unique hdb
          subst hTd htf
          have hn0 : n = 0 := by omega
          subst hn0
          intro k hk
          have h₁ := hfg k (by
            simp only [TypeDecl.fieldTypes, List.length_map] at hk
            omega) hk
          rwa [hPe.split_eq hsplit' k (by
            simp only [TypeDecl.fieldTypes, List.length_map] at hk
            omega)] at h₁
      | _ => simp only [reduceCtorEq] at *
    have hlenf : (T_d.fieldTypes n αs' τs' (([] : List Lifetime).map some)).length =
        (T_d.ctor n).fields.length := by
      simp only [TypeDecl.fieldTypes, List.length_map]
    refine .cons rfl hd hlenτw hn hlenυ (ExtLftCtx.split_replicate hPe.1 υs.length)
      (List.length_replicate ..) (fun k hk => ?_)
    rw [List.getElem_replicate]
    have hk' : k < (T_d.fieldTypes n αs' τs' (([] : List Lifetime).map some)).length := by
      omega
    exact ih k hk hk' hm ((hP.withExists_diff _).split hsplit k (by omega))
      (hwυ _ (List.getElem_mem _)) (hτfw k hk') hPe
      (by rw [hsplit.ctx_eq k (by omega)]; exact hΓ) hΑ (hff k hk')
  case adtStruct =>
    intro Γ Α m v₀ v₁ T T_d αs τs τs' υs τf γs Γs he₀ he₁ hd hlenα hctor _ _ hlenγ hsub _ _ _ hf
      _ hsplit _ _ ih hm hP hwa hwb Γe μ Α' ins hPe hΓ hΑ hb
    subst he₀ he₁ hf
    rw [hP.1] at hsub
    have hγs := List.eq_nil_iff_forall_not_mem.mpr
      (fun γ hγ => Finset.notMem_empty γ (hsub (List.mem_toFinset.mpr hγ)))
    subst hγs
    have hex : T_d.ctorExists 0 = [] := List.eq_nil_of_length_eq_zero (by simpa using hlenγ.symm)
    have hτfw := TypeDecl.fieldTypes_wellFormed (n := 0) (γs := ([] : List Lifetime).map some)
      hD hd hwa
    obtain ⟨⟨T_dw, hdw, _, hlenτw⟩, _, _⟩ := Value.WellFormed.adt_iff.mp hwa
    rw [hdw.unique hd] at hlenτw
    rw [Value.WellFormed.cons_iff] at hwb
    obtain ⟨_, _, _, _, _, hfields⟩ := ExtForgettable.cons_inv_plain hPe hb
    refine .struct rfl hd hlenα.symm hlenτw hctor hex (fun _ _ => hPe.notForbidden _)
      (fun _ _ => hPe.noForbidden _) rfl
      (ExtLftCtx.split_replicate hPe.1 (T_d.ctor 0).fields.length) (List.length_replicate ..)
      (fun k hk hk' => ?_)
    rw [List.getElem_replicate]
    simp only [List.length_replicate] at hk
    exact ih k (by omega) hk' hm ((hP.withExists_diff _).split hsplit k (by omega))
      (hτfw k hk') (hwb.2.2 _ (List.getElem_mem _)) hPe
      (by rw [hsplit.ctx_eq k (by omega)]; exact hΓ) hΑ (hfields k (by omega))
  case adt =>
    intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hlenτ hcomp _ _ h ih hm hP hwa hwb
      Γe μ Α' ins hPe hΓ hΑ hb
    subst he₀ he₁
    have hm' := ExtSubtypeMode.strict_regFn hm
    obtain ⟨⟨T_dw, hdw, hlenαd, hlenτd⟩, hwτs, _⟩ := Value.WellFormed.adt_iff.mp hwa
    rw [hdw.unique hd] at hlenαd hlenτd
    obtain ⟨_, hwτs', _⟩ := Value.WellFormed.adt_iff.mp hwb
    have hIH : ∀ j (hj : j < τs.length), ExtSubtypeV.ForgetComp D Δ Γ.ctx (T_d.tyVarVariance j)
        τs[j] (τs'[j]'(by omega)) := fun j hj =>
      ih j hj (ExtSubtypeMode.extAdtMode_regFn hm' T_d j) hP.sealed
        (hwτs _ (List.getElem_mem hj)) (hwτs' _ (List.getElem_mem _))
    cases hb with
    | adt hv hdb _ _ _ _ hent hfg =>
        injection hv with hT hα2 hτ2
        rw [LftVar.map_ofOpt_inj] at hα2
        subst hT hα2 hτ2
        have hTd := hd.unique hdb
        subst hTd
        refine .adt rfl hd (by simpa using hlenαd) hlenτd (fun _ _ => hPe.notForbidden _)
          (fun _ _ => hPe.noForbidden _)
          (ExtAdtLftForgettable.ofComp hd hlenα (fun i hi => (hcomp i hi).mono hΓ) hent) ?_
        intro j hj hvj
        have hcov : Variance.covariant ≤ T_d.tyVarVariance j := by
          have hne := hD.forget_var_ne_contravariant hd (by omega) hvj
          cases hv : T_d.tyVarVariance j with
          | covariant => exact Variance.le_refl
          | contravariant => exact absurd hv hne
          | invariant => exact Variance.le_invariant
        exact (hIH j hj).1 hcov hPe.sealed hΓ (hfg j (by omega) hvj)
    | struct hv hdb _ _ hone hex _ _ htf hsplit hlenΓ hfg =>
        injection hv with hT hα2 hτ2
        rw [LftVar.map_ofOpt_inj] at hα2
        subst hT hα2 hτ2
        have hTd := hd.unique hdb
        subst hTd htf
        have hτ' : ∀ j (hj : j < τs.length), ExtSubtypeV D Δ (.ext Γ.ctx)
            (T_d.extAdtMode j .regular) (T_d.tyVarVariance j) τs[j] τs'[j] := fun j hj => by
          have h₀ := h j hj
          rw [hP.sealed.eq_ext] at h₀
          exact ExtSubtypeV.extAdtMode_toRegular hm' h₀
        have hdr : ExtSubstHdrF D Δ Γ.ctx T_d αs αs' τs τs' :=
          ExtSubstHdrF.ofPositional hD hd hlenα hcomp hlenτd hlenτ hτ'
            (fun j hj hp _ _ _ _ hPe' hΓ' hf => (hIH j hj).1 hp hPe' hΓ' hf)
            (fun j hj hp _ _ _ _ hPe' hΓ' hf => (hIH j hj).2 hp hPe' hΓ' hf) hwτs hwτs'
        refine .struct rfl hd (by simpa using hlenαd) hlenτd hone hex
          (fun _ _ => hPe.notForbidden _) (fun _ _ => hPe.noForbidden _) rfl
          (ExtLftCtx.split_replicate hPe.1 (T_d.ctor 0).fields.length)
          (List.length_replicate ..) ?_
        intro k hk hk'
        rw [List.getElem_replicate]
        simp only [List.length_replicate] at hk
        have hf : WfDeclTy D .covariant T_d (T_d.ctor 0).fields[k] :=
          hD.ctor_wfDeclTy hd 0 hex (List.getElem_mem hk)
        have hd' := hfg k (by omega) (by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
        rw [hPe.split_eq hsplit k (by omega)] at hd'
        simp only [TypeDecl.fieldTypes_of_ctorExists_nil hex] at hd' ⊢
        simp only [List.getElem_map] at hd' ⊢
        exact (ExtForgettable.substDeclTrans hD hdr hd' hPe hΓ hf).1 Variance.le_refl rfl
    | _ => simp only [reduceCtorEq] at *
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hPe _ _ _
    unfold Value.replaceDead at hv₀
    obtain ⟨_, _, _, hfn⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
    rw [hfn]
    exact .fnPtr rfl (hPe.noForbidden _)
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ _
    intros
    rw [he₀]
    exact .symbolic rfl
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ _
    intros
    rw [he₀]
    exact .symbolic rfl
  case ifThenElse =>
    intro Γ Α m v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ _ _ ih₀ ih₁ hm hP hwa hwb Γe μ Α' ins hPe hΓ hΑ hb
    subst he₀ he₁
    rw [Value.WellFormed.ifThenElse_iff] at hwa hwb
    cases hb with
    | ifThenElse hv hb₀ hb₁ =>
        injection hv
        subst_free
        exact .ifThenElse rfl (ih₀ hm hP hwa.2.1 hwb.2.1 hPe hΓ hΑ hb₀)
          (ih₁ hm hP hwa.2.2 hwb.2.2 hPe hΓ hΑ hb₁)
    | _ => simp only [reduceCtorEq] at *
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ _ _ hsh _ _ hm
    exact absurd hsh (fun h => ExtSubtypeMode.not_shared_of_regFn hm h)
  case sharedBot =>
    intro _ _ _ _ _ _ _ _ _ hsh _ hm
    exact absurd hsh (fun h => ExtSubtypeMode.not_shared_of_regFn hm h)
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ _ _ hsh _ _ _ hm
    exact absurd hsh (fun h => ExtSubtypeMode.not_shared_of_regFn hm h)
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ _ _ _ _ hm
    exact absurd hsh (fun h => ExtSubtypeMode.not_shared_of_regFn hm h)
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ hm
    exact absurd hsh (fun h => ExtSubtypeMode.not_shared_of_regFn hm h)
  case mutBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ hm
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn hm hmρ).elim
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ hm
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn hm hmρ).elim
  case sharedResLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ hm
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn hm hmρ).elim
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ hm
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn hm hmρ).elim
  case sharedAdtStructView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ hm
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn hm hmρ).elim
  case sharedConsAdtView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn hm hmρ).elim
  case covariant =>
    intro _ _ _ _ _ ih hm hP hwa hwb
    exact ⟨fun _ => fun hPe hΓ hf => ih hm hP hwa hwb hPe hΓ
        (fun _ h => absurd h (Finset.notMem_empty _)) hf,
      fun hp => absurd hp Variance.contravariant_not_le_covariant⟩
  case contravariant =>
    intro _ _ _ _ _ ih hm hP hwa hwb
    exact ⟨fun hp => absurd hp Variance.covariant_not_le_contravariant,
      fun _ => fun hPe hΓ hf => ih hm hP hwb hwa hPe hΓ
        (fun _ h => absurd h (Finset.notMem_empty _)) hf⟩
  case invariant =>
    intro _ _ _ _ _ _ ih ih' hm hP hwa hwb
    exact ⟨fun _ => fun hPe hΓ hf => ih hm hP hwa hwb hPe hΓ
        (fun _ h => absurd h (Finset.notMem_empty _)) hf,
      fun _ => fun hPe hΓ hf => ih' hm hP hwb hwa hPe hΓ
        (fun _ h => absurd h (Finset.notMem_empty _)) hf⟩
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fLit => intros; trivial
  case fShrBorrow => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fTuple => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fMutBorrow => intros; trivial
  case fResBorrow => intros; trivial
  case fResLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fConsExists => intros; trivial
  case fStruct => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial

/-- **Extended forgettability is closed under extended subtyping on the left**, in `ext(Γ)`:
    the counterpart of `Forgettable.of_subtype`. Every lifetime of the subtyping index `Α'`
    must be inside, dead, or below a lifetime of the forgettability index `Α`. -/
theorem ExtForgettable.of_extSubtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : ExtSubtype D Δ (.ext Γ) Α' .regular a b)
    (hΑ : ∀ β ∈ Α', inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α, LftLe Γ β γ)
    (hb : ExtForgettable D Δ (.ext Γ) none Α inside b) :
    ExtForgettable D Δ (.ext Γ) none Α inside a :=
  h.forgetBackward hD (Or.inl rfl) ⟨rfl, rfl⟩ hwa (h.wf_fwd hD hwa) ⟨rfl, rfl⟩
    (Ctx.Le.refl Γ) hΑ hb

end BorrowCheck.BC

end
