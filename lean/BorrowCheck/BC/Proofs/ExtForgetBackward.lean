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
public import BorrowCheck.BC.Proofs.SubtypeTransport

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

end BorrowCheck.BC

end
