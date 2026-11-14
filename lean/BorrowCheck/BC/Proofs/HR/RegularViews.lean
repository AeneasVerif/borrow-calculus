module

public import BorrowCheck.BC.Proofs.HR.FnptrViewsF
public import BorrowCheck.BC.Proofs.ForgetInversion
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.BC.Proofs.Subtyping

/-!
# Covariant views along regular subtyping (round 34)

The regular-mode counterpart of `subtypeBlock_fnptr_covView` (`BC/Proofs/HR/FnptrViews.lean`):
along `SubtypeM … .regular τ τ'`, a covariant view `g` of `τ` either has a covariant view
`t ≤ g` in `τ'`, or is **lost** below some `g' ≤ g` (`Value.CovLost`) by one of the rules that
drop a view:

* Subtype-Bot and Subtype-MutableLoan-RightForget — the type holding the view is forgettable;
* Subtype-ReservedLoan-Activate — the activated borrow `&α mut (τ_p | τ_c)` (with `α` dead) is
  forgettable;
* Subtype-ReservedLoan-Dead-Right — the future of a mutable loan is replaced by a reserved
  loan's current, related by compatibility only (a dead reservation lifetime).

The rules that only drop a wrapper (the Dead-Left rules, Subtype-SharedLoan-Subsumed) keep
comparing the contents, so the view continues; the activation of a reserved borrow moves its
promise to the current of the activated borrow. Shared mode is reached only below shared
borrows, which have no covariant view; the `fnptr` mode of a call-clause ADT argument is
`SubtypeM.fnptr_covView`. Subtype-Adt instantiates a declared type, whose views are carried by
`Value.CovView.substDeclRes` (a copy of `Value.CovView.substDecl` with lost views; the private
helpers of `FnptrViews.lean` are duplicated with an `R` suffix). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only: **a covariant view lost by regular subtyping** (round 34): below `g' ≤ g`, a
    forgettable type holding the view, or the future of a mutable loan replaced under a dead
    reservation lifetime. -/
def Value.CovLost (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (g : Option Lifetime) : Prop :=
  ∃ g', LftLe Γ g' g ∧
    ((∃ (Α : LftSet) (inside : Bool) (τ : Value), Forgettable D Δ Γ Α inside τ ∧
        Value.CovView D τ g') ∨
      ∃ (α β : Option Lifetime) (τ_f : Value), LftDead Γ α ∧ Value.CovView D (.mutLoan β τ_f) g')

/-- Proof-only: the covariant view `g` has a covariant view `t ≤ g` in `τ'`, or is lost. -/
def Value.CovRes (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ' : Value) (g : Option Lifetime) :
    Prop :=
  (∃ t, Value.CovView D τ' t ∧ LftLe Γ t g) ∨ Value.CovLost D Δ Γ g

theorem Value.CovLost.weaken {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {g₁ g : Option Lifetime}
    (h : Value.CovLost D Δ Γ g₁) (hle : LftLe Γ g₁ g) : Value.CovLost D Δ Γ g := by
  obtain ⟨g', hg', hl⟩ := h
  exact ⟨g', hg'.trans hle, hl⟩

theorem Value.CovRes.weaken {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ' : Value}
    {g₁ g : Option Lifetime} (h : Value.CovRes D Δ Γ τ' g₁) (hle : LftLe Γ g₁ g) :
    Value.CovRes D Δ Γ τ' g := by
  rcases h with ⟨t, ht, hl⟩ | hL
  · exact .inl ⟨t, ht, hl.trans hle⟩
  · exact .inr (hL.weaken hle)

/-- Wrapping the target: a found view stays found under a covariant constructor. -/
theorem Value.CovRes.map {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ' τ'' : Value}
    {g : Option Lifetime} (h : Value.CovRes D Δ Γ τ' g)
    (hw : ∀ {t}, Value.CovView D τ' t → Value.CovView D τ'' t) : Value.CovRes D Δ Γ τ'' g := by
  rcases h with ⟨t, ht, hl⟩ | hL
  · exact .inl ⟨t, hw ht, hl⟩
  · exact .inr hL

/-- An instantiated declared binder, read in the lifted form of a borrow. -/
private theorem substLftVar_nameR' (T_d : TypeDecl) (αs : List (Option Lifetime)) (a : Lifetime) :
    T_d.substLftVar (αs.map LftVar.ofOpt) (some (LftVar.free a)) =
      LftVar.ofOpt (T_d.lftArg αs a) := by
  rw [← LftVar.monadLift_eq_ofOpt]
  exact TypeDecl.substLftVar_bind T_d αs (some a)

/-- `substLftVar_nameR'`, with the binder in the lifted form. -/
private theorem substLftVar_nameMR (T_d : TypeDecl) (αs : List (Option Lifetime)) (a : Lifetime) :
    T_d.substLftVar (αs.map LftVar.ofOpt) ((some a) >>= fun β => pure (LftVar.free β)) =
      LftVar.ofOpt (T_d.lftArg αs a) := by
  rw [TypeDecl.substLftVar_bind, LftVar.monadLift_eq_ofOpt]
  rfl

/-- The type-variable case of `Value.CovView.substDecl` and `Value.CovView.substDecl_forall`. -/
private theorem WfDeclTy.var_tyDR {D : DeclCtx} {p : Variance} {T_d : TypeDecl} {a : String}
    (hv : WfDeclTy D p T_d (.var a)) :
    ∃ i, ∃ hi : i < T_d.typeVars.length, a = (T_d.typeVars[i]).name ∧
      p ≤ (T_d.typeVars[i]).variance ∧
      ∀ (αs : List (Option Lifetime)) (τs : List Value),
        (Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs = tyD T_d τs i hi := by
  cases hv.variance with
  | var hi heq hname hle =>
      cases heq
      subst hname
      exact ⟨_, hi, rfl, hle, fun _ _ => by simp only [Value.substDecl, tyD]⟩
  | lit heq => cases heq
  | tuple heq => cases heq
  | mutBorrow heq => cases heq
  | shrBorrow heq => cases heq
  | mutLoan heq => cases heq
  | resBorrow heq => cases heq
  | resLoan heq => cases heq
  | shrLoan heq => cases heq
  | box heq => cases heq
  | adt heq => cases heq
  | cons heq => cases heq
  | fnPtr heq => cases heq
  | bot heq => cases heq

/-- No declared type is a conditional. -/
private theorem WfDeclTy.not_ifThenElseR {D : DeclCtx} {p : Variance} {T_d : TypeDecl}
    {s : SymbolId} {a b : Value} : ¬ WfDeclTy D p T_d (.ifThenElse s a b) := by
  intro h
  cases h.variance with
  | var _ heq => cases heq
  | lit heq => cases heq
  | tuple heq => cases heq
  | mutBorrow heq => cases heq
  | shrBorrow heq => cases heq
  | mutLoan heq => cases heq
  | resBorrow heq => cases heq
  | resLoan heq => cases heq
  | shrLoan heq => cases heq
  | box heq => cases heq
  | adt heq => cases heq
  | cons heq => cases heq
  | fnPtr heq => cases heq
  | bot heq => cases heq

/-- The nested-ADT step: the fields of an instantiated declared ADT `U` are the instantiations
    of the fields of the declared ADT, which are `WfDeclTy`. -/
private theorem WfDeclTy.adt_fieldR {D : DeclCtx} (hD : D.WellFormed) {p : Variance}
    {T_d : TypeDecl} {U : String} {cs₀ : List (Option LftVar)} {υs₀ : List Value}
    (hv : WfDeclTy D p T_d (.adt U cs₀ υs₀)) {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    {n : Nat} (hex : U_d.ctorExists n = []) :
    ∃ βs₀ : List (Option Lifetime), cs₀ = βs₀.map LftVar.ofOpt ∧
      (∀ (αs : List (Option Lifetime)) (τs : List Value),
        (Value.adt U cs₀ υs₀).substDecl T_d (αs.map LftVar.ofOpt) τs =
          .adt U ((βs₀.map (fun b => b.bind (T_d.lftArg αs))).map LftVar.ofOpt)
            (υs₀.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs))) ∧
      ∀ (αs : List (Option Lifetime)) (τs : List Value) (f : Value),
        f ∈ U_d.fieldTypes n (βs₀.map (fun b => b.bind (T_d.lftArg αs)))
          (υs₀.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)) [] →
        ∃ F, WfDeclTy D p T_d F ∧ f = F.substDecl T_d (αs.map LftVar.ofOpt) τs ∧
          ∀ (αs' : List (Option Lifetime)) (τs' : List Value),
            F.substDecl T_d (αs'.map LftVar.ofOpt) τs' ∈
              U_d.fieldTypes n (βs₀.map (fun b => b.bind (T_d.lftArg αs')))
                (υs₀.map (Value.substDecl T_d (αs'.map LftVar.ofOpt) τs')) [] := by
  have hvv := hv.variance
  cases hvv with
  | @adt _ _ _ U₁ U_d₀ βs₀ υs₁ heq hd₀ hlenα₀ hlenτ₀ _ _ =>
      injection heq with hU hcs hυs
      subst hU hcs hυs
      obtain rfl := hd.unique hd₀
      have hυ : U_d.typeVars.length ≤ υs₀.length := by omega
      refine ⟨βs₀, rfl, fun αs τs => ?_, fun αs τs f hf => ?_⟩
      · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
      · rw [← TypeDecl.fieldTypes_substDecl_nil hD hd hυ] at hf
        obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hf
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hF
        refine ⟨_, WfDeclTy.fieldType hD hd hv hex hk, rfl, fun αs' τs' => ?_⟩
        rw [← TypeDecl.fieldTypes_substDecl_nil hD hd hυ]
        exact List.mem_map_of_mem (List.getElem_mem hk)
  | lit heq => cases heq
  | var _ heq => cases heq
  | tuple heq => cases heq
  | mutBorrow heq => cases heq
  | shrBorrow heq => cases heq
  | mutLoan heq => cases heq
  | resBorrow heq => cases heq
  | resLoan heq => cases heq
  | shrLoan heq => cases heq
  | box heq => cases heq
  | cons heq => cases heq
  | fnPtr heq => cases heq
  | bot heq => cases heq

/-- **`Value.CovView.substDecl` with lost views** (the instantiated-declared-type step of
    `subtypeBlock_regular_covView`): as `Value.CovView.substDecl`, where a covariantly used type
    argument may lose a view (`Value.CovRes`); the loss is carried to the instantiated type. -/
theorem Value.CovView.substDeclRes {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hlft : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name) (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hargs : ∀ j (hj : j < T_d.typeVars.length), .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ g, Value.CovView D (tyD T_d τs j hj) g → Value.CovRes D Δ Γ (tyD T_d τs' j hj) g)
    {x : Value} {g : Option Lifetime} (h : Value.CovView D x g) :
    ∀ {f : Value}, f.substDecl T_d (αs.map LftVar.ofOpt) τs = x →
      WfDeclTy D .covariant T_d f →
      Value.CovRes D Δ Γ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') g := by
  have hvar : ∀ {a : String}, WfDeclTy D .covariant T_d (.var a) → ∀ {g : Option Lifetime},
      Value.CovView D ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs) g →
      Value.CovRes D Δ Γ ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs') g := by
    intro a hv g hg
    obtain ⟨i, hi, -, hle, hsub⟩ := WfDeclTy.var_tyDR hv
    rw [hsub] at hg ⊢
    exact hargs i hi hle g hg
  induction h with
  | @mutBorrow x α τ_p τ_c hx =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .mutBorrow hx)
      | mutBorrow α₀ fp fc =>
          obtain ⟨i, hi, hα, hle, -⟩ := hv.mutBorrow_inv
          subst hα hx
          simp only [Value.substDecl, Value.mutBorrow.injEq] at hf
          obtain ⟨hαt, -, -⟩ := hf
          rw [substLftVar_nameMR] at hαt
          obtain rfl := LftVar.ofOpt_inj.mp hαt
          refine .inl ⟨_, Value.CovView.iff.mpr ?_, LftComp.of_le hle (hlft i hi)⟩
          simp only [Value.substDecl, Value.covViewChild, substLftVar_nameMR]
          exact .inl trivial
      | lit _ | tuple _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @mutBorrowCurrent x α g τ_p τ_c hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .mutBorrowCurrent hx hc)
      | mutBorrow α₀ fp fc =>
          obtain ⟨i, hi, hα, -, hgc⟩ := hv.mutBorrow_inv
          subst hα hx
          simp only [Value.substDecl, Value.mutBorrow.injEq] at hf
          obtain ⟨-, -, hfc⟩ := hf
          rcases ih hfc hgc with ⟨t, ht, hle⟩ | hL
          · refine .inl ⟨t, Value.CovView.iff.mpr ?_, hle⟩
            simp only [Value.substDecl, Value.covViewChild]
            exact .inr ht
          · exact .inr hL
      | lit _ | tuple _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @resBorrow x α β τ_p τ_f hx =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .resBorrow hx)
      | resBorrow α₀ fp β₀ ff =>
          obtain ⟨-, -, j, hj, -, hβ, -, hβle, -, -⟩ := hv.resBorrow_invTF
          subst hβ hx
          simp only [Value.substDecl, Value.resBorrow.injEq] at hf
          obtain ⟨-, -, hβt, -⟩ := hf
          rw [substLftVar_nameR'] at hβt
          obtain rfl := LftVar.ofOpt_inj.mp hβt
          refine .inl ⟨_, Value.CovView.iff.mpr ?_, LftComp.of_le hβle (hlft j hj)⟩
          simp only [Value.substDecl, Value.covViewChild, substLftVar_nameR']
          exact .inl trivial
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @resBorrowPromise x α β g τ_p τ_f hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .resBorrowPromise hx hc)
      | resBorrow α₀ fp β₀ ff =>
          obtain ⟨-, -, -, -, -, -, -, -, hfp, -⟩ := hv.resBorrow_invTF
          subst hx
          simp only [Value.substDecl, Value.resBorrow.injEq] at hf
          obtain ⟨-, hfp', -, -⟩ := hf
          rcases ih hfp' hfp with ⟨t, ht, hle⟩ | hL
          · refine .inl ⟨t, Value.CovView.iff.mpr ?_, hle⟩
            simp only [Value.substDecl, Value.covViewChild]
            exact .inr ht
          · exact .inr hL
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @mutLoan x α g τ hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .mutLoan hx hc)
      | mutLoan α₀ f₀ =>
          obtain ⟨-, -, -, -, hg⟩ := hv.mutLoan_inv
          subst hx
          simp only [Value.substDecl, Value.mutLoan.injEq] at hf
          rcases ih hf.2 hg with ⟨t, ht, hle⟩ | hL
          · refine .inl ⟨t, Value.CovView.iff.mpr ?_, hle⟩
            simp only [Value.substDecl, Value.covViewChild]
            exact ht
          · exact .inr hL
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | shrLoan _ _ | resBorrow _ _ _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @shrLoan x α g τ hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .shrLoan hx hc)
      | shrLoan α₀ f₀ =>
          have hg := hv.shrLoan_inv
          subst hx
          simp only [Value.substDecl, Value.shrLoan.injEq] at hf
          rcases ih hf.2 hg with ⟨t, ht, hle⟩ | hL
          · refine .inl ⟨t, Value.CovView.iff.mpr ?_, hle⟩
            simp only [Value.substDecl, Value.covViewChild]
            exact ht
          · exact .inr hL
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | resBorrow _ _ _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @resLoan x α β g τ_p τ_c τ_f hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .resLoan hx hc)
      | resLoan α₀ fp fc β₀ ff =>
          obtain ⟨-, -, -, -, -, -, -, -, -, hfc, -⟩ := hv.resLoan_invTF
          subst hx
          simp only [Value.substDecl, Value.resLoan.injEq] at hf
          rcases ih hf.2.2.1 hfc with ⟨t, ht, hle⟩ | hL
          · refine .inl ⟨t, Value.CovView.iff.mpr ?_, hle⟩
            simp only [Value.substDecl, Value.covViewChild]
            exact ht
          · exact .inr hL
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @box x g τ hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .box hx hc)
      | box f₀ =>
          subst hx
          simp only [Value.substDecl, Value.box.injEq] at hf
          rcases ih hf hv.box_inv with ⟨t, ht, hle⟩ | hL
          · refine .inl ⟨t, Value.CovView.iff.mpr ?_, hle⟩
            simp only [Value.substDecl, Value.covViewChild]
            exact ht
          · exact .inr hL
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @tuple x g τs τ hx hm hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .tuple hx hm hc)
      | tuple fs =>
          subst hx
          simp only [Value.substDecl, Value.tuple.injEq] at hf
          subst hf
          obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hm
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hF
          rcases ih rfl (hv.tuple_inv k hk) with ⟨t, ht, hle⟩ | hL
          · refine .inl ⟨t, Value.CovView.iff.mpr ?_, hle⟩
            simp only [Value.substDecl, Value.covViewChild]
            exact ⟨_, List.mem_map_of_mem (List.getElem_mem hk), ht⟩
          · exact .inr hL
      | lit _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @cons x g U n τs υs υ hx hm hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .cons hx hm hc)
      | cons U₀ n₀ us fs =>
          subst hx
          simp only [Value.substDecl, Value.cons.injEq] at hf
          obtain ⟨rfl, rfl, -, rfl⟩ := hf
          obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hm
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hF
          rcases ih rfl (hv.cons_inv.2 k hk) with ⟨t, ht, hle⟩ | hL
          · refine .inl ⟨t, Value.CovView.iff.mpr ?_, hle⟩
            simp only [Value.substDecl, Value.covViewChild]
            exact ⟨_, List.mem_map_of_mem (List.getElem_mem hk), ht⟩
          · exact .inr hL
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @ifThenElseLeft x g s τ₀ τ₁ hx hc _ =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .ifThenElseLeft hx hc)
      | ifThenElse _ _ _ => exact absurd hv WfDeclTy.not_ifThenElseR
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @ifThenElseRight x g s τ₀ τ₁ hx hc _ =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .ifThenElseRight hx hc)
      | ifThenElse _ _ _ => exact absurd hv WfDeclTy.not_ifThenElseR
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @adt x g U U_d βt τt n fx hx hd hex hm hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .adt hx hd hex hm hc)
      | adt U₀ cs₀ υs₀ =>
          subst hx
          have hU : U₀ = U := by
            simp only [Value.substDecl, Value.adt.injEq] at hf
            exact hf.1
          subst hU
          obtain ⟨βs₀, rfl, hsub, hfield⟩ := WfDeclTy.adt_fieldR hD hv hd hex
          rw [hsub] at hf
          simp only [Value.adt.injEq, LftVar.map_ofOpt_inj] at hf
          obtain ⟨-, rfl, rfl⟩ := hf
          obtain ⟨F, hF, rfl, hmem⟩ := hfield αs τs fx hm
          rcases ih rfl hF with ⟨t, ht, hle⟩ | hL
          · exact .inl ⟨t, .adt (hsub αs' τs') hd hex (hmem αs' τs') ht, hle⟩
          · exact .inr hL
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf


/-- A function pointer, even after `replace_dead`, has no covariant view. -/
private theorem covView_of_replaceDead_fnPtrR {D : DeclCtx} {Γ : LftCtx} {γ : Lifetime}
    {τ : Value} {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ₀ : Value}
    (hv : Value.replaceDead Γ γ τ = .fnPtr n C τs τ₀) {g : Option Lifetime}
    (h : Value.CovView D τ g) : False := by
  cases τ with
  | fnPtr _ _ _ _ => exact h.inv.elim
  | lit _ | var _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _
  | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _
  | cons _ _ _ _ | bot _ | symbolic _ _ | ifThenElse _ _ _ =>
      simp [Value.replaceDead, Value.mapOptLifetimes] at hv

/-- A variance-indexed `fnptr` subtyping at a covariant or invariant argument keeps every
    covariant view. -/
theorem SubtypeMV.fnptr_covView {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {p : Variance} {τ τ' : Value} (h : SubtypeMV D Δ Γ .fnptr p τ τ')
    (hp : p = .covariant ∨ p = .invariant) {g : Option Lifetime} (hg : Value.CovView D τ g) :
    ∃ t, Value.CovView D τ' t ∧ LftLe Γ t g := by
  cases h with
  | covariant h => exact h.fnptr_covView hD hg
  | contravariant _ =>
      rcases hp with hp | hp
      · cases hp
      · cases hp
  | invariant h _ => exact h.fnptr_covView hD hg

/-- **Covariant views along regular subtyping** (the block form, round 34): every covariant view
    `g` of the source of a regular subtyping has a covariant view `t ≤ g` in the target, or is
    lost (`Value.CovLost`). -/
theorem subtypeBlock_regular_covView {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    (∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Value}
      (h : SubtypeM D Δ Γ Α m τ τ'),
      (fun Γ _ m τ τ' _ => m = .regular → ∀ g, Value.CovView D τ g →
        Value.CovRes D Δ Γ τ' g) Γ Α m τ τ' h) := by
  refine @SubtypeM.recAll D Δ
      (fun Γ _ m τ τ' _ => m = .regular → ∀ g, Value.CovView D τ g → Value.CovRes D Δ Γ τ' g)
      (fun Γ m p τ τ' _ => m = .regular → (p = .covariant ∨ p = .invariant) →
        ∀ g, Value.CovView D τ g → Value.CovRes D Δ Γ τ' g)
      (fun _ _ _ _ _ => True)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
      ?sharedShrLoanLeft ?sharedBot ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow
      ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot
      ?fFnPtr ?fSymbolic ?fIfThenElse
  case refl =>
      intros; rename_i he _ g hg
      subst he
      exact .inl ⟨g, hg, .refl rfl⟩
  case transRule =>
      intros; rename_i ih₀ ih₁ hm g hg
      rcases ih₀ hm g hg with ⟨t₁, h₁, hl₁⟩ | hL
      · exact (ih₁ hm t₁ h₁).weaken hl₁
      · exact .inr hL
  case literalValue =>
      intros; rename_i he₀ _ _ g hg
      subst he₀
      exact hg.inv.elim
  case mutBorrow =>
      intros; rename_i Γ _ _ _ _ α β _ _ τ_c _ he₀ he₁ hge _ _ _ ihc hm g hg
      subst he₀ he₁
      rcases hg.inv with hα | hg
      · rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα
        subst hα
        exact .inl ⟨β, .mutBorrow (by rw [LftVar.monadLift_eq_ofOpt]), hge⟩
      · exact (ihc hm g hg).map fun ht => .mutBorrowCurrent rfl ht
  case shrBorrow =>
      intros; rename_i he₀ _ _ _ _ _ g hg
      subst he₀
      exact hg.inv.elim
  case mutLoan =>
      intros; rename_i he₀ he₁ _ _ ih hm g hg
      subst he₀ he₁
      exact (ih hm g hg.inv).map fun ht => .mutLoan rfl ht
  case shrLoan =>
      intros; rename_i he₀ he₁ _ _ ih hm g hg
      subst he₀ he₁
      exact (ih hm g hg.inv).map fun ht => .shrLoan rfl ht
  case resBorrow =>
      intros; rename_i he₀ he₁ _ hβ _ _ ihp _ hm g hg
      subst he₀ he₁
      rcases hg.inv with hb | hg
      · rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
        subst hb
        refine .inl ⟨_, Value.CovView.iff.mpr ?_, hβ⟩
        simp only [Value.covViewChild, LftVar.monadLift_eq_ofOpt]
        exact .inl trivial
      · exact (ihp hm g hg).map fun ht => .resBorrowPromise rfl ht
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ _ _ hm g hg
      subst he₀ he₁
      rcases hg.inv with hb | hg
      · rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
        subst hb
        exact .inl ⟨_, .mutBorrow (by rw [LftVar.monadLift_eq_ofOpt]), .refl rfl⟩
      · exact .inl ⟨g, .mutBorrowCurrent rfl hg, .refl rfl⟩
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ g hg
      subst he₀ he₁
      rcases hg.inv with hb | hg
      · rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
        subst hb
        refine .inl ⟨_, Value.CovView.iff.mpr ?_, .refl rfl⟩
        simp only [Value.covViewChild, LftVar.monadLift_eq_ofOpt]
        exact .inl trivial
      · exact .inl ⟨g, .resBorrowPromise rfl hg, .refl rfl⟩
  case resLoan =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ ihc _ hm g hg
      subst he₀ he₁
      exact (ihc hm g hg.inv).map fun ht => .resLoan rfl ht
  case resLoanActivate =>
      intros; rename_i he₀ he₁ _ _ _ hf _ hm g hg
      subst he₀
      exact .inr ⟨g, .refl rfl, .inl ⟨∅, false, _, hf, .mutBorrowCurrent rfl hg.inv⟩⟩
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ _ hd _ _ hm g hg
      subst he₀
      exact .inr ⟨g, .refl rfl, .inr ⟨_, _, _, hd, hg⟩⟩
  case shrLoanSubsumed =>
      intros; rename_i he₀ he₁ _ _ _ _ ih hm g hg
      subst he₀ he₁
      exact ih hm g hg.inv
  case box =>
      intros; rename_i he₀ he₁ _ ih hm g hg
      subst he₀ he₁
      exact (ih hm g hg.inv).map fun ht => .box rfl ht
  case tuple =>
      intros; rename_i τs τs' he₀ he₁ hlen _ ih hm g hg
      subst he₀ he₁
      obtain ⟨τ, hτ, hg⟩ := hg.inv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact (ih i hi hm g hg).map fun ht => .tuple rfl (List.getElem_mem _) ht
  case bot =>
      intros; rename_i he₀ he₁ hf _ _ _ hm g hg
      subst he₀
      exact .inr ⟨g, .refl rfl, .inl ⟨_, false, _, hf, hg⟩⟩
  case mutLoanDeadLeft =>
      intros; rename_i he₀ he₁ _ _ _ ih hm g hg
      subst he₀ he₁
      exact ih hm g hg.inv
  case shrLoanDeadLeft =>
      intros; rename_i he₀ he₁ _ _ _ ih hm g hg
      subst he₀ he₁
      exact ih hm g hg.inv
  case mutLoanRightForget =>
      intros; rename_i he₀ he₁ _ _ hf _ _ hm g hg
      subst he₀
      exact .inr ⟨g, .refl rfl, .inl ⟨_, true, _, hf, hg⟩⟩
  case mutLoanRight =>
      intros; rename_i he₀ he₁ _ ih hm g hg
      subst he₀ he₁
      exact (ih hm g hg).map fun ht => .mutLoan rfl ht
  case shrLoanRight =>
      intros; rename_i he₀ he₁ _ ih hm g hg
      subst he₀ he₁
      exact (ih hm g hg).map fun ht => .shrLoan rfl ht
  case adt =>
      intro Γ _ m _ _ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hlft hlenτ hsub ih hm g hg
      subst he₀ he₁ hm
      obtain ⟨αs₁, T_d₁, n, f, hαs, hd₁, hex, hf, hg⟩ := hg.inv
      rw [LftVar.map_ofOpt_inj] at hαs
      subst hαs
      obtain rfl := hd.unique hd₁
      obtain ⟨hn, F, hF, rfl⟩ := TypeDecl.mem_fieldTypes_nil hex hf
      have hcons := hD.consistent hd
      have hlftB := TypeDecl.lftArg_bridge hcons.lifetimes_nodup hlenα hlft
      have hargsC : ∀ j (hj : j < T_d.typeVars.length),
          .covariant ≤ (T_d.typeVars[j]).variance →
          ∀ g, Value.CovView D (tyD T_d τs j hj) g → Value.CovRes D Δ Γ (tyD T_d τs' j hj) g := by
        intro j hj hle g hg
        simp only [tyD, TypeDecl.tyArg_getElem hcons.typeVars_nodup hj] at hg ⊢
        by_cases hjτ : j < τs.length
        · rw [List.getElem?_eq_getElem hjτ, Option.getD_some] at hg
          rw [List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some]
          have hvar : T_d.tyVarVariance j = .covariant ∨ T_d.tyVarVariance j = .invariant := by
            rw [TypeDecl.tyVarVariance_getElem hj]
            rcases Variance.le_elim hle with h | h
            · exact .inr h
            · exact .inl h.symm
          by_cases hcc : T_d.callClause j = true
          · have hmode : T_d.adtMode j .regular = .fnptr := by
              simp only [TypeDecl.adtMode, hcc, if_true]
            have h := hsub j hjτ
            rw [hmode] at h
            exact .inl (h.fnptr_covView hD hvar hg)
          · have hmode : T_d.adtMode j .regular = .regular := by
              simp only [TypeDecl.adtMode, hcc, if_false, Bool.false_eq_true]
            exact ih j hjτ hmode hvar g hg
        · rw [List.getElem?_eq_none (by omega), Option.getD_none] at hg
          exact hg.inv.elim
      rcases Value.CovView.substDeclRes hD hlftB hargsC hg rfl
          (hD.ctor_wfDeclTy hd n hex hF) with ⟨t, ht, hl⟩ | hL
      · refine .inl ⟨t, .adt rfl hd hex ?_ ht, hl⟩
        rw [TypeDecl.fieldTypes_of_ctorExists_nil hex]
        exact List.mem_map_of_mem hF
      · exact .inr hL
  case cons =>
      intros; rename_i υs υs' he₀ he₁ _ _ _ _ ih hm g hg
      subst he₀ he₁
      obtain ⟨υ, hυ, hg⟩ := hg.inv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      exact (ih k hk hm g hg).map fun ht => .cons rfl (List.getElem_mem _) ht
  case consAdt =>
      intros; rename_i T T_d _ αs' _ τs' υs τf he₀ he₁ hd _ _ _ _ hex hf _ _ ih hm g hg
      subst he₀ he₁ hf
      obtain ⟨υ, hυ, hg⟩ := hg.inv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      exact (ih k hk hm g hg).map fun ht => .adt rfl hd hex (List.getElem_mem _) ht
  case adtStruct =>
      intros; rename_i T T_d αs _ _ υs τf he₀ he₁ hd _ hone hex₀ _ _ hf _ _ ih hm g hg
      subst he₀ he₁ hf
      obtain ⟨αs₁, T_d₁, n, f, hαs, hd₁, hex, hfm, hg⟩ := hg.inv
      rw [LftVar.map_ofOpt_inj] at hαs
      subst hαs
      obtain rfl := hd.unique hd₁
      obtain ⟨hn, -⟩ := TypeDecl.mem_fieldTypes_nil hex hfm
      obtain rfl : n = 0 := by omega
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfm
      exact (ih k hk hm g hg).map fun ht => .cons rfl (List.getElem_mem _) ht
  case fnPtr =>
      intros; rename_i hv₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g hg
      exact (covView_of_replaceDead_fnPtrR hv₀ hg).elim
  case symbolicElim =>
      intros; rename_i he₀ _ _ _ g hg
      subst he₀
      exact hg.inv.elim
  case symbolicSubtype =>
      intros; rename_i he₀ _ _ _ _ _ g hg
      subst he₀
      exact hg.inv.elim
  case ifThenElse =>
      intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hm g hg
      subst he₀ he₁
      rcases hg.inv with hg | hg
      · exact (ih₀ hm g hg).map fun ht => .ifThenElseLeft rfl ht
      · exact (ih₁ hm g hg).map fun ht => .ifThenElseRight rfl ht
  case sharedShrLoanLeft =>
      intros; rename_i hsh _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedBot =>
      intros; rename_i hsh _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedMutLoanRight =>
      intros; rename_i hsh _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedResLoan =>
      intros; rename_i hsh _ _ _ _ _ _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedResLoanActivate =>
      intros; rename_i hsh _ _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
  case covariant =>
      intros; rename_i ih hm _ g hg
      exact ih hm g hg
  case contravariant =>
      intros; rename_i _ _ hp _ _
      rcases hp with hp | hp
      · cases hp
      · cases hp
  case invariant =>
      intros; rename_i ih _ hm _ g hg
      exact ih hm g hg
  case fSubtype => intros; trivial
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fResBorrow => intros; trivial
  case fResLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial

/-- **Covariant views along regular subtyping** (round 34): every covariant view `g` of the
    source of a regular subtyping has a covariant view `t ≤ g` in the target, or is lost
    (`Value.CovLost`). -/
theorem Subtype.covView {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {Α : LftSet} {τ τ' : Value} (h : Subtype D Δ Γ Α τ τ') {g : Option Lifetime}
    (hg : Value.CovView D τ g) : Value.CovRes D Δ Γ τ' g :=
  subtypeBlock_regular_covView hD h rfl g hg


/-! ### Borrow nodes along regular subtyping (round 34b) -/

/-- Proof-only: **a covariantly reached borrow node** (round 34b): `τ` reaches, through the same
    nodes as `Value.CovView`, a borrow of view `g`, promise `P` and current `C` — a mutable borrow
    `&g mut (P | C)`, or a reserved borrow `&α res (C) &g (P)` (the borrow lifetime `g`, its
    current `C` the reserved promise and its promise `P` the future; Subtype-ReservedBorrow-Right
    and -Activate swap the two forms). Round 35 (Route F of Q-DR): also through the future of a
    reserved loan (`resLoanFuture`, the nodes of `Value.CovViewF`), so that
    Subtype-ReservedLoan-Dead-Right and -Activate keep a node of the loan's future. -/
inductive Value.CovNode (D : DeclCtx) : Value → Option Lifetime → Value → Value → Prop where
  | mutBorrow {v : Value} {g : Option Lifetime} {P C : Value} :
      v = .mutBorrow (LftVar.ofOpt g) P C → Value.CovNode D v g P C
  | resBorrow {v : Value} {α : Option LftVar} {g : Option Lifetime} {P C : Value} :
      v = .resBorrow α C (LftVar.ofOpt g) P → Value.CovNode D v g P C
  | mutBorrowCurrent {v : Value} {α : Option LftVar} {g : Option Lifetime} {τ_p τ_c P C : Value} :
      v = .mutBorrow α τ_p τ_c → Value.CovNode D τ_c g P C → Value.CovNode D v g P C
  | resBorrowPromise {v : Value} {α β : Option LftVar} {g : Option Lifetime}
      {τ_p τ_f P C : Value} :
      v = .resBorrow α τ_p β τ_f → Value.CovNode D τ_p g P C → Value.CovNode D v g P C
  | mutLoan {v : Value} {α : Option LftVar} {g : Option Lifetime} {τ P C : Value} :
      v = .mutLoan α τ → Value.CovNode D τ g P C → Value.CovNode D v g P C
  | shrLoan {v : Value} {α : Option LftVar} {g : Option Lifetime} {τ P C : Value} :
      v = .shrLoan α τ → Value.CovNode D τ g P C → Value.CovNode D v g P C
  | resLoan {v : Value} {α β : Option LftVar} {g : Option Lifetime} {τ_p τ_c τ_f P C : Value} :
      v = .resLoan α τ_p τ_c β τ_f → Value.CovNode D τ_c g P C → Value.CovNode D v g P C
  | box {v : Value} {g : Option Lifetime} {τ P C : Value} :
      v = .box τ → Value.CovNode D τ g P C → Value.CovNode D v g P C
  | tuple {v : Value} {g : Option Lifetime} {τs : List Value} {τ P C : Value} :
      v = .tuple τs → τ ∈ τs → Value.CovNode D τ g P C → Value.CovNode D v g P C
  | cons {v : Value} {g : Option Lifetime} {T : String} {n : Nat} {τs υs : List Value}
      {υ P C : Value} :
      v = .cons T n τs υs → υ ∈ υs → Value.CovNode D υ g P C → Value.CovNode D v g P C
  | ifThenElseLeft {v : Value} {g : Option Lifetime} {s : SymbolId} {τ₀ τ₁ P C : Value} :
      v = .ifThenElse s τ₀ τ₁ → Value.CovNode D τ₀ g P C → Value.CovNode D v g P C
  | ifThenElseRight {v : Value} {g : Option Lifetime} {s : SymbolId} {τ₀ τ₁ P C : Value} :
      v = .ifThenElse s τ₀ τ₁ → Value.CovNode D τ₁ g P C → Value.CovNode D v g P C
  | adt {v : Value} {g : Option Lifetime} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value} {n : Nat} {f P C : Value} :
      v = .adt T (αs.map LftVar.ofOpt) τs → D.HasTypeDecl T T_d → T_d.ctorExists n = [] →
      f ∈ T_d.fieldTypes n αs τs [] → Value.CovNode D f g P C → Value.CovNode D v g P C
  | resLoanFuture {v : Value} {α β : Option LftVar} {g : Option Lifetime}
      {τ_p τ_c τ_f P C : Value} :
      v = .resLoan α τ_p τ_c β τ_f → Value.CovNode D τ_f g P C → Value.CovNode D v g P C

/-- A borrow node's view is a covariant view, through futures (`Value.CovViewF`). -/
theorem Value.CovNode.covViewF {D : DeclCtx} {v : Value} {g : Option Lifetime} {P C : Value}
    (h : Value.CovNode D v g P C) : Value.CovViewF D v g := by
  induction h with
  | mutBorrow he => exact .mutBorrow he
  | resBorrow he => exact .resBorrow he
  | mutBorrowCurrent he _ ih => exact .mutBorrowCurrent he ih
  | resBorrowPromise he _ ih => exact .resBorrowPromise he ih
  | mutLoan he _ ih => exact .mutLoan he ih
  | shrLoan he _ ih => exact .shrLoan he ih
  | resLoan he _ ih => exact .resLoan he ih
  | box he _ ih => exact .box he ih
  | tuple he hm _ ih => exact .tuple he hm ih
  | cons he hm _ ih => exact .cons he hm ih
  | ifThenElseLeft he _ ih => exact .ifThenElseLeft he ih
  | ifThenElseRight he _ ih => exact .ifThenElseRight he ih
  | adt he hd hex hm _ ih => exact .adt he hd hex hm ih
  | resLoanFuture he _ ih => exact .resLoanFuture he ih

/-- One step of `Value.CovNode`, by the head of the type. -/
def Value.covNodeChild (D : DeclCtx) (Q : Value → Prop) (g : Option Lifetime) (P C : Value) :
    Value → Prop
  | .mutBorrow α p c => (α = LftVar.ofOpt g ∧ p = P ∧ c = C) ∨ Q c
  | .resBorrow _ p β f => (β = LftVar.ofOpt g ∧ f = P ∧ p = C) ∨ Q p
  | .mutLoan _ τ => Q τ
  | .shrLoan _ τ => Q τ
  | .resLoan _ _ τ_c _ τ_f => Q τ_c ∨ Q τ_f
  | .box τ => Q τ
  | .tuple τs => ∃ τ ∈ τs, Q τ
  | .cons _ _ _ υs => ∃ υ ∈ υs, Q υ
  | .ifThenElse _ τ₀ τ₁ => Q τ₀ ∨ Q τ₁
  | .adt T lts τs => ∃ (αs : List (Option Lifetime)) (T_d : TypeDecl) (n : Nat) (f : Value),
      lts = αs.map LftVar.ofOpt ∧ D.HasTypeDecl T T_d ∧ T_d.ctorExists n = [] ∧
        f ∈ T_d.fieldTypes n αs τs [] ∧ Q f
  | _ => False

theorem Value.CovNode.inv {D : DeclCtx} {v : Value} {g : Option Lifetime} {P C : Value}
    (h : Value.CovNode D v g P C) :
    Value.covNodeChild D (Value.CovNode D · g P C) g P C v := by
  cases h with
  | mutBorrow he => subst he; exact .inl ⟨rfl, rfl, rfl⟩
  | resBorrow he => subst he; exact .inl ⟨rfl, rfl, rfl⟩
  | mutBorrowCurrent he h => subst he; exact .inr h
  | resBorrowPromise he h => subst he; exact .inr h
  | mutLoan he h => subst he; exact h
  | shrLoan he h => subst he; exact h
  | resLoan he h => subst he; exact .inl h
  | box he h => subst he; exact h
  | tuple he hm h => subst he; exact ⟨_, hm, h⟩
  | cons he hm h => subst he; exact ⟨_, hm, h⟩
  | ifThenElseLeft he h => subst he; exact .inl h
  | ifThenElseRight he h => subst he; exact .inr h
  | adt he hd hex hm h => subst he; exact ⟨_, _, _, _, rfl, hd, hex, hm, h⟩
  | resLoanFuture he h => subst he; exact .inr h

/-- **The kill-step of a borrow node of a forgettable type** (round 34b): a well-formed
    forgettable type gives every covariantly reached borrow node `&g mut (P | C)` its kill-step
    `kill(g) ⊢ C ≤ P` (`Forgettable.forgetHead` at each node). -/
theorem Forgettable.covNode_kill {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {v : Value} {g : Option Lifetime} {P C : Value} (h : Value.CovNode D v g P C) :
    ∀ {Α : LftSet} {inside : Bool}, v.WellFormed D Δ → Forgettable D Δ Γ Α inside v →
      Subtype D Δ (Γ.kill g) ∅ C P := by
  induction h with
  | mutBorrow he =>
      intro Α inside hw hf
      subst he
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead, LftVar.toFree?_ofOpt] at hh
      exact hh.1
  | resBorrow he =>
      intro Α inside hw hf
      subst he
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead, LftVar.toFree?_ofOpt] at hh
      exact hh.1
  | mutBorrowCurrent he _ ih =>
      intro Α inside hw hf
      subst he
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1 hh.2
  | resBorrowPromise he _ ih =>
      intro Α inside hw hf
      subst he
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Value.WellFormed.resBorrow_iff.mp hw).2.1 hh.2
  | mutLoan he _ ih =>
      intro Α inside hw hf
      subst he
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Value.WellFormed.mutLoan_iff.mp hw).1 hh.2.1
  | shrLoan he _ ih =>
      intro Α inside hw hf
      subst he
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Value.WellFormed.shrLoan_iff.mp hw).1 hh.2.1
  | resLoan he _ ih =>
      intro Α inside hw hf
      subst he
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Value.WellFormed.resLoan_iff.mp hw).2.2.2.1 hh.1.2
  | box he _ ih =>
      intro Α inside hw hf
      subst he
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Value.WellFormed.box_iff.mp hw) hh
  | tuple he hm _ ih =>
      intro Α inside hw hf
      subst he
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Value.WellFormed.tuple_iff.mp hw _ hm) (hh _ hm)
  | cons he hm _ ih =>
      intro Α inside hw hf
      subst he
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih ((Value.WellFormed.cons_iff.mp hw).2.2 _ hm) (hh _ hm)
  | ifThenElseLeft he _ ih =>
      intro Α inside hw hf
      subst he
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Value.WellFormed.ifThenElse_iff.mp hw).2.1 hh.1
  | ifThenElseRight he _ ih =>
      intro Α inside hw hf
      subst he
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Value.WellFormed.ifThenElse_iff.mp hw).2.2 hh.2
  | @adt v g T T_d αs τs n f P C he hd hex hm _ ih =>
      intro Α inside hw hf
      subst he
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead, List.map_map, Function.comp_def, LftVar.toFree?_ofOpt,
        List.map_id'] at hh
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
      exact ih (TypeDecl.fieldTypes_wellFormed hD hd hw k hk) (hh T_d hd n [] _ hm)
  | resLoanFuture he _ ih =>
      intro Α inside hw hf
      subst he
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1 hh.2.2.1


/-- Proof-only: **the fate of a borrow node `&g mut (P | C)` along a regular subtyping into `τ'`**
    (round 34b): a node `&t mut (P' | C')` of `τ'` with `t ≤ g`, `kill(g) ⊢ C ≤ C'` and
    `kill(g) ⊢ P' ≤ P`; or the kill-step `kill(g) ⊢ C ≤ P` itself (the node was forgotten). Round
    35: no escape remains (ReservedLoan-Dead-Right keeps the node in the future, Subtype-Adt
    carries it by variance soundness, `Value.CovNode.substDeclNode`). -/
def Value.NodeRes (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ' : Value) (g : Option Lifetime)
    (P C : Value) : Prop :=
  (∃ t P' C', Value.CovNode D τ' t P' C' ∧ LftLe Γ t g ∧ Subtype D Δ (Γ.kill g) ∅ C C' ∧
      Subtype D Δ (Γ.kill g) ∅ P' P) ∨
    Subtype D Δ (Γ.kill g) ∅ C P

namespace Value.NodeRes

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

theorem refl {τ : Value} {g : Option Lifetime} {P C : Value} (h : Value.CovNode D τ g P C) :
    Value.NodeRes D Δ Γ τ g P C :=
  .inl ⟨g, P, C, h, .refl rfl, .refl rfl, .refl rfl⟩

theorem map {τ' τ'' : Value} {g : Option Lifetime} {P C : Value}
    (h : Value.NodeRes D Δ Γ τ' g P C)
    (hw : ∀ {t P' C'}, Value.CovNode D τ' t P' C' → Value.CovNode D τ'' t P' C') :
    Value.NodeRes D Δ Γ τ'' g P C := by
  rcases h with ⟨t, P', C', hn, hl, hc, hp⟩ | h
  · exact .inl ⟨t, P', C', hw hn, hl, hc, hp⟩
  · exact .inr h

theorem trans {τ₁ τ₂ : Value} {g : Option Lifetime} {P C : Value}
    (h : Value.NodeRes D Δ Γ τ₁ g P C)
    (h₂ : ∀ t P' C', Value.CovNode D τ₁ t P' C' → Value.NodeRes D Δ Γ τ₂ t P' C') :
    Value.NodeRes D Δ Γ τ₂ g P C := by
  rcases h with ⟨t₁, P₁, C₁, hn₁, hl₁, hc₁, hp₁⟩ | hk
  · have hk := Ctx.Le.kill_le hl₁
    rcases h₂ t₁ P₁ C₁ hn₁ with ⟨t, P', C', hn, hl, hc, hp⟩ | hk₁
    · exact .inl ⟨t, P', C', hn, hl.trans hl₁, .transRule hc₁ (Subtype.mono hk hc),
        .transRule (Subtype.mono hk hp) hp₁⟩
    · exact .inr (.transRule hc₁ (.transRule (Subtype.mono hk hk₁) hp₁))
  · exact .inr hk

end Value.NodeRes

/-- `Value.CovNode` from its one-step unfolding. -/
theorem Value.CovNode.of_child {D : DeclCtx} {v : Value} {g : Option Lifetime} {P C : Value}
    (h : Value.covNodeChild D (Value.CovNode D · g P C) g P C v) : Value.CovNode D v g P C := by
  cases v with
  | mutBorrow α p c =>
      rcases h with ⟨rfl, rfl, rfl⟩ | h
      · exact .mutBorrow rfl
      · exact .mutBorrowCurrent rfl h
  | resBorrow α p β f =>
      rcases h with ⟨rfl, rfl, rfl⟩ | h
      · exact .resBorrow rfl
      · exact .resBorrowPromise rfl h
  | mutLoan α τ => exact .mutLoan rfl h
  | shrLoan α τ => exact .shrLoan rfl h
  | resLoan α τ_p τ_c β τ_f =>
      rcases h with h | h
      · exact .resLoan rfl h
      · exact .resLoanFuture rfl h
  | box τ => exact .box rfl h
  | tuple τs =>
      obtain ⟨τ, hm, h⟩ := h
      exact .tuple rfl hm h
  | cons T n τs υs =>
      obtain ⟨υ, hm, h⟩ := h
      exact .cons rfl hm h
  | ifThenElse s τ₀ τ₁ =>
      rcases h with h | h
      · exact .ifThenElseLeft rfl h
      · exact .ifThenElseRight rfl h
  | adt T lts τs =>
      obtain ⟨αs, T_d, n, f, rfl, hd, hex, hm, h⟩ := h
      exact .adt rfl hd hex hm h
  | lit _ => exact h.elim
  | var _ => exact h.elim
  | shrBorrow _ _ => exact h.elim
  | bot _ => exact h.elim
  | fnPtr _ _ _ _ => exact h.elim
  | symbolic _ _ => exact h.elim

/-- A covariant comparison at `∅` holds in every killed context. -/
private theorem SubtypeV.cov_killR {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (h : SubtypeV D Δ Γ .covariant a b) (g : Option Lifetime) :
    Subtype D Δ (Γ.kill g) ∅ a b := by
  cases h with
  | covariant h => exact Subtype.mono (Ctx.Le.kill_self Γ g) h

/-- A contravariant comparison at `∅` holds, reversed, in every killed context. -/
private theorem SubtypeV.contra_killR {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (h : SubtypeV D Δ Γ .contravariant a b) (g : Option Lifetime) :
    Subtype D Δ (Γ.kill g) ∅ b a := by
  cases h with
  | contravariant h => exact Subtype.mono (Ctx.Le.kill_self Γ g) h

/-- **Borrow nodes of an instantiated declared type** (round 35, the Subtype-Adt case of
    `subtypeBlock_regular_covNode`): given two instantiations of `T_d` whose lifetime arguments
    are compared at their declared variances, whose declared types are related by variance
    soundness (`hvs`, `WfVariance.substDecl`), and whose covariantly used type arguments carry
    their borrow nodes (`hargs`), every borrow node of the first instantiation of a declared type
    `f` is kept in the second, or forgotten with its kill-step. A node of `f`'s own structure is
    kept: its current is a declared type at the covariant variance and its promise at the
    contravariant one, so variance soundness relates them. -/
theorem Value.CovNode.substDeclNode {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hlft : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name) (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hvs : ∀ {p : Variance} {f : Value}, WfDeclTy D p T_d f →
      SubtypeV D Δ Γ p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
        (f.substDecl T_d (αs'.map LftVar.ofOpt) τs'))
    (hargs : ∀ j (hj : j < T_d.typeVars.length), .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ g P C, Value.CovNode D (tyD T_d τs j hj) g P C →
        Value.NodeRes D Δ Γ (tyD T_d τs' j hj) g P C)
    {x : Value} {g : Option Lifetime} {P C : Value} (h : Value.CovNode D x g P C) :
    ∀ {f : Value}, f.substDecl T_d (αs.map LftVar.ofOpt) τs = x →
      WfDeclTy D .covariant T_d f →
      Value.NodeRes D Δ Γ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') g P C := by
  have hvar : ∀ {a : String}, WfDeclTy D .covariant T_d (.var a) →
      ∀ {g : Option Lifetime} {P C : Value},
      Value.CovNode D ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs) g P C →
      Value.NodeRes D Δ Γ ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs') g P C := by
    intro a hv g P C hg
    obtain ⟨i, hi, -, hle, hsub⟩ := WfDeclTy.var_tyDR hv
    rw [hsub] at hg ⊢
    exact hargs i hi hle g P C hg
  induction h with
  | @mutBorrow x g P C hx =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .mutBorrow hx)
      | mutBorrow α₀ fp fc =>
          obtain ⟨i, hi, hα, hle, hfc⟩ := hv.mutBorrow_inv
          have hfp := hv.mutBorrow_inv_promise
          subst hα hx
          simp only [Value.substDecl, Value.mutBorrow.injEq] at hf
          obtain ⟨hαt, rfl, rfl⟩ := hf
          rw [substLftVar_nameMR] at hαt
          obtain rfl := LftVar.ofOpt_inj.mp hαt
          refine .inl ⟨_, _, _, Value.CovNode.of_child ?_, LftComp.of_le hle (hlft i hi),
            SubtypeV.cov_killR (hvs hfc) _, SubtypeV.contra_killR (hvs hfp) _⟩
          simp only [Value.substDecl, Value.covNodeChild, substLftVar_nameMR]
          exact .inl ⟨trivial, trivial, trivial⟩
      | lit _ | tuple _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @resBorrow x α g P C hx =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .resBorrow hx)
      | resBorrow α₀ fp β₀ ff =>
          obtain ⟨-, -, j, hj, -, hβ, -, hβle, hfp, hff⟩ := hv.resBorrow_invTF
          subst hβ hx
          simp only [Value.substDecl, Value.resBorrow.injEq] at hf
          obtain ⟨-, rfl, hβt, rfl⟩ := hf
          rw [substLftVar_nameR'] at hβt
          obtain rfl := LftVar.ofOpt_inj.mp hβt
          refine .inl ⟨_, _, _, Value.CovNode.of_child ?_, LftComp.of_le hβle (hlft j hj),
            SubtypeV.cov_killR (hvs hfp) _, SubtypeV.contra_killR (hvs hff) _⟩
          simp only [Value.substDecl, Value.covNodeChild, substLftVar_nameR']
          exact .inl ⟨trivial, trivial, trivial⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @mutBorrowCurrent x α g τ_p τ_c P C hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .mutBorrowCurrent hx hc)
      | mutBorrow α₀ fp fc =>
          obtain ⟨-, -, -, -, hgc⟩ := hv.mutBorrow_inv
          subst hx
          simp only [Value.substDecl, Value.mutBorrow.injEq] at hf
          refine (ih hf.2.2 hgc).map fun hn => Value.CovNode.of_child ?_
          simp only [Value.substDecl, Value.covNodeChild]
          exact .inr hn
      | lit _ | tuple _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @resBorrowPromise x α β g τ_p τ_f P C hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .resBorrowPromise hx hc)
      | resBorrow α₀ fp β₀ ff =>
          obtain ⟨-, -, -, -, -, -, -, -, hfp, -⟩ := hv.resBorrow_invTF
          subst hx
          simp only [Value.substDecl, Value.resBorrow.injEq] at hf
          refine (ih hf.2.1 hfp).map fun hn => Value.CovNode.of_child ?_
          simp only [Value.substDecl, Value.covNodeChild]
          exact .inr hn
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @mutLoan x α g τ P C hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .mutLoan hx hc)
      | mutLoan α₀ f₀ =>
          obtain ⟨-, -, -, -, hg⟩ := hv.mutLoan_inv
          subst hx
          simp only [Value.substDecl, Value.mutLoan.injEq] at hf
          refine (ih hf.2 hg).map fun hn => Value.CovNode.of_child ?_
          simp only [Value.substDecl, Value.covNodeChild]
          exact hn
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | shrLoan _ _ | resBorrow _ _ _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @shrLoan x α g τ P C hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .shrLoan hx hc)
      | shrLoan α₀ f₀ =>
          have hg := hv.shrLoan_inv
          subst hx
          simp only [Value.substDecl, Value.shrLoan.injEq] at hf
          refine (ih hf.2 hg).map fun hn => Value.CovNode.of_child ?_
          simp only [Value.substDecl, Value.covNodeChild]
          exact hn
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | resBorrow _ _ _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @resLoan x α β g τ_p τ_c τ_f P C hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .resLoan hx hc)
      | resLoan α₀ fp fc β₀ ff =>
          obtain ⟨-, -, -, -, -, -, -, -, -, hfc, -⟩ := hv.resLoan_invTF
          subst hx
          simp only [Value.substDecl, Value.resLoan.injEq] at hf
          refine (ih hf.2.2.1 hfc).map fun hn => Value.CovNode.of_child ?_
          simp only [Value.substDecl, Value.covNodeChild]
          exact .inl hn
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @resLoanFuture x α β g τ_p τ_c τ_f P C hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .resLoanFuture hx hc)
      | resLoan α₀ fp fc β₀ ff =>
          obtain ⟨-, -, -, -, -, -, -, -, -, -, hff⟩ := hv.resLoan_invTF
          subst hx
          simp only [Value.substDecl, Value.resLoan.injEq] at hf
          refine (ih hf.2.2.2.2 hff).map fun hn => Value.CovNode.of_child ?_
          simp only [Value.substDecl, Value.covNodeChild]
          exact .inr hn
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @box x g τ P C hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .box hx hc)
      | box f₀ =>
          subst hx
          simp only [Value.substDecl, Value.box.injEq] at hf
          refine (ih hf hv.box_inv).map fun hn => Value.CovNode.of_child ?_
          simp only [Value.substDecl, Value.covNodeChild]
          exact hn
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @tuple x g τs τ P C hx hm hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .tuple hx hm hc)
      | tuple fs =>
          subst hx
          simp only [Value.substDecl, Value.tuple.injEq] at hf
          subst hf
          obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hm
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hF
          refine (ih rfl (hv.tuple_inv k hk)).map fun hn => Value.CovNode.of_child ?_
          simp only [Value.substDecl, Value.covNodeChild]
          exact ⟨_, List.mem_map_of_mem (List.getElem_mem hk), hn⟩
      | lit _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @cons x g U n τs υs υ P C hx hm hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .cons hx hm hc)
      | cons U₀ n₀ us fs =>
          subst hx
          simp only [Value.substDecl, Value.cons.injEq] at hf
          obtain ⟨rfl, rfl, -, rfl⟩ := hf
          obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hm
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hF
          refine (ih rfl (hv.cons_inv.2 k hk)).map fun hn => Value.CovNode.of_child ?_
          simp only [Value.substDecl, Value.covNodeChild]
          exact ⟨_, List.mem_map_of_mem (List.getElem_mem hk), hn⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @ifThenElseLeft x g s τ₀ τ₁ P C hx hc _ =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .ifThenElseLeft hx hc)
      | ifThenElse _ _ _ => exact absurd hv WfDeclTy.not_ifThenElseR
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @ifThenElseRight x g s τ₀ τ₁ P C hx hc _ =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .ifThenElseRight hx hc)
      | ifThenElse _ _ _ => exact absurd hv WfDeclTy.not_ifThenElseR
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ =>
          subst hx
          simp [Value.substDecl] at hf
  | @adt x g U U_d βt τt n fx P C hx hd hex hm hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .adt hx hd hex hm hc)
      | adt U₀ cs₀ υs₀ =>
          subst hx
          have hU : U₀ = U := by
            simp only [Value.substDecl, Value.adt.injEq] at hf
            exact hf.1
          subst hU
          obtain ⟨βs₀, rfl, hsub, hfield⟩ := WfDeclTy.adt_fieldR hD hv hd hex
          rw [hsub] at hf
          simp only [Value.adt.injEq, LftVar.map_ofOpt_inj] at hf
          obtain ⟨-, rfl, rfl⟩ := hf
          obtain ⟨F, hF, rfl, hmem⟩ := hfield αs τs fx hm
          exact (ih rfl hF).map fun hn => .adt (hsub αs' τs') hd hex (hmem αs' τs') hn
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Value.substDecl] at hf

/-- A comparison of currents at the filter below `g` is one at `∅` once `g` is killed. -/
theorem Subtype.killFilter {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {g : Option Lifetime}
    {Α : LftSet} {a b : Value} (h : Subtype D Δ Γ (LftSet.filterLe Γ g Α) a b) :
    Subtype D Δ (Γ.kill g) ∅ a b :=
  Subtype.kill_filterLe (fun h => h) (Subtype.mono (Ctx.Le.kill_self Γ g) h)

/-- **Borrow nodes along regular subtyping** (the block form, round 34b): from a well-formed
    source, every covariantly reached borrow node is kept (a smaller node, the current growing and
    the promise shrinking in the killed context), forgotten with its kill-step (Subtype-Bot,
    RightForget, ReservedLoan-Activate on the current: `Forgettable.covNode_kill`). A node of a
    loan's future is kept by Subtype-ReservedLoan-Dead-Right and -Activate (identical future); a
    node inside a folded ADT compared by Subtype-Adt is carried into the target's field by
    variance soundness (`Value.CovNode.substDeclNode`, round 35). The mode is regular or `fnptr`
    (`m.Le .regular`): the call-clause arguments of an ADT are compared in the `fnptr` mode. -/
theorem subtypeBlock_regular_covNode {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    (∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Value}
      (h : SubtypeM D Δ Γ Α m τ τ'),
      (fun Γ _ m τ τ' _ => m.Le .regular → τ.WellFormed D Δ → ∀ g P C,
        Value.CovNode D τ g P C → Value.NodeRes D Δ Γ τ' g P C) Γ Α m τ τ' h) := by
  refine @SubtypeM.recAll D Δ
      (fun Γ _ m τ τ' _ => m.Le .regular → τ.WellFormed D Δ → ∀ g P C,
        Value.CovNode D τ g P C → Value.NodeRes D Δ Γ τ' g P C)
      (fun Γ m p τ τ' _ => m.Le .regular → (p = .covariant ∨ p = .invariant) →
        τ.WellFormed D Δ → ∀ g P C, Value.CovNode D τ g P C → Value.NodeRes D Δ Γ τ' g P C)
      (fun _ _ _ _ _ => True)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
      ?sharedShrLoanLeft ?sharedBot ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow
      ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot
      ?fFnPtr ?fSymbolic ?fIfThenElse
  case refl =>
      intros; rename_i he _ _ g P C hn
      subst he
      exact .refl hn
  case transRule =>
      intros; rename_i h₀ _ ih₀ ih₁ hm hw g P C hn
      exact (ih₀ hm hw g P C hn).trans fun t P' C' hn' => ih₁ hm (h₀.wf_fwd hD hw) t P' C' hn'
  case literalValue =>
      intros; rename_i he₀ _ _ _ _ _ _ hn
      subst he₀
      exact hn.inv.elim
  case mutBorrow =>
      intros; rename_i Γ _ _ _ _ α β _ τ'_p _ τ'_c he₀ he₁ hge hp hc _ ihc hm hw g P C hn
      subst he₀ he₁
      rcases hn.inv with ⟨hα, rfl, rfl⟩ | hn
      · rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα
        subst hα
        exact .inl ⟨β, τ'_p, τ'_c, .mutBorrow (by rw [LftVar.monadLift_eq_ofOpt]), hge,
          Subtype.killFilter (hc.mode_mono hm),
          Subtype.mono (Ctx.Le.kill_self Γ _) (hp.mode_mono hm)⟩
      · exact (ihc hm (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1 g P C hn).map
          fun h => .mutBorrowCurrent rfl h
  case shrBorrow =>
      intros; rename_i he₀ _ _ _ _ _ _ _ _ _ hn
      subst he₀
      exact hn.inv.elim
  case mutLoan =>
      intros; rename_i he₀ he₁ _ _ ih hm hw g P C hn
      subst he₀ he₁
      exact (ih hm (Value.WellFormed.mutLoan_iff.mp hw).1 g P C hn.inv).map
        fun h => .mutLoan rfl h
  case shrLoan =>
      intros; rename_i he₀ he₁ _ _ ih hm hw g P C hn
      subst he₀ he₁
      exact (ih hm (Value.WellFormed.shrLoan_iff.mp hw).1 g P C hn.inv).map
        fun h => .shrLoan rfl h
  case resBorrow =>
      intros; rename_i Γ _ _ _ _ _ α' _ β' _ τ'_p _ τ'_f he₀ he₁ _ hβ hp hf ihp _ hm hw g P C hn
      subst he₀ he₁
      rcases hn.inv with ⟨hb, rfl, rfl⟩ | hn
      · rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
        subst hb
        exact .inl ⟨β', τ'_f, τ'_p,
          .resBorrow (α := α') (by simp only [LftVar.monadLift_eq_ofOpt]), hβ,
          Subtype.killFilter (hp.mode_mono hm),
          Subtype.mono (Ctx.Le.kill_self Γ _) (hf.mode_mono hm)⟩
      · exact (ihp hm (Value.WellFormed.resBorrow_iff.mp hw).2.1 g P C hn).map
          fun h => .resBorrowPromise rfl h
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ _ _ _ _ g P C hn
      subst he₀ he₁
      rcases hn.inv with ⟨hb, rfl, rfl⟩ | hn
      · rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
        subst hb
        exact .refl (.mutBorrow (by rw [LftVar.monadLift_eq_ofOpt]))
      · exact .refl (.mutBorrowCurrent rfl hn)
  case resBorrowRight =>
      intros; rename_i α _ _ _ he₀ he₁ _ _ g P C hn
      subst he₀ he₁
      rcases hn.inv with ⟨hb, rfl, rfl⟩ | hn
      · rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
        subst hb
        exact .refl (.resBorrow (α := α) (by simp only [LftVar.monadLift_eq_ofOpt]))
      · exact .refl (.resBorrowPromise rfl hn)
  case resLoan =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ ihc ihf hm hw g P C hn
      subst he₀ he₁
      obtain ⟨-, -, -, hwc, hwf, -⟩ := Value.WellFormed.resLoan_iff.mp hw
      rcases hn.inv with hn | hn
      · exact (ihc hm hwc g P C hn).map fun h => .resLoan rfl h
      · exact (ihf hm hwf g P C hn).map fun h => .resLoanFuture rfl h
  case resLoanActivate =>
      intros; rename_i he₀ he₁ _ _ _ hf _ _ hw g P C hn
      subst he₀ he₁
      rcases hn.inv with hn | hn
      · obtain ⟨hcpc, -, hwp, hwc, -, hcα, -⟩ := Value.WellFormed.resLoan_iff.mp hw
        exact .inr (Forgettable.covNode_kill hD (.mutBorrowCurrent rfl hn)
          (Value.WellFormed.mutBorrow_iff.mpr ⟨hcpc, hwp, hwc, hcα⟩) hf)
      · exact .refl (.mutLoan rfl hn)
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ g P C hn
      subst he₀ he₁
      exact .refl (.resLoanFuture rfl hn.inv)
  case shrLoanSubsumed =>
      intros; rename_i he₀ he₁ _ _ _ _ ih hm hw g P C hn
      subst he₀ he₁
      exact ih hm (Value.WellFormed.shrLoan_iff.mp hw).1 g P C hn.inv
  case box =>
      intros; rename_i he₀ he₁ _ ih hm hw g P C hn
      subst he₀ he₁
      exact (ih hm (Value.WellFormed.box_iff.mp hw) g P C hn.inv).map fun h => .box rfl h
  case tuple =>
      intros; rename_i τs τs' he₀ he₁ hlen _ ih hm hw g P C hn
      subst he₀ he₁
      obtain ⟨τ, hτ, hn⟩ := hn.inv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact (ih i hi hm (Value.WellFormed.tuple_iff.mp hw _ hτ) g P C hn).map
        fun h => .tuple rfl (List.getElem_mem _) h
  case bot =>
      intros; rename_i he₀ he₁ hf _ _ _ _ hw g P C hn
      subst he₀
      exact .inr (Forgettable.covNode_kill hD hn hw hf)
  case mutLoanDeadLeft =>
      intros; rename_i he₀ he₁ _ _ _ ih hm hw g P C hn
      subst he₀ he₁
      exact ih hm (Value.WellFormed.mutLoan_iff.mp hw).1 g P C hn.inv
  case shrLoanDeadLeft =>
      intros; rename_i he₀ he₁ _ _ _ ih hm hw g P C hn
      subst he₀ he₁
      exact ih hm (Value.WellFormed.shrLoan_iff.mp hw).1 g P C hn.inv
  case mutLoanRightForget =>
      intros; rename_i he₀ he₁ _ _ hf _ _ _ hw g P C hn
      subst he₀
      exact .inr (Forgettable.covNode_kill hD hn hw hf)
  case mutLoanRight =>
      intros; rename_i he₀ he₁ _ ih hm hw g P C hn
      subst he₀ he₁
      exact (ih hm hw g P C hn).map fun h => .mutLoan rfl h
  case shrLoanRight =>
      intros; rename_i he₀ he₁ _ ih hm hw g P C hn
      subst he₀ he₁
      exact (ih hm hw g P C hn).map fun h => .shrLoan rfl h
  case adt =>
      intro Γ _ m _ _ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hlft hlenτ hsub ih hm hw g P C hn
      subst he₀ he₁
      obtain ⟨αs₁, T_d₁, n, f, hαs, hd₁, hex, hf, hn⟩ := hn.inv
      rw [LftVar.map_ofOpt_inj] at hαs
      subst hαs
      obtain rfl := hd.unique hd₁
      obtain ⟨-, F, hF, rfl⟩ := TypeDecl.mem_fieldTypes_nil hex hf
      have hcons := hD.consistent hd
      have hw' := (SubtypeM.adt (Α := ∅) rfl rfl hd hlenα hlft hlenτ hsub).wf_fwd hD hw
      obtain ⟨⟨T_dw, hdw, -, hlenw⟩, hwτs, -⟩ := Value.WellFormed.adt_iff.mp hw
      obtain rfl := hd.unique hdw
      obtain ⟨-, hwτs', -⟩ := Value.WellFormed.adt_iff.mp hw'
      have hmode : ∀ j, (T_d.adtMode j m).Le .regular := by
        intro j
        unfold TypeDecl.adtMode
        by_cases hc : T_d.callClause j = true
        · rw [if_pos hc]
          trivial
        · rw [if_neg hc]
          exact hm
      have hτR : ∀ j (hj : j < τs.length), SubtypeMV D Δ Γ (T_d.adtMode j .regular)
          (T_d.tyVarVariance j) τs[j] τs'[j] := by
        intro j hj
        refine (hsub j hj).mode_mono ?_
        unfold TypeDecl.adtMode
        by_cases hc : T_d.callClause j = true
        · rw [if_pos hc, if_pos hc]
          trivial
        · rw [if_neg hc, if_neg hc]
          exact hm
      have hok : SubstWfOk D T_d Δ τs τs' :=
        ⟨hD, hlenw, hlenw.trans hlenτ, fun v hv => (hwτs v hv).toL,
          fun v hv => (hwτs' v hv).toL,
          List.ext_getElem (by simpa using hlenτ) fun j hj _ => by
            simp only [List.getElem_map]
            exact (hτR j (by simpa using hj)).toShape,
          fun v hv => (hwτs v hv).closed, fun v hv => (hwτs' v hv).closed⟩
      have hvs : ∀ {p : Variance} {f : Value}, WfDeclTy D p T_d f →
          SubtypeV D Δ Γ p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
            (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') := fun hf =>
        hf.variance.substDecl (fun a ha => hf.fnv a ha) hok.shape
          (TypeDecl.lftArg_bridge hcons.lifetimes_nodup hlenα hlft)
          (TypeDecl.tyArg_bridge hcons.typeVars_nodup hlenτ hτR)
          (SubstWfOkC.of_positional hok hwτs hwτs' hcons.typeVars_nodup) hf.wf hf.arity
          hf.noEmpty
      have hargs : ∀ j (hj : j < T_d.typeVars.length),
          .covariant ≤ (T_d.typeVars[j]).variance → ∀ g P C,
            Value.CovNode D (tyD T_d τs j hj) g P C →
              Value.NodeRes D Δ Γ (tyD T_d τs' j hj) g P C := by
        intro j hj hle g P C hn
        simp only [tyD, TypeDecl.tyArg_getElem hcons.typeVars_nodup hj] at hn ⊢
        by_cases hjτ : j < τs.length
        · rw [List.getElem?_eq_getElem hjτ, Option.getD_some] at hn
          rw [List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some]
          have hvar : T_d.tyVarVariance j = .covariant ∨ T_d.tyVarVariance j = .invariant := by
            rw [TypeDecl.tyVarVariance_getElem hj]
            rcases Variance.le_elim hle with h | h
            · exact .inr h
            · exact .inl h.symm
          exact ih j hjτ (hmode j) hvar (hwτs _ (List.getElem_mem _)) g P C hn
        · rw [List.getElem?_eq_none (by omega), Option.getD_none] at hn
          exact hn.inv.elim
      refine (Value.CovNode.substDeclNode hD (TypeDecl.lftArg_bridge hcons.lifetimes_nodup
        hlenα hlft) hvs hargs hn rfl (hD.ctor_wfDeclTy hd n hex hF)).map
          fun h => .adt rfl hd hex ?_ h
      rw [TypeDecl.fieldTypes_of_ctorExists_nil hex]
      exact List.mem_map_of_mem hF
  case cons =>
      intros; rename_i υs υs' he₀ he₁ _ _ _ _ ih hm hw g P C hn
      subst he₀ he₁
      obtain ⟨υ, hυ, hn⟩ := hn.inv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      exact (ih k hk hm ((Value.WellFormed.cons_iff.mp hw).2.2 _ hυ) g P C hn).map
        fun h => .cons rfl (List.getElem_mem _) h
  case consAdt =>
      intros; rename_i T T_d _ αs' _ τs' υs τf he₀ he₁ hd _ _ _ _ hex hf _ _ ih hm hw g P C hn
      subst he₀ he₁ hf
      obtain ⟨υ, hυ, hn⟩ := hn.inv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      exact (ih k hk hm ((Value.WellFormed.cons_iff.mp hw).2.2 _ hυ) g P C hn).map
        fun h => .adt rfl hd hex (List.getElem_mem _) h
  case adtStruct =>
      intros
      rename_i T T_d αs _ _ υs τf he₀ he₁ hd _ hone hex₀ _ _ hf _ _ ih hm hw g P C hn
      subst he₀ he₁ hf
      obtain ⟨αs₁, T_d₁, n, f, hαs, hd₁, hex, hfm, hn⟩ := hn.inv
      rw [LftVar.map_ofOpt_inj] at hαs
      subst hαs
      obtain rfl := hd.unique hd₁
      obtain ⟨hn', -⟩ := TypeDecl.mem_fieldTypes_nil hex hfm
      obtain rfl : n = 0 := by omega
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfm
      exact (ih k hk hm (TypeDecl.fieldTypes_wellFormed hD hd hw k hk) g P C hn).map
        fun h => .cons rfl (List.getElem_mem _) h
  case fnPtr =>
      intros; rename_i hv₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn
      exact (Value.CovViewF.of_replaceDead_fnPtr hv₀ hn.covViewF).elim
  case symbolicElim =>
      intros; rename_i he₀ _ _ _ _ _ _ _ hn
      subst he₀
      exact hn.inv.elim
  case symbolicSubtype =>
      intros; rename_i he₀ _ _ _ _ _ _ _ _ _ hn
      subst he₀
      exact hn.inv.elim
  case ifThenElse =>
      intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hm hw g P C hn
      subst he₀ he₁
      obtain ⟨-, hw₀, hw₁⟩ := Value.WellFormed.ifThenElse_iff.mp hw
      rcases hn.inv with hn | hn
      · exact (ih₀ hm hw₀ g P C hn).map fun h => .ifThenElseLeft rfl h
      · exact (ih₁ hm hw₁ g P C hn).map fun h => .ifThenElseRight rfl h
  case sharedShrLoanLeft =>
      intros; rename_i hsh _ _ _ _ hm _ _ _ _ _
      rw [hsh] at hm
      exact hm.elim
  case sharedBot =>
      intros; rename_i hsh _ _ _ hm _ _ _ _ _
      rw [hsh] at hm
      exact hm.elim
  case sharedMutLoanRight =>
      intros; rename_i hsh _ _ _ _ hm _ _ _ _ _
      rw [hsh] at hm
      exact hm.elim
  case sharedResLoan =>
      intros; rename_i hsh _ _ _ _ _ _ _ _ _ hm _ _ _ _ _
      rw [hsh] at hm
      exact hm.elim
  case sharedResLoanActivate =>
      intros; rename_i hsh _ _ _ _ _ hm _ _ _ _ _
      rw [hsh] at hm
      exact hm.elim
  case covariant =>
      intros; rename_i ih hm _ hw g P C hn
      exact ih hm hw g P C hn
  case contravariant =>
      intros; rename_i _ _ hp _ _ _ _ _
      rcases hp with hp | hp
      · cases hp
      · cases hp
  case invariant =>
      intros; rename_i ih _ hm _ hw g P C hn
      exact ih hm hw g P C hn
  case fSubtype => intros; trivial
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fResBorrow => intros; trivial
  case fResLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial

/-- **Borrow nodes along regular subtyping** (round 34b), from a well-formed source. -/
theorem Subtype.covNode {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {Α : LftSet} {τ τ' : Value} (h : Subtype D Δ Γ Α τ τ') (hw : τ.WellFormed D Δ)
    {g : Option Lifetime} {P C : Value} (hn : Value.CovNode D τ g P C) :
    Value.NodeRes D Δ Γ τ' g P C :=
  subtypeBlock_regular_covNode hD h (show SubtypeMode.Le .regular .regular from trivial) hw g P C hn

end BorrowCheck.BC

end
