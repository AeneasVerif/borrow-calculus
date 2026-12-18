module

public import BorrowCheck.BL.Spec.SoundSub

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The reader's order of subtyping in every mode, with nothing asked of the interpretation's type variables
    (`SubR`): the order of a reader does not see droppability. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts]

section Defs
variable (W A : Type) [Worlds W A]

/-- The reader's order at every interpretation modelling `Γ`. -/
def SubR (Γ : LftCtx) (τ τ' : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), ReadsOn ι.args → Models ι.lft Γ w → w ⊩ shareIn ι τ ≤ʳ shareIn ι τ'

def SubVR (Γ : LftCtx) : Variance → Ty → Ty → Prop
  | .covariant, τ, τ' => SubR W A Γ τ τ'
  | .contravariant, τ, τ' => SubR W A Γ τ' τ
  | .invariant, τ, τ' => SubR W A Γ τ τ' ∧ SubR W A Γ τ' τ

end Defs

variable {W A : Type} [Worlds W A] {D : DeclCtx}

theorem shapeR_raw {Γ : LftCtx} {τ τ' : Ty} (h : SubR W A Γ τ τ') {ι : Interp A} {w : W} (hm : Models ι.lft Γ w) :
    τ.shape = τ'.shape := by
  have := shapeOf_of_leR (h ι.raw w (fun a => .inr fun h => h a .var) hm)
  rwa [Interp.shapeOf_raw, Interp.shapeOf_raw] at this

theorem subR_literalValue {Γ : LftCtx} {v₀ v₁ : Ty} {lit : Literal.Val} (e₀ : v₀ = .lit (.val lit))
    (e₁ : v₁ = lit.toType) : SubR W A Γ v₀ v₁ := by
  subst e₀ e₁
  exact fun ι w _ _ => leR_of_le (by simpa [Literal.Val.toType] using (val_le_val_iff.2 (.inr ⟨lit, rfl, rfl⟩) :
    w ⊩ (Share.val (.lit (Literal.Ty.val lit)) : Share A BCLeaf Shape) ≤ .val (.lit lit.ty)))

theorem subR_resLoan {Γ : LftCtx} {v₀ v₁ : Ty} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty}
    (e₀ : v₀ = .resLoan α τ_p τ_c β τ_f) (e₁ : v₁ = .resLoan α' τ'_p τ'_c β' τ'_f) (hα : LftGe Γ α α')
    (hβ : LftLe Γ β β') (hp : SubR W A Γ τ'_p τ_p) (hc : SubR W A Γ τ_c τ'_c) (hf : SubR W A Γ τ_f τ'_f) :
    SubR W A Γ v₀ v₁ := by
  subst e₀ e₁
  intro ι w hr hm
  have ec := shapeR_raw hc hm
  have ef := shapeR_raw hf hm
  by_cases he : τ_c.shape = τ_f.shape
  · rw [shareIn_resLoan he, shareIn_resLoan (ec.symm.trans (he.trans ef))]
    simp only [toFree?_do]
    exact leR_edit (hc ι w hr hm) (layout_eq_of_leR (hp ι w hr hm)).symm (leR_loan (hf ι w hr hm) fun v hv => hm.le hβ v hv)
      (fun v hv => hm.le hα v hv)
  · rw [shareIn_resLoan_ne he, shareIn_resLoan_ne fun e => he (ec.trans (e.trans ef.symm)), layoutOf_eq ec]
    exact leR_refl _ _

theorem subR_sharedResLoan {Γ : LftCtx} {v₀ v₁ : Ty} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty}
    (e₀ : v₀ = .resLoan α τ_p τ_c β τ_f) (e₁ : v₁ = .resLoan α' τ'_p τ'_c β' τ'_f) (hα : LftGe Γ α α')
    (hβ : LftLe Γ β β') (cp : Compat D τ_p τ'_p) (hc : SubR W A Γ τ_c τ'_c) (hf : SubR W A Γ τ_f τ'_f) :
    SubR W A Γ v₀ v₁ := by
  subst e₀ e₁
  intro ι w hr hm
  have ec := shapeR_raw hc hm
  have ef := shapeR_raw hf hm
  by_cases he : τ_c.shape = τ_f.shape
  · rw [shareIn_resLoan he, shareIn_resLoan (ec.symm.trans (he.trans ef))]
    simp only [toFree?_do]
    exact leR_edit (hc ι w hr hm) (by rw [layout_shareIn, layout_shareIn, layoutOf_eq cp.toShape])
      (leR_loan (hf ι w hr hm) fun v hv => hm.le hβ v hv) (fun v hv => hm.le hα v hv)
  · rw [shareIn_resLoan_ne he, shareIn_resLoan_ne fun e => he (ec.trans (e.trans ef.symm)), layoutOf_eq ec]
    exact leR_refl _ _

theorem subR_mutBorrowDeadRight {Γ : LftCtx} {v₁ : Ty} {α : Option Lifetime} {τ₀ τ_p τ_c : Ty}
    (e : v₁ = .mutBorrow α τ_p τ_c) (hd : LftDead Γ α) (c : Compat D τ₀ (.mutBorrow α τ_p τ_c)) : SubR W A Γ τ₀ v₁ := by
  subst e
  intro ι w hr hm
  have hl : (shareIn ι τ₀).layout = .ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) (ι.layoutOf τ_c) := by
    rw [layout_shareIn, layoutOf_eq c.toShape]
    simp [Interp.layoutOf, Interp.shapeOf, Ty.shape, shapeSubst, Layout.ofShape]
  simp only [shareIn_mutBorrow, toFree?_do]
  exact leR_ptr_dead rfl (hm.dead hd) hl

theorem subR_shrBorrowDeadRight {Γ : LftCtx} {v₁ : Ty} {α : Option Lifetime} {τ₀ τ : Ty}
    (e : v₁ = .shrBorrow α τ) (hd : LftDead Γ α) (c : Compat D τ₀ (.shrBorrow α τ)) : SubR W A Γ τ₀ v₁ := by
  subst e
  intro ι w hr hm
  have hl : (shareIn ι τ₀).layout = .ptr (.shrBorrow (ι.shapeOf τ)) (ι.layoutOf τ) := by
    rw [layout_shareIn, layoutOf_eq c.toShape]
    simp [Interp.layoutOf, Interp.shapeOf, Ty.shape, shapeSubst, Layout.ofShape]
  rw [shareIn_shrBorrow']
  simp only [toFree?_do]
  exact leR_ptr_dead rfl (hm.dead hd) hl

theorem subR_symbolicSubtype {Γ : LftCtx} {v₀ v₁ : Ty} {s : SymbolicId} {l l' : Literal.Ty}
    (e₀ : v₀ = .symbolic s l) (e₁ : v₁ = .symbolic s l') (h : SubR W A Γ (.lit l) (.lit l')) : SubR W A Γ v₀ v₁ := by
  subst e₀ e₁
  intro ι w hr hm
  have hk : LeafLe.le w (BCLeaf.lit l) (.lit l') := leafLe_of_leR (by simpa using h ι w hr hm)
  have hs : l.shape = l'.shape := by
    have := LeafLe.lay_eq hk
    simpa [Leaf.lay, FromBC.layoutOf, Ty.shape, Layout.ofShape] using this
  simp only [shareIn_symbolic, hs]
  exact leR_of_le (symLeaf_mono _ hk)

theorem subR_ifThenElse {Γ : LftCtx} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Ty} {s : SymbolicId} (e₀ : v₀ = .ifThenElse s τ₀ τ₁)
    (e₁ : v₁ = .ifThenElse s τ'₀ τ'₁) (h₀ : SubR W A Γ τ₀ τ'₀) (h₁ : SubR W A Γ τ₁ τ'₁) : SubR W A Γ v₀ v₁ := by
  subst e₀ e₁
  intro ι w hr hm
  have e₀ := shapeR_raw h₀ hm
  have e₁ := shapeR_raw h₁ hm
  rw [shareIn_ifThenElse, shareIn_ifThenElse]
  by_cases he : τ₀.shape = τ₁.shape
  · rw [if_pos he, if_pos (e₀.symm.trans (he.trans e₁))]
    split
    · exact h₀ ι w hr hm
    · exact h₁ ι w hr hm
  · rw [if_neg he, if_neg fun e => he (e₀.trans (e.trans e₁.symm)), layoutOf_eq e₀]
    exact leR_refl _ _

theorem subR_fnPtr [AdtsDecls D] (hD : D.WellFormed) {Δ : TyVarCtx} (hfin : Δ.names.Finite) {Γ : LftCtx}
    {τ_fn τ'_fn : Ty} (hfn : ∃ n C τs τ, τ_fn = .fnPtr n C τs τ) (hfn' : ∃ n C τs τ, τ'_fn = .fnPtr n C τs τ)
    (hder : SubtypeM D Δ Γ ∅ .fnptr τ_fn τ'_fn) (hwf : τ_fn.WellFormed D Δ) : SubR W A Γ τ_fn τ'_fn := by
  intro ι w hr hm
  exact leR_of_le (fnNode_le hD hder hwf hfn hfn' hfin hr hm w le_rfl)

theorem subR_adt [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty} (hd : D.HasTypeDecl T T_d)
    (hlenα : αs.length = αs'.length) (hlenτ : τs.length = τs'.length)
    (hl : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (ht : ∀ j (hj : j < τs.length), SubVR W A Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    {Δ : TyVarCtx} {m : SubtypeMode} (hfin : Δ.names.Finite)
    (hder : ∀ j (hj : j < τs.length), SubtypeMV D Δ Γ (T_d.adtMode j m) (T_d.tyVarVariance j) τs[j] τs'[j])
    (hw : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    (hw' : (Ty.adt T (αs'.map LftVar.ofOpt) τs').WellFormed D Δ) :
    SubR W A Γ (.adt T (αs.map LftVar.ofOpt) τs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
  intro ι w hr hm
  have hv : ∀ j (hj : j < τs.length),
      (T_d.tyVarVariance j ≠ .contravariant → w ⊩ shareIn ι τs[j] ≤ʳ shareIn ι τs'[j]) ∧
      (T_d.tyVarVariance j ≠ .covariant → w ⊩ shareIn ι τs'[j] ≤ʳ shareIn ι τs[j]) := fun j hj => by
    have h := ht j hj
    revert h
    generalize T_d.tyVarVariance j = q
    intro h
    cases q with
    | covariant => exact ⟨fun _ => h ι w hr hm, fun e => (e rfl).elim⟩
    | contravariant => exact ⟨fun e => (e rfl).elim, fun _ => h ι w hr hm⟩
    | invariant => exact ⟨fun _ => h.1 ι w hr hm, fun _ => h.2 ι w hr hm⟩
  have hs : τs.map ι.shapeOf = τs'.map ι.shapeOf := List.ext_getElem (by simp [hlenτ]) fun j h₁ h₂ => by
    have hj : j < τs.length := by simpa using h₁
    simp only [List.getElem_map]
    by_cases hq : T_d.tyVarVariance j = .contravariant
    · exact (shapeOf_of_leR ((hv j hj).2 (by rw [hq]; decide))).symm
    · exact shapeOf_of_leR ((hv j hj).1 hq)
  have hlenτd : τs.length = T_d.typeVars.length := by
    obtain ⟨⟨T_d₁, hd₁, -, h⟩, -⟩ := Ty.WellFormed.adt_iff.mp hw
    obtain rfl := hd.unique hd₁; exact h.symm
  have hlenτd' : τs'.length = T_d.typeVars.length := hlenτ ▸ hlenτd
  have eL : ∀ {q : Variance} {F : Ty}, WfDeclTy D q T_d F →
      shareR (declLft T_d (ι.lft none) (declLfts (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs)))
        (declShp T_d (τs'.map ι.shapeOf)) (declCk T_d (ι.argSks τs)) (declCa T_d (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs))
        (declTy T_d (τs'.map ι.shapeOf) (τs.map (shareIn ι))) (fun _ _ => default) F =
      shareIn ι (F.subst (T_d.substParams αs τs)) := fun hF => by
    rw [← hs]; exact declTemplate_eq hlenτd hF.wf hF.variance.symbolicIds_eq_empty
  have eR : ∀ {q : Variance} {F : Ty}, WfDeclTy D q T_d F →
      shareR (declLft T_d (ι.lft none) (declLfts (ι.argSks τs') (αs'.map ι.lft ++ ι.argAtoms τs')))
        (declShp T_d (τs'.map ι.shapeOf)) (declCk T_d (ι.argSks τs')) (declCa T_d (ι.argSks τs') (αs'.map ι.lft ++ ι.argAtoms τs'))
        (declTy T_d (τs'.map ι.shapeOf) (τs'.map (shareIn ι))) (fun _ _ => default) F =
      shareIn ι (F.subst (T_d.substParams αs' τs')) := fun hF =>
    declTemplate_eq hlenτd' hF.wf hF.variance.symbolicIds_eq_empty
  have hfI := fun {q : Variance} {F : Ty} (hF : WfDeclTy D q T_d F) (hfn : ∃ n C τs τ, F = .fnPtr n C τs τ) =>
    fnInst_le (ι := ι) (w := w) hD hd hlenα hlenτ hl hder hw hw' hF hfn hfin hr hm
  rw [shareIn_adt', shareIn_adt', hs]
  have hα : ∀ i (h₁ : i < (αs.map ι.lft).length) (h₂ : i < (αs'.map ι.lft).length),
      AtomV (T_d.lftVariance i) w (αs.map ι.lft)[i] (αs'.map ι.lft)[i] := fun i h₁ h₂ => by
    simpa using atomV_of_lftComp hm (hl i (by simpa using h₁))
  have hp : ∀ {τs : List Ty}, ∀ σ ∈ τs.map (shareIn ι), σ.pinOf = Option.none := fun σ hσ => by
    obtain ⟨τ, -, rfl⟩ := List.mem_map.1 hσ
    exact pinOf_shareIn ι τ
  exact nomI_leR hD hd hlenα hlenτ hα
    (fun j h₁ h₂ hq => by simpa using (hv j (by simpa using h₁)).1 hq)
    (fun j h₁ h₂ hq => by simpa using (hv j (by simpa using h₁)).2 hq) (fun q F hF hfn hq => (congrArg₂ (fun x y => w ⊩ x ≤ʳ y) (eL hF) (eR hF)).mpr
      (leR_of_le ((hfI hF hfn).1 hq w le_rfl))) (fun q F hF hfn hq => (congrArg₂ (fun x y => w ⊩ x ≤ʳ y) (eR hF) (eL hF)).mpr
      (leR_of_le ((hfI hF hfn).2 hq w le_rfl)))

theorem subR_adtStruct [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs τs' υs : List Ty} {σ : Subst} (e₀ : v₀ = .adt T (αs.map LftVar.ofOpt) τs)
    (e₁ : v₁ = .cons T 0 τs' υs) (hd : D.HasTypeDecl T T_d) (h1 : T_d.constructors.length = 1)
    (hex0 : T_d.ctorExists 0 = []) (hlenτ : τs.length = τs'.length) (hτd : τs'.length = T_d.typeVars.length)
    (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) (hσ : σ = T_d.substParams αs τs)
    (hlenυ : υs.length = (T_d.ctor 0).fields.length)
    (h : ∀ k (hk : k < υs.length), SubR W A Γ (Ty.subst σ (T_d.ctor 0).fields[k]) υs[k]) : SubR W A Γ v₀ v₁ := by
  subst e₀ e₁ hσ
  intro ι w hr hm
  have hs' := shapes_ofI (ι := ι) (P := fun _ => True) hlenτ hc
  have hdown := shareIn_adt_le_inst (ι := ι) (w := w) hD hd (αs := αs) (hlenτ.trans hτd) (allZero_of_struct h1 hex0)
  rw [instAlts_struct h1] at hdown
  rw [shareIn_cons, ← hs']
  exact leR_trans (leR_of_le hdown) (leR_con (forall₂_fields' hlenυ fun k hk => h k hk ι w hr hm))

variable [Kill W A] [AdtsDecls D] (hD : D.WellFormed) {Δ : TyVarCtx}

/-- Well-formedness of a component, from the well-formedness of the types of the conclusion. -/
local macro "wf_tac" : tactic => `(tactic| (try subst_vars) <;> (try simp only [Ty.WellFormed.tuple_iff,
  Ty.WellFormed.mutBorrow_iff, Ty.WellFormed.shrBorrow_iff, Ty.WellFormed.mutLoan_iff, Ty.WellFormed.shrLoan_iff,
  Ty.WellFormed.box_iff, Ty.WellFormed.resLoan_iff, Ty.WellFormed.resBorrow_iff, Ty.WellFormed.bot_iff,
  Ty.WellFormed.ifThenElse_iff, Ty.WellFormed.adt_iff, Ty.WellFormed.cons_iff] at *) <;>
  (try casesm* _ ∧ _, ∃ _, _) <;> solve_by_elim (maxDepth := 10) [List.getElem_mem, Compat.symm])
include hD

/-- **The reader's order of subtyping in every mode**, nothing asked of the type variables. -/
theorem subtype_subR_wf (hfin : Δ.names.Finite) {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Ty}
    (h : SubtypeM D Δ Γ Α m τ τ') (hw : τ.WellFormed D Δ) (hw' : τ'.WellFormed D Δ) : SubR W A Γ τ τ' := by
  refine SubtypeM.rec (motive_1 := fun Γ _ _ a b _ => a.WellFormed D Δ → b.WellFormed D Δ → SubR W A Γ a b)
    (motive_2 := fun Γ _ v a b _ => a.WellFormed D Δ → b.WellFormed D Δ → SubVR W A Γ v a b)
    (motive_3 := fun _ _ _ _ _ => True)
    ?s_refl ?s_trans ?s_literalValue ?s_mutBorrow ?s_shrBorrow ?s_resBorrow ?s_resBorrowActivate ?s_resBorrowRight ?s_mutLoan ?s_shrLoan ?s_shrLoanSubsumed ?s_resLoan ?s_resLoanActivate ?s_resLoanDeadRight ?s_box ?s_bot ?s_mutBorrowDeadRight ?s_shrBorrowDeadRight ?s_mutLoanDeadLeft ?s_mutLoanRightForget ?s_mutLoanRight ?s_shrLoanDeadLeft ?s_shrLoanRight ?s_tuple ?s_adt ?s_cons ?s_consAdt ?s_adtStruct ?s_fnPtr ?s_symbolicElim ?s_symbolicSubtype ?s_ifThenElse ?s_variants ?s_consVariants ?s_variantsCons ?s_variantsAdt ?s_sharedBot ?s_sharedMutBorrowDeadRight ?s_sharedShrBorrowDeadRight ?s_sharedMutLoanRight ?s_sharedShrLoanLeft ?s_sharedResLoan ?s_sharedResLoanActivate ?v_covariant ?v_contravariant ?v_invariant ?f_subtype ?f_var ?f_box ?f_lit ?f_bot ?f_fnPtr ?f_tuple ?f_mutBorrow ?f_shrBorrow ?f_resBorrow ?f_mutLoan ?f_shrLoan ?f_resLoan ?f_adt ?f_cons ?f_struct ?f_symbolic ?f_ifThenElse ?f_variants h hw hw'
  case s_refl =>
    intro _ _ _ _
    intro hwa hwb
    exact fun ι w _ _ => leR_refl _ _
  case s_trans =>
    intro _ _ _ _ _ _ p0 p1 ih0 ih1
    intro hwa hwb
    exact fun ι w hr hm => leR_trans (ih0 hwa (p0.wf_fwd hD hwa) ι w hr hm) (ih1 (p0.wf_fwd hD hwa) hwb ι w hr hm)
  case s_literalValue =>
    intro _ _ _ _ _ _ p0 p1
    intro hwa hwb
    exact subR_literalValue p0 p1
  case s_mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 ih3 ih4
    intro hwa hwb
    replace ih3 := ih3 (by wf_tac) (by wf_tac)
    replace ih4 := ih4 (by wf_tac) (by wf_tac)
    subst p0 p1; intro ι w hr hm; have ep := shapeOf_of_leR (ih3 ι w hr hm); have ec := shapeOf_of_leR (ih4 ι w hr hm); simp only [shareIn_mutBorrow, toFree?_do, Interp.layoutOf, ep, ec]; exact leR_ptr (leR_edit_none (ih4 ι w hr hm) (layout_eq_of_leR (ih3 ι w hr hm)).symm fun v hv => hm.le p2 v hv) (.inl rfl)
  case s_shrBorrow =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 ih3
    intro hwa hwb
    replace ih3 := ih3 (by wf_tac) (by wf_tac)
    subst p0 p1; intro ι w hr hm; have e := shapeOf_of_leR (ih3 ι w hr hm); rw [shareIn_shrBorrow', shareIn_shrBorrow']; simp only [toFree?_do, Interp.layoutOf, e]; exact leR_of_le (le_reader (ih3 ι w hr hm) fun u hu => hm.le p2 u hu)
  case s_resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 ih4 ih5
    intro hwa hwb
    replace ih4 := ih4 (by wf_tac) (by wf_tac)
    replace ih5 := ih5 (by wf_tac) (by wf_tac)
    subst p0 p1; intro ι w hr hm; have ep := shapeOf_of_leR (ih4 ι w hr hm); have ef := shapeOf_of_leR (ih5 ι w hr hm); simp only [shareIn_resBorrow, toFree?_do, Interp.layoutOf, ep, ef]; exact leR_ptr (leR_loan (leR_edit_none (ih4 ι w hr hm) (layout_eq_of_leR (ih5 ι w hr hm)).symm fun v hv => hm.le p3 v hv) fun v hv => hm.le p2 v hv) (.inl rfl)
  case s_resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 p3
    intro hwa hwb
    subst p0 p1; intro ι w hr hm; simp only [shareIn_resBorrow, shareIn_mutBorrow, toFree?_do]; exact leR_ptr (life_dead_leR (hm.dead p3)) (.inl rfl)
  case s_resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ p0 p1
    intro hwa hwb
    subst p0 p1; intro ι w hr hm; simp only [shareIn_resBorrow, shareIn_mutBorrow, toFree?_do]; exact leR_of_le (le_ptr (le_loan_iff.2 ⟨rfl, fun _ _ _ => le_refl _ _, fun _ _ _ _ ho => Chain.of_mem (le_refl _) (Share.duesUnder_self ho)⟩))
  case s_mutLoan =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 ih3
    intro hwa hwb
    replace ih3 := ih3 (by wf_tac) (by wf_tac)
    subst p0 p1; intro ι w hr hm; simp only [shareIn_mutLoan, toFree?_do]; exact leR_loan (ih3 ι w hr hm) fun v hv hb => hm.le p2 v hv hb
  case s_shrLoan =>
    intro _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 ih3
    intro hwa hwb
    replace ih3 := ih3 (by wf_tac) (by wf_tac)
    subst p0 p1; intro ι w hr hm; rw [shareIn_shrLoan', shareIn_shrLoan']; exact leR_trans show_leR (leR_trans (ih3 ι w hr hm) leR_show)
  case s_shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 ih4
    intro hwa hwb
    replace ih4 := ih4 (by wf_tac) (by wf_tac)
    subst p0; intro ι w hr hm; rw [shareIn_shrLoan']; exact leR_trans show_leR (ih4 ι w hr hm)
  case s_resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 p6 ih4 ih5 ih6
    intro hwa hwb
    replace ih4 := ih4 (by wf_tac) (by wf_tac)
    replace ih5 := ih5 (by wf_tac) (by wf_tac)
    replace ih6 := ih6 (by wf_tac) (by wf_tac)
    exact subR_resLoan p0 p1 p2 p3 ih4 ih5 ih6
  case s_resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 ih5
    intro hwa hwb
    subst p0 p1; intro ι w hr hm; rw [shareIn_resLoan p4.toShape]; simp only [shareIn_mutLoan, toFree?_do]; exact life_dead_leR (hm.dead p3)
  case s_resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5
    intro hwa hwb
    subst p0 p1; intro ι w hr hm; rw [shareIn_resLoan p5.toShape]; simp only [shareIn_mutLoan, toFree?_do]; exact leR_of_le (le_edit_dead (hm.dead p3) (le_refl _ _))
  case s_box =>
    intro _ _ _ _ _ _ _ p0 p1 p2 ih2
    intro hwa hwb
    replace ih2 := ih2 (by wf_tac) (by wf_tac)
    subst p0 p1; intro ι w hr hm; simp only [shareIn_box, shapeOf_of_leR (ih2 ι w hr hm)]; exact leR_ptr (ih2 ι w hr hm) (.inl (pinOf_shareIn _ _))
  case s_bot =>
    intro _ _ _ _ _ _ p0 p1 p2 p3 ih1
    intro hwa hwb
    subst p0; intro ι w hr hm; rw [shareIn_bot]; exact leR_empty (by rw [layout_shareIn]; exact layoutOf_eq p2.toShape.symm)
  case s_mutBorrowDeadRight =>
    intro _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 ih3
    intro hwa hwb
    exact subR_mutBorrowDeadRight p0 p2 p5
  case s_shrBorrowDeadRight =>
    intro _ _ _ _ _ _ _ p0 p1 p2 p3 p4 ih3
    intro hwa hwb
    exact subR_shrBorrowDeadRight p0 p2 p4
  case s_mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ p0 p1 p2 p3 ih3
    intro hwa hwb
    replace ih3 := ih3 (by wf_tac) (by wf_tac)
    subst p0; intro ι w hr hm; simp only [shareIn_mutLoan, toFree?_do]; exact leR_trans (life_dead_leR (hm.dead p2)) (ih3 ι w hr hm)
  case s_mutLoanRightForget =>
    intro _ _ _ _ _ _ _ p0 p1 p2 p3 ih2 ih3
    intro hwa hwb
    replace ih2 := ih2 (by wf_tac) (by wf_tac)
    subst p0; intro ι w hr hm; simp only [shareIn_mutLoan, toFree?_do]; exact leR_loan_right (fun u hu hu' => ih2 ι u hr (hm.killOpt hu hu')) (layout_eq_of_leR (ih2 ι _ hr (hm.killOpt Kill.le_kill Kill.dead_kill)))
  case s_mutLoanRight =>
    intro _ _ _ _ _ _ _ p0 p1 ih1
    intro hwa hwb
    replace ih1 := ih1 (by wf_tac) (by wf_tac)
    subst p0; intro ι w hr hm; simp only [shareIn_mutLoan, toFree?_do]; exact leR_loan_right (fun v hv _ => leR_mono (ih1 ι w hr hm) hv) (layout_eq_of_leR (ih1 ι w hr hm))
  case s_shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ p0 p1 p2 p3 ih3
    intro hwa hwb
    replace ih3 := ih3 (by wf_tac) (by wf_tac)
    subst p0; intro ι w hr hm; rw [shareIn_shrLoan']; exact leR_trans show_leR (ih3 ι w hr hm)
  case s_shrLoanRight =>
    intro _ _ _ _ _ _ _ p0 p1 ih1
    intro hwa hwb
    replace ih1 := ih1 (by wf_tac) (by wf_tac)
    subst p0; intro ι w hr hm; rw [shareIn_shrLoan']; exact leR_trans (ih1 ι w hr hm) leR_show
  case s_tuple =>
    intro _ _ _ _ _ _ _ p0 p1 p2 p3 ih3
    intro hwa hwb
    replace ih3 := fun k hk => ih3 k hk (by wf_tac) (by wf_tac)
    subst p0 p1; intro ι w hr hm; simp only [shareIn_tuple]; exact leR_tuple (forall₂_of_getElem (by simpa using p2) fun i h₁ h₂ => by simpa using ih3 i (by simpa using h₁) ι w hr hm)
  case s_adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 p6 ih6
    intro hwa hwb
    subst p0 p1
    have ha' := (Ty.WellFormed.adt_iff.1 hwa).2.1; have hb' := (Ty.WellFormed.adt_iff.1 hwb).2.1
    exact subR_adt hD p2 p3 p4 p5 (fun j hj => ih6 j hj (ha' _ (List.getElem_mem _)) (hb' _ (List.getElem_mem _)))
      hfin p6 hwa hwb
  case s_cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 ih5
    intro hwa hwb
    replace ih5 := fun k hk => ih5 k hk (by wf_tac) (by wf_tac)
    subst p0 p1; intro ι w hr hm; have hs' := shapes_ofI (ι := ι) (P := fun _ => True) p2 p3; simp only [shareIn_cons, hs']; exact leR_con (forall₂_of_getElem (by simpa using p4) fun i h₁ h₂ => by simpa using ih5 i (by simpa using h₁) ι w hr hm)
  case s_consAdt =>
    intro _ _ _ _ _ T T_d n αs' τs τs' υs σ p0 p1 p2 p3 p4 p5 p6 p7 hex0 p8 p9 p10 ih10 hwa hwb
    subst p0 p1 p8
    replace ih10 := fun k hk => ih10 k hk ((Ty.WellFormed.cons_iff.1 hwa).2.2 _ (List.getElem_mem hk)) (by
      have hk3 : k < (T_d.fieldTypes n αs' τs').length := by
        simpa [TypeDecl.fieldTypes, Constructor.types, ← p9] using hk
      simpa [TypeDecl.fieldTypes, Constructor.types] using TypeDecl.fieldTypes_wellFormed hD p2 hwb k hk3)
    intro ι w hr hm
    have hs' := shapes_ofI (ι := ι) (P := fun _ => True) p4 p6
    rw [shareIn_cons, hs']
    exact leR_trans (leR_con (forall₂_fields p9 fun k hk => ih10 k hk ι w hr hm))
      (leR_of_le (con_le_shareIn_adt0 hD p2 p7 p5 hex0))
  case s_adtStruct =>
    intro _ _ _ _ _ T T_d αs τs τs' υs σ p0 p1 p2 p3 p4 hex0 p5 p6 p7 p8 p9 p10 ih10 hwa hwb
    subst p0 p1 p8
    exact subR_adtStruct hD rfl rfl p2 p4 hex0 p5 p6 p7 rfl p9 fun k hk => ih10 k hk (by
      have hk3 : k < (T_d.fieldTypes 0 αs τs).length := by
        simpa [TypeDecl.fieldTypes, Constructor.types, ← p9] using hk
      simpa [TypeDecl.fieldTypes, Constructor.types] using TypeDecl.fieldTypes_wellFormed hD p2 hwa k hk3)
      ((Ty.WellFormed.cons_iff.1 hwb).2.2 _ (List.getElem_mem hk))
  case s_fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 ih14 ih15
    intro hwa hwb
    have fn : ∀ {x : Ty} {Γ γ n C τs τo}, Ty.replaceDead Γ γ x = .fnPtr n C τs τo → ∃ n C τs τo, x = .fnPtr n C τs τo :=
      fun {x} _ _ _ _ _ _ h => by cases x <;> simp [Ty.replaceDead, Ty.mapOptLifetimes] at h ⊢
    exact subR_fnPtr hD hfin (fn p2) (fn p3) (.fnPtr p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15) hwa
  case s_symbolicElim =>
    intro _ _ _ _ _ _ _ p0 p1 p2
    intro hwa hwb
    subst p0 p1; intro ι w _ _; exact leR_of_le (by simpa using symLeaf_le_val (w := w) (ι.sym _ _) _)
  case s_symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ p0 p1 p2 p3 ih3
    intro hwa hwb
    replace ih3 := ih3 (by wf_tac) (by wf_tac)
    exact subR_symbolicSubtype p0 p1 ih3
  case s_ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 ih2 ih3
    intro hwa hwb
    replace ih2 := ih2 (by wf_tac) (by wf_tac)
    replace ih3 := ih3 (by wf_tac) (by wf_tac)
    exact subR_ifThenElse p0 p1 ih2 ih3
  case s_variants =>
    intro _ _ _ _ _ T T_d τs τs' V V' σ p0 p1 hd hlenτ _ hcompτ _ _ hsub hlenυ _ hσ _ _ ih hwa hwb
    subst p0 p1 hσ
    have hwaV : ∀ n υs, Variants.lookup V n = some υs → ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := by
      cases hwa with | variants hv _ _ _ _ _ _ _ hw => cases hv; exact hw | _ => cases ‹_›
    have hwbV : ∀ n υs', Variants.lookup V' n = some υs' → ∀ k (hk : k < υs'.length), υs'[k].WellFormed D Δ := by
      cases hwb with | variants hv _ _ _ _ _ _ _ hw => cases hv; exact hw | _ => cases ‹_›
    intro ι w hr hm
    have hs' := shapes_ofI (ι := ι) (P := fun _ => True) hlenτ hcompτ
    rw [shareIn_variants, shareIn_variants, hs']
    refine variant_leR_variant fun a ha => ?_
    obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp ha
    have hne : Variants.lookup V' a.1 ≠ Option.none := hsub a.1 (by rw [hlu]; exact Option.some_ne_none _)
    obtain ⟨υs', hlu'⟩ := Option.ne_none_iff_exists'.mp hne
    refine ⟨(a.1, υs'.map (shareIn ι)), mem_shareVariants_iff.mpr ⟨υs', hlu', rfl⟩, rfl, ?_⟩
    rw [heq]
    refine forall₂_of_getElem (by simpa using hlenυ a.1 υs υs' ⟨hlu, hlu'⟩) fun k hk₁ hk₂ => ?_
    have hk : k < υs.length := by simpa using hk₁
    have hk' : k < υs'.length := by simpa using hk₂
    simp only [List.getElem_map]
    exact ih a.1 υs υs' ⟨hlu, hlu'⟩ k hk hk' (hwaV a.1 υs hlu k hk) (hwbV a.1 υs' hlu' k hk') ι w hr hm
  case s_consVariants =>
    intro _ _ _ _ _ T T_d n τs υs V p0 p1 _ _ hn hnone _ _
    subst p0 p1
    intro ι w _ _
    rw [shareIn_variants_singleton hn hnone]
    exact leR_refl _ _
  case s_variantsCons =>
    intro _ _ _ _ _ T T_d n τs τs' υs υs' V p0 p1 _ _ hlenτ hcompτ hn hnone hlenυ _ ih hwa hwb
    subst p0 p1
    have hwaV : ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := by
      cases hwa with | variants hv _ _ _ _ _ _ _ hw => cases hv; exact hw n υs hn | _ => cases ‹_›
    have hwbV := (Ty.WellFormed.cons_iff.1 hwb).2.2
    intro ι w hr hm
    have hs' := shapes_ofI (ι := ι) (P := fun _ => True) hlenτ hcompτ
    rw [shareIn_variants_singleton hn hnone, shareIn_cons, shareIn_cons, hs']
    exact leR_con (forall₂_of_getElem (by simpa using hlenυ) fun i h₁ h₂ => by
      have hi : i < υs.length := by simpa using h₁
      simpa using ih i hi (hwaV i hi) (hwbV _ (List.getElem_mem (hlenυ ▸ hi))) ι w hr hm)
  case s_variantsAdt =>
    intro _ _ _ _ _ T T_d αs' τs τs' V σ p0 p1 hd _ hlenτ harity hcompτ hVlen hex0 hσ hlenυ _ ih hwa hwb
    subst p0 p1 hσ
    have hwaV : ∀ n υs, Variants.lookup V n = some υs → ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := by
      cases hwa with | variants hv _ _ _ _ _ _ _ hw => cases hv; exact hw | _ => cases ‹_›
    intro ι w hr hm
    have hs' := shapes_ofI (ι := ι) (P := fun _ => True) hlenτ hcompτ
    rw [shareIn_variants, hs']
    refine leR_trans ?_ (leR_of_le (instAltsOf_le_shareIn_adt0 hD hd harity hex0))
    refine variant_leR_variant fun a ha => ?_
    obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp ha
    have hnlt : a.1 < T_d.constructors.length := hVlen ▸ Variants.lt_length_of_lookup hlu
    refine ⟨_, mem_instAltsOf hnlt hlu, rfl, ?_⟩
    rw [heq]
    refine forall₂_fields (hlenυ a.1 υs hlu) fun k hk => ?_
    have hkf : k < (T_d.ctor a.1).fields.length := (hlenυ a.1 υs hlu) ▸ hk
    have hk3 : k < (T_d.fieldTypes a.1 αs' τs').length := by
      simpa [TypeDecl.fieldTypes, Constructor.types] using hkf
    have hwf : (Ty.subst (T_d.substParams αs' τs') (T_d.ctor a.1).fields[k]).WellFormed D Δ := by
      simpa [TypeDecl.fieldTypes, Constructor.types] using TypeDecl.fieldTypes_wellFormed hD hd hwb k hk3
    exact ih a.1 υs hlu k hk hkf (hwaV a.1 υs hlu k hk) hwf ι w hr hm
  case s_sharedBot =>
    intro _ _ _ _ _ _ p0 p1 p2
    intro hwa hwb
    subst p1; intro ι w hr hm; rw [shareIn_bot]; exact leR_empty (by rw [layout_shareIn]; exact layoutOf_eq p2.toShape)
  case s_sharedMutBorrowDeadRight =>
    intro _ _ _ _ _ _ _ _ p0 p1 p2 p3
    intro hwa hwb
    exact subR_mutBorrowDeadRight p1 p2 p3
  case s_sharedShrBorrowDeadRight =>
    intro _ _ _ _ _ _ _ p0 p1 p2 p3
    intro hwa hwb
    exact subR_shrBorrowDeadRight p1 p2 p3
  case s_sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ p0 p1 p2 ih2
    intro hwa hwb
    replace ih2 := ih2 (by wf_tac) (by wf_tac)
    subst p1; intro ι w hr hm; simp only [shareIn_mutLoan, toFree?_do]; exact leR_loan_right (fun u hu hu' => ih2 ι u hr (hm.killOpt hu hu')) (layout_eq_of_leR (ih2 ι _ hr (hm.killOpt Kill.le_kill Kill.dead_kill)))
  case s_sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ p0 p1 p2 ih2
    intro hwa hwb
    replace ih2 := ih2 (by wf_tac) (by wf_tac)
    subst p1; intro ι w hr hm; rw [shareIn_shrLoan']; exact leR_trans show_leR (ih2 ι w hr hm)
  case s_sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 p6 p7 ih6 ih7
    intro hwa hwb
    replace ih6 := ih6 (by wf_tac) (by wf_tac)
    replace ih7 := ih7 (by wf_tac) (by wf_tac)
    exact subR_sharedResLoan p1 p2 p3 p4 p5 ih6 ih7
  case s_sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5
    intro hwa hwb
    subst p1 p2; intro ι w hr hm; rw [shareIn_resLoan p5.toShape]; simp only [shareIn_mutLoan, toFree?_do]; exact life_dead_leR (hm.dead p3)
  case v_covariant =>
    intro _ _ _ _ p0 ih0
    intro hwa hwb
    replace ih0 := ih0 (by wf_tac) (by wf_tac)
    exact ih0
  case v_contravariant =>
    intro _ _ _ _ p0 ih0
    intro hwa hwb
    replace ih0 := ih0 (by wf_tac) (by wf_tac)
    exact ih0
  case v_invariant =>
    intro _ _ _ _ p0 p1 ih0 ih1
    intro hwa hwb
    replace ih0 := ih0 (by wf_tac) (by wf_tac)
    replace ih1 := ih1 (by wf_tac) (by wf_tac)
    exact ⟨ih0, ih1⟩
  case f_subtype => intros; trivial
  case f_var => intros; trivial
  case f_box => intros; trivial
  case f_lit => intros; trivial
  case f_bot => intros; trivial
  case f_fnPtr => intros; trivial
  case f_tuple => intros; trivial
  case f_mutBorrow => intros; trivial
  case f_shrBorrow => intros; trivial
  case f_resBorrow => intros; trivial
  case f_mutLoan => intros; trivial
  case f_shrLoan => intros; trivial
  case f_resLoan => intros; trivial
  case f_adt => intros; trivial
  case f_cons => intros; trivial
  case f_struct => intros; trivial
  case f_symbolic => intros; trivial
  case f_ifThenElse => intros; trivial
  case f_variants => intros; trivial

theorem subtype_subR (hfin : Δ.names.Finite) {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Ty}
    (h : SubtypeM D Δ Γ Α m τ τ') (hw : τ.WellFormed D Δ) : SubR W A Γ τ τ' :=
  subtype_subR_wf hD hfin h hw (h.wf_fwd hD hw)

end BorrowCheck.BL.Sound
