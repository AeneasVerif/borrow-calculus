module

public import BorrowCheck.BL.Typing.RuleCallI
public import BorrowCheck.BL.Spec.FnServeCall
public import BorrowCheck.BL.Spec.FnInst
public import BorrowCheck.BL.Spec.FnRealize
public import BorrowCheck.BC.Proofs.HR.DeclExtend

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: closed type arguments of a generic item behind a pointer: their premises move between type-variable
    contexts. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock

theorem shape_subst_closed {τ : Ty} {D : DeclCtx} (hw : τ.WellFormed D .empty) (s : Subst) :
    (τ.subst s).shape = τ.shape := by
  have hcl := hw.allTypeVars_empty
  rw [Ty.shape_subst, shapeSubst_shape_congr τ (g := fun a => ((⟨some, Ty.var⟩ : Subst).tyVars a).shape)
    (by simp [hcl]), ← Ty.shape_subst, Ty.subst_id]

theorem _root_.BorrowCheck.BC.Ty.Moveable.closed {D : DeclCtx} {Δ Δ' : TyVarCtx} {τ : Ty} (h : τ.Moveable D Δ)
    (hw : τ.WellFormed D .empty) : τ.Moveable D Δ' := by
  induction h with
  | lit e => exact .lit e
  | var e _ => subst e; simp [TyVarCtx.empty] at hw
  | mutBorrow e => exact .mutBorrow e
  | shrBorrow e => exact .shrBorrow e
  | resBorrow e => exact .resBorrow e
  | box e => exact .box e
  | bot e => exact .bot e
  | fnPtr e => exact .fnPtr e
  | tuple e _ ih =>
    subst e; simp only [Ty.WellFormed.tuple_iff] at hw
    exact .tuple rfl fun i hi => ih i hi (hw _ (List.getElem_mem hi))
  | adt e hT hm hl _ ih =>
    subst e
    obtain ⟨-, hτs, -⟩ := Ty.WellFormed.adt_iff.1 hw
    exact .adt rfl hT hm hl fun j hj hc => ih j hj hc (hτs _ (List.getElem_mem hj))
  | cons e _ ih =>
    subst e
    obtain ⟨-, -, hυs⟩ := Ty.WellFormed.cons_iff.1 hw
    exact .cons rfl fun k hk => ih k hk (hυs _ (List.getElem_mem hk))
  | mutLoan e h₀ _ ih => subst e; simp only [Ty.WellFormed.mutLoan_iff] at hw; exact .mutLoan rfl h₀ (ih hw.1)
  | shrLoan e h₀ _ ih => subst e; simp only [Ty.WellFormed.shrLoan_iff] at hw; exact .shrLoan rfl h₀ (ih hw.1)
  | resLoan e h₀ h₁ _ ih =>
    subst e; simp only [Ty.WellFormed.resLoan_iff] at hw; exact .resLoan rfl h₀ h₁ (ih hw.2.2.2.2.1)
  | symbolic e => exact .symbolic e
  | ifThenElse e _ _ ih₀ ih₁ =>
    subst e; simp only [Ty.WellFormed.ifThenElse_iff] at hw; exact .ifThenElse rfl (ih₀ hw.2.1) (ih₁ hw.2.2)
  | variants e _ ih =>
    subst e
    have hV := (Ty.WellFormed.variants_inv hw).2
    exact .variants rfl fun n υs hlu k hk => ih n υs hlu k hk (hV n υs hlu k hk)

theorem _root_.BorrowCheck.BC.Copyable.closed {D : DeclCtx} {Δ Δ' : TyVarCtx} {τ : Ty} (h : Copyable D Δ τ)
    (hw : τ.WellFormed D .empty) : Copyable D Δ' τ := by
  induction h with
  | lit e => exact .lit e
  | var e _ => subst e; simp [TyVarCtx.empty] at hw
  | shrBorrow e => exact .shrBorrow e
  | shrLoan e _ ih => subst e; simp only [Ty.WellFormed.shrLoan_iff] at hw; exact .shrLoan rfl (ih hw.1)
  | tuple e _ ih =>
    subst e; simp only [Ty.WellFormed.tuple_iff] at hw
    exact .tuple rfl fun i hi => ih i hi (hw _ (List.getElem_mem hi))
  | symbolic e => exact .symbolic e
  | ifThenElse e _ _ ih₀ ih₁ =>
    subst e; simp only [Ty.WellFormed.ifThenElse_iff] at hw; exact .ifThenElse rfl (ih₀ hw.2.1) (ih₁ hw.2.2)
  | fnPtr e => exact .fnPtr e
  | adt e hT hC hl _ ih =>
    subst e
    obtain ⟨-, hτs, -⟩ := Ty.WellFormed.adt_iff.1 hw
    exact .adt rfl hT hC hl fun j hj hc => ih j hj hc (hτs _ (List.getElem_mem hj))
  | cons e _ ih =>
    subst e
    obtain ⟨-, -, hυs⟩ := Ty.WellFormed.cons_iff.1 hw
    exact .cons rfl fun k hk => ih k hk (hυs _ (List.getElem_mem hk))
  | variants e _ ih =>
    subst e
    have hV := (Ty.WellFormed.variants_inv hw).2
    exact .variants rfl fun n υs hlu k hk => ih n υs hlu k hk (hV n υs hlu k hk)

theorem instDecl_tyArg_mem (ns : List Lifetime) (vs : List String) (t : Ty) {a : String} (ha : a ∈ vs) :
    (instDecl ns vs).tyArg (vs.map fun _ => t) a = some t := by
  unfold TypeDecl.tyArg
  split
  · rename_i j hj
    obtain ⟨hlt, -, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
    simp only [instDecl, List.length_map] at hlt
    simp [List.getElem?_replicate, hlt]
  · rename_i hn
    exfalso
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := List.findIdx?_eq_none_iff.1 hn ⟨vs[i], .covariant⟩
      (by simp only [instDecl]; exact List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩)
    simp at this

theorem lftArg_map_ofOpt (T_d : TypeDecl) (αs : List (Option Lifetime)) (x : Lifetime) :
    T_d.lftArg (αs.map LftVar.ofOpt) x = LftVar.ofOpt (T_d.lftArg αs x) := by
  unfold TypeDecl.lftArg
  split
  · rename_i i _
    rw [List.getElem?_map]
    cases αs[i]? <;> rfl
  · rfl

/-- **Forgettability of a closed type moves between type-variable contexts**, when the forget bounds
    of the source are among finitely many names. -/
theorem _root_.BorrowCheck.BC.Forgettable.retarget {D : DeclCtx} (hD : D.WellFormed) {Δ Δ' : TyVarCtx}
    {Γ : LftCtx} {τ : Ty} (h : Forgettable D Δ Γ ∅ false τ) (hw : τ.WellFormed D .empty) {vs : List String}
    (hvs : ∀ a ∈ Δ.names, a ∈ vs) (hfv : ∀ a, TyVarForget Δ a → a ∈ vs) : Forgettable D Δ' Γ ∅ false τ := by
  classical
  set ns := Γ.live.toList ++ τ.fullLifetimes.toList with hns
  set ρs : List Ty := vs.map fun _ => .lit .bool with hρs
  have hS : SubstOk D Δ' Δ (instDecl ns vs) (ns.map some) ρs Γ Γ :=
    ⟨instDecl_lftSubstOk fun x hx => List.mem_append_left _ (Finset.mem_toList.2 hx),
      fun a ha => by rw [instDecl_tyArg_mem ns vs _ (hfv a ha)]; exact .lit rfl,
      by simp [instDecl, hρs],
      fun v hv => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hv; exact .lit rfl,
      fun a ha => .inl (by simp [instDecl, TypeDecl.boundTypeVars, hvs a ha])⟩
  have hwΔ : τ.WellFormed D Δ := Ty.WellFormed.names_mono (fun a ha => by simp [TyVarCtx.empty] at ha) τ hw
  have hf := Forgettable.substDeclCS_empty hD h Γ hS hwΔ
  have e : τ.substDecl (instDecl ns vs) ((ns.map some).map LftVar.ofOpt) ρs = τ := by
    rw [← Ty.subst_substParams,
      Ty.subst_congr_vars τ (σ := (instDecl ns vs).substParams (ns.map some) ρs)
        (σ' := (instDecl ns vs).substParams (ns.map some) []) rfl
        (by simp [hw.allTypeVars_empty]),
      Ty.subst_substParams]
    refine Ty.substDecl_eq_self (by simp [LftVar.ofOpt, Function.comp_def, LftVar.shift]) ?_ τ fun x hx => ?_
    · intro a; unfold TypeDecl.tyArg; split <;> simp
    · rw [lftArg_map_ofOpt, instDecl_lftArg, if_pos (List.mem_append_right _ (Finset.mem_toList.2 hx))]; rfl
  rwa [e] at hf

theorem AgreeI.subst_congr {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {ι : Interp CAtom} {σ σ' : Subst} {F : Iface}
    (h : AgreeI D Δ ι σ F) (hs : ∀ a ∈ Δ.names, (σ'.tyVars a).shape = (σ.tyVars a).shape)
    (hg : ∀ a ∈ Δ.names, (σ'.tyVars a).WellFormed D .empty) : AgreeI D Δ ι σ' F :=
  { h with shape := fun a ha => (h.shape a ha).trans (hs a ha).symm, ground := hg }

end BorrowCheck.BL.RulesI

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC

theorem shape_subst_params {f_d : FunDecl} (hnd : f_d.typeVars.Nodup) {τs₁ τs₂ : List Ty}
    (h₁ : τs₁.length = f_d.typeVars.length) (hs : τs₁.map Ty.shape = τs₂.map Ty.shape) {τ : Ty}
    (hτ : ∀ a ∈ τ.allTypeVars, a ∈ f_d.typeVars) (αs αs' : List (Option Lifetime)) :
    (τ.subst (f_d.substParams αs τs₁)).shape = (τ.subst (f_d.substParams αs' τs₂)).shape := by
  have h₂ : τs₂.length = f_d.typeVars.length := by
    have := congrArg List.length hs; simp only [List.length_map] at this; omega
  rw [Ty.shape_subst, Ty.shape_subst]
  refine shapeSubst_shape_congr τ fun a ha => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hτ a ha)
  rw [callSubst_tyVars_get hnd h₁ hi, callSubst_tyVars_get hnd h₂ hi]
  have := congrArg (·[i]?) hs
  simpa [List.getElem?_map, List.getElem?_eq_getElem (h₁ ▸ hi), List.getElem?_eq_getElem (h₂ ▸ hi)] using this

end BorrowCheck.BL.RulesI
