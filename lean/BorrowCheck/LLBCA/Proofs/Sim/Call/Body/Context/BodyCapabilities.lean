module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPathWellFormed
public import BorrowCheck.LLBCA.Proofs.RenSubst
import all BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private bcCopy_wf_shape bcCopy_closed bcVariants_lookup_back bcVariants_pointwise_forall
  from BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand

/-- Pointwise choice over the present fields of a set of variants: a witness for every
    field of `V` related to the matching field of `V'` assembles into a set of variants
    with the same constructors as `V`. -/
private theorem variants_choose {V V' : List (Option (List BC.Ty))}
    {R : BC.Ty → BC.Ty → BC.Ty → Prop}
    (h : ∀ n υs υs', BC.Variants.lookup V n = some υs ∧ BC.Variants.lookup V' n = some υs' →
      ∀ k (hk : k < υs.length) (hk' : k < υs'.length), ∃ a, R υs[k] υs'[k] a) :
    ∃ W : List (Option (List BC.Ty)), W.length = V.length ∧
      (∀ n, BC.Variants.lookup W n = none ↔ BC.Variants.lookup V n = none) ∧
      (∀ n υs ws, BC.Variants.lookup V n = some υs ∧ BC.Variants.lookup W n = some ws →
        ws.length = υs.length) ∧
      (∀ n υs υs' ws, BC.Variants.lookup V n = some υs ∧ BC.Variants.lookup V' n = some υs' ∧
        BC.Variants.lookup W n = some ws →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length) (hk'' : k < ws.length),
          R υs[k] υs'[k] ws[k]) := by
  classical
  let pick : Nat → List BC.Ty → Nat → BC.Ty := fun n υs k =>
    if hx : ∃ a υs', BC.Variants.lookup V' n = some υs' ∧
        ∃ (hk : k < υs.length) (hk' : k < υs'.length), R υs[k] υs'[k] a then hx.choose
    else .tuple []
  let W := V.mapIdx fun n x => x.map fun υs => (List.range υs.length).map (pick n υs)
  have hlook : ∀ n, BC.Variants.lookup W n =
      (BC.Variants.lookup V n).map fun υs => (List.range υs.length).map (pick n υs) := by
    intro n
    simp only [BC.Variants.lookup, W, List.getElem?_mapIdx]
    cases V[n]? with
    | none => rfl
    | some x =>
        cases x with
        | none => rfl
        | some υs => rfl
  refine ⟨W, by simp [W], fun n => ?_, fun n υs ws hn => ?_, fun n υs υs' ws hn k hk hk' hk'' => ?_⟩
  · rw [hlook]
    simp
  · obtain ⟨h₁, h₂⟩ := hn
    rw [hlook, h₁] at h₂
    cases h₂
    simp
  · obtain ⟨h₁, h₂, h₃⟩ := hn
    rw [hlook, h₁] at h₃
    cases h₃
    have hx : ∃ a υs'', BC.Variants.lookup V' n = some υs'' ∧
        ∃ (hk : k < υs.length) (hk' : k < υs''.length), R υs[k] υs''[k] a := by
      obtain ⟨a, ha⟩ := h n υs υs' ⟨h₁, h₂⟩ k hk hk'
      exact ⟨a, υs', h₂, hk, hk', ha⟩
    simp only [List.getElem_map, List.getElem_range, pick, dif_pos hx]
    obtain ⟨υs'', h₂', hk₁, hk₂, hR⟩ := hx.choose_spec
    rw [h₂] at h₂'
    cases h₂'
    exact hR

theorem moveable_subst {D : BC.DeclCtx} {Δ Δ' : BC.TyVarCtx} {σ : BC.RenSubst}
    (hvars : ∀ a, BC.TyVarMove Δ a → (σ.applyTy a).Moveable D Δ') :
    ∀ {v : BC.Ty}, v.Moveable D Δ → (v.subst σ).Moveable D Δ' := by
  intro v h
  induction h with
  | lit hv => subst hv; simp only [BC.Ty.subst]; exact .lit rfl
  | var hv ha =>
      subst hv
      simpa only [BC.Ty.subst, BC.RenSubst.toSubst_ty, BC.RenSubst.applyTy] using hvars _ ha
  | symbolic hv => subst hv; simp only [BC.Ty.subst]; exact .symbolic rfl
  | mutBorrow hv =>
      subst hv
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind]
      exact .mutBorrow rfl
  | shrBorrow hv =>
      subst hv
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind]
      exact .shrBorrow rfl
  | resBorrow hv =>
      subst hv
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind]
      exact .resBorrow rfl
  | box hv => subst hv; simp only [BC.Ty.subst]; exact .box rfl
  | bot hv => subst hv; simp only [BC.Ty.subst]; exact .bot rfl
  | fnPtr hv => subst hv; simp only [BC.Ty.subst]; exact .fnPtr rfl
  | ifThenElse hv _ _ ih₀ ih₁ =>
      subst hv
      simp only [BC.Ty.subst]
      exact .ifThenElse rfl ih₀ ih₁
  | tuple hv _ ih =>
      subst hv
      simp only [BC.Ty.subst]
      refine .tuple rfl fun i hi => ?_
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | cons hv _ ih =>
      subst hv
      simp only [BC.Ty.subst]
      refine .cons rfl fun k hk => ?_
      simpa only [List.getElem_map] using ih k (by simpa only [List.length_map] using hk)
  | adt hv hd hm hlen _ ih =>
      subst hv
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, map_ofOpt_rename]
      refine .adt rfl hd hm (by simpa only [List.length_map] using hlen) fun j hj hC => ?_
      have hj' := hj
      simp only [List.length_map] at hj'
      simpa only [List.getElem_map] using ih j hj' hC
  | @mutLoan _ α τ hv hα _ ih =>
      subst hv
      cases α with
      | none =>
          simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind, Option.map_none]
          exact .mutLoan (α := none) rfl rfl ih
      | some a => cases hα
  | @shrLoan _ α τ hv hα _ ih =>
      subst hv
      cases α with
      | none =>
          simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind, Option.map_none]
          exact .shrLoan (α := none) rfl rfl ih
      | some a => cases hα
  | @resLoan _ α β τ_p τ_c τ_f hv hα hβ _ ih =>
      subst hv
      cases α with
      | none =>
          cases β with
          | none =>
              simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind, Option.map_none]
              exact .resLoan (α := none) (β := none) rfl rfl rfl ih
          | some b => cases hβ
      | some a => cases hα
  | variants hv _ ih =>
      subst hv
      rw [BC.Ty.subst_variants]
      refine .variants rfl fun n υs hn k hk => ?_
      obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hn
      have hk' : k < υs₀.length := by simpa using hk
      simpa only [List.getElem_map] using ih n υs₀ h₀ k hk'

theorem callee_moveable_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {τs : List BC.Ty} {v : BC.Ty}
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hargs : ∀ j τ, τs[j]? = some τ → f_d.varIsMove j = true → τ.Moveable D Δ)
    (h : v.Moveable D f_d.tyVarCtx) : (v.subst σ).Moveable D Δ := by
  apply moveable_subst ?_ h
  intro a ha
  simp only [BC.TyVarMove, BC.FunDecl.tyVarCtx, Set.mem_ofPred_eq] at ha
  rcases ha with ⟨i, hi, hm, he⟩ | ⟨i, hi, hc, he⟩ | ⟨i, hi, hf, he⟩
  · injection he with hn hc
    have hget := hσ i _ (List.getElem?_eq_getElem hi)
    rw [← hn] at hget
    exact hargs i _ hget hm
  · have hcap := congrArg BC.TyVarConstraint.capability he
    cases hcap
  · have hcap := congrArg BC.TyVarConstraint.capability he
    cases hcap

theorem copyable_subst {D : BC.DeclCtx} {Δ Δ' : BC.TyVarCtx} {σ : BC.RenSubst}
    (hvars : ∀ a, BC.TyVarCopy Δ a → BC.Copyable D Δ' (σ.applyTy a)) :
    ∀ {v : BC.Ty}, BC.Copyable D Δ v → BC.Copyable D Δ' (v.subst σ) := by
  intro v h
  induction h with
  | lit hv => subst hv; simp only [BC.Ty.subst]; exact .lit rfl
  | var hv ha =>
      subst hv
      simpa only [BC.Ty.subst, BC.RenSubst.toSubst_ty, BC.RenSubst.applyTy] using hvars _ ha
  | shrBorrow hv =>
      subst hv
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, Option.map_some]
      exact .shrBorrow rfl
  | tuple hv _ ih =>
      subst hv
      simp only [BC.Ty.subst]
      refine .tuple rfl fun i hi => ?_
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | shrLoan hv _ ih =>
      subst hv
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind]
      exact .shrLoan rfl ih
  | symbolic hv => subst hv; simp only [BC.Ty.subst]; exact .symbolic rfl
  | ifThenElse hv _ _ ih₀ ih₁ =>
      subst hv
      simp only [BC.Ty.subst]
      exact .ifThenElse rfl ih₀ ih₁
  | fnPtr hv => subst hv; simp only [BC.Ty.subst]; exact .fnPtr rfl
  | @adt _ T T_d C αs τs hv hd hC hlen _ ih =>
      subst hv
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, map_ofOpt_rename]
      refine .adt (αs := αs.map σ.lft) (τs := τs.map (BC.Ty.subst σ)) ?_ hd hC
        (by simpa only [List.length_map] using hlen) fun j hj hCj => ?_
      · simp only [List.map_map, Function.comp_def, Option.map_some]
      · have hj' := hj
        simp only [List.length_map] at hj'
        simpa only [List.getElem_map] using ih j hj' hCj
  | cons hv _ ih =>
      subst hv
      simp only [BC.Ty.subst]
      refine .cons rfl fun k hk => ?_
      simpa only [List.getElem_map] using ih k (by simpa only [List.length_map] using hk)
  | variants hv _ ih =>
      subst hv
      rw [BC.Ty.subst_variants]
      refine .variants rfl fun n υs hn k hk => ?_
      obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hn
      have hk' : k < υs₀.length := by simpa using hk
      simpa only [List.getElem_map] using ih n υs₀ h₀ k hk'

/-- A copy-selected type variable of a callee is instantiated by a type argument
whose copy clause is set. -/
private theorem callee_copy_selected {f_d : BC.FunDecl} {σ : BC.RenSubst}
    {τs : List BC.Ty}
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    {a : String} (ha : BC.TyVarCopy f_d.tyVarCtx a) :
    ∃ j, τs[j]? = some (σ.applyTy a) ∧ f_d.varIsCopy j = true := by
  simp only [BC.TyVarCopy, BC.FunDecl.tyVarCtx, Set.mem_ofPred_eq] at ha
  rcases ha with ⟨i, hi, hm, he⟩ | ⟨i, hi, hc, he⟩ | ⟨i, hi, hf, he⟩
  · have hcap := congrArg BC.TyVarConstraint.capability he
    cases hcap
  · injection he with hn _
    have hget := hσ i _ (List.getElem?_eq_getElem hi)
    rw [← hn] at hget
    exact ⟨i, hget, hc⟩
  · have hcap := congrArg BC.TyVarConstraint.capability he
    cases hcap

/-- A callee's copyability, instantiated at the call's type arguments: the
copy-selected arguments are copyable (the copy-clause premise of `Eval-Call`). -/
theorem callee_copyable_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {σ : BC.RenSubst} {τs : List BC.Ty} {v : BC.Ty}
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hargs : ∀ j τ, τs[j]? = some τ → f_d.varIsCopy j = true → BC.Copyable D Δ τ)
    (h : BC.Copyable D f_d.tyVarCtx v) :
    BC.Copyable D Δ (v.subst σ) := by
  refine copyable_subst (fun a ha => ?_) h
  obtain ⟨j, hj, hc⟩ := callee_copy_selected hσ ha
  exact hargs j _ hj hc

private theorem copy_wellFormed_compat {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {v v' : BC.Ty} (h : BC.Copy D Δ v v') :
    v.WellFormedV D Δ → v'.WellFormedV D Δ ∧ BC.Compat D v v' := by
  induction h with
  | lit hv ho | symbolic hv ho | var hv ho hc | shrBorrow hv ho | fnPtr hv ho =>
      subst hv; subst ho
      exact fun hw => ⟨hw, .refl⟩
  | ifThenElse hv ho h₀ h₁ ih₀ ih₁ =>
      subst hv; subst ho
      intro hw
      have hw := BC.Ty.WellFormedV.ifThenElse_iff.mp hw
      obtain ⟨hw₀, hc₀⟩ := ih₀ hw.2.1
      obtain ⟨hw₁, hc₁⟩ := ih₁ hw.2.2
      refine ⟨BC.Ty.WellFormedV.ifThenElse_iff.mpr
        ⟨hc₀.symm.trans (hw.1.trans hc₁), hw₀, hw₁⟩, ?_⟩
      exact (BC.Compat.ifThenElse rfl hc₀ (hw.1.symm.trans hc₀)).trans
        (BC.Compat.ifThenElse rfl (.refl)
          (hc₁.symm.trans (hw.1.symm.trans hc₀))).symm
  | tuple hv ho hlen hs ih =>
      subst hv; subst ho
      intro hw
      have hw := BC.Ty.WellFormedV.tuple_iff.mp hw
      constructor
      · refine BC.Ty.WellFormedV.tuple_iff.mpr ?_
        intro τ hτ
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
        exact (ih i (by omega) (hw _ (List.getElem_mem (by omega)))).1
      · exact .tuple rfl rfl hlen
          (fun i hi => (ih i hi (hw _ (List.getElem_mem hi))).2)
  | shrLoan hv hs ih =>
      subst hv
      intro hw
      obtain ⟨hw', hc⟩ := ih (BC.Ty.WellFormedV.shrLoan_iff.mp hw).1
      exact ⟨hw', .shrLoan rfl hc⟩
  | adt hv ho _ _ _ _ =>
      subst hv; subst ho
      exact fun hw => ⟨hw, .refl⟩
  | @cons _ _ T n τs υs υs' hv ho hlen hs ih =>
      subst hv; subst ho
      intro hw
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hn, hlenf, hcompat⟩, hυs⟩ :=
        BC.Ty.WellFormedV.cons_iff.mp hw
      have hresults := fun k (hk : k < υs.length) => ih k hk (hυs _ (List.getElem_mem hk))
      have hcompat' : ∀ k (hk : k < (T_d.fieldTypes n
          (List.replicate T_d.lifetimes.length none) τs).length) (hk' : k < υs'.length),
          BC.Compat D (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs)[k]
            υs'[k] := by
        intro k hk hk'
        exact (hcompat k hk (by omega)).trans (hresults k (by omega)).2
      refine ⟨BC.Ty.WellFormedV.cons_iff.mpr ⟨hτs, ⟨T_d, hd, hlenτ, hn, by omega,
        hcompat'⟩, ?_⟩, ?_⟩
      · intro w hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        exact (hresults i (by omega)).1
      · have hfold : ∀ (ws : List BC.Ty) (hlw : ws.length = (T_d.fieldTypes n
            (List.replicate T_d.lifetimes.length none) τs).length),
            (∀ k (hk : k < (T_d.fieldTypes n
              (List.replicate T_d.lifetimes.length none) τs).length) (hk' : k < ws.length),
              BC.Compat D (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs)[k]
                ws[k]) →
            BC.Compat D (.cons T n τs ws)
              (.adt T ((List.replicate T_d.lifetimes.length none).map BC.LftVar.ofOpt) τs) := by
          intro ws hlw hws
          exact .consAdtOld rfl rfl hd (by simp) rfl (fun j _ => .refl) hn rfl hlw
            (fun k hk => (hws k (by omega) hk).symm) hlenτ.symm
        exact (hfold υs (by omega) hcompat).trans (hfold υs' (by omega) hcompat').symm
  | @variants a b T τs V V' hv ho hlen hnone hlens hcs =>
      intro hw
      have hc : BC.Copy D Δ a b := .variants hv ho hlen hnone hlens hcs
      obtain ⟨hwl, hsh⟩ := bcCopy_wf_shape hc hw.2 hw.1
      have hcl := bcCopy_closed hc hw.1
      exact ⟨⟨hcl, hwl⟩, BC.Compat.ofShapeRec hw.2 hwl hw.1 hcl hsh.symm⟩

theorem copy_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {v v' : BC.Ty} (h : BC.Copy D Δ v v') :
    v.WellFormedV D Δ → v'.WellFormedV D Δ :=
  fun hw => (copy_wellFormed_compat h hw).1

/-- A copy is a subtype of its source, in every context, enclosing shared-loan set and
    mode: `Copy-SharedLoan` strips a shared loan, which `Subtype-SharedLoan-Right` adds
    back; every other rule keeps the type or proceeds componentwise. -/
theorem copy_subtypeM {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v v' : BC.Ty}
    (h : BC.Copy D Δ v v') : v.WellFormedL D Δ →
    ∀ (Δ' : BC.TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet) (m : BC.SubtypeMode),
      BC.SubtypeM D Δ' Γ Α m v' v := by
  induction h with
  | lit hv ho =>
      subst hv; subst ho
      intro hw Δ' Γ Α m
      exact .refl
  | var hv ho hc =>
      subst hv; subst ho
      intro hw Δ' Γ Α m
      exact .refl
  | shrBorrow hv ho =>
      subst hv; subst ho
      intro hw Δ' Γ Α m
      exact .refl
  | tuple hv ho hlen hs ih =>
      subst hv; subst ho
      intro hw Δ' Γ Α m
      exact .tuple rfl rfl hlen.symm fun i hi => ih i (by omega)
        (BC.Ty.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by omega))) Δ' Γ Α m
  | shrLoan hv hs ih =>
      subst hv
      intro hw Δ' Γ Α m
      exact .shrLoanRightOld rfl rfl (ih (BC.Ty.WellFormedL.shrLoan_iff.mp hw) Δ' Γ _ m)
  | symbolic hv ho =>
      subst hv; subst ho
      intro hw Δ' Γ Α m
      exact .refl
  | ifThenElse hv ho h₀ h₁ ih₀ ih₁ =>
      subst hv; subst ho
      intro hw Δ' Γ Α m
      obtain ⟨-, hw₀, hw₁⟩ := BC.Ty.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hw₀ Δ' Γ Α m) (ih₁ hw₁ Δ' Γ Α m)
  | fnPtr hv ho =>
      subst hv; subst ho
      intro hw Δ' Γ Α m
      exact .refl
  | adt hv ho hd hC hlen hargs =>
      subst hv; subst ho
      intro hw Δ' Γ Α m
      exact .refl
  | cons hv ho hlen hs ih =>
      subst hv; subst ho
      intro hw Δ' Γ Α m
      obtain ⟨-, -, hυs⟩ := BC.Ty.WellFormedL.cons_iff.mp hw
      exact .cons rfl rfl rfl (fun j _ => .refl) hlen.symm
        fun k hk => ih k (by omega) (hυs _ (List.getElem_mem (by omega))) Δ' Γ Α m
  | @variants a b T τs V V' hv ho hlen hnone hlens hcs ih =>
      subst hv; subst ho
      intro hw Δ' Γ Α m
      obtain ⟨-, ⟨T_d, hd, hlenτ, hV, -, -⟩, hυs⟩ := BC.Ty.WellFormedL.variants_iff.mp hw
      by_cases hne : ∃ n, BC.Variants.lookup V' n ≠ none
      case neg =>
        obtain rfl := BC.Variants.eq_of_empty hlen.symm (fun n => (hnone n).symm) hne
        exact .refl
      refine .variants rfl rfl hd rfl hlenτ.symm (fun j _ => .refl) hlen.symm hV.symm hne
        (fun n hn' hn => hn' ((hnone n).mp hn))
        (fun n υs' υs h => (hlens n υs υs' ⟨h.2, h.1⟩).symm)
        (fun n υs' υs h k hk' hk => ih n υs υs' ⟨h.2, h.1⟩ k hk hk'
          (hυs υs (BC.Variants.lookup_mem h.2) _ (List.getElem_mem hk)) Δ' Γ Α m) rfl
        (fun n υs h => ?_) (fun n υs h => ?_)
      · rw [(hnone n).mpr h.1] at h
        cases h.2
      · rw [(hnone n).mpr h.1] at h
        cases h.2

/-- Every copyable type has a copy. -/
theorem Copyable.exists_copy {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ : BC.Ty}
    (h : BC.Copyable D Δ τ) : ∃ τ', BC.Copy D Δ τ τ' := by
  induction h with
  | lit hv =>
      subst hv
      exact ⟨_, .lit rfl rfl⟩
  | var hv hc =>
      subst hv
      exact ⟨_, .var rfl rfl hc⟩
  | shrBorrow hv =>
      subst hv
      exact ⟨_, .shrBorrow rfl rfl⟩
  | @tuple _ τs hv hs ih =>
      subst hv
      classical
      let τs' : List BC.Ty := List.ofFn fun i : Fin τs.length => (ih i.val i.isLt).choose
      exact ⟨.tuple τs', .tuple rfl rfl (by simp [τs']) fun i hi => by
        simpa [τs'] using (ih i hi).choose_spec⟩
  | shrLoan hv hs ih =>
      subst hv
      obtain ⟨τ', hτ'⟩ := ih
      exact ⟨τ', .shrLoan rfl hτ'⟩
  | symbolic hv =>
      subst hv
      exact ⟨_, .symbolic rfl rfl⟩
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      obtain ⟨τ'₀, h'₀⟩ := ih₀
      obtain ⟨τ'₁, h'₁⟩ := ih₁
      exact ⟨_, .ifThenElse rfl rfl h'₀ h'₁⟩
  | fnPtr hv =>
      subst hv
      exact ⟨_, .fnPtr rfl rfl⟩
  | adt hv hd hC hlen hargs =>
      subst hv
      exact ⟨_, .adt rfl rfl hd hC hlen hargs⟩
  | @cons _ T n τs υs hv hs ih =>
      subst hv
      classical
      let υs' : List BC.Ty := List.ofFn fun i : Fin υs.length => (ih i.val i.isLt).choose
      exact ⟨.cons T n τs υs', .cons rfl rfl (by simp [υs']) fun i hi => by
        simpa [υs'] using (ih i hi).choose_spec⟩
  | @variants v T τs V hv hs ih =>
      subst hv
      obtain ⟨W, hWlen, hWnone, hWlens, hW⟩ := variants_choose (V' := V)
        (R := fun υ _ a => BC.Copy D Δ υ a) (fun n υs υs' h k hk hk' => ih n υs h.1 k hk)
      exact ⟨.variants T τs W, .variants rfl rfl hWlen.symm (fun n => (hWnone n).symm)
        (fun n υs ws h => (hWlens n υs ws h).symm)
        (fun n υs ws h k hk hk' => hW n υs υs ws ⟨h.1, h.1, h.2⟩ k hk hk hk')⟩

/-- `CopyApprox D Δ Γ τ_a τ_i`: the value `τ_a` is `τ_i` in which some components were
    replaced by a copy of themselves. This proof-only relation relates the result of an
    instantiated operand to the instantiation of the generic result: a callee copying a
    value of a copy-selected type variable `a` gets `a`, while the instantiated copy of
    `σ(a)` is `copy(σ(a))`, which may have lost shared loans. A copied component is
    valid in `Γ`, so that the loans re-added by subtyping are valid. -/
inductive CopyApprox (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) :
    BC.Ty → BC.Ty → Prop where
  | refl {τ_a τ_i : BC.Ty} : τ_a = τ_i → CopyApprox D Δ Γ τ_a τ_i
  | copy {τ_a τ_i : BC.Ty} :
      BC.Copy D Δ τ_i τ_a → τ_i.ValidLifetimes Γ → CopyApprox D Δ Γ τ_a τ_i
  | tuple {τ_a τ_i : BC.Ty} {τs_a τs_i : List BC.Ty} :
      τ_a = .tuple τs_a → τ_i = .tuple τs_i →
      (hlen : τs_a.length = τs_i.length) →
      (∀ k (hk : k < τs_a.length), CopyApprox D Δ Γ τs_a[k] τs_i[k]) →
      CopyApprox D Δ Γ τ_a τ_i
  | box {τ_a τ_i υ_a υ_i : BC.Ty} :
      τ_a = .box υ_a → τ_i = .box υ_i → CopyApprox D Δ Γ υ_a υ_i →
      CopyApprox D Δ Γ τ_a τ_i
  | cons {τ_a τ_i : BC.Ty} {T : String} {n : Nat} {τs υs_a υs_i : List BC.Ty} :
      τ_a = .cons T n τs υs_a → τ_i = .cons T n τs υs_i →
      (hlen : υs_a.length = υs_i.length) →
      (∀ k (hk : k < υs_a.length), CopyApprox D Δ Γ υs_a[k] υs_i[k]) →
      CopyApprox D Δ Γ τ_a τ_i
  | ifThenElse {τ_a τ_i τ₀_a τ₁_a τ₀_i τ₁_i : BC.Ty} {s : SymbolicId} :
      τ_a = .ifThenElse s τ₀_a τ₁_a → τ_i = .ifThenElse s τ₀_i τ₁_i →
      CopyApprox D Δ Γ τ₀_a τ₀_i → CopyApprox D Δ Γ τ₁_a τ₁_i →
      CopyApprox D Δ Γ τ_a τ_i
  | variants {τ_a τ_i : BC.Ty} {T : String} {τs : List BC.Ty}
      {V_a V_i : List (Option (List BC.Ty))} :
      τ_a = .variants T τs V_a → τ_i = .variants T τs V_i →
      V_a.length = V_i.length →
      (∀ n, BC.Variants.lookup V_a n = none ↔ BC.Variants.lookup V_i n = none) →
      (∀ n υs_a υs_i, BC.Variants.lookup V_a n = some υs_a ∧
        BC.Variants.lookup V_i n = some υs_i → υs_a.length = υs_i.length) →
      (∀ n υs_a υs_i, BC.Variants.lookup V_a n = some υs_a ∧
        BC.Variants.lookup V_i n = some υs_i →
        ∀ k (hk : k < υs_a.length) (hk' : k < υs_i.length), CopyApprox D Δ Γ υs_a[k] υs_i[k]) →
      CopyApprox D Δ Γ τ_a τ_i

theorem CopyApprox.subtypeM {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ_a τ_i : BC.Ty} (h : CopyApprox D Δ Γ τ_a τ_i) : τ_i.WellFormedL D Δ →
    ∀ (Δ' : BC.TyVarCtx) (Γ' : BC.LftCtx) (Α : BC.LftSet) (m : BC.SubtypeMode),
      BC.SubtypeM D Δ' Γ' Α m τ_a τ_i := by
  induction h with
  | refl he =>
      subst he
      intro hw Δ' Γ' Α m
      exact .refl
  | copy hc hv =>
      intro hw Δ' Γ' Α m
      exact copy_subtypeM hc hw Δ' Γ' Α m
  | tuple ha hi hlen hs ih =>
      subst ha; subst hi
      intro hw Δ' Γ' Α m
      exact .tuple rfl rfl hlen fun k hk => ih k hk
        (BC.Ty.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by omega))) Δ' Γ' Α m
  | box ha hi hs ih =>
      subst ha; subst hi
      intro hw Δ' Γ' Α m
      exact .box rfl rfl (ih (BC.Ty.WellFormedL.box_iff.mp hw) Δ' Γ' Α m)
  | cons ha hi hlen hs ih =>
      subst ha; subst hi
      intro hw Δ' Γ' Α m
      obtain ⟨-, -, hυs⟩ := BC.Ty.WellFormedL.cons_iff.mp hw
      exact .cons rfl rfl rfl (fun j _ => .refl) hlen fun k hk => ih k hk
        (hυs _ (List.getElem_mem (by omega))) Δ' Γ' Α m
  | ifThenElse ha hi h₀ h₁ ih₀ ih₁ =>
      subst ha; subst hi
      intro hw Δ' Γ' Α m
      obtain ⟨-, hw₀, hw₁⟩ := BC.Ty.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hw₀ Δ' Γ' Α m) (ih₁ hw₁ Δ' Γ' Α m)
  | @variants τ_a τ_i T τs V_a V_i ha hi hlen hnone hlens hs ih =>
      subst ha; subst hi
      intro hw Δ' Γ' Α m
      obtain ⟨-, ⟨T_d, hd, hlenτ, hV, -, -⟩, hυs⟩ := BC.Ty.WellFormedL.variants_iff.mp hw
      by_cases hne : ∃ n, BC.Variants.lookup V_a n ≠ none
      case neg =>
        obtain rfl := BC.Variants.eq_of_empty hlen hnone hne
        exact .refl
      refine .variants rfl rfl hd rfl hlenτ.symm (fun j _ => .refl) hlen hV.symm hne
        (fun n hn hn' => hn ((hnone n).mpr hn')) hlens
        (fun n υs_a υs_i h k hk hk' => ih n υs_a υs_i h k hk hk'
          (hυs υs_i (BC.Variants.lookup_mem h.2) _ (List.getElem_mem hk')) Δ' Γ' Α m) rfl
        (fun n υs h => ?_) (fun n υs h => ?_)
      · rw [(hnone n).mp h.1] at h
        cases h.2
      · rw [(hnone n).mp h.1] at h
        cases h.2

/-- Validity transfers from an approximation to the approximated value: the copied
    components are valid by construction. -/
theorem CopyApprox.allValid {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ_a τ_i : BC.Ty} (h : CopyApprox D Δ Γ τ_a τ_i) :
    τ_a.ValidLifetimes Γ → τ_i.ValidLifetimes Γ := by
  induction h with
  | refl he =>
      subst he
      exact id
  | copy hc hv =>
      exact fun _ => hv
  | tuple ha hi hlen hs ih =>
      subst ha; subst hi
      intro hw
      rw [BC.Ty.ValidLifetimes_tuple] at hw ⊢
      intro τ hτ
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
      exact ih k (by omega) (hw _ (List.getElem_mem _))
  | box ha hi hs ih =>
      subst ha; subst hi
      intro hw
      exact BC.Ty.ValidLifetimes_box.mpr (ih (BC.Ty.ValidLifetimes_box.mp hw))
  | cons ha hi hlen hs ih =>
      subst ha; subst hi
      intro hw
      rw [BC.Ty.ValidLifetimes_cons] at hw ⊢
      intro τ hτ
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
      exact ih k (by omega) (hw _ (List.getElem_mem _))
  | ifThenElse ha hi h₀ h₁ ih₀ ih₁ =>
      subst ha; subst hi
      intro hw
      have hw' := BC.Ty.ValidLifetimes_ifThenElse.mp hw
      exact BC.Ty.ValidLifetimes_ifThenElse.mpr ⟨ih₀ hw'.1, ih₁ hw'.2⟩
  | variants ha hi hlen hnone hlens hs ih =>
      subst ha; subst hi
      intro hw
      rw [BC.Ty.ValidLifetimes_variants] at hw ⊢
      exact bcVariants_pointwise_forall (P := fun υ => υ.ValidLifetimes Γ)
        (R := fun a b => a.ValidLifetimes Γ → b.ValidLifetimes Γ)
        hnone hlens ih (fun _ _ h ha => h ha) hw

/-- A literal type is only approximated by itself (its copy is itself). -/
theorem CopyApprox.eq_lit {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ_a : BC.Ty} {l : BC.Literal.Ty} (h : CopyApprox D Δ Γ τ_a (.lit l)) :
    τ_a = .lit l := by
  cases h with
  | refl he => exact he
  | copy hc hv =>
      cases hc with
      | lit hv ho =>
          cases hv
          exact ho
      | var hv | shrBorrow hv | tuple hv | shrLoan hv | symbolic hv | ifThenElse hv
      | fnPtr hv | adt hv | cons hv | variants hv => cases hv
  | tuple ha hi | box ha hi | cons ha hi | ifThenElse ha hi | variants ha hi => cases hi

/-- A function-pointer type is only approximated by itself (its copy is itself). -/
theorem CopyApprox.eq_fnPtr {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ_a : BC.Ty} {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Ty}
    {τ : BC.Ty} (h : CopyApprox D Δ Γ τ_a (.fnPtr n C τs τ)) :
    τ_a = .fnPtr n C τs τ := by
  cases h with
  | refl he => exact he
  | copy hc hv =>
      cases hc with
      | fnPtr hv ho =>
          cases hv
          exact ho
      | lit hv | var hv | shrBorrow hv | tuple hv | shrLoan hv | symbolic hv
      | ifThenElse hv | adt hv | cons hv | variants hv => cases hv
  | tuple ha hi | box ha hi | cons ha hi | ifThenElse ha hi | variants ha hi => cases hi

/-- The copy judgement under a substitution whose copy-selected type variables are
    instantiated by copyable types valid in `Γ`: the instantiated copy exists and
    approximates the instantiation of the generic copy (`Copy-Var` gives `a`, while
    `σ(a)` is copied to `copy(σ(a))`). -/
theorem copy_subst_approx {D : BC.DeclCtx} {Δ Δ' : BC.TyVarCtx} {Γ : BC.LftCtx}
    {σ : BC.RenSubst}
    (hvars : ∀ a, BC.TyVarCopy Δ a → BC.Copyable D Δ' (σ.applyTy a))
    (hvalid : ∀ a, BC.TyVarCopy Δ a → (σ.applyTy a).ValidLifetimes Γ) :
    ∀ {v v' : BC.Ty}, BC.Copy D Δ v v' →
      ∃ v_a, BC.Copy D Δ' (v.subst σ) v_a ∧ CopyApprox D Δ' Γ v_a (v'.subst σ) := by
  intro v v' h
  induction h with
  | lit hv ho =>
      subst hv; subst ho
      simp only [BC.Ty.subst]
      exact ⟨_, .lit rfl rfl, .refl rfl⟩
  | @var _ _ name hv ho hc =>
      subst hv; subst ho
      have he : (BC.Ty.var name).subst σ = σ.applyTy name := by
        simp only [BC.Ty.subst, BC.RenSubst.toSubst_ty]
      rw [he]
      obtain ⟨τ', hτ'⟩ := Copyable.exists_copy (hvars _ hc)
      exact ⟨τ', hτ', .copy hτ' (hvalid _ hc)⟩
  | shrBorrow hv ho =>
      subst hv; subst ho
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, Option.map_some]
      exact ⟨_, .shrBorrow rfl rfl, .refl rfl⟩
  | @tuple _ _ τs τs' hv ho hlen hs ih =>
      subst hv; subst ho
      classical
      let τs_a : List BC.Ty :=
        List.ofFn fun i : Fin τs.length => (ih i.val i.isLt).choose
      simp only [BC.Ty.subst]
      refine ⟨.tuple τs_a, .tuple rfl rfl (by simp [τs_a]) fun i hi => ?_,
        .tuple rfl rfl (by simp [τs_a, hlen]) fun k hk => ?_⟩
      · have hi' : i < τs.length := by simpa using hi
        simpa [τs_a] using (ih i hi').choose_spec.1
      · have hk' : k < τs.length := by simpa [τs_a] using hk
        simpa [τs_a] using (ih k hk').choose_spec.2
  | shrLoan hv hs ih =>
      subst hv
      obtain ⟨v_a, hc, ha⟩ := ih
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind]
      exact ⟨v_a, .shrLoan rfl hc, ha⟩
  | symbolic hv ho =>
      subst hv; subst ho
      simp only [BC.Ty.subst]
      exact ⟨_, .symbolic rfl rfl, .refl rfl⟩
  | ifThenElse hv ho h₀ h₁ ih₀ ih₁ =>
      subst hv; subst ho
      obtain ⟨v₀, hc₀, ha₀⟩ := ih₀
      obtain ⟨v₁, hc₁, ha₁⟩ := ih₁
      simp only [BC.Ty.subst]
      exact ⟨_, .ifThenElse rfl rfl hc₀ hc₁, .ifThenElse rfl rfl ha₀ ha₁⟩
  | fnPtr hv ho =>
      subst hv; subst ho
      simp only [BC.Ty.subst]
      exact ⟨_, .fnPtr rfl rfl, .refl rfl⟩
  | @adt _ _ T T_d C αs τs hv ho hd hC hlen hargs =>
      subst hv; subst ho
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, map_ofOpt_rename]
      have hαs : ((αs.map Option.some).map (Option.map σ.lft)).map BC.LftVar.ofOpt =
          ((αs.map σ.lft).map Option.some).map BC.LftVar.ofOpt := by
        simp only [List.map_map, Function.comp_def, Option.map_some]
      rw [hαs]
      refine ⟨_, .adt rfl rfl hd hC (by simpa only [List.length_map] using hlen)
        fun j hj hCj => ?_, .refl rfl⟩
      have hj' := hj
      simp only [List.length_map] at hj'
      simpa only [List.getElem_map] using copyable_subst hvars (hargs j hj' hCj)
  | @cons _ _ T n τs υs υs' hv ho hlen hs ih =>
      subst hv; subst ho
      classical
      let υs_a : List BC.Ty :=
        List.ofFn fun i : Fin υs.length => (ih i.val i.isLt).choose
      simp only [BC.Ty.subst]
      refine ⟨.cons T n (τs.map (BC.Ty.subst σ)) υs_a,
        .cons rfl rfl (by simp [υs_a]) fun i hi => ?_,
        .cons rfl rfl (by simp [υs_a, hlen]) fun k hk => ?_⟩
      · have hi' : i < υs.length := by simpa using hi
        simpa [υs_a] using (ih i hi').choose_spec.1
      · have hk' : k < υs.length := by simpa [υs_a] using hk
        simpa [υs_a] using (ih k hk').choose_spec.2
  | @variants _ _ T τs V V' hv ho hlen hnone hlens hc ih =>
      subst hv; subst ho
      obtain ⟨W, hWlen, hWnone, hWlens, hW⟩ := variants_choose
        (R := fun υ υ' a => BC.Copy D Δ' (υ.subst σ) a ∧ CopyApprox D Δ' Γ a (υ'.subst σ)) ih
      have hback : ∀ n υs, BC.Variants.lookup V n = some υs →
          ∃ υs', BC.Variants.lookup V' n = some υs' :=
        fun n υs h => bcVariants_lookup_back (fun m => (hnone m).symm) h
      rw [BC.Ty.subst_variants, BC.Ty.subst_variants]
      refine ⟨.variants T (τs.map (BC.Ty.subst σ)) W,
        .variants rfl rfl (by simp [hWlen]) (fun n => ?_) (fun n x ws h => ?_)
          (fun n x ws h k hk hk' => ?_),
        .variants rfl rfl (by simp [hWlen, hlen]) (fun n => ?_) (fun n ws y h => ?_)
          (fun n ws y h k hk hk' => ?_)⟩
      · rw [BC.Variants.lookup_map_optMap_eq_none]
        exact (hWnone n).symm
      · obtain ⟨υs, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h.1
        rw [List.length_map]
        exact (hWlens n υs ws ⟨h₀, h.2⟩).symm
      · obtain ⟨υs, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h.1
        obtain ⟨υs', h₁⟩ := hback n υs h₀
        have hk₀ : k < υs.length := by simpa using hk
        have hl := hlens n υs υs' ⟨h₀, h₁⟩
        simpa only [List.getElem_map] using
          (hW n υs υs' ws ⟨h₀, h₁, h.2⟩ k hk₀ (by omega) hk').1
      · rw [BC.Variants.lookup_map_optMap_eq_none]
        exact (hWnone n).trans (hnone n)
      · obtain ⟨υs', h₁, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h.2
        obtain ⟨υs, h₀⟩ := bcVariants_lookup_back hnone h₁
        rw [List.length_map, hWlens n υs ws ⟨h₀, h.1⟩]
        exact hlens n υs υs' ⟨h₀, h₁⟩
      · obtain ⟨υs', h₁, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h.2
        obtain ⟨υs, h₀⟩ := bcVariants_lookup_back hnone h₁
        have hk₁ : k < υs'.length := by simpa using hk'
        have hl := hlens n υs υs' ⟨h₀, h₁⟩
        simpa only [List.getElem_map] using
          (hW n υs υs' ws ⟨h₀, h₁, h.1⟩ k (by omega) hk₁ hk).2

/-- An approximation of a well-formed value is well formed and compatible with it. -/
theorem CopyApprox.wellFormed_compat {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ_a τ_i : BC.Ty} (h : CopyApprox D Δ Γ τ_a τ_i) :
    τ_i.WellFormedV D Δ → τ_a.WellFormedV D Δ ∧ BC.Compat D τ_i τ_a := by
  induction h with
  | refl he =>
      subst he
      exact fun hw => ⟨hw, .refl⟩
  | copy hc hv =>
      exact copy_wellFormed_compat hc
  | tuple ha hi hlen hs ih =>
      subst ha; subst hi
      intro hw
      have hw := BC.Ty.WellFormedV.tuple_iff.mp hw
      constructor
      · refine BC.Ty.WellFormedV.tuple_iff.mpr ?_
        intro τ hτ
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hτ
        exact (ih k hk (hw _ (List.getElem_mem (by omega)))).1
      · exact .tuple rfl rfl hlen.symm
          (fun k hk => (ih k (by omega) (hw _ (List.getElem_mem hk))).2)
  | box ha hi hs ih =>
      subst ha; subst hi
      intro hw
      obtain ⟨hw', hc⟩ := ih (BC.Ty.WellFormedV.box_iff.mp hw)
      exact ⟨BC.Ty.WellFormedV.box_iff.mpr hw', .box rfl rfl hc⟩
  | @cons _ _ T n τs υs_a υs_i ha hi hlen hs ih =>
      subst ha; subst hi
      intro hw
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hn, hlenf, hcompat⟩, hυs⟩ :=
        BC.Ty.WellFormedV.cons_iff.mp hw
      have hresults := fun k (hk : k < υs_a.length) =>
        ih k hk (hυs _ (List.getElem_mem (by omega)))
      have hcompat' : ∀ k (hk : k < (T_d.fieldTypes n
          (List.replicate T_d.lifetimes.length none) τs).length) (hk' : k < υs_a.length),
          BC.Compat D (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs)[k]
            υs_a[k] := by
        intro k hk hk'
        exact (hcompat k hk (by omega)).trans (hresults k hk').2
      refine ⟨BC.Ty.WellFormedV.cons_iff.mpr ⟨hτs, ⟨T_d, hd, hlenτ, hn, by omega,
        hcompat'⟩, ?_⟩, ?_⟩
      · intro w hm
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
        exact (hresults k hk).1
      · have hfold : ∀ (ws : List BC.Ty) (hlw : ws.length = (T_d.fieldTypes n
            (List.replicate T_d.lifetimes.length none) τs).length),
            (∀ k (hk : k < (T_d.fieldTypes n
              (List.replicate T_d.lifetimes.length none) τs).length) (hk' : k < ws.length),
              BC.Compat D (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs)[k]
                ws[k]) →
            BC.Compat D (.cons T n τs ws)
              (.adt T ((List.replicate T_d.lifetimes.length none).map BC.LftVar.ofOpt) τs) := by
          intro ws hlw hws
          exact .consAdtOld rfl rfl hd (by simp) rfl (fun j _ => .refl) hn rfl hlw
            (fun k hk => (hws k (by omega) hk).symm) hlenτ.symm
        exact (hfold υs_i (by omega) hcompat).trans (hfold υs_a (by omega) hcompat').symm
  | @variants τ_a τ_i T τs V_a V_i ha hi hlen hnone hlens hs ih =>
      subst ha; subst hi
      intro hw
      obtain ⟨hcl, hwl⟩ := hw
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hV, hne, hfl, hcompat⟩, hυs⟩ :=
        BC.Ty.WellFormedL.variants_iff.mp hwl
      have hcls := BC.Variants.LC_iff.mp hcl.2
      have hres : ∀ n υs_a υs_i, BC.Variants.lookup V_a n = some υs_a ∧
          BC.Variants.lookup V_i n = some υs_i →
          ∀ k (hk : k < υs_a.length) (hk' : k < υs_i.length),
            υs_a[k].WellFormedV D Δ ∧ BC.Compat D υs_i[k] υs_a[k] :=
        fun n υs_a υs_i h k hk hk' => ih n υs_a υs_i h k hk hk'
          ⟨hcls υs_i (BC.Variants.lookup_mem h.2) _ (List.getElem_mem hk'),
            hυs υs_i (BC.Variants.lookup_mem h.2) _ (List.getElem_mem hk')⟩
      have hback : ∀ n υs, BC.Variants.lookup V_a n = some υs →
          ∃ υs', BC.Variants.lookup V_i n = some υs' :=
        fun n υs h => bcVariants_lookup_back (fun m => (hnone m).symm) h
      have hfield : ∀ υs, some υs ∈ V_a → ∀ υ ∈ υs, υ.WellFormedV D Δ := by
        intro υs hm υ hυ
        obtain ⟨n, hn⟩ := BC.Variants.exists_lookup_of_mem hm
        obtain ⟨υs_i, hn'⟩ := hback n υs hn
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
        have hl := hlens n υs υs_i ⟨hn, hn'⟩
        exact (hres n υs υs_i ⟨hn, hn'⟩ k hk (by omega)).1
      have hwl' : (BC.Ty.variants T τs V_a).WellFormedL D Δ := by
        refine BC.Ty.WellFormedL.variants_iff.mpr ⟨hτs, ⟨T_d, hd, hlenτ, by omega,
          BC.Variants.exists_ne_none_of_none_iff (fun m => (hnone m).symm) hne,
          fun n υs hn => ?_, fun n υs hn k hk hk' => ?_⟩,
          fun υs hm υ hυ => (hfield υs hm υ hυ).toL⟩
        · obtain ⟨υs_i, hn'⟩ := hback n υs hn
          rw [hfl n υs_i hn', hlens n υs υs_i ⟨hn, hn'⟩]
        · obtain ⟨υs_i, hn'⟩ := hback n υs hn
          have hl := hlens n υs υs_i ⟨hn, hn'⟩
          have hfl' := hfl n υs_i hn'
          exact (hcompat n υs_i hn' k (by omega) hk').trans
            (hres n υs υs_i ⟨hn, hn'⟩ k hk (by omega)).2
      refine ⟨⟨⟨hcl.1, BC.Variants.LC_iff.mpr fun υs hm υ hυ => (hfield υs hm υ hυ).closed⟩,
        hwl'⟩, ?_⟩
      by_cases hne : ∃ n, BC.Variants.lookup V_a n ≠ none
      case neg =>
        obtain rfl := BC.Variants.eq_of_empty hlen hnone hne
        exact .refl
      refine (BC.Compat.variants_of_fields hwl hlen (fun n υs hn => ?_) hne).symm
      obtain ⟨υs_i, hn'⟩ := hback n υs hn
      exact ⟨υs_i, hn', hlens n υs υs_i ⟨hn, hn'⟩,
        fun k hk hk' => (hres n υs υs_i ⟨hn, hn'⟩ k hk hk').2.symm⟩
  | ifThenElse ha hi h₀ h₁ ih₀ ih₁ =>
      subst ha; subst hi
      intro hw
      have hw := BC.Ty.WellFormedV.ifThenElse_iff.mp hw
      obtain ⟨hw₀, hc₀⟩ := ih₀ hw.2.1
      obtain ⟨hw₁, hc₁⟩ := ih₁ hw.2.2
      refine ⟨BC.Ty.WellFormedV.ifThenElse_iff.mpr
        ⟨hc₀.symm.trans (hw.1.trans hc₁), hw₀, hw₁⟩, ?_⟩
      exact (BC.Compat.ifThenElse rfl hc₀ (hw.1.symm.trans hc₀)).trans
        (BC.Compat.ifThenElse rfl (.refl)
          (hc₁.symm.trans (hw.1.symm.trans hc₀))).symm

/-- A callee's copy judgement, instantiated at the call's type arguments: the
copy-selected arguments are copyable (the copy-clause premise of `Eval-Call`) and valid,
so the instantiated copy exists and approximates the instantiated generic copy. -/
theorem callee_copy_subst_approx {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {τs : List BC.Ty} {v v' : BC.Ty}
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hargs : ∀ j τ, τs[j]? = some τ → f_d.varIsCopy j = true → BC.Copyable D Δ τ)
    (hvalid : ∀ j τ, τs[j]? = some τ → f_d.varIsCopy j = true → τ.ValidLifetimes Γ)
    (h : BC.Copy D f_d.tyVarCtx v v') :
    ∃ v_a, BC.Copy D Δ (v.subst σ) v_a ∧ CopyApprox D Δ Γ v_a (v'.subst σ) := by
  refine copy_subst_approx (fun a ha => ?_) (fun a ha => ?_) h
  · obtain ⟨j, hj, hc⟩ := callee_copy_selected hσ ha
    exact hargs j _ hj hc
  · obtain ⟨j, hj, hc⟩ := callee_copy_selected hσ ha
    exact hvalid j _ hj hc

private theorem forall_mem_set_of {β : Type} {P : β → Prop} {l : List β} {i : Nat}
    {a b : β} (h : ∀ x ∈ l.set i a, P x) (hab : P a → P b) : ∀ x ∈ l.set i b, P x := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj' : j < l.length := by simpa only [List.length_set] using hj
  by_cases he : i = j
  · subst j
    simp only [List.getElem_set_self]
    apply hab
    have hm : (l.set i a)[i]'(by simpa only [List.length_set] using hj') ∈ l.set i a :=
      List.getElem_mem _
    simpa only [List.getElem_set_self] using h _ hm
  · have hm : (l.set i a)[j]'(by simpa only [List.length_set] using hj') ∈ l.set i a :=
      List.getElem_mem _
    have hp := h _ hm
    simp only [List.getElem_set_ne he] at hp ⊢
    exact hp

/-- Writing a subtype at a path gives a subtype of the written value (every rule involved
    is covariant in the written component), and validity transfers from the subtype to
    the supertype as soon as it transfers for the written component. -/
theorem write_subtype_new {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {v new out new' : BC.Ty} {P : BC.PathElems} (hw : BC.Ty.Write v P new out)
    (hn : ∀ (Α : BC.LftSet) (m : BC.SubtypeMode), BC.SubtypeM D Δ Γ Α m new' new)
    (hval : new'.ValidLifetimes Γ → new.ValidLifetimes Γ) :
    ∃ out', BC.Ty.Write v P new' out' ∧
      (∀ (Α : BC.LftSet) (m : BC.SubtypeMode), BC.SubtypeM D Δ Γ Α m out' out) ∧
      (out'.ValidLifetimes Γ → out.ValidLifetimes Γ) := by
  induction hw with
  | empty hp ho =>
      subst ho
      exact ⟨_, .emptyOld hp rfl, hn, hval⟩
  | derefBox hv hp ho hw ih =>
      subst ho
      obtain ⟨out', hw', hs, hv'⟩ := ih hn hval
      refine ⟨_, .derefBox hv hp rfl hw', fun Α m => .box rfl rfl (hs Α m), fun h => ?_⟩
      exact BC.Ty.ValidLifetimes_box.mpr (hv' (BC.Ty.ValidLifetimes_box.mp h))
  | mutBorrow hv hp ho hw ih =>
      subst ho
      obtain ⟨out', hw', hs, hv'⟩ := ih hn hval
      refine ⟨_, .mutBorrow hv hp rfl hw',
        fun Α m => .mutBorrow rfl rfl (.refl) (.refl) (hs _ m), fun h => ?_⟩
      obtain ⟨hα, hp', hc⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp h
      exact BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨hα, hp', hv' hc⟩
  | shrBorrow hv hp ho hw ih =>
      subst ho
      obtain ⟨out', hw', hs, hv'⟩ := ih hn hval
      refine ⟨_, .shrBorrow hv hp rfl hw',
        fun Α m => .shrBorrow rfl rfl (.refl) (hs _ _), fun h => ?_⟩
      obtain ⟨hα, hc⟩ := BC.Ty.ValidLifetimes_shrBorrow.mp h
      exact BC.Ty.ValidLifetimes_shrBorrow.mpr ⟨hα, hv' hc⟩
  | mutLoan hv hp ho hw ih =>
      subst ho
      obtain ⟨out', hw', hs, hv'⟩ := ih hn hval
      refine ⟨_, .mutLoan hv hp rfl hw',
        fun Α m => .mutLoan rfl rfl (.refl) (hs Α m), fun h => ?_⟩
      obtain ⟨hα, hc⟩ := BC.Ty.ValidLifetimes_mutLoan.mp h
      exact BC.Ty.ValidLifetimes_mutLoan.mpr ⟨hα, hv' hc⟩
  | shrLoan hv hp ho hw ih =>
      subst ho
      obtain ⟨out', hw', hs, hv'⟩ := ih hn hval
      refine ⟨_, .shrLoan hv hp rfl hw',
        fun Α m => .shrLoan rfl rfl (.refl) (hs _ m), fun h => ?_⟩
      obtain ⟨hα, hc⟩ := BC.Ty.ValidLifetimes_shrLoan.mp h
      exact BC.Ty.ValidLifetimes_shrLoan.mpr ⟨hα, hv' hc⟩
  | resLoan hv hp ho hw ih =>
      subst ho
      obtain ⟨out', hw', hs, hv'⟩ := ih hn hval
      refine ⟨_, .resLoan hv hp rfl hw',
        fun Α m => .resLoan rfl rfl (.refl) (.refl) (.refl) (hs _ m) (.refl),
        fun h => ?_⟩
      obtain ⟨hα, hβ, hp', hc, hf⟩ := BC.Ty.ValidLifetimes_resLoan.mp h
      exact BC.Ty.ValidLifetimes_resLoan.mpr ⟨hα, hβ, hp', hv' hc, hf⟩
  | @fieldTuple _ _ _ τ τ' τs i _ _ hv hg hp ho hw ih =>
      subst ho
      obtain ⟨out', hw', hs, hv'⟩ := ih hn hval
      refine ⟨_, .fieldTupleOld hv hg hp rfl hw',
        fun Α m => .tuple rfl rfl (by simp only [List.length_set]) fun k hk => ?_,
        fun h => ?_⟩
      · by_cases he : i = k
        · subst k
          simp only [List.getElem_set_self]
          exact hs Α m
        · simp only [List.getElem_set_ne he]
          exact .refl
      · rw [BC.Ty.ValidLifetimes_tuple] at h ⊢
        exact forall_mem_set_of h hv'
  | @fieldCons _ _ _ υ_f υ' T n τs υs f _ _ hv hg hp ho hw ih =>
      subst ho
      obtain ⟨out', hw', hs, hv'⟩ := ih hn hval
      refine ⟨_, .fieldConsOld hv hg hp rfl hw',
        fun Α m => .cons rfl rfl rfl (fun j _ => .refl) (by simp only [List.length_set])
          fun k hk => ?_,
        fun h => ?_⟩
      · by_cases he : f = k
        · subst k
          simp only [List.getElem_set_self]
          exact hs Α m
        · simp only [List.getElem_set_ne he]
          exact .refl
      · rw [BC.Ty.ValidLifetimes_cons] at h ⊢
        exact forall_mem_set_of h hv'

/-- Environment form of `write_subtype_new`. -/
theorem envWrite_subtype_new {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω_n : BC.Env} {π : BC.Path} {new new' : BC.Ty} (hw : BC.Env.Write Ω π new Ω_n)
    (hn : ∀ (Α : BC.LftSet) (m : BC.SubtypeMode), BC.SubtypeM D Δ Γ Α m new' new)
    (hval : new'.ValidLifetimes Γ → new.ValidLifetimes Γ) :
    ∃ Ω', BC.Env.Write Ω π new' Ω' ∧ BC.Env.Subtype D Δ Γ Ω' Ω_n ∧
      (BC.Env.ValidLifetimes Γ Ω' → BC.Env.ValidLifetimes Γ Ω_n) := by
  cases hw with
  | @base τ τ_n hl hwrite ho =>
      subst ho
      obtain ⟨out', hw', hs, hv'⟩ := write_subtype_new hwrite hn hval
      refine ⟨_, .baseOld hl hw' rfl, ?_, ?_⟩
      · rw [BC.Env.Subtype.iff_forall₂]
        unfold BC.Env.update
        cases hg : Ω.bindings[π.pos]? with
        | none =>
            apply List.forall₂_same.mpr
            intro p hp
            exact ⟨rfl, .refl⟩
        | some b =>
            obtain ⟨x, w⟩ := b
            simp only
            apply List.forall₂_of_length_eq_of_get
            · simp only [List.length_set]
            · intro j hj hj'
              simp only [List.get_eq_getElem]
              by_cases he : π.pos = j
              · subst j
                simp only [List.getElem_set_self]
                exact ⟨trivial, hs ∅ .regular⟩
              · simp only [List.getElem_set_ne he]
                exact ⟨trivial, .refl⟩
      · intro h'
        have h : ∀ p ∈ (Ω.update π.pos out').bindings, p.2.ValidLifetimes Γ :=
          fun p hp => h' p.1 p.2 hp
        suffices hs : ∀ p ∈ (Ω.update π.pos τ_n).bindings, p.2.ValidLifetimes Γ from
          fun x τ hp => hs (x, τ) hp
        unfold BC.Env.update at h ⊢
        cases hg : Ω.bindings[π.pos]? with
        | none =>
            simp only [hg] at h ⊢
            exact h
        | some b =>
            obtain ⟨x, w⟩ := b
            simp only [hg] at h ⊢
            exact forall_mem_set_of (P := fun p : String × BC.Ty => p.2.ValidLifetimes Γ)
              h hv'

end BorrowCheck.LLBCA.Call

end
