module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsPlace
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve
public import BorrowCheck.Tactics.Termination
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

theorem InitialViews.toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} {τ : BC.Ty}
    (h : InitialViews D Δ Γ v w) (ht : v.toBC = τ) : w.toBC = τ :=
  h.toBC_eq.trans ht

theorem InitialViews.compatType_exact {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} {τ : BC.Ty}
    (h : InitialViews D Δ Γ v w) (ht : CompatType D v τ) : CompatType D w τ := by
  simpa only [CompatType, h.toBC_eq] using ht

/-- Initial-view changes preserve ordinary typing even in killed contexts:
    the exact converted type is unchanged. -/
theorem InitialViews.hasType_exact {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Α : BC.LftSet} {v w : Value} {τ : BC.Ty}
    (h : InitialViews D Δ Γ v w) (ht : HasType D Δ Γ' Α v τ) : HasType D Δ Γ' Α w τ := by
  simpa only [HasType, h.toBC_eq] using ht

/-- Structural forgettability is unchanged by initial-only preparation,
    including retained values and named-variable forget constraints. -/
theorem InitialViews.forgettable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_s Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {v w : Value}
    (h : InitialViews D Δ Γ_s v w) (hf : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ Α inside w := by
  cases hf with
  | resLoan hv ht hc hf =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .resLoan rfl (hr.hasType_exact ht) (hr.forgettable hc) hf
  | resBorrow hv hf =>
      subst v
      rw [h.invert]
      exact .resBorrow rfl hf
  | cyclicResLoan hv hf =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .cyclicResLoan rfl hf
  | cyclicResBorrow hv hf =>
      subst v
      rw [h.invert]
      exact .cyclicResBorrow rfl hf
  | activatedResLoan hv hf hc =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .activatedResLoan rfl hf (hr.forgettable hc)
  | activatedResBorrow hv hf hc =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .activatedResBorrow rfl hf (hr.forgettable hc)
  | var hv hx =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .var rfl hx
  | lit hv =>
      subst v
      rw [h.invert]
      exact .lit rfl
  | fnPtr hv =>
      subst v
      rw [h.invert]
      exact .fnPtr rfl
  | tuple hv hf =>
      rename_i vs
      subst v
      obtain ⟨ds, rfl, hr⟩ := h.invert
      have hlen := hr.forall₂.length_eq
      refine .tuple rfl ?_
      intro i hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem (show i < vs.length by omega))
      exact (hr.forall₂.get (by omega) hi).forgettable (hf i (by omega))
  | mutBorrow hv hs hf =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .mutBorrow rfl (by simpa only [hr.toBC_eq] using hs) (hr.forgettable hf)
  | @deadMutBorrow _ Α inside v β τ_p_0 τ_p τ_c_0 τ_c ov hv hf =>
      subst v
      cases ov with
      | none =>
          rw [h.invert]
          exact .deadMutBorrow rfl hf
      | some c =>
          obtain ⟨d, rfl, hr⟩ := h.invert
          exact .deadMutBorrow rfl hf
  | mutLoan hv hf =>
      subst v
      rw [h.invert]
      exact .mutLoan rfl hf
  | cyclicMutLoan hv hf =>
      subst v
      rw [h.invert]
      exact .cyclicMutLoan rfl hf
  | cyclicMutBorrow hv hs hf =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .cyclicMutBorrow rfl hs (hr.forgettable hf)
  | pinnedMutBorrow hv hs hf =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .pinnedMutBorrow rfl hs (hr.forgettable hf)
  | virtualMutLoan hv hloan hf =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .virtualMutLoan rfl hloan (hr.forgettable hf)
  | fakeMutLoan hv hi hf =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .fakeMutLoan rfl hi (hr.forgettable hf)
  | shrLoan hv hi hf =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .shrLoan rfl hi (hr.forgettable hf)
  | shrBorrow hv =>
      subst v
      obtain ⟨σ₀, rfl, hs⟩ := h.invert
      exact .shrBorrow rfl
  | @deadShrBorrow _ Α inside v β τ c ov hv =>
      subst v
      cases ov with
      | none =>
          rw [h.invert]
          exact .deadShrBorrow rfl
      | some c =>
          obtain ⟨d, rfl, hr⟩ := h.invert
          exact .deadShrBorrow rfl
  | box hv hf =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .box rfl (hr.forgettable hf)
  | adt hv hT hα hτ hc hlen hfold hΓh hf =>
      rename_i vs _ _ _ _
      subst v
      obtain ⟨ds, rfl, hr⟩ := h.invert
      have hlen' := hr.forall₂.length_eq
      refine .adt rfl hT hα hτ hc (hlen'.symm.trans hlen) hfold hΓh ?_
      intro i hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem (show i < vs.length by omega))
      exact (hr.forall₂.get (by omega) hi).forgettable (hf i (by omega))
  | @variants _ Α inside v T n τs vs V hv hf hbc =>
      subst v
      obtain ⟨ds, rfl, hr⟩ := h.invert
      have hlen' := hr.forall₂.length_eq
      refine .variants rfl (fun i hi => ?_) hbc
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem (show i < vs.length by omega))
      exact (hr.forall₂.get (by omega) hi).forgettable (hf i (by omega))
  | bot hv =>
      rename_i c τ
      subst v
      cases c with
      | none =>
          rw [h.invert]
          exact .bot rfl
      | some c =>
          obtain ⟨d, rfl, hr⟩ := h.invert
          exact .bot rfl
  | ifThenElse hv hc ht =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .ifThenElse rfl (hr.forgettable hc) ht
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

mutual
/-- Compose initial changes using the final value's actual local WF to justify
    shared-subtype transitivity at each changed annotation. -/
theorem InitialViews.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γw : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v mid w : Value}
    (hD : D.WellFormed) (h : InitialViews D Δ Γ v mid)
    (h' : InitialViews D Δ Γ mid w) (hw : w.WellFormed D Δ Γw Α allowDead) :
    InitialViews D Δ Γ v w := by
  cases v with
  | resBorrow | cyclicResBorrow =>
      rw [h.invert] at h'
      exact h'
  | resLoan =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      obtain ⟨e, rfl, hr'⟩ := h'.invert
      exact ⟨rfl, hr.trans hD hr' hw.2.2.2.1⟩
  | cyclicResLoan =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      obtain ⟨e, rfl, hr'⟩ := h'.invert
      exact ⟨rfl, hr.trans hD hr' hw.2.2.2.1⟩
  | activatedResLoan =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      obtain ⟨e, rfl, hr'⟩ := h'.invert
      exact ⟨rfl, hr.trans hD hr' hw.2.2.1⟩
  | activatedResBorrow =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      obtain ⟨e, rfl, hr'⟩ := h'.invert
      exact ⟨rfl, hr.trans hD hr' hw.2.1⟩
  | lit q l | mutLoan vis ℓ α₀ α τ_f τs | cyclicMutLoan vis ℓ Α_c α τ_f τs | fnPtr =>
      have heq := h.invert
      subst mid
      exact h'
  | var x c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      obtain ⟨e, rfl, hr'⟩ := h'.invert
      obtain ⟨σ, hσ, hchild, hrest⟩ := hw
      exact ⟨rfl, hr.trans hD hr' hchild⟩
  | mutBorrow ℓ α₀ α τ₀ τ c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      obtain ⟨e, rfl, hr'⟩ := h'.invert
      exact ⟨rfl, hr.trans hD hr' hw.2.2.2.1⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      obtain ⟨e, rfl, hr'⟩ := h'.invert
      exact ⟨rfl, hr.trans hD hr' hw.2.2.2.1⟩
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      obtain ⟨e, rfl, hr'⟩ := h'.invert
      exact ⟨rfl, hr.trans hD hr' hw.2.2.2.1⟩
  | virtualMutLoan α₀ α c τ_f τs =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      obtain ⟨e, rfl, hr'⟩ := h'.invert
      exact ⟨rfl, hr.trans hD hr' hw.1⟩
  | fakeMutLoan α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      obtain ⟨e, rfl, hr'⟩ := h'.invert
      exact ⟨rfl, hr.trans hD hr' hw⟩
  | shrLoan vis ℓ α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      obtain ⟨e, rfl, hr'⟩ := h'.invert
      exact ⟨rfl, hr.trans hD hr' hw.2⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      obtain ⟨σ₀, rfl, hs⟩ := h.invert
      obtain ⟨η₀, rfl, hs'⟩ := h'.invert
      exact ⟨rfl, BC.SubtypeM.trans hs' hs⟩
  | box c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      obtain ⟨e, rfl, hr'⟩ := h'.invert
      change InitialViews D Δ Γ c e
      exact hr.trans hD hr' hw
  | tuple cs =>
      obtain ⟨ds, rfl, hr⟩ := h.invert
      obtain ⟨es, rfl, hr'⟩ := h'.invert
      exact hr.trans hD hr' hw
  | adt T n cons αs τs cs =>
      obtain ⟨ds, rfl, hr⟩ := h.invert
      obtain ⟨es, rfl, hr'⟩ := h'.invert
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hws, _⟩ := hw
      exact ⟨rfl, hr.trans hD hr' hws⟩
  | variants T n τs cs V =>
      obtain ⟨ds, rfl, hr⟩ := h.invert
      obtain ⟨es, rfl, hr'⟩ := h'.invert
      exact ⟨rfl, hr.trans hD hr' hw.2.2⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none =>
          have heq := h.invert
          subst mid
          exact h'
      | some c =>
          obtain ⟨d, rfl, hr⟩ := h.invert
          obtain ⟨e, rfl, hr'⟩ := h'.invert
          exact ⟨rfl, hr.trans hD hr' hw.2.2.2.2.2.2.2.2.2⟩
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none =>
          have heq := h.invert
          subst mid
          exact h'
      | some c =>
          obtain ⟨d, rfl, hr⟩ := h.invert
          obtain ⟨e, rfl, hr'⟩ := h'.invert
          exact ⟨rfl, hr.trans hD hr' hw.2.2.2.2.2.2⟩
  | bot c τ =>
      cases c with
      | none =>
          have heq := h.invert
          subst mid
          exact h'
      | some c =>
          obtain ⟨d, rfl, hr⟩ := h.invert
          obtain ⟨e, rfl, hr'⟩ := h'.invert
          exact ⟨rfl, hr.trans hD hr' hw.2.2.1⟩
  | ifThenElse s b c τ_i_0 τ =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      obtain ⟨e, rfl, hr'⟩ := h'.invert
      exact ⟨rfl, hr.trans hD hr' hw.1⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

theorem InitialViewsList.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γw : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs ms ws : List Value}
    (hD : D.WellFormed) (h : InitialViewsList D Δ Γ vs ms)
    (h' : InitialViewsList D Δ Γ ms ws) (hw : Values.WellFormed D Δ Γw Α ws allowDead) :
    InitialViewsList D Δ Γ vs ws := by
  cases vs with
  | nil =>
      cases ms with
      | nil => exact h'
      | cons m ms => cases h
  | cons v vs =>
      cases ms with
      | nil => cases h
      | cons m ms =>
          cases ws with
          | nil => cases h'
          | cons w ws =>
              exact ⟨h.1.trans hD h'.1 hw.1, h.2.trans hD h'.2 hw.2⟩
termination_by sizeOf vs
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega
end

theorem InitialViewsList.set_both
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vs ws : List Value} {i : Nat} {v w : Value}
    (h : InitialViewsList D Δ Γ vs ws) (hnew : InitialViews D Δ Γ v w) :
    InitialViewsList D Δ Γ (vs.set i v) (ws.set i w) := by
  induction vs generalizing ws i with
  | nil =>
      cases ws with
      | nil => trivial
      | cons w ws => cases h
  | cons v vs ih =>
      cases ws with
      | nil => cases h
      | cons w ws =>
          cases i with
          | zero => exact ⟨hnew, h.2⟩
          | succ i => exact ⟨h.1, ih h.2⟩

/-- Transport the same physical write through initial preparation, including
    every opaque/retained context. Related replacements give related outputs,
    so a previously selected exact BC write need not be reselected. -/
theorem InitialViews.write
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source source' new new' target : Value} {Pi : PathElems}
    (h : InitialViews D Δ Γ source source')
    (hnew : InitialViews D Δ Γ new new')
    (hw : Write source Pi new target) :
    ∃ target', Write source' Pi new' target' ∧ InitialViews D Δ Γ target target' := by
  induction hw generalizing source' with
  | resLoan hv hp ho hi ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .resLoan rfl rfl rfl hw', rfl, hr⟩
  | cyclicResLoan hv hp ho hi ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .cyclicResLoan rfl rfl rfl hw', rfl, hr⟩
  | activatedResLoan hv hp ho hi ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .activatedResLoan rfl rfl rfl hw', rfl, hr⟩
  | activatedResBorrow hv hp ho hi ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .activatedResBorrow rfl rfl rfl hw', rfl, hr⟩
  | base hPi hout =>
      subst_vars
      exact ⟨new', .base rfl rfl, hnew⟩
  | var hv hPi hout hw ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .var rfl rfl rfl hw', rfl, hr⟩
  | derefBox hv hPi hout hw ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .derefBox rfl rfl rfl hw', hr⟩
  | derefMutBorrow hv hPi hout hw ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .derefMutBorrow rfl rfl rfl hw', rfl, hr⟩
  | cyclicMutBorrow hv hPi hout hw ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .cyclicMutBorrow rfl rfl rfl hw', rfl, hr⟩
  | pinnedMutBorrow hv hPi hout hw ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .pinnedMutBorrow rfl rfl rfl hw', rfl, hr⟩
  | virtualMutLoan hv hPi hout hw ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .virtualMutLoan rfl rfl rfl hw', rfl, hr⟩
  | fakeMutLoan hv hPi hout hw ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .fakeMutLoan rfl rfl rfl hw', rfl, hr⟩
  | shrLoan hv hPi hout hw ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .shrLoan rfl rfl rfl hw', rfl, hr⟩
  | bot hv hPi hout hw ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .bot rfl rfl rfl hw', rfl, hr⟩
  | deadMutBorrow hv hPi hout hw ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .deadMutBorrow rfl rfl rfl hw', rfl, hr⟩
  | deadShrBorrow hv hPi hout hw ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .deadShrBorrow rfl rfl rfl hw', rfl, hr⟩
  | fieldTuple hv hget hPi hout hw ih =>
      subst_vars
      obtain ⟨ws, rfl, hfields⟩ := h.invert
      obtain ⟨child, hg, hc⟩ := hfields.lookup hget
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .fieldTuple rfl hg rfl rfl hw', hfields.set_both hr⟩
  | fieldAdt hv hget hPi hout hw ih =>
      subst_vars
      obtain ⟨ws, rfl, hfields⟩ := h.invert
      obtain ⟨child, hg, hc⟩ := hfields.lookup hget
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .fieldAdt rfl hg rfl rfl hw', rfl, hfields.set_both hr⟩
  | fieldVariants hv hget hPi hout hw ih =>
      subst_vars
      obtain ⟨ws, rfl, hfields⟩ := h.invert
      obtain ⟨child, hg, hc⟩ := hfields.lookup hget
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .fieldVariants rfl hg rfl rfl hw', rfl, hfields.set_both hr⟩
  | ifThenElse hv hPi hout hw ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      obtain ⟨out, hw', hr⟩ := ih hc hnew
      exact ⟨_, .ifThenElse rfl rfl rfl hw', rfl, hr⟩

end BorrowCheck.LLBCA

end
