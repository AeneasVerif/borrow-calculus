module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPathWellFormed

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem moveable_subst {D : BC.DeclCtx} {Δ Δ' : BC.TyVarCtx} {σ : BC.Subst}
    (hvars : ∀ a, BC.TyVarMove Δ a → (σ.applyTy a).isMoveable D Δ') :
    ∀ {v : BC.Value}, v.isMoveable D Δ → (v.subst σ).isMoveable D Δ' := by
  intro v h
  induction h with
  | lit hv => subst hv; simp only [BC.Value.subst]; exact .lit rfl
  | var hv ha =>
      subst hv
      simpa only [BC.Value.subst, BC.Subst.applyTy] using hvars _ ha
  | symbolic hv => subst hv; simp only [BC.Value.subst]; exact .symbolic rfl
  | mutBorrow hv =>
      subst hv
      simp only [BC.Value.subst, BC.LftVar.map_rename_bind]
      exact .mutBorrow rfl
  | shrBorrow hv =>
      subst hv
      simp only [BC.Value.subst, BC.LftVar.map_rename_bind]
      exact .shrBorrow rfl
  | resBorrow hv =>
      subst hv
      simp only [BC.Value.subst, BC.LftVar.map_rename_bind]
      exact .resBorrow rfl
  | box hv => subst hv; simp only [BC.Value.subst]; exact .box rfl
  | bot hv => subst hv; simp only [BC.Value.subst]; exact .bot rfl
  | fnPtr hv => subst hv; simp only [BC.Value.subst]; exact .fnPtr rfl
  | ifThenElse hv _ _ ih₀ ih₁ =>
      subst hv
      simp only [BC.Value.subst]
      exact .ifThenElse rfl ih₀ ih₁
  | tuple hv _ ih =>
      subst hv
      simp only [BC.Value.subst]
      refine .tuple rfl fun i hi => ?_
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | cons hv _ ih =>
      subst hv
      simp only [BC.Value.subst]
      refine .cons rfl fun k hk => ?_
      simpa only [List.getElem_map] using ih k (by simpa only [List.length_map] using hk)
  | adt hv hd hm _ ih =>
      subst hv
      simp only [BC.Value.subst, map_ofOpt_rename]
      refine .adt rfl hd hm fun j hj hC => ?_
      have hj' := hj
      simp only [List.length_map] at hj'
      simpa only [List.getElem_map] using ih j hj' hC
  | @mutLoan _ α τ hv hα _ ih =>
      subst hv
      cases α with
      | none =>
          simp only [BC.Value.subst, BC.LftVar.map_rename_bind, Option.map_none]
          exact .mutLoan (α := none) rfl rfl ih
      | some a => cases hα
  | @shrLoan _ α τ hv hα _ ih =>
      subst hv
      cases α with
      | none =>
          simp only [BC.Value.subst, BC.LftVar.map_rename_bind, Option.map_none]
          exact .shrLoan (α := none) rfl rfl ih
      | some a => cases hα
  | @resLoan _ α β τ_p τ_c τ_f hv hα hβ _ ih =>
      subst hv
      cases α with
      | none =>
          cases β with
          | none =>
              simp only [BC.Value.subst, BC.LftVar.map_rename_bind, Option.map_none]
              exact .resLoan (α := none) (β := none) rfl rfl rfl ih
          | some b => cases hβ
      | some a => cases hα

theorem callee_moveable_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {τs : List BC.Value} {v : BC.Value}
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hargs : ∀ j τ, τs[j]? = some τ → f_d.moveClause j = true → τ.isMoveable D Δ)
    (h : v.isMoveable D f_d.tyVarCtx) : (v.subst σ).isMoveable D Δ := by
  apply moveable_subst ?_ h
  intro a ha
  simp only [BC.TyVarMove, BC.FunDecl.tyVarCtx, Set.mem_ofPred_eq] at ha
  rcases ha with ⟨i, hi, hm, he⟩ | ⟨i, hi, hf, he⟩ | ⟨i, hi, hcl, he⟩
  · injection he with hn hc
    have hget := hσ i _ (List.getElem?_eq_getElem hi)
    rw [← hn] at hget
    exact hargs i _ hget (by simp [BC.FunDecl.moveClause, hm])
  · have hc := congrArg BC.TyVarConstraint.capability he
    cases hc
  · have hc := congrArg BC.TyVarConstraint.capability he
    cases hc

theorem funDecl_not_copy (f_d : BC.FunDecl) (a : String) :
    ¬ BC.TyVarCopy f_d.tyVarCtx a := by
  intro h
  simp only [BC.TyVarCopy, BC.FunDecl.tyVarCtx, Set.mem_ofPred_eq] at h
  rcases h with ⟨i, hi, hm, he⟩ | ⟨i, hi, hf, he⟩ | ⟨i, hi, hcl, he⟩
  · have hc := congrArg BC.TyVarConstraint.capability he
    cases hc
  · have hc := congrArg BC.TyVarConstraint.capability he
    cases hc
  · have hc := congrArg BC.TyVarConstraint.capability he
    cases hc

/-- Function clauses do not declare Copy capabilities; no extra actual-argument
Copy requirement is necessary to transport an actual checked copy. -/
theorem callee_copy_subst {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {v v' : BC.Value} (h : BC.Copy f_d.tyVarCtx v v') :
    BC.Copy Δ (v.subst σ) (v'.subst σ) := by
  induction h with
  | lit hv ho =>
      subst hv; subst ho
      simp only [BC.Value.subst]
      exact .lit rfl rfl
  | symbolic hv ho =>
      subst hv; subst ho
      simp only [BC.Value.subst]
      exact .symbolic rfl rfl
  | ifThenElse hv ho h₀ h₁ ih₀ ih₁ =>
      subst hv; subst ho
      simp only [BC.Value.subst]
      exact .ifThenElse rfl rfl ih₀ ih₁
  | var hv ho hc => exact (funDecl_not_copy f_d _ hc).elim
  | shrBorrow hv ho =>
      subst hv; subst ho
      simp only [BC.Value.subst, Option.map_some]
      exact .shrBorrow rfl rfl
  | tuple hv ho hlen hs ih =>
      subst hv; subst ho
      simp only [BC.Value.subst]
      refine .tuple rfl rfl (by simpa using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa using hi)
  | shrLoan hv hs ih =>
      subst hv
      simp only [BC.Value.subst, BC.LftVar.map_rename_bind]
      exact .shrLoan rfl ih
  | fnPtr hv ho =>
      subst hv; subst ho
      simp only [BC.Value.subst]
      exact .fnPtr rfl rfl

private theorem copy_wellFormed_compat {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {v v' : BC.Value} (h : BC.Copy Δ v v') :
    v.WellFormedV D Δ → v'.WellFormedV D Δ ∧ BC.Compat D v v' := by
  induction h with
  | lit hv ho | symbolic hv ho | var hv ho hc | shrBorrow hv ho | fnPtr hv ho =>
      subst hv; subst ho
      exact fun hw => ⟨hw, .refl rfl⟩
  | ifThenElse hv ho h₀ h₁ ih₀ ih₁ =>
      subst hv; subst ho
      intro hw
      have hw := BC.Value.WellFormedV.ifThenElse_iff.mp hw
      obtain ⟨hw₀, hc₀⟩ := ih₀ hw.2.1
      obtain ⟨hw₁, hc₁⟩ := ih₁ hw.2.2
      refine ⟨BC.Value.WellFormedV.ifThenElse_iff.mpr
        ⟨hc₀.symm.trans (hw.1.trans hc₁), hw₀, hw₁⟩, ?_⟩
      exact (BC.Compat.ifThenElse rfl hc₀ (hw.1.symm.trans hc₀)).trans
        (BC.Compat.ifThenElse rfl (.refl rfl)
          (hc₁.symm.trans (hw.1.symm.trans hc₀))).symm
  | tuple hv ho hlen hs ih =>
      subst hv; subst ho
      intro hw
      have hw := BC.Value.WellFormedV.tuple_iff.mp hw
      constructor
      · refine BC.Value.WellFormedV.tuple_iff.mpr ?_
        intro τ hτ
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
        exact (ih i (by omega) (hw _ (List.getElem_mem (by omega)))).1
      · exact .tuple rfl rfl hlen
          (fun i hi => (ih i hi (hw _ (List.getElem_mem hi))).2)
  | shrLoan hv hs ih =>
      subst hv
      intro hw
      obtain ⟨hw', hc⟩ := ih (BC.Value.WellFormedV.shrLoan_iff.mp hw).1
      exact ⟨hw', .shrLoan rfl hc⟩

theorem copy_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {v v' : BC.Value} (h : BC.Copy Δ v v') :
    v.WellFormedV D Δ → v'.WellFormedV D Δ :=
  fun hw => (copy_wellFormed_compat h hw).1

end BorrowCheck.LLBCA.Call

end
