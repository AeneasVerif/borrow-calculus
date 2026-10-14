module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPathWellFormed

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem moveable_map {D : BC.DeclCtx} {Δ Δ' : BC.TyVarCtx}
    {σ : BC.Subst} {vs : List BC.Value}
    (h : ∀ v ∈ vs, v.isMoveable D Δ → (v.subst σ).isMoveable D Δ') :
    BC.Values.isMoveable D Δ vs →
      BC.Values.isMoveable D Δ' (vs.map (BC.Value.subst σ)) := by
  induction vs with
  | nil => intro hm; trivial
  | cons v vs ih =>
      intro hm
      exact ⟨h v (List.mem_cons_self ..) hm.1,
        ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) hm.2⟩

private theorem moveableSel_map {D : BC.DeclCtx} {Δ Δ' : BC.TyVarCtx}
    {σ : BC.Subst} {vs : List BC.Value}
    (h : ∀ v ∈ vs, v.isMoveable D Δ → (v.subst σ).isMoveable D Δ') :
    ∀ C, BC.Values.isMoveableSel D Δ vs C →
      BC.Values.isMoveableSel D Δ' (vs.map (BC.Value.subst σ)) C := by
  induction vs with
  | nil => intro C hm; trivial
  | cons v vs ih =>
      intro C hm
      cases C with
      | nil => trivial
      | cons b bs =>
          exact ⟨fun hb => h v (List.mem_cons_self ..) (hm.1 hb),
            ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) bs hm.2⟩

theorem moveable_subst {D : BC.DeclCtx} {Δ Δ' : BC.TyVarCtx} {σ : BC.Subst}
    (hvars : ∀ a, BC.TyVarMove Δ a → (σ.applyTy a).isMoveable D Δ') :
    ∀ {v : BC.Value}, v.isMoveable D Δ → (v.subst σ).isMoveable D Δ' := by
  intro v
  induction v using BC.Value.induct with
  | lit l => intro h; simp only [BC.Value.subst, BC.Value.isMoveable]
  | symbolic s l => intro h; simp only [BC.Value.subst, BC.Value.isMoveable]
  | ifThenElse s v₀ v₁ ih₀ ih₁ =>
      intro h
      simp only [BC.Value.subst, BC.Value.isMoveable]
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | var a => intro h; simpa only [BC.Value.subst, BC.Subst.applyTy] using hvars a h
  | tuple vs ih =>
      intro h
      simp only [BC.Value.subst, BC.Value.isMoveable]
      exact moveable_map ih h
  | mutBorrow α p c ihp ihc => intro h; simp only [BC.Value.subst, BC.Value.isMoveable]
  | shrBorrow α τ ih => intro h; simp only [BC.Value.subst, BC.Value.isMoveable]
  | resBorrow α p β f ihp ihf => intro h; simp only [BC.Value.subst, BC.Value.isMoveable]
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      obtain ⟨rfl, rfl, hf⟩ := h
      simp only [BC.Value.subst, BC.Value.isMoveable, Option.map_none, true_and]
      exact ihf hf
  | mutLoan α τ ih =>
      intro h
      obtain ⟨rfl, hm⟩ := h
      simp only [BC.Value.subst, BC.Value.isMoveable, Option.map_none]
      exact ⟨trivial, ih hm⟩
  | shrLoan α τ ih =>
      intro h
      obtain ⟨rfl, hm⟩ := h
      simp only [BC.Value.subst, BC.Value.isMoveable, Option.map_none]
      exact ⟨trivial, ih hm⟩
  | box τ ih => intro h; simp only [BC.Value.subst, BC.Value.isMoveable]
  | adt T αs τs ih =>
      intro h
      obtain ⟨T_d, C, hd, hm, hs⟩ := h
      simp only [BC.Value.subst, BC.Value.isMoveable]
      exact ⟨T_d, C, hd, hm, moveableSel_map ih C hs⟩
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [BC.Value.subst, BC.Value.isMoveable]
      exact moveable_map ihυ h
  | bot τ ih => intro h; simp only [BC.Value.subst, BC.Value.isMoveable]
  | fnPtr τs τ ihs ih => intro h; simp only [BC.Value.subst, BC.Value.isMoveable]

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
      simp only [BC.Value.subst]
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
