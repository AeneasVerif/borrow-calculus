module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyEnvironment
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Instantiation
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OpenBinders

@[expose] public section

namespace BorrowCheck.LLBCA.Call


private theorem opt_rename_valid {Ξ Γ : BC.LftCtx} {f : Lifetime → Lifetime}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (f α)) {α : Option BC.LftVar}
    (h : BC.LftLiveOptV Ξ α) : BC.LftLiveOptV Γ (α.map (BC.LftVar.rename f)) := by
  obtain ⟨a, rfl, ha⟩ := h
  refine ⟨a.map f, BC.LftVar.map_rename_ofOpt f a, ?_⟩
  cases a with
  | none => trivial
  | some β => exact hlive β ha

private theorem list_subst_valid {Ξ Γ : BC.LftCtx} {σ : BC.Subst} {τs : List BC.Value}
    (h : ∀ τ ∈ τs, τ.AllValidLifetimes Ξ → (τ.subst σ).AllValidLifetimes Γ)
    (ha : ∀ τ ∈ τs, τ.AllValidLifetimes Ξ) :
    ∀ υ ∈ τs.map (BC.Value.subst σ), υ.AllValidLifetimes Γ := by
  intro υ hυ
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hυ
  exact h τ hτ (ha τ hτ)

private theorem opt_rename_live {Ξ Γ : BC.LftCtx} {f : Lifetime → Lifetime}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (f α)) {α : Option BC.LftVar}
    (h : BC.LftLiveNonemptyV Ξ α) : BC.LftLiveNonemptyV Γ (α.map (BC.LftVar.rename f)) := by
  obtain ⟨a, rfl, ha⟩ := h
  refine ⟨a.map f, BC.LftVar.map_rename_ofOpt f a, ?_⟩
  cases a with
  | none => exact ha.elim
  | some β => exact hlive β ha

private theorem list_subst_live {Ξ Γ : BC.LftCtx} {σ : BC.Subst} {τs : List BC.Value}
    (h : ∀ τ ∈ τs, τ.AllLiveLifetimes Ξ → (τ.subst σ).AllLiveLifetimes Γ)
    (ha : ∀ τ ∈ τs, τ.AllLiveLifetimes Ξ) :
    ∀ υ ∈ τs.map (BC.Value.subst σ), υ.AllLiveLifetimes Γ := by
  intro υ hυ
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hυ
  exact h τ hτ (ha τ hτ)

private theorem fold_union_forall {A B : Type*} [DecidableEq B] {P : B → Prop}
    {f : A → Finset B} {xs : List A} {s : Finset B}
    (hs : ∀ a ∈ s, P a) (hx : ∀ x ∈ xs, ∀ a ∈ f x, P a) :
    ∀ a ∈ xs.foldl (fun acc x => acc ∪ f x) s, P a := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih =>
      apply ih ?_ (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact hs a ha
      · exact hx x (List.mem_cons_self ..) a ha

private theorem wellFormedL_typeVars {D : BC.DeclCtx} {Δ : BC.TyVarCtx} :
    ∀ {τ : BC.Value}, τ.WellFormedL D Δ → ∀ a ∈ τ.typeVars, a ∈ Δ.names := by
  intro τ
  induction τ using BC.Value.induct_open with
  | symbolic s l => intro h; simp [BC.Value.typeVars]
  | ifThenElse s left right ihl ihr =>
      intro h a ha
      rw [BC.Value.WellFormedL.ifThenElse_iff] at h
      simp only [BC.Value.typeVars] at ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact ihl h.2.1 a ha
      · exact ihr h.2.2 a ha
  | lit l => intro h; simp [BC.Value.typeVars]
  | fnPtr n C τs τ ihs ih ihopen =>
      intro h
      rw [BC.Value.WellFormedL.fnPtr_iff] at h
      obtain ⟨βs, -, -, hτs, hτ⟩ := h
      obtain ⟨ihopens, ihopen⟩ := ihopen 0 (βs.map some)
      simp only [BC.Value.typeVars]
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · refine fold_union_forall (by simp) (fun τ' hτ' b hb => ?_) a ha
        have := ihopens τ' hτ' (hτs τ' hτ')
        rw [← BC.Value.typeVars_openBody (βs.map some) τ'] at hb
        exact this b hb
      · rw [← BC.Value.typeVars_openBody (βs.map some) τ] at ha
        exact ihopen hτ a ha
  | var x =>
      intro h a ha
      have he : a = x := by simpa only [BC.Value.typeVars, Finset.mem_singleton] using ha
      subst a
      exact BC.Value.WellFormedL.var_iff.mp h
  | tuple τs ih =>
      intro h
      rw [BC.Value.WellFormedL.tuple_iff] at h
      simp only [BC.Value.typeVars]
      exact fold_union_forall (by simp) (fun τ hτ => ih τ hτ (h τ hτ))
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h a ha
      rw [BC.Value.WellFormedL.mutBorrow_iff] at h
      simp only [BC.Value.typeVars] at ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact ihp h.2.1 a ha
      · exact ihc h.2.2 a ha
  | resLoan α p c β f ihp ihc ihf =>
      intro h a ha
      rw [BC.Value.WellFormedL.resLoan_iff] at h
      simp only [BC.Value.typeVars, Finset.mem_union] at ha
      rcases ha with (ha | ha) | ha
      · exact ihp h.2.2.1 a ha
      · exact ihc h.2.2.2.1 a ha
      · exact ihf h.2.2.2.2 a ha
  | resBorrow α p β f ihp ihf =>
      intro h a ha
      rw [BC.Value.WellFormedL.resBorrow_iff] at h
      simp only [BC.Value.typeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact ihp h.2.1 a ha
      · exact ihf h.2.2 a ha
  | shrBorrow α τ ih =>
      simpa only [BC.Value.WellFormedL.shrBorrow_iff, BC.Value.typeVars] using ih
  | mutLoan α τ ih =>
      simpa only [BC.Value.WellFormedL.mutLoan_iff, BC.Value.typeVars] using ih
  | shrLoan α τ ih =>
      simpa only [BC.Value.WellFormedL.shrLoan_iff, BC.Value.typeVars] using ih
  | box τ ih => simpa only [BC.Value.WellFormedL.box_iff, BC.Value.typeVars] using ih
  | adt T αs τs ih =>
      intro h
      rw [BC.Value.WellFormedL.adt_iff] at h
      simp only [BC.Value.typeVars]
      exact fold_union_forall (by simp) (fun τ hτ => ih τ hτ (h.2 τ hτ))
  | cons T n τs υs ihτ ihυ =>
      intro h a ha
      rw [BC.Value.WellFormedL.cons_iff] at h
      simp only [BC.Value.typeVars] at ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact fold_union_forall (by simp)
          (fun τ hτ => ihτ τ hτ (h.1 τ hτ)) a ha
      · exact fold_union_forall (by simp)
          (fun υ hυ => ihυ υ hυ (h.2.2 υ hυ)) a ha
  | bot τ ih => simpa only [BC.Value.WellFormedL.bot_iff, BC.Value.typeVars] using ih

theorem wellFormed_typeVars {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ : BC.Value}
    (h : τ.WellFormed D Δ) : ∀ a ∈ τ.typeVars, a ∈ Δ.names :=
  wellFormedL_typeVars h.toL

theorem callee_wellFormed_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {τs : List BC.Value} {τ : BC.Value}
    (hD : D.WellFormed) (hnd : f_d.typeVars.Nodup)
    (hlen : τs.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hargs : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hcall : ∀ j τ_j, τs[j]? = some τ_j → f_d.callableClause j = true →
      τ_j.Callable D Δ)
    (h : τ.WellFormed D f_d.tyVarCtx) :
    (τ.subst σ).WellFormed D Δ := by
  apply subst_wellFormed hD hnd hlen hσty hargs hcall h
  intro a ha
  exact List.mem_toFinset.mpr (wellFormed_typeVars h a ha)

theorem callee_wellFormedV_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {τs : List BC.Value} {τ : BC.Value}
    (hD : D.WellFormed) (hnd : f_d.typeVars.Nodup)
    (hlen : τs.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hargs : ∀ τ ∈ τs, τ.WellFormedV D Δ)
    (hcall : ∀ j τ_j, τs[j]? = some τ_j → f_d.callableClause j = true →
      τ_j.Callable D Δ)
    (h : τ.WellFormedV D f_d.tyVarCtx) :
    (τ.subst σ).WellFormedV D Δ :=
  (callee_wellFormed_subst hD hnd hlen hσty (fun τ hτ => (hargs τ hτ).toWF) hcall h.toWF).toV


end BorrowCheck.LLBCA.Call

end
