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

private theorem allValid_subst_gen {Ξ Γ : BC.LftCtx} (τ : BC.Value) :
    ∀ (σ : BC.Subst), (∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α)) →
      (∀ a, (σ.applyTy a).AllValidLifetimes Γ) →
      τ.AllValidLifetimes Ξ → (τ.subst σ).AllValidLifetimes Γ := by
  induction τ using BC.Value.induct with
  | symbolic s l =>
      intro σ _ _ _
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes_symbolic]
  | ifThenElse s left right ihl ihr =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes_ifThenElse] at h ⊢
      exact ⟨ihl σ hlive hvars h.1, ihr σ hlive hvars h.2⟩
  | lit l =>
      intro σ _ _ _
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes_lit]
  | fnPtr n C τs τ ihs ih =>
      -- TODO(open-binders): `subst` goes under the binder with `σ.shift`; opening the
      -- substituted body commutes with `σ` only for closed `σ`-types
      -- (`BC.Value.subst_openLft`), while the hypothesis only gives `Γ ⊢ valid/live(σ(a))`,
      -- which ignores the layout annotations (where `shift` may act).
      sorry
  | var a =>
      intro σ _ hvars _
      simpa only [BC.Value.subst, BC.Subst.applyTy] using hvars a
  | tuple τs ih =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes_tuple] at h ⊢
      exact list_subst_valid (fun τ' hτ' => ih τ' hτ' σ hlive hvars) h
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes_mutBorrow] at h ⊢
      exact ⟨opt_rename_valid hlive h.1, ihp σ hlive hvars h.2.1, ihc σ hlive hvars h.2.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes_resLoan] at h ⊢
      exact ⟨opt_rename_valid hlive h.1, opt_rename_valid hlive h.2.1,
        ihp σ hlive hvars h.2.2.1, ihc σ hlive hvars h.2.2.2.1, ihf σ hlive hvars h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes_resBorrow] at h ⊢
      exact ⟨opt_rename_valid hlive h.1, opt_rename_valid hlive h.2.1,
        ihp σ hlive hvars h.2.2.1, ihf σ hlive hvars h.2.2.2⟩
  | shrBorrow α τ ih =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes_shrBorrow] at h ⊢
      exact ⟨opt_rename_valid hlive h.1, ih σ hlive hvars h.2⟩
  | mutLoan α τ ih =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes_mutLoan] at h ⊢
      exact ⟨opt_rename_valid hlive h.1, ih σ hlive hvars h.2⟩
  | shrLoan α τ ih =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes_shrLoan] at h ⊢
      exact ⟨opt_rename_valid hlive h.1, ih σ hlive hvars h.2⟩
  | box τ ih =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes_box] at h ⊢
      exact ih σ hlive hvars h
  | adt T αs τs ih =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes_adt] at h ⊢
      refine ⟨?_, list_subst_valid (fun τ' hτ' => ih τ' hτ' σ hlive hvars) h.2⟩
      intro α ha
      obtain ⟨β, hb, rfl⟩ := List.mem_map.mp ha
      exact opt_rename_valid hlive (h.1 β hb)
  | cons T n τs υs ihτ ihυ =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes_cons] at h ⊢
      exact list_subst_valid (fun υ hυ => ihυ υ hυ σ hlive hvars) h
  | bot τ ih =>
      intro σ _ _ _
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes_bot]

theorem allValid_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hvars : ∀ a, (σ.applyTy a).AllValidLifetimes Γ) :
    ∀ {τ : BC.Value}, τ.AllValidLifetimes Ξ → (τ.subst σ).AllValidLifetimes Γ :=
  fun {τ} h => allValid_subst_gen τ σ hlive hvars h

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

private theorem allLive_subst_gen {Ξ Γ : BC.LftCtx} (τ : BC.Value) :
    ∀ (σ : BC.Subst), (∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α)) →
      (∀ a, (σ.applyTy a).AllLiveLifetimes Γ) →
      τ.AllLiveLifetimes Ξ → (τ.subst σ).AllLiveLifetimes Γ := by
  induction τ using BC.Value.induct with
  | symbolic s l =>
      intro σ _ _ _
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes_symbolic]
  | ifThenElse s left right ihl ihr =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes_ifThenElse] at h ⊢
      exact ⟨ihl σ hlive hvars h.1, ihr σ hlive hvars h.2⟩
  | lit l =>
      intro σ _ _ _
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes_lit]
  | fnPtr n C τs τ ihs ih =>
      -- TODO(open-binders): `subst` goes under the binder with `σ.shift`; opening the
      -- substituted body commutes with `σ` only for closed `σ`-types
      -- (`BC.Value.subst_openLft`), while the hypothesis only gives `Γ ⊢ valid/live(σ(a))`,
      -- which ignores the layout annotations (where `shift` may act).
      sorry
  | var a =>
      intro σ _ hvars _
      simpa only [BC.Value.subst, BC.Subst.applyTy] using hvars a
  | tuple τs ih =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes_tuple] at h ⊢
      exact list_subst_live (fun τ' hτ' => ih τ' hτ' σ hlive hvars) h
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes_mutBorrow] at h ⊢
      exact ⟨opt_rename_live hlive h.1, ihp σ hlive hvars h.2.1, ihc σ hlive hvars h.2.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes_resLoan] at h ⊢
      exact ⟨opt_rename_live hlive h.1, opt_rename_live hlive h.2.1,
        ihp σ hlive hvars h.2.2.1, ihc σ hlive hvars h.2.2.2.1, ihf σ hlive hvars h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes_resBorrow] at h ⊢
      exact ⟨opt_rename_live hlive h.1, opt_rename_live hlive h.2.1,
        ihp σ hlive hvars h.2.2.1, ihf σ hlive hvars h.2.2.2⟩
  | shrBorrow α τ ih =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes_shrBorrow] at h ⊢
      exact ⟨opt_rename_live hlive h.1, ih σ hlive hvars h.2⟩
  | mutLoan α τ ih =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes_mutLoan] at h ⊢
      exact ⟨opt_rename_live hlive h.1, ih σ hlive hvars h.2⟩
  | shrLoan α τ ih =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes_shrLoan] at h ⊢
      exact ⟨opt_rename_live hlive h.1, ih σ hlive hvars h.2⟩
  | box τ ih =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes_box] at h ⊢
      exact ih σ hlive hvars h
  | adt T αs τs ih =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes_adt] at h ⊢
      refine ⟨?_, list_subst_live (fun τ' hτ' => ih τ' hτ' σ hlive hvars) h.2⟩
      intro α ha
      obtain ⟨β, hb, rfl⟩ := List.mem_map.mp ha
      exact opt_rename_live hlive (h.1 β hb)
  | cons T n τs υs ihτ ihυ =>
      intro σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes_cons] at h ⊢
      exact list_subst_live (fun υ hυ => ihυ υ hυ σ hlive hvars) h
  | bot τ ih =>
      intro σ _ _ _
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes_bot]

theorem allLive_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hvars : ∀ a, (σ.applyTy a).AllLiveLifetimes Γ) :
    ∀ {τ : BC.Value}, τ.AllLiveLifetimes Ξ → (τ.subst σ).AllLiveLifetimes Γ :=
  fun {τ} h => allLive_subst_gen τ σ hlive hvars h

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
    (hargs : ∀ τ ∈ τs, τ.WellFormed D Δ) (h : τ.WellFormed D f_d.tyVarCtx) :
    (τ.subst σ).WellFormed D Δ := by
  apply subst_wellFormed hD hnd hlen hσty hargs h
  intro a ha
  exact List.mem_toFinset.mpr (wellFormed_typeVars h a ha)

theorem callee_wellFormedV_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {τs : List BC.Value} {τ : BC.Value}
    (hD : D.WellFormed) (hnd : f_d.typeVars.Nodup)
    (hlen : τs.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hargs : ∀ τ ∈ τs, τ.WellFormedV D Δ) (h : τ.WellFormedV D f_d.tyVarCtx) :
    (τ.subst σ).WellFormedV D Δ := by
  apply subst_wellFormedV hD hnd hlen hσty hargs h
  intro a ha
  exact List.mem_toFinset.mpr (wellFormedL_typeVars h.2 a ha)

theorem callee_allValid_subst {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {τs : List BC.Value} {τ : BC.Value}
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hargs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) (h : τ.AllValidLifetimes Ξ) :
    (τ.subst σ).AllValidLifetimes (liftContext Γ Ξ σ.applyLft) :=
  allValid_subst
    (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩))
    (fun a => BC.Value.AllValidLifetimes.monoLive
      (fun α ha => (liftContext_live _ _ _ α).mpr (Or.inl ha))
      (callee_type_variable_allValid hσty hfallback hargs a)) h


/-- `callee_allValid_subst` for live lifetimes (`Eval-Call` checks the type
    arguments are live). -/
theorem callee_allLive_subst {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {τs : List BC.Value} {τ : BC.Value}
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hargs : ∀ τ ∈ τs, τ.AllLiveLifetimes Γ) (h : τ.AllLiveLifetimes Ξ) :
    (τ.subst σ).AllLiveLifetimes (liftContext Γ Ξ σ.applyLft) := by
  refine allLive_subst (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩))
    (fun a => ?_) h
  by_cases ha : a ∈ f_d.typeVars
  · -- TODO(open-binders): needs the monotonicity of `Γ ⊢ live(τ)` in the live set
    -- (the `AllLiveLifetimes` analogue of `BC.Value.AllValidLifetimes.mapOpt`), which is
    -- not available upstream (REQUEST in reports/par-D-journal.md).
    sorry
  · rw [hfallback a ha]
    exact BC.Value.AllLiveLifetimes_var.mpr trivial

theorem env_allValid_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst} {Ω : BC.Env}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hvars : ∀ a, (σ.applyTy a).AllValidLifetimes Γ)
    (h : BC.Env.AllValidLifetimes Ξ Ω) :
    BC.Env.AllValidLifetimes Γ (substEnv σ Ω) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact allValid_subst hlive hvars (h q hq)

end BorrowCheck.LLBCA.Call

end
