module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyEnvironment
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Instantiation

@[expose] public section

namespace BorrowCheck.LLBCA.Call


private theorem mem_lifetimes_rename {f : Lifetime → Lifetime}
    {C : List BC.LftVarConstraint} {β : Lifetime}
    (hβ : β ∈ BC.LftVarConstraint.lifetimes (C.map (fun c =>
      (⟨c.shorter.map (BC.LftVar.rename f), c.longer.map (BC.LftVar.rename f)⟩ :
        BC.LftVarConstraint)))) :
    ∃ γ ∈ BC.LftVarConstraint.lifetimes C, β = f γ := by
  obtain ⟨c', hc', hβ'⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp hβ
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  have hfree : ∀ a : Option BC.LftVar,
      β ∈ BC.LftVar.freeLifetimes (a.map (BC.LftVar.rename f)) →
        ∃ γ ∈ BC.LftVar.freeLifetimes a, β = f γ := by
    intro a ha
    match a with
    | none => simp at ha
    | some (.bound _) => simp [BC.LftVar.rename] at ha
    | some (.free γ) =>
        simp only [Option.map_some, BC.LftVar.rename,
          BC.LftVar.mem_freeLifetimes, Option.some.injEq,
          BC.LftVar.free.injEq] at ha
        exact ⟨γ, by simp, ha.symm⟩
  rcases hβ' with hβ' | hβ'
  · obtain ⟨γ, hγ, rfl⟩ := hfree _ hβ'
    exact ⟨γ, BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hγ⟩, rfl⟩
  · obtain ⟨γ, hγ, rfl⟩ := hfree _ hβ'
    exact ⟨γ, BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hγ⟩, rfl⟩

/-- Renaming the free lifetimes of constraints preserves their local closure. -/
private theorem constraints_LC_rename {A : List Nat} {f : Lifetime → Lifetime}
    {C : List BC.LftVarConstraint}
    (h : ∀ c ∈ C, BC.LftVar.ClosedIn A c.shorter ∧ BC.LftVar.ClosedIn A c.longer) :
    ∀ c ∈ C.map (fun c => (⟨c.shorter.map (BC.LftVar.rename f),
        c.longer.map (BC.LftVar.rename f)⟩ : BC.LftVarConstraint)),
      BC.LftVar.ClosedIn A c.shorter ∧ BC.LftVar.ClosedIn A c.longer := by
  have hren : ∀ {a : Option BC.LftVar}, BC.LftVar.ClosedIn A a →
      BC.LftVar.ClosedIn A (a.map (BC.LftVar.rename f)) := by
    rintro (_ | ⟨α⟩ | b) ha
    · trivial
    · trivial
    · exact ha
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact ⟨hren (h c₀ hc₀).1, hren (h c₀ hc₀).2⟩


private theorem allValid_subst_gen {Ξ Γ : BC.LftCtx} (τ : BC.Value) :
    ∀ (σ : BC.Subst), (∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α)) →
      (∀ a, (σ.applyTy a).AllValidLifetimes Γ) →
      τ.AllValidLifetimes Ξ → (τ.subst σ).AllValidLifetimes Γ := by
  induction τ using BC.Value.induct with
  | symbolic s l =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | ifThenElse s left right ihl ihr =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | lit l =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | fnPtr n C τs τ ihs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | var a =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | tuple τs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | mutBorrow α τ_p τ_c ihp ihc =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resLoan α p c β f ihp ihc ihf =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resBorrow α p β f ihp ihf =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | shrBorrow α τ ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | mutLoan α τ ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | shrLoan α τ ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | box τ ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | adt T αs τs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cons T n τs υs ihτ ihυ =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | bot τ ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

theorem allValid_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hvars : ∀ a, (σ.applyTy a).AllValidLifetimes Γ) :
    ∀ {τ : BC.Value}, τ.AllValidLifetimes Ξ → (τ.subst σ).AllValidLifetimes Γ :=
  fun {τ} h => allValid_subst_gen τ σ hlive hvars h






private theorem allLive_subst_gen {Ξ Γ : BC.LftCtx} (τ : BC.Value) :
    ∀ (σ : BC.Subst), (∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α)) →
      (∀ a, (σ.applyTy a).AllLiveLifetimes Γ) →
      τ.AllLiveLifetimes Ξ → (τ.subst σ).AllLiveLifetimes Γ := by
  induction τ using BC.Value.induct with
  | symbolic s l =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | ifThenElse s left right ihl ihr =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | lit l =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | fnPtr n C τs τ ihs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | var a =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | tuple τs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | mutBorrow α τ_p τ_c ihp ihc =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resLoan α p c β f ihp ihc ihf =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resBorrow α p β f ihp ihf =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | shrBorrow α τ ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | mutLoan α τ ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | shrLoan α τ ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | box τ ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | adt T αs τs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cons T n τs υs ihτ ihυ =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | bot τ ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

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
  induction τ using BC.Value.induct with
  | symbolic s l => intro h; simp [BC.Value.typeVars]
  | ifThenElse s left right ihl ihr =>
      intro h a ha
      rw [BC.Value.WellFormedL.ifThenElse_iff] at h
      simp only [BC.Value.typeVars] at ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact ihl h.2.1 a ha
      · exact ihr h.2.2 a ha
  | lit l => intro h; simp [BC.Value.typeVars]
  | fnPtr n C τs τ ihs ih =>
      intro h
      rw [BC.Value.WellFormedL.fnPtr_iff] at h
      simp only [BC.Value.typeVars]
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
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
  · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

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
