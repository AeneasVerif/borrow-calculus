module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyEnvironment
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Instantiation

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem allValid_list_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    {τs : List BC.Value}
    (h : ∀ τ ∈ τs, τ.AllValidLifetimes Ξ → (τ.subst σ).AllValidLifetimes Γ)
    (ha : BC.Values.AllValidLifetimes Ξ τs) :
    BC.Values.AllValidLifetimes Γ (τs.map (BC.Value.subst σ)) := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (List.mem_cons_self ..) ha.1,
        ih (fun υ hυ => h υ (List.mem_cons_of_mem _ hυ)) ha.2⟩

theorem allValid_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hvars : ∀ a, (σ.applyTy a).AllValidLifetimes Γ) :
    ∀ {τ : BC.Value}, τ.AllValidLifetimes Ξ → (τ.subst σ).AllValidLifetimes Γ := by
  have hL : σ.lft = σ.applyLft := by rfl
  have hT : σ.ty = σ.applyTy := by rfl
  have hopt : ∀ {α}, BC.LftLiveOpt Ξ α → BC.LftLiveOpt Γ (α.map σ.applyLft) := by
    intro α ha
    cases α with
    | none => trivial
    | some α => exact hlive α ha
  intro τ
  induction τ using BC.Value.induct with
  | symbolic s l => intro h; simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
  | ifThenElse s left right ihl ihr =>
      intro h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      exact ⟨ihl h.1, ihr h.2⟩
  | lit l => intro h; simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
  | fnPtr τs τ ihs ih =>
      intro h
      simp only [BC.Value.subst]
      exact ⟨allValid_list_subst ihs h.1, ih h.2⟩
  | var a => intro h; simpa only [BC.Value.subst, hT] using hvars a
  | tuple τs ih =>
      intro h
      simp only [BC.Value.subst]
      exact allValid_list_subst ih h
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [BC.Value.subst, hL]
      exact ⟨hopt h.1, ihp h.2.1, ihc h.2.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [BC.Value.subst, hL]
      exact ⟨hopt h.1, hopt h.2.1, ihp h.2.2.1,
        ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro h
      simp only [BC.Value.subst, hL]
      exact ⟨hopt h.1, hopt h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | shrBorrow α τ ih =>
      intro h
      simp only [BC.Value.subst, hL]
      exact ⟨hopt h.1, ih h.2⟩
  | mutLoan α τ ih =>
      intro h
      simp only [BC.Value.subst, hL]
      exact ⟨hopt h.1, ih h.2⟩
  | shrLoan α τ ih =>
      intro h
      simp only [BC.Value.subst, hL]
      exact ⟨hopt h.1, ih h.2⟩
  | box τ ih => simpa only [BC.Value.subst, BC.Value.AllValidLifetimes] using ih
  | adt T αs τs ih =>
      intro h
      simp only [BC.Value.subst, hL]
      refine ⟨?_, allValid_list_subst ih h.2⟩
      intro α ha
      obtain ⟨β, hb, rfl⟩ := List.mem_map.mp ha
      exact hopt (h.1 β hb)
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [BC.Value.subst]
      exact allValid_list_subst ihυ h
  | bot τ ih => intro h; simp only [BC.Value.subst, BC.Value.AllValidLifetimes]

private theorem allLive_list_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    {τs : List BC.Value}
    (h : ∀ τ ∈ τs, τ.AllLiveLifetimes Ξ → (τ.subst σ).AllLiveLifetimes Γ)
    (ha : BC.Values.AllLiveLifetimes Ξ τs) :
    BC.Values.AllLiveLifetimes Γ (τs.map (BC.Value.subst σ)) := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (List.mem_cons_self ..) ha.1,
        ih (fun υ hυ => h υ (List.mem_cons_of_mem _ hυ)) ha.2⟩

theorem allLive_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hvars : ∀ a, (σ.applyTy a).AllLiveLifetimes Γ) :
    ∀ {τ : BC.Value}, τ.AllLiveLifetimes Ξ → (τ.subst σ).AllLiveLifetimes Γ := by
  have hL : σ.lft = σ.applyLft := by rfl
  have hT : σ.ty = σ.applyTy := by rfl
  have hopt : ∀ {α}, BC.LftLiveNonempty Ξ α → BC.LftLiveNonempty Γ (α.map σ.applyLft) := by
    intro α ha
    cases α with
    | none => exact ha.elim
    | some α => exact hlive α ha
  intro τ
  induction τ using BC.Value.induct with
  | symbolic s l => intro h; simp only [BC.Value.subst, BC.Value.AllLiveLifetimes]
  | ifThenElse s left right ihl ihr =>
      intro h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes]
      exact ⟨ihl h.1, ihr h.2⟩
  | lit l => intro h; simp only [BC.Value.subst, BC.Value.AllLiveLifetimes]
  | fnPtr τs τ ihs ih =>
      intro h
      simp only [BC.Value.subst]
      exact ⟨allLive_list_subst ihs h.1, ih h.2⟩
  | var a => intro h; simpa only [BC.Value.subst, hT] using hvars a
  | tuple τs ih =>
      intro h
      simp only [BC.Value.subst]
      exact allLive_list_subst ih h
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [BC.Value.subst, hL]
      exact ⟨hopt h.1, ihp h.2.1, ihc h.2.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [BC.Value.subst, hL]
      exact ⟨hopt h.1, hopt h.2.1, ihp h.2.2.1,
        ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro h
      simp only [BC.Value.subst, hL]
      exact ⟨hopt h.1, hopt h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | shrBorrow α τ ih =>
      intro h
      simp only [BC.Value.subst, hL]
      exact ⟨hopt h.1, ih h.2⟩
  | mutLoan α τ ih =>
      intro h
      simp only [BC.Value.subst, hL]
      exact ⟨hopt h.1, ih h.2⟩
  | shrLoan α τ ih =>
      intro h
      simp only [BC.Value.subst, hL]
      exact ⟨hopt h.1, ih h.2⟩
  | box τ ih => simpa only [BC.Value.subst, BC.Value.AllLiveLifetimes] using ih
  | adt T αs τs ih =>
      intro h
      simp only [BC.Value.subst, hL]
      refine ⟨?_, allLive_list_subst ih h.2⟩
      intro α ha
      obtain ⟨β, hb, rfl⟩ := List.mem_map.mp ha
      exact hopt (h.1 β hb)
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [BC.Value.subst]
      exact allLive_list_subst ihυ h
  | bot τ ih => intro h; simp only [BC.Value.subst, BC.Value.AllLiveLifetimes]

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

theorem wellFormed_typeVars {D : BC.DeclCtx} {Δ : BC.TyVarCtx} :
    ∀ {τ : BC.Value}, τ.WellFormed D Δ → ∀ a ∈ τ.typeVars, a ∈ Δ.names := by
  intro τ
  induction τ using BC.Value.induct with
  | symbolic s l => intro h; simp [BC.Value.typeVars]
  | ifThenElse s left right ihl ihr =>
      intro h a ha
      simp only [BC.Value.WellFormed] at h
      simp only [BC.Value.typeVars] at ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact ihl h.2.1 a ha
      · exact ihr h.2.2 a ha
  | lit l => intro h; simp [BC.Value.typeVars]
  | fnPtr τs τ ihs ih =>
      intro h
      simp only [BC.Value.WellFormed] at h
      simp only [BC.Value.typeVars]
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact fold_union_forall (by simp) (fun τ' hτ' => ihs τ' hτ' (h.1 τ' hτ')) a ha
      · exact ih h.2 a ha
  | var x =>
      intro h a ha
      have he : a = x := by simpa only [BC.Value.typeVars, Finset.mem_singleton] using ha
      subst a
      simp only [BC.Value.WellFormed] at h
      exact h
  | tuple τs ih =>
      intro h
      simp only [BC.Value.WellFormed] at h
      simp only [BC.Value.typeVars]
      exact fold_union_forall (by simp) (fun τ hτ => ih τ hτ (h τ hτ))
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h a ha
      simp only [BC.Value.WellFormed] at h
      simp only [BC.Value.typeVars] at ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact ihp h.2.1 a ha
      · exact ihc h.2.2 a ha
  | resLoan α p c β f ihp ihc ihf =>
      intro h a ha
      simp only [BC.Value.WellFormed] at h
      simp only [BC.Value.typeVars, Finset.mem_union] at ha
      rcases ha with (ha | ha) | ha
      · exact ihp h.2.2.1 a ha
      · exact ihc h.2.2.2.1 a ha
      · exact ihf h.2.2.2.2 a ha
  | resBorrow α p β f ihp ihf =>
      intro h a ha
      simp only [BC.Value.WellFormed] at h
      simp only [BC.Value.typeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact ihp h.2.1 a ha
      · exact ihf h.2.2 a ha
  | shrBorrow α τ ih => simpa only [BC.Value.WellFormed, BC.Value.typeVars] using ih
  | mutLoan α τ ih => simpa only [BC.Value.WellFormed, BC.Value.typeVars] using ih
  | shrLoan α τ ih => simpa only [BC.Value.WellFormed, BC.Value.typeVars] using ih
  | box τ ih => simpa only [BC.Value.WellFormed, BC.Value.typeVars] using ih
  | adt T αs τs ih =>
      intro h
      simp only [BC.Value.WellFormed] at h
      simp only [BC.Value.typeVars]
      exact fold_union_forall (by simp) (fun τ hτ => ih τ hτ (h.2 τ hτ))
  | cons T n τs υs ihτ ihυ =>
      intro h a ha
      simp only [BC.Value.WellFormed] at h
      simp only [BC.Value.typeVars] at ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact fold_union_forall (by simp)
          (fun τ hτ => ihτ τ hτ (h.1 τ hτ)) a ha
      · exact fold_union_forall (by simp)
          (fun υ hυ => ihυ υ hυ (h.2.2 υ hυ)) a ha
  | bot τ ih => simpa only [BC.Value.WellFormed, BC.Value.typeVars] using ih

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
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact BC.Value.AllLiveLifetimes.monoLive
      (fun α hα => (liftContext_live _ _ _ α).mpr (Or.inl hα)) _
      (hargs _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi))))
  · rw [hfallback a ha]
    trivial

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
