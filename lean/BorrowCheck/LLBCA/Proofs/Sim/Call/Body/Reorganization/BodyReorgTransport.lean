module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyRenaming
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem directReorg_frozen_eq {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env}
    (h : BC.DirectReorg D Δ Ξ Ω Ξ' Ω') : Ξ'.frozen = Ξ.frozen := by
  cases h with
  | subtype hΓ hs hv => exact congrArg BC.LftCtx.frozen hΓ
  | equiv hle hge hΩ =>
      ext α
      exact ⟨hge.2.1 α, hle.2.1 α⟩
  | freshLifetime hf hΓ hΩ => subst Ξ'; rfl
  | addConstraint ha hb hΓ hΩ => subst Ξ'; rfl
  | @collapseLifetimes ρ α β hm he hn hfixed hΓ hΩ =>
      subst Ξ'
      change Ξ.frozen.image ρ = Ξ.frozen
      calc
        _ = Ξ.frozen.image id := by
          apply Finset.image_congr
          intro γ hγ
          exact hfixed γ (fun he => hn (he ▸ hγ))
        _ = Ξ.frozen := by simp
  | substLifetimes hinj hfixed hΓ hΩ =>
      subst Ξ'
      calc
        _ = Ξ.frozen.image id := Finset.image_congr hfixed
        _ = Ξ.frozen := by simp
  | endLifetimes hgroup he hfinish hΓ =>
      subst Ξ'
      exact hgroup.killSet_frozen

private theorem forall₂_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {R : (String × BC.Value) → (String × BC.Value) → Prop}
    {xs ys : List (String × BC.Value)}
    (hmap : ∀ p q, R p q → p.2.WellFormed D Δ → q.2.WellFormed D Δ)
    (h : List.Forall₂ R xs ys) :
    (∀ p ∈ xs, p.2.WellFormed D Δ) → ∀ q ∈ ys, q.2.WellFormed D Δ := by
  induction h with
  | nil => intro hw q hq; simp at hq
  | @cons p q xs ys hp ht ih =>
      intro hw r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hmap p r hp (hw p (List.mem_cons_self ..))
      · exact ih (fun s hs => hw s (List.mem_cons_of_mem _ hs)) r hr

theorem envSubtype_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ : BC.LftCtx} {Ω Ω' : BC.Env} (hD : D.WellFormed)
    (h : BC.EnvSubtype D Δ Ξ Ω Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) :
    ∀ q ∈ Ω'.bindings, q.2.WellFormed D Δ :=
  forall₂_wellFormed (fun _ _ hs hw => (BC.Subtype.wellFormed_iff hD hs.2).mp hw) h hw

theorem directReorg_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env} (hD : D.WellFormed)
    (h : BC.DirectReorg D Δ Ξ Ω Ξ' Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) :
    ∀ q ∈ Ω'.bindings, q.2.WellFormed D Δ := by
  cases h with
  | subtype hΓ hs hv =>
      exact envSubtype_wellFormed hD hs hw
  | equiv hle hge hΩ => subst Ω'; exact hw
  | freshLifetime hf hΓ hΩ => subst Ω'; exact hw
  | addConstraint ha hb hΓ hΩ => subst Ω'; exact hw
  | collapseLifetimes hm he hn hfixed hΓ hΩ =>
      subst Ω'
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact BC.Value.WellFormed.renameLifetimes _ (hw p hp)
  | substLifetimes hinj hfixed hΓ hΩ =>
      subst Ω'
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact BC.Value.WellFormed.renameLifetimes _ (hw p hp)
  | endLifetimes hgroup he hfinish hΓ =>
      exact forall₂_wellFormed
        (fun _ _ hs hw => (BC.Value.EndLifetimes.wellFormed_compat hD hs.2).1.mp hw)
        hfinish hw

/-- Transport the actual source closure, deriving every intermediate signature
and value premise from preservation rather than assuming them for the chain. -/
theorem callee_reorg_preserving_source {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ Ξ' : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω_r : Env} {Ω Ω' : BC.Env}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs Ω_r)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ ∅)
    (hf : ∀ j τ inside, τs[j]? = some τ → f_d.forgetClause j = some inside →
      BC.Forgettable D Δ Γ ∅ inside τ)
    (hΩ : ∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx)
    (h : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω') ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormed D f_d.tyVarCtx) := by
  have key : ∀ {s t : BC.LftCtx × BC.Env},
      Relation.ReflTransGen (fun s t : BC.LftCtx × BC.Env =>
        BC.DirectReorg D f_d.tyVarCtx s.1 s.2 t.1 t.2) s t →
      (∀ α ∈ f_d.lifetimes, α ∈ s.1.frozen) →
      (∀ p ∈ s.2.bindings, p.2.WellFormed D f_d.tyVarCtx) →
      BC.Reorg D Δ (liftContext Γ s.1 σ.applyLft) (substEnv σ s.2)
        (liftContext Γ t.1 σ.applyLft) (substEnv σ t.2) ∧
        (∀ α ∈ f_d.lifetimes, α ∈ t.1.frozen) ∧
        (∀ p ∈ t.2.bindings, p.2.WellFormed D f_d.tyVarCtx) := by
    intro s t hr
    induction hr with
    | refl => intro hs hw; exact ⟨.refl, hs, hw⟩
    | @tail t u hpre hstep ih =>
        intro hs hw₀
        obtain ⟨hpre', hs', hw'⟩ := ih hs hw₀
        have hstep' := callee_directReorg hD hσlft hσty hfallback hfresh hs'
          hw hl heargs hf (fun p hp => (hw' p hp).arityOk) hstep
        refine ⟨hpre'.tail hstep', ?_, directReorg_wellFormed hD hstep hw'⟩
        intro α ha
        rw [directReorg_frozen_eq hstep]
        exact hs' α ha
  exact key h hsig hΩ

theorem callee_reorg {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ Ξ' : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω_r : Env} {Ω Ω' : BC.Env}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs Ω_r)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ ∅)
    (hf : ∀ j τ inside, τs[j]? = some τ → f_d.forgetClause j = some inside →
      BC.Forgettable D Δ Γ ∅ inside τ)
    (hΩ : ∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx)
    (h : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω') :=
  (callee_reorg_preserving_source hD hσlft hσty hfallback hfresh hsig hw hl heargs hf hΩ h).1

end BorrowCheck.LLBCA.Call

end
