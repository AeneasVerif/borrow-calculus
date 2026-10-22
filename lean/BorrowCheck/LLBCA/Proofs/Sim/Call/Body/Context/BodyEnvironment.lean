module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Reorganization.BodyEnding
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.DeclaredEntry

@[expose] public section

namespace BorrowCheck.LLBCA.Call

def substEnv (σ : BC.Subst) (Ω : BC.Env) : BC.Env :=
  ⟨Ω.bindings.map (fun p => (p.1, p.2.subst σ))⟩

theorem declaredEnv_eq_substEnv (f_d : BC.FunDecl) (σ : BC.Subst) :
    declaredEnv f_d σ = substEnv σ f_d.env := rfl

theorem funDecl_env_wellFormed {D : BC.DeclCtx} {f_d : BC.FunDecl}
    (hwf : f_d.WellFormed D) :
    ∀ p ∈ f_d.env.bindings, p.2.WellFormed D f_d.tyVarCtx := by
  rcases hwf with ⟨_, _, _, _, _, _, _, _, _, _, hall, _, _⟩
  intro p hp
  simp only [BC.FunDecl.env, List.mem_append, List.mem_map, List.mem_reverse,
    List.mem_singleton] at hp
  rcases hp with (⟨q, hq, rfl⟩ | hp) | rfl
  · simpa only [BC.Value.WellFormed.bot_iff] using
      (hall q.2 (List.mem_append_left _ (List.mem_map.mpr
        ⟨q, List.mem_append_right _ hq, rfl⟩)))
  · exact hall p.2 (List.mem_append_left _ (List.mem_map.mpr
      ⟨p, List.mem_append_left _ hp, rfl⟩))
  · simpa only [BC.Value.WellFormed.bot_iff] using
      (hall f_d.output (List.mem_append_right _ (List.mem_singleton_self _)))

private theorem subst_bindings_relation {σ : BC.Subst}
    {R S : BC.Value → BC.Value → Prop} {P : BC.Value → Prop} {xs ys : List (String × BC.Value)}
    (hmap : ∀ a b, R a b → P a → S (a.subst σ) (b.subst σ))
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ R p.2 q.2) xs ys) :
    (∀ p ∈ xs, P p.2) →
    List.Forall₂ (fun p q => p.1 = q.1 ∧ S p.2 q.2)
      (xs.map (fun p => (p.1, p.2.subst σ))) (ys.map (fun p => (p.1, p.2.subst σ))) := by
  induction h with
  | nil => intro ha; exact .nil
  | @cons p q xs ys hp ht ih =>
      intro ha
      exact .cons ⟨hp.1, hmap _ _ hp.2 (ha p (List.mem_cons_self ..))⟩
        (ih (fun r hr => ha r (List.mem_cons_of_mem _ hr)))

theorem envSubtype_subst {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx}
    {Ξ Γ : BC.LftCtx} {σ : BC.Subst} {Ω Ω' : BC.Env}
    (hD : D.WellFormed) (B : Finset String)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hbound : ∀ x, BC.TyVarForget Δ_d x → x ∈ B)
    (hnamesB : ∀ x ∈ Δ_d.names, x ∈ B)
    (hvars : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy x))
    (hwf : ∀ x, BC.TyVarForget Δ_d x → (σ.applyTy x).WellFormed D Δ)
    (hσ : ∀ x ∈ Δ_d.names, (σ.applyTy x).WellFormed D Δ)
    (hcallv : ∀ x, BC.TyVarCallable Δ_d x →
      x ∈ Δ_d.names ∧ (σ.applyTy x).Callable D Δ)
    (ha : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ_d) (h : BC.EnvSubtype D Δ_d Ξ Ω Ω') :
    BC.EnvSubtype D Δ Γ (substEnv σ Ω) (substEnv σ Ω') := by
  unfold BC.EnvSubtype at h ⊢
  apply subst_bindings_relation ?_ h ha
  intro a b hs ha
  simpa only [Finset.image_empty] using
    subtype_subst hD B hm hbound hnamesB hvars hwf hσ hcallv ha.toLayout ha.toCS hs

theorem callee_endLifetimes_subst {D : BC.DeclCtx}
    {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω : Env}
    {Alpha : Finset Lifetime} {τ τ' : BC.Value}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs Ω)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hgroup : BC.EndableLifetimeCtx Ξ Alpha)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hcall : ∀ j τ, τs[j]? = some τ → f_d.callableClause j = true →
      τ.Callable D Δ)
    (hcl : ∀ a, (σ.ty a).ClosedIn []) (Z : Finset Lifetime)
    (hZ : ∀ a, (σ.ty a).allLifetimes ⊆ Z)
    (ha : τ.ArityOk D) (h : τ.EndLifetimes D f_d.tyVarCtx (Ξ.killSet Alpha) τ') :
    (τ.subst σ).EndLifetimes D Δ
      ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft)) (τ'.subst σ) := by
  have hctx := liftContext_killSet hσlft hfresh hsig hgroup
  have hm : FrozenForget.LftMorphism (Option.map σ.applyLft)
      (Ξ.killSet Alpha) ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft)) := by
    rw [hctx]
    exact liftContext_source_morphism hσlft hfresh
      (fun α ha => hgroup.frozen_live (hsig α ha))
  have htypes : ∀ a ∈ f_d.tyVarCtx.names, (σ.applyTy a).WellFormed D Δ := by
    intro a ha
    change a ∈ f_d.typeVars at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))
  apply endLifetimes_subst hD (fun hd => hm.dead hd) ?_ ?_ hcl Z hZ htypes
    (fun a hc => (callee_type_variable_callableShape hσty hcall a hc).2)
    (fun a hn => hfallback a hn) h ha
  · intro α ha
    rw [hctx]
    exact (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)
  · intro a
    rw [hctx]
    exact BC.Value.AllValidLifetimes.monoLive
      (fun α ha => (liftContext_live _ _ _ α).mpr (Or.inl ha))
      (callee_type_variable_allValid hσty hfallback hl a)

/-- The caller-context argument check suffices for actual callee-local
ending. All morphism, variable and guard obligations come from the call site. -/
theorem callee_endable_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω : Env}
    {Alpha : Finset Lifetime} {τ : BC.Value}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs Ω)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hgroup : BC.EndableLifetimeCtx Ξ Alpha)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hcall : ∀ j τ, τs[j]? = some τ → f_d.callableClause j = true →
      τ.Callable D Δ)
    (ha : τ.WellFormedLayout D f_d.tyVarCtx) (hcs : τ.WellFormedCS D f_d.tyVarCtx)
    (he : τ.Endable D f_d.tyVarCtx (Ξ.killSet Alpha)) :
    (τ.subst σ).Endable D Δ ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft)) := by
  have hctx := liftContext_killSet hσlft hfresh hsig hgroup
  have hmk : FrozenForget.LftMorphism (Option.map σ.applyLft)
      (Ξ.killSet Alpha) ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft)) := by
    rw [hctx]
    exact liftContext_source_morphism hσlft hfresh
      (fun α ha => hgroup.frozen_live (hsig α ha))
  have hback : ∀ {α : Option Lifetime},
      BC.LftDead ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
        (α.map σ.lft) → BC.LftDead (Ξ.killSet Alpha) α := by
    intro α hd
    rw [hctx] at hd
    rcases α with _ | α
    · exact .empty
    · exact .mem (fun hl => hd.not_live ((liftContext_live _ _ _ _).mpr
        (Or.inr ⟨α, hl, rfl⟩)))
  have horder : ∀ c ∈ Γ.constraints,
      BC.LftLe ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
        (some c.shorter) (some c.longer) := by
    rw [hctx]
    exact fun _ hc => liftContext_caller_constraint hc
  have htypes : ∀ a ∈ f_d.tyVarCtx.names, (σ.applyTy a).WellFormed D Δ := by
    intro a ha
    change a ∈ f_d.typeVars at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))
  apply endable_subst hD f_d.typeVars.toFinset
    hmk hback (type_variable_forget_support f_d) (type_variable_names_support f_d)
    (callee_type_variable_forgettable hD hσty hw hl hf horder)
    (callee_type_variable_wellFormed hσty hw) htypes
    (callee_type_variable_callableShape hσty hcall) ?_ ha hcs he
  exact callee_type_variable_endable hσty hfallback (fun τ hτ =>
    type_argument_endable_lift hD (liftContext_endable hσlft hfresh hsig hgroup)
      (hw τ hτ) (hl τ hτ) (heargs τ hτ))

/-- The actual source ending rule is instantiated as an actual target rule,
with both guards and the exact resulting context/environment proved. -/
theorem callee_reorg_end {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω_r : Env}
    {Alpha : Finset Lifetime} {Ω Ω' : BC.Env}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs Ω_r)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hcall : ∀ j τ, τs[j]? = some τ → f_d.callableClause j = true →
      τ.Callable D Δ)
    (hcl : ∀ a, (σ.ty a).ClosedIn []) (Z : Finset Lifetime)
    (hZ : ∀ a, (σ.ty a).allLifetimes ⊆ Z)
    (ha : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (hgroup : BC.EndableLifetimeCtx Ξ Alpha)
    (he : BC.Endable D f_d.tyVarCtx (Ξ.killSet Alpha) Ω)
    (hfinish : BC.Env.EndLifetimes D f_d.tyVarCtx (Ξ.killSet Alpha) Ω Ω') :
    BC.DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ (Ξ.killSet Alpha) σ.applyLft) (substEnv σ Ω') := by
  refine .endLifetimes (Alpha := Alpha.image σ.applyLft)
    (liftContext_endable hσlft hfresh hsig hgroup) ?_ ?_
    (liftContext_killSet hσlft hfresh hsig hgroup).symm
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact callee_endable_subst hD hσlft hσty hfallback hfresh hsig hgroup
      hw hl heargs hf hcall (ha q hq).toLayout (ha q hq).toCS (he q hq)
  · unfold BC.Env.EndLifetimes at hfinish ⊢
    exact subst_bindings_relation
      (fun _ _ hs ha =>
        callee_endLifetimes_subst hD hσlft hσty hfallback hfresh hsig hgroup hw hl hcall hcl Z hZ
          ha hs)
      hfinish (fun p hp => (ha p hp).toLayout.arityOk)

theorem callee_reorg_subtype {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω_r : Env} {Ω Ω' : BC.Env}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs Ω_r)
    (hsig : ∀ α ∈ f_d.lifetimes, BC.LftLive Ξ α)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hcall : ∀ j τ, τs[j]? = some τ → f_d.callableClause j = true →
      τ.Callable D Δ)
    (hcl : ∀ a, (σ.ty a).ClosedIn [])
    (ha : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (h : BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω')
    (hvalid : BC.Env.AllValidLifetimes Ξ Ω') :
    BC.DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω') := by
  have htypes : ∀ a ∈ f_d.tyVarCtx.names, (σ.applyTy a).WellFormed D Δ := by
    intro a ha
    change a ∈ f_d.typeVars at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))
  refine .subtype rfl ?_ ?_
  · exact envSubtype_subst hD f_d.typeVars.toFinset
      (liftContext_source_morphism hσlft hfresh hsig) (type_variable_forget_support f_d)
      (type_variable_names_support f_d)
      (callee_type_variable_forgettable hD hσty hw hl hf
        (fun _ hc => liftContext_caller_constraint hc))
      (callee_type_variable_wellFormed hσty hw) htypes
      (callee_type_variable_callableShape hσty hcall) (fun p hp => (ha p hp).toWF) h
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact callee_allValid_subst hσty hfallback hcl hl (hvalid q hq)

end BorrowCheck.LLBCA.Call

end
