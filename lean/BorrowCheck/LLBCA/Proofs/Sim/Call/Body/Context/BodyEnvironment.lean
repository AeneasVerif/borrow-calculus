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
      hall q.2 (List.mem_append_left _ (List.mem_map.mpr
        ⟨q, List.mem_append_right _ hq, rfl⟩))
  · exact hall p.2 (List.mem_append_left _ (List.mem_map.mpr
      ⟨p, List.mem_append_left _ hp, rfl⟩))
  · simpa only [BC.Value.WellFormed.bot_iff] using
      hall f_d.output (List.mem_append_right _ (List.mem_singleton_self _))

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
    (hvars : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy x))
    (hwf : ∀ x, BC.TyVarForget Δ_d x → (σ.applyTy x).WellFormed D Δ)
    (hσ : ∀ x ∈ Δ_d.names, (σ.applyTy x).WellFormed D Δ)
    (ha : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ_d) (h : BC.EnvSubtype D Δ_d Ξ Ω Ω') :
    BC.EnvSubtype D Δ Γ (substEnv σ Ω) (substEnv σ Ω') := by
  unfold BC.EnvSubtype at h ⊢
  apply subst_bindings_relation ?_ h ha
  intro a b hs ha
  simpa only [Finset.image_empty] using
    subtype_subst hD B hm hbound hvars hwf hσ ha hs

end BorrowCheck.LLBCA.Call

end
