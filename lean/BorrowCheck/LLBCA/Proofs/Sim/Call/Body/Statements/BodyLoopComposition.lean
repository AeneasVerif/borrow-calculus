module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodySourceOutcome

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem loop_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {Γ : LLBCA.LftCtx} {Ξ Ξ_f : BC.LftCtx} {σ : BC.Subst} {Ω Ω_f : BC.Env}
    {b : BC.Block} {Out_b Out_b' : Set BC.Outcome}
    (hle : (liftContext Γ Ξ σ.applyLft).Le (liftContext Γ Ξ_f σ.applyLft))
    (hfrozen : ∀ γ ∈ (liftContext Γ Ξ σ.applyLft).frozen,
      ∀ γ' ∈ (liftContext Γ Ξ σ.applyLft).frozen,
      BC.LftLe (liftContext Γ Ξ_f σ.applyLft) (some γ) (some γ') →
        BC.LftLe (liftContext Γ Ξ σ.applyLft) (some γ) (some γ'))
    (hsub : BC.EnvSubtype D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω) (substEnv σ Ω_f))
    (hall : BC.Env.AllValidLifetimes (liftContext Γ Ξ_f σ.applyLft) (substEnv σ Ω_f))
    (hbody : BC.EvalBlock D Δ (liftContext Γ Ξ_f σ.applyLft) (substEnv σ Ω_f)
      (BC.Block.subst σ b) Out_b')
    (hwitness : ∀ o ∈ Out_b', SourceOutcome D f_d Γ σ Out_b o)
    (hnonunit : ∀ o ∈ Out_b, ∀ r Ξ₀ Ω₀, o = .state r Ξ₀ Ω₀ → r ≠ .unit)
    (hback : ∀ Ξ₀ Ω₀, BC.Outcome.state (.continue 0) Ξ₀ Ω₀ ∈ Out_b →
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ₀.frozen) →
      (∀ p ∈ Ω₀.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      (liftContext Γ Ξ₀ σ.applyLft).Le (liftContext Γ Ξ_f σ.applyLft) ∧
        BC.EnvSubtype D Δ (liftContext Γ Ξ₀ σ.applyLft) (substEnv σ Ω₀) (substEnv σ Ω_f)) :
    ∃ Out, BC.EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (.loop (BC.Block.subst σ b)) Out ∧
      ∀ o ∈ Out, SourceOutcome D f_d Γ σ {q | ∃ p ∈ Out_b, p.lift = some q} o := by
  refine ⟨{q | ∃ p ∈ Out_b', p.lift = some q}, ?_, ?_⟩
  · refine .loop rfl hle.1 hsub hfrozen hall hbody ?_ ?_ rfl
    · intro o ho r Ξ₀ Ω₀ he
      subst o
      obtain ⟨Ξ_s, Ω_s, hm, hΞ, hΩ, hsig, hw⟩ := (hwitness _ ho).preimage
      exact hnonunit _ hm r Ξ_s Ω_s rfl
    · intro o ho Ξ₀ Ω₀ he
      subst o
      obtain ⟨Ξ_s, Ω_s, hm, hΞ, hΩ, hsig, hw⟩ := (hwitness _ ho).preimage
      rw [hΞ, hΩ]
      have h := hback Ξ_s Ω_s hm hsig hw
      exact ⟨h.1.1, h.2⟩
  · intro o ho
    obtain ⟨p, hp, hl⟩ := ho
    exact (hwitness p hp).lift hl

end BorrowCheck.LLBCA.Call

end
