module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodySourceOutcome
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Compose a transported head with recursively transported *source*
continuations. Aliased target states choose a source witness; neither context
nor value substitution is assumed injective. -/
theorem blockSeq_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {Γ Ξ Ξ_h : BC.LftCtx} {σ : BC.RenSubst} {Ω Ω_h : BC.Env}
    {s : BC.Statement} {b : BC.Block} {Out_s Out_s' : Set BC.Outcome}
    {cont : BC.Outcome → Set BC.Outcome}
    (hpre : BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ Ξ_h σ.applyLft) (substEnv σ Ω_h))
    (hhead : BC.EvalStmt D Δ (liftContext Γ Ξ_h σ.applyLft) (substEnv σ Ω_h)
      (s.subst σ) Out_s')
    (hwitness : ∀ o ∈ Out_s', SourceOutcome D f_d Γ σ Out_s o)
    (htail : ∀ Ξ₀ Ω₀, BC.Outcome.state .unit Ξ₀ Ω₀ ∈ Out_s →
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ₀.frozen) →
      (∀ p ∈ Ω₀.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      ∃ Out_t, BC.EvalBlock D Δ (liftContext Γ Ξ₀ σ.applyLft) (substEnv σ Ω₀)
        (BC.Block.subst σ b) Out_t ∧
        ∀ o ∈ Out_t, SourceOutcome D f_d Γ σ (cont (.state .unit Ξ₀ Ω₀)) o)
    (hexit : ∀ o ∈ Out_s, (∀ Ξ₀ Ω₀, o ≠ .state .unit Ξ₀ Ω₀) → cont o = {o}) :
    ∃ Out, BC.EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (BC.Block.subst σ (s :: b)) Out ∧
      ∀ o ∈ Out, SourceOutcome D f_d Γ σ {q | ∃ p ∈ Out_s, q ∈ cont p} o := by
  classical
  have hchoose : ∀ o : BC.Outcome, ∃ C : Set BC.Outcome,
      (o ∈ Out_s' → ∀ Ξ₀ Ω₀, o = .state .unit Ξ₀ Ω₀ →
        BC.EvalBlock D Δ Ξ₀ Ω₀ (BC.Block.subst σ b) C) ∧
      (o ∈ Out_s' → (∀ Ξ₀ Ω₀, o ≠ .state .unit Ξ₀ Ω₀) → C = {o}) ∧
      (o ∈ Out_s' → ∀ q ∈ C,
        SourceOutcome D f_d Γ σ {q | ∃ p ∈ Out_s, q ∈ cont p} q) := by
    intro o
    by_cases ho : o ∈ Out_s'
    · by_cases hu : ∃ Ξ₀ Ω₀, o = .state .unit Ξ₀ Ω₀
      · obtain ⟨Ξ₀, Ω₀, rfl⟩ := hu
        obtain ⟨Ξ_s, Ω_s, hmem, hΞ, hΩ, hsig, hw⟩ := (hwitness _ ho).preimage
        obtain ⟨C, heval, hC⟩ := htail Ξ_s Ω_s hmem hsig hw
        refine ⟨C, ?_, ?_, ?_⟩
        · intro hm Ξ₁ Ω₁ he
          injection he with hΞ₁ hΩ₁
          subst Ξ₁; subst Ω₁
          rw [hΞ, hΩ]
          exact heval
        · intro hm hn
          exact (hn Ξ₀ Ω₀ rfl).elim
        · intro hm q hq
          exact (hC q hq).mono (fun r hr => ⟨.state .unit Ξ_s Ω_s, hmem, hr⟩)
      · obtain ⟨o_s, hmem, he, hgood⟩ := hwitness o ho
        have hn : ∀ Ξ₀ Ω₀, o_s ≠ .state .unit Ξ₀ Ω₀ := by
          intro Ξ₀ Ω₀ hs
          apply hu
          refine ⟨liftContext Γ Ξ₀ σ.applyLft, substEnv σ Ω₀, ?_⟩
          simpa only [hs, substOutcome] using he
        refine ⟨{o}, ?_, ?_, ?_⟩
        · intro hm Ξ₀ Ω₀ hs
          exact (hu ⟨Ξ₀, Ω₀, hs⟩).elim
        · intro hm hn'
          rfl
        · intro hm q hq
          obtain rfl := Set.mem_singleton_iff.mp hq
          refine ⟨o_s, ⟨o_s, hmem, ?_⟩, he, hgood⟩
          rw [hexit o_s hmem hn]
          exact Set.mem_singleton _
    · refine ⟨∅, ?_, ?_, ?_⟩
      · intro hm
        exact (ho hm).elim
      · intro hm
        exact (ho hm).elim
      · intro hm
        exact (ho hm).elim
  choose cont' hcont' hexit' hout' using hchoose
  refine ⟨{q | ∃ o ∈ Out_s', q ∈ cont' o}, ?_, ?_⟩
  · simp only [BC.Block.subst]
    exact .seq (cont := fun o _ => cont' o) rfl hpre hhead hcont' hexit' (by ext q; simp)
  · intro q hq
    obtain ⟨o, ho, hcont⟩ := hq
    exact hout' o ho q hcont

end BorrowCheck.LLBCA.Call

end
