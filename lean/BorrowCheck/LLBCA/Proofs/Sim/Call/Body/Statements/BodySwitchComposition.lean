module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodySourceOutcome

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Compose ordinary switch branches after immutable place access. The approved
    place grammar has no operand evaluation or intermediate environment, and
    coverage uses literal membership, including singleton literal types. -/
theorem switch_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {Γ Ξ : BC.LftCtx} {σ : BC.Subst} {Ω : BC.Env} {p : BC.Place} {π : BC.Path}
    {τ_lit : BC.Value} {branches : List (BC.Literal.Val × BC.Block)}
    {fallback : Option BC.Block} {Out : Set BC.Outcome}
    (ha : BC.EnvAccess (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      p .immut τ_lit π)
    (hlit : τ_lit.IsLitType)
    (hcover : fallback = none → ∀ lv : BC.Literal.Val, lv.HasType τ_lit →
      ∃ br ∈ branches, br.1 = lv)
    (hbranches : ∀ (i : Nat) (br : BC.Literal.Val × BC.Block), branches[i]? = some br →
      ∃ Out_i, BC.EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
        (BC.Block.subst σ br.2) Out_i ∧
        ∀ o ∈ Out_i, SourceOutcome D f_d Γ σ Out o)
    (hfallback : ∀ b, fallback = some b →
      ∃ Out_f, BC.EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
        (BC.Block.subst σ b) Out_f ∧
        ∀ o ∈ Out_f, SourceOutcome D f_d Γ σ Out o) :
    ∃ Out', BC.EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (.switch p (BC.Statement.substLitBranches σ branches)
        (BC.Statement.substFallback σ fallback)) Out' ∧
      ∀ o ∈ Out', SourceOutcome D f_d Γ σ Out o := by
  classical
  have hchoices : ∀ i : Nat, ∃ C : Set BC.Outcome,
      (∀ br : BC.Literal.Val × BC.Block, branches[i]? = some br →
        BC.EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
          (BC.Block.subst σ br.2) C) ∧
      ∀ o ∈ C, SourceOutcome D f_d Γ σ Out o := by
    intro i
    cases hi : branches[i]? with
    | none =>
        refine ⟨∅, ?_, ?_⟩
        · intro br hb
          cases hb
        · intro o ho
          cases ho
    | some br =>
        obtain ⟨C, he, hw⟩ := hbranches i br hi
        refine ⟨C, ?_, hw⟩
        intro br' hb
        have hb' := Option.some.inj hb
        subst br'
        exact he
  choose outs hevals hwitnesses using hchoices
  have hfchoice : ∃ C : Set BC.Outcome,
      (∀ b, fallback = some b →
        BC.EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
          (BC.Block.subst σ b) C) ∧
      ∀ o ∈ C, SourceOutcome D f_d Γ σ Out o := by
    cases fallback with
    | none =>
        refine ⟨∅, ?_, ?_⟩
        · intro b hb
          cases hb
        · intro o ho
          cases ho
    | some b =>
        obtain ⟨C, he, hw⟩ := hfallback b rfl
        refine ⟨C, ?_, hw⟩
        intro b' hb
        have hb' := Option.some.inj hb
        subst b'
        exact he
  obtain ⟨out_f, heval_f, hwitness_f⟩ := hfchoice
  refine ⟨{o | (∃ i, o ∈ outs i) ∨ o ∈ out_f}, ?_, ?_⟩
  · refine .switch (outs := outs) (out_other := out_f) rfl ha hlit ?_ ?_ ?_ ?_ ?_
    · intro hf lv hτ
      have hf' : fallback = none := by
        simpa only [substFallback_eq_map, Option.map_eq_none_iff] using hf
      obtain ⟨br, hbr, he⟩ := hcover hf' lv hτ
      refine ⟨(br.1, BC.Block.subst σ br.2), ?_, he⟩
      rw [substLitBranches_eq_map]
      exact List.mem_map.mpr ⟨br, hbr, rfl⟩
    · intro i br hb
      rw [substLitBranches_eq_map, List.getElem?_map] at hb
      obtain ⟨br₀, hbr₀, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact hevals i br₀ hbr₀
    · intro i br hb o ho
      exact Or.inl ⟨i, ho⟩
    · intro b hb
      rw [substFallback_eq_map] at hb
      obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact heval_f b₀ hb₀
    · intro b hb o ho
      exact Or.inr ho
  · intro o ho
    rcases ho with ⟨i, hi⟩ | hf
    · exact hwitnesses i o hi
    · exact hwitness_f o hf

end BorrowCheck.LLBCA.Call

end
