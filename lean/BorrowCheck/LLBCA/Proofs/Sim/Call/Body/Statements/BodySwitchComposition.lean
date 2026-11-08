module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodySourceOutcome
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Compose ordinary switch branches after immutable place access. The approved
    place grammar has no operand evaluation or intermediate environment, and
    coverage uses literal membership, including singleton literal types. -/
theorem switch_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {Γ Ξ : BC.LftCtx} {σ : BC.RenSubst} {Ω : BC.Env} {p : BC.Place} {π : BC.Path}
    {τ_lit : BC.Ty} {branches : BC.PartialMap BC.Literal.Val BC.Block}
    {fallback : Option BC.Block} {Out : Set BC.Outcome}
    (ha : BC.Env.PlaceProj (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      p .immut τ_lit π)
    (hlit : τ_lit.IsLitType)
    (hcover : fallback = none → ∀ lv : BC.Literal.Val, lv.HasType τ_lit →
      lv ∈ branches)
    (hbranches : ∀ (lv : BC.Literal.Val) (b : BC.Block), branches[lv]? = some b →
      ∃ Out_i, BC.EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
        (BC.Block.subst σ b) Out_i ∧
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
  have hchoices : ∀ lv : BC.Literal.Val, ∃ C : Set BC.Outcome,
      (∀ b : BC.Block, branches[lv]? = some b →
        BC.EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
          (BC.Block.subst σ b) C) ∧
      ∀ o ∈ C, SourceOutcome D f_d Γ σ Out o := by
    intro lv
    cases hi : branches[lv]? with
    | none =>
        refine ⟨∅, ?_, ?_⟩
        · intro b hb
          cases hb
        · intro o ho
          cases ho
    | some b =>
        obtain ⟨C, he, hw⟩ := hbranches lv b hi
        refine ⟨C, ?_, hw⟩
        intro b' hb
        have hb' := Option.some.inj hb
        subst b'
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
  refine ⟨{o | (∃ lv, o ∈ outs lv) ∨ o ∈ out_f}, ?_, ?_⟩
  · refine .switch (Outs := fun lv _ => outs lv) (Out_other := out_f) rfl ha hlit ?_ ?_ ?_ ?_ ?_
    · intro hf lv hτ
      have hf' : fallback = none := by
        simpa only [substFallback_eq_map, Option.map_eq_none_iff] using hf
      rw [substLitBranches_eq_map]
      exact BC.PartialMap.mem_map.mpr (hcover hf' lv hτ)
    · intro lv hlv
      obtain ⟨bl, hbl⟩ : ∃ bl, (BC.Statement.substLitBranches σ branches)[lv]'hlv = bl :=
        ⟨_, rfl⟩
      have hb : (BC.Statement.substLitBranches σ branches)[lv]? = some bl := by
        rw [← hbl]
        exact BC.PartialMap.getElem?_eq_some_iff.2 ⟨hlv, rfl⟩
      rw [hbl]
      rw [substLitBranches_eq_map] at hb
      obtain ⟨b₀, hb₀, rfl⟩ := BC.PartialMap.exists_of_getElem?_map hb
      exact hevals lv b₀ hb₀
    · intro lv _ o ho
      exact Or.inl ⟨lv, ho⟩
    · intro b hb
      rw [substFallback_eq_map] at hb
      obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact heval_f b₀ hb₀
    · intro b hb o ho
      exact Or.inr ho
  · intro o ho
    rcases ho with ⟨lv, hi⟩ | hf
    · exact hwitnesses lv o hi
    · exact hwitness_f o hf

end BorrowCheck.LLBCA.Call

end
