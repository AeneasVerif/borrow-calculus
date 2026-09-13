module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyNestedCall
public import BorrowCheck.BC.Proofs.EvalRvalue

@[expose] public section

namespace BorrowCheck.LLBCA.Call

def substOutcome (Γ : BC.LftCtx) (σ : BC.Subst) : BC.Outcome → BC.Outcome
  | .abort => .abort
  | .state r Ξ Ω => .state r (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)

theorem substOutcome_lift (Γ : BC.LftCtx) (σ : BC.Subst) (o : BC.Outcome) :
    (o.lift).map (substOutcome Γ σ) = (substOutcome Γ σ o).lift := by
  cases o with
  | abort => rfl
  | state r Ξ Ω =>
      cases r with
      | unit => rfl
      | «return» => rfl
      | «break» n => cases n with | zero => rfl | succ n => rfl
      | «continue» n => cases n with | zero => rfl | succ n => rfl

theorem substOutcome_state {Γ Ξ' : BC.LftCtx} {σ : BC.Subst}
    {o : BC.Outcome} {r : BC.Result} {Ω' : BC.Env}
    (h : substOutcome Γ σ o = .state r Ξ' Ω') :
    ∃ Ξ Ω, o = .state r Ξ Ω ∧ Ξ' = liftContext Γ Ξ σ.applyLft ∧ Ω' = substEnv σ Ω := by
  cases o with
  | abort => cases h
  | state r₀ Ξ Ω =>
      simp only [substOutcome, BC.Outcome.state.injEq] at h
      exact ⟨Ξ, Ω, congrArg (fun r => BC.Outcome.state r Ξ Ω) h.1, h.2.1.symm, h.2.2.symm⟩

theorem substLitBranches_eq_map (σ : BC.Subst) (bs : List (BC.Literal.Val × BC.Block)) :
    BC.Statement.substLitBranches σ bs = bs.map (fun b => (b.1, BC.Block.subst σ b.2)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      obtain ⟨lv, block⟩ := b
      simp only [BC.Statement.substLitBranches, List.map_cons, ih]

theorem substCtorBranches_eq_map (σ : BC.Subst) (bs : List (Nat × BC.Block)) :
    BC.Statement.substCtorBranches σ bs = bs.map (fun b => (b.1, BC.Block.subst σ b.2)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      obtain ⟨n, block⟩ := b
      simp only [BC.Statement.substCtorBranches, List.map_cons, ih]

theorem substFallback_eq_map (σ : BC.Subst) (b : Option BC.Block) :
    BC.Statement.substFallback σ b = b.map (BC.Block.subst σ) := by
  cases b with
  | none => rfl
  | some b => rfl

theorem isLitType_subst_eq {σ : BC.Subst} {τ : BC.Value} (h : τ.IsLitType) :
    τ.subst σ = τ := by
  obtain ⟨l, rfl⟩ := BC.Value.IsLitType.exists_lit h
  simp only [BC.Value.subst]

end BorrowCheck.LLBCA.Call

end
