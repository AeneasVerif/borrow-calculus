module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyOutcome
public import BorrowCheck.LLBCA.Proofs.Sim.Core.SymbolicInterfaces
public import BorrowCheck.BC.Proofs.LayoutEquivalent

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Preserve the existing control/context translation, using layout-aware
    instantiation for the already-renamed checking environment. -/
def instantiateOutcomeWithSymbols (Γ : LLBCA.LftCtx) (ν : SymbolId → SymbolId)
    (σ : BC.Subst) : BC.Outcome → BC.Outcome
  | .abort => .abort
  | .state r Ξ Ω =>
      .state r (liftContext Γ Ξ σ.applyLft) (instantiateEnvWithSymbols ν σ Ω)

/-- Actual checking outcomes are layout-related to the renamed, instantiated
    source family. Control/context and the family's checking map stay exact. -/
def SourceOutcomeWithSymbols (D : BC.DeclCtx) (f_d : BC.FunDecl) (Γ : LLBCA.LftCtx)
    (σ : BC.Subst) (ν ρ : SymbolId → SymbolId)
    (forbidden protectedSymbols : Finset SymbolId)
    (Out : Set BC.Outcome) (o : BC.Outcome) : Prop :=
  ∃ o₀ ∈ Out,
    BC.Outcome.LayoutEquivalent D o (instantiateOutcomeWithSymbols Γ ν σ (outcomeWithSymbols ρ o₀)) ∧
    ∀ r Ξ Ω, o₀ = .state r Ξ Ω →
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) ∧
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) ∧
      PreparedSourceNamespace forbidden protectedSymbols (Ω.substSymbols ρ)

/-- The exact identity-namespace carrier used by raw substitution proofs. -/
def SourceOutcome (D : BC.DeclCtx) (f_d : BC.FunDecl) (Γ : LLBCA.LftCtx)
    (σ : BC.Subst) (Out : Set BC.Outcome) (o : BC.Outcome) : Prop :=
  ∃ o₀ ∈ Out, o = substOutcome Γ σ o₀ ∧
    ∀ r Ξ Ω, o₀ = .state r Ξ Ω →
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) ∧
      ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx

theorem SourceOutcome.mono {D : BC.DeclCtx} {f_d : BC.FunDecl} {Γ : LLBCA.LftCtx}
    {σ : BC.Subst} {Out Out' : Set BC.Outcome} {o : BC.Outcome}
    (h : SourceOutcome D f_d Γ σ Out o) (hs : Out ⊆ Out') :
    SourceOutcome D f_d Γ σ Out' o := by
  obtain ⟨o₀, hm, he, hw⟩ := h
  exact ⟨o₀, hs hm, he, hw⟩

theorem SourceOutcome.abort {D : BC.DeclCtx} {f_d : BC.FunDecl} {Γ : LLBCA.LftCtx}
    {σ : BC.Subst} {Out : Set BC.Outcome} (h : BC.Outcome.abort ∈ Out) :
    SourceOutcome D f_d Γ σ Out .abort := by
  refine ⟨.abort, h, rfl, ?_⟩
  intro r Ξ Ω he
  cases he

theorem SourceOutcome.state {D : BC.DeclCtx} {f_d : BC.FunDecl} {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx}
    {σ : BC.Subst} {Out : Set BC.Outcome} {r : BC.Result} {Ω : BC.Env}
    (h : BC.Outcome.state r Ξ Ω ∈ Out)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) :
    SourceOutcome D f_d Γ σ Out (.state r (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)) := by
  refine ⟨.state r Ξ Ω, h, rfl, ?_⟩
  intro r' Ξ' Ω' he
  cases he
  exact ⟨hsig, hw⟩

theorem SourceOutcome.preimage {D : BC.DeclCtx} {f_d : BC.FunDecl} {Γ : LLBCA.LftCtx} {Ξ' : BC.LftCtx}
    {σ : BC.Subst} {Out : Set BC.Outcome} {r : BC.Result} {Ω' : BC.Env}
    (h : SourceOutcome D f_d Γ σ Out (.state r Ξ' Ω')) :
    ∃ Ξ Ω, .state r Ξ Ω ∈ Out ∧ Ξ' = liftContext Γ Ξ σ.applyLft ∧
      Ω' = substEnv σ Ω ∧ (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) ∧
      ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx := by
  obtain ⟨o₀, hm, he, hw⟩ := h
  obtain ⟨Ξ, Ω, rfl, hΞ, hΩ⟩ := substOutcome_state he.symm
  exact ⟨Ξ, Ω, hm, hΞ, hΩ, hw r Ξ Ω rfl⟩

theorem SourceOutcome.lift {D : BC.DeclCtx} {f_d : BC.FunDecl} {Γ : LLBCA.LftCtx}
    {σ : BC.Subst} {Out : Set BC.Outcome} {o o' : BC.Outcome}
    (h : SourceOutcome D f_d Γ σ Out o) (hl : o.lift = some o') :
    SourceOutcome D f_d Γ σ {q | ∃ p ∈ Out, p.lift = some q} o' := by
  obtain ⟨o₀, hm, rfl, hw⟩ := h
  cases o₀ with
  | abort =>
      simp only [substOutcome, BC.Outcome.lift, Option.some.injEq] at hl
      subst o'
      exact .abort ⟨.abort, hm, rfl⟩
  | state r Ξ Ω =>
      obtain ⟨hsig, henv⟩ := hw r Ξ Ω rfl
      cases r with
      | unit => cases hl
      | «return» =>
          simp only [substOutcome, BC.Outcome.lift, Option.some.injEq] at hl
          subst o'
          exact .state ⟨.state .return Ξ Ω, hm, rfl⟩ hsig henv
      | «break» n =>
          cases n with
          | zero =>
              simp only [substOutcome, BC.Outcome.lift, Option.some.injEq] at hl
              subst o'
              exact .state ⟨.state (.break 0) Ξ Ω, hm, rfl⟩ hsig henv
          | succ n =>
              simp only [substOutcome, BC.Outcome.lift, Option.some.injEq] at hl
              subst o'
              exact .state ⟨.state (.break (n + 1)) Ξ Ω, hm, rfl⟩ hsig henv
      | «continue» n =>
          cases n with
          | zero => cases hl
          | succ n =>
              simp only [substOutcome, BC.Outcome.lift, Option.some.injEq] at hl
              subst o'
              exact .state ⟨.state (.continue (n + 1)) Ξ Ω, hm, rfl⟩ hsig henv

end BorrowCheck.LLBCA.Call

end
