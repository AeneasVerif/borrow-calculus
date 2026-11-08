module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyOutcome
public import BorrowCheck.LLBCA.Proofs.Sim.Core.SymbolicInterfaces
public import BorrowCheck.BC.Proofs.LayoutEquivalent
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- `Ω` is layout equivalent to `Ω'` up to a pending subtyping: some well-formed `Ω_m`,
    layout equivalent to `Ω'`, is a supertype of `Ω` in `Γ`, valid when `Ω` is. An
    instantiated assignment whose copied value lost shared loans leaves its environment
    in this relation; the reorganization preceding the next statement (`Eval-Block-Seq`,
    `Eval-Block-Empty`) restores layout equivalence with `Reorg-Subtype`. -/
def EnvPendingLayout (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : BC.Env) : Prop :=
  ∃ Ω_m, BC.Env.Subtype D Δ Γ Ω Ω_m ∧
    (BC.Env.ValidLifetimes Γ Ω → BC.Env.ValidLifetimes Γ Ω_m) ∧
    (∀ p ∈ Ω_m.bindings, p.2.WellFormedV D Δ) ∧ BC.Env.LayoutEquivalent D Ω_m Ω'

theorem EnvPendingLayout.trans {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' Ω'' : BC.Env} (h : EnvPendingLayout D Δ Γ Ω Ω')
    (h' : BC.Env.LayoutEquivalent D Ω' Ω'') : EnvPendingLayout D Δ Γ Ω Ω'' := by
  obtain ⟨Ω_m, hs, hv, hw, hl⟩ := h
  exact ⟨Ω_m, hs, hv, hw, hl.trans h'⟩

/-- Preserve the existing control/context translation, using layout-aware
    instantiation for the already-renamed checking environment. -/
def instantiateOutcomeWithSymbolicIds (Γ : BC.LftCtx) (ν : SymbolicId → SymbolicId)
    (σ : BC.RenSubst) : BC.Outcome → BC.Outcome
  | .state r Ξ Ω =>
      .state r (liftContext Γ Ξ σ.applyLft) (instantiateEnvWithSymbolicIds ν σ Ω)

/-- Outcomes related by layout equivalence, or, for a unit outcome, by a pending
    subtyping (`EnvPendingLayout`). -/
def OutcomeLayout (D : BC.DeclCtx) (Δ : BC.TyVarCtx) : BC.Outcome → BC.Outcome → Prop
  | .state r Γ Ω, .state r' Γ' Ω' =>
      r = r' ∧ Γ = Γ' ∧
        (BC.Env.LayoutEquivalent D Ω Ω' ∨ (r = .unit ∧ EnvPendingLayout D Δ Γ Ω Ω'))

theorem OutcomeLayout.of_layout {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {o o' : BC.Outcome}
    (h : BC.Outcome.LayoutEquivalent D o o') : OutcomeLayout D Δ o o' := by
  cases o with
  | state r Γ Ω =>
      cases o' with
      | state r' Γ' Ω' => exact ⟨h.1, h.2.1, .inl h.2.2⟩

theorem OutcomeLayout.trans_layout {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {o p q : BC.Outcome}
    (h : OutcomeLayout D Δ o p) (h' : BC.Outcome.LayoutEquivalent D p q) :
    OutcomeLayout D Δ o q := by
  cases o with
  | state r Γ Ω =>
      cases p with
      | state r' Γ' Ω' =>
          cases q with
          | state r'' Γ'' Ω'' =>
              obtain ⟨hr, hΓ, hΩ⟩ := h
              obtain ⟨hr', hΓ', hΩ'⟩ := h'
              refine ⟨hr.trans hr', hΓ.trans hΓ', ?_⟩
              rcases hΩ with hΩ | ⟨hu, hp⟩
              · exact .inl (hΩ.trans hΩ')
              · exact .inr ⟨hu, hp.trans hΩ'⟩

/-- A non-unit outcome is never pending. -/
theorem OutcomeLayout.layout_of_ne_unit {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {r : BC.Result} {Γ : BC.LftCtx} {Ω : BC.Env} {o' : BC.Outcome}
    (h : OutcomeLayout D Δ (.state r Γ Ω) o') (hr : r ≠ .unit) :
    BC.Outcome.LayoutEquivalent D (.state r Γ Ω) o' := by
  cases o' with
  | state r' Γ' Ω' =>
      obtain ⟨hr', hΓ, hΩ⟩ := h
      rcases hΩ with hΩ | ⟨hu, -⟩
      · exact ⟨hr', hΓ, hΩ⟩
      · exact (hr hu).elim

/-- Actual checking outcomes are layout-related to the renamed, instantiated
    source family, up to a pending subtyping for unit outcomes (`OutcomeLayout`).
    Control/context and the family's checking map stay exact. -/
def SourceOutcomeWithSymbolicIds (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (f_d : BC.FunDecl)
    (Γ : BC.LftCtx) (σ : BC.RenSubst) (ν ρ : SymbolicId → SymbolicId)
    (forbidden protectedSymbols : Finset SymbolicId)
    (Out : Set BC.Outcome) (o : BC.Outcome) : Prop :=
  ∃ o₀ ∈ Out,
    OutcomeLayout D Δ o (instantiateOutcomeWithSymbolicIds Γ ν σ (outcomeWithSymbolicIds ρ o₀)) ∧
    ∀ r Ξ Ω, o₀ = .state r Ξ Ω →
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) ∧
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) ∧
      PreparedSourceNamespace forbidden protectedSymbols (Ω.substSymbolicIds ρ)

/-- The exact identity-namespace carrier used by raw substitution proofs. -/
def SourceOutcome (D : BC.DeclCtx) (f_d : BC.FunDecl) (Γ : BC.LftCtx)
    (σ : BC.RenSubst) (Out : Set BC.Outcome) (o : BC.Outcome) : Prop :=
  ∃ o₀ ∈ Out, o = substOutcome Γ σ o₀ ∧
    ∀ r Ξ Ω, o₀ = .state r Ξ Ω →
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) ∧
      ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx

theorem SourceOutcome.mono {D : BC.DeclCtx} {f_d : BC.FunDecl} {Γ : BC.LftCtx}
    {σ : BC.RenSubst} {Out Out' : Set BC.Outcome} {o : BC.Outcome}
    (h : SourceOutcome D f_d Γ σ Out o) (hs : Out ⊆ Out') :
    SourceOutcome D f_d Γ σ Out' o := by
  obtain ⟨o₀, hm, he, hw⟩ := h
  exact ⟨o₀, hs hm, he, hw⟩

theorem SourceOutcome.state {D : BC.DeclCtx} {f_d : BC.FunDecl} {Γ Ξ : BC.LftCtx}
    {σ : BC.RenSubst} {Out : Set BC.Outcome} {r : BC.Result} {Ω : BC.Env}
    (h : BC.Outcome.state r Ξ Ω ∈ Out)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) :
    SourceOutcome D f_d Γ σ Out (.state r (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)) := by
  refine ⟨.state r Ξ Ω, h, rfl, ?_⟩
  intro r' Ξ' Ω' he
  cases he
  exact ⟨hsig, hw⟩

theorem SourceOutcome.preimage {D : BC.DeclCtx} {f_d : BC.FunDecl} {Γ Ξ' : BC.LftCtx}
    {σ : BC.RenSubst} {Out : Set BC.Outcome} {r : BC.Result} {Ω' : BC.Env}
    (h : SourceOutcome D f_d Γ σ Out (.state r Ξ' Ω')) :
    ∃ Ξ Ω, .state r Ξ Ω ∈ Out ∧ Ξ' = liftContext Γ Ξ σ.applyLft ∧
      Ω' = substEnv σ Ω ∧ (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) ∧
      ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx := by
  obtain ⟨o₀, hm, he, hw⟩ := h
  obtain ⟨Ξ, Ω, rfl, hΞ, hΩ⟩ := substOutcome_state he.symm
  exact ⟨Ξ, Ω, hm, hΞ, hΩ, hw r Ξ Ω rfl⟩

theorem SourceOutcome.lift {D : BC.DeclCtx} {f_d : BC.FunDecl} {Γ : BC.LftCtx}
    {σ : BC.RenSubst} {Out : Set BC.Outcome} {o o' : BC.Outcome}
    (h : SourceOutcome D f_d Γ σ Out o) (hl : o.lift = some o') :
    SourceOutcome D f_d Γ σ {q | ∃ p ∈ Out, p.lift = some q} o' := by
  obtain ⟨o₀, hm, rfl, hw⟩ := h
  cases o₀ with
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
