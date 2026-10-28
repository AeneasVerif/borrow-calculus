module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCheckingMaps
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdate

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem instantiate_env_conjugate_wellFormed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (σ : BC.Subst)
    (ν : SymbolId → SymbolId) (η : Equiv.Perm SymbolId)
    (himages : ∀ a ∈ Δ.names,
      (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (Ω : BC.Env) (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    (substEnv σ (Ω.substSymbols η.symm)).substSymbols η =
      instantiateEnvWithSymbols ν σ Ω := by
  simp only [substEnv, BC.Env.substSymbols, instantiateEnvWithSymbols, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1)
    (instantiate_value_conjugate_wellFormed σ ν η himages p.2 (hw p hp).toL)

/-- Transport actual source access using only finite declared substitution
    images; the runtime input remains merely layout-related. -/
theorem source_access_layout
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {saved : Env}
    {ν₀ : SymbolId → SymbolId} {Ω Ω_a : BC.Env}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (ht : SourceTransport D Δ Γ₀ Γ f_d σ saved)
    (hν₀ : Function.Injective ν₀)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (hb : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbols ν₀ σ Ω))
    (ha : BC.EnvAccess Ξ Ω p k τ π) :
    ∃ τ_a, BC.EnvAccess (liftContext Γ Ξ σ.applyLft) Ω_a p (substCapa σ k) τ_a π ∧
      BC.Value.LayoutEquivalent D τ_a (instantiateValueWithSymbols ν₀ σ τ) := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hν₀ (sourceCallerSymbols f_d σ saved)
  have himages (a : String) (ha : a ∈ f_d.tyVarCtx.names) :
      (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν₀ := by
    apply BC.Value.substSymbols_congr
    intro s hs
    apply hη
    apply Finset.mem_union_right
    exact (mem_foldl_union (fun a => (σ.applyTy a).symbols) f_d.typeVars ∅ s).mpr
      (Or.inr ⟨a, ha, hs⟩)
  have hlive : ∀ α, BC.LftLive Ξ α →
      BC.LftLive (liftContext Γ Ξ σ.applyLft) (σ.applyLft α) :=
    fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)
  have h₀ := ha.substSymbols η.symm
  have h₁ := envAccess_subst (ht.morph Ξ hsig) hlive h₀
  have h₂ := h₁.substSymbols η
  rw [instantiate_env_conjugate_wellFormed σ ν₀ η himages Ω hw,
    instantiate_value_conjugate_wellFormed σ ν₀ η himages τ
      (envAccess_wellFormed hw ha).toL] at h₂
  exact hb.access h₂

theorem constructor_branch_symbols {branches : BC.PartialMap Nat BC.Block}
    {tag : Nat} {b : BC.Block} (hm : branches[tag]? = some b) :
    blockSymbols b ⊆ constructorBranchSymbols branches := by
  obtain ⟨hk, rfl⟩ := BC.PartialMap.getElem?_eq_some_iff.mp hm
  cases branches with
  | mk dom get =>
      intro a ha
      rw [constructorBranchSymbols]
      exact Finset.mem_sup.mpr ⟨⟨tag, hk⟩, Finset.mem_attach _ _, ha⟩

theorem source_matchPlace_cons
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {E : Env}
    {ν : SymbolId → SymbolId} {p : BC.Place} {π : BC.Path}
    {τ : BC.Value} {T : String} {c : Nat} {τs υs : List BC.Value}
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E) (hsat : HiddenSaturated Γ E)
    (haBC : BC.EnvAccess Γ.toBC (E.toBCWithSymbols ν) p .immut τ π)
    (hl : BC.Value.LayoutEquivalent D τ (.cons T c τs υs)) :
    ∃ (cons : Bool) (αs : Option (List (Option Lifetime)))
      (τs' : List BC.Value) (vs : List Value) (ηs : List Lifetime) (π_v : Path),
      Place Γ E p .immut (.adt T c cons αs τs' vs ηs) π_v := by
  classical
  have ha : BC.EnvAccess Γ (E.toBCWithSymbols ν) p .immut τ π :=
    EnvAccess.of_toBC hi (fun _ hk => by cases hk) haBC
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hraw := ha.substSymbols ρ
  simp only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
    BC.Env.substSymbols_id] at hraw
  cases hl with
  | refl he =>
      subst τ
      simp only [BC.Value.substSymbols] at hraw
      exact matchPlace_cons hi hsat hi.borrowDepAcyclic hraw
  | cons he he' hlen hcompat hlenv hfields =>
      cases he'
      subst τ
      simp only [BC.Value.substSymbols] at hraw
      exact matchPlace_cons hi hsat hi.borrowDepAcyclic hraw
  | tuple he he' | mutBorrow he he' | shrBorrow he he' | mutLoan he he'
  | shrLoan he he' | resBorrow he he' | resLoan he he' | box he he'
  | adt he he' | bot he he' | ifThenElse he he' | fnPtr he he' => cases he'

end BorrowCheck.LLBCA.Call
