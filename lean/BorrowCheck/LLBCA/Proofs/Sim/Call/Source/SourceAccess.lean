module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCheckingMaps
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdate
public import BorrowCheck.LLBCA.Proofs.RenSubst


@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem instantiate_env_conjugate_wellFormed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (σ : BC.RenSubst)
    (ν : SymbolicId → SymbolicId) (η : Equiv.Perm SymbolicId)
    (himages : ∀ a ∈ Δ.names,
      (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (Ω : BC.Env) (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    (substEnv σ (Ω.substSymbolicIds η.symm)).substSymbolicIds η =
      instantiateEnvWithSymbolicIds ν σ Ω := by
  simp only [substEnv, BC.Env.substSymbolicIds, instantiateEnvWithSymbolicIds, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1)
    (instantiate_value_conjugate_wellFormed σ ν η himages p.2 (hw p hp).toL)

/-- Transport actual source access using only finite declared substitution
    images; the runtime input remains merely layout-related. -/
theorem source_access_layout
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ_bc Γ_l Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {saved : Env}
    {ν₀ : SymbolicId → SymbolicId} {Ω Ω_a : BC.Env}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Ty} {π : BC.Path}
    (ht : SourceTransport D Δ Γ₀ Γ_bc Γ_l f_d σ saved)
    (hν₀ : Function.Injective ν₀)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (hb : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbolicIds ν₀ σ Ω))
    (ha : BC.Env.PlaceProj Ξ Ω p k τ π) :
    ∃ τ_a, BC.Env.PlaceProj (liftContext Γ_bc Ξ σ.applyLft) Ω_a p (substCapa σ k) τ_a π ∧
      BC.Ty.LayoutEquivalent D τ_a (instantiateValueWithSymbolicIds ν₀ σ τ) := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hν₀ (sourceCallerSymbolicIds f_d σ saved)
  have himages (a : String) (ha : a ∈ f_d.tyVarCtx.names) :
      (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν₀ := by
    apply BC.Ty.substSymbolicIds_congr
    intro s hs
    apply hη
    apply Finset.mem_union_right
    exact (mem_foldl_union (fun a => (σ.applyTy a).symbolicIds) f_d.typeVars ∅ s).mpr
      (Or.inr ⟨a, ha, hs⟩)
  have hlive : ∀ α, BC.LftLive Ξ α →
      BC.LftLive (liftContext Γ_bc Ξ σ.applyLft) (σ.applyLft α) :=
    fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)
  have h₀ := ha.substSymbolicIds η.symm
  have h₁ := envAccess_subst (ht.morph Ξ hsig) hlive h₀
  have h₂ := h₁.substSymbolicIds η
  rw [instantiate_env_conjugate_wellFormed σ ν₀ η himages Ω hw,
    instantiate_value_conjugate_wellFormed σ ν₀ η himages τ
      (envAccess_wellFormed hw ha).toL] at h₂
  exact hb.access h₂

theorem constructor_branch_symbolicIds {branches : BC.PartialMap Nat BC.Block}
    {tag : Nat} {b : BC.Block} (hm : branches[tag]? = some b) :
    blockSymbolicIds b ⊆ constructorBranchSymbolicIds branches := by
  obtain ⟨hk, rfl⟩ := BC.PartialMap.getElem?_eq_some_iff.mp hm
  cases branches with
  | mk dom get =>
      intro a ha
      rw [constructorBranchSymbolicIds]
      exact Finset.mem_sup.mpr ⟨⟨tag, hk⟩, Finset.mem_attach _ _, ha⟩

theorem source_matchPlace_cons
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : Env}
    {ν : SymbolicId → SymbolicId} {p : BC.Place} {π : BC.Path}
    {τ : BC.Ty} {T : String} {c : Nat} {τs υs : List BC.Ty}
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E)
    (ha : BC.Env.PlaceProj Γ (E.toBCWithSymbolicIds ν) p .immut τ π)
    (hl : BC.Ty.LayoutEquivalent D τ (.cons T c τs υs)) :
    (    ∃ (cons : Bool) (αs : Option AdtHeader)
      (τs' : List BC.Ty) (vs : List Value) (π_v : Path) (ζ : Option BC.Lifetime) (φ : Bool),
      Place Γ E p .immut (.adt T c cons αs τs' vs [] ζ φ) π_v) ∨
    (∃ (τs' : List BC.Ty) (vs : List Value) (V : List (Option (List BC.Ty))) (π_v : Path),
      Place Γ E p .immut (.variants T c τs' vs V) π_v) := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hraw := ha.substSymbolicIds ρ
  simp only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
    BC.Env.substSymbolicIds_id] at hraw
  cases hl with
  | refl he =>
      subst τ
      simp only [BC.Ty.substSymbolicIds] at hraw
      exact matchPlace_cons hi hi.borrowDepAcyclic hraw
  | cons he he' hlen hcompat hlenv hfields =>
      cases he'
      subst τ
      simp only [BC.Ty.substSymbolicIds] at hraw
      exact matchPlace_cons hi hi.borrowDepAcyclic hraw
  | tuple he he' | mutBorrow he he' | shrBorrow he he' | mutLoan he he'
  | shrLoan he he' | resBorrow he he' | resLoan he he' | box he he'
  | adt he he' | bot he he' | ifThenElse he he' | fnPtr he he' | variants he he' => cases he'

end BorrowCheck.LLBCA.Call
