module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.TotalSubstitution

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem forget_clause_index {f_d : BC.FunDecl} {a : String}
    (h : BC.TyVarForget f_d.tyVarCtx a) :
    ∃ i, ∃ hi : i < f_d.typeVars.length,
      f_d.typeVars[i] = a ∧ f_d.forget[i]? = some true := by
  simp only [BC.TyVarForget, BC.FunDecl.tyVarCtx, Set.mem_ofPred_eq] at h
  rcases h with ⟨i, hi, hm, he⟩ | ⟨i, hi, hf, he⟩ | ⟨i, hi, hc, he⟩
  · have hc := congrArg BC.TyVarConstraint.capability he
    cases hc
  · injection he with hn hc
    exact ⟨i, hi, hn.symm, hf⟩
  · have hc' := congrArg BC.TyVarConstraint.capability he
    cases hc'

theorem type_variable_forget_support (f_d : BC.FunDecl) :
    ∀ a, BC.TyVarForget f_d.tyVarCtx a → a ∈ f_d.typeVars.toFinset := by
  intro a ha
  obtain ⟨i, hi, hn, _⟩ := forget_clause_index ha
  exact List.mem_toFinset.mpr (hn ▸ List.getElem_mem hi)

/-- The type variables of a function declaration are among its binders. -/
theorem type_variable_names_support (f_d : BC.FunDecl) :
    ∀ a ∈ f_d.tyVarCtx.names, a ∈ f_d.typeVars.toFinset :=
  fun _ ha => List.mem_toFinset.mpr ha

/-- Every source Forget constraint is discharged by its actual call argument,
then transported to any callee context retaining caller constraints. -/
theorem callee_type_variable_forgettable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (horder : ∀ c ∈ Γ.constraints, BC.LftLe Ξ (some c.shorter) (some c.longer)) :
    ∀ a, BC.TyVarForget f_d.tyVarCtx a →
      BC.Forgettable D Δ Ξ ∅ false (σ.applyTy a) := by
  intro a ha
  obtain ⟨i, hi, hn, hclauseRaw⟩ := forget_clause_index ha
  have hget := hσ i f_d.typeVars[i] (List.getElem?_eq_getElem hi)
  rw [hn] at hget
  have hmem := List.mem_of_getElem? hget
  have hclause : f_d.forgetClause i = true := by
    simp [BC.FunDecl.forgetClause, hclauseRaw]
  exact type_argument_forgettable hD horder (hw _ hmem) (hl _ hmem)
    (hf i _ hget hclause)

/-- Every source Forget-constrained type variable is instantiated by a
well-formed actual call argument. -/
theorem callee_type_variable_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {τs : List BC.Value}
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    ∀ a, BC.TyVarForget f_d.tyVarCtx a → (σ.applyTy a).WellFormed D Δ := by
  intro a ha
  obtain ⟨i, hi, hn, -⟩ := forget_clause_index ha
  have hget := hσ i f_d.typeVars[i] (List.getElem?_eq_getElem hi)
  rw [hn] at hget
  exact hw _ (List.mem_of_getElem? hget)

/-- Every callee type variable is instantiated by a well-formed actual. -/
theorem callee_type_variable_names_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {τs : List BC.Value}
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    ∀ a ∈ f_d.tyVarCtx.names, (σ.applyTy a).WellFormed D Δ := by
  intro a ha
  obtain ⟨i, hi, hn⟩ := List.getElem_of_mem (show a ∈ f_d.typeVars from ha)
  have hget := hσ i a (by rw [List.getElem?_eq_getElem hi, hn])
  exact hw _ (List.mem_of_getElem? hget)

/-- Every callee type variable marked `Callable` is a declared name, and is
instantiated (by the Eval-Call callability premise) by a `callable` actual. -/
theorem callee_type_variable_callableShape {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {τs : List BC.Value}
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hcall : ∀ j τ, τs[j]? = some τ → f_d.callableClause j = true →
      τ.Callable D Δ) :
    ∀ a, BC.TyVarCallable f_d.tyVarCtx a →
      a ∈ f_d.tyVarCtx.names ∧ (σ.applyTy a).Callable D Δ := by
  intro a ha
  simp only [BC.TyVarCallable, BC.FunDecl.tyVarCtx, Set.mem_ofPred_eq] at ha
  rcases ha with ⟨i, hi, _, heq⟩ | ⟨i, hi, _, heq⟩ | ⟨i, hi, hci, heq⟩
  · have hc := congrArg BC.TyVarConstraint.capability heq
    cases hc
  · have hc := congrArg BC.TyVarConstraint.capability heq
    cases hc
  · injection heq with hn _
    subst hn
    have hget := hσ i f_d.typeVars[i] (List.getElem?_eq_getElem hi)
    refine ⟨List.getElem_mem hi, hcall i _ hget ?_⟩
    simp [BC.FunDecl.callableClause, hci]

theorem callee_type_variable_endable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ : BC.LftCtx} {Alpha : Finset Lifetime} {f_d : BC.FunDecl}
    {σ : BC.Subst} {τs : List BC.Value}
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hargs : ∀ τ ∈ τs, τ.Endable D Δ (Ξ.killSet Alpha)) :
    ∀ a, (σ.applyTy a).Endable D Δ (Ξ.killSet Alpha) := by
  intro a
  by_cases ha : a ∈ f_d.typeVars
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hargs _ (List.mem_of_getElem? (hσ i _ (List.getElem?_eq_getElem hi)))
  · rw [hfallback a ha]
    exact .var rfl

theorem callee_type_variable_allValid {Ξ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {τs : List BC.Value}
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hargs : ∀ τ ∈ τs, τ.AllValidLifetimes Ξ) :
    ∀ a, (σ.applyTy a).AllValidLifetimes Ξ := by
  intro a
  by_cases ha : a ∈ f_d.typeVars
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hargs _ (List.mem_of_getElem? (hσ i _ (List.getElem?_eq_getElem hi)))
  · rw [hfallback a ha]
    exact BC.Value.AllValidLifetimes_var.mpr trivial

/-- The real call premises instantiate arbitrary body subtyping, including
callee-local names and finite nonempty loan indices. -/
theorem callee_subtype_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω : Env}
    {Α : BC.LftSet} {a b : BC.Value}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfresh : SubstFresh σ f_d Γ αs τs Ω)
    (hsig : ∀ α ∈ f_d.lifetimes, BC.LftLive Ξ α)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hcall : ∀ j τ, τs[j]? = some τ → f_d.callableClause j = true →
      τ.Callable D Δ)
    (ha : a.WellFormedLayout D f_d.tyVarCtx) (hcs : a.WellFormedCS D f_d.tyVarCtx)
    (h : BC.Subtype D f_d.tyVarCtx Ξ Α a b) :
    BC.Subtype D Δ (liftContext Γ Ξ σ.applyLft)
      (Α.image (Option.map σ.applyLft)) (a.subst σ) (b.subst σ) :=
  subtype_subst hD f_d.typeVars.toFinset (liftContext_source_morphism hσlft hfresh hsig)
    (type_variable_forget_support f_d) (type_variable_names_support f_d)
    (callee_type_variable_forgettable hD hσty hw hl hf
      (fun _ hc => liftContext_caller_constraint hc))
    (callee_type_variable_wellFormed hσty hw)
    (callee_type_variable_names_wellFormed hσty hw)
    (callee_type_variable_callableShape hσty hcall) ha hcs h

end BorrowCheck.LLBCA.Call

end
