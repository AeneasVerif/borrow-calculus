module

public import BorrowCheck.LLBCA.Proofs.CheckedCyclicRefinement

@[expose] public section

namespace BorrowCheck.LLBCA.SymbolicTwentieth

/-- All premises of `Write.refine_cyclicBase_repr` hold for an identity write
    under a conditional, but its entire representation conclusion is false. -/
theorem refine_cyclicBase_repr_counterexample
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (ℓ : LoanId) (b₀ : Lifetime) :
    ∃ (source target : Value) (P : PathElems) (β : Option Lifetime)
      (future old new : BC.Value) (suffix : List BC.Value),
      Read source P (.cyclicResBorrow ℓ b₀ β future old suffix) ∧
      BC.Subtype D Δ.toBC Γ ∅ new old ∧
      Write source P (.cyclicResBorrow ℓ b₀ β future new suffix) target ∧
      ¬ CyclicRepr D Δ Γ source target := by
  refine ⟨.ifThenElse ⟨0⟩ true
      (.cyclicResBorrow ℓ b₀ none (.tuple []) (.tuple []) []) (.tuple []),
    .ifThenElse ⟨0⟩ true
      (.cyclicResBorrow ℓ b₀ none (.tuple []) (.tuple []) []) (.tuple []),
    [.ifThenElse], none, .tuple [], .tuple [], .tuple [], [],
    .ifThenElse rfl rfl (.base rfl rfl), .refl rfl,
    .ifThenElse rfl rfl rfl (.base rfl rfl), ?_⟩
  simp only [CyclicRepr, not_false_eq_true]

end BorrowCheck.LLBCA.SymbolicTwentieth

end
