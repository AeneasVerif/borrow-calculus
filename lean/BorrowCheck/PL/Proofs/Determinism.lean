module

public import BorrowCheck.PL.Proofs.Determinism.Core

@[expose] public section

namespace BorrowCheck.PL

/-- Target theorem from `doc/PL.typ`, pending first-match switch/match
semantics. -/
theorem EvalStmt.deterministic {D : BC.DeclCtx} {S : State} {n : Nat}
    {s : BC.Statement} {o o' : Outcome}
    (hS : S.Closed)
    (h : EvalStmt D S n s o) (h' : EvalStmt D S n s o') :
    ∃ σ : BlockSubst, S.rename σ = S ∧ o' = o.rename σ := by
  obtain ⟨τ, hfix, hEq⟩ := EvalStmt.deterministic_aux h hS o' h'
  exact ⟨τ.toEmbedding, State.rename_eq_self hS hfix, hEq⟩

/-- Block counterpart of `EvalStmt.deterministic`, with the same pending
cases. -/
theorem EvalBlock.deterministic {D : BC.DeclCtx} {S : State} {n : Nat}
    {b : BC.Block} {o o' : Outcome}
    (hS : S.Closed)
    (h : EvalBlock D S n b o) (h' : EvalBlock D S n b o') :
    ∃ σ : BlockSubst, S.rename σ = S ∧ o' = o.rename σ := by
  obtain ⟨τ, hfix, hEq⟩ := EvalBlock.deterministic_aux h hS o' h'
  exact ⟨τ.toEmbedding, State.rename_eq_self hS hfix, hEq⟩

end BorrowCheck.PL

end
