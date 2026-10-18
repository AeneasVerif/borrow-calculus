/-
  BorrowCheck.LLBCA.Proofs.Ghost.Collapse — the collapse of the rules
  (`LLBCA.Value.collapse`, `Eval-CallPtr-Body-Return` / `-Stop` and the γ-clause of
  the function-pointer invariant) is the collapse map of the BC ghost lemmas
  (`BC.Value.collapse`, `BC/Proofs/Ghost/Collapse.lean`).
-/
module

public import BorrowCheck.LLBCA.TypeVariable
public import BorrowCheck.BC.Proofs.Ghost.Collapse

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The collapse of the rules is the BC collapse map. -/
theorem Value.collapse_eq_bc (Γ : BC.LftCtx) (γ : BC.Lifetime) (τ : BC.Value) :
    Value.collapse Γ γ τ = BC.Value.collapse Γ γ τ :=
  (BC.Value.collapse_eq_endDead Γ γ τ).symm

end BorrowCheck.LLBCA

end
