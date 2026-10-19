/-
  BorrowCheck.LLBCA.Proofs.HasType — proof-side BC typing of an LLBCα value.

  No rule of LLBCα and no conjunct of its invariant uses this form (they use the mixed
  typing `HasTypeMixed`, `doc/Proofs/llbca.typ`, § Compatibility and typing). The proofs use
  it to state BC-level facts about the conversion of a value read in a BC lifetime context:
  endability (`Proofs/Endable`), call arguments (`Sim/Call/Entry`) and the cyclic pair
  certificates (`CheckedCyclicRefinement`).
-/
module

public import BorrowCheck.LLBCA.Subtyping

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Typing of an LLBCα value as a BC type in a BC lifetime context: exact conversion
    followed by BC subtyping in `Γ`. -/
def HasType (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (v : Value) (τ : BC.Value) : Prop :=
  BC.Subtype D Δ.toBC Γ Α v.toBC τ

end BorrowCheck.LLBCA

end
