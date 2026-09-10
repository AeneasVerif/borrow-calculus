module

public import BorrowCheck.LLBCA.Typing

@[expose] public section

namespace BorrowCheck.LLBCA

/-! Frozen payload checks from `doc/Proofs/llbca.typ`,
    § Local consistency of a binding. -/

/-- Every lifetime in a BC type is concrete and frozen. Bottom annotations are
    layout-only witnesses, so their lifetimes are ignored, exactly as in
    `BC.Value.AllFrozen`, `BC.Value.AllValidLifetimes` and `Value.noLifetimeFor`. -/
def BCValueAllFrozenDeep (Γ : BC.LftCtx) : BC.Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .mutBorrow α τ_p τ_c =>
      BC.LftFrozenOpt Γ α ∧
      BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_c
  | .shrBorrow α τ =>
      BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ
  | .mutLoan α τ =>
      BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ
  | .shrLoan α τ =>
      BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ
  | .box τ => BCValueAllFrozenDeep Γ τ
  | .adt _ αs τs =>
      (∀ α ∈ αs, BC.LftFrozenOpt Γ α) ∧ (∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ)
  | .cons _ _ αs τs υs =>
      (∀ α ∈ αs, BC.LftFrozenOpt Γ α) ∧ (∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) ∧
      (∀ υ ∈ υs, BCValueAllFrozenDeep Γ υ)
  | .bot _ => True

mutual
/-- Every lifetime anywhere in an LLBCα value is concrete and frozen. The BC
    type carried by a bottom is a layout-only witness, so its lifetimes are
    ignored: `EndValue-Bottom-None` and `EndValue-Bottom-Some` may replace that
    annotation by any compatible type. -/
@[typst "pvaluefrozen" [true, true]]
def Value.Frozen (Γ : BC.LftCtx) : Value → Prop
  | .lit _ => True
  | .var _ v => v.Frozen Γ
  | .tuple vs => Values.Frozen Γ vs
  | .mutLoan _ _ α₀ α τ_f τs =>
      α₀ ∈ Γ.frozen ∧ α ∈ Γ.frozen ∧
      BCValueAllFrozenDeep Γ τ_f ∧
      ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .mutBorrow _ α₀ α τ_p v =>
      α₀ ∈ Γ.frozen ∧ BC.LftFrozenOpt Γ α ∧
      BCValueAllFrozenDeep Γ τ_p ∧ v.Frozen Γ
  | .deadMutBorrow α τ_p τ_c none =>
      BC.LftFrozenOpt Γ α ∧
      BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_c
  | .deadMutBorrow α τ_p τ_c (some v) =>
      BC.LftFrozenOpt Γ α ∧
      BCValueAllFrozenDeep Γ τ_p ∧
      BCValueAllFrozenDeep Γ τ_c ∧ v.Frozen Γ
  | .cyclicMutLoan _ _ _ _ _ =>
      /- A cyclic mutable loan is never frozen. This mirrors the *derived* fact
         that a cyclic mutable borrow is never frozen in a well-formed value (its
         retained lifetime is dead, and `LftFrozenOpt Γ none = False`), and it is
         what `EnvWrite.endWrite_preserves` needs at the write that dissolves a
         broken cycle: for a *visible* cyclic mutable loan the obligation
         `old.Frozen → new.Frozen` is otherwise not dischargeable, because
         `Value.Frozen` is not preserved by `Subtype`. -/
      False
  | .cyclicMutBorrow _ β τ_p τ_c v =>
      BC.LftFrozenOpt Γ β ∧
      BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_c ∧ v.Frozen Γ
  | .virtualMutLoan α₀ α v τ_f τs =>
      α₀ ∈ Γ.frozen ∧ α ∈ Γ.frozen ∧ v.Frozen Γ ∧
      BCValueAllFrozenDeep Γ τ_f ∧
      ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .fakeMutLoan α v =>
      BC.LftFrozenOpt Γ α ∧ v.Frozen Γ
  | .shrLoan _ _ α v =>
      BC.LftFrozenOpt Γ α ∧ v.Frozen Γ
  | .shrBorrow _ _ α₀ τ₀ α τ =>
      α₀ ∈ Γ.frozen ∧ BCValueAllFrozenDeep Γ τ₀ ∧
      BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ
  | .deadShrBorrow α τ none =>
      BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ
  | .deadShrBorrow α τ (some v) =>
      BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ ∧ v.Frozen Γ
  | .box v => v.Frozen Γ
  | .adt _ _ _ αs τs vs =>
      (∀ α ∈ αs, BC.LftFrozenOpt Γ α) ∧
      (∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) ∧
      Values.Frozen Γ vs
  | .bot none _ => True
  | .bot (some v) _ => v.Frozen Γ

def Values.Frozen (Γ : BC.LftCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.Frozen Γ ∧ Values.Frozen Γ vs
end

end BorrowCheck.LLBCA

end
