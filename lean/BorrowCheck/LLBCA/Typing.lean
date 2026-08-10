/-
  BorrowCheck.LLBCA.Typing — Typing of an LLBC^α value as a BC type

  Definition: Γ ⊢ v ≤ τ := ∃ τ_v, ToBC v τ_v ∧ BC.Subtype Γ τ_v τ
-/
import BorrowCheck.LLBCA.Subtyping
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.LLBCA

/-- Alias for BC type liveness, used alongside LLBC^α value liveness. -/
abbrev BCValueAllLive (Γ : BC.LftCtx) : BC.Value → Prop :=
  BC.Value.AllLive Γ

mutual
/-- Every optional lifetime stored in a value is empty or live in `Γ`. -/
@[typst "jalllive" [true, true]]
def Value.AllValidLifetimes (Γ : BC.LftCtx) : Value → Prop
  | .lit _ => True
  | .var _ v => v.AllValidLifetimes Γ
  | .tuple vs => Values.AllValidLifetimes Γ vs
  | .mutLoan _ α₀ α τ_f τs =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧
      BCValueAllLive Γ τ_f ∧ ∀ τ ∈ τs, BCValueAllLive Γ τ
  | .mutBorrow _ α₀ α τ_p v_cur =>
      BC.LftLive Γ α₀ ∧ BC.LftLiveOpt Γ α ∧
      BCValueAllLive Γ τ_p ∧ Value.AllValidLifetimes Γ v_cur
  | .deadMutBorrow α τ_p τ_c none =>
      BC.LftLiveOpt Γ α ∧ BCValueAllLive Γ τ_p ∧ BCValueAllLive Γ τ_c
  | .deadMutBorrow α τ_p τ_c (some v) =>
      BC.LftLiveOpt Γ α ∧ BCValueAllLive Γ τ_p ∧
      BCValueAllLive Γ τ_c ∧ Value.AllValidLifetimes Γ v
  | .virtualMutLoan α₀ α v τ_f τs =>
      BC.LftLiveOpt Γ α₀ ∧ BC.LftLiveOpt Γ α ∧
      Value.AllValidLifetimes Γ v ∧
      BCValueAllLive Γ τ_f ∧ ∀ τ ∈ τs, BCValueAllLive Γ τ
  | .fakeMutLoan α v =>
      BC.LftLiveOpt Γ α ∧ Value.AllValidLifetimes Γ v
  | .shrLoan _ α v => BC.LftLiveOpt Γ α ∧ Value.AllValidLifetimes Γ v
  | .shrBorrow _ _ α₀ τ₀ α τ =>
      BC.LftLive Γ α₀ ∧ BCValueAllLive Γ τ₀ ∧
      BC.LftLiveOpt Γ α ∧ BCValueAllLive Γ τ
  | .deadShrBorrow α τ none => BC.LftLiveOpt Γ α ∧ BCValueAllLive Γ τ
  | .deadShrBorrow α τ (some v) =>
      BC.LftLiveOpt Γ α ∧ BCValueAllLive Γ τ ∧
      Value.AllValidLifetimes Γ v
  | .box v => Value.AllValidLifetimes Γ v
  | .bot none _ => True
  | .bot (some v) _ => Value.AllValidLifetimes Γ v

def Values.AllValidLifetimes (Γ : BC.LftCtx) : List Value → Prop
  | [] => True
  | v :: vs =>
      Value.AllValidLifetimes Γ v ∧ Values.AllValidLifetimes Γ vs
end

mutual
/-- Every concrete mutable loan nested in a value has a live current lifetime.
    Unlike `AllValidLifetimes`, this deliberately imposes no condition on
    borrows, virtual/fake loans, shared loans, or BC-type annotations. -/
def Value.MutLoansLive (Γ : BC.LftCtx) : Value → Prop
  | .lit _ => True
  | .var _ v => v.MutLoansLive Γ
  | .tuple vs => Values.MutLoansLive Γ vs
  | .mutLoan _ _ α _ _ => BC.LftLive Γ α
  | .mutBorrow _ _ _ _ v => v.MutLoansLive Γ
  | .deadMutBorrow _ _ _ none => True
  | .deadMutBorrow _ _ _ (some v) => v.MutLoansLive Γ
  | .virtualMutLoan _ _ v _ _ => v.MutLoansLive Γ
  | .fakeMutLoan _ v => v.MutLoansLive Γ
  | .shrLoan _ _ v => v.MutLoansLive Γ
  | .shrBorrow _ _ _ _ _ _ => True
  | .deadShrBorrow _ _ none => True
  | .deadShrBorrow _ _ (some v) => v.MutLoansLive Γ
  | .box v => v.MutLoansLive Γ
  | .bot none _ => True
  | .bot (some v) _ => v.MutLoansLive Γ

def Values.MutLoansLive (Γ : BC.LftCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.MutLoansLive Γ ∧ Values.MutLoansLive Γ vs
end

/-- Every binding value in the environment has only valid optional lifetimes. -/
@[typst "jalllive" [true, true]]
def Env.AllValidLifetimes (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, Value.AllValidLifetimes Γ p.2

/-! ### DocGen annotations -/

end BorrowCheck.LLBCA
