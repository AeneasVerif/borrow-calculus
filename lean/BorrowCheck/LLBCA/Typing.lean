/-
  BorrowCheck.LLBCA.Typing — Typing of an LLBC^α value as a BC type

  Definition: Γ ⊢ v ≤ τ := ∃ τ_v, ToBC v τ_v ∧ BC.Subtype Γ τ_v τ
-/
import BorrowCheck.LLBCA.Subtyping

namespace BorrowCheck.LLBCA

/-- Alias for BC type liveness, used alongside LLBC^α value liveness. -/
abbrev BCValueAllLive (Γ : BC.LftCtx) : BC.Value → Prop :=
  BC.Value.AllLive Γ

/-- Every optional lifetime stored in a value is empty or live in `Γ`. -/
def Value.AllValidLifetimes (Γ : BC.LftCtx) : Value → Prop
  | .lit _ => True
  | .pair v₁ v₂ =>
      Value.AllValidLifetimes Γ v₁ ∧ Value.AllValidLifetimes Γ v₂
  | .mutLoan _ α₀ α τ_f τs =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧
      BCValueAllLive Γ τ_f ∧ ∀ τ ∈ τs, BCValueAllLive Γ τ
  | .deadMutLoan α v =>
      BC.LftLiveOpt Γ α ∧ Value.AllValidLifetimes Γ v
  | .mutBorrow _ α₀ α τ_p v_cur =>
      BC.LftLive Γ α₀ ∧ BC.LftLiveOpt Γ α ∧
      BCValueAllLive Γ τ_p ∧ Value.AllValidLifetimes Γ v_cur
  | .deadMutBorrow τ_p v_cur =>
      BCValueAllLive Γ τ_p ∧ Value.AllValidLifetimes Γ v_cur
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
  | .deadShrBorrow τ => BCValueAllLive Γ τ
  | .box v => Value.AllValidLifetimes Γ v
  | .bot none _ => True
  | .bot (some v) _ => Value.AllValidLifetimes Γ v

/-- Every binding value in the environment has only valid optional lifetimes. -/
def Env.AllValidLifetimes (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, Value.AllValidLifetimes Γ p.2

end BorrowCheck.LLBCA
