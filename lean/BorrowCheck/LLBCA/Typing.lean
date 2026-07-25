/-
  BorrowCheck.LLBCA.Typing — Typing of an LLBC^α value as a BC type

  Definition: Γ ⊢ v ≤ τ := ∃ τ_v, ToBC v τ_v ∧ BC.Subtype Γ τ_v τ
-/
import BorrowCheck.LLBCA.ToBC
import BorrowCheck.BC.Subtyping

namespace BorrowCheck.LLBCA

/-- Typing judgement: an LLBC^α value `v` has BC type `τ` under lifetime context `Γ`
    if its BC conversion is a subtype of `τ`. -/
def HasType (Γ : BC.LftCtx) (v : Value) (τ : BC.Value) : Prop :=
  ∃ τ_v : BC.Value, ToBC v τ_v ∧ BC.Subtype Γ τ_v τ

def Forgettable (Γ : BC.LftCtx) (α : Option Lifetime) (v : Value) : Prop :=
  ∃ τ : BC.Value, ToBC v τ ∧ BC.Forgettable Γ α τ

/-- Alias for BC type liveness, used alongside LLBC^α value liveness. -/
abbrev BCValueAllLive (Γ : BC.LftCtx) : BC.Value → Prop :=
  BC.Value.AllLive Γ

/-- Every lifetime occurring in an LLBC^α value is live under `Γ`. Bottom annotations are
    ignored, while a virtual bottom's hidden value is traversed. -/
def Value.AllLive (Γ : BC.LftCtx) : Value → Prop
  | .lit _ => True
  | .pair v₁ v₂ => Value.AllLive Γ v₁ ∧ Value.AllLive Γ v₂
  | .mutLoan _ α_s α τ_s τ_f =>
      BC.LftLive Γ α_s ∧ BC.LftLive Γ α ∧
      BCValueAllLive Γ τ_s ∧ BCValueAllLive Γ τ_f
  | .mutBorrow _ α τ_p v_cur =>
      BC.LftLive Γ α ∧ BCValueAllLive Γ τ_p ∧ Value.AllLive Γ v_cur
  | .virtualMutLoan α_s α v τ_s τ_f =>
      BC.LftLive Γ α_s ∧ BC.LftLive Γ α ∧ Value.AllLive Γ v ∧
      BCValueAllLive Γ τ_s ∧ BCValueAllLive Γ τ_f
  | .shrLoan _ α v => BC.LftLive Γ α ∧ Value.AllLive Γ v
  | .shrBorrow _ _ α τ => BC.LftLive Γ α ∧ BCValueAllLive Γ τ
  | .box v => Value.AllLive Γ v
  | .bot none _ => True
  | .bot (some v) _ => Value.AllLive Γ v

/-- Every binding value in the environment has only live lifetimes. -/
def Env.AllLive (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, Value.AllLive Γ p.2

end BorrowCheck.LLBCA
