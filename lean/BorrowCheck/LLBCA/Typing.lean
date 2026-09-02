/-
  BorrowCheck.LLBCA.Typing — Typing of an LLBC^α value as a BC type

  `HasType` is defined in `LLBCA.Subtyping`:
    D, Δ, Γ, Α ⊢ v ⊑ τ := ∃ τ_v, ToBC v τ_v ∧ BC.Subtype D Δ.toBC Γ Α τ_v τ
-/
module

public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- Every optional lifetime stored in a value is empty or live in `Γ`. -/
@[typst "jallvalid" [true, true]]
def Value.AllValidLifetimes (Γ : BC.LftCtx) : Value → Prop
  | .lit _ => True
  | .var _ v => v.AllValidLifetimes Γ
  | .tuple vs => Values.AllValidLifetimes Γ vs
  | .mutLoan _ _ α₀ α τ_f τs =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧
      τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .mutBorrow _ α₀ α τ_p v_cur =>
      BC.LftLive Γ α₀ ∧ BC.LftLiveOpt Γ α ∧
      τ_p.AllValidLifetimes Γ ∧ Value.AllValidLifetimes Γ v_cur
  | .deadMutBorrow α τ_p τ_c none =>
      BC.LftLiveOpt Γ α ∧ τ_p.AllValidLifetimes Γ ∧ τ_c.AllValidLifetimes Γ
  | .deadMutBorrow α τ_p τ_c (some v) =>
      BC.LftLiveOpt Γ α ∧ τ_p.AllValidLifetimes Γ ∧
      τ_c.AllValidLifetimes Γ ∧ Value.AllValidLifetimes Γ v
  | .virtualMutLoan α₀ α v τ_f τs =>
      BC.LftLiveOpt Γ α₀ ∧ BC.LftLiveOpt Γ α ∧
      Value.AllValidLifetimes Γ v ∧
      τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .cyclicMutLoan _ _ α τ_f τs =>
      BC.LftLiveOpt Γ α ∧
      τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .cyclicMutBorrow _ β τ_p τ_c v_cur =>
      BC.LftLiveOpt Γ β ∧ τ_p.AllValidLifetimes Γ ∧ τ_c.AllValidLifetimes Γ ∧
      Value.AllValidLifetimes Γ v_cur
  | .fakeMutLoan α v =>
      BC.LftLiveOpt Γ α ∧ Value.AllValidLifetimes Γ v
  | .shrLoan _ _ α v => BC.LftLiveOpt Γ α ∧ Value.AllValidLifetimes Γ v
  | .shrBorrow _ _ α₀ τ₀ α τ =>
      BC.LftLive Γ α₀ ∧ τ₀.AllValidLifetimes Γ ∧
      BC.LftLiveOpt Γ α ∧ τ.AllValidLifetimes Γ
  | .deadShrBorrow α τ none => BC.LftLiveOpt Γ α ∧ τ.AllValidLifetimes Γ
  | .deadShrBorrow α τ (some v) =>
      BC.LftLiveOpt Γ α ∧ τ.AllValidLifetimes Γ ∧
      Value.AllValidLifetimes Γ v
  | .box v => Value.AllValidLifetimes Γ v
  | .adt _ _ _ αs τs vs =>
      (∀ α ∈ αs, BC.LftLiveOpt Γ α) ∧ (∀ τ ∈ τs, τ.AllValidLifetimes Γ) ∧
      Values.AllValidLifetimes Γ vs
  | .bot none _ => True
  | .bot (some v) _ => Value.AllValidLifetimes Γ v

def Values.AllValidLifetimes (Γ : BC.LftCtx) : List Value → Prop
  | [] => True
  | v :: vs =>
      Value.AllValidLifetimes Γ v ∧ Values.AllValidLifetimes Γ vs
end

/-- Every binding value in the environment has only valid optional lifetimes. -/
@[typst "jallvalid" [true, true]]
def Env.AllValidLifetimes (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, Value.AllValidLifetimes Γ p.2

/-! ### DocGen annotations -/

end BorrowCheck.LLBCA

end
