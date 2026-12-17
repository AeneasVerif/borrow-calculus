module

public import BorrowCheck.BL.Typing.FragI

@[expose] public noncomputable section

set_option linter.concreteInstances false

/-! The fragment is inhabited: blocks `return` and `nop; return` derived in `EvalBlockF`. -/

namespace BorrowCheck.BC

variable [BorrowCheck.BL.Adts]

theorem evalBlockF_return (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) :
    EvalBlockF D Δ Γ Ω [.return] {.state .return Γ Ω} :=
  .seq (cont := fun o _ => {o}) rfl .refl (.return rfl rfl)
    (fun o ho Γ_o Ω_o e => by subst e; simp at ho) (fun _ _ _ => rfl) (by ext; simp)

theorem evalBlockF_nop_return (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) :
    EvalBlockF D Δ Γ Ω [.nop, .return] {.state .return Γ Ω} :=
  .seq (cont := fun _ _ => {.state .return Γ Ω}) rfl .refl (.nop rfl rfl)
    (fun o ho Γ_o Ω_o e => by
      simp only [Set.mem_singleton_iff] at ho
      subst ho; cases e; exact evalBlockF_return D Δ Γ Ω)
    (fun o ho hne => by simp only [Set.mem_singleton_iff] at ho; exact absurd ho (hne _ _))
    (by ext; simp)

end BorrowCheck.BC
