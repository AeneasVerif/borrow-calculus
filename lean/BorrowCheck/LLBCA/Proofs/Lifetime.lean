import BorrowCheck.BC.Lifetime

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftLe)

/-- The frozen lifetimes are live, and liveness is closed under outliving. -/
def LftCtxWellFormed (Γ : LftCtx) : Prop :=
  Γ.frozen ⊆ Γ.live ∧
    ∀ α β : BC.Lifetime, LftLive Γ α →
      LftLe Γ (some α) (some β) → LftLive Γ β

/-- If `β` is live and `α` outlives `β`, then `α` is live. -/
theorem LftCtxWellFormed.live_of_ge {Γ : LftCtx}
    (hwf : LftCtxWellFormed Γ) {α β : BC.Lifetime}
    (hβ : LftLive Γ β)
    (hαβ : BorrowCheck.BC.LftGe Γ (some α) (some β)) :
    LftLive Γ α :=
  hwf.2 β α hβ hαβ

/-- A live lifetime cannot be below the absent lifetime in a well-formed
    context. -/
theorem LftCtxWellFormed.not_le_none {Γ : LftCtx}
    (hwf : LftCtxWellFormed Γ) {α : BC.Lifetime}
    (hlive : BC.LftLive Γ α) (hle : BC.LftLe Γ (some α) none) :
    False := by
  let PLe := fun a b (_ : BC.LftLe Γ a b) =>
    ∀ α, a = some α → BC.LftLive Γ α → b ≠ none
  let PDead := fun a (_ : BC.LftDead Γ a) =>
    ∀ α, a = some α → ¬ BC.LftLive Γ α
  have hmain : PLe (some α) none hle := BC.LftLe.rec
    (motive_1 := PLe) (motive_2 := PDead)
    (fun {_ _} heq α ha _ => by
      subst_vars
      simp)
    (fun {_ _} _ _ _ _ => by simp)
    (fun {a b c} hab hbc ihab ihbc α ha hlive hnone => by
      cases b with
      | none => exact ihab α ha hlive rfl
      | some β =>
          have hβ : BC.LftLive Γ β :=
            hwf.2 α β hlive (by simpa [ha] using hab)
          exact ihbc β rfl hβ hnone)
    (fun {_ _} _ ihdead α ha hlive _ => ihdead α ha hlive)
    (fun {_} hnot α ha => by
      injection ha with h
      subst h
      exact hnot)
    (fun α ha => by simp at ha)
    (fun {a b} hdead hle ihdead ihle γ hγ hγlive => by
      cases a with
      | none =>
          exact (ihle γ hγ hγlive rfl).elim
      | some δ =>
          exact ihdead δ rfl
            (hwf.2 γ δ hγlive (by simpa [hγ] using hle)))
    hle
  exact hmain α rfl hlive rfl

end BorrowCheck.LLBCA
