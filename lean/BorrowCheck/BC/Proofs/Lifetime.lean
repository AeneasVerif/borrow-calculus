import BorrowCheck.BC.Lifetime

namespace BorrowCheck.BC

@[rules_ext LftLe "Lft" 3, docRule "Eq"]
theorem lftEqRule
    {Γ : LftCtx} {α β : Option Lifetime}
    (hleft : LftLe Γ α β)
    (hright : LftLe Γ β α) :
    LftEq Γ α β :=
  ⟨hleft, hright⟩

@[rules_ext LftDead "Lft" 3, docRule "Dead-Le"]
theorem lftDeadLeRule
    {Γ : LftCtx} {α β : Option Lifetime}
    (hdead : LftDead Γ α) :
    LftLe Γ α β :=
  LftLe.deadLe hdead

end BorrowCheck.BC
