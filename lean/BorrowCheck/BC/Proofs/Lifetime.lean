module

public import BorrowCheck.BC.Lifetime

@[expose] public section

namespace BorrowCheck.BC

@[rules_ext LftLe "Lft" 3, docRule "Eq"]
theorem lftEqRule
    {Γ : LftCtx} {α β : Option Lifetime}
    (hleft : LftLe Γ α β)
    (hright : LftLe Γ β α) :
    LftEq Γ α β :=
  ⟨hleft, hright⟩

end BorrowCheck.BC

end
