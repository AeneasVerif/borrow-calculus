module

public import BorrowCheck.LLBCA.Overwritable

@[expose] public section

namespace BorrowCheck.LLBCA

example {Ω : Env} {ℓ k : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ : BC.Value} :
    Overwritable Ω (.mutBorrow ℓ α₀ α τ (.mutLoan true k α₀ α₀ τ [])) :=
  .mutBorrow rfl

example {Ω : Env} {ℓ k : LoanId} {α : Option Lifetime} {τ : BC.Value} :
    Overwritable Ω (.cyclicMutBorrow ℓ α τ τ (.cyclicMutLoan true k α τ [])) :=
  .cyclicMutBorrow rfl

example {Ω : Env} {α : Option Lifetime} {τ : BC.Value} :
    Overwritable Ω (.deadMutBorrow α τ τ (some (.box (.lit (.bool true))))) :=
  .deadMutBorrowSome rfl (.box rfl (.lit rfl))

example {Ω : Env} {α : Option Lifetime} {τ : BC.Value} :
    Overwritable Ω (.deadShrBorrow α τ (some (.bot (some (.lit (.bool true))) τ))) :=
  .deadShrBorrowSome rfl (.botSome rfl (.lit rfl))

example {Ω : Env} {π : Path} {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ τ : BC.Value} {α β : Option Lifetime} {vis : Bool} {v : Value}
    (hb : EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ)) :
    ¬ Overwritable Ω (.shrLoan vis ℓ β v) := by
  intro h
  cases h with
  | shrLoan he hn hi =>
      cases he
      exact hn π P α₀ τ₀ α τ hb
  | lit he | var he | tuple he | box he | adt he | mutBorrow he
  | shrBorrow he | cyclicMutBorrow he | deadMutBorrowNone he | deadMutBorrowSome he
  | deadShrBorrowNone he | deadShrBorrowSome he | botNone he | botSome he
  | virtualMutLoan he | fakeMutLoan he => cases he

example {Ω : Env} {ℓ : LoanId} {vis : Bool} {α : Option Lifetime}
    {τ : BC.Value} {τs : List BC.Value} :
    ¬ Overwritable Ω (.cyclicMutLoan vis ℓ α τ τs) := by
  intro h
  cases h with
  | lit he | var he | tuple he | box he | adt he | mutBorrow he
  | shrBorrow he | cyclicMutBorrow he | deadMutBorrowNone he | deadMutBorrowSome he
  | deadShrBorrowNone he | deadShrBorrowSome he | botNone he | botSome he
  | virtualMutLoan he | fakeMutLoan he | shrLoan he => cases he

end BorrowCheck.LLBCA

end
