module

public import BorrowCheck.LLBCA.Path

@[expose] public section

namespace BorrowCheck.LLBCA

@[typst "llbcNoSharedBorrow" [true, true] false]
def Env.NoSharedBorrowFor (Ω : Env) (ℓ : LoanId) : Prop :=
  ∀ π P α₀ τ₀ α τ, ¬ EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ)

/-- Structural overwritability follows retained values but stops at concrete
    borrow boundaries. It does not inspect lifetimes or stored type views. -/
@[rules "LLBCα overwritable-value rules", "Overwritable",
  typst "poverwritable" [true, true] false]
inductive Overwritable : Env → Value → Prop where
  | lit : ∀ {Ω : Env} {v : Value} {lv : Literal},
      v = .lit lv → Overwritable Ω v
  | var : ∀ {Ω : Env} {v v₀ : Value} {a : String},
      v = .var a v₀ → Overwritable Ω v₀ → Overwritable Ω v
  | tuple : ∀ {Ω : Env} {v : Value} {vs : List Value},
      v = .tuple vs → (∀ w ∈ vs, Overwritable Ω w) → Overwritable Ω v
  | box : ∀ {Ω : Env} {v v₀ : Value},
      v = .box v₀ → Overwritable Ω v₀ → Overwritable Ω v
  | adt : ∀ {Ω : Env} {v : Value} {Τ : String} {n : Nat} {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value},
      v = .adt Τ n cons αs? τs υs →
      (∀ υ ∈ υs, Overwritable Ω υ) → Overwritable Ω v
  | mutBorrow : ∀ {Ω : Env} {v v₀ : Value} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p v₀ → Overwritable Ω v
  | shrBorrow : ∀ {Ω : Env} {v : Value} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value},
      v = .shrBorrow ℓ P α₀ τ₀ α τ → Overwritable Ω v
  | cyclicMutBorrow : ∀ {Ω : Env} {v v₀ : Value} {ℓ : LoanId}
      {α : Option Lifetime} {τ_p τ_c : BC.Value},
      v = .cyclicMutBorrow ℓ α τ_p τ_c v₀ → Overwritable Ω v
  | deadMutBorrowNone : ∀ {Ω : Env} {v : Value}
      {α : Option Lifetime} {τ_p τ_c : BC.Value},
      v = .deadMutBorrow α τ_p τ_c none → Overwritable Ω v
  | deadMutBorrowSome : ∀ {Ω : Env} {v v₀ : Value}
      {α : Option Lifetime} {τ_p τ_c : BC.Value},
      v = .deadMutBorrow α τ_p τ_c (some v₀) →
      Overwritable Ω v₀ → Overwritable Ω v
  | deadShrBorrowNone : ∀ {Ω : Env} {v : Value} {α : Option Lifetime} {τ : BC.Value},
      v = .deadShrBorrow α τ none → Overwritable Ω v
  | deadShrBorrowSome : ∀ {Ω : Env} {v v₀ : Value} {α : Option Lifetime} {τ : BC.Value},
      v = .deadShrBorrow α τ (some v₀) → Overwritable Ω v₀ → Overwritable Ω v
  | botNone : ∀ {Ω : Env} {v : Value} {τ : BC.Value},
      v = .bot none τ → Overwritable Ω v
  | botSome : ∀ {Ω : Env} {v v₀ : Value} {τ : BC.Value},
      v = .bot (some v₀) τ → Overwritable Ω v₀ → Overwritable Ω v
  | virtualMutLoan : ∀ {Ω : Env} {v v₀ : Value} {α₀ α : Lifetime}
      {τ_f : BC.Value} {τ_s : List BC.Value},
      v = .virtualMutLoan α₀ α v₀ τ_f τ_s →
      Overwritable Ω v₀ → Overwritable Ω v
  | fakeMutLoan : ∀ {Ω : Env} {v v₀ : Value} {α : Option Lifetime},
      v = .fakeMutLoan α v₀ → Overwritable Ω v₀ → Overwritable Ω v
  | shrLoan : ∀ {Ω : Env} {v v₀ : Value} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime},
      v = .shrLoan vis ℓ α v₀ →
      Ω.NoSharedBorrowFor ℓ → Overwritable Ω v₀ → Overwritable Ω v

attribute [docRule "Literal"] Overwritable.lit
attribute [docRule "Var"] Overwritable.var
attribute [docRule "Tuple"] Overwritable.tuple
attribute [docRule "Box"] Overwritable.box
attribute [docRule "Adt"] Overwritable.adt
attribute [docRule "MutableBorrow"] Overwritable.mutBorrow
attribute [docRule "SharedBorrow"] Overwritable.shrBorrow
attribute [docRule "CyclicMutableBorrow"] Overwritable.cyclicMutBorrow
attribute [docRule "DeadMutableBorrow-None"] Overwritable.deadMutBorrowNone
attribute [docRule "DeadMutableBorrow-Some"] Overwritable.deadMutBorrowSome
attribute [docRule "DeadSharedBorrow-None"] Overwritable.deadShrBorrowNone
attribute [docRule "DeadSharedBorrow-Some"] Overwritable.deadShrBorrowSome
attribute [docRule "Bottom-None"] Overwritable.botNone
attribute [docRule "Bottom-Some"] Overwritable.botSome
attribute [docRule "VirtualMutableLoan"] Overwritable.virtualMutLoan
attribute [docRule "FakeMutableLoan"] Overwritable.fakeMutLoan
attribute [docRule "SharedLoan"] Overwritable.shrLoan

end BorrowCheck.LLBCA

end
