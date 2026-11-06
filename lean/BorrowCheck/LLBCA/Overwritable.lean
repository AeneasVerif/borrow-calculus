module

public import BorrowCheck.LLBCA.Path

@[expose] public section

namespace BorrowCheck.LLBCA

@[typst "llbcNoSharedBorrow" [true, true] false]
def Env.NoSharedBorrowFor (Ω : Env) (ℓ : LoanId) : Prop :=
  ∀ π α₀ τ₀ α τ, ¬ EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ)

/-- Structural overwritability follows retained values but stops at concrete
    borrow and box boundaries. It does not inspect lifetimes or stored type views. -/
@[rules "LLBCα overwritable-value rules", "Overwritable",
  typst "poverwritable" [true, true] false]
inductive Overwritable : Env → Value → Prop where
  | lit : ∀ {Ω : Env} {v : Value} {q : Option (SymbolId × Bool)} {lv : Literal},
      v = .lit q lv → Overwritable Ω v
  | var : ∀ {Ω : Env} {v v₀ : Value} {a : String},
      v = .var a v₀ → Overwritable Ω v₀ → Overwritable Ω v
  | tuple : ∀ {Ω : Env} {v : Value} {vs : List Value},
      v = .tuple vs → (∀ w ∈ vs, Overwritable Ω w) → Overwritable Ω v
  | box : ∀ {Ω : Env} {v v₀ : Value},
      v = .box v₀ → Overwritable Ω v
  | adt : ∀ {Ω : Env} {v : Value} {Τ : String} {n : Nat} {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value},
      v = .adt Τ n cons αs? τs υs →
      (∀ υ ∈ υs, Overwritable Ω υ) → Overwritable Ω v
  | mutBorrow : ∀ {Ω : Env} {v v₀ : Value} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v₀ → Overwritable Ω v
  | shrBorrow : ∀ {Ω : Env} {v : Value} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value},
      v = .shrBorrow ℓ α₀ τ₀ α τ → Overwritable Ω v
  | cyclicMutBorrow : ∀ {Ω : Env} {v v₀ : Value} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v₀ → Overwritable Ω v
  | resBorrow : ∀ {Ω : Env} {v : Value} {res : Bool} {ℓ : LoanId}
      {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
      {τs : List BC.Value},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f → Overwritable Ω v
  | activatedResBorrow : ∀ {Ω : Env} {v v_b : Value}
      {α β : Option Lifetime} {τ_p τ_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      Overwritable Ω v_b → Overwritable Ω v
  | cyclicResBorrow : ∀ {Ω : Env} {v : Value} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Value}
      {τs : List BC.Value},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs → Overwritable Ω v
  | activatedResLoan : ∀ {Ω : Env} {v v_l : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      Overwritable Ω v_l → Overwritable Ω v
  | deadMutBorrowNone : ∀ {Ω : Env} {v : Value}
      {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none → Overwritable Ω v
  | deadMutBorrowSome : ∀ {Ω : Env} {v v₀ : Value}
      {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v₀) →
      Overwritable Ω v₀ → Overwritable Ω v
  | deadShrBorrowNone : ∀ {Ω : Env} {v : Value} {α : Option Lifetime} {τ₀ τ : BC.Value},
      v = .deadShrBorrow α τ₀ τ none → Overwritable Ω v
  | deadShrBorrowSome : ∀ {Ω : Env} {v v₀ : Value} {α : Option Lifetime} {τ₀ τ : BC.Value},
      v = .deadShrBorrow α τ₀ τ (some v₀) → Overwritable Ω v₀ → Overwritable Ω v
  | botNone : ∀ {Ω : Env} {v : Value} {τ : BC.Value},
      v = .bot none τ → Overwritable Ω v
  | fnPtr : ∀ {Ω : Env} {v : Value} {f : String}
      {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 → Overwritable Ω v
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
  | ifThenElse : ∀ {Ω : Env} {source v : Value} {s : SymbolId} {b : Bool}
      {τ_i_0 τ : BC.Value},
      source = .ifThenElse s b v τ_i_0 τ →
      Overwritable Ω v →
      Overwritable Ω source

attribute [docRule "Literal"] Overwritable.lit
attribute [docRule "Var"] Overwritable.var
attribute [docRule "Tuple"] Overwritable.tuple
attribute [docRule "Box"] Overwritable.box
attribute [docRule "Adt"] Overwritable.adt
attribute [docRule "MutableBorrow"] Overwritable.mutBorrow
attribute [docRule "SharedBorrow"] Overwritable.shrBorrow
attribute [docRule "CyclicMutableBorrow"] Overwritable.cyclicMutBorrow
attribute [docRule "ReservedBorrow"] Overwritable.resBorrow
attribute [docRule "ActivatedReservedBorrow"] Overwritable.activatedResBorrow
attribute [docRule "CyclicReservedBorrow"] Overwritable.cyclicResBorrow
attribute [docRule "ActivatedReservedLoan"] Overwritable.activatedResLoan
attribute [docRule "DeadMutableBorrow-None"] Overwritable.deadMutBorrowNone
attribute [docRule "DeadMutableBorrow-Some"] Overwritable.deadMutBorrowSome
attribute [docRule "DeadSharedBorrow-None"] Overwritable.deadShrBorrowNone
attribute [docRule "DeadSharedBorrow-Some"] Overwritable.deadShrBorrowSome
attribute [docRule "Bottom-None"] Overwritable.botNone
attribute [docRule "FnPtr"] Overwritable.fnPtr
attribute [docRule "Bottom-Some"] Overwritable.botSome
attribute [docRule "VirtualMutableLoan"] Overwritable.virtualMutLoan
attribute [docRule "FakeMutableLoan"] Overwritable.fakeMutLoan
attribute [docRule "SharedLoan"] Overwritable.shrLoan
attribute [docRule "IfThenElse"] Overwritable.ifThenElse

end BorrowCheck.LLBCA

end
