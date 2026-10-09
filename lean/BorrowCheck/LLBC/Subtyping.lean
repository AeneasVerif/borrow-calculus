module

public import BorrowCheck.LLBC.Path

@[expose] public section

namespace BorrowCheck.LLBC

/-- Structural overwritability: traverse fields, stop at borrows and boxes,
    and require shared-loan identifiers to have no borrowers in the environment. -/
@[rules "LLBC overwritable-value rules", "Overwritable",
  typst "poverwritable" [true, true] false]
inductive Overwritable : Env → Value → Prop where
  | lit : ∀ {Ω : Env} {v : Value} {lv : Literal},
      v = .lit lv → Overwritable Ω v
  | bot : ∀ {Ω : Env} {v : Value} {τ : BC.Value},
      v = .bot τ → Overwritable Ω v
  | fnPtr : ∀ {Ω : Env} {v : Value} {f : String} {τs : List BC.Value},
      v = .fnPtr f τs → Overwritable Ω v
  | tuple : ∀ {Ω : Env} {v : Value} {vs : List Value},
      v = .tuple vs → (∀ w ∈ vs, Overwritable Ω w) → Overwritable Ω v
  | adt : ∀ {Ω : Env} {v : Value} {Τ : String} {n : Nat}
      {τs : List BC.Value} {vs : List Value},
      v = .adt Τ n τs vs → (∀ w ∈ vs, Overwritable Ω w) → Overwritable Ω v
  | box : ∀ {Ω : Env} {v v₀ : Value} {id_box : BoxId},
      v = .box id_box v₀ → Overwritable Ω v
  | mutBorrow : ∀ {Ω : Env} {v v₀ : Value} {ℓ : LoanId},
      v = .mutBorrow ℓ v₀ → Overwritable Ω v
  | shrBorrow : ∀ {Ω : Env} {v : Value} {ℓ : LoanId} {τ : BC.Value},
      v = .shrBorrow ℓ τ → Overwritable Ω v
  | cyclicMutBorrow : ∀ {Ω : Env} {v v₀ : Value} {ℓ : LoanId} {τ : BC.Value},
      v = .cyclicMutBorrow ℓ τ v₀ → Overwritable Ω v
  | resBorrow : ∀ {Ω : Env} {v : Value} {ℓ : LoanId} {τ : BC.Value},
      v = .resBorrow ℓ τ → Overwritable Ω v
  | cyclicResBorrow : ∀ {Ω : Env} {v : Value} {ℓ : LoanId} {τ : BC.Value},
      v = .cyclicResBorrow ℓ τ → Overwritable Ω v
  | shrLoan : ∀ {Ω : Env} {v v₀ : Value} {ℓ : LoanId},
      v = .shrLoan ℓ v₀ →
      Ω.NoSharedBorrowFor ℓ → Overwritable Ω v₀ → Overwritable Ω v

/-- Representation subtyping changes only shared-loan wrappers. Freshness uses
    the threaded reserve set and source value. -/
@[rules "LLBC subtyping rules", "Subtype",
  typst "llbcSubtype" [true, true, true] false]
inductive Subtype : Finset LoanId → Value → Value → Prop where
  | refl : ∀ {Λ : Finset LoanId} {v v' : Value},
      v = v' → Subtype Λ v v'
  | transRule : ∀ {Λ : Finset LoanId} {v₀ v₁ v₂ : Value},
      Subtype Λ v₀ v₁ →
      Subtype (Λ ∪ v₀.loanSet) v₁ v₂ →
      Subtype Λ v₀ v₂
  | mutBorrow : ∀ {Λ : Finset LoanId} {v v' v₀ v'₀ : Value} {ℓ : LoanId},
      v = .mutBorrow ℓ v₀ → v' = .mutBorrow ℓ v'₀ →
      Subtype (insert ℓ Λ) v₀ v'₀ → Subtype Λ v v'
  | box : ∀ {Λ : Finset LoanId} {v v' v₀ v'₀ : Value} {id_box : BoxId},
      v = .box id_box v₀ → v' = .box id_box v'₀ →
      Subtype Λ v₀ v'₀ → Subtype Λ v v'
  | shrLoan : ∀ {Λ : Finset LoanId} {v v' v₀ v'₀ : Value} {ℓ : LoanId},
      v = .shrLoan ℓ v₀ → v' = .shrLoan ℓ v'₀ →
      Subtype (insert ℓ Λ) v₀ v'₀ → Subtype Λ v v'
  | shrLoanLeft : ∀ {Λ : Finset LoanId} {v v' v₀ : Value} {ℓ : LoanId},
      v = .shrLoan ℓ v₀ →
      Subtype (insert ℓ Λ) v₀ v' → Subtype Λ v v'
  | resLoan : ∀ {Λ : Finset LoanId} {v v' v₀ v'₀ : Value}
      {ℓ : LoanId} {τ : BC.Value},
      v = .resLoan ℓ v₀ τ → v' = .resLoan ℓ v'₀ τ →
      Subtype (insert ℓ Λ) v₀ v'₀ → Subtype Λ v v'
  | shrLoanRight : ∀ {Λ : Finset LoanId} {v v' v'₀ : Value} {ℓ : LoanId},
      v' = .shrLoan ℓ v'₀ →
      ℓ ∉ Λ → ℓ ∉ v.loanSet →
      Subtype (insert ℓ Λ) v v'₀ → Subtype Λ v v'
  | tuple : ∀ {Λ : Finset LoanId} {v v' : Value} {vs vs' : List Value},
      v = .tuple vs → v' = .tuple vs' →
      (hlen : vs.length = vs'.length) →
      (∀ k (hk : k < vs.length),
        Subtype
          ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
            (Value.tuple (vs'.take k)).loanSet)
          vs[k] vs'[k]) →
      Subtype Λ v v'
  | adt : ∀ {Λ : Finset LoanId} {v v' : Value} {Τ : String} {n : Nat}
      {τs : List BC.Value} {vs vs' : List Value},
      v = .adt Τ n τs vs → v' = .adt Τ n τs vs' →
      (hlen : vs.length = vs'.length) →
      (∀ k (hk : k < vs.length),
        Subtype
          ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
            (Value.tuple (vs'.take k)).loanSet)
          vs[k] vs'[k]) →
      Subtype Λ v v'

attribute [docRule "Literal"] Overwritable.lit
attribute [docRule "Bottom"] Overwritable.bot
attribute [docRule "FnPtr"] Overwritable.fnPtr
attribute [docRule "Tuple"] Overwritable.tuple
attribute [docRule "Adt"] Overwritable.adt
attribute [docRule "Box"] Overwritable.box
attribute [docRule "MutableBorrow"] Overwritable.mutBorrow
attribute [docRule "SharedBorrow"] Overwritable.shrBorrow
attribute [docRule "CyclicMutableBorrow"] Overwritable.cyclicMutBorrow
attribute [docRule "ReservedBorrow"] Overwritable.resBorrow
attribute [docRule "CyclicReservedBorrow"] Overwritable.cyclicResBorrow
attribute [docRule "SharedLoan"] Overwritable.shrLoan

attribute [docRule "Refl"] Subtype.refl
attribute [docRule "Trans"] Subtype.transRule
attribute [docRule "MutableBorrow"] Subtype.mutBorrow
attribute [docRule "Box"] Subtype.box
attribute [docRule "SharedLoan"] Subtype.shrLoan
attribute [docRule "SharedLoan-Left"] Subtype.shrLoanLeft
attribute [docRule "ReservedLoan"] Subtype.resLoan
attribute [docRule "SharedLoan-Right"] Subtype.shrLoanRight
attribute [docRule "Tuple"] Subtype.tuple
attribute [docRule "Adt"] Subtype.adt

end BorrowCheck.LLBC

end
