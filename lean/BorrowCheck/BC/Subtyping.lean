import BorrowCheck.BC.Compatibility
import BorrowCheck.BC.TypeVariable
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.BC

@[typst "lkill" [true, true] false]
def LftCtx.kill (Γ : LftCtx) : Option Lifetime → LftCtx
  | none => Γ
  | some α =>
      { live := Γ.live \ {α}
        frozen := Γ.frozen \ {α}
        constraints := Γ.constraints }

@[typst "lkillset" [true, true] false]
def LftCtx.killSet (Γ : LftCtx) (Alpha : Finset Lifetime) : LftCtx :=
  { live := Γ.live \ (Alpha : Set Lifetime)
    frozen := Γ.frozen \ (Alpha : Set Lifetime)
    constraints := Γ.constraints }

/-- Shared subtyping `Γ ⊢ τ ≤ˢ τ'`. Used to weaken shared borrows (and mutable borrows
seen through a shared borrow). It is self-recursive and only depends on `Compat`, not on
`Subtype`. Note that the lifetimes of shared loans are unconstrained: in exchange, we
forbid creating shared reborrows out of shared loans hidden behind a shared borrow. -/
@[rules "Shared subtyping rules", "SharedSubtype", typst "jssubtype" [true, true, true, true]]
inductive SharedSubtype : TyVarCtx → LftCtx → Value → Value → Prop where
  /-- SharedSubtype-Refl -/
  | refl : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ τ : Value},
      v₀ = τ →
      SharedSubtype Δ Γ v₀ τ
  /-- SharedSubtype-MutableBorrow (promise: compatibility; current: shared subtyping) -/
  | mutBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      Compat τ_p τ'_p →
      SharedSubtype Δ Γ τ_c τ'_c →
      SharedSubtype Δ Γ v₀ v₁
  /-- SharedSubtype-SharedBorrow -/
  | shrBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SharedSubtype Δ Γ τ τ' →
      SharedSubtype Δ Γ v₀ v₁
  /-- SharedSubtype-MutableLoan -/
  | mutLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      SharedSubtype Δ Γ τ τ' →
      SharedSubtype Δ Γ v₀ v₁
  /-- SharedSubtype-SharedLoan (the lifetimes of the shared loans are unconstrained) -/
  | shrLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      SharedSubtype Δ Γ τ τ' →
      SharedSubtype Δ Γ v₀ v₁
  /-- SharedSubtype-Box -/
  | box : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      SharedSubtype Δ Γ τ τ' →
      SharedSubtype Δ Γ v₀ v₁
  /-- SharedSubtype-Tuple -/
  | tuple : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} {τs τs' : List Value},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        SharedSubtype Δ Γ τs[i] τs'[i]) →
      SharedSubtype Δ Γ v₀ v₁
  /-- SharedSubtype-Bot -/
  | bot : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ τ τ_p : Value},
      v₀ = τ →
      v₁ = .bot τ_p →
      Compat τ τ_p →
      SharedSubtype Δ Γ v₀ v₁
  /-- SharedSubtype-MutableBorrow-Dead-Right -/
  | mutBorrowDeadRight : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ_p τ_c : Value},
      v₁ = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      Compat v₀ (.mutBorrow α τ_p τ_c) →
      SharedSubtype Δ Γ v₀ v₁
  /-- SharedSubtype-SharedBorrow-Dead-Right -/
  | shrBorrowDeadRight : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ : Value},
      v₁ = .shrBorrow α τ →
      LftDead Γ α →
      Compat v₀ (.shrBorrow α τ) →
      SharedSubtype Δ Γ v₀ v₁
  /-- SharedSubtype-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SharedSubtype Δ Γ τ τ' →
      SharedSubtype Δ Γ v₀ v₁
  /-- SharedSubtype-SharedLoan-Left (no dead premise) -/
  | shrLoanLeft : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      SharedSubtype Δ Γ τ τ' →
      SharedSubtype Δ Γ v₀ v₁
  /-- SharedSubtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SharedSubtype Δ (Γ.kill α) τ τ' →
      SharedSubtype Δ Γ v₀ v₁
  /-- SharedSubtype-SharedLoan-Right (no dead premise) -/
  | shrLoanRight : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      SharedSubtype Δ Γ τ τ' →
      SharedSubtype Δ Γ v₀ v₁

/-! Subtyping `Γ ⊢ τ ≤ τ'` and forgettability
`Γ, α? ⊢_inside τ ≤ ⊥`. -/
mutual

@[rules "Subtyping rules", "Subtype", typst "jsubtype" [true, true, true, true]]
inductive Subtype : TyVarCtx → LftCtx → Value → Value → Prop where
  /-- Subtype-Refl -/
  | refl : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ τ : Value},
      v₀ = τ →
      Subtype Δ Γ v₀ τ
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →            -- β ≤ α
      Subtype Δ Γ τ'_p τ_p →     -- τ'_p ≤ τ_p
      Subtype Δ Γ τ_c τ'_c → -- τ_c ≤ τ'_c
      Subtype Δ Γ v₀ v₁
  /-- Subtype-SharedBorrow (uses shared subtyping for the inner type) -/
  | shrBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SharedSubtype Δ Γ τ τ' →
      Subtype Δ Γ v₀ v₁
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      Subtype Δ Γ τ τ' →
      Subtype Δ Γ v₀ v₁
  /-- Subtype-SharedLoan -/
  | shrLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      Subtype Δ Γ τ τ' →
      Subtype Δ Γ v₀ v₁
  /-- Subtype-Box -/
  | box : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      Subtype Δ Γ τ τ' →
      Subtype Δ Γ v₀ v₁
  /-- Subtype-Tuple -/
  | tuple : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} {τs τs' : List Value},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        Subtype Δ Γ τs[i] τs'[i]) →
      Subtype Δ Γ v₀ v₁
  /-- Subtype-Bot -/
  | bot : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ τ τ_b : Value},
      v₀ = τ →
      v₁ = .bot τ_b →
      Forgettable Δ Γ none false τ →
      Compat τ_b τ →
      Subtype Δ Γ v₀ v₁
  /-- Subtype-MutableBorrow-Dead-Right -/
  | mutBorrowDeadRight : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ_p τ_c : Value},
      v₁ = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      Forgettable Δ Γ none false v₀ →
      Compat τ_p τ_c →
      Compat v₀ (.mutBorrow α τ_p τ_c) →
      Subtype Δ Γ v₀ v₁
  /-- Subtype-SharedBorrow-Dead-Right -/
  | shrBorrowDeadRight : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ : Value},
      v₁ = .shrBorrow α τ →
      LftDead Γ α →
      Forgettable Δ Γ none false v₀ →
      Compat v₀ (.shrBorrow α τ) →
      Subtype Δ Γ v₀ v₁
  /-- Subtype-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      Subtype Δ Γ τ τ' →
      Subtype Δ Γ v₀ v₁
  /-- Subtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      Subtype Δ Γ τ τ' →
      Subtype Δ Γ v₀ v₁
  /-- Subtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      Subtype Δ (Γ.kill α) τ τ' →
      Forgettable Δ Γ α true τ →
      Subtype Δ Γ v₀ v₁
  /-- Subtype-MutableLoan-Same -/
  | mutLoanSame : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      Subtype Δ Γ τ τ' →
      Subtype Δ Γ v₀ v₁
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      Subtype Δ Γ τ τ' →
      Subtype Δ Γ v₀ v₁

@[rules "Forgettable rules", "Forgettable", typst "jforgetbc" [true, true, true, true, true]]
inductive Forgettable :
    TyVarCtx → LftCtx → Option Lifetime → Bool → Value → Prop where
  /-- Forgettable-Var -/
  | var : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime}
      {inside : Bool} {v : Value} {name : String},
      v = .var name →
      TyVarForget Δ name →
      Forgettable Δ Γ α inside v
  /-- Forgettable-Box -/
  | box : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v τ : Value},
      v = .box τ →
      Forgettable Δ Γ α inside τ →
      Forgettable Δ Γ α inside v
  /-- Forgettable-Tuple -/
  | tuple : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length),
        Forgettable Δ Γ α inside τs[i]) →
      Forgettable Δ Γ α inside v
  /-- Forgettable-Literal -/
  | lit : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value}
      {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      Forgettable Δ Γ α inside v
  /-- Forgettable-MutableBorrow -/
  | mutBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime}
      {inside : Bool} {v : Value}
      {β : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow β τ_p τ_c →
      Subtype Δ (Γ.kill β) τ_c τ_p →
      Forgettable Δ Γ β true τ_c →
      Forgettable Δ Γ α inside v
  /-- Forgettable-MutableBorrow-Endable -/
  | mutBorrowEndable : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime}
      {inside : Bool} {v : Value}
      {β : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow β τ_p τ_c →
      Subtype Δ Γ τ_c τ_p →
      Forgettable Δ Γ α inside v
  /-- Forgettable-SharedBorrow -/
  | shrBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime}
      {inside : Bool} {v : Value}
      {β : Option Lifetime} {τ : Value},
      v = .shrBorrow β τ →
      Forgettable Δ Γ α inside v
  /-- Forgettable-MutableLoan -/
  | mutLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime}
      {inside : Bool} {v : Value} {β : Option Lifetime} {τ : Value},
      v = .mutLoan β τ →
      Forgettable Δ Γ α inside τ →
      (inside = true ∨ LftDead Γ β) →
      Forgettable Δ Γ α inside v
  /-- Forgettable-SharedLoan -/
  | shrLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime}
      {inside : Bool} {v : Value} {β : Option Lifetime} {τ : Value},
      v = .shrLoan β τ →
      Forgettable Δ Γ α inside τ →
      (inside = true ∨ LftDead Γ β) →
      Forgettable Δ Γ α inside v
  /-- Forgettable-Bot -/
  | bot : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v τ : Value},
      v = .bot τ →
      Forgettable Δ Γ α inside v

end

def EquivType (Δ : TyVarCtx) (Γ : LftCtx) (τ₁ τ₂ : Value) : Prop :=
  Subtype Δ Γ τ₁ τ₂ ∧ Subtype Δ Γ τ₂ τ₁

mutual
/-- `Γ ⊢ τ` — every lifetime occurring in the type `τ` is live under `Γ`. Used as a
    well-formedness premise on promise types (so freshly-created loans/borrows are all-live). -/
@[typst "jalllive" [true, true]]
def Value.AllLive (Γ : LftCtx) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => Values.AllLive Γ τs
  | .mutBorrow α τ_p τ_c =>
      LftLiveOpt Γ α ∧ Value.AllLive Γ τ_p ∧ Value.AllLive Γ τ_c
  | .shrBorrow α τ => LftLiveOpt Γ α ∧ Value.AllLive Γ τ
  | .mutLoan α τ => LftLiveOpt Γ α ∧ Value.AllLive Γ τ
  | .shrLoan α τ => LftLiveOpt Γ α ∧ Value.AllLive Γ τ
  | .box τ => Value.AllLive Γ τ
  | .bot _ => True

def Values.AllLive (Γ : LftCtx) : List Value → Prop
  | [] => True
  | τ :: τs => Value.AllLive Γ τ ∧ Values.AllLive Γ τs
end

/-! ### DocGen annotations -/
attribute [docRule "Refl"] SharedSubtype.refl
attribute [docRule "MutableBorrow"] SharedSubtype.mutBorrow
attribute [docRule "SharedBorrow"] SharedSubtype.shrBorrow
attribute [docRule "MutableLoan"] SharedSubtype.mutLoan
attribute [docRule "SharedLoan"] SharedSubtype.shrLoan
attribute [docRule "Box"] SharedSubtype.box
attribute [docRule "Tuple"] SharedSubtype.tuple
attribute [docRule "Bot"] SharedSubtype.bot
attribute [docRule "MutableBorrow-Dead-Right"] SharedSubtype.mutBorrowDeadRight
attribute [docRule "SharedBorrow-Dead-Right"] SharedSubtype.shrBorrowDeadRight
attribute [docRule "MutableLoan-Dead-Left"] SharedSubtype.mutLoanDeadLeft
attribute [docRule "SharedLoan-Left"] SharedSubtype.shrLoanLeft
attribute [docRule "MutableLoan-Right"] SharedSubtype.mutLoanRight
attribute [docRule "SharedLoan-Right"] SharedSubtype.shrLoanRight
attribute [docRule "Refl"] Subtype.refl
attribute [docRule "MutableBorrow"] Subtype.mutBorrow
attribute [docRule "SharedBorrow"] Subtype.shrBorrow
attribute [docRule "MutableLoan"] Subtype.mutLoan
attribute [docRule "SharedLoan"] Subtype.shrLoan
attribute [docRule "Box"] Subtype.box
attribute [docRule "Tuple"] Subtype.tuple
attribute [docRule "Bot"] Subtype.bot
attribute [docRule "MutableBorrow-Dead-Right"] Subtype.mutBorrowDeadRight
attribute [docRule "SharedBorrow-Dead-Right"] Subtype.shrBorrowDeadRight
attribute [docRule "MutableLoan-Dead-Left"] Subtype.mutLoanDeadLeft
attribute [docRule "SharedLoan-Dead-Left"] Subtype.shrLoanDeadLeft
attribute [docRule "MutableLoan-Right"] Subtype.mutLoanRight
attribute [docRule "MutableLoan-Same"] Subtype.mutLoanSame
attribute [docRule "SharedLoan-Right"] Subtype.shrLoanRight
attribute [docRule "Box"] Forgettable.box
attribute [docRule "Var"] Forgettable.var
attribute [docRule "Tuple"] Forgettable.tuple
attribute [docRule "Literal"] Forgettable.lit
attribute [docRule "MutableBorrow"] Forgettable.mutBorrow
attribute [docRule "MutableBorrow-Endable"] Forgettable.mutBorrowEndable
attribute [docRule "SharedBorrow"] Forgettable.shrBorrow
attribute [docRule "MutableLoan"] Forgettable.mutLoan
attribute [docRule "SharedLoan"] Forgettable.shrLoan
attribute [docRule "Bot"] Forgettable.bot

end BorrowCheck.BC
