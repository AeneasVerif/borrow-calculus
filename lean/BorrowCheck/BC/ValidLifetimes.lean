/-
  BorrowCheck.BC.ValidLifetimes — Types with all-valid / all-live lifetimes

  See `doc/BC/04-lifetimes.typ` (§ Liveness, validity, and types with
  all-valid lifetimes).
-/
module

public import BorrowCheck.BC.Env
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- `Γ ⊢ valid(C)`: the endpoints of the lifetime constraints `C` are valid
    (`doc/BC/04-lifetimes.typ`, *Definition (valid lifetimes constraints)*).
    The quantification `∀ (α? ≤ β?) ∈ C` ranges over constraints between
    optional *free* lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention): every
    constraint of `C` must be one (`LftVarConstraint` also allows bound
    endpoints), whose endpoints are valid. -/
@[typst "jallvalid" [true, true]]
def LftVarConstraint.AllValid (Γ : LftCtx) (C : List LftVarConstraint) : Prop :=
  ∀ c ∈ C, ∃ α β : Option Lifetime, c = ⟨α, β⟩ ∧ LftLiveOpt Γ α ∧ LftLiveOpt Γ β

/-- `Γ ⊢ valid(τ)` — every lifetime occurring in `τ` is empty or live under `Γ`.
    Bottom and unfolded constructor layout annotations are ignored. The binder of
    a function pointer is opened with fresh lifetimes, made live.
    See `doc/BC/04-lifetimes.typ`, *Definition (all lifetimes are valid)*.

    The reference defines `valid` by equations; it is mechanized as an
    inductive predicate with one constructor per equation, so that its lifetime
    metavariables range over optional *free* lifetimes (`doc/BC/01-grammar.typ`,
    ⚠ Convention). -/
@[rules "Types with all-valid lifetimes", "Valid", typst "jallvalid" [true, true]]
inductive Value.AllValidLifetimes : LftCtx → Value → Prop where
  | lit : ∀ {Γ : LftCtx} {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      AllValidLifetimes Γ v
  | var : ∀ {Γ : LftCtx} {v : Value} {a : String},
      v = .var a →
      AllValidLifetimes Γ v
  | tuple : ∀ {Γ : LftCtx} {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), AllValidLifetimes Γ τs[i]) →
      AllValidLifetimes Γ v
  | mutBorrow : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      LftLiveOpt Γ α →
      AllValidLifetimes Γ τ_p →
      AllValidLifetimes Γ τ_c →
      AllValidLifetimes Γ v
  | shrBorrow : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      LftLiveOpt Γ α →
      AllValidLifetimes Γ τ →
      AllValidLifetimes Γ v
  | mutLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      LftLiveOpt Γ α →
      AllValidLifetimes Γ τ →
      AllValidLifetimes Γ v
  | shrLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      LftLiveOpt Γ α →
      AllValidLifetimes Γ τ →
      AllValidLifetimes Γ v
  | resBorrow : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftLiveOpt Γ α →
      LftLiveOpt Γ β →
      AllValidLifetimes Γ τ_p →
      AllValidLifetimes Γ τ_f →
      AllValidLifetimes Γ v
  | resLoan : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      LftLiveOpt Γ α →
      LftLiveOpt Γ β →
      AllValidLifetimes Γ τ_p →
      AllValidLifetimes Γ τ_c →
      AllValidLifetimes Γ τ_f →
      AllValidLifetimes Γ v
  | box : ∀ {Γ : LftCtx} {v τ : Value},
      v = .box τ →
      AllValidLifetimes Γ τ →
      AllValidLifetimes Γ v
  | adt : ∀ {Γ : LftCtx} {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (∀ i (hi : i < αs.length), LftLiveOpt Γ αs[i]) →
      (∀ j (hj : j < τs.length), AllValidLifetimes Γ τs[j]) →
      AllValidLifetimes Γ v
  | cons : ∀ {Γ : LftCtx} {v : Value} {T : String} {n : Nat} {τs υs : List Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), AllValidLifetimes Γ υs[k]) →
      AllValidLifetimes Γ v
  | bot : ∀ {Γ : LftCtx} {v τ : Value},
      v = .bot τ →
      AllValidLifetimes Γ v
  | symbolic : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      AllValidLifetimes Γ v
  | ifThenElse : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      AllValidLifetimes Γ τ₀ →
      AllValidLifetimes Γ τ₁ →
      AllValidLifetimes Γ v
  | fnPtr : ∀ {Γ : LftCtx} {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      Fresh n βs (Γ.lifetimes ∪ v.lifetimes) →
      LftVarConstraint.AllValid (Γ.addLives βs) (LftVarConstraint.openBody (βs.map some) C) →
      (∀ i (hi : i < τs.length),
        AllValidLifetimes (Γ.addLives βs) (τs[i].openBody (βs.map some))) →
      AllValidLifetimes (Γ.addLives βs) (τ.openBody (βs.map some)) →
      AllValidLifetimes Γ v

/-- `Γ ⊢ live(C)`: the endpoints of the lifetime constraints `C` are live
    (`doc/BC/04-lifetimes.typ`, § Liveness, validity, and types with all-valid
    lifetimes). As for `LftVarConstraint.AllValid`, the endpoints range over
    optional free lifetimes. -/
@[typst "jalllive" [true, true]]
def LftVarConstraint.AllLive (Γ : LftCtx) (C : List LftVarConstraint) : Prop :=
  ∀ c ∈ C, ∃ α β : Option Lifetime, c = ⟨α, β⟩ ∧ LftLiveNonempty Γ α ∧ LftLiveNonempty Γ β

/-- `Γ ⊢ live(τ)` — like `Value.AllValidLifetimes`, except that every lifetime
    occurring in `τ` must be *live* (in particular, not `∅`) under `Γ`, including
    the lifetimes of the constraints of function pointers.
    See `doc/BC/04-lifetimes.typ`. The reference only spells out the
    function-pointer case and defines the others "similarly to `valid`": there is
    one constructor per equation of `valid`, liveness replacing validity. -/
@[rules "Types with all-live lifetimes", "Live", typst "jalllive" [true, true]]
inductive Value.AllLiveLifetimes : LftCtx → Value → Prop where
  | lit : ∀ {Γ : LftCtx} {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      AllLiveLifetimes Γ v
  | var : ∀ {Γ : LftCtx} {v : Value} {a : String},
      v = .var a →
      AllLiveLifetimes Γ v
  | tuple : ∀ {Γ : LftCtx} {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), AllLiveLifetimes Γ τs[i]) →
      AllLiveLifetimes Γ v
  | mutBorrow : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      LftLiveNonempty Γ α →
      AllLiveLifetimes Γ τ_p →
      AllLiveLifetimes Γ τ_c →
      AllLiveLifetimes Γ v
  | shrBorrow : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      LftLiveNonempty Γ α →
      AllLiveLifetimes Γ τ →
      AllLiveLifetimes Γ v
  | mutLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      LftLiveNonempty Γ α →
      AllLiveLifetimes Γ τ →
      AllLiveLifetimes Γ v
  | shrLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      LftLiveNonempty Γ α →
      AllLiveLifetimes Γ τ →
      AllLiveLifetimes Γ v
  | resBorrow : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftLiveNonempty Γ α →
      LftLiveNonempty Γ β →
      AllLiveLifetimes Γ τ_p →
      AllLiveLifetimes Γ τ_f →
      AllLiveLifetimes Γ v
  | resLoan : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      LftLiveNonempty Γ α →
      LftLiveNonempty Γ β →
      AllLiveLifetimes Γ τ_p →
      AllLiveLifetimes Γ τ_c →
      AllLiveLifetimes Γ τ_f →
      AllLiveLifetimes Γ v
  | box : ∀ {Γ : LftCtx} {v τ : Value},
      v = .box τ →
      AllLiveLifetimes Γ τ →
      AllLiveLifetimes Γ v
  | adt : ∀ {Γ : LftCtx} {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (∀ i (hi : i < αs.length), LftLiveNonempty Γ αs[i]) →
      (∀ j (hj : j < τs.length), AllLiveLifetimes Γ τs[j]) →
      AllLiveLifetimes Γ v
  | cons : ∀ {Γ : LftCtx} {v : Value} {T : String} {n : Nat} {τs υs : List Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), AllLiveLifetimes Γ υs[k]) →
      AllLiveLifetimes Γ v
  | bot : ∀ {Γ : LftCtx} {v τ : Value},
      v = .bot τ →
      AllLiveLifetimes Γ v
  | symbolic : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      AllLiveLifetimes Γ v
  | ifThenElse : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      AllLiveLifetimes Γ τ₀ →
      AllLiveLifetimes Γ τ₁ →
      AllLiveLifetimes Γ v
  | fnPtr : ∀ {Γ : LftCtx} {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      Fresh n βs (Γ.lifetimes ∪ v.lifetimes) →
      LftVarConstraint.AllLive (Γ.addLives βs) (LftVarConstraint.openBody (βs.map some) C) →
      (∀ i (hi : i < τs.length),
        AllLiveLifetimes (Γ.addLives βs) (τs[i].openBody (βs.map some))) →
      AllLiveLifetimes (Γ.addLives βs) (τ.openBody (βs.map some)) →
      AllLiveLifetimes Γ v

/-- `Γ ⊢ valid(τ⃗)`: `Γ ⊢ valid(τ)` lifted pointwise to lists of types
    (`doc/BC/04-lifetimes.typ`). -/
@[typst "jallvalid" [true, true]]
def Values.AllValidLifetimes (Γ : LftCtx) (τs : List Value) : Prop :=
  ∀ τ ∈ τs, Value.AllValidLifetimes Γ τ

/-- `Γ ⊢ valid(Ω)` — every binding type has only valid lifetime occurrences. -/
@[typst "jallvalid" [true, true]]
def Env.AllValidLifetimes (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, Value.AllValidLifetimes Γ p.2

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Value.AllValidLifetimes.lit
attribute [docRule "Var"] Value.AllValidLifetimes.var
attribute [docRule "Tuple"] Value.AllValidLifetimes.tuple
attribute [docRule "MutBorrow"] Value.AllValidLifetimes.mutBorrow
attribute [docRule "SharedBorrow"] Value.AllValidLifetimes.shrBorrow
attribute [docRule "MutLoan"] Value.AllValidLifetimes.mutLoan
attribute [docRule "SharedLoan"] Value.AllValidLifetimes.shrLoan
attribute [docRule "ReservedBorrow"] Value.AllValidLifetimes.resBorrow
attribute [docRule "ReservedLoan"] Value.AllValidLifetimes.resLoan
attribute [docRule "Box"] Value.AllValidLifetimes.box
attribute [docRule "Adt"] Value.AllValidLifetimes.adt
attribute [docRule "Cons"] Value.AllValidLifetimes.cons
attribute [docRule "Bottom"] Value.AllValidLifetimes.bot
attribute [docRule "Symbolic"] Value.AllValidLifetimes.symbolic
attribute [docRule "IfThenElse"] Value.AllValidLifetimes.ifThenElse
attribute [docRule "FnPtr"] Value.AllValidLifetimes.fnPtr
attribute [docRule "Literal"] Value.AllLiveLifetimes.lit
attribute [docRule "Var"] Value.AllLiveLifetimes.var
attribute [docRule "Tuple"] Value.AllLiveLifetimes.tuple
attribute [docRule "MutBorrow"] Value.AllLiveLifetimes.mutBorrow
attribute [docRule "SharedBorrow"] Value.AllLiveLifetimes.shrBorrow
attribute [docRule "MutLoan"] Value.AllLiveLifetimes.mutLoan
attribute [docRule "SharedLoan"] Value.AllLiveLifetimes.shrLoan
attribute [docRule "ReservedBorrow"] Value.AllLiveLifetimes.resBorrow
attribute [docRule "ReservedLoan"] Value.AllLiveLifetimes.resLoan
attribute [docRule "Box"] Value.AllLiveLifetimes.box
attribute [docRule "Adt"] Value.AllLiveLifetimes.adt
attribute [docRule "Cons"] Value.AllLiveLifetimes.cons
attribute [docRule "Bottom"] Value.AllLiveLifetimes.bot
attribute [docRule "Symbolic"] Value.AllLiveLifetimes.symbolic
attribute [docRule "IfThenElse"] Value.AllLiveLifetimes.ifThenElse
attribute [docRule "FnPtr"] Value.AllLiveLifetimes.fnPtr

end BorrowCheck.BC

end
