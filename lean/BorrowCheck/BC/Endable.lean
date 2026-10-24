/-
  BorrowCheck.BC.Endable — the endability predicate on BC types

  See `doc/BC/12-reorganization.typ` for the canonical definition.

  This lives in its own module, rather than in `Reorganization.lean`, so that
  it can be imported without the reorganization judgements.
-/
module

public import BorrowCheck.BC.Subtyping

@[expose] public section

namespace BorrowCheck.BC

/-- `adt_lft_pending(Γ, α?⃗)`: at least one direct lifetime argument of an ADT
    is dead in `Γ`, including the empty lifetime. Regular endability then
    requires whole-ADT forgettability; otherwise it checks endability of the
    forget-selected type arguments.

    The bound `i < α?⃗.length` is load-bearing: an out-of-range lookup defaults
    to `∅`, so an unbounded existential would be satisfied by every ADT. The
    arguments are optional free lifetimes (`doc/BC/01-grammar.typ`,
    ⚠ Convention). -/
@[typst "padtlftpending" [true, true] false]
def AdtLftPending (Γ : LftCtx)
    (αs : List (Option Lifetime)) : Prop :=
  ∃ i, ∃ _ : i < αs.length, LftDead Γ αs[i]

noncomputable instance (Γ : LftCtx) (αs : List (Option Lifetime)) :
    Decidable (AdtLftPending Γ αs) := Classical.propDecidable _

/-- `endable(𝒟, Δ, Γ, τ)`: recursive endability of a BC type in the supplied
    target context (`doc/BC/12-reorganization.typ`, *Definition (endable)*).
    To end a seed set `Alpha`, callers supply `Γ.killSet Alpha`.
    Mutable-borrow current types are always traversed; their give-back
    obligations are checked when the borrow is dead. An ADT with a dead direct
    lifetime argument must be forgettable outside an indirection; otherwise
    its forget-selected type arguments must be endable.

    The reference defines `endable` by equations; it is mechanized as an
    inductive predicate with one constructor per equation, the conditional of
    the ADT equation giving two constructors (`¬ adt_lft_pending(Γ, α?⃗)` for
    its `else` branch), so that its lifetime metavariables range over optional
    *free* lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention). -/
@[rules "Endable types", "Endable", typst "pendable" [true, true, true, true] false]
inductive Value.Endable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Value → Prop where
  | lit : ∀ {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      Endable D Δ Γ v
  | var : ∀ {v : Value} {a : String},
      v = .var a →
      Endable D Δ Γ v
  | tuple : ∀ {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), Endable D Δ Γ τs[i]) →
      Endable D Δ Γ v
  /-- The recursion into `τ_c` is *unconditional*: skipping it for a borrow
      that is being ended would let an obligation nested inside the current type
      escape the check, which is what breaks preservation of forgettability and
      subtyping under lifetime ending. -/
  | mutBorrow : ∀ {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      (LftDead Γ α → Subtype D Δ Γ ∅ τ_c τ_p) →
      Endable D Δ Γ τ_c →
      Endable D Δ Γ v
  | shrBorrow : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      Endable D Δ Γ v
  | mutLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      Endable D Δ Γ τ →
      Endable D Δ Γ v
  | shrLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      Endable D Δ Γ τ →
      Endable D Δ Γ v
  | resBorrow : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      Endable D Δ Γ τ_p →
      (LftDead Γ β → Subtype D Δ Γ ∅ τ_p τ_f) →
      Endable D Δ Γ v
  | resLoan : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      Endable D Δ Γ τ_c →
      Endable D Δ Γ τ_f →
      (LftDead Γ α → Subtype D Δ Γ ∅
        (.mutBorrow α τ_p τ_c) (.bot (.mutBorrow α τ_p τ_c))) →
      Endable D Δ Γ v
  | box : ∀ {v τ : Value},
      v = .box τ →
      Endable D Δ Γ τ →
      Endable D Δ Γ v
  | bot : ∀ {v τ : Value},
      v = .bot τ →
      Endable D Δ Γ v
  | fnPtr : ∀ {v : Value} {n : Nat} {C : List LftVarConstraint} {τs : List Value}
      {τ : Value},
      v = .fnPtr n C τs τ →
      Endable D Δ Γ v
  /-- The `then` branch of the ADT equation: an ADT with a dead lifetime
      argument must be forgettable outside an indirection. -/
  | adtPending : ∀ {v : Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      AdtLftPending Γ αs →
      Forgettable D Δ Γ ∅ false (.adt T (αs.map LftVar.ofOpt) τs) →
      Endable D Δ Γ v
  /-- The `else` branch of the ADT equation: the forget-selected type arguments
      must be endable. -/
  | adt : ∀ {v : Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      ¬ AdtLftPending Γ αs →
      (∀ j (hj : j < τs.length), T_d.forget[j]? = some true → Endable D Δ Γ τs[j]) →
      Endable D Δ Γ v
  | cons : ∀ {v : Value} {T : String} {n : Nat} {τs υs : List Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), Endable D Δ Γ υs[k]) →
      Endable D Δ Γ v
  | symbolic : ∀ {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      Endable D Δ Γ v
  | ifThenElse : ∀ {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      Endable D Δ Γ τ₀ →
      Endable D Δ Γ τ₁ →
      Endable D Δ Γ v

abbrev Values.Endable
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (τs : List Value) : Prop :=
  ∀ τ ∈ τs, τ.Endable D Δ Γ

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Value.Endable.lit
attribute [docRule "Var"] Value.Endable.var
attribute [docRule "Tuple"] Value.Endable.tuple
attribute [docRule "MutBorrow"] Value.Endable.mutBorrow
attribute [docRule "SharedBorrow"] Value.Endable.shrBorrow
attribute [docRule "MutLoan"] Value.Endable.mutLoan
attribute [docRule "SharedLoan"] Value.Endable.shrLoan
attribute [docRule "ReservedBorrow"] Value.Endable.resBorrow
attribute [docRule "ReservedLoan"] Value.Endable.resLoan
attribute [docRule "Box"] Value.Endable.box
attribute [docRule "Bottom"] Value.Endable.bot
attribute [docRule "FnPtr"] Value.Endable.fnPtr
attribute [docRule "Adt-Pending"] Value.Endable.adtPending
attribute [docRule "Adt"] Value.Endable.adt
attribute [docRule "Cons"] Value.Endable.cons
attribute [docRule "Symbolic"] Value.Endable.symbolic
attribute [docRule "IfThenElse"] Value.Endable.ifThenElse

end BorrowCheck.BC

end
