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

/-- `Γ ⊢ valid(C)`: the lifetimes of the constraints `C` are valid
    (`doc/BC/04-lifetimes.typ`, *Definition (valid lifetimes constraints)*).
    The quantification `∀ (α? ≤ β?) ∈ C` ranges over constraints between
    optional *free* lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention): every
    constraint of `C` must be one (`LftVarConstraint` also allows bound
    lifetimes), whose lifetimes are valid. -/
@[typst "jallvalid" [true, true]]
def LftVarConstraint.AllValid (Γ : LftCtx) (C : List LftVarConstraint) : Prop :=
  ∀ c ∈ C, ∃ α β : Option Lifetime, c = ⟨α, β⟩ ∧ LftValid Γ α ∧ LftValid Γ β

/-- `Γ ⊢ valid(τ) ::= ∀ α? ∈ τ, lft_valid(Γ, α?)`: every optional free lifetime
    occurring in `τ` is valid (empty or live) under `Γ`. Layout annotations are
    ignored and the binders of function pointers are not opened
    (`Ty.allLifetimes`); `α?` ranges over optional *free* lifetimes
    (`doc/BC/01-grammar.typ`, ⚠ Convention), so bound lifetimes are ignored.
    See `doc/BC/04-lifetimes.typ`, *Definition (all lifetimes are valid)*. -/
@[typst "jallvalid" [true, true]]
def Ty.ValidLifetimes (Γ : LftCtx) (τ : Ty) : Prop :=
  τ.allLifetimes (fun α => match α with
    | some (.bound _) => True
    | α => LftValid Γ (LftVar.toFree? α))

/-- `Γ ⊢ live(τ) ::= ∀ α? ∈ τ, Γ ⊢ α?`: every optional free lifetime occurring
    in `τ` is live under `Γ` (in particular, `τ` does not use `∅`); bound
    lifetimes are ignored, as for `Ty.ValidLifetimes`
    (`doc/BC/04-lifetimes.typ`, § Liveness, validity, and types with all-valid
    lifetimes). -/
@[typst "jalllive" [true, true]]
def Ty.LiveLifetimes (Γ : LftCtx) (τ : Ty) : Prop :=
  τ.allLifetimes (fun α => match α with
    | some (.bound _) => True
    | α => LftLiveOpt Γ (LftVar.toFree? α))

/-- `Γ ⊢ valid(τs)`: `Γ ⊢ valid(τ)` lifted pointwise to lists of types
    (`doc/BC/04-lifetimes.typ`). -/
@[typst "jallvalid" [true, true]]
def Tys.ValidLifetimes (Γ : LftCtx) (τs : List Ty) : Prop :=
  ∀ τ ∈ τs, Ty.ValidLifetimes Γ τ

/-- `Γ ⊢ valid(Ω) ::= ∀ (x ↦ τ) ∈ Ω, Γ ⊢ valid(τ)`: every binding type has
    only valid lifetime occurrences. -/
@[typst "jallvalid" [true, true]]
def Env.ValidLifetimes (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ x τ, (x, τ) ∈ Ω.bindings → Ty.ValidLifetimes Γ τ

/-- `Γ ⊢ live(τs)`: `Γ ⊢ live(τ)` lifted pointwise to lists of types. -/
@[typst "jalllive" [true, true]]
def Tys.LiveLifetimes (Γ : LftCtx) (τs : List Ty) : Prop :=
  ∀ τ ∈ τs, Ty.LiveLifetimes Γ τ

/-- `Γ ⊢ live(Ω) ::= ∀ (x ↦ τ) ∈ Ω, Γ ⊢ live(τ)`: `Γ ⊢ live(τ)` lifted to
    environments. -/
@[typst "jalllive" [true, true]]
def Env.LiveLifetimes (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ x τ, (x, τ) ∈ Ω.bindings → Ty.LiveLifetimes Γ τ

end BorrowCheck.BC

end
