/-
  BorrowCheck.BC.Substitution — Renaming substitutions on BC syntax

  See `doc/Proofs/llbca.typ` (§ Statement evaluation), which uses `σ(τ)` and
  `σ(f_d.body)` in `Eval-Call-Body-Return` and `Eval-Call-Body-Stop`: entering a
  function body instantiates the binders of its signature *and* renames the
  lifetimes the signature does not bind, so that they do not collide with the
  lifetimes already in use at the call site.

  Unlike `Value.substFunDecl`, which is driven by a declaration and maps every
  unbound lifetime to `∅`, a `Subst` is a total renaming: it is defined on every
  lifetime, which is what lets `Eval-Call-*` rename the *inner* lifetimes of the
  callee's body.
-/
module

public import BorrowCheck.BC.Declarations
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- A substitution `σ`: a total renaming of lifetimes together with an
    instantiation of type variables. -/
structure Subst where
  /-- `σ(α)`: the lifetime `α` is renamed to `σ(α)`. -/
  lft : Lifetime → Lifetime
  /-- `σ(a)`: the type variable `a` is instantiated by `σ(a)`. -/
  ty : String → Value

/-- Substitute supplied signature arguments, leaving unbound names unchanged.
    Evaluation rules check both argument counts before using this substitution. -/
@[typst "signatureSubst" [true, true, true, true] false]
def Subst.ofParams (lifetimes : List Lifetime) (typeVars : List String)
    (αs : List Lifetime) (τs : List Value) : Subst where
  lft α :=
    match lifetimes.findIdx? (fun β => decide (β = α)) with
    | some i => (αs[i]?).getD α
    | none => α
  ty a :=
    match typeVars.findIdx? (fun b => b == a) with
    | some j => (τs[j]?).getD (.var a)
    | none => .var a

/-- `σ(α)`: the renaming of a lifetime. A wrapper around the projection, so that
    document generation renders the application rather than the field. -/
@[typst "tsubst" [true, true] false]
def Subst.applyLft (σ : Subst) (α : Lifetime) : Lifetime := σ.lft α

/-- `σ(a)`: the instantiation of a type variable; see `Subst.applyLft`. -/
@[typst "tsubst" [true, true] false]
def Subst.applyTy (σ : Subst) (a : String) : Value := σ.ty a

/-- The substitution `σ` seen from under a function-pointer binder: the bound
    lifetimes of the types it substitutes are shifted. -/
def Subst.shift (σ : Subst) : Subst where
  lft := σ.lft
  ty a := (σ.ty a).shiftLft 0

/-- `σ(τ)`: apply `σ` inside a BC type. Only free lifetimes and type variables are
    replaced, and the substitution avoids captures: under a function-pointer
    binder, the bound lifetimes of the substituted types are shifted (the
    reference only substitutes closed types, for which shifting is the
    identity). -/
@[typst "tsubst" [true, true] false]
def Value.subst : Subst → Value → Value
  | _, .lit l => .lit l
  | σ, .var a => σ.ty a
  | σ, .tuple τs => .tuple (τs.map (Value.subst σ))
  | σ, .mutBorrow α τ_p τ_c =>
      .mutBorrow (α.map (LftVar.rename σ.lft)) (τ_p.subst σ) (τ_c.subst σ)
  | σ, .shrBorrow α τ => .shrBorrow (α.map (LftVar.rename σ.lft)) (τ.subst σ)
  | σ, .mutLoan α τ => .mutLoan (α.map (LftVar.rename σ.lft)) (τ.subst σ)
  | σ, .shrLoan α τ => .shrLoan (α.map (LftVar.rename σ.lft)) (τ.subst σ)
  | σ, .resBorrow α τ_p β τ_f =>
      .resBorrow (α.map (LftVar.rename σ.lft)) (τ_p.subst σ)
        (β.map (LftVar.rename σ.lft)) (τ_f.subst σ)
  | σ, .resLoan α τ_p τ_c β τ_f =>
      .resLoan (α.map (LftVar.rename σ.lft)) (τ_p.subst σ) (τ_c.subst σ)
        (β.map (LftVar.rename σ.lft)) (τ_f.subst σ)
  | σ, .box τ => .box (τ.subst σ)
  | σ, .adt T αs τs =>
      .adt T (αs.map (fun α => α.map (LftVar.rename σ.lft))) (τs.map (Value.subst σ))
  | σ, .cons T n τs υs =>
      .cons T n (τs.map (Value.subst σ))
        (υs.map (Value.subst σ))
  | σ, .bot τ => .bot (τ.subst σ)
  | σ, .fnPtr n C τs τ =>
      .fnPtr n
        (C.map (fun c => ⟨c.shorter.map (LftVar.rename σ.lft),
          c.longer.map (LftVar.rename σ.lft)⟩))
        (τs.map (Value.subst σ.shift)) (τ.subst σ.shift)
  | _, .symbolic s τ => .symbolic s τ
  | σ, .ifThenElse s τ₀ τ₁ => .ifThenElse s (τ₀.subst σ) (τ₁.subst σ)

/-- `σ(op)`: apply `σ` inside an operand. Places carry neither lifetimes nor
    types, so they are left untouched. -/
@[typst "tsubst" [true, true] false]
def Operand.subst (σ : Subst) : Operand → Operand
  | .move p => .move p
  | .copy p => .copy p
  | .lit lv => .lit lv
  | .tuple ops => .tuple (ops.map (Operand.subst σ))
  | .cons T n αs τs ops =>
      .cons T n (αs.map σ.lft) (τs.map (Value.subst σ))
        (ops.map (Operand.subst σ))

/-- `σ(rv)`: apply `σ` inside an rvalue. -/
@[typst "tsubst" [true, true] false]
def Rvalue.subst (σ : Subst) : Rvalue → Rvalue
  | .op op₀ => .op (op₀.subst σ)
  | .mutBorrow p => .mutBorrow p
  | .shrBorrow p => .shrBorrow p
  | .resBorrow p => .resBorrow p
  | .binOp b op₀ op₁ => .binOp b (op₀.subst σ) (op₁.subst σ)
  | .unOp u op₀ => .unOp u (op₀.subst σ)
  | .cast op₀ τ_int => .cast (op₀.subst σ) τ_int
  | .new op₀ => .new (op₀.subst σ)
  | .fnPtr f n ℓs τs => .fnPtr f n (ℓs.map (LftVar.rename σ.lft)) (τs.map (Value.subst σ))

/-- Apply `g` to every optional free lifetime occurring in a BC type, including
    the lifetimes of bottom and constructor layout annotations and of the
    constraints of function pointers. Bound lifetimes are left unchanged.
    Rendered as the application `g(τ)` of the substitution `g` (e.g.
    `Value.replaceDead`). -/
@[typst "tsubst" [true, true] false]
def Value.mapOptLifetimes (g : Option Lifetime → Option Lifetime) : Value → Value
  | .lit l => .lit l
  | .var a => .var a
  | .tuple τs => .tuple (τs.map (Value.mapOptLifetimes g))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (LftVar.mapFree g α) (τ_p.mapOptLifetimes g) (τ_c.mapOptLifetimes g)
  | .shrBorrow α τ => .shrBorrow (LftVar.mapFree g α) (τ.mapOptLifetimes g)
  | .mutLoan α τ => .mutLoan (LftVar.mapFree g α) (τ.mapOptLifetimes g)
  | .shrLoan α τ => .shrLoan (LftVar.mapFree g α) (τ.mapOptLifetimes g)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (LftVar.mapFree g α) (τ_p.mapOptLifetimes g) (LftVar.mapFree g β) (τ_f.mapOptLifetimes g)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (LftVar.mapFree g α) (τ_p.mapOptLifetimes g) (τ_c.mapOptLifetimes g)
        (LftVar.mapFree g β) (τ_f.mapOptLifetimes g)
  | .box τ => .box (τ.mapOptLifetimes g)
  | .adt T αs τs => .adt T (αs.map (LftVar.mapFree g)) (τs.map (Value.mapOptLifetimes g))
  | .cons T n τs υs =>
      .cons T n (τs.map (Value.mapOptLifetimes g)) (υs.map (Value.mapOptLifetimes g))
  | .bot τ => .bot (τ.mapOptLifetimes g)
  | .fnPtr n C τs τ =>
      .fnPtr n (LftVarConstraint.mapFree g C)
        (τs.map (Value.mapOptLifetimes g)) (τ.mapOptLifetimes g)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ =>
      .ifThenElse s (τ₀.mapOptLifetimes g) (τ₁.mapOptLifetimes g)

open Classical in
/-- `replace_dead(Γ, γ, α?)` on optional lifetimes: replaces by `γ` the empty
    lifetime and every free lifetime that is dead in `Γ`
    (`doc/BC/04-lifetimes.typ`, § Bound lifetimes, *Replacing the dead
    lifetimes*): `replace_dead(Γ, γ, α?) ::= if Γ ⊢ dead(α?) then γ else α?`.
    It is applied to types by `Value.replaceDead`. -/
noncomputable def LftCtx.substDead (Γ : LftCtx) (γ : Lifetime) :
    Option Lifetime → Option Lifetime :=
  fun α => if LftDead Γ α then some γ else α

/-- `replace_dead(Γ, γ, τ)`: replaces by `γ` the empty lifetime and every free
    lifetime of `τ` that is dead in `Γ`, including in the lifetime constraints of
    function pointers; the bound lifetimes are left unchanged
    (`doc/BC/04-lifetimes.typ`, § Bound lifetimes, *Replacing the dead
    lifetimes*). It applies `LftCtx.substDead` to the lifetimes of `τ`
    homomorphically (`Value.mapOptLifetimes`). -/
@[reducible, typst "preplacedead" [true, true, true] false]
noncomputable def Value.replaceDead (Γ : LftCtx) (γ : Lifetime) (τ : Value) : Value :=
  τ.mapOptLifetimes (Γ.substDead γ)

/-- Like `Value.mapOptLifetimes` (in particular, the bound lifetimes are left
    unchanged), but leaves the layout annotations untouched:
    the type carried by a bottom and the type arguments of a constructor
    application (the parts ignored by `Value.AllValidLifetimes`). -/
def Value.mapOptLifetimesNoLayout (g : Option Lifetime → Option Lifetime) : Value → Value
  | .lit l => .lit l
  | .var a => .var a
  | .tuple τs => .tuple (τs.map (Value.mapOptLifetimesNoLayout g))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (LftVar.mapFree g α) (τ_p.mapOptLifetimesNoLayout g) (τ_c.mapOptLifetimesNoLayout g)
  | .shrBorrow α τ => .shrBorrow (LftVar.mapFree g α) (τ.mapOptLifetimesNoLayout g)
  | .mutLoan α τ => .mutLoan (LftVar.mapFree g α) (τ.mapOptLifetimesNoLayout g)
  | .shrLoan α τ => .shrLoan (LftVar.mapFree g α) (τ.mapOptLifetimesNoLayout g)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (LftVar.mapFree g α) (τ_p.mapOptLifetimesNoLayout g) (LftVar.mapFree g β)
          (τ_f.mapOptLifetimesNoLayout g)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (LftVar.mapFree g α) (τ_p.mapOptLifetimesNoLayout g) (τ_c.mapOptLifetimesNoLayout g)
        (LftVar.mapFree g β) (τ_f.mapOptLifetimesNoLayout g)
  | .box τ => .box (τ.mapOptLifetimesNoLayout g)
  | .adt T αs τs => .adt T (αs.map (LftVar.mapFree g)) (τs.map (Value.mapOptLifetimesNoLayout g))
  | .cons T n τs υs => .cons T n τs (υs.map (Value.mapOptLifetimesNoLayout g))
  | .bot τ => .bot τ
  | .fnPtr n C τs τ =>
      .fnPtr n (LftVarConstraint.mapFree g C)
        (τs.map (Value.mapOptLifetimesNoLayout g)) (τ.mapOptLifetimesNoLayout g)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ =>
      .ifThenElse s (τ₀.mapOptLifetimesNoLayout g) (τ₁.mapOptLifetimesNoLayout g)

/-- `{∅ ↦ γ}(α?)`: replace the empty lifetime by `γ`. -/
@[typst "lsubstempty" [true, true] false]
def Lifetime.substEmpty (γ : Lifetime) (α : Option Lifetime) : Lifetime :=
  α.getD γ

/-- `{∅ ↦ γ}(τ)`: replace every empty lifetime occurring in `τ` by `γ`
    (including in the constraints of function-pointer types). The LLBCα rules
    `Eval-CallPtr-Body-Return` and `Eval-CallPtr-Body-Stop`
    (`doc/Proofs/llbca.typ`) instantiate the type arguments of a function
    pointer with `replace_dead` (`Value.replaceDead`), which also replaces the
    dead lifetimes. -/
@[typst "tsubstempty" [true, true] false]
def Value.substEmpty (γ : Lifetime) (τ : Value) : Value :=
  τ.mapOptLifetimes (fun α => some (Lifetime.substEmpty γ α))

/-- `τ` with every lifetime erased (replaced by `∅`): two types are equal
    *up to lifetimes* when their erasures are equal. -/
@[typst "terase" [true] false]
def Value.eraseLifetimes (τ : Value) : Value :=
  τ.mapOptLifetimes (fun _ => none)

mutual

/-- `σ(s)`: apply `σ` inside a statement. -/
@[typst "tsubst" [true, true] false]
def Statement.subst (σ : Subst) : Statement → Statement
  | .assign p rv => .assign p (rv.subst σ)
  | .abort => .abort
  | .free p => .free p
  | .call p f αs τs ops =>
      .call p f (αs.map σ.lft) (τs.map (Value.subst σ))
        (ops.map (Operand.subst σ))
  | .callPtr p op αs ops =>
      .callPtr p (op.subst σ) (αs.map σ.lft) (ops.map (Operand.subst σ))
  | .return => .return
  | .break n => .break n
  | .continue n => .continue n
  | .nop => .nop
  | .switch p branches fallback =>
      .switch p (Statement.substLitBranches σ branches)
        (Statement.substFallback σ fallback)
  | .match p branches =>
      .match p (Statement.substCtorBranches σ branches)
  | .loop b => .loop (Block.subst σ b)

/-- `σ(b⃗)`: apply `σ` inside the branches of a `switch`. -/
def Statement.substLitBranches (σ : Subst) :
    PartialMap Literal.Val (List Statement) → PartialMap Literal.Val (List Statement)
  | ⟨dom, get⟩ => ⟨dom, fun lv h => Block.subst σ (get lv h)⟩

/-- `σ(b⃗)`: apply `σ` inside the branches of a `match`. -/
def Statement.substCtorBranches (σ : Subst) :
    PartialMap Nat (List Statement) → PartialMap Nat (List Statement)
  | ⟨dom, get⟩ => ⟨dom, fun n h => Block.subst σ (get n h)⟩

/-- `σ(b?)`: apply `σ` inside an optional fallback block. -/
def Statement.substFallback (σ : Subst) :
    Option (List Statement) → Option (List Statement)
  | none => none
  | some b => some (Block.subst σ b)

/-- `σ(block)`: apply `σ` inside a block. -/
@[typst "tsubst" [true, true] false]
def Block.subst (σ : Subst) : List Statement → List Statement
  | [] => []
  | s :: b => Statement.subst σ s :: Block.subst σ b

end

end BorrowCheck.BC

end
