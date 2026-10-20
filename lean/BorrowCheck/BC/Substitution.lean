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
  | .new op₀ => .new (op₀.subst σ)
  | .fnPtr f n ℓs τs => .fnPtr f n (ℓs.map (LftVar.rename σ.lft)) (τs.map (Value.subst σ))

/-- Apply `g` to every optional free lifetime occurring in a BC type, including
    the lifetimes of bottom and constructor layout annotations and of the
    constraints of function pointers. Bound lifetimes are left unchanged. -/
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

/-- Two optional lifetimes of types related by `R` on optional free lifetimes: two optional
    free lifetimes related by `R`, or the same bound lifetime. -/
inductive LftVar.Rel (R : Option Lifetime → Option Lifetime → Prop) :
    Option LftVar → Option LftVar → Prop
  | free {α α' : Option LftVar} (x x' : Option Lifetime) :
      α = LftVar.ofOpt x → α' = LftVar.ofOpt x' → R x x' → LftVar.Rel R α α'
  | bound {α α' : Option LftVar} (b : BoundLft) :
      α = some (.bound b) → α' = some (.bound b) → LftVar.Rel R α α'

/-- Two lists of function-pointer constraints related occurrence by occurrence by `R`. -/
def LftVarConstraint.Rel (R : Option Lifetime → Option Lifetime → Prop)
    (C C' : List LftVarConstraint) : Prop :=
  ∃ hlen : C.length = C'.length, ∀ i (hi : i < C.length),
    LftVar.Rel R C[i].shorter (C'[i]'(hlen ▸ hi)).shorter ∧
      LftVar.Rel R C[i].longer (C'[i]'(hlen ▸ hi)).longer

/-- `τ` and `τ'` have the same structure, and any two corresponding occurrences of optional
    free lifetimes (layout annotations and constraints of function pointers included) are
    related by `R`, independently at each occurrence; bound lifetimes are equal. -/
inductive Value.LftRel (R : Option Lifetime → Option Lifetime → Prop) : Value → Value → Prop
  | lit {τ τ' : Value} (l : Literal.Ty) : τ = .lit l → τ' = .lit l → Value.LftRel R τ τ'
  | var {τ τ' : Value} (a : String) : τ = .var a → τ' = .var a → Value.LftRel R τ τ'
  | tuple {τ τ' : Value} {τs τs' : List Value} :
      τ = .tuple τs → τ' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), Value.LftRel R τs[i] (τs'[i]'(hlen ▸ hi))) →
      Value.LftRel R τ τ'
  | mutBorrow {τ τ' : Value} {α α' : Option LftVar} {τ_p τ_c τ'_p τ'_c : Value} :
      τ = .mutBorrow α τ_p τ_c → τ' = .mutBorrow α' τ'_p τ'_c →
      LftVar.Rel R α α' → Value.LftRel R τ_p τ'_p → Value.LftRel R τ_c τ'_c →
      Value.LftRel R τ τ'
  | shrBorrow {τ τ' : Value} {α α' : Option LftVar} {τ₀ τ'₀ : Value} :
      τ = .shrBorrow α τ₀ → τ' = .shrBorrow α' τ'₀ →
      LftVar.Rel R α α' → Value.LftRel R τ₀ τ'₀ → Value.LftRel R τ τ'
  | mutLoan {τ τ' : Value} {α α' : Option LftVar} {τ₀ τ'₀ : Value} :
      τ = .mutLoan α τ₀ → τ' = .mutLoan α' τ'₀ →
      LftVar.Rel R α α' → Value.LftRel R τ₀ τ'₀ → Value.LftRel R τ τ'
  | shrLoan {τ τ' : Value} {α α' : Option LftVar} {τ₀ τ'₀ : Value} :
      τ = .shrLoan α τ₀ → τ' = .shrLoan α' τ'₀ →
      LftVar.Rel R α α' → Value.LftRel R τ₀ τ'₀ → Value.LftRel R τ τ'
  | resBorrow {τ τ' : Value} {α α' β β' : Option LftVar} {τ_p τ_f τ'_p τ'_f : Value} :
      τ = .resBorrow α τ_p β τ_f → τ' = .resBorrow α' τ'_p β' τ'_f →
      LftVar.Rel R α α' → Value.LftRel R τ_p τ'_p → LftVar.Rel R β β' →
      Value.LftRel R τ_f τ'_f → Value.LftRel R τ τ'
  | resLoan {τ τ' : Value} {α α' β β' : Option LftVar} {τ_p τ_c τ_f τ'_p τ'_c τ'_f : Value} :
      τ = .resLoan α τ_p τ_c β τ_f → τ' = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftVar.Rel R α α' → Value.LftRel R τ_p τ'_p → Value.LftRel R τ_c τ'_c →
      LftVar.Rel R β β' → Value.LftRel R τ_f τ'_f → Value.LftRel R τ τ'
  | box {τ τ' τ₀ τ'₀ : Value} :
      τ = .box τ₀ → τ' = .box τ'₀ → Value.LftRel R τ₀ τ'₀ → Value.LftRel R τ τ'
  | adt {τ τ' : Value} {T : String} {αs αs' : List (Option LftVar)} {τs τs' : List Value} :
      τ = .adt T αs τs → τ' = .adt T αs' τs' →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length), LftVar.Rel R αs[i] (αs'[i]'(hlenα ▸ hi))) →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), Value.LftRel R τs[i] (τs'[i]'(hlen ▸ hi))) →
      Value.LftRel R τ τ'
  | cons {τ τ' : Value} {T : String} {n : Nat} {τs τs' υs υs' : List Value} :
      τ = .cons T n τs υs → τ' = .cons T n τs' υs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), Value.LftRel R τs[i] (τs'[i]'(hlen ▸ hi))) →
      (hlenυ : υs.length = υs'.length) →
      (∀ i (hi : i < υs.length), Value.LftRel R υs[i] (υs'[i]'(hlenυ ▸ hi))) →
      Value.LftRel R τ τ'
  | bot {τ τ' τ₀ τ'₀ : Value} :
      τ = .bot τ₀ → τ' = .bot τ'₀ → Value.LftRel R τ₀ τ'₀ → Value.LftRel R τ τ'
  | fnPtr {τ τ' : Value} {n : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value}
      {τ_o τ'_o : Value} :
      τ = .fnPtr n C τs τ_o → τ' = .fnPtr n C' τs' τ'_o →
      LftVarConstraint.Rel R C C' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), Value.LftRel R τs[i] (τs'[i]'(hlen ▸ hi))) →
      Value.LftRel R τ_o τ'_o → Value.LftRel R τ τ'
  | symbolic {τ τ' : Value} (s : SymbolId) (l : Literal.Ty) :
      τ = .symbolic s l → τ' = .symbolic s l → Value.LftRel R τ τ'
  | ifThenElse {τ τ' : Value} {s : SymbolId} {τ₀ τ₁ τ'₀ τ'₁ : Value} :
      τ = .ifThenElse s τ₀ τ₁ → τ' = .ifThenElse s τ'₀ τ'₁ →
      Value.LftRel R τ₀ τ'₀ → Value.LftRel R τ₁ τ'₁ → Value.LftRel R τ τ'

/-- `{∅ ↦ γ}(α?)`: replace the empty lifetime by `γ`. -/
@[typst "lsubstempty" [true, true] false]
def Lifetime.substEmpty (γ : Lifetime) (α : Option Lifetime) : Lifetime :=
  α.getD γ

/-- `{∅ ↦ γ}(τ)`: replace every empty lifetime occurring in `τ` by `γ`
    (including in the constraints of function-pointer types). The LLBCα rules
    `Eval-CallPtr-Body-Return` and `Eval-CallPtr-Body-Stop`
    (`doc/Proofs/llbca.typ`) instead collapse the type arguments of a function
    pointer (`LLBCA.Value.collapse`), which leaves the layout annotations
    untouched. -/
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
