module

public import BorrowCheck.BC.Substitution
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- Compatibility: checks that two types have the same memory layout, ignoring
    lifetimes. This is an equivalence relation (`Compat-Refl`, `Compat-Symm`,
    `Compat-Trans`). Its lifetime metavariables are optional *free* lifetimes
    (`doc/BC/01-grammar.typ`, ⚠ Convention).

    The ADT-shaped rules mirror the corresponding subtyping rules: `Compat-Adt`
    requires matching argument-list lengths and compares them pointwise, and
    `Compat-Cons-Adt` compares a constructor's fields against the field types the
    declaration prescribes at the *target's* arguments. A `Compat-Cons` rule is
    not needed: a constructor-to-constructor comparison is recovered from
    `Compat-Cons-Adt` on each side plus `Compat-Trans` and `Compat-Symm`. -/
@[rules "Compatibility rules", "Compat", typst "jcompat" [true, true, true]]
inductive Compat (D : DeclCtx) : Ty → Ty → Prop where
  /-- Compat-Refl -/
  | refl : ∀ {τ : Ty}, Compat D τ τ
  /-- Compat-Symm -/
  | symm : ∀ {τ τ' : Ty}, Compat D τ' τ → Compat D τ τ'
  /-- Compat-Trans -/
  | trans : ∀ {τ τ' τ'' : Ty},
      Compat D τ τ'' → Compat D τ'' τ' → Compat D τ τ'
  /-- Compat-Tuple -/
  | tuple : ∀ {v₀ v₁ : Ty} {τs τs' : List Ty},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        Compat D τs[i] τs'[i]) →
      Compat D v₀ v₁
  /-- Compat-Literal-Value -/
  | literalValue : ∀ {v₀ v₁ : Ty} {lit : Literal.Val},
      v₀ = .lit (.val lit) →
      v₁ = lit.toType →
      Compat D v₀ v₁
  /-- Compat-MutableBorrow -/
  | mutBorrow : ∀ {v₀ v₁ : Ty} {α β : Option Lifetime}
      {τ₁ τ'₁ τ₂ τ'₂ : Ty},
      v₀ = .mutBorrow α τ₁ τ₂ →
      v₁ = .mutBorrow β τ'₁ τ'₂ →
      Compat D τ₁ τ'₁ →
      Compat D τ₂ τ'₂ →
      Compat D v₀ v₁
  /-- Compat-SharedBorrow -/
  | shrBorrow : ∀ {v₀ v₁ : Ty} {α β : Option Lifetime}
      {τ τ' : Ty},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      Compat D τ τ' →
      Compat D v₀ v₁
  /-- Compat-ReservedBorrow -/
  | resBorrow : ∀ {v₀ τ : Ty} {α β : Option Lifetime}
      {τ_p τ_f : Ty},
      v₀ = .resBorrow α τ_p β τ_f →
      Compat D (.mutBorrow β τ_f τ_p) τ →
      Compat D v₀ τ
  /-- Compat-Box -/
  | box : ∀ {v₀ v₁ τ τ' : Ty},
      v₀ = .box τ →
      v₁ = .box τ' →
      Compat D τ τ' →
      Compat D v₀ v₁
  /-- Compat-MutableLoan: a mutable loan is compatible with its inner type -/
  | mutLoan : ∀ {v₀ τ' : Ty} {α : Option Lifetime} {τ : Ty},
      v₀ = .mutLoan α τ →
      Compat D τ τ' →
      Compat D v₀ τ'
  /-- Compat-SharedLoan: a shared loan is compatible with its inner type -/
  | shrLoan : ∀ {v₀ τ' : Ty} {α : Option Lifetime} {τ : Ty},
      v₀ = .shrLoan α τ →
      Compat D τ τ' →
      Compat D v₀ τ'
  /-- Compat-ReservedLoan -/
  | resLoan : ∀ {v₀ τ : Ty} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Ty},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      Compat D τ_p τ_c →
      Compat D τ_c τ_f →
      Compat D τ_c τ →
      Compat D v₀ τ
  /-- Compat-Bot: a bottom value is compatible with any type compatible with its inner type -/
  | bot : ∀ {v₀ τ' : Ty} {τ : Ty},
      v₀ = .bot τ →
      Compat D τ τ' →
      Compat D v₀ τ'
  /-- Compat-Adt -/
  | adt : ∀ {v₀ v₁ : Ty} {T : String}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Ty},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      (hlenα : αs.length = αs'.length) →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      Compat D v₀ v₁
  /-- Compat-Cons-Adt: a constructor application is compatible with the folded ADT -/
  | consAdt : ∀ {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs : List Ty} {σ : Subst},
      v₀ = .cons T n τs υs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      τs'.length = T_d.typeVars.length →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      n < T_d.constructors.length →
      σ = T_d.substParams αs' τs' →
      (hlenυ : υs.length = (T_d.ctor n).fields.length) →
      (∀ k (hk : k < υs.length), Compat D υs[k] (Ty.subst σ (T_d.ctor n).fields[k])) →
      Compat D v₀ v₁
  /-- Compat-FnPtr: function pointers are compared pointwise, after opening each
      binder with arbitrary lifetimes; the opened constraints must be closed. -/
  | fnPtr : ∀ {v₀ v₁ : Ty} {n n' : Nat} {C C' : List LftVarConstraint}
      {τs τs' : List Ty} {τ τ' : Ty} {γs γs' : List Lifetime},
      v₀ = .fnPtr n C τs τ →
      v₁ = .fnPtr n' C' τs' τ' →
      γs.length = n →
      γs'.length = n' →
      (hlen : τs.length = τs'.length) →
      LftVarConstraint.Closed (LftVarConstraint.open (γs.map some) 0 C) →
      LftVarConstraint.Closed (LftVarConstraint.open (γs'.map some) 0 C') →
      (∀ k (hk : k < τs.length),
        Compat D (τs[k].open (γs.map some)) (τs'[k].open (γs'.map some))) →
      Compat D (τ.open (γs.map some)) (τ'.open (γs'.map some)) →
      Compat D v₀ v₁
  /-- Compat-Symbolic: symbolic identity does not affect memory layout. -/
  | symbolic : ∀ {v₀ τ : Ty} {s : SymbolicId} {τ_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit →
      Compat D (.lit τ_lit) τ →
      Compat D v₀ τ
  /-- Compat-IfThenElse: both alternatives must share the target layout. -/
  | ifThenElse : ∀ {v₀ τ' τ₀ τ₁ : Ty} {s : SymbolicId},
      v₀ = .ifThenElse s τ₀ τ₁ →
      Compat D τ₀ τ' →
      Compat D τ₁ τ' →
      Compat D v₀ τ'
  /-- Compat-Variants-Adt: a set of variants is compatible with the folded ADT.
      The bound `hk'` is Lean-only: it follows from the previous premise. -/
  | variantsAdt : ∀ {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl}
      {αs' : List (Option Lifetime)} {τs τs' : List Ty} {V : List (Option (List Ty))}
      {σ : Subst},
      v₀ = .variants T τs V →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      τs'.length = T_d.typeVars.length →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      V.length = T_d.constructors.length →
      (∃ n, Variants.lookup V n ≠ none) →
      σ = T_d.substParams αs' τs' →
      (∀ n υs, Variants.lookup V n = some υs → υs.length = (T_d.ctor n).fields.length) →
      (∀ n υs, Variants.lookup V n = some υs →
        ∀ k (hk : k < υs.length) (hk' : k < (T_d.ctor n).fields.length),
          Compat D υs[k] (Ty.subst σ (T_d.ctor n).fields[k])) →
      Compat D v₀ v₁

/-! ### DocGen annotations -/
attribute [docRule "Refl"] Compat.refl
attribute [docRule "Symm"] Compat.symm
attribute [docRule "Trans"] Compat.trans
attribute [docRule "Tuple"] Compat.tuple
attribute [docRule "Literal-Value"] Compat.literalValue
attribute [docRule "MutableBorrow"] Compat.mutBorrow
attribute [docRule "SharedBorrow"] Compat.shrBorrow
attribute [docRule "ReservedBorrow"] Compat.resBorrow
attribute [docRule "Box"] Compat.box
attribute [docRule "MutableLoan"] Compat.mutLoan
attribute [docRule "SharedLoan"] Compat.shrLoan
attribute [docRule "ReservedLoan"] Compat.resLoan
attribute [docRule "Bot"] Compat.bot
attribute [docRule "Adt"] Compat.adt
attribute [docRule "Cons-Adt"] Compat.consAdt
attribute [docRule "FnPtr"] Compat.fnPtr
attribute [docRule "Symbolic"] Compat.symbolic
attribute [docRule "IfThenElse"] Compat.ifThenElse
attribute [docRule "Variants-Adt"] Compat.variantsAdt

end BorrowCheck.BC

end
