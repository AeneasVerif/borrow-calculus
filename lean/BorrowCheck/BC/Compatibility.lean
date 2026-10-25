module

public import BorrowCheck.BC.Declarations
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
inductive Compat : DeclCtx → Value → Value → Prop where
  /-- Compat-Refl -/
  | refl : ∀ {D : DeclCtx} {v₀ τ : Value}, v₀ = τ → Compat D v₀ τ
  /-- Compat-Symm -/
  | symm : ∀ {D : DeclCtx} {τ τ' : Value}, Compat D τ' τ → Compat D τ τ'
  /-- Compat-Trans -/
  | trans : ∀ {D : DeclCtx} {τ τ' τ'' : Value},
      Compat D τ τ'' → Compat D τ'' τ' → Compat D τ τ'
  /-- Compat-Tuple -/
  | tuple : ∀ {D : DeclCtx} {v₀ v₁ : Value} {τs τs' : List Value},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        Compat D τs[i] τs'[i]) →
      Compat D v₀ v₁
  /-- Compat-Literal-Value -/
  | literalValue : ∀ {D : DeclCtx} {v₀ v₁ : Value} {lit : Literal.Val},
      v₀ = .lit (.val lit) →
      v₁ = lit.toType →
      Compat D v₀ v₁
  /-- Compat-MutableBorrow -/
  | mutBorrow : ∀ {D : DeclCtx} {v₀ v₁ : Value} {α β : Option Lifetime}
      {τ₁ τ'₁ τ₂ τ'₂ : Value},
      v₀ = .mutBorrow α τ₁ τ₂ →
      v₁ = .mutBorrow β τ'₁ τ'₂ →
      Compat D τ₁ τ'₁ →
      Compat D τ₂ τ'₂ →
      Compat D v₀ v₁
  /-- Compat-SharedBorrow -/
  | shrBorrow : ∀ {D : DeclCtx} {v₀ v₁ : Value} {α β : Option Lifetime}
      {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      Compat D τ τ' →
      Compat D v₀ v₁
  /-- Compat-Box -/
  | box : ∀ {D : DeclCtx} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      Compat D τ τ' →
      Compat D v₀ v₁
  /-- Compat-MutableLoan: a mutable loan is compatible with its inner type -/
  | mutLoan : ∀ {D : DeclCtx} {v₀ τ' : Value} {α : Option Lifetime} {τ : Value},
      v₀ = .mutLoan α τ →
      Compat D τ τ' →
      Compat D v₀ τ'
  /-- Compat-SharedLoan: a shared loan is compatible with its inner type -/
  | shrLoan : ∀ {D : DeclCtx} {v₀ τ' : Value} {α : Option Lifetime} {τ : Value},
      v₀ = .shrLoan α τ →
      Compat D τ τ' →
      Compat D v₀ τ'
  /-- Compat-ReservedBorrow -/
  | resBorrow : ∀ {D : DeclCtx} {v₀ τ : Value} {α β : Option Lifetime}
      {τ_p τ_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      Compat D (.mutBorrow β τ_f τ_p) τ →
      Compat D v₀ τ
  /-- Compat-ReservedLoan -/
  | resLoan : ∀ {D : DeclCtx} {v₀ τ : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      Compat D τ_p τ_c →
      Compat D τ_c τ_f →
      Compat D τ_c τ →
      Compat D v₀ τ
  /-- Compat-Bot: a bottom value is compatible with any type compatible with its inner type -/
  | bot : ∀ {D : DeclCtx} {v₀ τ' : Value} {τ : Value},
      v₀ = .bot τ →
      Compat D τ τ' →
      Compat D v₀ τ'
  /-- Compat-Adt -/
  | adt : ∀ {D : DeclCtx} {v₀ v₁ : Value} {T : String}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      (hlenα : αs.length = αs'.length) →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      Compat D v₀ v₁
  /-- Compat-Cons-Adt: a constructor application is compatible with the folded ADT -/
  | consAdt : ∀ {D : DeclCtx} {v₀ v₁ : Value} {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .cons T n τs υs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      n < T_d.constructors.length →
      T_d.fieldTypes n αs' τs' (T_d.existsArgs n none) = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), Compat D υs[k] τf[k]) →
      Compat D v₀ v₁
  /-- Compat-FnPtr: function pointers are compared pointwise, after opening each
      binder with arbitrary lifetimes; the opened constraints must be closed. -/
  | fnPtr : ∀ {D : DeclCtx} {v₀ v₁ : Value} {n n' : Nat} {C C' : List LftVarConstraint}
      {τs τs' : List Value} {τ τ' : Value} {γs γs' : List Lifetime},
      v₀ = .fnPtr n C τs τ →
      v₁ = .fnPtr n' C' τs' τ' →
      γs.length = n →
      γs'.length = n' →
      (hlen : τs.length = τs'.length) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some) C) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (γs'.map some) C') →
      (∀ k (hk : k < τs.length),
        Compat D (τs[k].openBody (γs.map some)) (τs'[k].openBody (γs'.map some))) →
      Compat D (τ.openBody (γs.map some)) (τ'.openBody (γs'.map some)) →
      Compat D v₀ v₁
  /-- Compat-Symbolic: symbolic identity does not affect memory layout. -/
  | symbolic : ∀ {D : DeclCtx} {v₀ τ : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit →
      Compat D (.lit τ_lit) τ →
      Compat D v₀ τ
  /-- Compat-IfThenElse: both alternatives must share the target layout. -/
  | ifThenElse : ∀ {D : DeclCtx} {v₀ τ' τ₀ τ₁ : Value} {s : SymbolId},
      v₀ = .ifThenElse s τ₀ τ₁ →
      Compat D τ₀ τ' →
      Compat D τ₁ τ' →
      Compat D v₀ τ'

/-! ### DocGen annotations -/
attribute [docRule "Refl"] Compat.refl
attribute [docRule "Symm"] Compat.symm
attribute [docRule "Trans"] Compat.trans
attribute [docRule "Tuple"] Compat.tuple
attribute [docRule "Literal-Value"] Compat.literalValue
attribute [docRule "MutableBorrow"] Compat.mutBorrow
attribute [docRule "SharedBorrow"] Compat.shrBorrow
attribute [docRule "Box"] Compat.box
attribute [docRule "MutableLoan"] Compat.mutLoan
attribute [docRule "SharedLoan"] Compat.shrLoan
attribute [docRule "ReservedBorrow"] Compat.resBorrow
attribute [docRule "ReservedLoan"] Compat.resLoan
attribute [docRule "Bot"] Compat.bot
attribute [docRule "Adt"] Compat.adt
attribute [docRule "Cons-Adt"] Compat.consAdt
attribute [docRule "FnPtr"] Compat.fnPtr
attribute [docRule "Symbolic"] Compat.symbolic
attribute [docRule "IfThenElse"] Compat.ifThenElse

end BorrowCheck.BC

end
