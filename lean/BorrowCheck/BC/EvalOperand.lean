/-
  BorrowCheck.BC.EvalOperand — Operand evaluation

  See `doc/BC/10-operand.typ` (§ Operand evaluation rules).
-/
module

public import BorrowCheck.BC.EvalPlace
public import BorrowCheck.BC.Moveable
public import BorrowCheck.BC.Copy
public import BorrowCheck.BC.WellFormed
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

@[rules "Operand evaluation rules", "Op", typst "jevalop" [true, true, true, true, true, true, true]]
inductive EvalOp : DeclCtx → TyVarCtx → LftCtx → Env → Operand → Value → Env → Prop where
  /-- Op-Move -/
  | move : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω op τ Ω' p π},
      op = .move p →
      EnvAccess Γ Ω p .mut τ π →
      τ.isMoveable D Δ →
      EnvWrite Ω π (.bot τ) Ω' →
      EvalOp D Δ Γ Ω op τ Ω'
  /-- Op-Copy (read capability) -/
  | copy : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω op τ τ' Ω' p π},
      op = .copy p →
      EnvAccess Γ Ω p .immut τ π →
      Copy D Δ τ τ' →
      Ω' = Ω →
      EvalOp D Δ Γ Ω op τ' Ω'
  /-- Op-Literal -/
  | lit : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω op τ_lit Ω' lv},
      op = .lit lv →
      τ_lit = lv.toType →
      Ω' = Ω →
      EvalOp D Δ Γ Ω op τ_lit Ω'
  /-- Op-Literal-Value -/
  | literalValue : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω op τ Ω'}
      {lit : Literal.Val},
      op = .lit lit →
      τ = .lit (.val lit) →
      Ω' = Ω →
      EvalOp D Δ Γ Ω op τ Ω'
  /-- Op-Tuple -/
  | tuple : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω op τ Ω'} {ops : List Operand}
      {τs : List Value} {Ωs : List Env},
      op = .tuple ops →
      τ = .tuple τs →
      (henvs : Ωs.length = ops.length + 1) →
      Ωs[0] = Ω →
      Ωs[ops.length] = Ω' →
      (htypes : τs.length = ops.length) →
      (∀ i (hi : i < ops.length),
        EvalOp D Δ Γ
          Ωs[i]
          ops[i]
          τs[i]
          Ωs[i + 1]) →
      EvalOp D Δ Γ Ω op τ Ω'
  /-- Op-Cons -/
  | cons : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω op τ Ω'} {T : String} {n : Nat}
      {τargs : List Value}
      {ops : List Operand} {υs : List Value} {τf : List Value} {Ωs : List Env}
      {T_d : TypeDecl},
      op = .cons T n τargs ops →
      τ = .cons T n τargs υs →
      D.HasTypeDecl T T_d →
      -- `n` is a real constructor index, which the *total* `fieldTypes` lookup
      -- below does not imply on its own
      n < T_d.constructors.length →
      -- the type arguments have the arity declared for `T`, so that the
      -- instantiation `σ` below really substitutes every type binder
      T_d.typeVars.length = τargs.length →
      -- The type arguments record layout only. They are well formed: nothing
      -- else in this rule constrains a type argument that the selected
      -- constructor never mentions, so without this premise the value built
      -- here need not be well formed
      (∀ τ ∈ τargs, Value.WellFormed D Δ τ) →
      (henvs : Ωs.length = ops.length + 1) →
      Ωs[0] = Ω →
      Ωs[ops.length] = Ω' →
      (htypes : υs.length = ops.length) →
      (∀ k (hk : k < ops.length),
        EvalOp D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1]) →
      -- the field types produced by the operands are compatible with the
      -- declared (instantiated) field types of the constructor
      T_d.fieldTypes n T_d.emptyLftArgs τargs = τf →
      (hlenf : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), Compat D τf[k] υs[k]) →
      EvalOp D Δ Γ Ω op τ Ω'

/-! ### DocGen annotations -/
attribute [docRule "Move"] EvalOp.move
attribute [docRule "Copy"] EvalOp.copy
attribute [docRule "Literal"] EvalOp.lit
attribute [docRule "Literal-Value"] EvalOp.literalValue
attribute [docRule "Tuple"] EvalOp.tuple
attribute [docRule "Cons"] EvalOp.cons

end BorrowCheck.BC

end
