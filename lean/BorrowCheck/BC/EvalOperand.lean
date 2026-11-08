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

/-- Operand evaluation: `𝒟, Δ, Γ, Ω ⊢ op ⇓ τ, Ω'` — in the environment `Ω`, the
    operand `op` evaluates to the type `τ` and produces the environment `Ω'`. -/
@[rules "Operand evaluation rules", "Op", typst "jevalop" [true, true, true, true, true, true, true]]
inductive EvalOp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Env → Operand → Value → Env → Prop where
  /-- Op-Move -/
  | move : ∀ {Ω op τ Ω' p π},
      op = .move p →
      EnvAccess Γ Ω p .mut τ π →
      τ.isMoveable D Δ →
      EnvWrite Ω π (.bot τ) Ω' →
      EvalOp D Δ Γ Ω op τ Ω'
  /-- Op-Copy (read capability) -/
  | copy : ∀ {Ω op τ τ' p π},
      op = .copy p →
      EnvAccess Γ Ω p .immut τ π →
      Copy D Δ τ τ' →
      EvalOp D Δ Γ Ω op τ' Ω
  /-- Op-Literal -/
  | lit : ∀ {Ω op τ_lit} {lit : Literal.Val},
      op = .lit lit →
      τ_lit = lit.toType →
      EvalOp D Δ Γ Ω op τ_lit Ω
  /-- Op-Literal-Value -/
  | literalValue : ∀ {Ω op τ} {lit : Literal.Val},
      op = .lit lit →
      τ = .lit (.val lit) →
      EvalOp D Δ Γ Ω op τ Ω
  /-- Op-Tuple -/
  | tuple : ∀ {Ω op τ Ω'} {n : Nat} {ops : List Operand} {τs : List Value}
      {Ωs : List Env},
      op = .tuple ops →
      τ = .tuple τs →
      (hops : ops.length = n) →
      (hτs : τs.length = n) →
      (hΩs : Ωs.length = n + 1) →
      Ωs[0] = Ω →
      Ωs[n] = Ω' →
      (∀ i (hi : i < n), EvalOp D Δ Γ Ωs[i] ops[i] τs[i] Ωs[i + 1]) →
      EvalOp D Δ Γ Ω op τ Ω'
  /-- Op-Cons -/
  | cons : ∀ {Ω op τ Ω'} {T : String} {n m : Nat} {τs : List Value}
      {ops : List Operand} {υs : List Value} {Ωs : List Env} {T_d : TypeDecl}
      {σ : Subst},
      op = .cons T n τs ops →
      τ = .cons T n τs υs →
      D.HasTypeDecl T T_d →
      n < T_d.constructors.length →
      T_d.typeVars.length = τs.length →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      (hm : m = (T_d.ctor n).fields.length) →
      (hops : ops.length = m) →
      (hυs : υs.length = m) →
      (hΩs : Ωs.length = m + 1) →
      Ωs[0] = Ω →
      Ωs[m] = Ω' →
      (∀ k (hk : k < m), EvalOp D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1]) →
      σ = T_d.substParams T_d.emptyLftArgs τs →
      (∀ k (hk : k < m), Compat D (Value.subst σ (T_d.ctor n).fields[k]) υs[k]) →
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
