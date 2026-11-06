/-
  BorrowCheck.BC.EvalRvalue — Rvalue evaluation

  See `doc/BC/11-rvalue.typ`.
-/
module

public import BorrowCheck.BC.EvalOperand
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

@[rules "Rvalue evaluation rules", "Rv", typst "jevalrv" [true, true, true, true, true, true, true]]
inductive EvalRv : DeclCtx → TyVarCtx → LftCtx → Env → Rvalue → Value → Env → Prop where
  /-- An operand is an rvalue.

      The reference uses one and the same judgement for operands and rvalues, so
      it states no rule here. This mechanization keeps the two judgements
      separate, and this constructor is the injection of an operand evaluation
      into an rvalue evaluation. The two presentations are equivalent. -/
  | op : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' op},
      rv = .op op →
      EvalOp D Δ Γ Ω op τ Ω' →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-MutableBorrow -/
  | mutBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' p τ_c τ_p π} {α β : Lifetime},
      rv = .mutBorrow p →
      EnvAccess Γ Ω p .mut τ_c π →
      Compat D τ_p τ_c →
      Value.AllValidLifetimes Γ τ_p →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      EnvWrite Ω π (.mutLoan (some α) τ_p) Ω' →
      τ = .mutBorrow (some β) τ_p τ_c →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-ReservedBorrow -/
  | resBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' p τ_p τ_c τ_f π}
      {α β : Lifetime},
      rv = .resBorrow p →
      τ = .resBorrow (some α) τ_p (some β) τ_f →
      EnvAccess Γ Ω p .mut τ_c π →
      LftLive Γ α → LftLive Γ β → LftLe Γ (some α) (some β) →
      Compat D τ_p τ_c → Compat D τ_p τ_f →
      τ_p.AllValidLifetimes Γ → τ_f.AllValidLifetimes Γ →
      EnvWrite Ω π (.resLoan (some α) τ_p τ_c (some β) τ_f) Ω' →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-SharedBorrow-Fresh. The reference writes the accessed type as plain `τ`, but that
      name is occupied here by the judgement's result-type index `τ` (bound via the
      `τ = …` equality premise, per the no-dependent-index convention), so the accessed type
      is named `τ_a` (likewise in `Rv-SharedBorrow-Borrow` and `Rv-SharedBorrow-Loan`). -/
  | shrBorrowFresh : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' p τ_a π} {α β : Lifetime},
      rv = .shrBorrow p →
      EnvAccess Γ Ω p .noShrDeref τ_a π →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      Value.AllValidLifetimes Γ τ_a →
      EnvWrite Ω π (.shrLoan (some α) τ_a) Ω' →
      τ = .shrBorrow (some β) τ_a →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-SharedBorrow-Borrow: extend an existing shared borrow by projections `P`. -/
  | shrBorrowBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' p τ_l τ_a π_b Pi P}
      {α β : Lifetime},
      rv = .shrBorrow (p ++ .deref :: P) →
      EnvAccess Γ Ω p .immut (.shrBorrow (some α) τ_l) π_b →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      Access Γ τ_l P (.deref β) τ_a Pi →
      Value.AllValidLifetimes Γ τ_a →
      τ = .shrBorrow (some β) τ_a →
      Ω' = Ω →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-SharedBorrow-Loan: borrow a projection from an existing shared loan. -/
  | shrBorrowLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' p}
      {α β : Lifetime}
      {τ_l τ_a π Pi P},
      rv = .shrBorrow (p ++ P) →
      EnvAccess Γ Ω p .noShrDeref (.shrLoan (some α) τ_l) π →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      Access Γ τ_l P (.deref β) τ_a Pi →
      Value.AllValidLifetimes Γ τ_a →
      τ = .shrBorrow (some β) τ_a →
      Ω' = Ω →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-BoolNot -/
  | boolNot : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' op},
      rv = .unOp .not op →
      EvalOp D Δ Γ Ω op (.lit .bool) Ω' →
      τ = .lit .bool →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-BinOp-Arith -/
  | binOpArith : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω₂ op₁ op₂ Ω₁}
      {«⊙_arith» : ArithOp} {τ_int : IntTy},
      rv = .binOp (.arith «⊙_arith») op₁ op₂ →
      EvalOp D Δ Γ Ω op₁ (.lit (.int τ_int)) Ω₁ →
      EvalOp D Δ Γ Ω₁ op₂ (.lit (.int τ_int)) Ω₂ →
      τ = .lit (.int τ_int) →
      EvalRv D Δ Γ Ω rv τ Ω₂
  /-- Rv-BinOp-Cmp -/
  | binOpCmp : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω₂ op₁ op₂ Ω₁}
      {«⊙_cmp» : CmpOp} {τ_int : IntTy},
      rv = .binOp (.cmp «⊙_cmp») op₁ op₂ →
      EvalOp D Δ Γ Ω op₁ (.lit (.int τ_int)) Ω₁ →
      EvalOp D Δ Γ Ω₁ op₂ (.lit (.int τ_int)) Ω₂ →
      τ = .lit .bool →
      EvalRv D Δ Γ Ω rv τ Ω₂
  /-- Rv-BinOp-BoolCmp -/
  | binOpBoolCmp : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω₂ op₁ op₂ Ω₁}
      {«⊙_cmp» : CmpOp},
      rv = .binOp (.cmp «⊙_cmp») op₁ op₂ →
      EvalOp D Δ Γ Ω op₁ (.lit .bool) Ω₁ →
      EvalOp D Δ Γ Ω₁ op₂ (.lit .bool) Ω₂ →
      τ = .lit .bool →
      EvalRv D Δ Γ Ω rv τ Ω₂
  /-- Rv-IntNot -/
  | intNot : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' op} {τ_int : IntTy},
      rv = .unOp .not op →
      EvalOp D Δ Γ Ω op (.lit (.int τ_int)) Ω' →
      τ = .lit (.int τ_int) →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-IntNeg -/
  | intNeg : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' op} {τ_int : IntTy},
      rv = .unOp .neg op →
      EvalOp D Δ Γ Ω op (.lit (.int τ_int)) Ω' →
      τ_int.signed →
      τ = .lit (.int τ_int) →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-BinOp-Bit -/
  | binOpBit : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω₂ op₁ op₂ Ω₁}
      {«⊙_bit» : BitOp} {τ_int : IntTy},
      rv = .binOp (.bit «⊙_bit») op₁ op₂ →
      EvalOp D Δ Γ Ω op₁ (.lit (.int τ_int)) Ω₁ →
      EvalOp D Δ Γ Ω₁ op₂ (.lit (.int τ_int)) Ω₂ →
      τ = .lit (.int τ_int) →
      EvalRv D Δ Γ Ω rv τ Ω₂
  /-- Rv-BinOp-BoolBit -/
  | binOpBoolBit : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω₂ op₁ op₂ Ω₁}
      {«⊙_bit» : BitOp},
      rv = .binOp (.bit «⊙_bit») op₁ op₂ →
      EvalOp D Δ Γ Ω op₁ (.lit .bool) Ω₁ →
      EvalOp D Δ Γ Ω₁ op₂ (.lit .bool) Ω₂ →
      τ = .lit .bool →
      EvalRv D Δ Γ Ω rv τ Ω₂
  /-- Rv-BinOp-Shift -/
  | binOpShift : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω₂ op₁ op₂ Ω₁}
      {«⊙_shift» : ShiftOp} {τ_int τ'_int : IntTy},
      rv = .binOp (.shift «⊙_shift») op₁ op₂ →
      EvalOp D Δ Γ Ω op₁ (.lit (.int τ_int)) Ω₁ →
      EvalOp D Δ Γ Ω₁ op₂ (.lit (.int τ'_int)) Ω₂ →
      τ = .lit (.int τ_int) →
      EvalRv D Δ Γ Ω rv τ Ω₂
  /-- Rv-IntCast -/
  | intCast : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' op} {τ_int τ'_int : IntTy},
      rv = .cast op τ_int →
      EvalOp D Δ Γ Ω op (.lit (.int τ'_int)) Ω' →
      τ = .lit (.int τ_int) →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-BoolCast -/
  | boolCast : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' op} {τ_int : IntTy},
      rv = .cast op τ_int →
      EvalOp D Δ Γ Ω op (.lit .bool) Ω' →
      τ = .lit (.int τ_int) →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-New. The reference names the operand's type plain `τ`; that name is taken by the
      result-type index, so the boxed content type is named `τ_inner`. -/
  | new : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' op τ_inner},
      rv = .new op →
      EvalOp D Δ Γ Ω op τ_inner Ω' →
      τ = .box τ_inner →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-FnPtr: the binder of the resulting pointer type is opened with fresh
      lifetimes `β⃗`; the lifetime arguments `α⃗`, opened, must be live. The
      lifetime constraints of `f` are recorded in the pointer type `τ_fn` and
      checked when calling it; the forget clauses are thus checked assuming
      them. The reference names the resulting type `τ_fn`; it is also bound
      through the result-type index `τ`.

      The opened lifetime arguments and constraints are seen as optional free
      lifetimes (`LftVar.openFreeList`, `LftVar.openFree`,
      `LftVarConstraint.openFree`), as the reference only applies `sig`,
      liveness and `Γ ∪ {β⃗, C}` to free lifetimes (`doc/BC/01-grammar.typ`,
      ⚠ Convention). This is exact: an opened argument which remains bound is
      seen as `∅`, which is not live, and the constraints `C` of the signature
      are closed by construction (they are closed from free constraints). -/
  | fnPtr : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω rv τ Ω'} {f : String}
      {f_d : FunDecl} {n : Nat} {αs : List LftVar} {τs : List Value}
      {βs : List Lifetime} {τ_fn : Value} {C : List LftVarConstraint}
      {τs' : List Value} {τ' : Value},
      rv = .fnPtr f n αs τs →
      D.HasFunDecl f f_d →
      αs.length = f_d.lifetimes.length →
      τs.length = f_d.typeVars.length →
      Fresh n βs (Γ.lifetimes ∪ LftVar.lifetimesOf αs ∪ Values.lifetimes τs) →
      τ_fn = D.fnSig f βs (LftVar.openFreeList (βs.map some) αs) τs →
      τ_fn = .fnPtr n C τs' τ' →
      (∀ α ∈ αs, LftLiveNonempty (Γ.addLives βs) (LftVar.openFree (βs.map some) α)) →
      Γ' = Γ.extend βs (LftVarConstraint.openFree (βs.map some) C) →
      (∀ τ_j ∈ τs, Value.AllLiveLifetimes Γ τ_j) →
      (∀ τ_j ∈ τs, Value.WellFormed D Δ τ_j) →
      (∀ j τ_j, τs[j]? = some τ_j → f_d.moveClause j = true →
        τ_j.isMoveable D Δ) →
      (∀ j τ_j, τs[j]? = some τ_j → f_d.copyClause j = true →
        Copyable D Δ τ_j) →
      (∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
        Forgettable D Δ Γ' ∅ false τ_j) →
      (∀ τ_j ∈ τs, τ_j.symbols = ∅) →
      τ = τ_fn →
      Ω' = Ω →
      EvalRv D Δ Γ Ω rv τ Ω'

/-! ### DocGen annotations -/
attribute [docRule "Op"] EvalRv.op
attribute [docRule "MutableBorrow"] EvalRv.mutBorrow
attribute [docRule "ReservedBorrow"] EvalRv.resBorrow
attribute [docRule "SharedBorrow-Fresh"] EvalRv.shrBorrowFresh
attribute [docRule "SharedBorrow-Borrow"] EvalRv.shrBorrowBorrow
attribute [docRule "SharedBorrow-Loan"] EvalRv.shrBorrowLoan
attribute [docRule "BoolNot"] EvalRv.boolNot
attribute [docRule "BinOp-Arith"] EvalRv.binOpArith
attribute [docRule "BinOp-Cmp"] EvalRv.binOpCmp
attribute [docRule "BinOp-BoolCmp"] EvalRv.binOpBoolCmp
attribute [docRule "IntNot"] EvalRv.intNot
attribute [docRule "IntNeg"] EvalRv.intNeg
attribute [docRule "BinOp-Bit"] EvalRv.binOpBit
attribute [docRule "BinOp-BoolBit"] EvalRv.binOpBoolBit
attribute [docRule "BinOp-Shift"] EvalRv.binOpShift
attribute [docRule "IntCast"] EvalRv.intCast
attribute [docRule "BoolCast"] EvalRv.boolCast
attribute [docRule "New"] EvalRv.new
attribute [docRule "FnPtr"] EvalRv.fnPtr

end BorrowCheck.BC

end
