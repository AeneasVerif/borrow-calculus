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

/-- Rvalue evaluation: `𝒟, Δ, Γ, Ω ⊢ rv ⇓ τ, Ω'` — in the environment `Ω`, the
    rvalue `rv` evaluates to the type `τ` and produces the environment `Ω'`.
    The judgement is not recursive: its leading arguments are parameters, while
    the type and the produced environment stay indices (`Rv-SharedBorrow-Borrow`,
    `Rv-SharedBorrow-Loan` and `Rv-FnPtr` conclude on `Ω` and `τ_fn`). -/
@[rules "Rvalue evaluation rules", "Rv", typst "jevalrv" [true, true, true, true, true, true, true]]
inductive EvalRv (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (rv : Rvalue) :
    Value → Env → Prop where
  /-- An operand is an rvalue (Lean-only).

      The reference uses one and the same judgement for operands and rvalues, so
      it states no rule here. This mechanization keeps the two judgements
      separate, and this constructor is the injection of an operand evaluation
      into an rvalue evaluation. The two presentations are equivalent. -/
  | op : ∀ {τ Ω' op},
      rv = .op op →
      EvalOp D Δ Γ Ω op τ Ω' →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-MutableBorrow -/
  | mutBorrow : ∀ {τ Ω' p τ_c τ_p π} {α β : Lifetime},
      rv = .mutBorrow p →
      EnvAccess Γ Ω p .mut τ_c π →
      Compat D τ_p τ_c →
      Value.AllValidLifetimes Γ τ_p →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      EnvWrite Ω π (.mutLoan (some α) τ_p) Ω' →
      τ = .mutBorrow (some β) τ_p τ_c →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-SharedBorrow-Fresh. The result type is named `τ_rv`, as the reference
      names the accessed type `τ` (likewise in `Rv-SharedBorrow-Borrow` and
      `Rv-SharedBorrow-Loan`). -/
  | shrBorrowFresh : ∀ {τ_rv Ω' p τ π} {α β : Lifetime},
      rv = .shrBorrow p →
      EnvAccess Γ Ω p .noShrDeref τ π →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      Value.AllValidLifetimes Γ τ →
      EnvWrite Ω π (.shrLoan (some α) τ) Ω' →
      τ_rv = .shrBorrow (some β) τ →
      EvalRv D Δ Γ Ω rv τ_rv Ω'
  /-- Rv-SharedBorrow-Borrow: extend an existing shared borrow by projections `P`. -/
  | shrBorrowBorrow : ∀ {τ_rv p τ_l τ π π' P} {α β : Lifetime},
      rv = .shrBorrow (p ++ .deref :: P) →
      EnvAccess Γ Ω p .immut (.shrBorrow (some α) τ_l) π →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      Access Γ τ_l P (.deref β) τ π' →
      Value.AllValidLifetimes Γ τ →
      τ_rv = .shrBorrow (some β) τ →
      EvalRv D Δ Γ Ω rv τ_rv Ω
  /-- Rv-SharedBorrow-Loan: borrow a projection from an existing shared loan. -/
  | shrBorrowLoan : ∀ {τ_rv p τ_l τ π π' P} {α β : Lifetime},
      rv = .shrBorrow (p ++ P) →
      EnvAccess Γ Ω p .noShrDeref (.shrLoan (some α) τ_l) π →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      Access Γ τ_l P (.deref β) τ π' →
      Value.AllValidLifetimes Γ τ →
      τ_rv = .shrBorrow (some β) τ →
      EvalRv D Δ Γ Ω rv τ_rv Ω
  /-- Rv-ReservedBorrow -/
  | resBorrow : ∀ {τ Ω' p τ_p τ_c τ_f π} {α β : Lifetime},
      rv = .resBorrow p →
      EnvAccess Γ Ω p .mut τ_c π →
      LftLive Γ α →
      LftLe Γ (some α) (some β) →
      Compat D τ_p τ_c →
      Compat D τ_p τ_f →
      τ_p.AllValidLifetimes Γ →
      τ_f.AllValidLifetimes Γ →
      EnvWrite Ω π (.resLoan (some α) τ_p τ_c (some β) τ_f) Ω' →
      τ = .resBorrow (some α) τ_p (some β) τ_f →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-FnPtr: the binder of the resulting pointer type is opened with fresh
      lifetimes `βs`; the lifetime arguments `αs`, opened, must be live. The
      lifetime constraints of `f` are recorded in the pointer type `τ_fn` and
      checked when calling it; the forget clauses are thus checked assuming
      them. The chain `τ_fn = sig(…) = fn(n, C, τs', τ')` is stated as the two
      adjacent premises `τ_fn = sig(…)` and `sig(…) = fn(n, C, τs', τ')`.

      The opened lifetime arguments are seen as optional free lifetimes
      (`LftVar.openFreeList`, `LftVar.openFree`), as the reference only applies
      `sig` and liveness to free lifetimes (`doc/BC/01-grammar.typ`,
      ⚠ Convention). This is exact: an opened argument which remains bound is
      seen as `∅`, which is not live. Likewise `Γ ∪ {βs, C}` is only defined on
      constraints between optional free lifetimes: `open(βs, C)` is the coercion
      (`LftOptConstraint.toVar`) of such constraints `C_o`, with which `Γ` is
      extended instead (coercion artefact `open(βs, C) = ↑C_o`). This does not
      restrict the rule: the constraints `C` of the signature are closed from
      constraints between optional free lifetimes, so that `open(βs, C)` leaves
      no bound lifetime. -/
  | fnPtr : ∀ {Γ' : LftCtx} {f : String}
      {f_d : FunDecl} {n : Nat} {αs : List LftVar} {τs : List Value}
      {βs : List Lifetime} {τ_fn : Value} {C : List LftVarConstraint}
      {C_o : List LftOptConstraint} {τs' : List Value} {τ' : Value},
      rv = .fnPtr f n αs τs →
      D.HasFunDecl f f_d →
      αs.length = f_d.lifetimes.length →
      τs.length = f_d.typeVars.length →
      Fresh n βs (Γ.lifetimes ∪ LftVar.lifetimesOf αs ∪ Values.lifetimes τs) →
      τ_fn = D.fnSig f βs (LftVar.openFreeList (βs.map some) αs) τs →
      D.fnSig f βs (LftVar.openFreeList (βs.map some) αs) τs = .fnPtr n C τs' τ' →
      (∀ i (hi : i < αs.length),
        LftLiveNonempty (Γ.addLives βs) (LftVar.openFree (βs.map some) αs[i])) →
      LftVarConstraint.openBody (βs.map some) C = C_o.map LftOptConstraint.toVar →
      Γ' = Γ.extend βs C_o →
      (∀ j (hj : j < τs.length), Value.AllLiveLifetimes Γ τs[j]) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      (∀ j (hj : j < τs.length), f_d.moveClause j = true →
        τs[j].isMoveable D Δ) →
      (∀ j (hj : j < τs.length), f_d.copyClause j = true →
        Copyable D Δ τs[j]) →
      (∀ j (hj : j < τs.length), f_d.forgetClause j = true →
        Forgettable D Δ Γ' ∅ false τs[j]) →
      (∀ j (hj : j < τs.length), τs[j].symbols = ∅) →
      EvalRv D Δ Γ Ω rv τ_fn Ω
  /-- Rv-BoolNot -/
  | boolNot : ∀ {τ Ω' op},
      rv = .unOp .not op →
      EvalOp D Δ Γ Ω op (.lit .bool) Ω' →
      τ = .lit .bool →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-BinOp-Arith -/
  | binOpArith : ∀ {τ Ω₂ op₁ op₂ Ω₁}
      {«⊙_arith» : ArithOp} {τ_int : IntTy},
      rv = .binOp (.arith «⊙_arith») op₁ op₂ →
      EvalOp D Δ Γ Ω op₁ (.lit (.int τ_int)) Ω₁ →
      EvalOp D Δ Γ Ω₁ op₂ (.lit (.int τ_int)) Ω₂ →
      τ = .lit (.int τ_int) →
      EvalRv D Δ Γ Ω rv τ Ω₂
  /-- Rv-BinOp-Cmp -/
  | binOpCmp : ∀ {τ Ω₂ op₁ op₂ Ω₁}
      {«⊙_cmp» : CmpOp} {τ_int : IntTy},
      rv = .binOp (.cmp «⊙_cmp») op₁ op₂ →
      EvalOp D Δ Γ Ω op₁ (.lit (.int τ_int)) Ω₁ →
      EvalOp D Δ Γ Ω₁ op₂ (.lit (.int τ_int)) Ω₂ →
      τ = .lit .bool →
      EvalRv D Δ Γ Ω rv τ Ω₂
  /-- Rv-BinOp-BoolCmp -/
  | binOpBoolCmp : ∀ {τ Ω₂ op₁ op₂ Ω₁}
      {«⊙_cmp» : CmpOp},
      rv = .binOp (.cmp «⊙_cmp») op₁ op₂ →
      EvalOp D Δ Γ Ω op₁ (.lit .bool) Ω₁ →
      EvalOp D Δ Γ Ω₁ op₂ (.lit .bool) Ω₂ →
      τ = .lit .bool →
      EvalRv D Δ Γ Ω rv τ Ω₂
  /-- Rv-IntNot -/
  | intNot : ∀ {τ Ω' op} {τ_int : IntTy},
      rv = .unOp .not op →
      EvalOp D Δ Γ Ω op (.lit (.int τ_int)) Ω' →
      τ = .lit (.int τ_int) →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-IntNeg -/
  | intNeg : ∀ {τ Ω' op} {τ_int : IntTy},
      rv = .unOp .neg op →
      EvalOp D Δ Γ Ω op (.lit (.int τ_int)) Ω' →
      τ_int.signed →
      τ = .lit (.int τ_int) →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-BinOp-Bit -/
  | binOpBit : ∀ {τ Ω₂ op₁ op₂ Ω₁}
      {«⊙_bit» : BitOp} {τ_int : IntTy},
      rv = .binOp (.bit «⊙_bit») op₁ op₂ →
      EvalOp D Δ Γ Ω op₁ (.lit (.int τ_int)) Ω₁ →
      EvalOp D Δ Γ Ω₁ op₂ (.lit (.int τ_int)) Ω₂ →
      τ = .lit (.int τ_int) →
      EvalRv D Δ Γ Ω rv τ Ω₂
  /-- Rv-BinOp-BoolBit -/
  | binOpBoolBit : ∀ {τ Ω₂ op₁ op₂ Ω₁}
      {«⊙_bit» : BitOp},
      rv = .binOp (.bit «⊙_bit») op₁ op₂ →
      EvalOp D Δ Γ Ω op₁ (.lit .bool) Ω₁ →
      EvalOp D Δ Γ Ω₁ op₂ (.lit .bool) Ω₂ →
      τ = .lit .bool →
      EvalRv D Δ Γ Ω rv τ Ω₂
  /-- Rv-BinOp-Shift -/
  | binOpShift : ∀ {τ Ω₂ op₁ op₂ Ω₁}
      {«⊙_shift» : ShiftOp} {τ_int τ'_int : IntTy},
      rv = .binOp (.shift «⊙_shift») op₁ op₂ →
      EvalOp D Δ Γ Ω op₁ (.lit (.int τ_int)) Ω₁ →
      EvalOp D Δ Γ Ω₁ op₂ (.lit (.int τ'_int)) Ω₂ →
      τ = .lit (.int τ_int) →
      EvalRv D Δ Γ Ω rv τ Ω₂
  /-- Rv-IntCast -/
  | intCast : ∀ {τ Ω' op} {τ_int τ'_int : IntTy},
      rv = .cast op τ_int →
      EvalOp D Δ Γ Ω op (.lit (.int τ'_int)) Ω' →
      τ = .lit (.int τ_int) →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-BoolCast -/
  | boolCast : ∀ {τ Ω' op} {τ_int : IntTy},
      rv = .cast op τ_int →
      EvalOp D Δ Γ Ω op (.lit .bool) Ω' →
      τ = .lit (.int τ_int) →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-New. The result type is named `τ_rv`, as the reference names the type
      of the operand `τ`. -/
  | new : ∀ {τ_rv Ω' op τ},
      rv = .new op →
      EvalOp D Δ Γ Ω op τ Ω' →
      τ_rv = .box τ →
      EvalRv D Δ Γ Ω rv τ_rv Ω'

/-! ### DocGen annotations -/
attribute [docRule "Op"] EvalRv.op
attribute [docRule "MutableBorrow"] EvalRv.mutBorrow
attribute [docRule "SharedBorrow-Fresh"] EvalRv.shrBorrowFresh
attribute [docRule "SharedBorrow-Borrow"] EvalRv.shrBorrowBorrow
attribute [docRule "SharedBorrow-Loan"] EvalRv.shrBorrowLoan
attribute [docRule "ReservedBorrow"] EvalRv.resBorrow
attribute [docRule "FnPtr"] EvalRv.fnPtr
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

end BorrowCheck.BC

end
