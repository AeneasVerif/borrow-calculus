module

public import BorrowCheck.BC.WellFormed
public import BorrowCheck.BC.Rvalue
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.DocGen.Attr
public import BorrowCheck.BC.Moveable
public import BorrowCheck.BC.Endable

@[expose] public section

namespace BorrowCheck.BC

/-- Place-projection evaluation `⊢ τ ⟦P⟧ ⇒[k] (τ', Π)`: accessing type `τ` with place
projections `P` under capability `k` yields type `τ'` and path projections `Π`.

Note: `enterSharedLoan` does not consume a place projection (the loan is transparent); it only
records a `loan` path element. The
`09-place.typ` rule figures do not carry a `P ≠ []` premise, so we omit it here as well. -/
@[rules "Place evaluation rules", "PlaceProj", typst "jplacetyg" [true, false, true, true, true, true]]
inductive Access (Γ : LftCtx) : Value → List Proj → Capa → Value → PathElems → Prop where
  /-- PlaceProj-Base -/
  | base : ∀ {τ τ' : Value} {ps : List Proj} {ps' : PathElems} {k : Capa},
      ps = [] →
      τ' = τ →
      ps' = [] →
      Access Γ τ ps k τ' ps'
  /-- PlaceProj-Deref-Box -/
  | derefBox : ∀ {v τ' τ : Value} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .box τ →
      ps = Proj.deref :: P →
      ps' = PathElem.deref :: Pi →
      Access Γ τ P k τ' Pi →
      Access Γ v ps k τ' ps'
  /-- PlaceProj-Deref-MutableBorrow -/
  | derefMutBorrow : ∀ {v τ' : Value} {α : Lifetime} {τ_p τ_c : Value}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .mutBorrow (some α) τ_p τ_c →
      ps = Proj.deref :: P →
      ps' = PathElem.deref :: Pi →
      (k = .mut ∨ k = .immut ∨ k = .noShrDeref ∨
        ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α)) →
      Access Γ τ_c P k τ' Pi →
      Access Γ v ps k τ' ps'
  /-- PlaceProj-Deref-SharedBorrow -/
  | derefSharedBorrow : ∀ {v τ' τ : Value} {α : Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .shrBorrow (some α) τ →
      ps = Proj.deref :: P →
      ps' = PathElem.deref :: Pi →
      (k = .immut ∨
        ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α)) →
      Access Γ τ P k τ' Pi →
      Access Γ v ps k τ' ps'
  /-- PlaceProj-Enter-MutableLoan: a dead mutable loan is transparent and
      records a loan path element. -/
  | enterMutableLoan : ∀ {v τ' τ : Value} {α : Option Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .mutLoan α τ →
      LftDead Γ α →
      ps = P →
      ps' = PathElem.loan :: Pi →
      Access Γ τ P k τ' Pi →
      Access Γ v ps k τ' ps'
  /-- PlaceProj-Enter-SharedLoan (transparent for any non-mut capability). The reference writes
      the loan lifetime `ρ` (a don't-care here), unlike the shared-borrow rules which use `α`. -/
  | enterSharedLoan : ∀ {v τ' τ : Value} {ρ : Option Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .shrLoan ρ τ →
      k ≠ .mut →
      ps = P →
      ps' = PathElem.loan :: Pi →
      Access Γ τ P k τ' Pi →
      Access Γ v ps k τ' ps'
  /-- PlaceProj-Enter-ReservedLoan -/
  | enterReservedLoan : ∀ {v τ' τ_p τ_c τ_f : Value} {α β : Option Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .resLoan α τ_p τ_c β τ_f →
      LftLiveNonempty Γ α →
      (k = .mut ∨ k = .immut ∨ k = .noShrDeref ∨
        ∃ γ, k = .deref γ ∧ LftLe Γ (some γ) α) →
      ps = P →
      ps' = PathElem.loan :: Pi →
      Access Γ τ_c P k τ' Pi →
      Access Γ v ps k τ' ps'
  /-- PlaceProj-Field-Tuple -/
  | fieldTuple : ∀ {v τ τ' : Value} {τs : List Value} {i : Nat}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .tuple τs →
      τs[i]? = some τ →
      ps = Proj.field i :: P →
      ps' = PathElem.field i :: Pi →
      Access Γ τ P k τ' Pi →
      Access Γ v ps k τ' ps'
  /-- PlaceProj-Field-Cons -/
  | fieldCons : ∀ {v τ' υ_f : Value} {T : String} {n : Nat}
      {τs υs : List Value} {f : Nat}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .cons T n τs υs →
      υs[f]? = some υ_f →
      ps = Proj.field f :: P →
      ps' = PathElem.field f :: Pi →
      Access Γ υ_f P k τ' Pi →
      Access Γ v ps k τ' ps'

/-- Place evaluation `Ω ⊢ p ⇒[k] (τ, π)`. -/
@[rules_ext Access "Place", typst "jplaceg" [true, true, true, true, true, true]]
inductive EnvAccess (Γ : LftCtx) (Ω : Env) (p : Place) (k : Capa)
    (τ' : Value) (π : Path) : Prop where
  | base : ∀ {i : Nat} {τ : Value} {Pi : PathElems},
      Ω.findVarPos p.var = some i →
      Ω.lookup i = some τ →
      Access Γ τ p.elems k τ' Pi →
      π = ⟨i, Pi⟩ →
      EnvAccess Γ Ω p k τ' π

/-- Is this value a loan (mutable, shared, or reserved)? -/
@[simp]
def Value.isLoan : Value → Bool
  | .mutLoan .. | .shrLoan .. | .resLoan .. => true
  | _ => false

/-- Is this value a borrow (mutable, shared, or reserved)? -/
@[simp]
def Value.isBorrow : Value → Bool
  | .mutBorrow .. | .shrBorrow .. | .resBorrow .. => true
  | _ => false

/-- Is this value a box? -/
def Value.isBox : Value → Bool
  | .box _ => true
  | _ => false

/-- Is this value a bottom? -/
def Value.isBot : Value → Bool
  | .bot _ => true
  | _ => false

@[rules "Copyable types", "Copyable", typst "jcopyable" [true, true]]
inductive Copyable : TyVarCtx → Value → Prop where
  | lit : ∀ {Δ : TyVarCtx} {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit → Copyable Δ v
  | var : ∀ {Δ : TyVarCtx} {v : Value} {name : String},
      v = .var name → TyVarCopy Δ name → Copyable Δ v
  | shrBorrow : ∀ {Δ : TyVarCtx} {v : Value} {α : Lifetime} {τ : Value},
      v = .shrBorrow (some α) τ → Copyable Δ v
  | tuple : ∀ {Δ : TyVarCtx} {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), Copyable Δ τs[i]) →
      Copyable Δ v
  | shrLoan : ∀ {Δ : TyVarCtx} {v : Value}
      {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ → Copyable Δ τ → Copyable Δ v
  | symbolic : ∀ {Δ : TyVarCtx} {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      Copyable Δ v
  | ifThenElse : ∀ {Δ : TyVarCtx} {v τ₀ τ₁ : Value} {s : SymbolId},
      v = .ifThenElse s τ₀ τ₁ →
      Copyable Δ τ₀ →
      Copyable Δ τ₁ →
      Copyable Δ v
  | fnPtr : ∀ {Δ : TyVarCtx} {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value},
      v = .fnPtr n C τs τ →
      Copyable Δ v

@[rules "Copy rules", "Copy", typst "jcopy" [true, true, true]]
inductive Copy : TyVarCtx → Value → Value → Prop where
  | lit : ∀ {Δ : TyVarCtx} {v v' : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit → v' = .lit τ_lit → Copy Δ v v'
  | var : ∀ {Δ : TyVarCtx} {v v' : Value} {name : String},
      v = .var name →
      v' = .var name →
      TyVarCopy Δ name →
      Copy Δ v v'
  | shrBorrow : ∀ {Δ : TyVarCtx} {v v' : Value} {α : Lifetime} {τ : Value},
      v = .shrBorrow (some α) τ →
      v' = .shrBorrow (some α) τ →
      Copy Δ v v'
  | tuple : ∀ {Δ : TyVarCtx} {v v' : Value} {τs τs' : List Value},
      v = .tuple τs →
      v' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        Copy Δ τs[i] τs'[i]) →
      Copy Δ v v'
  | shrLoan : ∀ {Δ : TyVarCtx} {v v' : Value}
      {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ → Copy Δ τ v' → Copy Δ v v'
  | symbolic : ∀ {Δ : TyVarCtx} {v v' : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      v' = .symbolic s τ_lit →
      Copy Δ v v'
  | ifThenElse : ∀ {Δ : TyVarCtx} {v v' τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId},
      v = .ifThenElse s τ₀ τ₁ →
      v' = .ifThenElse s τ'₀ τ'₁ →
      Copy Δ τ₀ τ'₀ →
      Copy Δ τ₁ τ'₁ →
      Copy Δ v v'
  | fnPtr : ∀ {Δ : TyVarCtx} {v v' : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value},
      v = .fnPtr n C τs τ →
      v' = .fnPtr n C τs τ →
      Copy Δ v v'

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
      Copy Δ τ τ' →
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
      {αs : List Lifetime} {τargs : List Value}
      {ops : List Operand} {υs : List Value} {τf : List Value} {Ωs : List Env}
      {T_d : TypeDecl},
      op = .cons T n αs τargs ops →
      τ = .cons T n τargs υs →
      D.HasTypeDecl T T_d →
      -- `n` is a real constructor index, which the *total* `fieldTypes` lookup
      -- below does not imply on its own
      n < T_d.constructors.length →
      -- the arguments have the arity declared for `T`, so that the
      -- instantiation `σ` below really substitutes every binder
      T_d.lifetimes.length = αs.length →
      T_d.typeVars.length = τargs.length →
      -- Explicit lifetime arguments are live; type arguments record layout only.
      (∀ α ∈ αs, LftLive Γ α) →
      -- and they are well formed: nothing else in this rule constrains a type
      -- argument that the selected constructor never mentions, so without this
      -- premise the value built here need not be well formed
      (∀ τ ∈ τargs, Value.WellFormed D Δ τ) →
      (henvs : Ωs.length = ops.length + 1) →
      Ωs[0] = Ω →
      Ωs[ops.length] = Ω' →
      (htypes : υs.length = ops.length) →
      (∀ k (hk : k < ops.length),
        EvalOp D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1]) →
      -- the field types produced by the operands are compatible with the
      -- declared (instantiated) field types of the constructor
      T_d.fieldTypes n (αs.map Option.some) τargs (T_d.existsArgs n none) = τf →
      (hlenf : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), Compat D τf[k] υs[k]) →
      EvalOp D Δ Γ Ω op τ Ω'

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
      is named `τ_a`. The accessed type itself is written into the fresh shared loan, and
      the shared subtyping is taken directly from it, exactly as in `Rv-SharedBorrow-Borrow`
      and `Rv-SharedBorrow-Loan`. To create the loan at a strictly larger type, raise the
      type at the place with `Reorg-Subtype` first. -/
  | shrBorrowFresh : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' p τ_a τ_c π} {α β : Lifetime},
      rv = .shrBorrow p →
      EnvAccess Γ Ω p .noShrDeref τ_a π →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      SharedSubtype D Δ Γ τ_a τ_c →
      Value.AllValidLifetimes Γ τ_c →
      EnvWrite Ω π (.shrLoan (some α) τ_a) Ω' →
      τ = .shrBorrow (some β) τ_c →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-SharedBorrow-Borrow: extend an existing shared borrow by projections `P`. -/
  | shrBorrowBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' p τ_l τ_a τ_c π_b Pi P}
      {α β : Lifetime},
      rv = .shrBorrow (p ++ .deref :: P) →
      EnvAccess Γ Ω p .immut (.shrBorrow (some α) τ_l) π_b →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      Access Γ τ_l P (.deref β) τ_a Pi →
      SharedSubtype D Δ Γ τ_a τ_c →
      Value.AllValidLifetimes Γ τ_c →
      τ = .shrBorrow (some β) τ_c →
      Ω' = Ω →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-SharedBorrow-Loan: borrow a projection from an existing shared loan. -/
  | shrBorrowLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' p}
      {α β : Lifetime}
      {τ_l τ_a τ_c π Pi P},
      rv = .shrBorrow (p ++ P) →
      EnvAccess Γ Ω p .noShrDeref (.shrLoan (some α) τ_l) π →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      Access Γ τ_l P (.deref β) τ_a Pi →
      SharedSubtype D Δ Γ τ_a τ_c →
      Value.AllValidLifetimes Γ τ_c →
      τ = .shrBorrow (some β) τ_c →
      Ω' = Ω →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-BoolNot -/
  | boolNot : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' op},
      rv = .unOp .neg op →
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
      Fresh n βs (Γ.lifetimes ∪ LftVar.lifetimesOf αs ∪ Values.allLifetimes τs) →
      τ_fn = D.fnSig f βs (LftVar.openFreeList (βs.map some) αs) τs →
      τ_fn = .fnPtr n C τs' τ' →
      (∀ α ∈ αs, LftLiveNonempty (Γ.addLives βs) (LftVar.openFree (βs.map some) α)) →
      Γ' = Γ.extend βs (LftVarConstraint.openFree (βs.map some) C) →
      (∀ τ_j ∈ τs, Value.AllLiveLifetimes Γ τ_j) →
      (∀ τ_j ∈ τs, Value.WellFormed D Δ τ_j) →
      (∀ j τ_j, τs[j]? = some τ_j → f_d.moveClause j = true →
        τ_j.isMoveable D Δ) →
      (∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
        Forgettable D Δ Γ' ∅ false τ_j) →
      (∀ τ_j ∈ τs, τ_j.symbols = ∅) →
      τ = τ_fn →
      Ω' = Ω →
      EvalRv D Δ Γ Ω rv τ Ω'

/-! ### DocGen annotations -/
attribute [docRule "Base"] Access.base
attribute [docRule "Deref-Box"] Access.derefBox
attribute [docRule "Deref-MutableBorrow"] Access.derefMutBorrow
attribute [docRule "Deref-SharedBorrow"] Access.derefSharedBorrow
attribute [docRule "Enter-SharedLoan"] Access.enterSharedLoan
attribute [docRule "Enter-MutableLoan"] Access.enterMutableLoan
attribute [docRule "Enter-ReservedLoan"] Access.enterReservedLoan
attribute [docRule "Field-Tuple"] Access.fieldTuple
attribute [docRule "Field-Cons"] Access.fieldCons
attribute [docRule "Base"] EnvAccess.base
attribute [docRule "Literal"] Copyable.lit
attribute [docRule "Var"] Copyable.var
attribute [docRule "SharedBorrow"] Copyable.shrBorrow
attribute [docRule "Tuple"] Copyable.tuple
attribute [docRule "Loan"] Copyable.shrLoan
attribute [docRule "Symbolic"] Copyable.symbolic
attribute [docRule "IfThenElse"] Copyable.ifThenElse
attribute [docRule "FnPtr"] Copyable.fnPtr
attribute [docRule "Literal"] Copy.lit
attribute [docRule "Var"] Copy.var
attribute [docRule "SharedBorrow"] Copy.shrBorrow
attribute [docRule "Tuple"] Copy.tuple
attribute [docRule "SharedLoan"] Copy.shrLoan
attribute [docRule "Symbolic"] Copy.symbolic
attribute [docRule "IfThenElse"] Copy.ifThenElse
attribute [docRule "FnPtr"] Copy.fnPtr
attribute [docRule "Move"] EvalOp.move
attribute [docRule "Copy"] EvalOp.copy
attribute [docRule "Literal"] EvalOp.lit
attribute [docRule "Literal-Value"] EvalOp.literalValue
attribute [docRule "Tuple"] EvalOp.tuple
attribute [docRule "Cons"] EvalOp.cons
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
attribute [docRule "New"] EvalRv.new
attribute [docRule "FnPtr"] EvalRv.fnPtr

end BorrowCheck.BC

end
