import BorrowCheck.BC.Rvalue
import BorrowCheck.BC.Subtyping
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.BC

/-- Place-projection evaluation `⊢ τ ⟦P⟧ ⇒[k] (τ', Π)`: accessing type `τ` with place
projections `P` under capability `k` yields type `τ'` and path projections `Π`.

Note: `enterSharedLoan` does not consume a place projection (the loan is transparent); it only
records a `loan` path element. The
`07-place.typ` rule figures do not carry a `P ≠ []` premise, so we omit it here as well. -/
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
  /-- PlaceProj-Deref-MutableBorrow. The reference writes the borrow lifetime `ρ`
      (a don't-care here), unlike the shared-borrow rules which use `α`. -/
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
  /-- PlaceProj-Field-Tuple -/
  | fieldTuple : ∀ {v τ τ' : Value} {τs : List Value} {i : Nat}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .tuple τs →
      τs[i]? = some τ →
      ps = Proj.field i :: P →
      ps' = PathElem.field i :: Pi →
      Access Γ τ P k τ' Pi →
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

/-- Is this value a loan (mutable or shared)? -/
@[simp]
def Value.isLoan : Value → Bool
  | .mutLoan .. | .shrLoan .. => true
  | _ => false

/-- Is this value a borrow (mutable or shared)? -/
@[simp]
def Value.isBorrow : Value → Bool
  | .mutBorrow .. | .shrBorrow .. => true
  | _ => false

/-- Is this value a box? -/
def Value.isBox : Value → Bool
  | .box _ => true
  | _ => false

/-- Is this value a bottom? -/
def Value.isBot : Value → Bool
  | .bot _ => true
  | _ => false

mutual
  /-- Is this value copyable? -/
  @[simp, typst "vcopyable"]
  def Value.isCopyable : Value → Bool
    | .lit _ => true
    | .shrBorrow (some _) _ => true
    | .shrBorrow none _ => false
    | .shrLoan _ v => v.isCopyable
    | .tuple vs => valuesCopyable vs
    | _ => false

  def valuesCopyable : List Value → Bool
    | [] => true
    | v :: vs => v.isCopyable && valuesCopyable vs
end

mutual
  /-- Is this value moveable? -/
  @[simp, typst "vmoveable"]
  def Value.isMoveable : Value → Bool
    | .lit _ => true
    | .tuple vs => valuesMoveable vs
    | .mutBorrow .. => true
    | .shrBorrow .. => true
    | .box _ => true
    | .mutLoan .. => false
    | .shrLoan .. => false
    | .bot _ => true

  def valuesMoveable : List Value → Bool
    | [] => true
    | v :: vs => v.isMoveable && valuesMoveable vs
end

mutual
  /-- Is this value assignable? -/
  @[simp, typst "vassignable"]
  def Value.isAssignable : Value → Bool
    | .lit _ => true
    | .tuple vs => valuesAssignable vs
    | .mutBorrow _ _ _ => true
    | .shrBorrow _ _ => true
    | .box v => v.isAssignable
    | .mutLoan .. => false
    | .shrLoan .. => false
    | .bot _ => true

  def valuesAssignable : List Value → Bool
    | [] => true
    | v :: vs => v.isAssignable && valuesAssignable vs
end

@[rules "Copyable types", "Copyable", typst "jcopyable" [true]]
inductive Copyable : Value → Prop where
  | lit : ∀ {v : Value} {τ_lit : Literal.Ty}, v = .lit τ_lit → Copyable v
  | shrBorrow : ∀ {v : Value} {α : Lifetime} {τ : Value},
      v = .shrBorrow (some α) τ → Copyable v
  | tuple : ∀ {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), Copyable τs[i]) →
      Copyable v
  | shrLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ → Copyable τ → Copyable v

@[rules "Copy rules", "Copy", typst "jcopy" [true, true]]
inductive Copy : Value → Value → Prop where
  | lit : ∀ {v v' : Value} {τ_lit : Literal.Ty}, v = .lit τ_lit → v' = .lit τ_lit → Copy v v'
  | shrBorrow : ∀ {v v' : Value} {α : Lifetime} {τ : Value},
      v = .shrBorrow (some α) τ →
      v' = .shrBorrow (some α) τ →
      Copy v v'
  | tuple : ∀ {v v' : Value} {τs τs' : List Value},
      v = .tuple τs →
      v' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        Copy τs[i] τs'[i]) →
      Copy v v'
  | shrLoan : ∀ {v v' : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ → Copy τ v' → Copy v v'

@[rules "Operand evaluation rules", "Op", typst "jevalop" [true, true, true, true, true]]
inductive EvalOp : LftCtx → Env → Operand → Value → Env → Prop where
  /-- Op-Move -/
  | move : ∀ {Γ Ω op τ Ω' p π},
      op = .move p →
      EnvAccess Γ Ω p .mut τ π →
      τ.isMoveable = true →
      EnvWrite Ω π (.bot τ) Ω' →
      EvalOp Γ Ω op τ Ω'
  /-- Op-Copy (read capability) -/
  | copy : ∀ {Γ Ω op τ τ' Ω' p π},
      op = .copy p →
      EnvAccess Γ Ω p .immut τ π →
      Copy τ τ' →
      Ω' = Ω →
      EvalOp Γ Ω op τ' Ω'
  /-- Op-Literal -/
  | lit : ∀ {Γ Ω op τ_lit Ω' lv},
      op = .lit lv →
      τ_lit = lv.toType →
      Ω' = Ω →
      EvalOp Γ Ω op τ_lit Ω'
  /-- Op-Tuple -/
  | tuple : ∀ {Γ Ω op τ Ω'} {ops : List Operand}
      {τs : List Value} {Ωs : List Env},
      op = .tuple ops →
      τ = .tuple τs →
      (henvs : Ωs.length = ops.length + 1) →
      Ωs[0] = Ω →
      Ωs[ops.length] = Ω' →
      (htypes : τs.length = ops.length) →
      (∀ i (hi : i < ops.length),
        EvalOp Γ
          Ωs[i]
          ops[i]
          τs[i]
          Ωs[i + 1]) →
      EvalOp Γ Ω op τ Ω'

@[rules "Rvalue evaluation rules", "Rv", typst "jevalrv" [true, true, true, true, true]]
inductive EvalRv : LftCtx → Env → Rvalue → Value → Env → Prop where
  /-- an operand is an rvalue -/
  | op : ∀ {Γ Ω rv τ Ω' op},
      rv = .op op →
      EvalOp Γ Ω op τ Ω' →
      EvalRv Γ Ω rv τ Ω'
  /-- Rv-MutableBorrow -/
  | mutBorrow : ∀ {Γ Ω rv τ Ω' p τ_c τ_p π α β},
      rv = .mutBorrow p →
      EnvAccess Γ Ω p .mut τ_c π →
      Compat τ_p τ_c →
      Value.AllLive Γ τ_p →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      EnvWrite Ω π (.mutLoan (some α) τ_p) Ω' →
      τ = .mutBorrow (some β) τ_p τ_c →
      EvalRv Γ Ω rv τ Ω'
  /-- Rv-SharedBorrow-Fresh. The reference writes the accessed type as plain `τ`, but that
      name is occupied here by the judgement's result-type index `τ` (bound via the
      `τ = …` equality premise, per the no-dependent-index convention), so the accessed type
      is named `τ_a`. The loan is created at an intermediate type `τ_l` with `τ_a ≤ τ_l` and
      `τ_l ≤ˢ τ_c` (plain subtyping and shared subtyping do not compose into one step). -/
  | shrBorrowFresh : ∀ {Γ Ω rv τ Ω' p τ_a τ_l τ_c π α β},
      rv = .shrBorrow p →
      EnvAccess Γ Ω p .noShrDeref τ_a π →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      Subtype Γ τ_a τ_l →
      SharedSubtype Γ τ_l τ_c →
      Value.AllLive Γ τ_l →
      Value.AllLive Γ τ_c →
      EnvWrite Ω π (.shrLoan (some α) τ_l) Ω' →
      τ = .shrBorrow (some β) τ_c →
      EvalRv Γ Ω rv τ Ω'
  /-- Rv-SharedBorrow-Borrow: extend an existing shared borrow by projections `P`. -/
  | shrBorrowBorrow : ∀ {Γ Ω rv τ Ω' p α β τ_l τ_a τ_c π_b Pi P},
      rv = .shrBorrow (p ++ .deref :: P) →
      EnvAccess Γ Ω p .immut (.shrBorrow (some α) τ_l) π_b →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      Access Γ τ_l P (.deref β) τ_a Pi →
      SharedSubtype Γ τ_a τ_c →
      Value.AllLive Γ τ_c →
      τ = .shrBorrow (some β) τ_c →
      Ω' = Ω →
      EvalRv Γ Ω rv τ Ω'
  /-- Rv-SharedBorrow-Loan: borrow a projection from an existing shared loan. -/
  | shrBorrowLoan : ∀ {Γ Ω rv τ Ω' p}
      {α β : Lifetime}
      {τ_l τ_a τ_c π Pi P},
      rv = .shrBorrow (p ++ P) →
      EnvAccess Γ Ω p .immut (.shrLoan (some α) τ_l) π →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      Access Γ τ_l P (.deref β) τ_a Pi →
      SharedSubtype Γ τ_a τ_c →
      Value.AllLive Γ τ_c →
      τ = .shrBorrow (some β) τ_c →
      Ω' = Ω →
      EvalRv Γ Ω rv τ Ω'
  /-- Rv-BoolNeg -/
  | boolNeg : ∀ {Γ Ω rv τ Ω' op},
      rv = .unOp .neg op →
      EvalOp Γ Ω op (.lit .bool) Ω' →
      τ = .lit .bool →
      EvalRv Γ Ω rv τ Ω'
  /-- Rv-U32Add -/
  | u32Add : ∀ {Γ Ω rv τ Ω' op₁ op₂ Ω₁},
      rv = .binOp .add op₁ op₂ →
      EvalOp Γ Ω op₁ (.lit .u32) Ω₁ →
      EvalOp Γ Ω₁ op₂ (.lit .u32) Ω' →
      τ = .lit .u32 →
      EvalRv Γ Ω rv τ Ω'
  /-- Rv-New. The reference names the operand's type plain `τ`; that name is taken by the
      result-type index, so the boxed content type is named `τ_inner`. -/
  | new : ∀ {Γ Ω rv τ Ω' op τ_inner},
      rv = .new op →
      EvalOp Γ Ω op τ_inner Ω' →
      τ = .box τ_inner →
      EvalRv Γ Ω rv τ Ω'

/-! ### DocGen annotations -/
attribute [docRule "Base"] Access.base
attribute [docRule "Deref-Box"] Access.derefBox
attribute [docRule "Deref-MutableBorrow"] Access.derefMutBorrow
attribute [docRule "Deref-SharedBorrow"] Access.derefSharedBorrow
attribute [docRule "Enter-SharedLoan"] Access.enterSharedLoan
attribute [docRule "Enter-MutableLoan"] Access.enterMutableLoan
attribute [docRule "Field-Tuple"] Access.fieldTuple
attribute [docRule "Base"] EnvAccess.base
attribute [docRule "Literal"] Copyable.lit
attribute [docRule "SharedBorrow"] Copyable.shrBorrow
attribute [docRule "Tuple"] Copyable.tuple
attribute [docRule "Loan"] Copyable.shrLoan
attribute [docRule "Literal"] Copy.lit
attribute [docRule "SharedBorrow"] Copy.shrBorrow
attribute [docRule "Tuple"] Copy.tuple
attribute [docRule "SharedLoan"] Copy.shrLoan
attribute [docRule "Move"] EvalOp.move
attribute [docRule "Copy"] EvalOp.copy
attribute [docRule "Literal"] EvalOp.lit
attribute [docRule "Tuple"] EvalOp.tuple
attribute [docRule "Op"] EvalRv.op
attribute [docRule "MutableBorrow"] EvalRv.mutBorrow
attribute [docRule "SharedBorrow-Fresh"] EvalRv.shrBorrowFresh
attribute [docRule "SharedBorrow-Borrow"] EvalRv.shrBorrowBorrow
attribute [docRule "SharedBorrow-Loan"] EvalRv.shrBorrowLoan
attribute [docRule "BoolNeg"] EvalRv.boolNeg
attribute [docRule "U32Add"] EvalRv.u32Add
attribute [docRule "New"] EvalRv.new

end BorrowCheck.BC
