import BorrowCheck.BC.Rvalue

namespace BorrowCheck.BC

/-- Is this value a loan (mutable or shared)? -/
def Value.isLoan : Value → Bool
  | .mutLoan .. | .shrLoan .. => true
  | _ => false

/-- Is this value a borrow (mutable or shared)? -/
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

/-- Is this value copyable? -/
def Value.isCopyable : Value → Bool
  | .lit _ => true
  | .shrBorrow .. => true
  | .shrLoan _ v => v.isCopyable
  | .pair v₁ v₂ => v₁.isCopyable && v₂.isCopyable
  | _ => false

/-- Is this value moveable? -/
def Value.isMoveable : Value → Bool
  | .lit _ => true
  | .pair v₁ v₂ => v₁.isMoveable && v₂.isMoveable
  | .mutBorrow .. => true
  | .shrBorrow .. => true
  | .box _ => true
  | .mutLoan .. => false
  | .shrLoan .. => false
  | .bot _ => true

/-- Is this value assignable? -/
def Value.isAssignable : Value → Bool
  | .lit _ => true
  | .pair v₁ v₂ => v₁.isAssignable && v₂.isAssignable
  | .mutBorrow _ _ _ => true
  | .shrBorrow _ _ _ => true
  | .box v => v.isAssignable
  | .mutLoan .. => false
  | .shrLoan .. => false
  | .bot _ => true

-- TODO: define the Copyable judgement
-- TODO: define the Copy judgement

-- TODO: remove this
/-- Split projections at the last `.loan`, returning the prefix before that marker
    and the suffix after it. -/
def PathElems.splitAtLastLoan? : PathElems → Option (PathElems × PathElems)
  | [] => none
  | p :: ps =>
      match splitAtLastLoan? ps with
      | some (pre, post) => some (p :: pre, post)
      | none =>
          match p with
          | .loan => some ([], ps)
          | _ => none

/-- Split a path at its last `.loan` projection. -/
def Path.splitAtLastLoan? (π : Path) : Option (Path × PathElems) :=
  match π.projs.splitAtLastLoan? with
  | some (pre, post) => some ({ π with projs := pre }, post)
  | none => none

/-- The BC type corresponding to a literal value. -/
def LitVal.toType : LitVal → Value
  | .bool _ => .lit .bool
  | .u32 _ => .lit .u32
  | .i32 _ => .lit .i32

-- TODO: remove the second lifetime context (the "output" lifetime context)
inductive EvalOp : LftCtx → Env → Operand → Value → LftCtx → Env → Prop where
  | move : ∀ {Γ Ω op τ Γ' Ω' p π},
      op = .move p →
      EnvAccess Ω p.toPath .mut τ π →
      τ.isMoveable = true →
      EnvWrite Ω π (.bot τ) Ω' →
      Γ' = Γ →
      EvalOp Γ Ω op τ Γ' Ω'
  | copy : ∀ {Γ Ω op τ Γ' Ω' p π},
      op = .copy p →
      EnvAccess Ω p.toPath .immut τ π →
      τ.isCopyable = true → -- TODO: replace with `⊢ copy tau = tau'` (copy judgement), and use `tau'` in the conclusion
      Ω' = Ω →
      Γ' = Γ →
      EvalOp Γ Ω op τ Γ' Ω'
  | lit : ∀ {Γ Ω op τ Γ' Ω' lv},
      op = .lit lv →
      τ = lv.toType →
      Ω' = Ω →
      Γ' = Γ →
      EvalOp Γ Ω op τ Γ' Ω'
  | pair : ∀ {Γ Ω op τ Γ' Ω' op₁ op₂ τ₁ τ₂ Γ₁ Ω₁},
      op = .pair op₁ op₂ →
      τ = .pair τ₁ τ₂ →
      EvalOp Γ Ω op₁ τ₁ Γ₁ Ω₁ →
      EvalOp Γ₁ Ω₁ op₂ τ₂ Γ' Ω' →
      EvalOp Γ Ω op τ Γ' Ω'

-- TODO: remove the second lifetime context (the "output" lifetime context)
inductive EvalRv : LftCtx → Env → Rvalue → Value → LftCtx → Env → Prop where
  | op : ∀ {Γ Ω rv τ Γ' Ω' o},
      rv = .op o →
      EvalOp Γ Ω o τ Γ' Ω' →
      EvalRv Γ Ω rv τ Γ' Ω'
  | mutBorrow : ∀ {Γ Ω rv τ Γ' Ω' p τ_inner π α},
      rv = .mutBorrow p →
      EnvAccess Ω p.toPath .mut τ_inner π →
      α ∉ Γ.live ∧ α ∉ Γ.dead →
      EnvWrite Ω π (.mutLoan α τ_inner) Ω' →
      τ = .mutBorrow α τ_inner τ_inner →
      Γ' = { Γ with live := Γ.live ∪ {α} } →
      EvalRv Γ Ω rv τ Γ' Ω'
  | shrBorrowFresh : ∀ {Γ Ω rv τ Γ' Ω' p τ_inner π α},
      rv = .shrBorrow p →
      EnvAccess Ω p.toPath .immut τ_inner π →
      α ∉ Γ.live ∧ α ∉ Γ.dead →
      EnvWrite Ω π (.shrLoan α τ_inner) Ω' →
      τ = .shrBorrow α τ_inner τ_inner →
      Γ' = { Γ with live := Γ.live ∪ {α} } →
      EvalRv Γ Ω rv τ Γ' Ω'
  | shrBorrowLoaned : ∀ {Γ Ω rv τ Γ' Ω' p α τ_inner π},
      rv = .shrBorrow p →
      EnvAccess Ω p.toPath .immut (.shrLoan α τ_inner) π →
      τ = .shrBorrow α τ_inner τ_inner →
      Γ' = Γ →
      Ω' = Ω →
      EvalRv Γ Ω rv τ Γ' Ω'
  | shrBorrowLoanedProj : ∀ {Γ Ω rv τ Γ' Ω' p α τ_loan τ_inner π π_loan P},
      rv = .shrBorrow p →
      EnvAccess Ω p.toPath .immut τ_inner π →
      π.splitAtLastLoan? = some (π_loan, P) →
      EnvRead Ω π_loan (.shrLoan α τ_loan) →
      Read τ_loan P τ_inner →
      τ = .shrBorrow α τ_inner τ_inner →
      Γ' = Γ →
      Ω' = Ω →
      EvalRv Γ Ω rv τ Γ' Ω'
  | boolNeg : ∀ {Γ Ω rv τ Γ' Ω' o},
      rv = .unOp .neg o →
      EvalOp Γ Ω o (.lit .bool) Γ' Ω' →
      τ = .lit .bool →
      EvalRv Γ Ω rv τ Γ' Ω'
  | u32Add : ∀ {Γ Ω rv τ Γ' Ω' o₁ o₂ Γ₁ Ω₁},
      rv = .binOp .add o₁ o₂ →
      EvalOp Γ Ω o₁ (.lit .u32) Γ₁ Ω₁ →
      EvalOp Γ₁ Ω₁ o₂ (.lit .u32) Γ' Ω' →
      τ = .lit .u32 →
      EvalRv Γ Ω rv τ Γ' Ω'
  | new : ∀ {Γ Ω rv τ Γ' Ω' o τ_inner},
      rv = .new o →
      EvalOp Γ Ω o τ_inner Γ' Ω' →
      τ = .box τ_inner →
      EvalRv Γ Ω rv τ Γ' Ω'

end BorrowCheck.BC
