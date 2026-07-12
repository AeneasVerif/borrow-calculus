import BorrowCheck.BC.Rvalue
import BorrowCheck.BC.Compatibility

namespace BorrowCheck.BC

inductive Access : Value → List Proj → Capa → Value → PathElems → Prop where
  | base : ∀ {v v' : Value} {ps : List Proj} {ps' : PathElems} {k : Capa},
      ps = [] →
      v' = v →
      ps' = [] →
      Access v ps k v' ps'
  | derefBox : ∀ {v v' t : Value} {ps P : List Proj} {ps' P' : PathElems} {k : Capa},
      v = .box t →
      ps = Proj.deref :: P →
      ps' = PathElem.deref :: P' →
      Access t P k v' P' →
      Access v ps k v' ps'
  | derefMutBorrow : ∀ {v v' : Value} {α : Lifetime} {promise cur : Value} {ps P : List Proj} {ps' P' : PathElems} {k : Capa},
      v = .mutBorrow α promise cur →
      ps = Proj.deref :: P →
      ps' = PathElem.deref :: P' →
      Access cur P k v' P' →
      Access v ps k v' ps'
  | derefShrBorrow : ∀ {v v' promise cur : Value} {α : Lifetime} {ps P : List Proj} {ps' P' : PathElems},
      v = .shrBorrow α promise cur →
      ps = Proj.deref :: P →
      ps' = PathElem.deref :: P' →
      Access cur P .immut v' P' →
      Access v ps .immut v' ps'
  | shrLoan : ∀ {v v' τ : Value} {α : Lifetime} {ps P : List Proj} {ps' P' : PathElems},
      v = .shrLoan α τ →
      P ≠ [] →
      ps = P →
      ps' = PathElem.loan :: P' →
      Access τ P .immut v' P' →
      Access v ps .immut v' ps'
  | fieldFst : ∀ {v v' t₁ t₂ : Value} {ps P : List Proj} {ps' P' : PathElems} {k : Capa},
      v = .pair t₁ t₂ →
      ps = Proj.fst :: P →
      ps' = PathElem.fst :: P' →
      Access t₁ P k v' P' →
      Access v ps k v' ps'
  | fieldSnd : ∀ {v v' t₁ t₂ : Value} {ps P : List Proj} {ps' P' : PathElems} {k : Capa},
      v = .pair t₁ t₂ →
      ps = Proj.snd :: P →
      ps' = PathElem.snd :: P' →
      Access t₂ P k v' P' →
      Access v ps k v' ps'

inductive EnvAccess (env : Env) (place : Place) (k : Capa) (v : Value) (path : Path) : Prop where
  | base : ∀ {i : Nat} {t : Value} {P' : PathElems},
      env.findVarPos place.var = some i →
      env.lookup i = some t →
      Access t place.elems k v P' →
      path = ⟨i, P'⟩ →
      EnvAccess env place k v path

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

/-- Is this value copyable? -/
@[simp]
def Value.isCopyable : Value → Bool
  | .lit _ => true
  | .shrBorrow .. => true
  | .shrLoan _ v => v.isCopyable
  | .pair v₁ v₂ => v₁.isCopyable && v₂.isCopyable
  | _ => false

/-- Is this value moveable? -/
@[simp]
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
@[simp]
def Value.isAssignable : Value → Bool
  | .lit _ => true
  | .pair v₁ v₂ => v₁.isAssignable && v₂.isAssignable
  | .mutBorrow _ _ _ => true
  | .shrBorrow _ _ _ => true
  | .box v => v.isAssignable
  | .mutLoan .. => false
  | .shrLoan .. => false
  | .bot _ => true

inductive Copyable : Value → Prop where
  | lit : ∀ {v : Value} {l : Literal}, v = .lit l → Copyable v
  | shrBorrow : ∀ {v : Value} {α : Lifetime} {p c : Value}, v = .shrBorrow α p c → Copyable v
  | pair : ∀ {v v₁ v₂ : Value}, v = .pair v₁ v₂ → Copyable v₁ → Copyable v₂ → Copyable v
  | shrLoan : ∀ {v : Value} {α : Lifetime} {t : Value}, v = .shrLoan α t → Copyable t → Copyable v

inductive Copy : Value → Value → Prop where
  | lit : ∀ {v v' : Value} {l : Literal}, v = .lit l → v' = .lit l → Copy v v'
  | shrBorrow : ∀ {v v' : Value} {α : Lifetime} {p c : Value},
      v = .shrBorrow α p c → v' = .shrBorrow α p c → Copy v v'
  | pair : ∀ {v v' v₁ v₂ v₁' v₂' : Value},
      v = .pair v₁ v₂ → v' = .pair v₁' v₂' → Copy v₁ v₁' → Copy v₂ v₂' → Copy v v'
  | shrLoan : ∀ {v v' : Value} {α : Lifetime} {t : Value},
      v = .shrLoan α t → Copy t v' → Copy v v'

theorem Copy.implies_isCopyable (v v' : Value) (h : Copy v v') :
    v.isCopyable := by
    revert v' h
    induction v <;> intro v h <;> cases h <;> simp [Value.isCopyable] <;> grind

/-- The BC type corresponding to a literal value. -/
def LitVal.toType : LitVal → Value
  | .bool _ => .lit .bool
  | .u32 _ => .lit .u32
  | .i32 _ => .lit .i32

inductive EvalOp : LftCtx → Env → Operand → Value → Env → Prop where
  | move : ∀ {Γ Ω op τ Ω' p π},
      op = .move p →
      EnvAccess Ω p .mut τ π →
      τ.isMoveable = true →
      EnvWrite Ω π (.bot τ) Ω' →
      EvalOp Γ Ω op τ Ω'
  | copy : ∀ {Γ Ω op τ τ' Ω' p π},
      op = .copy p →
      EnvAccess Ω p .immut τ π →
      Copy τ τ' →
      Ω' = Ω →
      EvalOp Γ Ω op τ' Ω'
  | lit : ∀ {Γ Ω op τ Ω' lv},
      op = .lit lv →
      τ = lv.toType →
      Ω' = Ω →
      EvalOp Γ Ω op τ Ω'
  | pair : ∀ {Γ Ω op τ Ω' op₁ op₂ τ₁ τ₂ Ω₁},
      op = .pair op₁ op₂ →
      τ = .pair τ₁ τ₂ →
      EvalOp Γ Ω op₁ τ₁ Ω₁ →
      EvalOp Γ Ω₁ op₂ τ₂ Ω' →
      EvalOp Γ Ω op τ Ω'

/-- Recursively strip shared loans from a value. -/
def Value.stripSharedLoans (v : Value) : Value :=
  match v with
  | .lit _ | .bot _ => v
  | .shrLoan _ t => t.stripSharedLoans
  | .pair v₁ v₂ => .pair v₁.stripSharedLoans v₂.stripSharedLoans
  | .mutBorrow α τ_p τ_c => .mutBorrow α τ_p τ_c.stripSharedLoans
  | .shrBorrow α τ_p τ_c => .shrBorrow α τ_p τ_c.stripSharedLoans
  | .mutLoan α τ => .mutLoan α τ.stripSharedLoans
  | .box v => .box v.stripSharedLoans

inductive EvalRv : LftCtx → Env → Rvalue → Value → Env → Prop where
  | op : ∀ {Γ Ω rv τ Ω' o},
      rv = .op o →
      EvalOp Γ Ω o τ Ω' →
      EvalRv Γ Ω rv τ Ω'
  | mutBorrow : ∀ {Γ Ω rv τ Ω' p τ_c τ_p π α β},
      rv = .mutBorrow p →
      EnvAccess Ω p .mut τ_c π →
      Compat τ_p τ_c →
      LftLive Γ α →
      LftGe Γ α β →
      EnvWrite Ω π (.mutLoan α τ_p) Ω' →
      τ = .mutBorrow β τ_p τ_c →
      EvalRv Γ Ω rv τ Ω'
  | shrBorrowFresh : ∀ {Γ Ω rv τ Ω' p τ_c τ'_c π α β},
      rv = .shrBorrow p →
      EnvAccess Ω p .immut τ_c π →
      τ_c.stripSharedLoans = τ'_c.stripSharedLoans →
      LftLive Γ α →
      LftGe Γ α β →
      EnvWrite Ω π (.shrLoan α τ_c) Ω' →
      τ = .shrBorrow β τ'_c τ'_c →
      EvalRv Γ Ω rv τ Ω'
  | shrBorrowLoaned : ∀ {Γ Ω rv τ Ω' p α τ_c τ'_c π β},
      rv = .shrBorrow p →
      EnvAccess Ω p .immut (.shrLoan α τ_c) π →
      τ_c.stripSharedLoans = τ'_c.stripSharedLoans →
      LftLe Γ α β →
      τ = .shrBorrow β τ'_c τ'_c →
      Ω' = Ω →
      EvalRv Γ Ω rv τ Ω'
  | boolNeg : ∀ {Γ Ω rv τ Ω' o},
      rv = .unOp .neg o →
      EvalOp Γ Ω o (.lit .bool) Ω' →
      τ = .lit .bool →
      EvalRv Γ Ω rv τ Ω'
  | u32Add : ∀ {Γ Ω rv τ Ω' o₁ o₂ Ω₁},
      rv = .binOp .add o₁ o₂ →
      EvalOp Γ Ω o₁ (.lit .u32) Ω₁ →
      EvalOp Γ Ω₁ o₂ (.lit .u32) Ω' →
      τ = .lit .u32 →
      EvalRv Γ Ω rv τ Ω'
  | new : ∀ {Γ Ω rv τ Ω' o τ_inner},
      rv = .new o →
      EvalOp Γ Ω o τ_inner Ω' →
      τ = .box τ_inner →
      EvalRv Γ Ω rv τ Ω'

end BorrowCheck.BC
