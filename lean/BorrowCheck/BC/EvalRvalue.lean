import BorrowCheck.BC.Rvalue
import BorrowCheck.BC.Subtyping
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.BC

/-- Place-projection evaluation `⊢ τ ⟦P⟧ ⇒[k] (τ', Π)`: accessing type `τ` with place
projections `P` under capability `k` yields type `τ'` and path projections `Π`.

Note: the shared-loan rules (`readSharedLoan`, `selectSharedLoan`) do not consume a place
projection (the loan is transparent); they only record a `loan` path element. The
`07-place.typ` rule figures do not carry a `P ≠ []` premise, so we omit it here as well. -/
@[rules "Place evaluation rules", "PlaceProj"]
inductive Access : Value → List Proj → Capa → Value → PathElems → Prop where
  /-- PlaceProj-Base -/
  | base : ∀ {τ τ' : Value} {ps : List Proj} {ps' : PathElems} {k : Capa},
      ps = [] →
      τ' = τ →
      ps' = [] →
      (k = .mut ∨ k = .read ∨ k = .shared none) →
      Access τ ps k τ' ps'
  /-- PlaceProj-Deref-Box -/
  | derefBox : ∀ {v τ' τ : Value} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .box τ →
      ps = Proj.deref :: P →
      ps' = PathElem.deref :: Pi →
      Access τ P k τ' Pi →
      Access v ps k τ' ps'
  /-- PlaceProj-Deref-MutableBorrow -/
  | derefMutBorrow : ∀ {v τ' : Value} {α : Lifetime} {τ_p τ_cur : Value} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .mutBorrow α τ_p τ_cur →
      ps = Proj.deref :: P →
      ps' = PathElem.deref :: Pi →
      Access τ_cur P k τ' Pi →
      Access v ps k τ' ps'
  /-- PlaceProj-Read-SharedBorrow (read capability only) -/
  | readSharedBorrow : ∀ {v τ' τ : Value} {α : Lifetime} {ps P : List Proj} {ps' Pi : PathElems},
      v = .shrBorrow α τ →
      ps = Proj.deref :: P →
      ps' = PathElem.deref :: Pi →
      Access τ P .read τ' Pi →
      Access v ps .read τ' ps'
  /-- PlaceProj-Read-SharedLoan (transparent for any non-mut capability) -/
  | readSharedLoan : ∀ {v τ' τ : Value} {α : Lifetime} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .shrLoan α τ →
      k ≠ .mut →
      ps = P →
      ps' = PathElem.loan :: Pi →
      Access τ P k τ' Pi →
      Access v ps k τ' ps'
  /-- PlaceProj-Deref-SharedBorrow (shared capability, borrow lifetime unrelated) -/
  | derefSharedBorrow : ∀ {v τ' τ : Value} {α β : Lifetime} {ps P : List Proj} {ps' Pi : PathElems},
      v = .shrBorrow β τ →
      ps = Proj.deref :: P →
      ps' = PathElem.deref :: Pi →
      Access τ P (.shared (some α)) τ' Pi →
      Access v ps (.shared (some α)) τ' ps'
  /-- PlaceProj-Select-SharedBorrow (shared capability, borrow lifetime matches; recurse with `read`) -/
  | selectSharedBorrow : ∀ {v τ' τ : Value} {α : Lifetime} {ps P : List Proj} {ps' Pi : PathElems},
      v = .shrBorrow α τ →
      ps = Proj.deref :: P →
      ps' = PathElem.deref :: Pi →
      Access τ P .read τ' Pi →
      Access v ps (.shared (some α)) τ' ps'
  /-- PlaceProj-Select-SharedLoan (shared capability, loan lifetime matches; reset to none) -/
  | selectSharedLoan : ∀ {v τ' τ : Value} {α : Lifetime} {ps P : List Proj} {ps' Pi : PathElems},
      v = .shrLoan α τ →
      ps = P →
      ps' = PathElem.loan :: Pi →
      Access τ P (.shared none) τ' Pi →
      Access v ps (.shared (some α)) τ' ps'
  /-- PlaceProj-Field-Tuple (first component) -/
  | fieldFst : ∀ {v τ' τ₁ τ₂ : Value} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .pair τ₁ τ₂ →
      ps = Proj.fst :: P →
      ps' = PathElem.fst :: Pi →
      Access τ₁ P k τ' Pi →
      Access v ps k τ' ps'
  /-- PlaceProj-Field-Tuple (second component) -/
  | fieldSnd : ∀ {v τ' τ₁ τ₂ : Value} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .pair τ₁ τ₂ →
      ps = Proj.snd :: P →
      ps' = PathElem.snd :: Pi →
      Access τ₂ P k τ' Pi →
      Access v ps k τ' ps'

/-- Place evaluation `Ω ⊢ p ⇒[k] (τ, π)`. -/
@[rules_ext Access "Place"]
inductive EnvAccess (Ω : Env) (place : Place) (k : Capa) (τ' : Value) (path : Path) : Prop where
  | base : ∀ {i : Nat} {τ : Value} {Pi : PathElems},
      Ω.findVarPos place.var = some i →
      Ω.lookup i = some τ →
      Access τ place.elems k τ' Pi →
      path = ⟨i, Pi⟩ →
      EnvAccess Ω place k τ' path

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
  | .shrBorrow _ _ => true
  | .box v => v.isAssignable
  | .mutLoan .. => false
  | .shrLoan .. => false
  | .bot _ => true

@[rules "Copyable types", "Copyable"]
inductive Copyable : Value → Prop where
  | lit : ∀ {v : Value} {l : Literal.Ty}, v = .lit l → Copyable v
  | shrBorrow : ∀ {v : Value} {α : Lifetime} {τ : Value}, v = .shrBorrow α τ → Copyable v
  | pair : ∀ {v τ₁ τ₂ : Value}, v = .pair τ₁ τ₂ → Copyable τ₁ → Copyable τ₂ → Copyable v
  | shrLoan : ∀ {v : Value} {α : Lifetime} {τ : Value}, v = .shrLoan α τ → Copyable τ → Copyable v

@[rules "Copy rules", "Copy"]
inductive Copy : Value → Value → Prop where
  | lit : ∀ {v v' : Value} {l : Literal.Ty}, v = .lit l → v' = .lit l → Copy v v'
  | shrBorrow : ∀ {v v' : Value} {α : Lifetime} {τ : Value},
      v = .shrBorrow α τ → v' = .shrBorrow α τ → Copy v v'
  | pair : ∀ {v v' τ₁ τ₂ τ₁' τ₂' : Value},
      v = .pair τ₁ τ₂ → v' = .pair τ₁' τ₂' → Copy τ₁ τ₁' → Copy τ₂ τ₂' → Copy v v'
  | shrLoan : ∀ {v v' : Value} {α : Lifetime} {τ : Value},
      v = .shrLoan α τ → Copy τ v' → Copy v v'

theorem Copy.implies_isCopyable (v v' : Value) (h : Copy v v') :
    v.isCopyable := by
    revert v' h
    induction v <;> intro v h <;> cases h <;> simp [Value.isCopyable] <;> grind

@[rules "Operand evaluation rules", "Op"]
inductive EvalOp : LftCtx → Env → Operand → Value → Env → Prop where
  /-- Op-Move -/
  | move : ∀ {Γ Ω op τ Ω' p π},
      op = .move p →
      EnvAccess Ω p .mut τ π →
      τ.isMoveable = true →
      EnvWrite Ω π (.bot τ) Ω' →
      EvalOp Γ Ω op τ Ω'
  /-- Op-Copy (read capability) -/
  | copy : ∀ {Γ Ω op τ τ' Ω' p π},
      op = .copy p →
      EnvAccess Ω p .read τ π →
      Copy τ τ' →
      Ω' = Ω →
      EvalOp Γ Ω op τ' Ω'
  /-- Op-Literal -/
  | lit : ∀ {Γ Ω op τ Ω' lv},
      op = .lit lv →
      τ = lv.toType →
      Ω' = Ω →
      EvalOp Γ Ω op τ Ω'
  /-- Op-Tuple -/
  | pair : ∀ {Γ Ω op τ Ω' op₁ op₂ τ₁ τ₂ Ω₁},
      op = .pair op₁ op₂ →
      τ = .pair τ₁ τ₂ →
      EvalOp Γ Ω op₁ τ₁ Ω₁ →
      EvalOp Γ Ω₁ op₂ τ₂ Ω' →
      EvalOp Γ Ω op τ Ω'

@[rules "Rvalue evaluation rules", "Rv"]
inductive EvalRv : LftCtx → Env → Rvalue → Value → Env → Prop where
  /-- an operand is an rvalue -/
  | op : ∀ {Γ Ω rv τ Ω' o},
      rv = .op o →
      EvalOp Γ Ω o τ Ω' →
      EvalRv Γ Ω rv τ Ω'
  /-- Rv-MutableBorrow -/
  | mutBorrow : ∀ {Γ Ω rv τ Ω' p τ_c τ_p π α β},
      rv = .mutBorrow p →
      EnvAccess Ω p .mut τ_c π →
      Compat τ_p τ_c →
      LftLive Γ α →
      LftGe Γ α β →
      EnvWrite Ω π (.mutLoan α τ_p) Ω' →
      τ = .mutBorrow β τ_p τ_c →
      EvalRv Γ Ω rv τ Ω'
  /-- Rv-SharedBorrow-Fresh -/
  | shrBorrowFresh : ∀ {Γ Ω rv τ Ω' p τ_a τ_c π α β},
      rv = .shrBorrow p →
      EnvAccess Ω p (.shared none) τ_a π →
      LftLive Γ α →
      LftGe Γ α β →
      SharedSubtype Γ τ_a τ_c →
      EnvWrite Ω π (.shrLoan α τ_a) Ω' →
      τ = .shrBorrow β τ_c →
      EvalRv Γ Ω rv τ Ω'
  /-- Rv-SharedBorrow-Loaned -/
  | shrBorrowLoaned : ∀ {Γ Ω rv τ Ω' p α τ_a τ_c π β},
      rv = .shrBorrow p →
      EnvAccess Ω p (.shared (some α)) τ_a π →
      LftGe Γ α β →
      SharedSubtype Γ τ_a τ_c →
      τ = .shrBorrow β τ_c →
      Ω' = Ω →
      EvalRv Γ Ω rv τ Ω'
  /-- Rv-BoolNeg -/
  | boolNeg : ∀ {Γ Ω rv τ Ω' o},
      rv = .unOp .neg o →
      EvalOp Γ Ω o (.lit .bool) Ω' →
      τ = .lit .bool →
      EvalRv Γ Ω rv τ Ω'
  /-- Rv-U32Add -/
  | u32Add : ∀ {Γ Ω rv τ Ω' o₁ o₂ Ω₁},
      rv = .binOp .add o₁ o₂ →
      EvalOp Γ Ω o₁ (.lit .u32) Ω₁ →
      EvalOp Γ Ω₁ o₂ (.lit .u32) Ω' →
      τ = .lit .u32 →
      EvalRv Γ Ω rv τ Ω'
  /-- Rv-New -/
  | new : ∀ {Γ Ω rv τ Ω' o τ_inner},
      rv = .new o →
      EvalOp Γ Ω o τ_inner Ω' →
      τ = .box τ_inner →
      EvalRv Γ Ω rv τ Ω'

end BorrowCheck.BC
