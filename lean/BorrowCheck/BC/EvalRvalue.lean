import BorrowCheck.BC.WellFormed
import BorrowCheck.BC.Rvalue
import BorrowCheck.BC.Subtyping
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.BC

/-- Place-projection evaluation `⊢ τ ⟦P⟧ ⇒[k] (τ', Π)`: accessing type `τ` with place
projections `P` under capability `k` yields type `τ'` and path projections `Π`.

Note: `enterSharedLoan` does not consume a place projection (the loan is transparent); it only
records a `loan` path element. The
`08-place.typ` rule figures do not carry a `P ≠ []` premise, so we omit it here as well. -/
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
  /-- PlaceProj-Field-Cons -/
  | fieldCons : ∀ {v τ' υ_f : Value} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {τs υs : List Value} {f : Nat}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .cons T n αs τs υs →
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

def Value.isCopyable (Δ : TyVarCtx) : Value → Prop
  | .lit _ => True
  | .var name => TyVarCopy Δ name
  | .shrBorrow (some _) _ => True
  | .shrBorrow none _ => False
  | .shrLoan _ v => v.isCopyable Δ
  | .tuple vs => ∀ v ∈ vs, v.isCopyable Δ
  | _ => False

abbrev valuesCopyable (Δ : TyVarCtx) (vs : List Value) : Prop :=
  ∀ v ∈ vs, v.isCopyable Δ

mutual

@[typst "vmoveable" [true, true, true]]
def Value.isMoveable (D : DeclCtx) (Δ : TyVarCtx) : Value → Prop
  | .lit _ => True
  | .var name => TyVarMove Δ name
  | .tuple vs => Values.isMoveable D Δ vs
  | .mutBorrow .. => True
  | .shrBorrow .. => True
  | .box _ => True
  -- A loan is moveable exactly when its lifetime is empty: a loan for a non-empty
  -- lifetime records an outstanding borrow, but a loan for `∅` can never be claimed,
  -- so the place simply holds `τ`.
  | .mutLoan α τ => α = none ∧ τ.isMoveable D Δ
  | .shrLoan α τ => α = none ∧ τ.isMoveable D Δ
  -- An ADT is moveable only if it declares a move clause, and then only the
  -- type parameters that the clause selects have to be moveable.
  | .adt T _ τs =>
      ∃ C, (D.lookup T).move = some C ∧
        Values.isMoveableSel D Δ τs C
  -- A constructor application is moveable when all its fields are.
  | .cons _ _ _ _ υs => Values.isMoveable D Δ υs
  | .bot _ => True

def Values.isMoveable (D : DeclCtx) (Δ : TyVarCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.isMoveable D Δ ∧ Values.isMoveable D Δ vs

/-- Moveability of the type parameters selected by a moveability clause.

    The two lists are walked in lockstep. Surplus type parameters (when the value
    carries more arguments than the clause has entries) impose no condition: this
    can only happen outside the well-formed regime, since `TypeDecl.Consistent`
    forces the clause to have one entry per type parameter and `Value.WellFormed`
    forces the arguments to have the declared arity. -/
def Values.isMoveableSel (D : DeclCtx) (Δ : TyVarCtx) :
    List Value → List Bool → Prop
  | [], _ => True
  | _ :: _, [] => True
  | v :: vs, b :: bs =>
      (b = true → v.isMoveable D Δ) ∧ Values.isMoveableSel D Δ vs bs

end

abbrev valuesMoveable (D : DeclCtx) (Δ : TyVarCtx) (vs : List Value) : Prop :=
  ∀ v ∈ vs, v.isMoveable D Δ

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
      {ops : List Operand} {υs : List Value} {τf : List Value} {Ωs : List Env},
      op = .cons T n αs τargs ops →
      τ = .cons T n (αs.map Option.some) τargs υs →
      -- building a constructor application is one of the rules that
      -- *establishes* declaredness, hence the membership premise
      D.Mem T →
      -- and `n` is a real constructor index (this used to be implied by the
      -- partial `fieldTypes` lookup below)
      n < (D.lookup T).constructors.length →
      -- the arguments have the arity declared for `T`, so that the
      -- instantiation `σ` below really substitutes every binder
      (D.lookup T).lifetimes.length = αs.length →
      (D.lookup T).typeVars.length = τargs.length →
      -- and they only mention live lifetimes, as for the borrow rules
      (∀ α ∈ αs, LftLive Γ α) →
      (∀ τ ∈ τargs, Value.AllLive Γ τ) →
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
      (D.lookup T).fieldTypes n (αs.map Option.some) τargs = τf →
      (hlenf : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), Compat D τf[k] υs[k]) →
      EvalOp D Δ Γ Ω op τ Ω'

@[rules "Rvalue evaluation rules", "Rv", typst "jevalrv" [true, true, true, true, true, true, true]]
inductive EvalRv : DeclCtx → TyVarCtx → LftCtx → Env → Rvalue → Value → Env → Prop where
  /-- an operand is an rvalue -/
  | op : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' op},
      rv = .op op →
      EvalOp D Δ Γ Ω op τ Ω' →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-MutableBorrow -/
  | mutBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' p τ_c τ_p π α β},
      rv = .mutBorrow p →
      EnvAccess Γ Ω p .mut τ_c π →
      Compat D τ_p τ_c →
      Value.AllLive Γ τ_p →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      EnvWrite Ω π (.mutLoan (some α) τ_p) Ω' →
      τ = .mutBorrow (some β) τ_p τ_c →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-SharedBorrow-Fresh. The reference writes the accessed type as plain `τ`, but that
      name is occupied here by the judgement's result-type index `τ` (bound via the
      `τ = …` equality premise, per the no-dependent-index convention), so the accessed type
      is named `τ_a`. The loan is created at an intermediate type `τ_l` with `τ_a ≤ τ_l` and
      `τ_l ≤ˢ τ_c` (plain subtyping and shared subtyping do not compose into one step). -/
  | shrBorrowFresh : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' p τ_a τ_l τ_c π α β},
      rv = .shrBorrow p →
      EnvAccess Γ Ω p .noShrDeref τ_a π →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      Subtype D Δ Γ τ_a τ_l →
      SharedSubtype D Δ Γ τ_l τ_c →
      Value.AllLive Γ τ_l →
      Value.AllLive Γ τ_c →
      EnvWrite Ω π (.shrLoan (some α) τ_l) Ω' →
      τ = .shrBorrow (some β) τ_c →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-SharedBorrow-Borrow: extend an existing shared borrow by projections `P`. -/
  | shrBorrowBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' p α β τ_l τ_a τ_c π_b Pi P},
      rv = .shrBorrow (p ++ .deref :: P) →
      EnvAccess Γ Ω p .immut (.shrBorrow (some α) τ_l) π_b →
      LftLive Γ β →
      LftGe Γ (some α) (some β) →
      Access Γ τ_l P (.deref β) τ_a Pi →
      SharedSubtype D Δ Γ τ_a τ_c →
      Value.AllLive Γ τ_c →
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
      Value.AllLive Γ τ_c →
      τ = .shrBorrow (some β) τ_c →
      Ω' = Ω →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-BoolNeg -/
  | boolNeg : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' op},
      rv = .unOp .neg op →
      EvalOp D Δ Γ Ω op (.lit .bool) Ω' →
      τ = .lit .bool →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-U32Add -/
  | u32Add : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' op₁ op₂ Ω₁},
      rv = .binOp .add op₁ op₂ →
      EvalOp D Δ Γ Ω op₁ (.lit .u32) Ω₁ →
      EvalOp D Δ Γ Ω₁ op₂ (.lit .u32) Ω' →
      τ = .lit .u32 →
      EvalRv D Δ Γ Ω rv τ Ω'
  /-- Rv-New. The reference names the operand's type plain `τ`; that name is taken by the
      result-type index, so the boxed content type is named `τ_inner`. -/
  | new : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Ω rv τ Ω' op τ_inner},
      rv = .new op →
      EvalOp D Δ Γ Ω op τ_inner Ω' →
      τ = .box τ_inner →
      EvalRv D Δ Γ Ω rv τ Ω'

/-! ### DocGen annotations -/
attribute [docRule "Base"] Access.base
attribute [docRule "Deref-Box"] Access.derefBox
attribute [docRule "Deref-MutableBorrow"] Access.derefMutBorrow
attribute [docRule "Deref-SharedBorrow"] Access.derefSharedBorrow
attribute [docRule "Enter-SharedLoan"] Access.enterSharedLoan
attribute [docRule "Enter-MutableLoan"] Access.enterMutableLoan
attribute [docRule "Field-Tuple"] Access.fieldTuple
attribute [docRule "Field-Cons"] Access.fieldCons
attribute [docRule "Base"] EnvAccess.base
attribute [docRule "Literal"] Copyable.lit
attribute [docRule "Var"] Copyable.var
attribute [docRule "SharedBorrow"] Copyable.shrBorrow
attribute [docRule "Tuple"] Copyable.tuple
attribute [docRule "Loan"] Copyable.shrLoan
attribute [docRule "Literal"] Copy.lit
attribute [docRule "Var"] Copy.var
attribute [docRule "SharedBorrow"] Copy.shrBorrow
attribute [docRule "Tuple"] Copy.tuple
attribute [docRule "SharedLoan"] Copy.shrLoan
attribute [docRule "Move"] EvalOp.move
attribute [docRule "Copy"] EvalOp.copy
attribute [docRule "Literal"] EvalOp.lit
attribute [docRule "Tuple"] EvalOp.tuple
attribute [docRule "Cons"] EvalOp.cons
attribute [docRule "Op"] EvalRv.op
attribute [docRule "MutableBorrow"] EvalRv.mutBorrow
attribute [docRule "SharedBorrow-Fresh"] EvalRv.shrBorrowFresh
attribute [docRule "SharedBorrow-Borrow"] EvalRv.shrBorrowBorrow
attribute [docRule "SharedBorrow-Loan"] EvalRv.shrBorrowLoan
attribute [docRule "BoolNeg"] EvalRv.boolNeg
attribute [docRule "U32Add"] EvalRv.u32Add
attribute [docRule "New"] EvalRv.new

end BorrowCheck.BC
