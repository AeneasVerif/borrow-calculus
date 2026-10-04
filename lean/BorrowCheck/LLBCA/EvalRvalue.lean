/-
  BorrowCheck.LLBCA.EvalRvalue — Operand and rvalue evaluation for LLBC^α

  Unlike BC (whose evaluation produces *types*), LLBC^α evaluation produces *values*: the
  environment `Ω` holds LLBC^α values, and operand/rvalue evaluation yields an LLBC^α value.
  Explicit BC comparisons use the total conversion `v.toBC`. Shared subtyping
  remains its own judgement and need not coincide with conversion-based typing.
-/
module

public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.Overwritable
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.Compatibility
public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftGe Operand Rvalue BinOp UnOp)

/-! ### Loan freshness

A loan identifier is *fresh* for an environment when it does not occur anywhere in it. -/

/-- `ℓ` is fresh for `Ω`: it occurs in no binding of `Ω`. -/
@[typst "efresh" [true, true] false]
def Env.FreshLoan (Ω : Env) (ℓ : LoanId) : Prop :=
  ℓ ∉ Ω.loans

/-! ### Structural value predicates

`moveable` inspects concrete and retained payloads while keeping mutable-borrow,
shared-borrow, reserved-borrow, cyclic-borrow, and box boundaries opaque.
A shared loan must have an empty lifetime and no shared
borrowers in the environment. It is the LLBC^α counterpart of BC's
`Value.isMoveable`, but it reads a type variable value through the concrete value it
carries rather than through the `Move` constraint, which BC has no access to. -/

@[rules "LLBCα moveability rules", "Moveable", typst "pamoveable" [true, true, true, true] false]
inductive Moveable : BC.DeclCtx → TyVarCtx → Env → Value → Prop where
  /-- Moveable-Literal -/
  | lit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {q : Option (SymbolId × Bool)} {lv : Literal},
      v = .lit q lv → Moveable D Δ Ω v
  /-- Moveable-Var: an LLBCα type variable value carries the concrete value it
      stands for, so moveability looks at that value rather than at the `Move`
      constraint (which is all BC has access to). -/
  | var : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v v_inner : Value}
      {name : String},
      v = .var name v_inner →
      Moveable D Δ Ω v_inner →
      Moveable D Δ Ω v
  /-- Moveable-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value} {vs : List Value},
      v = .tuple vs →
      (∀ w ∈ vs, Moveable D Δ Ω w) →
      Moveable D Δ Ω v
  /-- Moveable-Adt -/
  | adt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value} {T : String}
      {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
      {τs : List BC.Value} {vs : List Value},
      v = .adt T n cons αs? τs vs →
      (∀ w ∈ vs, Moveable D Δ Ω w) →
      Moveable D Δ Ω v
  /-- Moveable-MutableBorrow -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v v_c : Value}
      {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p v_c → Moveable D Δ Ω v
  /-- Moveable-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {α : Option Lifetime} {τ_p τ_c : BC.Value} {v? : Option Value},
      v = .deadMutBorrow α τ_p τ_c v? →
      (∀ w, v? = some w → Moveable D Δ Ω w) →
      Moveable D Δ Ω v
  /-- Moveable-CyclicMutableBorrow: the borrow boundary remains opaque. -/
  | cyclicMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v v_c : Value}
      {ℓ : LoanId} {β : Option Lifetime} {τ_p τ_c : BC.Value},
      v = .cyclicMutBorrow ℓ β τ_p τ_c v_c → Moveable D Δ Ω v
  /-- Moveable-SharedBorrow -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {ℓ : LoanId} {P : Projs} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value},
      v = .shrBorrow ℓ P α₀ τ₀ α τ → Moveable D Δ Ω v
  /-- Moveable-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {α : Option Lifetime} {τ : BC.Value} {v? : Option Value},
      v = .deadShrBorrow α τ v? →
      (∀ w, v? = some w → Moveable D Δ Ω w) →
      Moveable D Δ Ω v
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
      {τ_p τ_f : BC.Value} {τs : List BC.Value},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f → Moveable D Δ Ω v
  | activatedResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
      {v v_b : Value} {α β : Option Lifetime} {τ_p τ_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      Moveable D Δ Ω v_b → Moveable D Δ Ω v
  | cyclicResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f τ_p : BC.Value} {τs : List BC.Value},
      v = .cyclicResBorrow ℓ β₀ β τ_f τ_p τs → Moveable D Δ Ω v
  | activatedResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
      {v v_l : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      Moveable D Δ Ω v_l → Moveable D Δ Ω v
  /-- Moveable-Box -/
  | box : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v v_inner : Value},
      v = .box v_inner → Moveable D Δ Ω v
  /-- Moveable-Bottom -/
  | bot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {v? : Option Value} {τ : BC.Value},
      v = .bot v? τ →
      (∀ w, v? = some w → Moveable D Δ Ω w) →
      Moveable D Δ Ω v
  /-- Moveable-FakeMutableLoan: the lifetime must be empty and the retained
      payload must itself be moveable. -/
  | fakeMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v v_inner : Value}
      {α : Option Lifetime},
      v = .fakeMutLoan α v_inner →
      α = none →
      Moveable D Δ Ω v_inner →
      Moveable D Δ Ω v
  /-- Moveable-CyclicMutableLoan: a cyclic mutable loan stores no value — the
      value that belongs at its place lives in the matching cyclic mutable
      borrow, so moveability has to look there. To keep the judgement well
      founded in the presence of a genuine cycle, the loan is first replaced by a
      bottom in the environment, so every such step strictly decreases the number
      of cyclic mutable loans. -/
  | cyclicMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω Ω' : Env}
      {v v_c : Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
      {β_b : Option Lifetime}
      {τ_f τ_p τ_c : BC.Value} {τs : List BC.Value} {π_l π_b : Path},
      v = .cyclicMutLoan vis ℓ α τ_f τs →
      α = none →
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ α τ_f τs) →
      EnvWrite Ω π_l (.bot none τ_f) Ω' →
      EnvRead Ω' π_b (.cyclicMutBorrow ℓ β_b τ_p τ_c v_c) →
      Moveable D Δ Ω' v_c →
      Moveable D Δ Ω v
  /-- Moveable-SharedLoan -/
  | shrLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v v_inner : Value}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan vis ℓ α v_inner →
      α = none →
      Ω.NoSharedBorrowFor ℓ →
      Moveable D Δ Ω v_inner →
      Moveable D Δ Ω v
  | ifThenElse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
      {source v : Value} {s : SymbolId} {b : Bool} {τ : BC.Value},
      source = .ifThenElse s b v τ →
      Moveable D Δ Ω v →
      Moveable D Δ Ω source

/-- A concrete mutable loan and a virtual mutable loan are never moveable: the
    former always carries a non-empty lifetime, the latter hides a value that is
    still owed to a borrow. There is deliberately no rule for either. -/
abbrev valuesMoveable (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) (vs : List Value) : Prop :=
  ∀ v ∈ vs, Moveable D Δ Ω v

/-! ### Copy -/

@[rules "Copy rules", "Copy", typst "jacopy" [true, true, true, true, true, true]]
inductive Copy : BC.DeclCtx → TyVarCtx → LftCtx → SymbolFacts → Value → Value → Prop where
  /-- Copy-Var -/
  | var : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts}
      {v v' v_inner v'_inner : Value}
      {name : String},
      v = .var name v_inner →
      v' = .var name v'_inner →
      TyVarCopy Δ name →
      Copy D Δ Γ S v_inner v'_inner →
      Copy D Δ Γ S v v'
  /-- Copy-Literal -/
  | lit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts}
      {v v' : Value} {q : Option (SymbolId × Bool)} {lv : Literal},
      v = .lit q lv → v' = .lit q lv → Copy D Δ Γ S v v'
  | literalValue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts}
      {v v' : Value} {q q' : Option (SymbolId × Bool)} {lit : BC.Literal.Val}
      {transparent transparent' vis vis' : Bool} {s : SymbolId},
      v = .lit q ⟨transparent, lit⟩ →
      v' = .lit q' ⟨transparent', lit⟩ →
      ((q = none ∧ q' = none) ∨
        (q = some (s, vis) ∧ q' = some (s, vis'))) →
      Copy D Δ Γ S v v'
  /-- Copy-SharedBorrow -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts} {v v' : Value}
      {ℓ : LoanId} {P : Projs} {α₀ β : Lifetime}
      {α : Option Lifetime} {τ₀ τ τ' : BC.Value},
      v = .shrBorrow ℓ P α₀ τ₀ α τ →
      v' = .shrBorrow ℓ P β τ' (some β) τ' →
      ResolvedSharedSubtype D Δ.toBC Γ S τ₀ τ' →
      LftGe Γ α₀ β →
      BC.Value.WellFormed D Δ.toBC τ' →
      Copy D Δ Γ S v v'
  /-- Copy-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts} {v v' : Value}
      {vs vs' : List Value},
      v = .tuple vs →
      v' = .tuple vs' →
      (hlen : vs.length = vs'.length) →
      (∀ i (hi : i < vs.length),
        Copy D Δ Γ S vs[i] vs'[i]) →
      Copy D Δ Γ S v v'
  /-- Copy-SharedLoan -/
  | shrLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts} {v v' v_inner : Value}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan vis ℓ α v_inner → Copy D Δ Γ S v_inner v' → Copy D Δ Γ S v v'
  | virtualMutLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts} {v v' v_inner : Value}
      {α₀ α : Lifetime} {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      Copy D Δ Γ S v_inner v' → Copy D Δ Γ S v v'
  | fakeMutLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts} {v v' v_inner : Value}
      {α : Option Lifetime},
      v = .fakeMutLoan α v_inner →
      Copy D Δ Γ S v_inner v' → Copy D Δ Γ S v v'
  | deadMutBorrowSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts} {v v' v_inner : Value}
      {α : Option Lifetime} {τ_p τ_c : BC.Value},
      v = .deadMutBorrow α τ_p τ_c (some v_inner) →
      Copy D Δ Γ S v_inner v' → Copy D Δ Γ S v v'
  | deadShrBorrowSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts} {v v' v_inner : Value}
      {α : Option Lifetime} {τ : BC.Value},
      v = .deadShrBorrow α τ (some v_inner) →
      Copy D Δ Γ S v_inner v' → Copy D Δ Γ S v v'
  | activatedResBorrowSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts}
      {v v' v_b : Value} {α β : Option Lifetime} {τ_p τ_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      Copy D Δ Γ S v_b v' → Copy D Δ Γ S v v'
  | activatedResLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts}
      {v v' v_l : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      Copy D Δ Γ S v_l v' → Copy D Δ Γ S v v'
  | botSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts} {v v' v_inner : Value}
      {τ : BC.Value},
      v = .bot (some v_inner) τ → Copy D Δ Γ S v_inner v' → Copy D Δ Γ S v v'
  | symbolicElim : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts}
      {v v' : Value} {s : SymbolId} {vis : Bool} {v_lit v'_lit : Literal},
      v = .lit (some (s, vis)) v_lit →
      v' = .lit none v'_lit →
      Copy D Δ Γ S (.lit none v_lit) (.lit none v'_lit) →
      Copy D Δ Γ S v v'
  | ifThenElseSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts}
      {source v v' : Value} {s : SymbolId} {b : Bool} {τ : BC.Value},
      source = .ifThenElse s b v τ →
      Copy D Δ Γ S v v' →
      Copy D Δ Γ S source v'
  | ifThenElse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts}
      {source target v v' : Value} {s : SymbolId} {b : Bool} {τ τ' : BC.Value},
      source = .ifThenElse s b v τ →
      target = .ifThenElse s b v' τ' →
      Copy D Δ Γ S v v' →
      BC.Compat D τ τ' →
      BC.Value.AllValidLifetimes Γ τ' →
      Copy D Δ Γ S source target
  /-- Copy-IfThenElse-Known-Intro -/
  | ifThenElseKnownIntro : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts}
      {v v' target : Value} {s : SymbolId} {b : Bool} {τ' : BC.Value},
      target = .ifThenElse s b v' τ' →
      SymbolFacts.guard S s = some b →
      Copy D Δ Γ S v v' →
      BC.Compat D v'.toBC τ' →
      BC.Value.WellFormed D Δ.toBC τ' →
      BC.Value.AllValidLifetimes Γ τ' →
      Copy D Δ Γ S v target

/-! ### Operand evaluation

`Γ, Ω ⊢ op ⇓ (v, Ω')`. -/

@[rules "Operand evaluation rules", "Op", typst "jevalop" [true, true, true, true, true, true, true, true]]
inductive EvalOp :
    BC.DeclCtx → TyVarCtx → LftCtx → SymbolFacts → Env → Operand → Value → Env → Prop where
  /-- Op-Move -/
  | move : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {S : SymbolFacts} {Γ Ω op v Ω' p π τ_bot},
      op = .move p →
      Place Γ Ω p .mut v π →
      Moveable D Δ Ω v →
      BC.Compat D v.toBC τ_bot →
      EnvWrite Ω π (.bot none τ_bot) Ω' →
      EvalOp D Δ Γ S Ω op v Ω'
  /-- Op-Copy (read capability) -/
  | copy : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {S : SymbolFacts} {Γ Ω op v v' Ω' p π},
      op = .copy p →
      Place Γ Ω p .immut v π →
      Copy D Δ Γ S v v' →
      Ω' = Ω →
      EvalOp D Δ Γ S Ω op v' Ω'
  /-- Op-Literal -/
  | lit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {S : SymbolFacts} {Γ Ω op v Ω' lv},
      op = .lit lv →
      v = .lit none ⟨false, lv⟩ →
      Ω' = Ω →
      EvalOp D Δ Γ S Ω op v Ω'
  | literalValue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {S : SymbolFacts} {Γ Ω op v Ω'}
      {lit : BC.Literal.Val},
      op = .lit lit →
      v = .lit none ⟨true, lit⟩ →
      Ω' = Ω →
      EvalOp D Δ Γ S Ω op v Ω'
  /-- Op-Tuple. Previously evaluated components are held in anonymous
      bindings while later components are evaluated. -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {S : SymbolFacts} {Γ Ω op v Ω'} {ops : List Operand}
      {vs : List Value} {Ωs : List Env},
      op = .tuple ops →
      v = .tuple vs →
      (henvs : Ωs.length = ops.length + 1) →
      Ωs[0] = Ω →
      Ωs[ops.length] = Ω' →
      (hvalues : vs.length = ops.length) →
      (∀ i (hi : i < ops.length),
        EvalOp D Δ Γ S
          (Env.consAnonList (vs.take i).reverse
            Ωs[i])
          ops[i]
          vs[i]
          (Env.consAnonList (vs.take i).reverse
            Ωs[i + 1])) →
      EvalOp D Δ Γ S Ω op v Ω'
  /-- Op-Cons. As for tuples, previously evaluated fields are held in
      anonymous bindings while later fields are evaluated. -/
  | cons : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {S : SymbolFacts} {Γ Ω op v Ω'} {T : String} {n : Nat}
      {αs : List Lifetime} {τargs : List BC.Value}
      {ops : List Operand} {υs : List Value} {τf : List BC.Value} {Ωs : List Env}
      {T_d : BC.TypeDecl},
      op = .cons T n αs τargs ops →
      v = .adt T n true none τargs υs →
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
      (∀ τ ∈ τargs, BC.Value.WellFormed D Δ.toBC τ) →
      (henvs : Ωs.length = ops.length + 1) →
      Ωs[0] = Ω →
      Ωs[ops.length] = Ω' →
      (hvalues : υs.length = ops.length) →
      (∀ k (hk : k < ops.length),
        EvalOp D Δ Γ S
          (Env.consAnonList (υs.take k).reverse
            Ωs[k])
          ops[k]
          υs[k]
          (Env.consAnonList (υs.take k).reverse
            Ωs[k + 1])) →
      -- the field values are compatible with the declared (instantiated)
      -- field types of the constructor
      T_d.fieldTypes n (αs.map Option.some) τargs = τf →
      (hlenf : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), CompatType D υs[k] τf[k]) →
      EvalOp D Δ Γ S Ω op v Ω'

/-! ### Rvalue evaluation

`Γ, Ω ⊢ rv ⇓ (v, Ω')`. -/

@[rules "Rvalue evaluation rules", "Rv", typst "jevalrv" [true, true, true, true, true, true, true, true]]
inductive EvalRv :
    BC.DeclCtx → TyVarCtx → LftCtx → SymbolFacts → Env → Rvalue → Value → Env → Prop where
  /-- An operand is an rvalue.

      The reference uses one and the same judgement for operands and rvalues, so
      it states no rule here. This mechanization keeps the two judgements
      separate, and this constructor is the injection of an operand evaluation
      into an rvalue evaluation. The two presentations are equivalent. -/
  | op : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {S : SymbolFacts} {Γ Ω rv v Ω' o},
      rv = .op o →
      EvalOp D Δ Γ S Ω o v Ω' →
      EvalRv D Δ Γ S Ω rv v Ω'
  /-- Rv-MutableBorrow. The accessed value `v_c` becomes the current value of the new mutable
      borrow; the promise type `τ_p` must be compatible with `v_c`'s type. -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {S : SymbolFacts} {Γ Ω rv v Ω' p v_c τ_p π ℓ} {α β : Lifetime},
      rv = .mutBorrow p →
      Place Γ Ω p .mut v_c π →
      BC.Compat D τ_p v_c.toBC →
      BC.Value.AllValidLifetimes Γ τ_p →
      LftLive Γ β →
      LftGe Γ α β →
      Ω.FreshLoan ℓ →
      EnvWrite Ω π (.mutLoan true ℓ α α τ_p []) Ω' →
      v = .mutBorrow ℓ α (some β) τ_p v_c →
      EvalRv D Δ Γ S Ω rv v Ω'
  /-- Rv-SharedBorrow-Fresh. The accessed value itself is stored in the new shared loan,
      and the shared subtyping is taken directly from it, exactly as in
      `Rv-SharedBorrow-Borrow` and `Rv-SharedBorrow-Loan`. To create the loan at a
      strictly larger value, raise it at the place with `Reorg-Subtype` first. The new
      loan identifier is fresh for the whole environment (`ℓ ∉ Ω`); since `v_a` is read
      out of `Ω`, that already gives `ℓ ∉ v_a`. -/
  | shrBorrowFresh : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {S : SymbolFacts} {Γ Ω rv v Ω' p v_a τ_c π ℓ}
      {α β : Lifetime},
      rv = .shrBorrow p →
      Place Γ Ω p .noShrDeref v_a π →
      LftLive Γ β →
      LftGe Γ α β →
      SharedSubtypeVT D Δ Γ S v_a τ_c →
      BC.Value.AllValidLifetimes Γ τ_c →
      Ω.FreshLoan ℓ →
      EnvWrite Ω π (.shrLoan true ℓ (some α) v_a) Ω' →
      v = .shrBorrow ℓ [] β τ_c (some β) τ_c →
      EvalRv D Δ Γ S Ω rv v Ω'
  /-- Rv-SharedBorrow-Borrow: extend an existing shared borrow by projections `P`. The
      borrow's stored view `τ₀` is *not* projected: BC has no projection into a folded
      ADT, so the rule looks up the shared loan `ℓ` the borrow points to and projects the
      shared value it holds, prefixing the borrow's own projections `P_b`. -/
  | shrBorrowBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {S : SymbolFacts}
      {Γ Ω rv v p τ₀ τ v_l v_a τ_c π_b π_l π' ℓ P_b P}
      {vis_l : Bool} {α₀ β : Lifetime} {α α_l : Option Lifetime},
      rv = .shrBorrow (p ++ .deref :: P) →
      Place Γ Ω p .immut (.shrBorrow ℓ P_b α₀ τ₀ α τ) π_b →
      EnvRead Ω π_l (.shrLoan vis_l ℓ α_l v_l) →
      LftLive Γ β →
      LftGe Γ α₀ β →
      PlaceEval Γ Ω (π_l ++ [PathElem.loan]) v_l (P_b ++ P) (.deref β) v_a π' →
      SharedSubtypeVT D Δ Γ S v_a τ_c →
      BC.Value.AllValidLifetimes Γ τ_c →
      v = .shrBorrow ℓ (P_b ++ P) β τ_c (some β) τ_c →
      EvalRv D Δ Γ S Ω rv v Ω
  /-- Rv-SharedBorrow-Loan: borrow a projection from an existing shared loan. -/
  | shrBorrowLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {S : SymbolFacts} {Γ Ω rv v p v_l v_a τ_c π π' α β ℓ P},
      rv = .shrBorrow (p ++ P) →
      Place Γ Ω p .noShrDeref (.shrLoan true ℓ (some α) v_l) π →
      LftLive Γ β →
      LftGe Γ α β →
      PlaceEval Γ Ω (π ++ [PathElem.loan]) v_l P (.deref β) v_a π' →
      SharedSubtypeVT D Δ Γ S v_a τ_c →
      BC.Value.AllValidLifetimes Γ τ_c →
      v = .shrBorrow ℓ P β τ_c (some β) τ_c →
      EvalRv D Δ Γ S Ω rv v Ω
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {S : SymbolFacts}
      {Γ Ω rv v Ω' p v_c τ_p τ_f π ℓ} {α β : Lifetime},
      rv = .resBorrow p →
      Place Γ Ω p .mut v_c π →
      Ω.FreshLoan ℓ →
      LftLive Γ α → LftLive Γ β → BC.LftLe Γ (some α) (some β) →
      BC.Compat D τ_p v_c.toBC → BC.Compat D τ_p τ_f →
      τ_p.AllValidLifetimes Γ → τ_f.AllValidLifetimes Γ →
      EnvWrite Ω π (.resLoan true ℓ α (some α) τ_p v_c true β (some β) τ_f []) Ω' →
      v = .resBorrow true ℓ α α τ_p [] β (some β) τ_f →
      EvalRv D Δ Γ S Ω rv v Ω'
  /-- Rv-BoolNeg (computes the negated boolean value via `bool_neg`) -/
  | boolNeg : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {S : SymbolFacts} {Γ Ω rv v Ω' o b}
      {q : Option (SymbolId × Bool)},
      rv = .unOp .neg o →
      EvalOp D Δ Γ S Ω o (.lit q ⟨false, .bool b⟩) Ω' →
      (Value.lit q ⟨false, .bool b⟩).toBC = .lit .bool →
      v = .lit none ⟨false, .bool (!b)⟩ →
      EvalRv D Δ Γ S Ω rv v Ω'
  /-- Rv-U32Add (computes the sum via `u32_add`; `UInt32` addition wraps, as in Rust) -/
  | u32Add : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {S : SymbolFacts} {Γ Ω rv v Ω' o₁ o₂ Ω₁ n m}
      {q₀ q₁ : Option (SymbolId × Bool)},
      rv = .binOp .add o₁ o₂ →
      EvalOp D Δ Γ S Ω o₁ (.lit q₀ ⟨false, .u32 n⟩) Ω₁ →
      (Value.lit q₀ ⟨false, .u32 n⟩).toBC = .lit .u32 →
      EvalOp D Δ Γ S Ω₁ o₂ (.lit q₁ ⟨false, .u32 m⟩) Ω' →
      (Value.lit q₁ ⟨false, .u32 m⟩).toBC = .lit .u32 →
      v = .lit none ⟨false, .u32 (n + m)⟩ →
      EvalRv D Δ Γ S Ω rv v Ω'
  /-- Rv-New -/
  | new : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {S : SymbolFacts} {Γ Ω rv v Ω' o v_inner},
      rv = .new o →
      EvalOp D Δ Γ S Ω o v_inner Ω' →
      v = .box v_inner →
      EvalRv D Δ Γ S Ω rv v Ω'

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Moveable.lit
attribute [docRule "Var"] Moveable.var
attribute [docRule "Tuple"] Moveable.tuple
attribute [docRule "Adt"] Moveable.adt
attribute [docRule "MutableBorrow"] Moveable.mutBorrow
attribute [docRule "DeadMutableBorrow"] Moveable.deadMutBorrow
attribute [docRule "CyclicMutableBorrow"] Moveable.cyclicMutBorrow
attribute [docRule "SharedBorrow"] Moveable.shrBorrow
attribute [docRule "DeadSharedBorrow"] Moveable.deadShrBorrow
attribute [docRule "ReservedBorrow"] Moveable.resBorrow
attribute [docRule "ActivatedReservedBorrow"] Moveable.activatedResBorrow
attribute [docRule "CyclicReservedBorrow"] Moveable.cyclicResBorrow
attribute [docRule "ActivatedReservedLoan"] Moveable.activatedResLoan
attribute [docRule "Box"] Moveable.box
attribute [docRule "Bottom"] Moveable.bot
attribute [docRule "FakeMutableLoan"] Moveable.fakeMutLoan
attribute [docRule "CyclicMutableLoan"] Moveable.cyclicMutLoan
attribute [docRule "SharedLoan"] Moveable.shrLoan
attribute [docRule "IfThenElse"] Moveable.ifThenElse
attribute [docRule "Var"] Copy.var
attribute [docRule "Literal"] Copy.lit
attribute [docRule "Literal-Value"] Copy.literalValue
attribute [docRule "SharedBorrow"] Copy.shrBorrow
attribute [docRule "Tuple"] Copy.tuple
attribute [docRule "SharedLoan"] Copy.shrLoan
attribute [docRule "VirtualMutableLoan-Skip"] Copy.virtualMutLoanSkip
attribute [docRule "FakeMutableLoan-Skip"] Copy.fakeMutLoanSkip
attribute [docRule "DeadMutableBorrow-Skip"] Copy.deadMutBorrowSkip
attribute [docRule "DeadSharedBorrow-Skip"] Copy.deadShrBorrowSkip
attribute [docRule "ActivatedReservedBorrow-Skip"] Copy.activatedResBorrowSkip
attribute [docRule "ActivatedReservedLoan-Skip"] Copy.activatedResLoanSkip
attribute [docRule "Bottom-Skip"] Copy.botSkip
attribute [docRule "Symbolic-Elim"] Copy.symbolicElim
attribute [docRule "IfThenElse-Skip"] Copy.ifThenElseSkip
attribute [docRule "IfThenElse"] Copy.ifThenElse
attribute [docRule "IfThenElse-Known-Intro"] Copy.ifThenElseKnownIntro
attribute [docRule "Move"] EvalOp.move
attribute [docRule "Copy"] EvalOp.copy
attribute [docRule "Literal"] EvalOp.lit
attribute [docRule "Literal-Value"] EvalOp.literalValue
attribute [docRule "Tuple"] EvalOp.tuple
attribute [docRule "Cons"] EvalOp.cons
attribute [docRule "Op"] EvalRv.op
attribute [docRule "MutableBorrow"] EvalRv.mutBorrow
attribute [docRule "SharedBorrow-Fresh"] EvalRv.shrBorrowFresh
attribute [docRule "SharedBorrow-Borrow"] EvalRv.shrBorrowBorrow
attribute [docRule "SharedBorrow-Loan"] EvalRv.shrBorrowLoan
attribute [docRule "ReservedBorrow"] EvalRv.resBorrow
attribute [docRule "BoolNeg"] EvalRv.boolNeg
attribute [docRule "U32Add"] EvalRv.u32Add
attribute [docRule "New"] EvalRv.new

end BorrowCheck.LLBCA

end
