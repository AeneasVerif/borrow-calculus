/-
  BorrowCheck.LLBCA.EvalRvalue — Operand and rvalue evaluation for LLBC^α

  Unlike BC (whose evaluation produces *types*), LLBC^α evaluation produces *values*: the
  environment `Ω` holds LLBC^α values, and operand/rvalue evaluation yields an LLBC^α value.
  Explicit BC comparisons use the total conversion `v.toBC`. Shared subtyping
  remains its own judgement and need not coincide with conversion-based typing.
-/
module

public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.EnlargeCyclicSets
public import BorrowCheck.LLBCA.Overwritable
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.Compatibility
public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Hidden
public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftLive LftGe Operand Rvalue BinOp UnOp)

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
      {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime},
      v = .adt T n cons αs? τs vs ηs →
      (∀ w ∈ vs, Moveable D Δ Ω w) →
      Moveable D Δ Ω v
  /-- Moveable-MutableBorrow -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v v_c : Value}
      {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c → Moveable D Δ Ω v
  /-- Moveable-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {ηs : List Lifetime},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs → Moveable D Δ Ω v
  /-- Moveable-CyclicMutableBorrow: the borrow boundary remains opaque. -/
  | cyclicMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v v_c : Value}
      {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c → Moveable D Δ Ω v
  /-- Moveable-SharedBorrow -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value},
      v = .shrBorrow ℓ α₀ τ₀ α τ → Moveable D Δ Ω v
  /-- Moveable-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {α : Option Lifetime} {τ₀ τ : BC.Value},
      v = .deadShrBorrow α τ₀ τ → Moveable D Δ Ω v
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
      {τ_p τ_f_0 τ_f : BC.Value} {τs : List BC.Value},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f → Moveable D Δ Ω v
  | activatedResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
      {v v_b : Value} {α β : Option Lifetime} {τ_p τ_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      Moveable D Δ Ω v_b → Moveable D Δ Ω v
  | cyclicResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs → Moveable D Δ Ω v
  | activatedResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
      {v v_l : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value} {ηs : List Lifetime},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l ηs →
      Moveable D Δ Ω v_l → Moveable D Δ Ω v
  /-- Moveable-Ghost -/
  | ghost : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v v₀ : Value} {ηs : List Lifetime},
      v = .ghost v₀ ηs →
      Moveable D Δ Ω v₀ → Moveable D Δ Ω v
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
      {v v_c : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {β_b : Option Lifetime}
      {τ_f τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {τs : List BC.Value} {π_l π_b : Path},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τs →
      α = none →
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      EnvWrite Ω π_l (.bot none τ_f) Ω' →
      EnvRead Ω' π_b (.cyclicMutBorrow ℓ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c) →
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
      {source v : Value} {s : SymbolId} {b : Bool} {τ_i_0 τ : BC.Value},
      source = .ifThenElse s b v τ_i_0 τ →
      Moveable D Δ Ω v →
      Moveable D Δ Ω source
  /-- Moveable-FnPtr -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value} {f : String}
      {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 → Moveable D Δ Ω v

/-- A concrete mutable loan and a virtual mutable loan are never moveable: the
    former always carries a non-empty lifetime, the latter hides a value that is
    still owed to a borrow. There is deliberately no rule for either. -/
abbrev valuesMoveable (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) (vs : List Value) : Prop :=
  ∀ v ∈ vs, Moveable D Δ Ω v

/-! ### Copy -/

@[rules "Copy rules", "Copy", typst "jacopy" [true, true, true, true, true]]
inductive Copy : BC.DeclCtx → TyVarCtx → LftCtx → Value → Value → Prop where
  /-- Copy-Var -/
  | var : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v' v_inner v'_inner : Value}
      {name : String},
      v = .var name v_inner →
      v' = .var name v'_inner →
      TyVarCopy Δ name →
      Copy D Δ Γ v_inner v'_inner →
      Copy D Δ Γ v v'
  /-- Copy-Literal -/
  | lit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v' : Value} {q : Option (SymbolId × Bool)} {lv : Literal},
      v = .lit q lv → v' = .lit q lv → Copy D Δ Γ v v'
  | literalValue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v' : Value} {q q' : Option (SymbolId × Bool)} {lit : BC.Literal.Val}
      {transparent transparent' vis vis' : Bool} {s : SymbolId},
      v = .lit q ⟨transparent, lit⟩ →
      v' = .lit q' ⟨transparent', lit⟩ →
      ((q = none ∧ q' = none) ∨
        (q = some (s, vis) ∧ q' = some (s, vis'))) →
      Copy D Δ Γ v v'
  /-- Copy-SharedBorrow -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value}
      {ℓ : LoanId} {α₀ β : Lifetime}
      {α : Option Lifetime} {τ₀ τ τ' : BC.Value} {m : BC.ExtSubtypeMode},
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      v' = .shrBorrow ℓ β τ' (some β) τ' →
      m.IsShared →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.shrBorrow α₀ τ₀) (.shrBorrow β τ') →
      LftGe Γ α₀ β →
      Copy D Δ Γ v v'
  /-- Copy-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value}
      {vs vs' : List Value},
      v = .tuple vs →
      v' = .tuple vs' →
      (hlen : vs.length = vs'.length) →
      (∀ i (hi : i < vs.length),
        Copy D Δ Γ vs[i] vs'[i]) →
      Copy D Δ Γ v v'
  /-- Copy-SharedLoan -/
  | shrLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' v_inner : Value}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan vis ℓ α v_inner → Copy D Δ Γ v_inner v' → Copy D Δ Γ v v'
  | virtualMutLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' v_inner : Value}
      {α₀ α : Lifetime} {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      Copy D Δ Γ v_inner v' → Copy D Δ Γ v v'
  | fakeMutLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' v_inner : Value}
      {α : Option Lifetime},
      v = .fakeMutLoan α v_inner →
      Copy D Δ Γ v_inner v' → Copy D Δ Γ v v'
  | activatedResBorrowSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v' v_b : Value} {α β : Option Lifetime} {τ_p τ_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      Copy D Δ Γ v_b v' → Copy D Δ Γ v v'
  | activatedResLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v' v_l : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value} {ηs : List Lifetime},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l ηs →
      Copy D Δ Γ v_l v' → Copy D Δ Γ v v'
  /-- Copy-Ghost -/
  | ghost : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v' v₀ v'₀ : Value} {ηs : List Lifetime},
      v = .ghost v₀ ηs →
      v' = .ghost v'₀ ηs →
      Copy D Δ Γ v₀ v'₀ → Copy D Δ Γ v v'
  | botSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' v_inner : Value}
      {τ : BC.Value},
      v = .bot (some v_inner) τ → Copy D Δ Γ v_inner v' → Copy D Δ Γ v v'
  | symbolicElim : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v' : Value} {s : SymbolId} {vis : Bool} {v_lit v'_lit : Literal},
      v = .lit (some (s, vis)) v_lit →
      v' = .lit none v'_lit →
      Copy D Δ Γ (.lit none v_lit) (.lit none v'_lit) →
      Copy D Δ Γ v v'
  | ifThenElseSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {source v v' : Value} {s : SymbolId} {b : Bool} {τ_i_0 τ : BC.Value},
      source = .ifThenElse s b v τ_i_0 τ →
      Copy D Δ Γ v v' →
      Copy D Δ Γ source v'
  | ifThenElse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {source target v v' : Value} {s : SymbolId} {b : Bool} {τ_i_0 τ τ' : BC.Value},
      source = .ifThenElse s b v τ_i_0 τ →
      target = .ifThenElse s b v' τ' τ' →
      Copy D Δ Γ v v' →
      BC.Compat D τ τ' →
      BC.Value.AllValidLifetimes Γ τ' →
      Copy D Δ Γ source target
  /-- Copy-FnPtr: the copy may be re-annotated with any function pointer type
      above its pinned initial visible type by extended subtyping in `shared-strict`
      mode, as in its well-formedness (BC may copy a
      function pointer through a shared borrow, at the type given by the shared
      view, which is anchored on the pinned type). The copy keeps the pinned
      initial visible type. -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value} {f : String}
      {τs : List BC.Value} {τ_fn τ'_fn τ' τ_fn_0 : BC.Value}
      {n : Nat} {C' : List BC.LftVarConstraint} {τs' : List BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      v' = .fnPtr f τs τ'_fn τ_fn_0 →
      τ'_fn = .fnPtr n C' τs' τ' →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict τ_fn_0 τ'_fn →
      BC.Value.AllValidLifetimes Γ τ'_fn →
      Copy D Δ Γ v v'

/-! ### Shared hidden constraints -/

/-- `shared_hidden_constraints(Γ, m, v)` (`doc/Proofs/llbca.typ`, § Rvalues): the hidden
    constraints `ρ ≤ η` recorded when shared-borrowing `v` in mode `m`, for each hidden
    lifetime `η` of a folded ADT value seen in mode `shared-exists(ρ)`. The mode propagates as in
    BC extended subtyping, crossing mutable borrows and reserved loans with their initial
    lifetime `α₀`. -/
@[typst "pshc" [true, true, true] false]
noncomputable def Value.sharedHiddenConstraints (Γ : LftCtx) :
    BC.ExtSubtypeMode → Value → Finset BC.LftConstraint
  | .sharedStrict, _ => ∅
  | .sharedExists (some ρ), .adt _ _ _ _ _ vs ηs =>
      (ηs.map (fun η => (⟨ρ, η⟩ : BC.LftConstraint))).toFinset ∪
        vs.foldl (fun acc v =>
          acc ∪ Value.sharedHiddenConstraints Γ (.sharedExists (some ρ)) v) ∅
  | m, .mutBorrow _ α₀ _ _ _ v_c =>
      Value.sharedHiddenConstraints Γ (BC.ExtSubtypeMode.cross Γ m (some α₀)) v_c
  | m, .resLoan _ _ α₀ _ _ v_c _ _ _ _ _ =>
      Value.sharedHiddenConstraints Γ (BC.ExtSubtypeMode.cross Γ m (some α₀)) v_c
  | m, .tuple vs =>
      vs.foldl (fun acc v => acc ∪ Value.sharedHiddenConstraints Γ m v) ∅
  | m, .box v => Value.sharedHiddenConstraints Γ m v
  | m, .virtualMutLoan _ _ v _ _ => Value.sharedHiddenConstraints Γ m v
  | m, .fakeMutLoan _ v => Value.sharedHiddenConstraints Γ m v
  | m, .shrLoan _ _ _ v => Value.sharedHiddenConstraints Γ m v
  | m, .activatedResBorrow _ _ _ _ v => Value.sharedHiddenConstraints Γ m v
  | m, .activatedResLoan _ _ _ _ _ v _ => Value.sharedHiddenConstraints Γ m v
  | m, .ghost v _ => Value.sharedHiddenConstraints Γ m v
  | m, .bot (some v) _ => Value.sharedHiddenConstraints Γ m v
  | m, .ifThenElse _ _ v _ _ => Value.sharedHiddenConstraints Γ m v
  | _, _ => ∅

/-- `shc_closed(Γ, Ω)`: the hidden constraints are *closed* in `Γ` and `Ω`
    (`doc/Proofs/llbca.typ`, § Lifetime contexts): for every shared borrow
    `SB(ℓ, α₀, τ₀, α^?, τ)` of `Ω` with `α₀ ∉ hidden(Γ)` and the shared loan
    `SL(vis, ℓ, ρ, v_l)` of `Ω` with the same identifier, `Γ` entails every constraint of
    `shared_hidden_constraints(Γ, shared-exists(α₀), v_l)`. The reads of `Ω` also enter the
    content of a cyclic mutable borrow (`Read-CyclicMutableBorrow`), which covers the loans
    reached through it. -/
@[typst "pshcclosed" [true, true] false]
def ShcClosed (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ₀ : BC.Value) (α : Option Lifetime)
    (τ : BC.Value) (π_l : Path) (vis : Bool) (ρ : Option Lifetime) (v_l : Value),
    EnvRead Ω π_b (.shrBorrow ℓ α₀ τ₀ α τ) →
    α₀ ∉ Γ.hidden →
    EnvRead Ω π_l (.shrLoan vis ℓ ρ v_l) →
    ∀ c ∈ Value.sharedHiddenConstraints Γ (.sharedExists (some α₀)) v_l,
      BC.LftLe Γ (some c.shorter) (some c.longer)

/-- `Γ' = shc_close(Γ, Ω, β, v)` (`doc/Proofs/llbca.typ`, § Rvalues): the closure of `Γ` for a
    new shared borrow of initial lifetime `β` whose loan holds `v`. It is the first `Γ_n` such
    that `Γ_(n+1) = Γ_n`, where `Γ_0 = Γ` and `Γ_(i+1) = Γ_i ∪ C_i`, `C_i` being the set of the
    constraints `λ ≤ η` of `shared_hidden_constraints(Γ_i, shared-exists(β), v)` and of the
    `shared_hidden_constraints(Γ_i, shared-exists(α_k), v_k)` that `Γ_i` does not entail, with
    `(α_k, v_k)_k` the initial lifetimes `α_k ∉ hidden(Γ)` of the shared borrows of `Ω` and the
    contents of their loans, as in `shc_closed(Γ, Ω)`. As `Γ_i ∪ C_i` is not total on
    well-formed contexts, the sequence is stated with `LftCtx.IsExtendC`; the union over `k`
    is the existential of the set-builder `C_i`. -/
@[typst "lisshcclose" [true, true, true, true, true] false]
def LftCtx.IsShcClose (Γ' Γ : LftCtx) (Ω : Env) (β : Lifetime) (v : Value) : Prop :=
  ∃ (n : Nat) (Γs : List LftCtx) (Cs : List (Finset BC.LftConstraint))
    (hΓs : Γs.length = n + 2) (hCs : Cs.length = n + 1),
    Γs[0] = Γ ∧
    (∀ i (hi : i < n + 1),
      (↑Cs[i] : Set BC.LftConstraint) =
        {c | (c ∈ Value.sharedHiddenConstraints Γs[i] (.sharedExists (some β)) v ∨
            ∃ (π_b : Path) (ℓ : LoanId) (α_k : Lifetime) (τ₀ : BC.Value)
              (α : Option Lifetime) (τ : BC.Value) (π_l : Path) (vis : Bool)
              (ρ : Option Lifetime) (v_k : Value),
              EnvRead Ω π_b (.shrBorrow ℓ α_k τ₀ α τ) ∧ α_k ∉ Γ.hidden ∧
              EnvRead Ω π_l (.shrLoan vis ℓ ρ v_k) ∧
              c ∈ Value.sharedHiddenConstraints Γs[i] (.sharedExists (some α_k)) v_k) ∧
          ¬ BC.LftLe Γs[i] (some c.shorter) (some c.longer)} ∧
      Γs[i + 1].IsExtendC Γs[i] Cs[i]) ∧
    (∀ i (hi : i < n), Γs[i + 1] ≠ Γs[i]) ∧
    Γs[n + 1] = Γs[n] ∧
    Γ' = Γs[n]

/-! ### Operand evaluation

`Γ, Ω ⊢ op ⇓ (v, Ω')`. -/

@[rules "Operand evaluation rules", "Op", typst "jevalop" [true, true, true, true, true, true, true]]
inductive EvalOp : BC.DeclCtx → TyVarCtx → LftCtx → Env → Operand → Value → Env → Prop where
  /-- Op-Move -/
  | move : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω op v v' Ω' p π τ_bot},
      op = .move p →
      Place Γ Ω p .mut v π →
      Moveable D Δ Ω v →
      BC.Compat D v.toBC τ_bot →
      EnvWrite Ω π (.bot none τ_bot) Ω' →
      v' = v.unghost →
      EvalOp D Δ Γ Ω op v' Ω'
  /-- Op-Copy (read capability). The copy may create a shared borrow with a shorter
      initial lifetime (`Copy-SharedBorrow`), whose hidden constraints must already hold:
      `shc_closed(Γ, (_ ↦ v', Ω))`. -/
  | copy : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω op v v' Ω' p π},
      op = .copy p →
      Place Γ Ω p .immut v π →
      Copy D Δ Γ v.unghost v' →
      ShcClosed Γ (Env.consAnon v' Ω) →
      Ω' = Ω →
      EvalOp D Δ Γ Ω op v' Ω'
  /-- Op-Literal -/
  | lit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω op v Ω' lv},
      op = .lit lv →
      v = .lit none ⟨false, lv⟩ →
      Ω' = Ω →
      EvalOp D Δ Γ Ω op v Ω'
  | literalValue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω op v Ω'}
      {lit : BC.Literal.Val},
      op = .lit lit →
      v = .lit none ⟨true, lit⟩ →
      Ω' = Ω →
      EvalOp D Δ Γ Ω op v Ω'
  /-- Op-Tuple. Previously evaluated components are held in anonymous
      bindings while later components are evaluated. -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω op v Ω'} {ops : List Operand}
      {vs : List Value} {Ωs : List Env},
      op = .tuple ops →
      v = .tuple vs →
      (henvs : Ωs.length = ops.length + 1) →
      Ωs[0] = Ω →
      Ωs[ops.length] = Ω' →
      (hvalues : vs.length = ops.length) →
      (∀ i (hi : i < ops.length),
        EvalOp D Δ Γ
          (Env.consAnonList (vs.take i).reverse
            Ωs[i])
          ops[i]
          vs[i]
          (Env.consAnonList (vs.take i).reverse
            Ωs[i + 1])) →
      EvalOp D Δ Γ Ω op v Ω'
  /-- Op-Cons. As for tuples, previously evaluated fields are held in
      anonymous bindings while later fields are evaluated. -/
  | cons : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω op v Ω'} {T : String} {n : Nat}
      {αs : List Lifetime} {τargs : List BC.Value}
      {ops : List Operand} {υs : List Value} {τf : List BC.Value} {Ωs : List Env}
      {T_d : BC.TypeDecl},
      op = .cons T n αs τargs ops →
      v = .adt T n true none τargs υs [] →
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
        EvalOp D Δ Γ
          (Env.consAnonList (υs.take k).reverse
            Ωs[k])
          ops[k]
          υs[k]
          (Env.consAnonList (υs.take k).reverse
            Ωs[k + 1])) →
      -- the field values are compatible with the declared (instantiated)
      -- field types of the constructor
      T_d.fieldTypes n (αs.map Option.some) τargs (T_d.existsArgs n none) = τf →
      (hlenf : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), CompatType D υs[k] τf[k]) →
      EvalOp D Δ Γ Ω op v Ω'

/-! ### Rvalue evaluation

`Γ, Ω ⊢ rv ⇓ (v, Γ', Ω')`. -/

@[rules "Rvalue evaluation rules", "Rv",
  typst "jevalg" [true, true, true, true, true, true, true, true]]
inductive EvalRv : BC.DeclCtx → TyVarCtx → LftCtx → Env → Rvalue → Value → LftCtx → Env → Prop where
  /-- An operand is an rvalue.

      The reference uses one and the same judgement for operands and rvalues, so
      it states no rule here. This mechanization keeps the two judgements
      separate, and this constructor is the injection of an operand evaluation
      into an rvalue evaluation. The two presentations are equivalent. -/
  | op : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω rv v Ω' o},
      rv = .op o →
      EvalOp D Δ Γ Ω o v Ω' →
      EvalRv D Δ Γ Ω rv v Γ Ω'
  /-- Rv-MutableBorrow. The accessed value `v_c` becomes the current value of the new mutable
      borrow; the promise type `τ_p` must be compatible with `v_c`'s type. -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω rv v Ω' p v_c τ_p π ℓ} {α β : Lifetime},
      rv = .mutBorrow p →
      Place Γ Ω p .mut v_c π →
      BC.Compat D τ_p v_c.toBC →
      BC.Value.AllValidLifetimes Γ τ_p →
      LftLive Γ β →
      LftGe Γ α β →
      Ω.FreshLoan ℓ →
      EnvWrite Ω π (.mutLoan true ℓ α α τ_p []) Ω' →
      v = .mutBorrow ℓ α (some β) τ_p τ_p v_c →
      EvalRv D Δ Γ Ω rv v Γ Ω'
  /-- Rv-SharedBorrow-Fresh. The accessed value itself is stored in the new shared loan,
      and the shared subtyping is taken directly from it, exactly as in
      `Rv-SharedBorrow-Borrow` and `Rv-SharedBorrow-Loan`. To create the loan at a
      strictly larger value, raise it at the place with `Reorg-Subtype` first. The new
      loan identifier is fresh for the whole environment (`ℓ ∉ Ω`); since `v_a` is read
      out of `Ω`, that already gives `ℓ ∉ v_a`. The resulting lifetime context `Γ'`
      is the closure `shc_close(Γ, Ω', β, v_a)`, which records the hidden constraints of the
      new borrow and of the shared borrows of `Ω'`, and the shared view is checked in `Γ'`
      (as in the two other rules). -/
  | shrBorrowFresh : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
      {Ω rv v Ω' p v_a τ_c π ℓ} {α β : Lifetime},
      rv = .shrBorrow p →
      Place Γ Ω p .noShrDeref v_a π →
      LftLive Γ β →
      LftGe Γ α β →
      Γ'.IsShcClose Γ Ω' β v_a →
      HiddenConstraintsValid Γ' Ω' →
      SharedSubtypeVT D Δ Γ' (.sharedExists (some β)) v_a τ_c →
      BC.Value.AllValidLifetimes Γ τ_c →
      Ω.FreshLoan ℓ →
      EnvWrite Ω π (.shrLoan true ℓ (some α) v_a) Ω' →
      v = .shrBorrow ℓ β τ_c (some β) τ_c →
      EvalRv D Δ Γ Ω rv v Γ' Ω'
  /-- Rv-SharedBorrow-Borrow: reborrow a sub-value of an existing shared borrow. The
      borrow's stored view `τ₀` is *not* projected: BC has no projection into a folded
      ADT, so the rule looks up the shared loan `ℓ` the borrow points to and projects the
      shared value it holds. The reached value is wrapped in a fresh hidden shared loan
      `ℓ'`, which the new borrow points to. -/
  | shrBorrowBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx}
      {Γ Γ' : LftCtx} {Ω rv v Ω' Ω₁ p τ₀ τ v_l v_a τ_c π_b π_l π' ℓ ℓ' P}
      {vis_l : Bool} {α₀ β : Lifetime} {α α_l : Option Lifetime},
      rv = .shrBorrow (p ++ .deref :: P) →
      EnlargeCyclicSets Γ Ω Ω₁ →
      Place Γ Ω₁ p .immut (.shrBorrow ℓ α₀ τ₀ α τ) π_b →
      EnvRead Ω₁ π_l (.shrLoan vis_l ℓ α_l v_l) →
      LftLive Γ β →
      LftGe Γ α₀ β →
      PlaceEval Γ Ω₁ (π_l ++ [PathElem.loan]) v_l P (.deref β) v_a π' →
      Γ'.IsShcClose Γ Ω' β v_a →
      HiddenConstraintsValid Γ' Ω' →
      SharedSubtypeVT D Δ Γ' (.sharedExists (some β)) v_a τ_c →
      BC.Value.AllValidLifetimes Γ τ_c →
      Ω₁.FreshLoan ℓ' →
      EnvWrite Ω₁ π' (.shrLoan false ℓ' (some β) v_a) Ω' →
      v = .shrBorrow ℓ' β τ_c (some β) τ_c →
      EvalRv D Δ Γ Ω rv v Γ' Ω'
  /-- Rv-SharedBorrow-Loan: borrow a sub-value of an existing shared loan. The reached
      value is wrapped in a fresh hidden shared loan `ℓ'`, which the new borrow points
      to. -/
  | shrBorrowLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx}
      {Γ Γ' : LftCtx} {Ω rv v Ω' Ω₁ p v_l v_a τ_c π π' α β ℓ ℓ' P},
      rv = .shrBorrow (p ++ P) →
      EnlargeCyclicSets Γ Ω Ω₁ →
      Place Γ Ω₁ p .noShrDeref (.shrLoan true ℓ (some α) v_l) π →
      LftLive Γ β →
      LftGe Γ α β →
      PlaceEval Γ Ω₁ (π ++ [PathElem.loan]) v_l P (.deref β) v_a π' →
      Γ'.IsShcClose Γ Ω' β v_a →
      HiddenConstraintsValid Γ' Ω' →
      SharedSubtypeVT D Δ Γ' (.sharedExists (some β)) v_a τ_c →
      BC.Value.AllValidLifetimes Γ τ_c →
      Ω₁.FreshLoan ℓ' →
      EnvWrite Ω₁ π' (.shrLoan false ℓ' (some β) v_a) Ω' →
      v = .shrBorrow ℓ' β τ_c (some β) τ_c →
      EvalRv D Δ Γ Ω rv v Γ' Ω'
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx}
      {Γ : LftCtx} {Ω rv v Ω' p v_c τ_p τ_f π ℓ} {α β : Lifetime},
      rv = .resBorrow p →
      Place Γ Ω p .mut v_c π →
      Ω.FreshLoan ℓ →
      LftLive Γ α → LftLive Γ β → BC.LftLe Γ (some α) (some β) →
      BC.Compat D τ_p v_c.toBC → BC.Compat D τ_p τ_f →
      τ_p.AllValidLifetimes Γ → τ_f.AllValidLifetimes Γ →
      EnvWrite Ω π (.resLoan true ℓ α (some α) τ_p v_c true β (some β) τ_f []) Ω' →
      v = .resBorrow true ℓ α α τ_p [] β (some β) τ_f τ_f →
      EvalRv D Δ Γ Ω rv v Γ Ω'
  /-- Rv-BoolNot (computes the negated boolean value via `bool_neg`) -/
  | boolNot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω rv v Ω' o b}
      {q : Option (SymbolId × Bool)},
      rv = .unOp .neg o →
      EvalOp D Δ Γ Ω o (.lit q ⟨false, .bool b⟩) Ω' →
      (Value.lit q ⟨false, .bool b⟩).toBC = .lit .bool →
      v = .lit none ⟨false, BC.Literal.boolNeg b⟩ →
      EvalRv D Δ Γ Ω rv v Γ Ω'
  /-- Rv-BinOp-Arith (computes the result via `arith`, defined on non-transparent
      literals; `arith_abort` on non-transparent literals is `arith_abort` on the
      underlying literals) -/
  | binOpArith : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω rv v Ω₂ o₁ o₂ Ω₁}
      {«⊙_arith» : BC.ArithOp} {τ_int : BC.IntTy} {n m : BitVec τ_int.width}
      {q₀ q₁ : Option (SymbolId × Bool)},
      rv = .binOp (.arith «⊙_arith») o₁ o₂ →
      EvalOp D Δ Γ Ω o₁ (.lit q₀ ⟨false, .int τ_int n⟩) Ω₁ →
      (Value.lit q₀ ⟨false, .int τ_int n⟩).toBC = .lit (.int τ_int) →
      EvalOp D Δ Γ Ω₁ o₂ (.lit q₁ ⟨false, .int τ_int m⟩) Ω₂ →
      (Value.lit q₁ ⟨false, .int τ_int m⟩).toBC = .lit (.int τ_int) →
      ¬ BC.Literal.arithAbort «⊙_arith» τ_int n m →
      v = .lit none ⟨false, BC.Literal.arith «⊙_arith» τ_int n m⟩ →
      EvalRv D Δ Γ Ω rv v Γ Ω₂
  /-- Rv-BinOp-Cmp (computes the result via `cmp`, defined on non-transparent
      literals) -/
  | binOpCmp : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω rv v Ω₂ o₁ o₂ Ω₁}
      {«⊙_cmp» : BC.CmpOp} {τ_int : BC.IntTy} {n m : BitVec τ_int.width}
      {q₀ q₁ : Option (SymbolId × Bool)},
      rv = .binOp (.cmp «⊙_cmp») o₁ o₂ →
      EvalOp D Δ Γ Ω o₁ (.lit q₀ ⟨false, .int τ_int n⟩) Ω₁ →
      (Value.lit q₀ ⟨false, .int τ_int n⟩).toBC = .lit (.int τ_int) →
      EvalOp D Δ Γ Ω₁ o₂ (.lit q₁ ⟨false, .int τ_int m⟩) Ω₂ →
      (Value.lit q₁ ⟨false, .int τ_int m⟩).toBC = .lit (.int τ_int) →
      v = .lit none ⟨false, BC.Literal.cmp «⊙_cmp» τ_int n m⟩ →
      EvalRv D Δ Γ Ω rv v Γ Ω₂
  /-- Rv-BinOp-BoolCmp (computes the result via `cmp`, defined on non-transparent
      literals) -/
  | binOpBoolCmp : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω rv v Ω₂ o₁ o₂ Ω₁}
      {«⊙_cmp» : BC.CmpOp} {b b' : Bool}
      {q₀ q₁ : Option (SymbolId × Bool)},
      rv = .binOp (.cmp «⊙_cmp») o₁ o₂ →
      EvalOp D Δ Γ Ω o₁ (.lit q₀ ⟨false, .bool b⟩) Ω₁ →
      (Value.lit q₀ ⟨false, .bool b⟩).toBC = .lit .bool →
      EvalOp D Δ Γ Ω₁ o₂ (.lit q₁ ⟨false, .bool b'⟩) Ω₂ →
      (Value.lit q₁ ⟨false, .bool b'⟩).toBC = .lit .bool →
      v = .lit none ⟨false, BC.Literal.cmpBool «⊙_cmp» b b'⟩ →
      EvalRv D Δ Γ Ω rv v Γ Ω₂
  /-- Rv-New -/
  | new : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω rv v Ω' o v_inner},
      rv = .new o →
      EvalOp D Δ Γ Ω o v_inner Ω' →
      v = .box v_inner →
      EvalRv D Δ Γ Ω rv v Γ Ω'
  /-- Rv-FnPtr: as in BC, the binder of the pointer type is opened with fresh
      lifetimes `β⃗`, the lifetime arguments `κ⃗`, opened, must be live, and the
      forget clauses are checked assuming the constraints recorded in the
      pointer type. BC chooses `β⃗` fresh for `toBC(Γ)` only, so the instantiation is
      checked in `Γ₀ = σ(Γ)`, where the bijective renaming `σ` (the side condition of
      Reorg-RenameHidden, fixing the lifetimes of `κ⃗` and `τ⃗`) moves the clashing hidden
      lifetimes; `σ` is confined to the premises, the output context and `Ω` are
      unchanged. The function pointer records the function, its type
      instantiation and its visible type (also pinned as its initial visible
      type), but not the lifetime arguments. As in BC's `Rv-FnPtr`, the opened
      lifetime arguments and constraints are seen as optional free lifetimes
      (`BC.LftVar.openFreeList`, `BC.LftVar.openFree`,
      `BC.LftVarConstraint.openFree`), which is exact. -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Γ' : BC.LftCtx} {Ω rv v Ω'}
      {f : String}
      {f_d : BC.FunDecl} {n : Nat} {κs : List BC.LftVar} {τs : List BC.Value}
      {σ : Lifetime → Lifetime} {Γ₀ : LftCtx}
      {βs : List Lifetime} {τ_fn : BC.Value} {C : List BC.LftVarConstraint}
      {τs' : List BC.Value} {τ' : BC.Value},
      rv = .fnPtr f n κs τs →
      D.HasFunDecl f f_d →
      κs.length = f_d.lifetimes.length →
      τs.length = f_d.typeVars.length →
      Function.Bijective σ →
      (∀ «λ», («λ» ∈ Γ.hidden ∨ Γ.fresh «λ») ∨ σ «λ» = «λ») →
      (∀ «λ» ∈ BC.LftVar.lifetimesOf κs ∪ BC.Values.allLifetimes τs, σ «λ» = «λ») →
      LftCtx.IsSubst σ Γ Γ₀ →
      BC.Fresh n βs (Γ₀.lifetimes ∪ BC.LftVar.lifetimesOf κs ∪ BC.Values.allLifetimes τs) →
      τ_fn = D.fnSig f βs (BC.LftVar.openFreeList (βs.map some) κs) τs →
      τ_fn = .fnPtr n C τs' τ' →
      (∀ κ ∈ κs, BC.LftLiveNonempty (Γ₀.addLives βs) (BC.LftVar.openFree (βs.map some) κ)) →
      Γ' = Γ₀.extend βs (BC.LftVarConstraint.openFree (βs.map some) C) →
      (∀ τ_j ∈ τs, BC.Value.AllLiveLifetimes Γ τ_j) →
      (∀ τ_j ∈ τs, BC.Value.WellFormed D Δ.toBC τ_j) →
      (∀ j τ_j, τs[j]? = some τ_j → f_d.moveClause j = true →
        τ_j.isMoveable D Δ.toBC) →
      (∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
        BC.Forgettable D Δ.toBC Γ' ∅ false τ_j) →
      (∀ τ_j ∈ τs, τ_j.symbols = ∅) →
      v = .fnPtr f τs τ_fn τ_fn →
      Ω' = Ω →
      EvalRv D Δ Γ Ω rv v Γ Ω'

/-- `𝒟, Δ, Γ, Ω ⊢ rv ⇓ abort`: the second conclusion form of rvalue evaluation,
    which gives back `abort`. -/
@[rules_ext EvalRv "Rv" 8, typst "jevalabort" [true, true, true, true, true]]
inductive EvalRvAbort : BC.DeclCtx → TyVarCtx → LftCtx → Env → Rvalue → Prop where
  /-- Rv-BinOp-Abort (`arith_abort` is defined on non-transparent literals, through
      `arith_abort` on the underlying literals) -/
  | binOpAbort : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω rv o₁ o₂ Ω₁ Ω₂}
      {«⊙_arith» : BC.ArithOp} {τ_int : BC.IntTy} {n m : BitVec τ_int.width}
      {q₀ q₁ : Option (SymbolId × Bool)},
      rv = .binOp (.arith «⊙_arith») o₁ o₂ →
      EvalOp D Δ Γ Ω o₁ (.lit q₀ ⟨false, .int τ_int n⟩) Ω₁ →
      (Value.lit q₀ ⟨false, .int τ_int n⟩).toBC = .lit (.int τ_int) →
      EvalOp D Δ Γ Ω₁ o₂ (.lit q₁ ⟨false, .int τ_int m⟩) Ω₂ →
      (Value.lit q₁ ⟨false, .int τ_int m⟩).toBC = .lit (.int τ_int) →
      BC.Literal.arithAbort «⊙_arith» τ_int n m →
      EvalRvAbort D Δ Γ Ω rv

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
attribute [docRule "Ghost"] Moveable.ghost
attribute [docRule "Box"] Moveable.box
attribute [docRule "Bottom"] Moveable.bot
attribute [docRule "FakeMutableLoan"] Moveable.fakeMutLoan
attribute [docRule "CyclicMutableLoan"] Moveable.cyclicMutLoan
attribute [docRule "SharedLoan"] Moveable.shrLoan
attribute [docRule "IfThenElse"] Moveable.ifThenElse
attribute [docRule "FnPtr"] Moveable.fnPtr
attribute [docRule "Var"] Copy.var
attribute [docRule "Literal"] Copy.lit
attribute [docRule "Literal-Value"] Copy.literalValue
attribute [docRule "SharedBorrow"] Copy.shrBorrow
attribute [docRule "Tuple"] Copy.tuple
attribute [docRule "SharedLoan"] Copy.shrLoan
attribute [docRule "VirtualMutableLoan-Skip"] Copy.virtualMutLoanSkip
attribute [docRule "FakeMutableLoan-Skip"] Copy.fakeMutLoanSkip
attribute [docRule "ActivatedReservedBorrow-Skip"] Copy.activatedResBorrowSkip
attribute [docRule "ActivatedReservedLoan-Skip"] Copy.activatedResLoanSkip
attribute [docRule "Ghost"] Copy.ghost
attribute [docRule "Bottom-Skip"] Copy.botSkip
attribute [docRule "Symbolic-Elim"] Copy.symbolicElim
attribute [docRule "IfThenElse-Skip"] Copy.ifThenElseSkip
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
attribute [docRule "SharedBorrow-Fresh"] EvalRv.shrBorrowFresh
attribute [docRule "SharedBorrow-Borrow"] EvalRv.shrBorrowBorrow
attribute [docRule "SharedBorrow-Loan"] EvalRv.shrBorrowLoan
attribute [docRule "ReservedBorrow"] EvalRv.resBorrow
attribute [docRule "BoolNot"] EvalRv.boolNot
attribute [docRule "BinOp-Arith"] EvalRv.binOpArith
attribute [docRule "BinOp-Cmp"] EvalRv.binOpCmp
attribute [docRule "BinOp-BoolCmp"] EvalRv.binOpBoolCmp
attribute [docRule "New"] EvalRv.new
attribute [docRule "FnPtr"] EvalRv.fnPtr
attribute [docRule "BinOp-Abort"] EvalRvAbort.binOpAbort

end BorrowCheck.LLBCA

end
