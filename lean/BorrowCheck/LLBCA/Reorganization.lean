module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.LLBCA.EvalRvalue
public import BorrowCheck.LLBCA.Compatibility
public import BorrowCheck.LLBCA.Hidden

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftLive LftDead)

@[typst "pnolft" [true, true] false]
def Value.noLifetimeFor (Γ : LftCtx) : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.noLifetimeFor Γ
  | .tuple vs => ∀ v ∈ vs, v.noLifetimeFor Γ
  | .mutLoan _ _ α_s α _ _ => LftLive Γ α_s ∧ LftLive Γ α
  | .mutBorrow _ α₀ α _ _ v =>
      LftLive Γ α₀ ∧ BC.LftLiveOpt Γ α ∧ v.noLifetimeFor Γ
  | .deadMutBorrow α _ _ _ _ _ => BC.LftLiveOpt Γ α
  | .cyclicMutLoan _ _ _ α _ _ => BC.LftLiveOpt Γ α
  | .cyclicMutBorrow _ _ β _ _ _ _ v =>
      BC.LftLiveOpt Γ β ∧ v.noLifetimeFor Γ
  | .virtualMutLoan α_s α v _ _ =>
      LftLive Γ α_s ∧ LftLive Γ α ∧ v.noLifetimeFor Γ
  | .fakeMutLoan α v =>
      BC.LftLiveOpt Γ α ∧ v.noLifetimeFor Γ
  | .shrLoan _ _ α v => BC.LftLiveOpt Γ α ∧ v.noLifetimeFor Γ
  | .shrBorrow _ α₀ _ α _ =>
      LftLive Γ α₀ ∧ BC.LftLiveOpt Γ α
  | .deadShrBorrow α _ _ => BC.LftLiveOpt Γ α
  | .resBorrow _ _ α₀ α _ _ β₀ β _ _ =>
      LftLive Γ α₀ ∧ LftLive Γ α ∧ LftLive Γ β₀ ∧ BC.LftLiveOpt Γ β
  | .activatedResBorrow α _ β _ v_b =>
      BC.LftLiveOpt Γ α ∧ BC.LftLiveOpt Γ β ∧ v_b.noLifetimeFor Γ
  | .cyclicResBorrow _ _ β₀ β _ _ _ _ =>
      LftLive Γ β₀ ∧ BC.LftLiveOpt Γ β
  | .resLoan _ _ α₀ α _ v_c _ β₀ β _ _ =>
      LftLive Γ α₀ ∧ BC.LftLiveOpt Γ α ∧
        LftLive Γ β₀ ∧ BC.LftLiveOpt Γ β ∧ v_c.noLifetimeFor Γ
  | .activatedResLoan α _ _ β _ v_l _ =>
      BC.LftLiveOpt Γ α ∧ BC.LftLiveOpt Γ β ∧ v_l.noLifetimeFor Γ
  | .ghost v _ => v.noLifetimeFor Γ
  | .cyclicResLoan _ _ _ β₀ β _ _ v_c =>
      LftLive Γ β₀ ∧ LftLive Γ β ∧ v_c.noLifetimeFor Γ
  | .box v => v.noLifetimeFor Γ
  -- The lifetime parameters of an ADT designate no loan or borrow, so the
  -- reorganization rules cannot eliminate them: they are ignored here and
  -- eliminated by the lifetime-ending judgement instead.
  | .adt _ _ _ _ _ vs _ => ∀ v ∈ vs, v.noLifetimeFor Γ
  | .bot none _ => True
  | .bot (some v) _ => v.noLifetimeFor Γ
  -- As for ADTs, the lifetimes of the instantiation of a function pointer are
  -- ignored here and eliminated by the lifetime-ending judgement
  -- (`EndValue-FnPtr`).
  | .fnPtr .. => True
  | .ifThenElse _ _ v _ _ => v.noLifetimeFor Γ

/-- `closed_cycles(Ω)`: every cyclic mutable loan lies inside its matching
    cyclic mutable borrow, and every cyclic reserved borrow lies inside its
    matching cyclic reserved loan's retained current value.

    `ReorgEnd-MutableBorrow-Cyclic` creates a cyclic pair with the loan inside
    the borrow, so the property holds by construction at that point. The cycle
    is *broken* when some intervening borrow is ended and moves the loan back
    out, and `ReorgEnd-CyclicMutableBorrow` then dissolves the pair. Between
    those two moments the property fails.

    This is the simulation-invariant conjunct and the exit condition of the
    individual-loan-ending subphase in `Reorg-EndLifetimes`. Ordinary
    reorganization preserves it from an invariant input. -/
@[typst "pclosedcycles" [true] false]
def Env.ClosedCycles (Ω : Env) : Prop :=
  (∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value},
    EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    ∃ (π_b : Path) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value) (v_c : Value),
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
      Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l) ∧
  (∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β_b : Option Lifetime}
    {τ_b_0 τ_b τ_p : BC.Value} {τs : List BC.Value},
    EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs) →
    ∃ (π_l : Path) (vis : Bool) (β : Lifetime) (τ_f : BC.Value)
      (τs' : List BC.Value) (v_c : Value),
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs' v_c) ∧
      Path.IsPrefix (π_l ++ [PathElem.loan]) π_b)

abbrev Values.noLifetimeFor
    (Γ : LftCtx) (vs : List Value) : Prop :=
  ∀ v ∈ vs, v.noLifetimeFor Γ

@[rules "LLBCα lifetime-ending rules", "EndValue", typst "jend" [true, true, true, true]]
inductive Value.EndLifetimes (D : BC.DeclCtx) (Γ : LftCtx) :
    Value → Value → Prop where
  | lit : ∀ {v v' : Value} {q : Option (SymbolId × Bool)} {l : Literal},
      v = .lit q l →
      v' = .lit q l →
      EndLifetimes D Γ v v'
  | var : ∀ {v v' v_inner v'_inner : Value} {name : String},
      v = .var name v_inner →
      v' = .var name v'_inner →
      EndLifetimes D Γ v_inner v'_inner →
      EndLifetimes D Γ v v'
  | mutLoan : ∀ {v v' : Value} {vis : Bool} {ℓ : LoanId}
      {α₀ α : Lifetime} {τ_f τ'_f : BC.Value}
      {τs τs' : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τs →
      v' = .mutLoan vis ℓ α₀ α τ'_f τs' →
      τ_f.EndLifetimes D Γ τ'_f →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        BC.Value.EndLifetimes D Γ τs[i] τs'[i]) →
      EndLifetimes D Γ v v'
  | cyclicMutLoan : ∀ {v v' : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f τ'_f : BC.Value}
      {τs τs' : List BC.Value},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τs →
      v' = .cyclicMutLoan vis ℓ (BC.LftSet.validIn Γ Α_c) α τ'_f τs' →
      τ_f.EndLifetimes D Γ τ'_f →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        BC.Value.EndLifetimes D Γ τs[i] τs'[i]) →
      EndLifetimes D Γ v v'
  | fakeMutLoan : ∀ {v v' v₀ v'₀ : Value}
      {α : Option Lifetime},
      v = .fakeMutLoan α v₀ →
      v' = .fakeMutLoan α v'₀ →
      EndLifetimes D Γ v₀ v'₀ →
      EndLifetimes D Γ v v'
  | shrLoan : ∀ {v v' v₀ v'₀ : Value} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime},
      v = .shrLoan vis ℓ α v₀ →
      v' = .shrLoan vis ℓ α v'₀ →
      EndLifetimes D Γ v₀ v'₀ →
      EndLifetimes D Γ v v'
  | shrBorrow : ∀ {v v' : Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ₀ τ'₀ τ τ' : BC.Value},
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      v' = .shrBorrow ℓ α₀ τ'₀ α τ' →
      τ₀.EndLifetimes D Γ τ'₀ →
      τ.EndLifetimes D Γ τ' →
      EndLifetimes D Γ v v'
  | deadShrBorrow : ∀ {v v' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ τ τ' : BC.Value},
      v = .deadShrBorrow α τ₀ τ →
      v' = .deadShrBorrow α τ'₀ τ' →
      τ₀.EndLifetimes D Γ τ'₀ →
      τ.EndLifetimes D Γ τ' →
      EndLifetimes D Γ v v'
  | resBorrow : ∀ {v v' : Value} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
      {β : Option Lifetime} {τ_p τ'_p τ_f_0 τ'_f_0 τ_f τ'_f : BC.Value}
      {τs τs' : List BC.Value},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      v' = .resBorrow res ℓ α₀ α τ'_p τs' β₀ β τ'_f_0 τ'_f →
      τ_p.EndLifetimes D Γ τ'_p →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), BC.Value.EndLifetimes D Γ τs[i] τs'[i]) →
      τ_f_0.EndLifetimes D Γ τ'_f_0 →
      τ_f.EndLifetimes D Γ τ'_f →
      EndLifetimes D Γ v v'
  | activatedResBorrow : ∀ {v v' v_b v'_b : Value} {α β : Option Lifetime}
      {τ_p τ'_p τ_f τ'_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      v' = .activatedResBorrow α τ'_p β τ'_f v'_b →
      τ_p.EndLifetimes D Γ τ'_p → τ_f.EndLifetimes D Γ τ'_f →
      EndLifetimes D Γ v_b v'_b →
      EndLifetimes D Γ v v'
  | cyclicResBorrow : ∀ {v v' : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β : Option Lifetime} {τ_f_0 τ'_f_0 τ_f τ'_f τ_p τ'_p : BC.Value}
      {τs τs' : List BC.Value},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      v' = .cyclicResBorrow ℓ (BC.LftSet.validIn Γ Α_c) β₀ β τ'_f_0 τ'_f τ'_p τs' →
      τ_p.EndLifetimes D Γ τ'_p →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), BC.Value.EndLifetimes D Γ τs[i] τs'[i]) →
      τ_f_0.EndLifetimes D Γ τ'_f_0 →
      τ_f.EndLifetimes D Γ τ'_f →
      EndLifetimes D Γ v v'
  | resLoan : ∀ {v v' v_c v'_c : Value} {res vis : Bool} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ'_p τ_f τ'_f : BC.Value} {τs τs' : List BC.Value},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      v' = .resLoan res ℓ α₀ α τ'_p v'_c vis β₀ β τ'_f τs' →
      τ_p.EndLifetimes D Γ τ'_p → EndLifetimes D Γ v_c v'_c →
      τ_f.EndLifetimes D Γ τ'_f →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), BC.Value.EndLifetimes D Γ τs[i] τs'[i]) →
      EndLifetimes D Γ v v'
  | activatedResLoan : ∀ {v v' v_l v'_l : Value} {α β : Option Lifetime}
      {τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value} {ηs : List Lifetime},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l ηs →
      v' = .activatedResLoan α τ'_p τ'_c β τ'_f v'_l ηs →
      τ_p.EndLifetimes D Γ τ'_p → τ_c.EndLifetimes D Γ τ'_c →
      τ_f.EndLifetimes D Γ τ'_f → EndLifetimes D Γ v_l v'_l →
      EndLifetimes D Γ v v'
  | ghost : ∀ {v v' v₀ v'₀ : Value} {ηs : List Lifetime},
      v = .ghost v₀ ηs →
      v' = .ghost v'₀ ηs →
      EndLifetimes D Γ v₀ v'₀ →
      EndLifetimes D Γ v v'
  | cyclicResLoan : ∀ {v v' v_c v'_c : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β : Lifetime} {τ_f τ'_f : BC.Value} {τs τs' : List BC.Value},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      v' = .cyclicResLoan vis ℓ (BC.LftSet.validIn Γ Α_c) β₀ β τ'_f τs' v'_c →
      τ_f.EndLifetimes D Γ τ'_f →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), BC.Value.EndLifetimes D Γ τs[i] τs'[i]) →
      EndLifetimes D Γ v_c v'_c →
      EndLifetimes D Γ v v'
  | box : ∀ {v v' v₀ v'₀ : Value},
      v = .box v₀ →
      v' = .box v'₀ →
      EndLifetimes D Γ v₀ v'₀ →
      EndLifetimes D Γ v v'
  /-- EndValue-Bottom-None: as in BC, the stored BC type is only a
      memory-layout witness, so it may be replaced by any compatible type. -/
  | botNone : ∀ {v v' : Value} {τ τ' : BC.Value},
      v = .bot none τ →
      v' = .bot none τ' →
      BC.Compat D τ τ' →
      EndLifetimes D Γ v v'
  /-- EndValue-Bottom-Some -/
  | botSome : ∀ {v v' v₀ v'₀ : Value} {τ τ' : BC.Value},
      v = .bot (some v₀) τ →
      v' = .bot (some v'₀) τ' →
      EndLifetimes D Γ v₀ v'₀ →
      BC.Compat D τ τ' →
      EndLifetimes D Γ v v'
  | tuple : ∀ {v v' : Value} {vs vs' : List Value},
      v = .tuple vs →
      v' = .tuple vs' →
      (hlen : vs.length = vs'.length) →
      (∀ i (hi : i < vs.length),
        EndLifetimes D Γ vs[i] vs'[i]) →
      EndLifetimes D Γ v v'
  | mutBorrow : ∀ {v v' v_c v'_c : Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      v' = .mutBorrow ℓ α₀ α τ'_p_0 τ'_p v'_c →
      τ_p_0.EndLifetimes D Γ τ'_p_0 →
      τ_p.EndLifetimes D Γ τ'_p →
      EndLifetimes D Γ v_c v'_c →
      EndLifetimes D Γ v v'
  | deadMutBorrow : ∀ {v v' : Value} {α : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c : BC.Value} {ηs : List Lifetime},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs →
      v' = .deadMutBorrow α τ'_p_0 τ'_p τ'_c_0 τ'_c ηs →
      τ_p_0.EndLifetimes D Γ τ'_p_0 →
      τ_p.EndLifetimes D Γ τ'_p →
      τ_c_0.EndLifetimes D Γ τ'_c_0 →
      τ_c.EndLifetimes D Γ τ'_c →
      EndLifetimes D Γ v v'
  | cyclicMutBorrow : ∀ {v v' v_c v'_c : Value} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c : BC.Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      v' = .cyclicMutBorrow ℓ (BC.LftSet.validIn Γ Α_c) α τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c →
      τ_p_0.EndLifetimes D Γ τ'_p_0 →
      τ_p.EndLifetimes D Γ τ'_p →
      τ_c_0.EndLifetimes D Γ τ'_c_0 →
      τ_c.EndLifetimes D Γ τ'_c →
      EndLifetimes D Γ v_c v'_c →
      EndLifetimes D Γ v v'
  | virtualMutLoan : ∀ {v v' v₀ v'₀ : Value}
      {α₀ α : Lifetime} {τ_f τ'_f : BC.Value}
      {τs τs' : List BC.Value},
      v = .virtualMutLoan α₀ α v₀ τ_f τs →
      v' = .virtualMutLoan α₀ α v'₀ τ'_f τs' →
      EndLifetimes D Γ v₀ v'₀ →
      τ_f.EndLifetimes D Γ τ'_f →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        BC.Value.EndLifetimes D Γ τs[i] τs'[i]) →
      EndLifetimes D Γ v v'
  | adt : ∀ {v v' : Value} {T : String} {n : Nat}
      {αs αs' : List (Option Lifetime)} {τs ρs : List BC.Value}
      {υs υs' : List Value} {ηs : List Lifetime},
      v = .adt T n false (some αs) τs υs ηs →
      v' = .adt T n false (some αs') ρs υs' ηs →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length), αs'[i] = Γ.endLft αs[i]) →
      (hlenτ : τs.length = ρs.length) →
      (∀ j (hj : j < τs.length), BC.Value.EndLifetimes D Γ τs[j] ρs[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), EndLifetimes D Γ υs[k] υs'[k]) →
      EndLifetimes D Γ v v'
  | cons : ∀ {v v' : Value} {T : String} {n : Nat}
      {τs ρs : List BC.Value} {υs υs' : List Value} {ηs : List Lifetime},
      v = .adt T n true none τs υs ηs →
      v' = .adt T n true none ρs υs' ηs →
      (hlenτ : τs.length = ρs.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] ρs[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), EndLifetimes D Γ υs[k] υs'[k]) →
      EndLifetimes D Γ v v'
  /-- EndValue-FnPtr: the dead lifetimes of the type arguments are replaced by
      `∅` (the type arguments only change through their lifetimes), and the
      visible type and the pinned initial visible type are ended. -/
  | fnPtr : ∀ {v v' : Value} {f : String}
      {τs τs' : List BC.Value} {τ_fn τ'_fn τ_fn_0 τ'_fn_0 : BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      v' = .fnPtr f τs' τ'_fn τ'_fn_0 →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), τs'[j] = τs[j].endDeadLifetimes Γ) →
      BC.Value.EndLifetimes D Γ τ_fn τ'_fn →
      BC.Value.EndLifetimes D Γ τ_fn_0 τ'_fn_0 →
      EndLifetimes D Γ v v'

  | ifThenElse : ∀ {source target v v' : Value} {s : SymbolId} {b : Bool}
      {τ_i_0 τ'_i_0 τ τ' : BC.Value},
      source = .ifThenElse s b v τ_i_0 τ →
      target = .ifThenElse s b v' τ'_i_0 τ' →
      EndLifetimes D Γ v v' →
      BC.Value.EndLifetimes D Γ τ_i_0 τ'_i_0 →
      BC.Value.EndLifetimes D Γ τ τ' →
      EndLifetimes D Γ source target

@[typst "pnolft" [true, true] false]
def Env.noLifetimeFor (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.noLifetimeFor Γ

/-- The frame shape of an environment: `true` at a `Frame`, `false` at a binding.

    Two environments with the same shape and pointwise-related bindings are
    related element by element, which is how the reference lifts a value relation
    to environments (`doc/Proofs/llbca.typ`, § Reorganizations). Stating the
    lifting this way, rather than as a `Forall₂` over `Env.elems`, keeps every
    consumer phrased in terms of `Env.bindings`. -/
def Env.frames (Ω : Env) : List Bool :=
  Ω.elems.map fun e =>
    match e with
    | .frame => true
    | .binding _ _ => false

@[typst "jend" [true, true, true, true]]
def Env.EndLifetimes (D : BC.DeclCtx) (Γ : LftCtx)
    (Ω Ω' : Env) : Prop :=
  Ω.frames = Ω'.frames ∧
  List.Forall₂
    (fun p p' =>
      p.1 = p'.1 ∧
      Value.EndLifetimes D Γ p.2 p'.2)
    Ω.bindings Ω'.bindings

@[typst "lsubst" [true, true] false]
def Value.substLifetimes (σ : Lifetime → Lifetime) : Value → Value
  | .lit q l => .lit q l
  | .var name v => .var name (v.substLifetimes σ)
  | .tuple vs => .tuple (vs.map (Value.substLifetimes σ))
  | .mutLoan vis ℓ α₀ α τ_f τs =>
      .mutLoan vis ℓ (σ α₀) (σ α)
        (τ_f.substLifetimes σ) (τs.map (BC.Value.substLifetimes σ))
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      .mutBorrow ℓ (σ α₀) (α.map σ) (τ_p_0.substLifetimes σ)
        (τ_p.substLifetimes σ) (v.substLifetimes σ)
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs =>
      .deadMutBorrow (α.map σ)
        (τ_p_0.substLifetimes σ) (τ_p.substLifetimes σ)
        (τ_c_0.substLifetimes σ) (τ_c.substLifetimes σ) (ηs.map σ)
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      .cyclicMutLoan vis ℓ (Α_c.image (Option.map σ)) (α.map σ)
        (τ_f.substLifetimes σ) (τs.map (BC.Value.substLifetimes σ))
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      .cyclicMutBorrow ℓ (Α_c.image (Option.map σ)) (β.map σ)
        (τ_p_0.substLifetimes σ) (τ_p.substLifetimes σ)
        (τ_c_0.substLifetimes σ) (τ_c.substLifetimes σ) (v.substLifetimes σ)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan (σ α₀) (σ α) (v.substLifetimes σ)
        (τ_f.substLifetimes σ) (τs.map (BC.Value.substLifetimes σ))
  | .fakeMutLoan α v =>
      .fakeMutLoan (α.map σ) (v.substLifetimes σ)
  | .shrLoan vis ℓ α v =>
      .shrLoan vis ℓ (α.map σ) (v.substLifetimes σ)
  | .shrBorrow ℓ α₀ τ₀ α τ =>
      .shrBorrow ℓ (σ α₀) (τ₀.substLifetimes σ)
        (α.map σ) (τ.substLifetimes σ)
  | .deadShrBorrow α τ₀ τ =>
      .deadShrBorrow (α.map σ) (τ₀.substLifetimes σ) (τ.substLifetimes σ)
  | .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      .resBorrow res ℓ (σ α₀) (σ α) (τ_p.substLifetimes σ)
        (τs.map (BC.Value.substLifetimes σ)) (σ β₀) (β.map σ)
        (τ_f_0.substLifetimes σ) (τ_f.substLifetimes σ)
  | .activatedResBorrow α τ_p β τ_f v_b =>
      .activatedResBorrow (α.map σ) (τ_p.substLifetimes σ) (β.map σ)
        (τ_f.substLifetimes σ) (v_b.substLifetimes σ)
  | .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      .cyclicResBorrow ℓ (Α_c.image (Option.map σ)) (σ β₀) (β.map σ)
        (τ_f_0.substLifetimes σ) (τ_f.substLifetimes σ) (τ_p.substLifetimes σ)
        (τs.map (BC.Value.substLifetimes σ))
  | .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      .resLoan res ℓ (σ α₀) (α.map σ) (τ_p.substLifetimes σ)
        (v_c.substLifetimes σ) vis (σ β₀) (β.map σ) (τ_f.substLifetimes σ)
        (τs.map (BC.Value.substLifetimes σ))
  | .activatedResLoan α τ_p τ_c β τ_f v_l ηs =>
      .activatedResLoan (α.map σ) (τ_p.substLifetimes σ) (τ_c.substLifetimes σ)
        (β.map σ) (τ_f.substLifetimes σ) (v_l.substLifetimes σ) (ηs.map σ)
  | .ghost v ηs => .ghost (v.substLifetimes σ) (ηs.map σ)
  | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      .cyclicResLoan vis ℓ (Α_c.image (Option.map σ)) (σ β₀) (σ β)
        (τ_f.substLifetimes σ) (τs.map (BC.Value.substLifetimes σ))
        (v_c.substLifetimes σ)
  | .box v => .box (v.substLifetimes σ)
  | .adt T n cons αs? τs vs ηs =>
      .adt T n cons (αs?.map (fun αs => αs.map (fun α => α.map σ)))
        (τs.map (BC.Value.substLifetimes σ))
        (vs.map (Value.substLifetimes σ)) (ηs.map σ)
  | .bot none τ =>
      .bot none (τ.substLifetimes σ)
  | .bot (some v) τ =>
      .bot (some (v.substLifetimes σ)) (τ.substLifetimes σ)
  | .fnPtr f τs τ_fn τ_fn_0 =>
      .fnPtr f (τs.map (BC.Value.substLifetimes σ)) (τ_fn.substLifetimes σ)
        (τ_fn_0.substLifetimes σ)
  | .ifThenElse s b v τ_i_0 τ =>
      .ifThenElse s b (v.substLifetimes σ) (τ_i_0.substLifetimes σ) (τ.substLifetimes σ)

@[typst "lsubst" [true, true] false]
def Env.substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) : Env :=
  { elems := Ω.elems.map (fun e =>
      match e with
      | .binding b v => .binding b (v.substLifetimes σ)
      | .frame => .frame) }

/-- `σ_nl(τ)`: `σ(τ)` on a BC type, except that the layout annotations (the bottom
    annotations and the type arguments of the unfolded constructors) are left
    unchanged. -/
def BCValue.substLifetimesNL (σ : Lifetime → Lifetime) : BC.Value → BC.Value
  | .lit l => .lit l
  | .var name => .var name
  | .tuple τs => .tuple (τs.map (BCValue.substLifetimesNL σ))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (α.map (BC.LftVar.rename σ))
        (BCValue.substLifetimesNL σ τ_p) (BCValue.substLifetimesNL σ τ_c)
  | .shrBorrow α τ =>
      .shrBorrow (α.map (BC.LftVar.rename σ)) (BCValue.substLifetimesNL σ τ)
  | .mutLoan α τ =>
      .mutLoan (α.map (BC.LftVar.rename σ)) (BCValue.substLifetimesNL σ τ)
  | .shrLoan α τ =>
      .shrLoan (α.map (BC.LftVar.rename σ)) (BCValue.substLifetimesNL σ τ)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (α.map (BC.LftVar.rename σ)) (BCValue.substLifetimesNL σ τ_p)
        (β.map (BC.LftVar.rename σ)) (BCValue.substLifetimesNL σ τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (α.map (BC.LftVar.rename σ)) (BCValue.substLifetimesNL σ τ_p)
        (BCValue.substLifetimesNL σ τ_c)
        (β.map (BC.LftVar.rename σ)) (BCValue.substLifetimesNL σ τ_f)
  | .box τ => .box (BCValue.substLifetimesNL σ τ)
  | .adt T αs τs =>
      .adt T (αs.map (fun α => α.map (BC.LftVar.rename σ)))
        (τs.map (BCValue.substLifetimesNL σ))
  | .cons T n τs υs => .cons T n τs (υs.map (BCValue.substLifetimesNL σ))
  | .bot τ => .bot τ
  | .fnPtr n C τs τ =>
      .fnPtr n (C.map (fun c =>
          ⟨c.shorter.map (BC.LftVar.rename σ), c.longer.map (BC.LftVar.rename σ)⟩))
        (τs.map (BCValue.substLifetimesNL σ)) (BCValue.substLifetimesNL σ τ)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ =>
      .ifThenElse s (BCValue.substLifetimesNL σ τ₀) (BCValue.substLifetimesNL σ τ₁)

/-- `σ_nl(v)`: `σ(v)` except that the layout annotations (the type `τ` of `⊥(v?, τ)`,
    the type arguments of the ADT values whose `cons` is true and, in BC types, the
    bottom annotations and the type arguments of unfolded constructors) are left
    unchanged (`doc/Proofs/llbca.typ`, § Reorganizations, Reorg-RenameHidden). -/
@[typst "lsubstnl" [true, true] false]
def Value.substLifetimesNL (σ : Lifetime → Lifetime) : Value → Value
  | .lit q l => .lit q l
  | .var name v => .var name (v.substLifetimesNL σ)
  | .tuple vs => .tuple (vs.map (Value.substLifetimesNL σ))
  | .mutLoan vis ℓ α₀ α τ_f τs =>
      .mutLoan vis ℓ (σ α₀) (σ α)
        (BCValue.substLifetimesNL σ τ_f) (τs.map (BCValue.substLifetimesNL σ))
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      .mutBorrow ℓ (σ α₀) (α.map σ) (BCValue.substLifetimesNL σ τ_p_0)
        (BCValue.substLifetimesNL σ τ_p) (v.substLifetimesNL σ)
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs =>
      .deadMutBorrow (α.map σ)
        (BCValue.substLifetimesNL σ τ_p_0) (BCValue.substLifetimesNL σ τ_p)
        (BCValue.substLifetimesNL σ τ_c_0) (BCValue.substLifetimesNL σ τ_c) (ηs.map σ)
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      .cyclicMutLoan vis ℓ (Α_c.image (Option.map σ)) (α.map σ)
        (BCValue.substLifetimesNL σ τ_f) (τs.map (BCValue.substLifetimesNL σ))
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      .cyclicMutBorrow ℓ (Α_c.image (Option.map σ)) (β.map σ)
        (BCValue.substLifetimesNL σ τ_p_0) (BCValue.substLifetimesNL σ τ_p)
        (BCValue.substLifetimesNL σ τ_c_0) (BCValue.substLifetimesNL σ τ_c)
        (v.substLifetimesNL σ)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan (σ α₀) (σ α) (v.substLifetimesNL σ)
        (BCValue.substLifetimesNL σ τ_f) (τs.map (BCValue.substLifetimesNL σ))
  | .fakeMutLoan α v =>
      .fakeMutLoan (α.map σ) (v.substLifetimesNL σ)
  | .shrLoan vis ℓ α v =>
      .shrLoan vis ℓ (α.map σ) (v.substLifetimesNL σ)
  | .shrBorrow ℓ α₀ τ₀ α τ =>
      .shrBorrow ℓ (σ α₀) (BCValue.substLifetimesNL σ τ₀)
        (α.map σ) (BCValue.substLifetimesNL σ τ)
  | .deadShrBorrow α τ₀ τ =>
      .deadShrBorrow (α.map σ) (BCValue.substLifetimesNL σ τ₀) (BCValue.substLifetimesNL σ τ)
  | .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      .resBorrow res ℓ (σ α₀) (σ α) (BCValue.substLifetimesNL σ τ_p)
        (τs.map (BCValue.substLifetimesNL σ)) (σ β₀) (β.map σ)
        (BCValue.substLifetimesNL σ τ_f_0) (BCValue.substLifetimesNL σ τ_f)
  | .activatedResBorrow α τ_p β τ_f v_b =>
      .activatedResBorrow (α.map σ) (BCValue.substLifetimesNL σ τ_p) (β.map σ)
        (BCValue.substLifetimesNL σ τ_f) (v_b.substLifetimesNL σ)
  | .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      .cyclicResBorrow ℓ (Α_c.image (Option.map σ)) (σ β₀) (β.map σ)
        (BCValue.substLifetimesNL σ τ_f_0) (BCValue.substLifetimesNL σ τ_f)
        (BCValue.substLifetimesNL σ τ_p) (τs.map (BCValue.substLifetimesNL σ))
  | .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      .resLoan res ℓ (σ α₀) (α.map σ) (BCValue.substLifetimesNL σ τ_p)
        (v_c.substLifetimesNL σ) vis (σ β₀) (β.map σ) (BCValue.substLifetimesNL σ τ_f)
        (τs.map (BCValue.substLifetimesNL σ))
  | .activatedResLoan α τ_p τ_c β τ_f v_l ηs =>
      .activatedResLoan (α.map σ) (BCValue.substLifetimesNL σ τ_p)
        (BCValue.substLifetimesNL σ τ_c)
        (β.map σ) (BCValue.substLifetimesNL σ τ_f) (v_l.substLifetimesNL σ) (ηs.map σ)
  | .ghost v ηs => .ghost (v.substLifetimesNL σ) (ηs.map σ)
  | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      .cyclicResLoan vis ℓ (Α_c.image (Option.map σ)) (σ β₀) (σ β)
        (BCValue.substLifetimesNL σ τ_f) (τs.map (BCValue.substLifetimesNL σ))
        (v_c.substLifetimesNL σ)
  | .box v => .box (v.substLifetimesNL σ)
  | .adt T n cons αs? τs vs ηs =>
      .adt T n cons (αs?.map (fun αs => αs.map (fun α => α.map σ)))
        (if cons then τs else τs.map (BCValue.substLifetimesNL σ))
        (vs.map (Value.substLifetimesNL σ)) (ηs.map σ)
  | .bot none τ => .bot none τ
  | .bot (some v) τ => .bot (some (v.substLifetimesNL σ)) τ
  | .fnPtr f τs τ_fn τ_fn_0 =>
      .fnPtr f (τs.map (BCValue.substLifetimesNL σ)) (BCValue.substLifetimesNL σ τ_fn)
        (BCValue.substLifetimesNL σ τ_fn_0)
  | .ifThenElse s b v τ_i_0 τ =>
      .ifThenElse s b (v.substLifetimesNL σ) (BCValue.substLifetimesNL σ τ_i_0)
        (BCValue.substLifetimesNL σ τ)

/-- `σ_nl(Ω)`: `σ_nl` applied to every bound value, preserving binders and frames. -/
@[typst "lsubstnl" [true, true] false]
def Env.substLifetimesNL (σ : Lifetime → Lifetime) (Ω : Env) : Env :=
  { elems := Ω.elems.map (fun e =>
      match e with
      | .binding b v => .binding b (v.substLifetimesNL σ)
      | .frame => .frame) }

/-- `sub_env(𝒟, Δ, Γ, Λ, Ω, Ω')` — the auxiliary of environment subtyping,
    carrying the loan set.

    The two element lists must have the same *shape*: a binding faces a binding
    and a `Frame` faces a `Frame`. `Λ` is seeded with the loans of the source
    environment and grown, at each binding, with the loans of the target just
    produced, exactly as `Subtype-Tuple` threads its own loan set across sibling
    fields; without that accumulation two bindings could invent the same fresh
    loan identifier.

    See `doc/Proofs/llbca.typ` (§ Environment subtyping). -/
@[typst "psubenvaux" [true, true, true, true, true, true] false]
def EnvSubtypeAux (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.ExtLftCtx) :
    Finset LoanId → List EnvElem → List EnvElem → Prop
  | _, [], [] => True
  | Λ, .binding b v :: el, .binding b' v' :: el' =>
      b = b' ∧ Subtype D Δ Γ ∅ Λ v v' ∧
        EnvSubtypeAux D Δ Γ (Λ ∪ v'.loanSet) el el'
  | Λ, .frame :: el, .frame :: el' => EnvSubtypeAux D Δ Γ Λ el el'
  | _, _, _ => False

@[typst "jsubenv" [true, true, true, true, true]]
def EnvSubtype (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.ExtLftCtx) (Ω Ω' : Env) : Prop :=
  EnvSubtypeAux D Δ Γ Ω.loanSet Ω.elems Ω'.elems

/-- `endable_source(𝒟, Δ, Γ, Α, τ)`: the BC type `τ` has an endable or
    forgettable supertype, forgettable at `inside = true` as in the premise of
    `Subtype-MutableLoan-Right`, by an extended-subtyping chain binding only hidden
    lifetimes (`doc/Proofs/llbca.typ`, § Reorganizations):
    `∃ Y₁, X, τ'. Y₁ ∪ X ⊆ hidden(Γ) (as sets) ∧ chain(Γ, Y₁, Α, regular, τ, τ') ∧
    (endable(τ') ∨ ⟨Γ, X, ∅⟩, ∅, Α ⊢^∃_true τ' ≤ ⊥)`. As in `Chain`, the Lean writes the
    chain's context `ext(Γ)` explicitly. -/
@[typst "pendablesource" [true, true, true, true, true] false]
def EndableSource (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (τ : BC.Value) : Prop :=
  ∃ (Y₁ : Multiset Lifetime) (X : Finset Lifetime) (τ' : BC.Value),
    Y₁.toFinset ∪ X ⊆ Γ.hidden ∧
    Chain D Δ (.ext Γ) Y₁ Α .regular τ τ' ∧
    (BC.Value.Endable D Δ.toBC Γ τ' ∨
      BC.ExtForgettable D Δ.toBC ⟨Γ, X, ∅⟩ none Α true τ')

mutual
/-- `endable_dying(𝒟, Δ, Γ, Α, v)`: every borrow of `v` whose concrete
    lifetime is dead in `Γ` can give back (`doc/Proofs/llbca.typ`,
    § Reorganizations). `Α` is threaded as in `Value.WellFormed`; BC types are
    never entered. -/
@[typst "pendabledying" [true, true, true, true, true] false]
def Value.EndableDying (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (v : Value) : Prop :=
  match v with
  | .lit _ _ => True
  | .var _ v => v.EndableDying D Δ Γ Α
  | .tuple vs => Values.EndableDying D Δ Γ Α vs
  | .mutBorrow _ α₀ _ _ τ_p v_c =>
      (LftDead Γ (some α₀) → HasType D Δ Γ ∅ v_c τ_p) ∧
      v_c.EndableDying D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α)
  | .deadMutBorrow .. => True
  | .cyclicMutBorrow _ Α_c _ _ _ _ _ v_c => v_c.EndableDying D Δ Γ Α_c
  | .mutLoan _ _ α₀ _ τ_f τs =>
      LftDead Γ (some α₀) → EndableSource D Δ Γ Α (latestFuture τ_f τs)
  | .cyclicMutLoan .. => True
  | .virtualMutLoan _ _ v _ _ => v.EndableDying D Δ Γ Α
  | .fakeMutLoan _ v => v.EndableDying D Δ Γ Α
  | .shrLoan vis _ α v =>
      v.EndableDying D Δ Γ (if vis then insert α Α else Α)
  | .shrBorrow .. => True
  | .deadShrBorrow .. => True
  | .resBorrow _ _ α₀ _ τ_p τs β₀ _ _ τ_f =>
      (LftDead Γ (some α₀) →
        EndableSource D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α)
          (latestFuture τ_p τs)) ∧
      (LftDead Γ (some β₀) →
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular (latestFuture τ_p τs) τ_f)
  | .activatedResBorrow _ _ _ _ v_b => v_b.EndableDying D Δ Γ Α
  | .cyclicResBorrow _ _ β₀ _ _ τ_f τ_p τs =>
      LftDead Γ (some β₀) →
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular (latestFuture τ_p τs) τ_f ∧
        EndableSource D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α)
          (latestFuture τ_p τs)
  | .resLoan res _ α₀ _ τ_p v_c _ β₀ _ τ_f τs =>
      (res = true ∧ LftDead Γ (some α₀) →
        HasType D Δ Γ ∅ v_c τ_p ∧ Forgettable₀ D Δ (.ext Γ) ∅ true v_c) ∧
      (LftDead Γ (some β₀) → EndableSource D Δ Γ Α (latestFuture τ_f τs)) ∧
      v_c.EndableDying D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α)
  | .activatedResLoan _ _ _ _ _ v_l _ => v_l.EndableDying D Δ Γ Α
  | .ghost v _ => v.EndableDying D Δ Γ Α
  | .cyclicResLoan _ _ Α_c β₀ _ τ_f τs v_c =>
      (LftDead Γ (some β₀) → EndableSource D Δ Γ Α (latestFuture τ_f τs)) ∧
      v_c.EndableDying D Δ Γ Α_c
  | .box v => v.EndableDying D Δ Γ Α
  | .bot none _ => True
  | .bot (some v) _ => v.EndableDying D Δ Γ Α
  | .fnPtr .. => True
  | .adt _ _ _ _ _ υs _ => Values.EndableDying D Δ Γ Α υs
  | .ifThenElse _ _ v _ _ => v.EndableDying D Δ Γ Α

/-- Pointwise `endable_dying` of a list of values. -/
def Values.EndableDying (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (vs : List Value) : Prop :=
  match vs with
  | [] => True
  | v :: tl => v.EndableDying D Δ Γ Α ∧ Values.EndableDying D Δ Γ Α tl
end

/-- `endable_dying(𝒟, Δ, Γ, Ω)`: every binding of `Ω`, named and anonymous, in
    every frame, satisfies `endable_dying` at `Α = ∅`
    (`doc/Proofs/llbca.typ`, § Reorganizations). -/
@[typst "pendabledyingenv" [true, true, true, true] false]
def Env.EndableDying (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.EndableDying D Δ Γ ∅

@[rules "LLBCα rules for ending individual loans and borrows (without reflexivity and transitivity)", "ReorgEnd",
  typst "jreorgend" [true, true, true, true, true]]
inductive DirectReorgEnd (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω Ω' : Env) : Prop where
  | deadMutBorrow : ∀ {π : Path} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {ηs : List Lifetime},
      EnvRead Ω π (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) →
      EnvWrite Ω π (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | deadShrBorrow : ∀ {π : Path} {α : Option Lifetime}
      {τ₀ τ : BC.Value},
      EnvRead Ω π (.deadShrBorrow α τ₀ τ) →
      EnvWrite Ω π (.deadShrBorrow none τ₀ τ) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | shrBorrowKeep : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
      {τ : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ) →
      LftDead Γ α →
      LftLive Γ α₀ →
      EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ none τ) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | shrBorrowKill : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
      {τ : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ) →
      LftDead Γ (some α₀) →
      EnvWrite Ω π (.deadShrBorrow none τ₀ τ) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | shrLoan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} {v : Value},
      EnvRead Ω π (.shrLoan vis ℓ α v) →
      LftDead Γ α →
      EnvWrite Ω π (.shrLoan vis ℓ none v) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | mutBorrowKeep : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {v_c : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
      LftDead Γ α →
      LftLive Γ α₀ →
      EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | mutBorrowKill : ∀ {π_b π_l π_src : Path} {vis_l : Bool} {ℓ : LoanId}
      {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
      {τ_p_0 τ_p τ_f : BC.Value} {τs : List BC.Value}
      {v_c v_f v_src : Value} {Ω₁ : Env}
      {Α_l : BC.LftSet} {P_src : Projs},
      EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
      EnvRead Ω π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
      Path.Disjoint π_b π_l →
      LftDead Γ (some α₀) →
      ((LftLive Γ α_l ∧ α'_l = some α_l) ∨
        (LftDead Γ (some α_l) ∧ α'_l = none)) →
      EnvWrite Ω π_b
        (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC v_c.hiddenOf.toList) Ω₁ →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ (.ext Γ) Α_l Ω.loanSet v_c (τ_f :: τs) v_f →
      /- A hidden loan is absent from the BC view and a fake mutable loan is not,
         so giving one back would introduce a mutable loan into that view. In
         that case the bare value is written instead, leaving the BC view
         unchanged: `v_f` converts to exactly the hidden loan's own BC image. -/
      EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | virtualMutLoan : ∀ {π_l π_src : Path} {α₀ α : Lifetime}
      {α' : Option Lifetime} {v v_f v_src : Value}
      {τ_f : BC.Value} {τs : List BC.Value}
      {Α_l : BC.LftSet} {P_src : Projs},
      EnvRead Ω π_l (.virtualMutLoan α₀ α v τ_f τs) →
      LftDead Γ (some α₀) →
      ((LftLive Γ α ∧ α' = some α) ∨
        (LftDead Γ (some α) ∧ α' = none)) →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ (.ext Γ) Α_l Ω.loanSet v (τ_f :: τs) v_f →
      EnvWrite Ω π_l (.fakeMutLoan α' v_f) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | fakeMutLoan : ∀ {π : Path} {α : Option Lifetime} {v : Value},
      EnvRead Ω π (.fakeMutLoan α v) →
      LftDead Γ α →
      EnvWrite Ω π (.fakeMutLoan none v) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  /-- ReorgEnd-CyclicMutableBorrow-Keep: a cyclic mutable borrow is a dead
      borrow, so — exactly like `ReorgEnd-DeadMutableBorrow` — its retained
      lifetime may be dropped to `∅`. -/
  | cyclicMutBorrowKeep : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) →
      EnvWrite Ω π (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v_c) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  /-- ReorgEnd-CyclicMutableLoan -/
  | cyclicMutLoan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      LftDead Γ α →
      EnvWrite Ω π (.cyclicMutLoan vis ℓ Α_c none τ_f τs) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  /-- ReorgEnd-MutableBorrow-Cyclic: the loan sits *inside* its own borrow, so
      the borrowed value cannot be given back. The pair becomes cyclic instead;
      the future snapshots are consumed later, by `cyclicMutBorrow`. The set
      `Α_c` stored in both halves of the new pair is chosen freely. -/
  | mutBorrowCyclic : ∀ {π_b : Path} {π_l : PathElems}
      {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
      {τ_p_0 τ_p τ_f : BC.Value} {τs : List BC.Value}
      {v_c v'_c : Value},
      EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
      EnvRead Ω (π_b ++ (PathElem.deref :: π_l))
        (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
      LftDead Γ (some α₀) →
      ((LftLive Γ α_l ∧ α'_l = some α_l) ∨
        (LftDead Γ (some α_l) ∧ α'_l = none)) →
      Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c →
      /- Store the rebuilt value's conversion; later conversion of the cyclic
         borrow observes this stored type, not the retained value itself. The
         pinned initial current view is the shared core of the *original*
         borrowed value. -/
      EnvWrite Ω π_b
        (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) v'_c.toBC v'_c) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  /-- ReorgEnd-CyclicMutableBorrow: `mutBorrowKill` transposed to a cyclic pair,
      applicable once the cycle has been broken. -/
  | cyclicMutBorrow : ∀ {π_b π_l π_src : Path} {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α_l β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
      {v_c v_f v_src : Value} {Ω₁ : Env}
      {Α_l : BC.LftSet} {P_src : Projs},
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      EnvRead Ω π_l (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs) →
      Path.Disjoint π_b π_l →
      /- The stored types are exactly the dead borrow's, so the BC view of `π_b`
         does not move at all. -/
      EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v_c.hiddenOf.toList) Ω₁ →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ (.ext Γ) Α_l Ω.loanSet v_c (τ_f :: τs) v_f →
      EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | resBorrowKeep : ∀ {π : Path} {res : Bool} {ℓ : LoanId}
      {α₀ α β₀ : Lifetime} {β : Option Lifetime}
      {τ_p τ_f_0 τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) →
      LftDead Γ β → LftLive Γ β₀ →
      EnvWrite Ω π (.resBorrow res ℓ α₀ α τ_p τs β₀ none τ_f_0 τ_f) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | resBorrowActivate : ∀ {π_l π_b π_src : Path} {res_l res_b vis vis' : Bool} {ℓ : LoanId}
      {α₀ α_b β₀ β'_l : Lifetime} {α_l β_b β_l : Option Lifetime}
      {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Value} {τ_s_l τ_s_b : List BC.Value}
      {v_c v_p v_b v'_b v_l v'_l v''_l v_src : Value} {Ω₁ : Env}
      {P_src : Projs} {Α_b : BC.LftSet},
      EnvRead Ω π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
      EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
      LftDead Γ (some α₀) → Path.Disjoint π_l π_b →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_b π_b →
      subtypedValSequence D Δ (.ext Γ) (BC.LftSet.filterLe Γ (some β₀) Α_b) Ω.loanSet
        v_c (τ_p_b :: τ_s_b) v_p →
      v_b = .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p →
      v'_b = (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b v_b
        else v_b) →
      β'_l = β_l.getD β₀ →
      vis' = (vis && β_l.isSome) →
      v_l = .mutLoan vis' ℓ β₀ β'_l τ_f_l τ_s_l →
      v'_l = (if vis && β_l.isNone then .fakeMutLoan none v_l else v_l) →
      v''_l = (if res_l then
        .activatedResLoan α_l τ_p_l v_c.toBC β_l
          (latestFuture τ_f_l τ_s_l) v'_l v_c.hiddenOf.toList
        else .ghost v'_l v_c.hiddenOf.toList) →
      EnvWrite Ω π_l v''_l Ω₁ →
      EnvWrite Ω₁ π_b v'_b Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | resBorrowCyclic : ∀ {π_l : Path} {Pi_b : PathElems} {res_l res_b vis vis' : Bool} {ℓ : LoanId}
      {Α_c : BC.LftSet}
      {α₀ α_b β₀ β'_l : Lifetime} {α_l β_b β_l : Option Lifetime}
      {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Value} {τ_s_l τ_s_b : List BC.Value}
      {v_c v'_c v_b v'_b v_l v'_l v''_l : Value},
      EnvRead Ω π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
      Read v_c Pi_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
      LftDead Γ (some α₀) →
      v_b = .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b →
      v'_b = (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b v_b
        else v_b) →
      Write v_c Pi_b v'_b v'_c →
      β'_l = β_l.getD β₀ →
      vis' = (vis && β_l.isSome) →
      v_l = .cyclicResLoan vis' ℓ Α_c β₀ β'_l τ_f_l τ_s_l v'_c →
      v'_l = (if vis && β_l.isNone then .fakeMutLoan none v_l else v_l) →
      v''_l = (if res_l then
        .activatedResLoan α_l τ_p_l v'_c.toBC β_l
          (latestFuture τ_f_l τ_s_l) v'_l v_c.hiddenOf.toList else v'_l) →
      EnvWrite Ω π_l v''_l Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | cyclicResBorrow : ∀ {π_l π_b π_src : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β : Lifetime} {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Value}
      {τs τs' : List BC.Value} {v_c v_p v_src : Value} {Ω₁ : Env}
      {P_src : Projs} {Α_b : BC.LftSet},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) →
      EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') →
      Path.Disjoint π_l π_b →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_b π_b →
      subtypedValSequence D Δ (.ext Γ) (BC.LftSet.filterLe Γ (some β₀) Α_b) Ω.loanSet
        v_c (τ_p :: τs') v_p →
      EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β τ_f τs) v_c.hiddenOf.toList) Ω₁ →
      EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | cyclicResBorrowMutReturn : ∀ {π_l π_src : Path} {Pi_b : PathElems}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {β_b β'_l : Option Lifetime}
      {τ_f τ_b_0 τ_b τ_p : BC.Value} {τs τs' : List BC.Value}
      {v_c v'_c v_p v_f v'_f v_src : Value} {P_src : Projs} {Α_l : BC.LftSet},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c) →
      Read v_c Pi_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') →
      LftDead Γ (some β₀) →
      Write v_c Pi_b (.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs') []) v'_c →
      subtypedValSequence D Δ (.ext Γ) (BC.LftSet.filterLe Γ (some β₀) Α_c) Ω.loanSet
        v'_c (τ_p :: τs') v_p →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ (.ext Γ) Α_l Ω.loanSet v_p (τ_f :: τs) v_f →
      β'_l = Γ.endLft (some β_l) →
      v'_f = (if vis then .fakeMutLoan β'_l v_f else v_f) →
      EnvWrite Ω π_l v'_f Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | cyclicResBorrowKeep : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value},
      EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) →
      LftDead Γ β → LftLive Γ β₀ →
      EnvWrite Ω π (.cyclicResBorrow ℓ Α_c β₀ none τ_f_0 τ_f τ_p τs) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | activatedResBorrow : ∀ {π : Path} {α α' β β' : Option Lifetime}
      {τ_p τ_f : BC.Value} {v_b : Value},
      EnvRead Ω π (.activatedResBorrow α τ_p β τ_f v_b) →
      α' = Γ.endLft α →
      β' = Γ.endLft β →
      EnvWrite Ω π (.activatedResBorrow α' τ_p β' τ_f v_b) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | resLoanKeep : ∀ {π : Path} {res vis : Bool} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ_f : BC.Value} {τs : List BC.Value} {v_c : Value},
      EnvRead Ω π (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) →
      LftDead Γ α → LftLive Γ α₀ →
      EnvWrite Ω π (.resLoan res ℓ α₀ none τ_p v_c vis β₀ β τ_f τs) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | activatedResLoan : ∀ {π : Path} {α α' β β' : Option Lifetime}
      {τ_p τ_c τ_f : BC.Value} {v_l : Value} {ηs : List Lifetime},
      EnvRead Ω π (.activatedResLoan α τ_p τ_c β τ_f v_l ηs) →
      α' = Γ.endLft α →
      β' = Γ.endLft β →
      EnvWrite Ω π (.activatedResLoan α' τ_p τ_c β' τ_f v_l ηs) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  /-- ReorgEnd-EnlargeCyclicSets: enlarge the sets stored in cyclic values while
      ending lifetimes. -/
  | enlargeCyclicSets :
      EnlargeCyclicSets Γ Ω Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'

/-- Runtime lifetime cleanup in the supplied target context `Γ`.

    As for `Reorg` below, the reference states reflexivity and transitivity as
    rules of the judgement; here the judgement is the reflexive-transitive
    closure of the direct rules above. -/
@[typst "jreorgend" [true, true, true, true, true]]
def ReorgEnd (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω Ω' : Env) : Prop :=
  Relation.ReflTransGen (DirectReorgEnd D Δ Γ) Ω Ω'

/-- `{η ↦ η', η' ↦ η}`: the swap of the lifetimes `η` and `η'`. -/
@[typst "lswap" [true, true] false]
def lftSwap (η η' : Lifetime) (α : Lifetime) : Lifetime :=
  if α = η then η' else if α = η' then η else α

/-- `π_c` is a *typed hidden position* of `Ω` (`doc/Proofs/llbca.typ`, § Reorganizations),
    a position which BC places cannot reach: the content of a CMB, the fields of a folded ADT
    value, the content of a VML, an RL or a CRL, the content `v_b` of an ARB and the part
    `v_l` of an ARL. The reference states it in prose; the Lean has one disjunct per listed
    position, in the same order. -/
def Env.TypedHiddenPos (Ω : Env) (π_c : Path) : Prop :=
  ∃ (π_p : Path) (v_p : Value), EnvRead Ω π_p v_p ∧
    ((∃ (ℓ : LoanId) (Α_c : BC.LftSet) (α : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value)
        (v_c : Value),
        v_p = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c ∧
        π_c = π_p ++ ([.cycle] : PathElems)) ∨
     (∃ (T : String) (n : Nat) (αs? : Option (List (Option Lifetime))) (τs : List BC.Value)
        (vs : List Value) (ηs : List Lifetime) (f : Nat),
        v_p = .adt T n false αs? τs vs ηs ∧ f < vs.length ∧
        π_c = π_p ++ ([.field f] : PathElems)) ∨
     (∃ (α₀ α : Lifetime) (v_l : Value) (τ_f : BC.Value) (τ_s : List BC.Value),
        v_p = .virtualMutLoan α₀ α v_l τ_f τ_s ∧
        π_c = π_p ++ ([.loan] : PathElems)) ∨
     (∃ (res : Bool) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Value)
        (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Value)
        (τ_s : List BC.Value),
        v_p = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s ∧
        π_c = π_p ++ ([.loan] : PathElems)) ∨
     (∃ (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ β : Lifetime) (τ_f : BC.Value)
        (τ_s : List BC.Value) (v_c : Value),
        v_p = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c ∧
        π_c = π_p ++ ([.loan] : PathElems)) ∨
     (∃ (α β : Option Lifetime) (τ_p τ_f : BC.Value) (v_b : Value),
        v_p = .activatedResBorrow α τ_p β τ_f v_b ∧
        π_c = π_p ++ ([.loan] : PathElems)) ∨
     (∃ (α β : Option Lifetime) (τ_p τ_c τ_f : BC.Value) (v_l : Value) (ηs : List Lifetime),
        v_p = .activatedResLoan α τ_p τ_c β τ_f v_l ηs ∧
        π_c = π_p ++ ([.loan] : PathElems)))

/-- `ghost_unused(𝒟, Δ, Ω, π, Ω')` (`doc/Proofs/llbca.typ`, § Reorganizations): no typing
    of an enclosing typed hidden position uses the list of the ghost holder at `π`. For every
    typed hidden position `π_c` that is a prefix of `π` (possibly `π` itself),
    `∀ c, c', Γ', Α', τ. Ω(π_c) = c ∧ Ω'(π_c) = c' ∧ has_type(𝒟, Δ, Γ', Α', c, τ) ⇒
    has_type(𝒟, Δ, Γ', Α', c', τ)`. -/
@[typst "pghostunused" [true, true, true, true, true] false]
def ghostUnused (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) (π : Path) (Ω' : Env) : Prop :=
  ∀ π_c : Path, Ω.TypedHiddenPos π_c → π_c.IsPrefix π →
    ∀ (c c' : Value) (Γ' : LftCtx) (Α' : BC.LftSet) (τ : BC.Value),
      EnvRead Ω π_c c ∧ EnvRead Ω' π_c c' ∧ HasType D Δ Γ' Α' c τ →
      HasType D Δ Γ' Α' c' τ

@[rules "LLBCα reorganization rules (without reflexivity and transitivity)", "Reorg",
  typst "jreorg" [true, true, true, true, true, true]]
inductive DirectReorg (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop where
  /- `Reorg-Equiv`: a lifetime context may be replaced by an equivalent one,
     the environment being left untouched. -/
  | equiv :
      Γ.Le Γ' →
      Γ'.Le Γ →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | freshLifetime : ∀ {α : Lifetime},
      (hfresh : Γ.fresh α) →
      α ∉ Ω.lifetimesNL →
      Γ' = Γ.addLive α →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-AddConstraint: the proofs that the extended context is well formed,
      required by `LftCtx.addConstraint`, follow from the premises. -/
  | addConstraint : ∀ {α β : Lifetime},
      (hα : LftLive Γ.toBC α) →
      (hβ : LftLive Γ.toBC β) →
      Γ' = Γ.addConstraint ⟨α, β⟩ (Finset.mem_sdiff.mp hα).1 (Finset.mem_sdiff.mp hβ).1
        (Finset.mem_sdiff.mp hα).2 →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-AddHiddenConstraint: record a hidden constraint `λ ≤ η` justified by
      `hidden_constraints_valid`. The proofs that the extended context is well formed,
      required by `LftCtx.addConstraint`, follow from the first two premises. -/
  | addHiddenConstraint : ∀ {«λ» η : Lifetime},
      (hlive : LftLive Γ.toBC «λ») →
      (hη : η ∈ Γ.hidden) →
      Γ' = Γ.addConstraint ⟨«λ», η⟩ (Finset.mem_sdiff.mp hlive).1 (Γ.hiddenLive hη)
        (Finset.mem_sdiff.mp hlive).2 →
      HiddenConstraintsValid Γ' Ω →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /- `Reorg-CollapseLifetimes`. See `BC.DirectReorg.collapseLifetimes`: `σ`
     collapses the single non-frozen, non-hidden lifetime `α` onto `β` and fixes
     every other lifetime, `Γ ⊢ α = β` keeping the collapse sound. A hidden `α` is
     excluded: collapsing it could merge the hidden lists of two ADT values. The
     resulting context `σ(Γ)` is stated with the relation `LftCtx.IsSubst`, the
     operation not being total on well-formed LLBC^α lifetime contexts. -/
  | collapseLifetimes : ∀ {σ : Lifetime → Lifetime} {α β : Lifetime},
      (hmap : σ α = β) →
      (heq : BC.LftEq Γ (some α) (some β)) →
      α ∉ Γ.frozen →
      α ∉ Γ.hidden →
      (hfixed : ∀ α' ≠ α, σ α' = α') →
      LftCtx.IsSubst σ Γ Γ' →
      Ω' = Env.substLifetimes σ Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | substLifetimes : ∀ {σ : Lifetime → Lifetime},
      (hinj : Function.Injective σ) →
      (hfixed : ∀ α ∈ Γ.frozen, σ α = α) →
      LftCtx.IsSubst σ Γ Γ' →
      Env.substLifetimes σ Ω = Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-RenameHidden: rename the hidden (or dead) lifetime `η` to a fresh `η'`; the
      layout annotations are left unchanged (`σ_nl`). -/
  | renameHidden : ∀ {η η' : Lifetime} {σ : Lifetime → Lifetime},
      η ∈ Γ.hidden ∨ Γ.fresh η →
      η' ∉ Γ.lifetimes ∪ Ω.lifetimeSet →
      σ = lftSwap η η' →
      LftCtx.IsSubst σ Γ Γ' →
      Env.substLifetimesNL σ Ω = Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-UnwrapGhost: replace a ghost holder `GH(v, η⃗)` by its content `v` when no
      lifetime of `η⃗` occurs outside layout annotations in the BC image of `v`, and no typing
      of an enclosing typed hidden position uses `η⃗` (`ghostUnused`). The context is
      unchanged (the Lean-only premise `Γ' = Γ`, which the generated document substitutes). -/
  | unwrapGhost : ∀ {π : Path} {v : Value} {ηs : List Lifetime},
      Γ' = Γ →
      EnvRead Ω π (.ghost v ηs) →
      ηs.toFinset ∩ v.toBC.lifetimes = ∅ →
      EnvWrite Ω π v Ω' →
      ghostUnused D Δ Ω π Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | subtype :
      Γ' = Γ →
      EnvSubtype D Δ (.ext Γ) Ω Ω' →
      Env.AllValidLifetimes Γ Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-Subtype-Exists: simulates the BC rule of the same name. It hides the
      lifetimes `Α`, reveals the hidden lifetimes `Β`, whose hidden constraints are
      replaced by the constraints `C`, and records the hidden constraints `C_H`.
      The target context `Γ''` is the parameter `Γ'` (the Lean-only premise
      `Γ' = Γ''`, which the generated document substitutes). Unlike the BC rule of
      the same name, which writes its target context as a record with embedded
      well-formedness proofs, `Γ''` is stated with `LftCtx.IsRecord`: the
      well-formedness conditions of the hidden lifetimes of an LLBC^α lifetime
      context make the record a relation. -/
  | subtypeExists : ∀ {Α Β : Finset Lifetime} {C C_H : Finset BC.LftConstraint}
      {Ω₁ : Env} {Γ₁ : BC.ExtLftCtx} {Γ'' : LftCtx},
      Α ⊆ Γ.toBC.live →
      Α ∩ Γ.frozen = ∅ →
      (∀ c ∈ Γ.toBC.constraints, c.shorter ≠ c.longer → c.shorter ∉ Α ∧ c.longer ∉ Α) →
      Β ⊆ Γ.hidden →
      (↑C : Set BC.LftConstraint) ⊆ {c | ∃ «λ» ∈ Γ.toBC.live \ Α, ∃ β ∈ Β, c = ⟨«λ», β⟩} →
      (↑C_H : Set BC.LftConstraint) ⊆
        {c | ∃ «λ» ∈ Γ.toBC.live \ Α, ∃ η ∈ Γ.hidden \ Β, c = ⟨«λ», η⟩} →
      Env.Rehide (Α ∪ Β) Ω Ω₁ →
      Γ₁ = ⟨Γ.extendC (C ∪ C_H), Α ∪ Β, ∅⟩ →
      EnvSubtype D Δ Γ₁ Ω₁ Ω' →
      Γ''.IsRecord Γ.live Γ.frozen
        (Γ.constraints.filter (fun c => c.longer ∉ Β ∧ (c.shorter = c.longer → c.shorter ∉ Α))
          ∪ C ∪ C_H)
        ((Γ.hidden \ Β) ∪ Α) →
      (∀ c ∈ Γ.constraints, c.longer ∈ Β → BC.LftLe Γ'' (some c.shorter) (some c.longer)) →
      Env.AllValidLifetimes Γ'' Ω' →
      HiddenWf D Γ'' Ω' →
      Γ' = Γ'' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-EnlargeCyclicSets -/
  | enlargeCyclicSets :
      EnlargeCyclicSets Γ Ω Ω' →
      Γ' = Γ →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | endLifetimes : ∀ {Α : Finset Lifetime} {Ω_e : Env},
      BC.EndableLifetimeCtx Γ Α →
      Α ∩ Γ.hidden = ∅ →
      Env.EndableDying D Δ (Γ.killSet Α) Ω →
      Γ' = Γ.killSet Α →
      ReorgEnd D Δ (Γ.killSet Α) Ω Ω_e →
      Ω_e.noLifetimeFor (Γ.killSet Α) →
      /- Phase-exit condition: no cycle may be left broken when the phase ends,
         which is exactly the simulation invariant's own requirement. -/
      Ω_e.ClosedCycles →
      Env.EndLifetimes D (Γ.killSet Α) Ω_e Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | freshSymbolic : ∀ {s : SymbolId} {p : BC.Place} {π : Path}
      {q : Option (SymbolId × Bool)} {v_lit : Literal},
      s ∉ Ω.symbols →
      Place Γ Ω p .mut (.lit q v_lit) π →
      (q = none ∨ ∃ s₀, q = some (s₀, false)) →
      EnvWrite Ω π (.lit (some (s, true)) v_lit) Ω' →
      Γ' = Γ →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | addIfThenElseTrue : ∀ {s : SymbolId} {p p' : BC.Place} {π π' : Path}
      {w v : Value} {τ' : BC.Value} {vis transparent : Bool},
      Place Γ Ω p .immut w π →
      w.unghost = .lit (some (s, vis)) ⟨transparent, .bool true⟩ →
      Place Γ Ω p' .mut v π' →
      BC.Compat D v.toBC τ' →
      τ'.AllValidLifetimes Γ →
      τ'.WellFormed D Δ.toBC →
      EnvWrite Ω π' (.ifThenElse s true v τ' τ') Ω' →
      Γ' = Γ →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | addIfThenElseFalse : ∀ {s : SymbolId} {p p' : BC.Place} {π π' : Path}
      {w v : Value} {τ' : BC.Value} {vis transparent : Bool},
      Place Γ Ω p .immut w π →
      w.unghost = .lit (some (s, vis)) ⟨transparent, .bool false⟩ →
      Place Γ Ω p' .mut v π' →
      BC.Compat D v.toBC τ' →
      τ'.AllValidLifetimes Γ →
      τ'.WellFormed D Δ.toBC →
      EnvWrite Ω π' (.ifThenElse s false v τ' τ') Ω' →
      Γ' = Γ →
      DirectReorg D Δ Γ Ω Γ' Ω'

/-- The full reorganization judgement.

    The reference states `Reorg-Refl` and `Reorg-Trans` as rules of the
    judgement itself. Here the judgement is instead the reflexive-transitive
    closure of the direct rules above, so those two have no constructor of their
    own and do not appear in the generated document. The two presentations are
    equivalent. -/
@[typst "jreorg" [true, true, true, true, true, true]]
def Reorg (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop :=
  Relation.ReflTransGen
    (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2)
    (Γ, Ω) (Γ', Ω')

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Value.EndLifetimes.lit
attribute [docRule "Var"] Value.EndLifetimes.var
attribute [docRule "MutLoan"] Value.EndLifetimes.mutLoan
attribute [docRule "CyclicMutLoan"] Value.EndLifetimes.cyclicMutLoan
attribute [docRule "FakeMutableLoan"] Value.EndLifetimes.fakeMutLoan
attribute [docRule "SharedLoan"] Value.EndLifetimes.shrLoan
attribute [docRule "SharedBorrow"] Value.EndLifetimes.shrBorrow
attribute [docRule "DeadSharedBorrow"] Value.EndLifetimes.deadShrBorrow
attribute [docRule "ReservedBorrow"] Value.EndLifetimes.resBorrow
attribute [docRule "ActivatedReservedBorrow"] Value.EndLifetimes.activatedResBorrow
attribute [docRule "CyclicReservedBorrow"] Value.EndLifetimes.cyclicResBorrow
attribute [docRule "ReservedLoan"] Value.EndLifetimes.resLoan
attribute [docRule "ActivatedReservedLoan"] Value.EndLifetimes.activatedResLoan
attribute [docRule "Ghost"] Value.EndLifetimes.ghost
attribute [docRule "CyclicReservedLoan"] Value.EndLifetimes.cyclicResLoan
attribute [docRule "Box"] Value.EndLifetimes.box
attribute [docRule "Bottom-None"] Value.EndLifetimes.botNone
attribute [docRule "Bottom-Some"] Value.EndLifetimes.botSome
attribute [docRule "Tuple"] Value.EndLifetimes.tuple
attribute [docRule "MutBorrow"] Value.EndLifetimes.mutBorrow
attribute [docRule "DeadMutBorrow"] Value.EndLifetimes.deadMutBorrow
attribute [docRule "CyclicMutBorrow"] Value.EndLifetimes.cyclicMutBorrow
attribute [docRule "VirtualMutLoan"] Value.EndLifetimes.virtualMutLoan
attribute [docRule "Adt"] Value.EndLifetimes.adt
attribute [docRule "Cons"] Value.EndLifetimes.cons
attribute [docRule "FnPtr"] Value.EndLifetimes.fnPtr
attribute [docRule "IfThenElse"] Value.EndLifetimes.ifThenElse

attribute [docRule "DeadMutableBorrow"] DirectReorgEnd.deadMutBorrow
attribute [docRule "DeadSharedBorrow"] DirectReorgEnd.deadShrBorrow
attribute [docRule "SharedBorrow-Keep"] DirectReorgEnd.shrBorrowKeep
attribute [docRule "SharedBorrow-Kill"] DirectReorgEnd.shrBorrowKill
attribute [docRule "SharedLoan"] DirectReorgEnd.shrLoan
attribute [docRule "MutableBorrow-Keep"] DirectReorgEnd.mutBorrowKeep
attribute [docRule "MutableBorrow-Kill"] DirectReorgEnd.mutBorrowKill
attribute [docRule "VirtualMutLoan"] DirectReorgEnd.virtualMutLoan
attribute [docRule "FakeMutableLoan"] DirectReorgEnd.fakeMutLoan
attribute [docRule "CyclicMutableBorrow-Keep"] DirectReorgEnd.cyclicMutBorrowKeep
attribute [docRule "CyclicMutableLoan"] DirectReorgEnd.cyclicMutLoan
attribute [docRule "MutableBorrow-Cyclic"] DirectReorgEnd.mutBorrowCyclic
attribute [docRule "CyclicMutableBorrow"] DirectReorgEnd.cyclicMutBorrow
attribute [docRule "ReservedBorrow-Keep"] DirectReorgEnd.resBorrowKeep
attribute [docRule "ReservedBorrow-Activate", docKeepEqualities] DirectReorgEnd.resBorrowActivate
attribute [docRule "ReservedBorrow-Cyclic", docKeepEqualities] DirectReorgEnd.resBorrowCyclic
attribute [docRule "CyclicReservedBorrow"] DirectReorgEnd.cyclicResBorrow
attribute [docRule "CyclicReservedBorrow-MutableReturn"] DirectReorgEnd.cyclicResBorrowMutReturn
attribute [docRule "CyclicReservedBorrow-Keep"] DirectReorgEnd.cyclicResBorrowKeep
attribute [docRule "ActivatedReservedBorrow"] DirectReorgEnd.activatedResBorrow
attribute [docRule "ReservedLoan-Keep"] DirectReorgEnd.resLoanKeep
attribute [docRule "ActivatedReservedLoan"] DirectReorgEnd.activatedResLoan
attribute [docRule "EnlargeCyclicSets"] DirectReorgEnd.enlargeCyclicSets

attribute [docRule "Equiv"] DirectReorg.equiv
attribute [docRule "FreshLifetime"] DirectReorg.freshLifetime
attribute [docRule "AddConstraint"] DirectReorg.addConstraint
attribute [docRule "AddHiddenConstraint"] DirectReorg.addHiddenConstraint
attribute [docRule "CollapseLifetimes"] DirectReorg.collapseLifetimes
attribute [docRule "SubstLifetimes"] DirectReorg.substLifetimes
attribute [docRule "RenameHidden", docKeepEqualities] DirectReorg.renameHidden
attribute [docRule "UnwrapGhost"] DirectReorg.unwrapGhost
attribute [docRule "Subtype"] DirectReorg.subtype
attribute [docRule "Subtype-Exists", docKeepEqualities] DirectReorg.subtypeExists
attribute [docRule "EnlargeCyclicSets"] DirectReorg.enlargeCyclicSets
attribute [docRule "EndLifetimes"] DirectReorg.endLifetimes
attribute [docRule "FreshSymbolic"] DirectReorg.freshSymbolic
attribute [docRule "AddIfThenElse-True"] DirectReorg.addIfThenElseTrue
attribute [docRule "AddIfThenElse-False"] DirectReorg.addIfThenElseFalse

end BorrowCheck.LLBCA

end
