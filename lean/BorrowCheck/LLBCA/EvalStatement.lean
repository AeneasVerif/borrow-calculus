/-
  BorrowCheck.LLBCA.EvalStatement — Statement and block evaluation for LLBC^α

  See `doc/Proofs/llbca.typ` (§ Statement evaluation) for the canonical rules.

  Two differences from BC (`doc/BC/13-statements.typ`):

  * evaluation is indexed by a **fuel** `n`, because a function may diverge — by
    looping or by recursing — so the outcomes of BC are extended with
    `out_of_fuel`;
  * LLBC^α evaluation is *concrete*, so a statement evaluates to a **single**
    outcome rather than to a set of outcomes.
-/
module

public import BorrowCheck.BC.Statement
public import BorrowCheck.BC.Substitution
public import BorrowCheck.BC.EvalStatement
public import BorrowCheck.LLBCA.EvalRvalue
public import BorrowCheck.LLBCA.Overwritable
public import BorrowCheck.LLBCA.Compatibility
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Refinement
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Statement Block Lifetime)

/-! ### Outcomes

The results `r` are BC's (`BC.Result`): `()`, `return`, `break n` and
`continue n`. -/

/-- An *outcome* of evaluating an LLBC^α statement: the program aborted, the fuel
    index was exhausted, or control was given back with a result, a lifetime
    context, symbol facts and an environment. -/
inductive Outcome where
  /-- `abort` -/
  | abort : Outcome
  /-- `out_of_fuel` -/
  | outOfFuel : Outcome
  /-- `(r, Γ, S, Ω)` -/
  | state : BC.Result → LftCtx → SymbolFacts → Env → Outcome
  deriving Inhabited

/-- `o.isUnit`: the outcome gave control back with `()`. -/
@[typst "oisunit" [true] false]
def Outcome.isUnit (o : Outcome) : Prop :=
  ∃ Γ S Ω, o = .state .unit Γ S Ω

/-- `o.isAbort` -/
@[typst "oisabort" [true] false]
def Outcome.isAbort (o : Outcome) : Prop := o = .abort

/-- `o.isOutOfFuel` -/
@[typst "oisoutoffuel" [true] false]
def Outcome.isOutOfFuel (o : Outcome) : Prop := o = .outOfFuel

/-- `lift o`: the outcome `o` seen from one loop level further out.

    BC's `lift` extended with `out_of_fuel`. Partial on purpose: it is undefined
    on `()`, which `Eval-Loop-Exit` therefore rules out, and on `continue 0`,
    which loops back instead of leaving the loop. -/
@[typst "olift" [true] false]
def Outcome.lift : Outcome → Option Outcome
  | .abort => some .abort
  | .outOfFuel => some .outOfFuel
  | .state .unit _ _ _ => none
  | .state .«return» Γ S Ω => some (.state .«return» Γ S Ω)
  | .state (.break 0) Γ S Ω => some (.state .unit Γ S Ω)
  | .state (.break (n + 1)) Γ S Ω => some (.state (.break n) Γ S Ω)
  | .state (.continue 0) _ _ _ => none
  | .state (.continue (n + 1)) Γ S Ω => some (.state (.continue n) Γ S Ω)

/-! ### Entering a function body -/

/-- `Ω_(f_d)(σ, v⃗)`: the *callee frame* a function body starts from — the local
    variables and the output variable at `⊥`, the input variables at the argument
    values `υs`. The bottom values retain their `σ`-instantiated declared
    types as layout annotations; binders carry no types.

    The LLBC^α counterpart of BC's `FunDecl.env`, with the variables pushed in
    the same order — first the output variable, then the inputs, then the
    locals — so the list runs locals-last-declared first and the output variable
    last. It carries *no* `Frame`: `Eval-Call-Body-Return` and
    `Eval-Call-Body-Stop` push the frame themselves, so that their environment
    subtyping premise can pin the caller's frames. -/
@[typst "denvcall" [true, true, true] false]
def FunDecl.envCall (f_d : BC.FunDecl) (σ : BC.Subst) (υs : Nat → Value) : Env :=
  ⟨ (f_d.locals.map
        (fun p => EnvElem.binding (.named p.1)
          (.bot none (p.2.subst σ)))).reverse ++
    (f_d.inputs.zipIdx.map
        (fun q => EnvElem.binding (.named q.1.1) (υs q.2))).reverse ++
    [EnvElem.binding (.named BC.outVar)
      (.bot none (f_d.output.subst σ))] ⟩

/-- `fresh_subst(σ, f_d, Γ, ᾱ, τ⃗, Ω)`: `σ` renames the lifetimes that `f_d` does
    not bind injectively, and away from everything the call site already knows
    about — the live lifetimes of `Γ`, the lifetime arguments `ᾱ`, the lifetimes
    of the type arguments `τ⃗`, and the lifetimes of `Ω`.

    Injectivity is required only *off* the signature lifetimes: BC permits
    duplicate lifetime arguments, as in `f⟨α, α⟩(…)`, so a globally injective
    `σ` could not exist. -/
@[typst "psubstfresh" [true, true, true, true, true, true] false]
def SubstFresh (σ : BC.Subst) (f_d : BC.FunDecl) (Γ : LftCtx)
    (αs : List Lifetime) (τs : List BC.Value) (Ω : Env) : Prop :=
  (∀ β β', β ∉ f_d.lifetimes → β' ∉ f_d.lifetimes →
    σ.applyLft β = σ.applyLft β' → β = β') ∧
  (∀ β, β ∉ f_d.lifetimes →
    ¬ BC.LftLive Γ (σ.applyLft β) ∧
    σ.applyLft β ∉ αs ∧
    (∀ τ ∈ τs, σ.applyLft β ∉ τ.allLifetimes) ∧
    σ.applyLft β ∉ Ω.lifetimeSet)

/-! ### Statement and block evaluation

`EvalStmt` and `EvalBlock` are mutually defined, exactly as in BC: a `loop`, a
`switch` and a `match` all evaluate blocks, a block evaluates statements, and a
`call` evaluates the body of the callee. Lean requires the two inductives of a
`mutual` block to share the *same* parameters, so everything but `𝒟` and `Δ` is
an *index*; the project convention of stating a judgement with parameters and
equality premises is still followed, since every constructor binds the indices it
concludes on and relates them by explicit equality premises. -/

mutual

/-- Statement evaluation judgement: `𝒟, Δ, Γ, S, Ω ⊢_n s ⇓ o`. -/
@[rules "LLBCα statement evaluation rules", "Eval",
  typst "jevalstmtfuel" [true, true, true, true, true, true, true, true]]
inductive EvalStmt (D : BC.DeclCtx) (Δ : TyVarCtx) :
    LftCtx → SymbolFacts → Env → Nat → Statement → Outcome → Prop where
  /-- Eval-Abort -/
  | abort : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {s : Statement} {o : Outcome},
      s = .abort →
      o = .abort →
      EvalStmt D Δ Γ S Ω n s o
  /-- Eval-Nop -/
  | nop : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {s : Statement} {o : Outcome},
      s = .nop →
      o = .state .unit Γ S Ω →
      EvalStmt D Δ Γ S Ω n s o
  /-- Eval-Return -/
  | «return» : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {s : Statement} {o : Outcome},
      s = .return →
      o = .state .«return» Γ S Ω →
      EvalStmt D Δ Γ S Ω n s o
  /-- Eval-Break -/
  | «break» : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {s : Statement} {o : Outcome}
      {m : Nat},
      s = .break m →
      o = .state (.break m) Γ S Ω →
      EvalStmt D Δ Γ S Ω n s o
  /-- Eval-Continue -/
  | «continue» : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {s : Statement} {o : Outcome}
      {m : Nat},
      s = .continue m →
      o = .state (.continue m) Γ S Ω →
      EvalStmt D Δ Γ S Ω n s o
  /-- Eval-Assign: evaluate the rvalue, access the forgettable destination, write
      the rvalue there, and move the overwritten value `v_dest` to a fresh
      anonymous binding at the front of the resulting environment.

      The destination must also be overwritable with the rvalue held.
      BC forgettability follows from `Forgettable.toBC`. -/
  | assign : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {s : Statement} {o : Outcome}
      {p rv v_rv Ω₁ v_dest π_dest Ω₂ Ω'},
      s = .assign p rv →
      EvalRv D Δ Γ S Ω rv v_rv Ω₁ →
      Place Γ Ω₁ p .mut v_dest π_dest →
      Forgettable D Δ Γ ∅ false v_dest →
      Overwritable (Env.consAnon v_rv Ω₁) v_dest →
      Compat D v_rv v_dest →
      EnvWrite Ω₁ π_dest v_rv Ω₂ →
      Ω' = Ω₂.pushAnon v_dest →
      o = .state .unit Γ S Ω' →
      EvalStmt D Δ Γ S Ω n s o
  /-- Eval-Free: the box disappears, but the value it held is kept, in a fresh
      anonymous binding — as if `*p := ⊥` had been run — because the borrows
      inside it may still need tracking.

      The payload must be forgettable and overwritable. BC forgettability of
      `v.toBC` follows from `Forgettable.toBC`. -/
  | free : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {s : Statement} {o : Outcome}
      {p v π τ_b Ω₁ Ω'},
      s = .free p →
      Place Γ Ω p .mut (.box v) π →
      Forgettable D Δ Γ ∅ false v →
      Overwritable Ω v →
      BC.Compat D τ_b (.box v.toBC) →
      EnvWrite Ω π (.bot none τ_b) Ω₁ →
      Ω' = Ω₁.pushAnon v →
      o = .state .unit Γ S Ω' →
      EvalStmt D Δ Γ S Ω n s o
  /-- Eval-Switch-Branch -/
  | switchBranch : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {s : Statement}
      {o : Outcome} {p π lv b_i} {q : Option (SymbolId × Bool)}
      {transparent : Bool} {i : Nat}
      {branches : List (BC.Literal.Val × Block)} {fallback : Option Block},
      s = .switch p branches fallback →
      Place Γ Ω p .immut (.lit q ⟨transparent, lv⟩) π →
      branches[i]? = some (lv, b_i) →
      EvalBlock D Δ Γ S Ω n b_i o →
      EvalStmt D Δ Γ S Ω n s o
  /-- Eval-Switch-Fallback -/
  | switchFallback : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {s : Statement}
      {o : Outcome} {p π lv b_other} {q : Option (SymbolId × Bool)} {transparent : Bool}
      {branches : List (BC.Literal.Val × Block)},
      s = .switch p branches (some b_other) →
      Place Γ Ω p .immut (.lit q ⟨transparent, lv⟩) π →
      (∀ br ∈ branches, br.1 ≠ lv) →
      EvalBlock D Δ Γ S Ω n b_other o →
      EvalStmt D Δ Γ S Ω n s o
  /-- Eval-Match: select the concrete constructor's branch and refine its entry state. -/
  | «match» : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {s : Statement}
      {o : Outcome} {p T c cons αs? τs vs π Ω_l b_l} {l : Nat}
      {branches : List (Nat × Block)},
      s = .match p branches →
      Place Γ Ω p .immut (.adt T c cons αs? τs vs) π →
      branches[l]? = some (c, b_l) →
      RawRefine D Δ Γ S Ω Ω_l →
      EvalBlock D Δ Γ S Ω_l n b_l o →
      EvalStmt D Δ Γ S Ω n s o
  /-- Eval-Loop-OutOfFuel -/
  | loopOutOfFuel : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {s : Statement}
      {o : Outcome} {b},
      s = .loop b →
      n = 0 →
      o = .outOfFuel →
      EvalStmt D Δ Γ S Ω n s o
  /-- Eval-Loop-Continue: the body loops back, and the loop runs again from the
      state it reached. As in BC's `Eval-Loop`, the body is evaluated from a
      *widened* entry state `(Γ₁, Ω₁)`. -/
  | loopContinue : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {s : Statement}
      {o : Outcome} {b n' Γ₁ Ω₁ Γ' S' Ω'},
      s = .loop b →
      n = n' + 1 →
      Γ.Le Γ₁ →
      EnvSubtype D Δ Γ S Ω Ω₁ →
      Env.AllValidLifetimes Γ₁ Ω₁ →
      EvalBlock D Δ Γ₁ S Ω₁ n' b (.state (.continue 0) Γ' S' Ω') →
      EvalStmt D Δ Γ' S' Ω' n' s o →
      EvalStmt D Δ Γ S Ω n s o
  /-- Eval-Loop-Exit: the body leaves the loop, and its outcome is transmitted
      one loop level further out. `lift` is undefined on `()` and on
      `continue 0`, which is what keeps this rule and `Eval-Loop-Continue`
      disjoint and what enforces BC's `r' ≠ ()` premise. -/
  | loopExit : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {s : Statement} {o' : Outcome}
      {b n' Γ₁ Ω₁ o},
      s = .loop b →
      n = n' + 1 →
      Γ.Le Γ₁ →
      EnvSubtype D Δ Γ S Ω Ω₁ →
      Env.AllValidLifetimes Γ₁ Ω₁ →
      EvalBlock D Δ Γ₁ S Ω₁ n' b o →
      o.lift = some o' →
      EvalStmt D Δ Γ S Ω n s o'
  /-- Eval-Call-OutOfFuel -/
  | callOutOfFuel : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {s : Statement}
      {o : Outcome} {p f} {αs : List Lifetime} {τs : List BC.Value}
      {ops : List BC.Operand},
      s = .call p f αs τs ops →
      n = 0 →
      o = .outOfFuel →
      EvalStmt D Δ Γ S Ω n s o
  /-- Eval-Call-Body-Return: the callee returned. The output value is *moved* out
      of `@out`. It may first be widened in place to a moveable view.
      Every remaining binding of the
      callee frame must then be forgettable, the frame is popped,
      and the output value is written at the destination, the overwritten value
      going to an anonymous binding.

      As in `Eval-Assign`, the destination must be forgettable and overwritable
      with the output held. BC forgettability follows from `Forgettable.toBC`. -/
  | callBodyReturn : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {s : Statement}
      {o : Outcome}
      {p f f_d n' σ Γ₁ Γ' S' Ω'₁ v_o π_o Ω'₂ Ω'₃ Ω'₄ v_out
       v_dest π_dest Ω'₅ Ω''} {m : Nat} {Ω_c Ω_e : Env}
      {αs : List Lifetime} {τs : List BC.Value} {ops : List BC.Operand}
      {Ωs : Nat → Env} {υs : Nat → Value},
      s = .call p f αs τs ops →
      n = n' + 1 →
      D.HasFunDecl f f_d →
      αs.length = f_d.lifetimes.length →
      τs.length = f_d.typeVars.length →
      (∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ) →
      m = ops.length →
      m = f_d.inputs.length →
      (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α)) →
      (∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a)) →
      Ωs 0 = Ω →
      (∀ k < m, ∀ op_k, ops[k]? = some op_k →
        EvalOp D Δ Γ S
          (Env.consAnonList ((List.range k).map υs).reverse (Ωs k))
          op_k (υs k)
          (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))) →
      (∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
        HasType D Δ Γ ∅ (υs k) (τ.subst σ)) →
      SubstFresh σ f_d Γ αs τs (Ωs m) →
      Γ₁ = Γ.freeze →
      EnvSubtype D Δ Γ₁ S
        ((FunDecl.envCall f_d σ υs).pushCallFrame (Ωs m))
        Ω_e →
      Ω_e = Ω_c.pushCallFrame (Ωs m) →
      EvalBlock D Δ Γ₁ S Ω_e n' (BC.Block.subst σ f_d.body)
        (.state .«return» Γ' S' Ω'₁) →
      Γ'.Le Γ₁ →
      Place Γ' Ω'₁ BC.outPlace .mut v_o π_o →
      Subtype D Δ Γ' ∅ Ω'₁.loanSet S' v_o v_out →
      EnvWrite Ω'₁ π_o v_out Ω'₂ →
      EvalOp D Δ Γ' S' Ω'₂ (.move BC.outPlace) v_out Ω'₃ →
      (∀ bv ∈ Ω'₃.curFrame.bindings, Forgettable D Δ Γ' ∅ false bv.2) →
      Ω'₄ = Ω'₃.popFrame →
      Place Γ Ω'₄ p .mut v_dest π_dest →
      Compat D v_out v_dest →
      Forgettable D Δ Γ ∅ false v_dest →
      Overwritable (Env.consAnon v_out Ω'₄) v_dest →
      EnvWrite Ω'₄ π_dest v_out Ω'₅ →
      Ω'' = Ω'₅.pushAnon v_dest →
      o = .state .unit Γ S' Ω'' →
      EvalStmt D Δ Γ S Ω n s o
  /-- Eval-Call-Body-Stop: the callee aborted, or ran out of fuel; the outcome is
      transmitted to the caller unchanged. -/
  | callBodyStop : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {s : Statement}
      {o : Outcome} {p f f_d n' σ Γ₁} {m : Nat} {Ω_c Ω_e : Env}
      {αs : List Lifetime} {τs : List BC.Value} {ops : List BC.Operand}
      {Ωs : Nat → Env} {υs : Nat → Value},
      s = .call p f αs τs ops →
      n = n' + 1 →
      D.HasFunDecl f f_d →
      αs.length = f_d.lifetimes.length →
      τs.length = f_d.typeVars.length →
      (∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ) →
      m = ops.length →
      m = f_d.inputs.length →
      (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α)) →
      (∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a)) →
      Ωs 0 = Ω →
      (∀ k < m, ∀ op_k, ops[k]? = some op_k →
        EvalOp D Δ Γ S
          (Env.consAnonList ((List.range k).map υs).reverse (Ωs k))
          op_k (υs k)
          (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))) →
      (∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
        HasType D Δ Γ ∅ (υs k) (τ.subst σ)) →
      SubstFresh σ f_d Γ αs τs (Ωs m) →
      Γ₁ = Γ.freeze →
      EnvSubtype D Δ Γ₁ S
        ((FunDecl.envCall f_d σ υs).pushCallFrame (Ωs m))
        Ω_e →
      Ω_e = Ω_c.pushCallFrame (Ωs m) →
      EvalBlock D Δ Γ₁ S Ω_e n' (BC.Block.subst σ f_d.body) o →
      (o.isAbort ∨ o.isOutOfFuel) →
      EvalStmt D Δ Γ S Ω n s o
  | switchSymbolic : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω Ω' : Env} {n : Nat} {stmt : Statement}
      {o : Outcome} {p : BC.Place} {π_BC : BC.Path} {π : Path}
      {s : SymbolId} {q : Option (SymbolId × Bool)} {transparent c : Bool}
      {b_true b_false : Block},
      stmt = .switch p [(.bool true, b_true), (.bool false, b_false)] none →
      BC.EnvAccess Γ Ω.toBC p .immut (.symbolic s .bool) π_BC →
      Place Γ Ω p .immut (.lit q ⟨transparent, .bool c⟩) π →
      RawRefine D Δ Γ S Ω Ω' →
      EvalBlock D Δ Γ S (Ω'.expandSymb s c) n (if c then b_true else b_false) o →
      EvalStmt D Δ Γ S Ω n stmt o

/-- Block evaluation judgement: `𝒟, Δ, Γ, S, Ω ⊢_n b ⇓ o`. -/
@[rules "LLBCα block evaluation rules", "Eval",
  typst "jevalblockfuel" [true, true, true, true, true, true, true, true]]
inductive EvalBlock (D : BC.DeclCtx) (Δ : TyVarCtx) :
    LftCtx → SymbolFacts → Env → Nat → Block → Outcome → Prop where
  /-- Eval-Block-Empty -/
  | empty : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {b : Block} {o : Outcome} {Γ' S' Ω'},
      b = [] →
      Reorg D Δ Γ S Ω Γ' S' Ω' →
      o = .state .unit Γ' S' Ω' →
      EvalBlock D Δ Γ S Ω n b o
  /-- Eval-Block-Seq-Continue -/
  | seqContinue : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {b : Block} {o : Outcome}
      {s b_tail Γ' S' Ω' Γ'' S'' Ω''},
      b = s :: b_tail →
      Reorg D Δ Γ S Ω Γ' S' Ω' →
      EvalStmt D Δ Γ' S' Ω' n s (.state .unit Γ'' S'' Ω'') →
      EvalBlock D Δ Γ'' S'' Ω'' n b_tail o →
      EvalBlock D Δ Γ S Ω n b o
  /-- Eval-Block-Seq-Exit -/
  | seqExit : ∀ {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {n : Nat} {b : Block} {o : Outcome}
      {s b_tail Γ' S' Ω'},
      b = s :: b_tail →
      Reorg D Δ Γ S Ω Γ' S' Ω' →
      EvalStmt D Δ Γ' S' Ω' n s o →
      ¬ o.isUnit →
      EvalBlock D Δ Γ S Ω n b o

end

/-! ### DocGen annotations -/
attribute [docRule "Abort"] EvalStmt.abort
attribute [docRule "Nop"] EvalStmt.nop
attribute [docRule "Return"] EvalStmt.return
attribute [docRule "Break"] EvalStmt.break
attribute [docRule "Continue"] EvalStmt.continue
attribute [docRule "Assign"] EvalStmt.assign
attribute [docRule "Free"] EvalStmt.free
attribute [docRule "Switch-Branch"] EvalStmt.switchBranch
attribute [docRule "Switch-Fallback"] EvalStmt.switchFallback
attribute [docRule "Match"] EvalStmt.«match»
attribute [docRule "Loop-OutOfFuel"] EvalStmt.loopOutOfFuel
attribute [docRule "Loop-Continue"] EvalStmt.loopContinue
attribute [docRule "Loop-Exit"] EvalStmt.loopExit
attribute [docRule "Call-OutOfFuel"] EvalStmt.callOutOfFuel
attribute [docRule "Call-Body-Return"] EvalStmt.callBodyReturn
attribute [docRule "Call-Body-Stop"] EvalStmt.callBodyStop
attribute [docRule "Switch-Symbolic"] EvalStmt.switchSymbolic
attribute [docRule "Block-Empty"] EvalBlock.empty
attribute [docRule "Block-Seq-Continue"] EvalBlock.seqContinue
attribute [docRule "Block-Seq-Exit"] EvalBlock.seqExit

attribute [typst "oabort"] Outcome.abort
attribute [typst "ooutoffuel"] Outcome.outOfFuel
attribute [typst "ostate" [true, true, true, true] false] Outcome.state

end BorrowCheck.LLBCA

end
