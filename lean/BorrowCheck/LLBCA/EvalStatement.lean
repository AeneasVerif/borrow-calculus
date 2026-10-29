/-
  BorrowCheck.LLBCA.EvalStatement — Statement and block evaluation for LLBC^α

  See `doc/Proofs/llbca.typ` (§ Statement evaluation) for the canonical rules.

  Two differences from BC (`doc/BC/14-statements.typ`):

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

open BorrowCheck.BC (Statement Block Lifetime)

/-! ### Outcomes

The results `r` are BC's (`BC.Result`): `()`, `return`, `break n` and
`continue n`. -/

/-- An *outcome* of evaluating an LLBC^α statement: the program aborted, the fuel
    index was exhausted, or control was given back with a result, a lifetime
    context and an environment. -/
inductive Outcome where
  /-- `out_of_fuel` -/
  | outOfFuel : Outcome
  /-- `abort` -/
  | abort : Outcome
  /-- `(r, Γ, Ω)` -/
  | state : BC.Result → LftCtx → Env → Outcome
  deriving Inhabited

/-- `o.isUnit`: the outcome gave control back with `()`. -/
@[typst "oisunit" [true] false]
def Outcome.isUnit (o : Outcome) : Prop :=
  ∃ Γ Ω, o = .state .unit Γ Ω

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
  | .state .unit _ _ => none
  | .state .«return» Γ Ω => some (.state .«return» Γ Ω)
  | .state (.break 0) Γ Ω => some (.state .unit Γ Ω)
  | .state (.break (n + 1)) Γ Ω => some (.state (.break n) Γ Ω)
  | .state (.continue 0) _ _ => none
  | .state (.continue (n + 1)) Γ Ω => some (.state (.continue n) Γ Ω)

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

/-! ### Instantiation of the existential lifetimes -/

/-- `Γ, Ω ⊢ π ⇝ Γ', Ω'`: the simulation of the instantiation of the existential
    lifetimes of the constructor of the ADT value at `π` by BC's `Eval-Match-Adt`.
    Either the hidden lifetimes `η⃗` of the value are revealed as the lifetimes `γ⃗` chosen
    by BC, after a renaming `σ` as in Reorg-RenameHidden (their hidden constraints are
    replaced by constraints `C` that entail them), or the value is seen through a shared
    borrow and hidden constraints `C_H` are recorded. Both may record further hidden
    constraints so that the result satisfies `shc_closed(Γ', Ω')`. The contexts written as records or as extensions in the reference
    are stated with `LftCtx.IsRecord` and `LftCtx.IsExtendC`, and `Γ₀ = σ(Γ)` with
    `LftCtx.IsSubst`. -/
@[rules "LLBCα instantiation of the existential lifetimes", "InstExists",
  typst "jinstexistsv" [true, true, true, true, true]]
inductive InstExists (Γ : LftCtx) (Ω : Env) (π : Path) (Γ' : LftCtx) (Ω' : Env) : Prop where
  /-- InstExists-Reveal -/
  | reveal : ∀ {T : String} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
      {τs : List BC.Value} {υs : List Value} {ηs : List Lifetime} {γs : List Lifetime}
      {σ : Lifetime → Lifetime} {Γ₀ : LftCtx} {Ω₀ : Env}
      {αs'? : Option (List (Option Lifetime))} {τs' : List BC.Value} {υs' : List Value}
      {C C_H : Finset BC.LftConstraint} {Ω₁ : Env},
      EnvRead Ω π (.adt T n cons αs? τs υs ηs) →
      γs.length = ηs.length →
      Function.Bijective σ →
      (∀ l (hl : l < ηs.length) (hl' : l < γs.length), σ ηs[l] = γs[l]) →
      (∀ «λ», («λ» ∈ Γ.hidden ∨ Γ.fresh «λ») ∨ σ «λ» = «λ») →
      LftCtx.IsSubst σ Γ Γ₀ →
      Ω₀ = Env.substLifetimesNL σ Ω →
      Ω₀.toBC = Ω.toBC →
      EnvRead Ω₀ π (.adt T n cons αs'? τs' υs' γs) →
      (↑C : Set BC.LftConstraint) ⊆
        {c | ∃ «λ» ∈ Γ.toBC.live, ∃ l, ∃ hl : l < γs.length, c = ⟨«λ», γs[l]⟩} →
      (↑C_H : Set BC.LftConstraint) ⊆
        {c | ∃ «λ» ∈ Γ.toBC.live, ∃ η ∈ Γ₀.hidden \ γs.toFinset, c = ⟨«λ», η⟩} →
      Γ'.IsRecord Γ₀.live Γ₀.frozen
        (Γ₀.constraints.filter (fun c => c.longer ∉ γs.toFinset) ∪ C ∪ C_H)
        (Γ₀.hidden \ γs.toFinset) →
      (∀ c ∈ Γ₀.constraints, c.longer ∈ γs → BC.LftLe Γ' (some c.shorter) (some c.longer)) →
      EnvWrite Ω₀ π (.adt T n cons αs'? τs' υs' []) Ω₁ →
      Ω' = Ω₁.stripRetained γs.toFinset →
      ShcClosed Γ' Ω' →
      HiddenConstraintsValid Γ' Ω' →
      InstExists Γ Ω π Γ' Ω'
  /-- InstExists-View -/
  | view : ∀ {T : String} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
      {τs : List BC.Value} {υs : List Value} {ηs : List Lifetime}
      {C_H C'_H : Finset BC.LftConstraint},
      EnvRead Ω π (.adt T n cons αs? τs υs ηs) →
      (↑C_H : Set BC.LftConstraint) ⊆
        {c | ∃ «λ» ∈ Γ.toBC.live, ∃ l, ∃ hl : l < ηs.length, c = ⟨«λ», ηs[l]⟩} →
      (↑C'_H : Set BC.LftConstraint) ⊆
        {c | ∃ «λ» ∈ Γ.toBC.live, ∃ η ∈ Γ.hidden, c = ⟨«λ», η⟩} →
      Γ'.IsExtendC Γ (C_H ∪ C'_H) →
      ShcClosed Γ' Ω →
      HiddenConstraintsValid Γ' Ω →
      Ω' = Ω →
      InstExists Γ Ω π Γ' Ω'

/-! ### Statement and block evaluation

`EvalStmt` and `EvalBlock` are mutually defined, exactly as in BC: a `loop`, a
`switch` and a `match` all evaluate blocks, a block evaluates statements, and a
`call` evaluates the body of the callee. Lean requires the two inductives of a
`mutual` block to share the *same* parameters, so everything but `𝒟` and `Δ` is
an *index*; the project convention of stating a judgement with parameters and
equality premises is still followed, since every constructor binds the indices it
concludes on and relates them by explicit equality premises. -/

mutual

/-- Statement evaluation judgement: `𝒟, Δ, Γ, Ω ⊢_n s ⇓ o`. -/
@[rules "LLBCα statement evaluation rules", "Eval",
  typst "jevalstmtfuel" [true, true, true, true, true, true, true]]
inductive EvalStmt (D : BC.DeclCtx) (Δ : TyVarCtx) :
    LftCtx → Env → Nat → Statement → Outcome → Prop where
  /-- Eval-Abort -/
  | abort : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement} {o : Outcome},
      s = .abort →
      o = .abort →
      EvalStmt D Δ Γ Ω n s o
  /-- Eval-Nop -/
  | nop : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement} {o : Outcome},
      s = .nop →
      o = .state .unit Γ Ω →
      EvalStmt D Δ Γ Ω n s o
  /-- Eval-Return -/
  | «return» : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement} {o : Outcome},
      s = .return →
      o = .state .«return» Γ Ω →
      EvalStmt D Δ Γ Ω n s o
  /-- Eval-Break -/
  | «break» : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement} {o : Outcome}
      {m : Nat},
      s = .break m →
      o = .state (.break m) Γ Ω →
      EvalStmt D Δ Γ Ω n s o
  /-- Eval-Continue -/
  | «continue» : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement} {o : Outcome}
      {m : Nat},
      s = .continue m →
      o = .state (.continue m) Γ Ω →
      EvalStmt D Δ Γ Ω n s o
  /-- Eval-Assign: evaluate the rvalue, access the forgettable destination, write
      the rvalue there, and move the overwritten value `v_dest` to a fresh
      anonymous binding at the front of the resulting environment.

      The destination must also be overwritable with the rvalue held. The simulation
      obtains the forgettability premise from BC's (`Forgettable.of_toBC`). -/
  | assign : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement} {o : Outcome}
      {p rv v_rv} {Γ₁ : LftCtx} {Ω₁ v_dest π_dest Ω₂ Ω'},
      s = .assign p rv →
      EvalRv D Δ Γ Ω rv v_rv Γ₁ Ω₁ →
      Place Γ₁ Ω₁ p .mut v_dest π_dest →
      Forgettable₀ D Δ (.ext Γ₁) ∅ false v_dest →
      Overwritable (Env.consAnon v_rv Ω₁) v_dest →
      Compat D v_rv v_dest →
      EnvWrite Ω₁ π_dest v_rv Ω₂ →
      Ω' = Ω₂.pushAnon v_dest →
      o = .state .unit Γ₁ Ω' →
      EvalStmt D Δ Γ Ω n s o
  /-- Eval-Assign-Abort: the rvalue evaluation aborts. -/
  | assignAbort : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement} {o : Outcome}
      {p rv},
      s = .assign p rv →
      EvalRvAbort D Δ Γ Ω rv →
      o = .abort →
      EvalStmt D Δ Γ Ω n s o
  /-- Eval-Free: the box disappears, but the value it held is kept, in a fresh
      anonymous binding — as if `*p := ⊥` had been run — because the borrows
      inside it may still need tracking.

      The payload must be forgettable and overwritable. The simulation obtains the
      forgettability premise from BC's (`Forgettable.of_toBC`). -/
  | free : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement} {o : Outcome}
      {p v π τ_b Ω₁ Ω'},
      s = .free p →
      Place Γ Ω p .mut (.box v) π →
      Forgettable₀ D Δ (.ext Γ) ∅ false v →
      BC.Compat D τ_b (.box v.toBC) →
      Overwritable Ω v →
      EnvWrite Ω π (.bot none τ_b) Ω₁ →
      Ω' = Ω₁.pushAnon v →
      o = .state .unit Γ Ω' →
      EvalStmt D Δ Γ Ω n s o
  /-- Eval-Switch-Branch -/
  | switchBranch : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement}
      {o : Outcome} {p π w lv b_i} {q : Option (SymbolId × Bool)}
      {transparent : Bool}
      {branches : BC.PartialMap BC.Literal.Val Block} {fallback : Option Block},
      s = .switch p branches fallback →
      Place Γ Ω p .immut w π →
      w.unghost = .lit q ⟨transparent, lv⟩ →
      branches[lv]? = some b_i →
      EvalBlock D Δ Γ Ω n b_i o →
      EvalStmt D Δ Γ Ω n s o
  /-- Eval-Switch-Fallback -/
  | switchFallback : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement}
      {o : Outcome} {p π w lv b_other} {q : Option (SymbolId × Bool)} {transparent : Bool}
      {branches : BC.PartialMap BC.Literal.Val Block},
      s = .switch p branches (some b_other) →
      Place Γ Ω p .immut w π →
      w.unghost = .lit q ⟨transparent, lv⟩ →
      lv ∉ branches →
      EvalBlock D Δ Γ Ω n b_other o →
      EvalStmt D Δ Γ Ω n s o
  /-- Eval-Match: select the concrete constructor's branch, instantiate the
      existential lifetimes of the constructor (`InstExists`) and refine the
      entry state of the branch. -/
  | «match» : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement}
      {o : Outcome} {p T c cons αs? τs vs ηs π Γ_l Ω₁ Ω_l b_l}
      {branches : BC.PartialMap Nat Block},
      s = .match p branches →
      Place Γ Ω p .immut (.adt T c cons αs? τs vs ηs) π →
      branches[c]? = some b_l →
      InstExists Γ Ω π Γ_l Ω₁ →
      RawRefine D Δ Γ_l Ω₁ Ω_l →
      EvalBlock D Δ Γ_l Ω_l n b_l o →
      EvalStmt D Δ Γ Ω n s o
  /-- Eval-Loop-OutOfFuel -/
  | loopOutOfFuel : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement}
      {o : Outcome} {b},
      s = .loop b →
      n = 0 →
      o = .outOfFuel →
      EvalStmt D Δ Γ Ω n s o
  /-- Eval-Loop-Continue: the body loops back, and the loop runs again from the
      state it reached. As in BC's `Eval-Loop`, the body is evaluated from a
      *widened* entry state `(Γ₁, Ω₁)`. -/
  | loopContinue : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement}
      {o : Outcome} {b n' Γ₁ Ω₁ Γ' Ω'},
      s = .loop b →
      n = n' + 1 →
      Γ.Le Γ₁ →
      EnvSubtype D Δ (.ext Γ) Ω Ω₁ →
      Env.AllValidLifetimes Γ₁ Ω₁ →
      EvalBlock D Δ Γ₁ Ω₁ n' b (.state (.continue 0) Γ' Ω') →
      EvalStmt D Δ Γ' Ω' n' s o →
      EvalStmt D Δ Γ Ω n s o
  /-- Eval-Loop-Exit: the body leaves the loop, and its outcome is transmitted
      one loop level further out. `lift` is undefined on `()` and on
      `continue 0`, which is what keeps this rule and `Eval-Loop-Continue`
      disjoint and what enforces BC's `r' ≠ ()` premise. -/
  | loopExit : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement} {o' : Outcome}
      {b n' Γ₁ Ω₁ o},
      s = .loop b →
      n = n' + 1 →
      Γ.Le Γ₁ →
      EnvSubtype D Δ (.ext Γ) Ω Ω₁ →
      Env.AllValidLifetimes Γ₁ Ω₁ →
      EvalBlock D Δ Γ₁ Ω₁ n' b o →
      o.lift = some o' →
      EvalStmt D Δ Γ Ω n s o'
  /-- Eval-Call-OutOfFuel -/
  | callOutOfFuel : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement}
      {o : Outcome} {p f} {αs : List Lifetime} {τs : List BC.Value}
      {ops : List BC.Operand},
      s = .call p f αs τs ops →
      n = 0 →
      o = .outOfFuel →
      EvalStmt D Δ Γ Ω n s o
  /-- Eval-Call-Body-Return: the callee returned. The output value is *moved* out
      of `@out`. It may first be widened in place to a moveable view.
      Before the move, every binding of the callee frame (including `@out`)
      must be overwritable, as in LLBC. The move yields `v_m` (`Op-Move` looks
      through the ghost holders around a literal or a function pointer, so
      `v_m` is `unghost(v_out)`). After the move, every remaining binding
      of the callee frame must be forgettable, the frame is popped,
      and the moved value `v_m` is written at the destination, the overwritten
      value going to an anonymous binding.

      As in `Eval-Assign`, the destination must be forgettable and overwritable
      with the output held. The simulation obtains the forgettability premise from BC's
      (`Forgettable.of_toBC`). -/
  | callBodyReturn : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement}
      {o : Outcome}
      {p f f_d n' σ Γ₁ Γ' Ω'₁ v_o π_o Ω'₂ Ω'₃ Ω'₄ Γ_r v_out v_m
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
        EvalOp D Δ Γ
          (Env.consAnonList ((List.range k).map υs).reverse (Ωs k))
          op_k (υs k)
          (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))) →
      (∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
        HasType D Δ Γ ∅ (υs k) (τ.subst σ)) →
      SubstFresh σ f_d Γ αs τs (Ωs m) →
      Γ₁ = Γ.freeze →
      EnvSubtype D Δ (.ext Γ₁)
        ((FunDecl.envCall f_d σ υs).pushCallFrame (Ωs m))
        Ω_e →
      Ω_e = Ω_c.pushCallFrame (Ωs m) →
      EvalBlock D Δ Γ₁ Ω_e n' (BC.Block.subst σ f_d.body)
        (.state .«return» Γ' Ω'₁) →
      Γ'.toBC.Le Γ₁.toBC →
      Place Γ' Ω'₁ BC.outPlace .mut v_o π_o →
      Subtype D Δ (.ext Γ') ∅ Ω'₁.loanSet v_o v_out →
      EnvWrite Ω'₁ π_o v_out Ω'₂ →
      (∀ bv ∈ Ω'₂.curFrame.bindings, Overwritable Ω'₂ bv.2) →
      EvalOp D Δ Γ' Ω'₂ (.move BC.outPlace) v_m Ω'₃ →
      (∀ bv ∈ Ω'₃.curFrame.bindings, Forgettable₀ D Δ (.ext Γ') ∅ false bv.2) →
      Ω'₄ = Ω'₃.popFrame →
      Γ_r.IsWithHidden Γ Γ' →
      Place Γ_r Ω'₄ p .mut v_dest π_dest →
      Compat D v_m v_dest →
      Forgettable₀ D Δ (.ext Γ_r) ∅ false v_dest →
      Overwritable (Env.consAnon v_m Ω'₄) v_dest →
      EnvWrite Ω'₄ π_dest v_m Ω'₅ →
      Ω'' = Ω'₅.pushAnon v_dest →
      o = .state .unit Γ_r Ω'' →
      EvalStmt D Δ Γ Ω n s o
  /-- Eval-Call-Body-Stop: the callee aborted, or ran out of fuel; the outcome is
      transmitted to the caller unchanged. -/
  | callBodyStop : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement}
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
        EvalOp D Δ Γ
          (Env.consAnonList ((List.range k).map υs).reverse (Ωs k))
          op_k (υs k)
          (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))) →
      (∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
        HasType D Δ Γ ∅ (υs k) (τ.subst σ)) →
      SubstFresh σ f_d Γ αs τs (Ωs m) →
      Γ₁ = Γ.freeze →
      EnvSubtype D Δ (.ext Γ₁)
        ((FunDecl.envCall f_d σ υs).pushCallFrame (Ωs m))
        Ω_e →
      Ω_e = Ω_c.pushCallFrame (Ωs m) →
      EvalBlock D Δ Γ₁ Ω_e n' (BC.Block.subst σ f_d.body) o →
      (o.isAbort ∨ o.isOutOfFuel) →
      EvalStmt D Δ Γ Ω n s o
  /-- Eval-CallPtr-OutOfFuel -/
  | callPtrOutOfFuel : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement}
      {o : Outcome} {p : BC.Place} {op : BC.Operand} {ops : List BC.Operand} {αs : List Lifetime},
      s = .callPtr p op αs ops →
      n = 0 →
      o = .outOfFuel →
      EvalStmt D Δ Γ Ω n s o
  /-- Eval-CallPtr-Body-Return: like `Eval-Call-Body-Return`, but the lifetime
      parameters of `f` are instantiated at call time (the value does not store
      them) with any live lifetimes satisfying the constraints of `f`; the
      lifetime arguments `αs` of the statement are only used by BC. Moreover,
      some lifetimes of the type arguments may have ended (they are `∅`). A
      reorganization before the call introduces the lifetimes and constraints
      needed (in practice: a fresh lifetime `γ`), the type arguments are
      instantiated by replacing all their dead lifetimes (in particular `∅`)
      with this single `γ` (`replace_dead(Γ₀, γ, τ_j)`, as in BC's
      `Subtype-FnPtr`), and a reorganization after the call goes back to the
      original lifetime context `Γ`.

      Environments follow the reference: `Ω` is the initial environment, `Ω_r`
      the result of the reorganization, `Ω_0` the environment after evaluating
      the function-pointer operand `op_f` (here `op`), and `Ω_k` the
      environment after evaluating the first `k` arguments. The Lean family
      `Ωs` is shifted by one: `Ωs (k + 1)` is the reference `Ω_k` (so `Ωs 1` is
      `Ω_0` and `Ωs (m + 1)` is `Ω_m`); `Ωs 0` is unconstrained. -/
  | callPtrBodyReturn : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement}
      {o : Outcome}
      {p op f f_d n' σ Γ₀ Ω_r Γ₁ Γ' Ω'₁ v_o π_o Ω'₂ Ω'₃ Ω'₄ Γ_r v_out v_m
       v_dest π_dest Ω'₅ Ω'₆ Γ'' Ω''} {γ : Lifetime} {m : Nat} {Ω_c Ω_e : Env}
      {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
      {ops : List BC.Operand} {αs : List Lifetime} {Ωs : Nat → Env} {υs : Nat → Value},
      s = .callPtr p op αs ops →
      n = n' + 1 →
      Reorg D Δ Γ Ω Γ₀ Ω_r →
      EvalOp D Δ Γ₀ Ω_r op (.fnPtr f τs τ_fn τ_fn_0) (Ωs 1) →
      BC.LftLive Γ₀ γ →
      D.HasFunDecl f f_d →
      m = ops.length →
      m = f_d.inputs.length →
      τs.length = f_d.typeVars.length →
      (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → BC.LftLive Γ₀ (σ.applyLft α)) →
      (∀ (j : Nat) a τ, f_d.typeVars[j]? = some a → τs[j]? = some τ →
        σ.applyTy a = BC.Value.replaceDead Γ₀ γ τ) →
      (∀ k < m, ∀ op_k, ops[k]? = some op_k →
        EvalOp D Δ Γ₀
          (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))
          op_k (υs k)
          (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 2)))) →
      (∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
        HasType D Δ Γ₀ ∅ (υs k) (τ.subst σ)) →
      (∀ a ∈ f_d.typeVars, BC.Value.WellFormed D Δ.toBC (σ.applyTy a)) →
      (∀ c ∈ f_d.lifetimeConstraints,
        BC.LftLe Γ₀ (some (σ.applyLft c.shorter)) (some (σ.applyLft c.longer))) →
      SubstFresh σ f_d Γ₀ (f_d.lifetimes.map σ.applyLft) (f_d.typeVars.map σ.applyTy)
        (Ωs (m + 1)) →
      Γ₁ = Γ₀.freeze →
      EnvSubtype D Δ (.ext Γ₁)
        ((FunDecl.envCall f_d σ υs).pushCallFrame (Ωs (m + 1)))
        Ω_e →
      Ω_e = Ω_c.pushCallFrame (Ωs (m + 1)) →
      EvalBlock D Δ Γ₁ Ω_e n' (BC.Block.subst σ f_d.body)
        (.state .«return» Γ' Ω'₁) →
      Γ'.toBC.Le Γ₁.toBC →
      Place Γ' Ω'₁ BC.outPlace .mut v_o π_o →
      Subtype D Δ (.ext Γ') ∅ Ω'₁.loanSet v_o v_out →
      EnvWrite Ω'₁ π_o v_out Ω'₂ →
      (∀ bv ∈ Ω'₂.curFrame.bindings, Overwritable Ω'₂ bv.2) →
      EvalOp D Δ Γ' Ω'₂ (.move BC.outPlace) v_m Ω'₃ →
      (∀ bv ∈ Ω'₃.curFrame.bindings, Forgettable₀ D Δ (.ext Γ') ∅ false bv.2) →
      Ω'₄ = Ω'₃.popFrame →
      Γ_r.IsWithHidden Γ₀ Γ' →
      Place Γ_r Ω'₄ p .mut v_dest π_dest →
      Compat D v_m v_dest →
      Forgettable₀ D Δ (.ext Γ_r) ∅ false v_dest →
      Overwritable (Env.consAnon v_m Ω'₄) v_dest →
      EnvWrite Ω'₄ π_dest v_m Ω'₅ →
      Ω'₆ = Ω'₅.pushAnon v_dest →
      Reorg D Δ Γ_r Ω'₆ Γ'' Ω'' →
      Γ''.toBC = Γ.toBC →
      o = .state .unit Γ'' Ω'' →
      EvalStmt D Δ Γ Ω n s o
  /-- Eval-CallPtr-Body-Stop: the callee aborted, or ran out of fuel; the
      outcome is transmitted to the caller unchanged. The environments are named
      as in `Eval-CallPtr-Body-Return`: `Ω` initial, `Ω_r` after the
      reorganization, and `Ωs (k + 1)` the reference `Ω_k` (`Ωs 1` is `Ω_0`,
      after evaluating `op_f`; `Ωs 0` is unconstrained). -/
  | callPtrBodyStop : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement}
      {o : Outcome} {p op f f_d n' σ Γ₀ Ω_r Γ₁} {γ : Lifetime} {m : Nat}
      {Ω_c Ω_e : Env} {τs : List BC.Value}
      {τ_fn τ_fn_0 : BC.Value} {ops : List BC.Operand} {αs : List Lifetime}
      {Ωs : Nat → Env} {υs : Nat → Value},
      s = .callPtr p op αs ops →
      n = n' + 1 →
      Reorg D Δ Γ Ω Γ₀ Ω_r →
      EvalOp D Δ Γ₀ Ω_r op (.fnPtr f τs τ_fn τ_fn_0) (Ωs 1) →
      BC.LftLive Γ₀ γ →
      D.HasFunDecl f f_d →
      m = ops.length →
      m = f_d.inputs.length →
      τs.length = f_d.typeVars.length →
      (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → BC.LftLive Γ₀ (σ.applyLft α)) →
      (∀ (j : Nat) a τ, f_d.typeVars[j]? = some a → τs[j]? = some τ →
        σ.applyTy a = BC.Value.replaceDead Γ₀ γ τ) →
      (∀ k < m, ∀ op_k, ops[k]? = some op_k →
        EvalOp D Δ Γ₀
          (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))
          op_k (υs k)
          (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 2)))) →
      (∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
        HasType D Δ Γ₀ ∅ (υs k) (τ.subst σ)) →
      (∀ a ∈ f_d.typeVars, BC.Value.WellFormed D Δ.toBC (σ.applyTy a)) →
      (∀ c ∈ f_d.lifetimeConstraints,
        BC.LftLe Γ₀ (some (σ.applyLft c.shorter)) (some (σ.applyLft c.longer))) →
      SubstFresh σ f_d Γ₀ (f_d.lifetimes.map σ.applyLft) (f_d.typeVars.map σ.applyTy)
        (Ωs (m + 1)) →
      Γ₁ = Γ₀.freeze →
      EnvSubtype D Δ (.ext Γ₁)
        ((FunDecl.envCall f_d σ υs).pushCallFrame (Ωs (m + 1)))
        Ω_e →
      Ω_e = Ω_c.pushCallFrame (Ωs (m + 1)) →
      EvalBlock D Δ Γ₁ Ω_e n' (BC.Block.subst σ f_d.body) o →
      (o.isAbort ∨ o.isOutOfFuel) →
      EvalStmt D Δ Γ Ω n s o
  | switchSymbolic : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {stmt : Statement}
      {o : Outcome} {p : BC.Place} {π_BC : BC.Path} {π : Path}
      {s : SymbolId} {w : Value} {q : Option (SymbolId × Bool)} {transparent c : Bool}
      {branches : BC.PartialMap BC.Literal.Val Block} {b_true b_false : Block}
      {Ω_c : Env},
      stmt = .switch p branches none →
      branches.dom = {.bool true, .bool false} →
      branches[BC.Literal.Val.bool true]? = some b_true →
      branches[BC.Literal.Val.bool false]? = some b_false →
      BC.EnvAccess Γ Ω.toBC p .immut (.symbolic s .bool) π_BC →
      Place Γ Ω p .immut w π →
      w.unghost = .lit q ⟨transparent, .bool c⟩ →
      Env.Expand s c Ω Ω_c →
      EvalBlock D Δ Γ Ω_c n (if c then b_true else b_false) o →
      EvalStmt D Δ Γ Ω n stmt o

/-- Block evaluation judgement: `𝒟, Δ, Γ, Ω ⊢_n b ⇓ o`. -/
@[rules "LLBCα block evaluation rules", "Eval",
  typst "jevalblockfuel" [true, true, true, true, true, true, true]]
inductive EvalBlock (D : BC.DeclCtx) (Δ : TyVarCtx) :
    LftCtx → Env → Nat → Block → Outcome → Prop where
  /-- Eval-Block-Empty -/
  | empty : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {b : Block} {o : Outcome} {Γ' Ω'},
      b = [] →
      Reorg D Δ Γ Ω Γ' Ω' →
      o = .state .unit Γ' Ω' →
      EvalBlock D Δ Γ Ω n b o
  /-- Eval-Block-Seq-Continue -/
  | seqContinue : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {b : Block} {o : Outcome}
      {s b_tail Γ' Ω' Γ'' Ω''},
      b = s :: b_tail →
      Reorg D Δ Γ Ω Γ' Ω' →
      EvalStmt D Δ Γ' Ω' n s (.state .unit Γ'' Ω'') →
      EvalBlock D Δ Γ'' Ω'' n b_tail o →
      EvalBlock D Δ Γ Ω n b o
  /-- Eval-Block-Seq-Exit -/
  | seqExit : ∀ {Γ : LftCtx} {Ω : Env} {n : Nat} {b : Block} {o : Outcome}
      {s b_tail Γ' Ω'},
      b = s :: b_tail →
      Reorg D Δ Γ Ω Γ' Ω' →
      EvalStmt D Δ Γ' Ω' n s o →
      ¬ o.isUnit →
      EvalBlock D Δ Γ Ω n b o

end

/-! ### DocGen annotations -/
attribute [docRule "Abort"] EvalStmt.abort
attribute [docRule "Nop"] EvalStmt.nop
attribute [docRule "Return"] EvalStmt.return
attribute [docRule "Break"] EvalStmt.break
attribute [docRule "Continue"] EvalStmt.continue
attribute [docRule "Assign"] EvalStmt.assign
attribute [docRule "Assign-Abort"] EvalStmt.assignAbort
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
attribute [docRule "CallPtr-OutOfFuel"] EvalStmt.callPtrOutOfFuel
attribute [docRule "CallPtr-Body-Return"] EvalStmt.callPtrBodyReturn
attribute [docRule "CallPtr-Body-Stop"] EvalStmt.callPtrBodyStop
attribute [docRule "Switch-Symbolic"] EvalStmt.switchSymbolic
attribute [docRule "Block-Empty"] EvalBlock.empty
attribute [docRule "Block-Seq-Continue"] EvalBlock.seqContinue
attribute [docRule "Block-Seq-Exit"] EvalBlock.seqExit

attribute [docRule "Reveal", docKeepEqualities] InstExists.reveal
attribute [docRule "View"] InstExists.view

attribute [typst "oabort"] Outcome.abort
attribute [typst "ooutoffuel"] Outcome.outOfFuel
attribute [typst "ostate" [true, true, true] false] Outcome.state

end BorrowCheck.LLBCA

end
