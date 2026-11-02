/-
  BorrowCheck.BC.EvalStatement — Statement and block evaluation judgements

  See `doc/BC/14-statements.typ` for the canonical rules, including `Eval-Assign`.
-/
module

public import BorrowCheck.BC.Statement
public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.DeclWellFormed
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-! ### Results and outcomes -/

/-- `r`: how a statement gave control back. -/
inductive Result where
  /-- `()`: successful evaluation. -/
  | unit : Result
  /-- `return`: return from the function. -/
  | «return» : Result
  /-- `break n`: break out of the `n`-th enclosing loop. -/
  | «break» : Nat → Result
  /-- `continue n`: continue the `n`-th enclosing loop. -/
  | «continue» : Nat → Result
  deriving DecidableEq, Inhabited

/-- An *outcome* of evaluating a statement: a result paired with the lifetime
    context and the environment that were reached. -/
inductive Outcome where
  /-- `(r, Γ, Ω)` -/
  | state : Result → LftCtx → Env → Outcome

instance : Inhabited Outcome := ⟨.state .unit LftCtx.empty default⟩

/-- `lift o`: the outcome `o` seen from one loop level further out.

    Partial on purpose: it is undefined on `()`, which `Eval-Loop` rules out, and
    on `continue 0`, which loops back instead of leaving the loop. -/
@[typst "olift" [true] false]
def Outcome.lift : Outcome → Option Outcome
  | .state .unit _ _ => none
  | .state .«return» Γ Ω => some (.state .«return» Γ Ω)
  | .state (.break 0) Γ Ω => some (.state .unit Γ Ω)
  | .state (.break (n + 1)) Γ Ω => some (.state (.break n) Γ Ω)
  | .state (.continue 0) _ _ => none
  | .state (.continue (n + 1)) Γ Ω => some (.state (.continue n) Γ Ω)

/-! ### Paths with no shared borrow or loan

See `doc/BC/14-statements.typ` (*Existential lifetimes at a path*). The reference
defines `no_shared` by equations, which do not cover the projections the path
judgements cannot take and whose lifetimes range over optional *free* lifetimes
(`doc/BC/01-grammar.typ`, ⚠ Convention). It is mechanized as an inductive
judgement with one constructor per equation whose right-hand side is not `false`
(none for the `false` equations), so that the cases the equations do not define
are not derivable. -/

/-- `no_shared(τ, Π)`: the projections `Π` from a value of type `τ` dereference no
    shared borrow and enter no shared loan. -/
@[rules "No shared borrow or loan along a path", "NoShared",
  typst "pnoshared" [true, true] false]
inductive NoShared : Value → PathElems → Prop where
  | empty : ∀ {τ : Value} {projs : PathElems},
      projs = [] →
      NoShared τ projs
  | box : ∀ {v τ : Value} {projs Pi : PathElems},
      v = .box τ →
      projs = .deref :: Pi →
      NoShared τ Pi →
      NoShared v projs
  | mutBorrow : ∀ {v : Value} {α : Option Lifetime} {τ_p τ_c : Value}
      {projs Pi : PathElems},
      v = .mutBorrow α τ_p τ_c →
      projs = .deref :: Pi →
      NoShared τ_c Pi →
      NoShared v projs
  | mutLoan : ∀ {v τ : Value} {α : Option Lifetime} {projs Pi : PathElems},
      v = .mutLoan α τ →
      projs = .loan :: Pi →
      NoShared τ Pi →
      NoShared v projs
  | resLoan : ∀ {v τ_p τ_c τ_f : Value} {α β : Option Lifetime}
      {projs Pi : PathElems},
      v = .resLoan α τ_p τ_c β τ_f →
      projs = .loan :: Pi →
      NoShared τ_c Pi →
      NoShared v projs
  | fieldTuple : ∀ {v τ_i : Value} {τs : List Value} {i : Nat} {projs Pi : PathElems},
      v = .tuple τs →
      τs[i]? = some τ_i →
      projs = .field i :: Pi →
      NoShared τ_i Pi →
      NoShared v projs
  | fieldCons : ∀ {v υ_f : Value} {T : String} {n : Nat} {τs υs : List Value} {f : Nat}
      {projs Pi : PathElems},
      v = .cons T n τs υs →
      υs[f]? = some υ_f →
      projs = .field f :: Pi →
      NoShared υ_f Pi →
      NoShared v projs

/-- `no_shared(Ω, π) ::= no_shared(Ω[i], Π)` for `π = (i, Π)`. -/
@[rules_ext NoShared "NoShared", typst "pnoshared" [true, true] false]
inductive EnvNoShared (Ω : Env) (π : Path) : Prop where
  | base : ∀ {τ : Value},
      Ω.lookup π.pos = some τ →
      NoShared τ π.projs →
      EnvNoShared Ω π

/-! ### Statement and block evaluation

`EvalStmt` and `EvalBlock` are mutually defined: a `loop`, a `switch` and a
`match` all evaluate blocks, and a block evaluates statements. Lean requires the
two inductives of a `mutual` block to share the *same* parameters, so the
statement (resp. the block) and the outcome set are *indices* rather than
parameters. The project convention of stating a judgement with parameters and
equality premises is still followed: every constructor binds the index it
concludes on and relates it by an explicit equality premise. -/

mutual

/-- Statement evaluation judgement: `𝒟, Δ, Γ, Ω ⊢ s ⇓ Out`. -/
@[rules "Statement evaluation rules", "Eval",
  typst "jevalstmt" [true, true, true, true, true, true]]
inductive EvalStmt (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → Env → Statement → Set Outcome → Prop where
  /-- Eval-Assign -/
  | assign : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p rv τ_rv Ω₁ τ_dest π_dest Ω₂},
      s = .assign p rv →
      EvalRv D Δ Γ Ω rv τ_rv Ω₁ →
      EnvAccess Γ Ω₁ p .mut τ_dest π_dest →
      Forgettable D Δ Γ ∅ false τ_dest →
      Compat D τ_rv τ_dest →
      EnvWrite Ω₁ π_dest τ_rv Ω₂ →
      Out = {.state .unit Γ Ω₂} →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Abort -/
  | abort : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome},
      s = .abort →
      Out = ∅ →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Nop -/
  | nop : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome},
      s = .nop →
      Out = {.state .unit Γ Ω} →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Return -/
  | «return» : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome},
      s = .return →
      Out = {.state .«return» Γ Ω} →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Break -/
  | «break» : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {n : Nat},
      s = .break n →
      Out = {.state (.break n) Γ Ω} →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Continue -/
  | «continue» : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {n : Nat},
      s = .continue n →
      Out = {.state (.continue n) Γ Ω} →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Free -/
  | free : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p τ π τ_b Ω'},
      s = .free p →
      EnvAccess Γ Ω p .mut (.box τ) π →
      Forgettable D Δ Γ ∅ false τ →
      Compat D τ_b (.box τ) →
      EnvWrite Ω π (.bot τ_b) Ω' →
      Out = {.state .unit Γ Ω'} →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Switch -/
  | switch : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p π τ_lit branches fallback}
      {outs : Literal.Val → Set Outcome} {out_other : Set Outcome},
      s = .switch p branches fallback →
      EnvAccess Γ Ω p .immut τ_lit π →
      τ_lit.IsLitType →
      (fallback = none →
        ∀ lv : Literal.Val, lv.HasType τ_lit → lv ∈ branches) →
      (∀ lv b, branches[lv]? = some b → EvalBlock D Δ Γ Ω b (outs lv)) →
      (∀ lv b, branches[lv]? = some b → outs lv ⊆ Out) →
      (∀ b_other, fallback = some b_other →
        EvalBlock D Δ Γ Ω b_other out_other) →
      (∀ b_other, fallback = some b_other → out_other ⊆ Out) →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Match-Cons: select the known constructor's branch without a write. -/
  | matchCons : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p π T n τs υs branches b_l} {Out_l : Set Outcome},
      s = .match p branches →
      EnvAccess Γ Ω p .immut (.cons T n τs υs) π →
      branches[n]? = some b_l →
      EvalBlock D Δ Γ Ω b_l Out_l →
      Out_l ⊆ Out →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Match-Adt: refine an exact folded ADT view in every branch, after
      instantiating the existential lifetimes of the constructor of the branch
      with fresh lifetimes `γ⃗_k`. -/
  | matchAdt : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p π T τs T_d branches} {αs : List (Option Lifetime)}
      {γs : Nat → List Lifetime} {Γs : Nat → LftCtx}
      {Ωs : Nat → Env} {outs : Nat → Set Outcome},
      s = .match p branches →
      EnvAccess Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π →
      D.HasTypeDecl T T_d →
      (∀ k ∈ branches, k < T_d.constructors.length) →
      (∀ n < T_d.constructors.length, n ∈ branches) →
      (∀ k b, branches[k]? = some b →
        Fresh (T_d.ctorExists k).length (γs k) Γ.lifetimes) →
      (∀ k b, branches[k]? = some b →
        Γs k = Γ.extend (γs k) []) →
      (∀ k b, branches[k]? = some b →
        T_d.ctorExists k ≠ [] → EnvNoShared Ω π) →
      (∀ k b, branches[k]? = some b →
        EnvWrite Ω π (.cons T k τs (T_d.fieldTypes k αs τs ((γs k).map some))) (Ωs k)) →
      (∀ k b, branches[k]? = some b →
        EvalBlock D Δ (Γs k) (Ωs k) b (outs k)) →
      (∀ k b, branches[k]? = some b → outs k ⊆ Out) →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Loop -/
  | loop : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {b Γ_f Ω_f Out_b},
      s = .loop b →
      Γ.Le Γ_f →
      EnvSubtype D Δ Γ Ω Ω_f →
      Env.AllValidLifetimes Γ_f Ω_f →
      EvalBlock D Δ Γ_f Ω_f b Out_b →
      (∀ o ∈ Out_b, ∀ r Γ' Ω', o = .state r Γ' Ω' → r ≠ .unit) →
      (∀ o ∈ Out_b, ∀ Γ' Ω', o = .state (.continue 0) Γ' Ω' →
        Γ'.Le Γ_f ∧ EnvSubtype D Δ Γ' Ω' Ω_f) →
      Out = {o' | ∃ o ∈ Out_b, o.lift = some o'} →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Call -/
  | call : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p f αs τs ops f_d m τ_out τ_dest π_dest Ω'}
      {Ωs : Nat → Env} {υs : Nat → Value},
      s = .call p f αs τs ops →
      D.HasFunDecl f f_d →
      αs.length = f_d.lifetimes.length →
      τs.length = f_d.typeVars.length →
      m = ops.length →
      m = f_d.inputs.length →
      (∀ α ∈ αs, LftLive Γ α) →
      (∀ τ ∈ τs, Value.AllLiveLifetimes Γ τ) →
      (∀ τ ∈ τs, Value.WellFormed D Δ τ) →
      (∀ c ∈ f_d.lifetimeConstraints,
        LftLe Γ (f_d.lftSubst αs c.shorter) (f_d.lftSubst αs c.longer)) →
      (∀ j τ_j, τs[j]? = some τ_j → f_d.moveClause j = true →
        τ_j.isMoveable D Δ) →
      (∀ j τ_j, τs[j]? = some τ_j → f_d.copyClause j = true →
        Copyable D Δ τ_j) →
      (∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
        Forgettable D Δ Γ ∅ false τ_j) →
      Ωs 0 = Ω →
      (∀ k < m, ∀ op_k, ops[k]? = some op_k →
        EvalOp D Δ Γ (Ωs k) op_k (υs k) (Ωs (k + 1))) →
      (∀ k < m, ∀ x τ_k, f_d.inputs[k]? = some (x, τ_k) →
        Subtype D Δ Γ ∅ (υs k) (Value.substFunDecl f_d αs τs τ_k)) →
      τ_out = Value.substFunDecl f_d αs τs f_d.output →
      EnvAccess Γ (Ωs m) p .mut τ_dest π_dest →
      Forgettable D Δ Γ ∅ false τ_dest →
      Compat D τ_out τ_dest →
      EnvWrite (Ωs m) π_dest τ_out Ω' →
      Out = {.state .unit Γ Ω'} →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-CallPtr: evaluate the operand giving the function pointer, then the
      arguments. The call instantiates the lifetimes bound by the pointer type
      with the live lifetimes `α⃗`, which must satisfy its constraints, and the
      instantiated input and output types must only use live lifetimes. The premise
      `closed(open(α⃗, C))` is a Lean-only artefact: `Γ ⊢ C` is only defined on
      constraints between optional free lifetimes (`doc/BC/01-grammar.typ`,
      ⚠ Convention), to which `open` converts them
      (`LftVarConstraint.openFree`). -/
  | callPtr : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p op ops m τ_out τ'_out τ_dest π_dest Ω'} {n : Nat}
      {C : List LftVarConstraint} {αs : List Lifetime}
      {τs τs' : List Value} {Ωs : Nat → Env} {υs : Nat → Value},
      s = .callPtr p op αs ops →
      Ωs 0 = Ω →
      EvalOp D Δ Γ (Ωs 0) op (.fnPtr n C τs τ_out) (Ωs 1) →
      αs.length = n →
      (∀ α ∈ αs, LftLive Γ α) →
      τs'.length = τs.length →
      (∀ (k : Nat) (τ_k : Value), τs[k]? = some τ_k →
        τs'[k]? = some (Value.openBody (αs.map some) τ_k)) →
      τ'_out = τ_out.openBody (αs.map some) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (αs.map some) C) →
      Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C) →
      (∀ τ'_k ∈ τs', Value.AllLiveLifetimes Γ τ'_k) →
      Value.AllLiveLifetimes Γ τ'_out →
      m = ops.length →
      m = τs.length →
      (∀ k < m, ∀ op_k, ops[k]? = some op_k →
        EvalOp D Δ Γ (Ωs (k + 1)) op_k (υs k) (Ωs (k + 2))) →
      (∀ k < m, ∀ τ'_k, τs'[k]? = some τ'_k →
        Subtype D Δ Γ ∅ (υs k) τ'_k) →
      EnvAccess Γ (Ωs (m + 1)) p .mut τ_dest π_dest →
      Forgettable D Δ Γ ∅ false τ_dest →
      Compat D τ'_out τ_dest →
      EnvWrite (Ωs (m + 1)) π_dest τ'_out Ω' →
      Out = {.state .unit Γ Ω'} →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Switch-Symbolic: simplify the conditional types on the symbolic value. -/
  | switchSymbolic : ∀ {Γ : LftCtx} {Ω : Env} {stmt : Statement} {Out : Set Outcome}
      {p : Place} {π : Path} {s : SymbolId}
      {branches : PartialMap Literal.Val Block}
      {b_true b_false : Block} {Ω_true Ω_false : Env} {Out_true Out_false : Set Outcome},
      stmt = .switch p branches none →
      branches.dom = {.bool true, .bool false} →
      branches[Literal.Val.bool true]? = some b_true →
      branches[Literal.Val.bool false]? = some b_false →
      EnvAccess Γ Ω p .immut (.symbolic s .bool) π →
      Env.Expand s true Ω Ω_true →
      EvalBlock D Δ Γ Ω_true b_true Out_true →
      Env.Expand s false Ω Ω_false →
      EvalBlock D Δ Γ Ω_false b_false Out_false →
      Out_true ∪ Out_false ⊆ Out →
      EvalStmt D Δ Γ Ω stmt Out

/-- Block evaluation judgement: `𝒟, Δ, Γ, Ω ⊢ b ⇓ Out`. -/
@[rules "Block evaluation rules", "Eval",
  typst "jevalblock" [true, true, true, true, true, true]]
inductive EvalBlock (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → Env → Block → Set Outcome → Prop where
  /-- Eval-Block-Empty -/
  | empty : ∀ {Γ : LftCtx} {Ω : Env} {b : Block} {Out : Set Outcome} {Γ' Ω'},
      b = [] →
      Reorg D Δ Γ Ω Γ' Ω' →
      Out = {.state .unit Γ' Ω'} →
      EvalBlock D Δ Γ Ω b Out
  /-- Eval-Block-Seq -/
  | seq : ∀ {Γ : LftCtx} {Ω : Env} {b : Block} {Out : Set Outcome}
      {s b_tail Γ' Ω' Out_s} {cont : Outcome → Set Outcome},
      b = s :: b_tail →
      Reorg D Δ Γ Ω Γ' Ω' →
      EvalStmt D Δ Γ' Ω' s Out_s →
      (∀ o ∈ Out_s, ∀ Γ_o Ω_o, o = .state .unit Γ_o Ω_o →
        EvalBlock D Δ Γ_o Ω_o b_tail (cont o)) →
      (∀ o ∈ Out_s, (∀ Γ_o Ω_o, o ≠ .state .unit Γ_o Ω_o) →
        cont o = {o}) →
      Out = {o' | ∃ o ∈ Out_s, o' ∈ cont o} →
      EvalBlock D Δ Γ Ω b Out

end

/-! ### Borrow-checking a function

See `doc/BC/16-functions.typ` (§ Borrow-checking a function). -/

/-- `𝒟 ⊢ f_d ✓`: the well-formed function declaration `f_d` *borrow-checks*
    under `𝒟`. Its well-formedness supplies the signature context's validity.

    Its body is evaluated in the contexts induced by its signature, and every
    outcome must be a proper return: every input and every local has
    been given back, the output variable holds a value of the declared output
    type, and the final lifetime context is included back in the signature
    context. -/
@[typst "jborrowchecks" [true, true, false] false]
def FunDecl.BorrowChecks (D : DeclCtx) (f_d : FunDecl)
    (hwf : f_d.WellFormed D) : Prop :=
  ∃ Out : Set Outcome,
    EvalBlock D f_d.tyVarCtx (f_d.lftCtx hwf.validLftCtx)
      f_d.env f_d.body Out ∧
    ∀ o ∈ Out,
      ∃ Γ' Ω',
        o = .state .«return» Γ' Ω' ∧
        (∀ x τ, (x, τ) ∈ f_d.inputs ++ f_d.locals →
          ∃ τ', Ω'.lookupVar x = some (.bot τ')) ∧
        (∃ τ_out, Ω'.lookupVar outVar = some τ_out ∧
          Subtype D f_d.tyVarCtx Γ' ∅ τ_out f_d.output) ∧
        Γ'.Le (f_d.lftCtx hwf.validLftCtx)

/-- `⊢ 𝒟`: every function declaration of `𝒟` borrow-checks. The quantification
    over `hwf` is a Lean-only artefact: `𝒟 ⊢ f_d` is only stated for
    well-formed declarations, whose well-formedness supplies its contexts. -/
@[typst "jdeclsborrowcheck" [true] false]
def DeclCtx.BorrowChecks (D : DeclCtx) : Prop :=
  ∀ f f_d, D.HasFunDecl f f_d → ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf

/-! ### DocGen annotations -/
attribute [docRule "Assign"] EvalStmt.assign
attribute [docRule "Abort"] EvalStmt.abort
attribute [docRule "Nop"] EvalStmt.nop
attribute [docRule "Return"] EvalStmt.return
attribute [docRule "Break"] EvalStmt.break
attribute [docRule "Continue"] EvalStmt.continue
attribute [docRule "Free"] EvalStmt.free
attribute [docRule "Switch"] EvalStmt.switch
attribute [docRule "Match-Cons"] EvalStmt.matchCons
attribute [docRule "Match-Adt"] EvalStmt.matchAdt
attribute [docRule "Loop"] EvalStmt.loop
attribute [docRule "Call"] EvalStmt.call
attribute [docRule "CallPtr"] EvalStmt.callPtr
attribute [docRule "Switch-Symbolic"] EvalStmt.switchSymbolic
attribute [docRule "Block-Empty"] EvalBlock.empty
attribute [docRule "Block-Seq"] EvalBlock.seq
attribute [docRule "Empty"] NoShared.empty
attribute [docRule "Box"] NoShared.box
attribute [docRule "MutableBorrow"] NoShared.mutBorrow
attribute [docRule "MutableLoan"] NoShared.mutLoan
attribute [docRule "ReservedLoan"] NoShared.resLoan
attribute [docRule "FieldTuple"] NoShared.fieldTuple
attribute [docRule "FieldCons"] NoShared.fieldCons
attribute [docRule "Base"] EnvNoShared.base

attribute [typst "runit"] Result.unit
attribute [typst "rreturn"] Result.return
attribute [typst "rbreak" [true] false] Result.break
attribute [typst "rcontinue" [true] false] Result.continue
attribute [typst "ostate" [true, true, true] false] Outcome.state

end BorrowCheck.BC

end
