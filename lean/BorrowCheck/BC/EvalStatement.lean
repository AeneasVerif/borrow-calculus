/-
  BorrowCheck.BC.EvalStatement — Statement and block evaluation

  See `doc/BC/14-statements.typ`.
-/
module

public import BorrowCheck.BC.Statement
public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.BC.Reorganization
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

See `doc/BC/14-statements.typ` (*No shared place*). The reference defines
`no_shared` by equations, which do not cover the projections the path judgements
cannot take and whose lifetimes range over optional *free* lifetimes
(`doc/BC/01-grammar.typ`, ⚠ Convention). It is mechanized as an inductive
judgement with one constructor per equation whose right-hand side is not `false`
(none for the `false` equations), so that the cases the equations do not define
are not derivable. -/

/-- `no_shared(τ, Π)`: the projections `Π` from a value of type `τ` dereference no
    shared borrow and enter no shared loan. -/
@[rules "No shared borrow or loan along a path", "NoShared",
  typst "pnoshared" [true, true] false]
inductive NoShared : Ty → PathElems → Prop where
  | empty : ∀ {τ : Ty} {projs : PathElems},
      projs = [] →
      NoShared τ projs
  | box : ∀ {v τ : Ty} {projs Pi : PathElems},
      v = .box τ →
      projs = .deref :: Pi →
      NoShared τ Pi →
      NoShared v projs
  | mutBorrow : ∀ {v : Ty} {α : Option Lifetime} {τ_p τ_c : Ty}
      {projs Pi : PathElems},
      v = .mutBorrow α τ_p τ_c →
      projs = .deref :: Pi →
      NoShared τ_c Pi →
      NoShared v projs
  | mutLoan : ∀ {v τ : Ty} {α : Option Lifetime} {projs Pi : PathElems},
      v = .mutLoan α τ →
      projs = .loan :: Pi →
      NoShared τ Pi →
      NoShared v projs
  | resLoan : ∀ {v τ_p τ_c τ_f : Ty} {α β : Option Lifetime}
      {projs Pi : PathElems},
      v = .resLoan α τ_p τ_c β τ_f →
      projs = .loan :: Pi →
      NoShared τ_c Pi →
      NoShared v projs
  | fieldTuple : ∀ {v τ_i : Ty} {τs : List Ty} {i : Nat} {projs Pi : PathElems},
      v = .tuple τs →
      τs[i]? = some τ_i →
      projs = .field i :: Pi →
      NoShared τ_i Pi →
      NoShared v projs
  | fieldCons : ∀ {v υ_f : Ty} {T : String} {n : Nat} {τs υs : List Ty} {f : Nat}
      {projs Pi : PathElems},
      v = .cons T n τs υs →
      υs[f]? = some υ_f →
      projs = .field f :: Pi →
      NoShared υ_f Pi →
      NoShared v projs

/-- `no_shared(Ω, π) ::= no_shared(Ω[i], Π)` for `π = (i, Π)`. -/
@[rules_ext NoShared "NoShared", typst "pnoshared" [true, true] false]
inductive EnvNoShared (Ω : Env) (π : Path) : Prop where
  | base : ∀ {τ : Ty},
      Ω.lookup π.pos = some τ →
      NoShared τ π.projs →
      EnvNoShared Ω π

/-! ### Expansion of `if then else` types -/

/-- `τ' = expand(s, b, τ)`: simplify the conditional types on `s`; symbolic
    literals and layouts are unchanged (`doc/BC/14-statements.typ`, symbolic value
    expansion). The reference defines `expand` as a function; it is mechanized as
    a relation, with one constructor per clause (the conditional clause is split
    in three), so that its lifetime metavariables range over *free* lifetimes
    (`doc/BC/01-grammar.typ`, ⚠ Convention) and the binder of a function pointer
    is opened with fresh lifetimes. The relation is lifted pointwise to lists
    (`hlen` and a pointwise premise) and, for sets of variants, to optional
    field types (through `Variants.lookup`). -/
@[typst "jexpand" [true, true, true, true] false]
inductive Ty.Expand (s : SymbolicId) (b : Bool) : Ty → Ty → Prop where
  /-- `expand(s, b, τ_lit) ::= τ_lit` -/
  | lit : ∀ {τ τ' : Ty} {τ_lit : Literal.Ty},
      τ = .lit τ_lit →
      τ' = .lit τ_lit →
      Expand s b τ τ'
  /-- `expand(s, b, a) ::= a` -/
  | var : ∀ {τ τ' : Ty} {a : String},
      τ = .var a →
      τ' = .var a →
      Expand s b τ τ'
  /-- `expand(s, b, (τs)) ::= (expand(s, b, τs))` -/
  | tuple : ∀ {τ τ' : Ty} {τs τs' : List Ty},
      τ = .tuple τs →
      τ' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), Expand s b τs[i] τs'[i]) →
      Expand s b τ τ'
  /-- `expand(s, b, &α? mut (τ_p | τ_c)) ::=
      &α? mut (expand(s, b, τ_p) | expand(s, b, τ_c))` -/
  | mutBorrow : ∀ {τ τ' : Ty} {α : Option Lifetime} {τ_p τ_c τ'_p τ'_c : Ty},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow α τ'_p τ'_c →
      Expand s b τ_p τ'_p →
      Expand s b τ_c τ'_c →
      Expand s b τ τ'
  /-- `expand(s, b, &α? τ) ::= &α? expand(s, b, τ)` -/
  | shrBorrow : ∀ {τ τ' : Ty} {α : Option Lifetime} {τ₀ τ'₀ : Ty},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow α τ'₀ →
      Expand s b τ₀ τ'₀ →
      Expand s b τ τ'
  /-- `expand(s, b, &α? res (τ_p | β? τ_f)) ::=
      &α? res (expand(s, b, τ_p) | β? expand(s, b, τ_f))` -/
  | resBorrow : ∀ {τ τ' : Ty} {α β : Option Lifetime} {τ_p τ_f τ'_p τ'_f : Ty},
      τ = .resBorrow α τ_p β τ_f →
      τ' = .resBorrow α τ'_p β τ'_f →
      Expand s b τ_p τ'_p →
      Expand s b τ_f τ'_f →
      Expand s b τ τ'
  /-- `expand(s, b, box τ) ::= box expand(s, b, τ)` -/
  | box : ∀ {τ τ' τ₀ τ'₀ : Ty},
      τ = .box τ₀ →
      τ' = .box τ'₀ →
      Expand s b τ₀ τ'₀ →
      Expand s b τ τ'
  /-- `expand(s, b, T⟨αs, τs⟩) ::= T⟨αs, expand(s, b, τs)⟩` -/
  | adt : ∀ {τ τ' : Ty} {T : String} {αs : List (Option Lifetime)} {τs τs' : List Ty},
      τ = .adt T (αs.map LftVar.ofOpt) τs →
      τ' = .adt T (αs.map LftVar.ofOpt) τs' →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Expand s b τs[j] τs'[j]) →
      Expand s b τ τ'
  /-- `expand(s, b, T.C_n⟨τs⟩(υs)) ::= T.C_n⟨τs⟩(expand(s, b, υs))` -/
  | cons : ∀ {τ τ' : Ty} {T : String} {n : Nat} {τs υs υs' : List Ty},
      τ = .cons T n τs υs →
      τ' = .cons T n τs υs' →
      (hlen : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), Expand s b υs[k] υs'[k]) →
      Expand s b τ τ'
  /-- `expand(s, b, mut_loan α? τ) ::= mut_loan α? expand(s, b, τ)` -/
  | mutLoan : ∀ {τ τ' : Ty} {α : Option Lifetime} {τ₀ τ'₀ : Ty},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan α τ'₀ →
      Expand s b τ₀ τ'₀ →
      Expand s b τ τ'
  /-- `expand(s, b, shr_loan α? τ) ::= shr_loan α? expand(s, b, τ)` -/
  | shrLoan : ∀ {τ τ' : Ty} {α : Option Lifetime} {τ₀ τ'₀ : Ty},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan α τ'₀ →
      Expand s b τ₀ τ'₀ →
      Expand s b τ τ'
  /-- `expand(s, b, res_loan α? (τ_p | τ_c | β? τ_f)) ::=
      res_loan α? (τ'_p | τ'_c | β? τ'_f)` where `τ'_x = expand(s, b, τ_x)` -/
  | resLoan : ∀ {τ τ' : Ty} {α β : Option Lifetime}
      {τ_p τ_c τ_f τ'_p τ'_c τ'_f : Ty},
      τ = .resLoan α τ_p τ_c β τ_f →
      τ' = .resLoan α τ'_p τ'_c β τ'_f →
      Expand s b τ_p τ'_p →
      Expand s b τ_c τ'_c →
      Expand s b τ_f τ'_f →
      Expand s b τ τ'
  /-- `expand(s, b, ⊥τ) ::= ⊥τ` -/
  | bot : ∀ {τ τ' τ₀ : Ty},
      τ = .bot τ₀ →
      τ' = .bot τ₀ →
      Expand s b τ τ'
  /-- `expand(s, b, fnptr(n, C, τs, τ)) ::= fnptr(n, C, τs', τ')` where
      `τ'_k = close(βs, expand(s, b, open(βs, τ_k)))` and
      `τ' = close(βs, expand(s, b, open(βs, τ)))`, for fresh `βs`.
      The binder is opened with fresh lifetimes and closed back. As in
      `End-FnPtr`, `τ'_k = close(βs, expand(s, b, open(βs, τ_k)))` is split in two
      premises (through the intermediate `τ''_k`): Lean does not accept the
      relation nested inside an equation. -/
  | fnPtr : ∀ {τ τ' : Ty} {n : Nat} {C : List LftVarConstraint}
      {τs τs' τs'' : List Ty} {τ₀ τ'₀ τ''₀ : Ty} {βs : List Lifetime},
      τ = .fnPtr n C τs τ₀ →
      τ' = .fnPtr n C τs' τ'₀ →
      Fresh n βs τ.lifetimes →
      (hlen : τs.length = τs'.length) →
      (hlen' : τs'.length = τs''.length) →
      (∀ k (hk : k < τs.length), Expand s b (τs[k].open (βs.map some)) τs''[k]) →
      (∀ k (hk : k < τs.length), τs'[k] = τs''[k].close βs) →
      Expand s b (τ₀.open (βs.map some)) τ''₀ →
      τ'₀ = τ''₀.close βs →
      Expand s b τ τ'
  /-- `expand(s, b, symb(s', τ_lit)) ::= symb(s', τ_lit)` -/
  | symbolic : ∀ {τ τ' : Ty} {s' : SymbolicId} {τ_lit : Literal.Ty},
      τ = .symbolic s' τ_lit →
      τ' = .symbolic s' τ_lit →
      Expand s b τ τ'
  /-- `expand(s, b, ite(s', τ₀, τ₁)) ::= if s = s' then (if b then expand(s, b, τ₀) …)`,
      the `true` branch. -/
  | ifThenElseTrue : ∀ {τ τ' τ₀ τ₁ : Ty},
      τ = .ifThenElse s τ₀ τ₁ →
      b = true →
      Expand s b τ₀ τ' →
      Expand s b τ τ'
  /-- `expand(s, b, ite(s', τ₀, τ₁)) ::= if s = s' then (… else expand(s, b, τ₁))`,
      the `false` branch. -/
  | ifThenElseFalse : ∀ {τ τ' τ₀ τ₁ : Ty},
      τ = .ifThenElse s τ₀ τ₁ →
      b = false →
      Expand s b τ₁ τ' →
      Expand s b τ τ'
  /-- `expand(s, b, ite(s', τ₀, τ₁)) ::= … else ite(s', expand(s, b, τ₀),
      expand(s, b, τ₁))`, the `else` branch (`s ≠ s'`). -/
  | ifThenElseOther : ∀ {τ τ' τ₀ τ₁ τ'₀ τ'₁ : Ty} {s' : SymbolicId},
      τ = .ifThenElse s' τ₀ τ₁ →
      s ≠ s' →
      τ' = .ifThenElse s' τ'₀ τ'₁ →
      Expand s b τ₀ τ'₀ →
      Expand s b τ₁ τ'₁ →
      Expand s b τ τ'
  /-- `expand(s, b, T⟨τs⟩.V) ::= T⟨τs⟩.expand(s, b, V)`, the expansion being
      lifted pointwise to the optional field types of `V`; the lift is
      expressed through `Variants.lookup`, as in `Copy-Variants` (the bound `hk'`
      is Lean-only: it follows from the preceding length premise). -/
  | variants : ∀ {τ τ' : Ty} {T : String} {τs : List Ty} {V V' : List (Option (List Ty))},
      τ = .variants T τs V →
      τ' = .variants T τs V' →
      V.length = V'.length →
      (∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none) →
      (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
        υs.length = υs'.length) →
      (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length), Expand s b υs[k] υs'[k]) →
      Expand s b τ τ'

/-- `τs' = expand(s, b, τs)`: symbolic value expansion lifted pointwise to lists
    of types (`Ty.Expand`). -/
@[typst "jexpand" [true, true, true, true] false]
def Tys.Expand (s : SymbolicId) (b : Bool) (τs τs' : List Ty) : Prop :=
  List.Forall₂ (Ty.Expand s b) τs τs'

/-- `Ω' = expand(s, b, Ω) ::= [(x, expand(s, b, τ)) | (x, τ) ∈ Ω]`: symbolic
    value expansion lifted pointwise to environments (`Ty.Expand`). -/
@[typst "jexpand" [true, true, true, true] false]
def Env.Expand (s : SymbolicId) (b : Bool) (Ω Ω' : Env) : Prop :=
  List.Forall₂ (fun p p' => p.1 = p'.1 ∧ Ty.Expand s b p.2 p'.2)
    Ω.bindings Ω'.bindings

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
  /-- Eval-Assign -/
  | assign : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p rv τ_rv Ω₁ τ_dest π_dest Ω₂},
      s = .assign p rv →
      EvalRv D Δ Γ Ω rv τ_rv Ω₁ →
      Env.PlaceProj Γ Ω₁ p .mut τ_dest π_dest →
      Forgettable D Δ Γ ∅ false τ_dest →
      Compat D τ_rv τ_dest →
      Env.Write Ω₁ π_dest τ_rv Ω₂ →
      Out = {.state .unit Γ Ω₂} →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Free -/
  | free : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p τ π τ_b Ω'},
      s = .free p →
      Env.PlaceProj Γ Ω p .mut (.box τ) π →
      Forgettable D Δ Γ ∅ false τ →
      Compat D τ_b (.box τ) →
      Env.Write Ω π (.bot τ_b) Ω' →
      Out = {.state .unit Γ Ω'} →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Switch. The branches form a partial map from literals to blocks: the
      branch `lit_i → b_i` is the key `lit` with the block `branches[lit]`, and
      the optional fallback branch is `b_other`.

      Forced by Lean: each premise `∀ i, 𝒟, Δ, Γ, Ω ⊢ b_i ⇓ Out_i ∧ Out_i ⊆ Out`
      (and the one of the fallback branch) is split in two premises, and the
      outcome sets `Out_i` are given by the partial function `Outs`, defined on
      the keys of `branches` and bound by the rule, rather than by an existential: Lean rejects a conjunction or an existential
      around the nested occurrence of `EvalBlock` ("nested inductive datatypes
      parameters cannot contain local variables"). -/
  | switch : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p π τ_lit branches} {b_other : Option Block}
      {Outs : (lit : Literal.Val) → lit ∈ branches → Set Outcome}
      {Out_other : Set Outcome},
      s = .switch p branches b_other →
      Env.PlaceProj Γ Ω p .immut τ_lit π →
      τ_lit.IsLitType →
      (b_other = none →
        ∀ v_lit : Literal.Val, v_lit.HasType τ_lit → v_lit ∈ branches) →
      (∀ lit (hlit : lit ∈ branches), EvalBlock D Δ Γ Ω branches[lit] (Outs lit hlit)) →
      (∀ lit (hlit : lit ∈ branches), Outs lit hlit ⊆ Out) →
      (∀ b, b_other = some b → EvalBlock D Δ Γ Ω b Out_other) →
      (∀ b, b_other = some b → Out_other ⊆ Out) →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Match-Cons: select the branch of the known constructor without a
      write. The branches form a partial map from constructor indices to blocks,
      in which the index `l` of the branch `T.C_(n_l) → b_l` with `n_l = n` is its
      key `n`: the bound `l < |…|` is the membership `n ∈ branches`, and
      `n_l = n` selects the block `b_l = branches[n]`. -/
  | matchCons : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p π T n τs υs branches b_l} {Out_l : Set Outcome},
      s = .match p branches →
      Env.PlaceProj Γ Ω p .immut (.cons T n τs υs) π →
      (hn : n ∈ branches) →
      branches[n] = b_l →
      EvalBlock D Δ Γ Ω b_l Out_l →
      Out_l ⊆ Out →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Match-Adt: refine an exact folded ADT view in every branch, after
      instantiating the existential lifetimes of the constructor of the branch
      with fresh lifetimes `γ⃗_k`. The
      branches form a partial map from constructor indices to blocks, in which
      the index `k` of the branch `T.C_(n_k) → b_k` is its key `n_k`.

      Forced by Lean: the premise
      `∀ k, write(Ω, π, …, Ω_k) ∧ 𝒟, Δ, Γ, Ω_k ⊢ b_k ⇓ Out_k ∧ Out_k ⊆ Out` is
      split in three premises, and the environments `Ω_k` and the outcome sets
      `Out_k` are given by the partial functions `Ωs` and `Outs`, defined on the
      keys of `branches` and bound by the rule, rather than by an existential: Lean rejects a conjunction or an existential around
      the nested occurrence of `EvalBlock` ("nested inductive datatypes
      parameters cannot contain local variables"). -/
  | matchAdt : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p π T τs T_d branches} {αs : List (Option Lifetime)}
      {γs : Nat → List Lifetime} {Γs : Nat → LftCtx} {σs : Nat → Subst}
      {Ωs : (k : Nat) → k ∈ branches → Env}
      {Outs : (k : Nat) → k ∈ branches → Set Outcome},
      s = .match p branches →
      Env.PlaceProj Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π →
      D.HasTypeDecl T T_d →
      (∀ k ∈ branches, k < T_d.constructors.length) →
      (∀ n < T_d.constructors.length, n ∈ branches) →
      (∀ k ∈ branches, Fresh (T_d.ctorExists k).length (γs k) Γ.lifetimes) →
      (∀ k ∈ branches, Γs k = Γ.extend (γs k) []) →
      (∀ k ∈ branches, T_d.ctorExists k ≠ [] → EnvNoShared Ω π) →
      (∀ k ∈ branches, σs k = T_d.substParamsExists k αs τs ((γs k).map some)) →
      (∀ k (hk : k ∈ branches),
        Env.Write Ω π (.cons T k τs ((T_d.ctor k).types.map (Ty.subst (σs k)))) (Ωs k hk)) →
      (∀ k (hk : k ∈ branches),
        EvalBlock D Δ (Γs k) (Ωs k hk) branches[k] (Outs k hk)) →
      (∀ k (hk : k ∈ branches), Outs k hk ⊆ Out) →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Match-Variants: refine the place to the constructor stored in the set
      of variants in the branch of every constructor of the set (the other
      branches are not evaluated). As for Eval-Match-Adt, the index `k` of the
      branch `T.C_(n_k) → b_k` is its key `n_k`, the existential `∃ k, n_k = n`
      is the membership `n ∈ branches`, and the premise
      `∀ k, υs, V(n_k) = some υs ⇒ write(Ω, π, …, Ω_k) ∧ 𝒟, Δ, Γ, Ω_k ⊢ b_k ⇓ Out_k ∧ Out_k ⊆ Out`
      is split in three premises, with the environments `Ω_k` and the outcome
      sets `Out_k` given by the partial functions `Ωs` and `Outs` (forced by
      Lean, see Eval-Match-Adt). -/
  | matchVariants : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p π T τs T_d branches} {V : List (Option (List Ty))}
      {Ωs : (k : Nat) → k ∈ branches → Env}
      {Outs : (k : Nat) → k ∈ branches → Set Outcome},
      s = .match p branches →
      Env.PlaceProj Γ Ω p .immut (.variants T τs V) π →
      D.HasTypeDecl T T_d →
      (∀ k ∈ branches, k < T_d.constructors.length) →
      (∀ n υs, Variants.lookup V n = some υs → n ∈ branches) →
      (∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs →
        Env.Write Ω π (.cons T k τs υs) (Ωs k hk)) →
      (∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs →
        EvalBlock D Δ Γ (Ωs k hk) branches[k] (Outs k hk)) →
      (∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs →
        Outs k hk ⊆ Out) →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Loop. `Out` is the outcome set of the body, `Out'` the one of the
      loop. -/
  | loop : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out' : Set Outcome}
      {b Γ_f Ω_f} {Out : Set Outcome},
      s = .loop b →
      Γ.Le Γ_f →
      Env.Subtype D Δ Γ Ω Ω_f →
      Env.ValidLifetimes Γ_f Ω_f →
      EvalBlock D Δ Γ_f Ω_f b Out →
      (∀ r' Γ' Ω', Outcome.state r' Γ' Ω' ∈ Out →
        r' ≠ .unit ∧
          (r' = .continue 0 → Γ'.Le Γ_f ∧ Env.Subtype D Δ Γ' Ω' Ω_f)) →
      Out' = {o' | ∃ o ∈ Out, o.lift = some o'} →
      EvalStmt D Δ Γ Ω s Out'
  /-- Eval-Call. The environments `Ω_0, …, Ω_m` and the values
      `υ_0, …, υ_(m-1)` are the lists `Ωs` and `υs`; the chain
      `m = |ops| = |f_d.inputs|` is stated as two adjacent premises. -/
  | call : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p f αs τs ops f_d m τ_out τ_dest π_dest Ω'} {σ : Subst}
      {Ωs : List Env} {υs : List Ty},
      s = .call p f αs τs ops →
      D.HasFunDecl f f_d →
      αs.length = f_d.lifetimes.length →
      τs.length = f_d.typeVars.length →
      (hm : m = ops.length) →
      (hinputs : ops.length = f_d.inputs.length) →
      σ = f_d.substParams (αs.map some) τs →
      (∀ i (hi : i < αs.length), LftLive Γ αs[i]) →
      (∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ τs[j]) →
      (∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j]) →
      (∀ c ∈ f_d.lifetimeConstraints, LftLe Γ (σ.lftVars c.shorter) (σ.lftVars c.longer)) →
      (∀ j (hj : j < τs.length), f_d.varIsMove j = true →
        τs[j].Moveable D Δ) →
      (∀ j (hj : j < τs.length), f_d.varIsCopy j = true →
        Copyable D Δ τs[j]) →
      (∀ j (hj : j < τs.length), f_d.varIsForget j = true →
        Forgettable D Δ Γ ∅ false τs[j]) →
      (hΩs : Ωs.length = m + 1) →
      Ωs[0] = Ω →
      (hυs : υs.length = m) →
      (∀ k (hk : k < ops.length), EvalOp D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1]) →
      (∀ k (hk : k < ops.length),
        Subtype D Δ Γ ∅ υs[k] (Ty.subst σ f_d.inputs[k].2)) →
      τ_out = Ty.subst σ f_d.output →
      Env.PlaceProj Γ Ωs[m] p .mut τ_dest π_dest →
      Forgettable D Δ Γ ∅ false τ_dest →
      Compat D τ_out τ_dest →
      Env.Write Ωs[m] π_dest τ_out Ω' →
      Out = {.state .unit Γ Ω'} →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-CallPtr: evaluate the operand `op_f` giving the function pointer, then
      the arguments. The call instantiates the lifetimes bound by the pointer
      type with the live lifetimes `αs`, which must satisfy its constraints, and
      the instantiated input and output types must only use live lifetimes.

      The environments `Ω_0, …, Ω_m` and the values `υ_0, …, υ_(m-1)` are the
      lists `Ωs` and `υs`; the chain `m = |ops| = |τs| = |τs'|` is stated as three
      adjacent premises. The premise `∀ k. τ'_k = open(αs, τ_k)` precedes this
      chain, so it is stated with the lookup `τs'[k]?`. `Γ ⊢ C` is only defined
      on constraints between optional free lifetimes (`doc/BC/01-grammar.typ`,
      ⚠ Convention): `open(αs, C)` is the coercion (`LftOptConstraint.toVar`)
      of such constraints `C_o`, which the rule checks instead (coercion
      artefact `open(αs, C) = ↑C_o`); the rule does not apply when `open`
      leaves a bound lifetime. -/
  | callPtr : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p op_f ops m τ_out τ'_out τ_dest π_dest Ω'} {n : Nat}
      {C : List LftVarConstraint} {C_o : List LftOptConstraint} {αs : List Lifetime}
      {τs τs' : List Ty} {Ωs : List Env} {υs : List Ty},
      s = .callPtr p op_f αs ops →
      (hΩs : Ωs.length = m + 1) →
      EvalOp D Δ Γ Ω op_f (.fnPtr n C τs τ_out) Ωs[0] →
      αs.length = n →
      (∀ i (hi : i < αs.length), LftLive Γ αs[i]) →
      (∀ k (hk : k < τs.length), τs'[k]? = some (τs[k].open (αs.map some))) →
      τ'_out = τ_out.open (αs.map some) →
      LftVarConstraint.open (αs.map some) 0 C = C_o.map LftOptConstraint.toVar →
      Γ.SatisfiesList C_o →
      (∀ k (hk : k < τs'.length), Ty.LiveLifetimes Γ τs'[k]) →
      Ty.LiveLifetimes Γ τ'_out →
      (hm : m = ops.length) →
      (hτs : ops.length = τs.length) →
      (hτs' : τs.length = τs'.length) →
      (hυs : υs.length = m) →
      (∀ k (hk : k < ops.length), EvalOp D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1]) →
      (∀ k (hk : k < ops.length), Subtype D Δ Γ ∅ υs[k] τs'[k]) →
      Env.PlaceProj Γ Ωs[m] p .mut τ_dest π_dest →
      Forgettable D Δ Γ ∅ false τ_dest →
      Compat D τ'_out τ_dest →
      Env.Write Ωs[m] π_dest τ'_out Ω' →
      Out = {.state .unit Γ Ω'} →
      EvalStmt D Δ Γ Ω s Out
  /-- Eval-Switch-Symbolic: simplify the conditional types on the symbolic value. -/
  | switchSymbolic : ∀ {Γ : LftCtx} {Ω : Env} {stmt : Statement} {Out : Set Outcome}
      {p : Place} {π : Path} {s : SymbolicId}
      {branches : PartialMap Literal.Val Block}
      {b_true b_false : Block} {Ω_true Ω_false : Env} {Out_true Out_false : Set Outcome},
      stmt = .switch p branches none →
      branches.dom = {.bool true, .bool false} →
      branches[Literal.Val.bool true]? = some b_true →
      branches[Literal.Val.bool false]? = some b_false →
      Env.PlaceProj Γ Ω p .immut (.symbolic s .bool) π →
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
  /-- Eval-Block-Seq. `Out` is the outcome set of the statement `s`, `Out'` the
      one of the block. The outcome sets `Out_o` are given by the partial
      function `cont`, defined on the outcomes `o ∈ Out`. -/
  | seq : ∀ {Γ : LftCtx} {Ω : Env} {b : Block} {Out' : Set Outcome}
      {s b_tail Γ' Ω'} {Out : Set Outcome} {cont : (o : Outcome) → o ∈ Out → Set Outcome},
      b = s :: b_tail →
      Reorg D Δ Γ Ω Γ' Ω' →
      EvalStmt D Δ Γ' Ω' s Out →
      (∀ o (ho : o ∈ Out), ∀ Γ_o Ω_o, o = .state .unit Γ_o Ω_o →
        EvalBlock D Δ Γ_o Ω_o b_tail (cont o ho)) →
      (∀ o (ho : o ∈ Out), (∀ Γ_o Ω_o, o ≠ .state .unit Γ_o Ω_o) →
        cont o ho = {o}) →
      Out' = ⋃ (o) (ho : o ∈ Out), cont o ho →
      EvalBlock D Δ Γ Ω b Out'

end

/-! ### DocGen annotations -/
attribute [docRule "Abort"] EvalStmt.abort
attribute [docRule "Nop"] EvalStmt.nop
attribute [docRule "Return"] EvalStmt.return
attribute [docRule "Break"] EvalStmt.break
attribute [docRule "Continue"] EvalStmt.continue
attribute [docRule "Assign"] EvalStmt.assign
attribute [docRule "Free"] EvalStmt.free
attribute [docRule "Switch"] EvalStmt.switch
attribute [docRule "Match-Cons"] EvalStmt.matchCons
attribute [docRule "Match-Adt"] EvalStmt.matchAdt
attribute [docRule "Match-Variants"] EvalStmt.matchVariants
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
