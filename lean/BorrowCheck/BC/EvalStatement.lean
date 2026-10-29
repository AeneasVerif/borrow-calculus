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

/-! ### Existential lifetimes at a path

See `doc/BC/14-statements.typ`. The reference defines `shared_loans` and
`path_mode` by equations; they are mechanized as inductive judgements with one
constructor per equation (one per operand of the union for `shared_loans`, none
for the `∅` equation), so that their lifetime metavariables range over optional
*free* lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention) and the cases the
equations do not cover are not derivable. -/

/-- `ρ^? ∈ shared_loans(τ, Π)`: `ρ^?` is the lifetime of a shared loan entered
    along the projections `Π` from a value of type `τ`. -/
@[rules "Shared loans entered along a path", "SharedLoans",
  typst "jinsharedloansty" [true, true, true] false]
inductive InSharedLoans : Value → PathElems → Option Lifetime → Prop where
  | box : ∀ {v : Value} {projs : PathElems} {ρ : Option Lifetime} {τ : Value}
      {Pi : PathElems},
      v = .box τ →
      projs = .deref :: Pi →
      InSharedLoans τ Pi ρ →
      InSharedLoans v projs ρ
  | mutBorrow : ∀ {v : Value} {projs : PathElems} {ρ : Option Lifetime}
      {α : Option Lifetime} {τ_p τ_c : Value} {Pi : PathElems},
      v = .mutBorrow α τ_p τ_c →
      projs = .deref :: Pi →
      InSharedLoans τ_c Pi ρ →
      InSharedLoans v projs ρ
  | shrBorrow : ∀ {v : Value} {projs : PathElems} {ρ : Option Lifetime}
      {α : Option Lifetime} {τ : Value} {Pi : PathElems},
      v = .shrBorrow α τ →
      projs = .deref :: Pi →
      InSharedLoans τ Pi ρ →
      InSharedLoans v projs ρ
  | shrLoanHere : ∀ {v : Value} {projs : PathElems} {ρ : Option Lifetime}
      {α : Option Lifetime} {τ : Value} {Pi : PathElems},
      v = .shrLoan α τ →
      projs = .loan :: Pi →
      ρ = α →
      InSharedLoans v projs ρ
  | shrLoan : ∀ {v : Value} {projs : PathElems} {ρ : Option Lifetime}
      {α : Option Lifetime} {τ : Value} {Pi : PathElems},
      v = .shrLoan α τ →
      projs = .loan :: Pi →
      InSharedLoans τ Pi ρ →
      InSharedLoans v projs ρ
  | mutLoan : ∀ {v : Value} {projs : PathElems} {ρ : Option Lifetime}
      {α : Option Lifetime} {τ : Value} {Pi : PathElems},
      v = .mutLoan α τ →
      projs = .loan :: Pi →
      InSharedLoans τ Pi ρ →
      InSharedLoans v projs ρ
  | resLoan : ∀ {v : Value} {projs : PathElems} {ρ : Option Lifetime}
      {α β : Option Lifetime} {τ_p τ_c τ_f : Value} {Pi : PathElems},
      v = .resLoan α τ_p τ_c β τ_f →
      projs = .loan :: Pi →
      InSharedLoans τ_c Pi ρ →
      InSharedLoans v projs ρ
  | fieldTuple : ∀ {v : Value} {projs : PathElems} {ρ : Option Lifetime}
      {τs : List Value} {τ_i : Value} {i : Nat} {Pi : PathElems},
      v = .tuple τs →
      τs[i]? = some τ_i →
      projs = .field i :: Pi →
      InSharedLoans τ_i Pi ρ →
      InSharedLoans v projs ρ
  | fieldCons : ∀ {v : Value} {projs : PathElems} {ρ : Option Lifetime}
      {T : String} {n : Nat} {τs υs : List Value} {υ_f : Value} {f : Nat}
      {Pi : PathElems},
      v = .cons T n τs υs →
      υs[f]? = some υ_f →
      projs = .field f :: Pi →
      InSharedLoans υ_f Pi ρ →
      InSharedLoans v projs ρ

/-- `ρ^? ∈ shared_loans(Ω, π) ::= ρ^? ∈ shared_loans(Ω[i], Π)` for `π = (i, Π)`. -/
@[rules_ext InSharedLoans "SharedLoans", typst "jinsharedloans" [true, true, true] false]
inductive EnvInSharedLoans (Ω : Env) (π : Path) (ρ : Option Lifetime) : Prop where
  | base : ∀ {τ : Value},
      Ω.lookup π.pos = some τ →
      InSharedLoans τ π.projs ρ →
      EnvInSharedLoans Ω π ρ

/-- `path_mode(Γ, m, τ, Π) = m'`: the mode `m'` (`doc/BC/07-extended-subtyping.typ`,
    § Modes) reached at the end of the projections `Π` from a value of type `τ`
    seen in the mode `m`. -/
@[rules "Mode reached along a path", "PathMode",
  typst "jpathmodety" [true, true, true, true, true] false]
inductive PathModeTy : LftCtx → ExtSubtypeMode → Value → PathElems → ExtSubtypeMode → Prop where
  | empty : ∀ {Γ : LftCtx} {m m' : ExtSubtypeMode} {τ : Value} {projs : PathElems},
      projs = [] →
      m' = m →
      PathModeTy Γ m τ projs m'
  | box : ∀ {Γ : LftCtx} {m m' : ExtSubtypeMode} {v τ : Value} {projs Pi : PathElems},
      v = .box τ →
      projs = .deref :: Pi →
      PathModeTy Γ m τ Pi m' →
      PathModeTy Γ m v projs m'
  | mutBorrow : ∀ {Γ : LftCtx} {m m' : ExtSubtypeMode} {v : Value} {α : Option Lifetime}
      {τ_p τ_c : Value} {projs Pi : PathElems},
      v = .mutBorrow α τ_p τ_c →
      projs = .deref :: Pi →
      PathModeTy Γ (ExtSubtypeMode.cross Γ m α) τ_c Pi m' →
      PathModeTy Γ m v projs m'
  | shrBorrow : ∀ {Γ : LftCtx} {m m' : ExtSubtypeMode} {v : Value} {α : Option Lifetime}
      {τ : Value} {projs Pi : PathElems},
      v = .shrBorrow α τ →
      projs = .deref :: Pi →
      PathModeTy Γ (m.share α) τ Pi m' →
      PathModeTy Γ m v projs m'
  | shrLoan : ∀ {Γ : LftCtx} {m m' : ExtSubtypeMode} {v : Value} {α : Option Lifetime}
      {τ : Value} {projs Pi : PathElems},
      v = .shrLoan α τ →
      projs = .loan :: Pi →
      PathModeTy Γ m τ Pi m' →
      PathModeTy Γ m v projs m'
  | mutLoan : ∀ {Γ : LftCtx} {m m' : ExtSubtypeMode} {v : Value} {α : Option Lifetime}
      {τ : Value} {projs Pi : PathElems},
      v = .mutLoan α τ →
      projs = .loan :: Pi →
      PathModeTy Γ m.strict τ Pi m' →
      PathModeTy Γ m v projs m'
  | resLoan : ∀ {Γ : LftCtx} {m m' : ExtSubtypeMode} {v : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value} {projs Pi : PathElems},
      v = .resLoan α τ_p τ_c β τ_f →
      projs = .loan :: Pi →
      PathModeTy Γ (ExtSubtypeMode.cross Γ m α) τ_c Pi m' →
      PathModeTy Γ m v projs m'
  | fieldTuple : ∀ {Γ : LftCtx} {m m' : ExtSubtypeMode} {v : Value} {τs : List Value}
      {τ_i : Value} {i : Nat} {projs Pi : PathElems},
      v = .tuple τs →
      τs[i]? = some τ_i →
      projs = .field i :: Pi →
      PathModeTy Γ m τ_i Pi m' →
      PathModeTy Γ m v projs m'
  | fieldCons : ∀ {Γ : LftCtx} {m m' : ExtSubtypeMode} {v : Value} {T : String} {n : Nat}
      {τs υs : List Value} {υ_f : Value} {f : Nat} {projs Pi : PathElems},
      v = .cons T n τs υs →
      υs[f]? = some υ_f →
      projs = .field f :: Pi →
      PathModeTy Γ m υ_f Pi m' →
      PathModeTy Γ m v projs m'

/-- `path_mode(Γ, Ω, π) = m' ::= path_mode(Γ, regular, Ω[i], Π) = m'` for
    `π = (i, Π)`. -/
@[rules_ext PathModeTy "PathMode", typst "jpathmode" [true, true, true, true] false]
inductive PathMode (Γ : LftCtx) (Ω : Env) (π : Path) (m' : ExtSubtypeMode) : Prop where
  | base : ∀ {τ : Value},
      Ω.lookup π.pos = some τ →
      PathModeTy Γ .regular τ π.projs m' →
      PathMode Γ Ω π m'

/-- The instantiation `Γ, Ω ⊢ π ⇝_n γ?⃗, Γ'` of the `n` existential lifetimes of a
    constructor unfolded at the path `π`. -/
@[rules "Instantiation of existential lifetimes", "InstExists",
  typst "jinstexists" [true, true, true, true, true, true]]
inductive InstExists (Γ : LftCtx) (Ω : Env) (π : Path) (n : Nat)
    (γs? : List (Option Lifetime)) (Γ' : LftCtx) : Prop where
  /-- InstExists-Reveal: outside a shared borrow, the existential lifetimes are
      instantiated with fresh lifetimes `γ⃗`, which outlive the shared loans
      crossed by `π`. `C` being a list, the premise `C ⊆ {λ ≤ γ_l | λ ∈ Γ.live, l < n}`
      is stated on the set of its elements. -/
  | reveal : ∀ {γs : List Lifetime} {C : List LftOptConstraint},
      PathMode Γ Ω π .regular →
      (hfresh : Fresh n γs (Γ.lifetimes ∪ Ω.allLifetimes)) →
      γs? = γs.map some →
      {c | c ∈ C} ⊆ {c | ∃ «λ» ∈ Γ.live, ∃ l, ∃ hl : l < n,
        c = ⟨some «λ», some (γs[l]'(hfresh.1 ▸ hl))⟩} →
      Γ' = Γ.extend γs C →
      (∀ ρ, EnvInSharedLoans Ω π ρ →
        ∀ l (hl : l < n), LftLe Γ' ρ (some (γs[l]'(hfresh.1 ▸ hl)))) →
      InstExists Γ Ω π n γs? Γ'
  /-- InstExists-View: in the mode `shared-exists(ρ^?)`, the existential lifetimes
      are instantiated with `ρ^?`. -/
  | view : ∀ {ρ : Option Lifetime},
      PathMode Γ Ω π (.sharedExists ρ) →
      γs?.length = n →
      (∀ l (hl : l < γs?.length), γs?[l] = ρ) →
      Γ' = Γ →
      InstExists Γ Ω π n γs? Γ'
  /-- InstExists-None -/
  | none :
      n = 0 →
      γs? = [] →
      Γ' = Γ →
      InstExists Γ Ω π n γs? Γ'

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
      (`InstExists`); through a shared borrow, these lifetimes must be
      shared-covariant. -/
  | matchAdt : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
      {p π T τs T_d branches} {αs : List (Option Lifetime)}
      {γs? : Nat → List (Option Lifetime)} {Γs : Nat → LftCtx}
      {Ωs : Nat → Env} {outs : Nat → Set Outcome},
      s = .match p branches →
      EnvAccess Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π →
      D.HasTypeDecl T T_d →
      (∀ k ∈ branches, k < T_d.constructors.length) →
      (∀ n < T_d.constructors.length, n ∈ branches) →
      (∀ k b, branches[k]? = some b →
        ∀ m, PathMode Γ Ω π m → m.IsShared → T_d.ExistsSharedCovariant D k) →
      (∀ k b, branches[k]? = some b →
        InstExists Γ Ω π (T_d.ctorExists k).length (γs? k) (Γs k)) →
      (∀ k b, branches[k]? = some b →
        EnvWrite Ω π (.cons T k τs (T_d.fieldTypes k αs τs (γs? k))) (Ωs k)) →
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
attribute [docRule "Box"] InSharedLoans.box
attribute [docRule "MutableBorrow"] InSharedLoans.mutBorrow
attribute [docRule "SharedBorrow"] InSharedLoans.shrBorrow
attribute [docRule "SharedLoan-Here"] InSharedLoans.shrLoanHere
attribute [docRule "SharedLoan"] InSharedLoans.shrLoan
attribute [docRule "MutableLoan"] InSharedLoans.mutLoan
attribute [docRule "ReservedLoan"] InSharedLoans.resLoan
attribute [docRule "FieldTuple"] InSharedLoans.fieldTuple
attribute [docRule "FieldCons"] InSharedLoans.fieldCons
attribute [docRule "Base"] EnvInSharedLoans.base
attribute [docRule "Empty"] PathModeTy.empty
attribute [docRule "Box"] PathModeTy.box
attribute [docRule "MutableBorrow"] PathModeTy.mutBorrow
attribute [docRule "SharedBorrow"] PathModeTy.shrBorrow
attribute [docRule "SharedLoan"] PathModeTy.shrLoan
attribute [docRule "MutableLoan"] PathModeTy.mutLoan
attribute [docRule "ReservedLoan"] PathModeTy.resLoan
attribute [docRule "FieldTuple"] PathModeTy.fieldTuple
attribute [docRule "FieldCons"] PathModeTy.fieldCons
attribute [docRule "Base"] PathMode.base
attribute [docRule "Reveal", docKeepEqualities] InstExists.reveal
attribute [docRule "View"] InstExists.view
attribute [docRule "None"] InstExists.none
attribute [docRule "Block-Empty"] EvalBlock.empty
attribute [docRule "Block-Seq"] EvalBlock.seq

attribute [typst "runit"] Result.unit
attribute [typst "rreturn"] Result.return
attribute [typst "rbreak" [true] false] Result.break
attribute [typst "rcontinue" [true] false] Result.continue
attribute [typst "ostate" [true, true, true] false] Outcome.state

end BorrowCheck.BC

end
