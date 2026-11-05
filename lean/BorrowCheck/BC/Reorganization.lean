module

public import BorrowCheck.BC.Path
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.BC.Endable
public import BorrowCheck.BC.Substitution
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

def LftConstraint.mentions (c : LftConstraint)
    (Alpha : Finset Lifetime) : Prop :=
  c.shorter ∈ Alpha ∨ c.longer ∈ Alpha

@[grind =]
def LftConstraint.substLifetimes
    (σ : Lifetime → Lifetime) (c : LftConstraint) : LftConstraint :=
  ⟨σ c.shorter, σ c.longer⟩

@[typst "lsubst" [true, true] false]
def LftCtx.substLifetimes
    (σ : Lifetime → Lifetime) (Γ : LftCtx) : LftCtx :=
  { live := Γ.live.image σ
    frozen := Γ.frozen.image σ
    constraints := Γ.constraints.image (LftConstraint.substLifetimes σ)
    frozenLive := by grind
    liveValid := by grind }

/-- `σ(τ)`: map `σ` over every free lifetime stored in `τ`, including the free
    endpoints of the constraints of its function pointers. Bound lifetimes are
    left unchanged. -/
@[typst "lsubst" [true, true] false]
def Value.substLifetimes (σ : Lifetime → Lifetime) : Value → Value
  | .lit l => .lit l
  | .var name => .var name
  | .tuple τs => .tuple (τs.map (Value.substLifetimes σ))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (α.map (LftVar.rename σ))
        (τ_p.substLifetimes σ) (τ_c.substLifetimes σ)
  | .shrBorrow α τ =>
      .shrBorrow (α.map (LftVar.rename σ)) (τ.substLifetimes σ)
  | .mutLoan α τ =>
      .mutLoan (α.map (LftVar.rename σ)) (τ.substLifetimes σ)
  | .shrLoan α τ =>
      .shrLoan (α.map (LftVar.rename σ)) (τ.substLifetimes σ)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (α.map (LftVar.rename σ)) (τ_p.substLifetimes σ)
        (β.map (LftVar.rename σ)) (τ_f.substLifetimes σ)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (α.map (LftVar.rename σ)) (τ_p.substLifetimes σ) (τ_c.substLifetimes σ)
        (β.map (LftVar.rename σ)) (τ_f.substLifetimes σ)
  | .box τ => .box (τ.substLifetimes σ)
  | .adt T αs τs =>
      .adt T (αs.map (fun α => α.map (LftVar.rename σ))) (τs.map (Value.substLifetimes σ))
  | .cons T n τs υs =>
      .cons T n (τs.map (Value.substLifetimes σ))
        (υs.map (Value.substLifetimes σ))
  | .bot τ => .bot (τ.substLifetimes σ)
  | .fnPtr n C τs τ =>
      .fnPtr n (C.map (fun c =>
          ⟨c.shorter.map (LftVar.rename σ), c.longer.map (LftVar.rename σ)⟩))
        (τs.map (Value.substLifetimes σ)) (τ.substLifetimes σ)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ =>
      .ifThenElse s (τ₀.substLifetimes σ) (τ₁.substLifetimes σ)

@[typst "lsubst" [true, true] false]
def Env.substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) : Env :=
  { bindings := Ω.bindings.map
      (fun (x, τ) => (x, τ.substLifetimes σ)) }

/-- Lifetime ending selects exactly the killed target context. -/
@[typst "lend" [true, true] false]
noncomputable def LftCtx.endLifetimes (Γ : LftCtx) (Alpha : Finset Lifetime) : LftCtx :=
  Γ.killSet Alpha

/-- `no_lifetime_for(Γ, τ)`: every lifetime inspected in `τ` is empty or live in
    `Γ` (`doc/Proofs/llbca.typ`, § Reorganizations). The binder of a function
    pointer is opened with fresh lifetimes, made live.

    The reference defines `no_lifetime_for` by equations; it is mechanized as an
    inductive predicate with one constructor per equation, so that its lifetime
    metavariables range over optional *free* lifetimes (`doc/BC/01-grammar.typ`,
    ⚠ Convention). -/
@[rules "BC types without lifetimes for the ended lifetimes", "NoLifetimeFor",
  typst "pnolft" [true, true] false]
inductive Value.noLifetimeFor : LftCtx → Value → Prop where
  | lit : ∀ {Γ : LftCtx} {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      noLifetimeFor Γ v
  | var : ∀ {Γ : LftCtx} {v : Value} {a : String},
      v = .var a →
      noLifetimeFor Γ v
  | tuple : ∀ {Γ : LftCtx} {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), noLifetimeFor Γ τs[i]) →
      noLifetimeFor Γ v
  | box : ∀ {Γ : LftCtx} {v τ : Value},
      v = .box τ →
      noLifetimeFor Γ τ →
      noLifetimeFor Γ v
  | mutBorrow : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      LftLiveOpt Γ α →
      noLifetimeFor Γ τ_p →
      noLifetimeFor Γ τ_c →
      noLifetimeFor Γ v
  | shrBorrow : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      LftLiveOpt Γ α →
      noLifetimeFor Γ τ →
      noLifetimeFor Γ v
  | resBorrow : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftLiveOpt Γ α →
      LftLiveOpt Γ β →
      noLifetimeFor Γ τ_p →
      noLifetimeFor Γ τ_f →
      noLifetimeFor Γ v
  | mutLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      LftLiveOpt Γ α →
      noLifetimeFor Γ τ →
      noLifetimeFor Γ v
  | shrLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      LftLiveOpt Γ α →
      noLifetimeFor Γ τ →
      noLifetimeFor Γ v
  | resLoan : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      LftLiveOpt Γ α →
      LftLiveOpt Γ β →
      noLifetimeFor Γ τ_p →
      noLifetimeFor Γ τ_c →
      noLifetimeFor Γ τ_f →
      noLifetimeFor Γ v
  | adt : ∀ {Γ : LftCtx} {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (∀ i (hi : i < αs.length), LftLiveOpt Γ αs[i]) →
      (∀ j (hj : j < τs.length), noLifetimeFor Γ τs[j]) →
      noLifetimeFor Γ v
  | cons : ∀ {Γ : LftCtx} {v : Value} {T : String} {n : Nat} {τs υs : List Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), noLifetimeFor Γ υs[k]) →
      noLifetimeFor Γ v
  | bot : ∀ {Γ : LftCtx} {v τ : Value},
      v = .bot τ →
      noLifetimeFor Γ v
  | symbolic : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      noLifetimeFor Γ v
  | ifThenElse : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      noLifetimeFor Γ τ₀ →
      noLifetimeFor Γ τ₁ →
      noLifetimeFor Γ v
  | fnPtr : ∀ {Γ : LftCtx} {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      Fresh n βs (Γ.lifetimes ∪ v.allLifetimes) →
      LftVarConstraint.AllValid (Γ.addLives βs) (LftVarConstraint.openBody (βs.map some) C) →
      (∀ k (hk : k < τs.length),
        noLifetimeFor (Γ.addLives βs) (τs[k].openBody (βs.map some))) →
      noLifetimeFor (Γ.addLives βs) (τ.openBody (βs.map some)) →
      noLifetimeFor Γ v

/-- `{β ↦ ∅ | Γ ⊢ dead(β)}(τ)`: replace every lifetime of `τ` that is dead in
    `Γ` with `∅`, leaving the rest of `τ` unchanged. The substitution is not
    applied inside the layout annotations (the type carried by a bottom, the
    type arguments of a constructor application). Used by `EndValue-FnPtr`
    (`doc/Proofs/llbca.typ`) on the type arguments of a function pointer. -/
@[typst "tenddead" [true, true] false]
noncomputable def Value.endDeadLifetimes (Γ : LftCtx) (τ : Value) : Value :=
  τ.mapOptLifetimesNoLayout (fun α => if LftDead Γ α then none else α)

@[rules "BC lifetime-ending rules", "End", typst "jend" [true, true, true, true]]
inductive Value.EndLifetimes (D : DeclCtx) :
    LftCtx →
    Value → Value → Prop where
  | lit : ∀ {Γ : LftCtx} {τ τ' : Value} {l : Literal.Ty},
      τ = .lit l →
      τ' = .lit l →
      EndLifetimes D Γ τ τ'
  | var : ∀ {Γ : LftCtx} {τ τ' : Value} {name : String},
      τ = .var name →
      τ' = .var name →
      EndLifetimes D Γ τ τ'
  | tuple : ∀ {Γ : LftCtx} {τ τ' : Value} {τs τs' : List Value},
      τ = .tuple τs →
      τ' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        EndLifetimes D Γ τs[i] τs'[i]) →
      EndLifetimes D Γ τ τ'
  | adt : ∀ {Γ : LftCtx} {τ τ' : Value} {T : String}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      τ = .adt T (αs.map LftVar.ofOpt) τs →
      τ' = .adt T (αs'.map LftVar.ofOpt) τs' →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length), αs'[i] = Γ.endLft αs[i]) →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), EndLifetimes D Γ τs[j] τs'[j]) →
      EndLifetimes D Γ τ τ'
  | cons : ∀ {Γ : LftCtx} {τ τ' : Value} {T : String} {n : Nat}
      {τs τs' υs υs' : List Value},
      τ = .cons T n τs υs →
      τ' = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), EndLifetimes D Γ υs[k] υs'[k]) →
      EndLifetimes D Γ τ τ'
  | mutBorrowDead : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime}
      {τ_p τ_c τ'_p τ'_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow none τ'_p τ'_c →
      LftDead Γ α →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_c τ'_c →
      EndLifetimes D Γ τ τ'
  | mutBorrowLive : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime}
      {τ_p τ_c τ'_p τ'_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow α τ'_p τ'_c →
      LftLiveNonempty Γ α →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_c τ'_c →
      EndLifetimes D Γ τ τ'
  | shrBorrowDead : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow none τ'₀ →
      LftDead Γ α →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | shrBorrowLive : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow α τ'₀ →
      LftLiveNonempty Γ α →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | mutLoanDead : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan none τ'₀ →
      LftDead Γ α →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | mutLoanLive : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan α τ'₀ →
      LftLiveNonempty Γ α →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | shrLoanDead : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan none τ'₀ →
      LftDead Γ α →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | shrLoanLive : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan α τ'₀ →
      LftLiveNonempty Γ α →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | resBorrow : ∀ {Γ : LftCtx} {τ τ' τ_p τ'_p τ_f τ'_f : Value}
      {α α' β β' : Option Lifetime},
      τ = .resBorrow α τ_p β τ_f →
      τ' = .resBorrow α' τ'_p β' τ'_f →
      α' = Γ.endLft α →
      β' = Γ.endLft β →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_f τ'_f →
      EndLifetimes D Γ τ τ'
  | resLoan : ∀ {Γ : LftCtx} {τ τ' τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
      {α α' β β' : Option Lifetime},
      τ = .resLoan α τ_p τ_c β τ_f →
      τ' = .resLoan α' τ'_p τ'_c β' τ'_f →
      α' = Γ.endLft α →
      β' = Γ.endLft β →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_c τ'_c →
      EndLifetimes D Γ τ_f τ'_f →
      EndLifetimes D Γ τ τ'
  | box : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Value},
      τ = .box τ₀ →
      τ' = .box τ'₀ →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  /-- End-Bottom: a bottom's annotation is only a memory-layout witness, so
      ending may replace it by any compatible type — in particular by the one
      obtained by normalizing its dead lifetimes. -/
  | bot : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Value},
      τ = .bot τ₀ →
      τ' = .bot τ'₀ →
      Compat D τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  /-- End-FnPtr: the binder is opened with fresh lifetimes, made live, and closed
      back; the constraints are ended with `endConstraints`. The premise
      `closed(open(β⃗, C))` is a Lean-only artefact: `end_Γ'(C)` is only defined
      on constraints between optional free lifetimes (`doc/BC/01-grammar.typ`,
      ⚠ Convention), to which `open` converts them
      (`LftVarConstraint.openFree`). -/
  | fnPtr : ∀ {Γ : LftCtx} {Γ' : LftCtx} {τ τ' τ₀ τ'₀ τ''₀ : Value} {n : Nat}
      {C C' : List LftVarConstraint} {τs τs' τs'' : List Value} {βs : List Lifetime},
      τ = .fnPtr n C τs τ₀ →
      τ' = .fnPtr n C' τs' τ'₀ →
      Fresh n βs (Γ.lifetimes ∪ τ.allLifetimes) →
      Γ' = Γ.addLives βs →
      (hlen : τs.length = τs''.length) →
      (hlen' : τs.length = τs'.length) →
      /- `∀ k. End(…, τ''_k) ∧ τ'_k = close(β⃗, τ''_k)` is split in two premises:
         Lean does not accept the judgement nested inside a conjunction -/
      (∀ k (hk : k < τs.length), EndLifetimes D Γ' (τs[k].openBody (βs.map some)) τs''[k]) →
      (∀ k (hk : k < τs.length), τs'[k] = τs''[k].closeBody βs) →
      EndLifetimes D Γ' (τ₀.openBody (βs.map some)) τ''₀ →
      τ'₀ = τ''₀.closeBody βs →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) →
      C' = LftOptConstraint.closeBody βs
        (endConstraints Γ' (LftVarConstraint.openFree (βs.map some) C)) →
      EndLifetimes D Γ τ τ'
  | symbolic : ∀ {Γ : LftCtx} {τ τ' : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      τ = .symbolic s τ_lit →
      τ' = .symbolic s τ_lit →
      EndLifetimes D Γ τ τ'
  | ifThenElse : ∀ {Γ : LftCtx} {τ τ' τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId},
      τ = .ifThenElse s τ₀ τ₁ →
      τ' = .ifThenElse s τ'₀ τ'₁ →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ₁ τ'₁ →
      EndLifetimes D Γ τ τ'

/-- `has_dead_borrow(𝒟, Γ, τ)`: `τ` may use a lifetime dead in `Γ`, through a
    borrow or as an ADT lifetime argument (ADTs are opaque, so their lifetime
    arguments are conservatively treated as if they were used by a borrow). Loan
    lifetimes are ignored, and so are the activation lifetime `α?` of a
    reserved borrow (ending it activates the borrow) and the lifetimes of a
    reserved loan. A function pointer, and an ADT argument at a `Call`
    parameter, count as soon as one of their lifetimes is dead
    (`Γ ⊢ live(τ)` does not hold) (`doc/BC/17-strong-reorg.typ`).

    The reference defines `has_dead_borrow` by equations; it is mechanized as an
    inductive predicate, so that its lifetime metavariables range over optional
    *free* lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention). The equations whose
    right-hand side is `false` have no constructor; a disjunction gives one
    constructor per disjunct; the conditional `if Γ ⊢ dead(α?) then A else B` of
    the reserved-loan equation gives constructors with the premise `Γ ⊢ dead(α?)`
    (for `A`) or `¬ (Γ ⊢ dead(α?))` (for each disjunct of `B`). -/
@[rules "Types that may use a dead lifetime", "HasDeadBorrow",
  typst "phasdeadborrow" [true, true, true] false]
inductive Value.HasDeadBorrow (D : DeclCtx) : LftCtx → Value → Prop where
  | tuple : ∀ {Γ : LftCtx} {v : Value} {τs : List Value} {i : Nat},
      v = .tuple τs →
      (hi : i < τs.length) →
      HasDeadBorrow D Γ τs[i] →
      HasDeadBorrow D Γ v
  | adtLifetime : ∀ {Γ : LftCtx} {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value} {i : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (hi : i < αs.length) →
      LftDead Γ αs[i] →
      HasDeadBorrow D Γ v
  | adtArg : ∀ {Γ : LftCtx} {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value} {j : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (hj : j < τs.length) →
      HasDeadBorrow D Γ τs[j] →
      HasDeadBorrow D Γ v
  /-- The third disjunct of the ADT equation: an argument at a `Call`
      parameter has a lifetime that is not live. -/
  | adtCall : ∀ {Γ : LftCtx} {v : Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value} {j : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hj : j < τs.length) →
      T_d.callClause j = true →
      ¬ Value.AllLiveLifetimes Γ τs[j] →
      HasDeadBorrow D Γ v
  | cons : ∀ {Γ : LftCtx} {v : Value} {T : String} {n : Nat} {τs υs : List Value}
      {k : Nat},
      v = .cons T n τs υs →
      (hk : k < υs.length) →
      HasDeadBorrow D Γ υs[k] →
      HasDeadBorrow D Γ v
  | box : ∀ {Γ : LftCtx} {v τ : Value},
      v = .box τ →
      HasDeadBorrow D Γ τ →
      HasDeadBorrow D Γ v
  | mutBorrowDead : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      HasDeadBorrow D Γ v
  | mutBorrowPromised : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      HasDeadBorrow D Γ τ_p →
      HasDeadBorrow D Γ v
  | mutBorrowCurrent : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      HasDeadBorrow D Γ τ_c →
      HasDeadBorrow D Γ v
  | shrBorrowDead : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      LftDead Γ α →
      HasDeadBorrow D Γ v
  | shrBorrow : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      HasDeadBorrow D Γ τ →
      HasDeadBorrow D Γ v
  | mutLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      HasDeadBorrow D Γ τ →
      HasDeadBorrow D Γ v
  | shrLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      HasDeadBorrow D Γ τ →
      HasDeadBorrow D Γ v
  | fnPtr : ∀ {Γ : LftCtx} {v : Value} {n : Nat}
      {C : List LftVarConstraint} {τs : List Value} {τ : Value},
      v = .fnPtr n C τs τ →
      ¬ Value.AllLiveLifetimes Γ (.fnPtr n C τs τ) →
      HasDeadBorrow D Γ v
  | resBorrowDead : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftDead Γ β →
      HasDeadBorrow D Γ v
  | resBorrowPromised : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
      {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      HasDeadBorrow D Γ τ_p →
      HasDeadBorrow D Γ v
  | resBorrowFuture : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      HasDeadBorrow D Γ τ_f →
      HasDeadBorrow D Γ v
  /-- The `then` branch of the reserved-loan equation. -/
  | resLoanDead : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      HasDeadBorrow D Γ τ_f →
      HasDeadBorrow D Γ v
  /-- The `else` branch of the reserved-loan equation (three disjuncts). -/
  | resLoanPromised : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      ¬ LftDead Γ α →
      HasDeadBorrow D Γ τ_p →
      HasDeadBorrow D Γ v
  | resLoanCurrent : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      ¬ LftDead Γ α →
      HasDeadBorrow D Γ τ_c →
      HasDeadBorrow D Γ v
  | resLoanFuture : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      ¬ LftDead Γ α →
      HasDeadBorrow D Γ τ_f →
      HasDeadBorrow D Γ v
  | ifThenElseLeft : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      HasDeadBorrow D Γ τ₀ →
      HasDeadBorrow D Γ v
  | ifThenElseRight : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      HasDeadBorrow D Γ τ₁ →
      HasDeadBorrow D Γ v

noncomputable instance (D : DeclCtx) (Γ : LftCtx) (τ : Value) :
    Decidable (τ.HasDeadBorrow D Γ) :=
  Classical.propDecidable _

/-- Strong lifetime ending removes dead loans and replaces with compatible
    bottom values the outermost borrows and ADTs that may use a lifetime dead
    in `Γ` (`has_dead_borrow`). -/
@[rules "BC strong lifetime-ending rules", "StrongEnd",
  typst "jstrongend" [true, true, true, true, true]]
inductive Value.StrongEndLifetimes (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx →
    Value → Value → Prop where
  | lit : ∀ {Γ : LftCtx} {τ τ' : Value} {l : Literal.Ty},
      τ = .lit l →
      τ' = .lit l →
      StrongEndLifetimes D Δ Γ τ τ'
  | var : ∀ {Γ : LftCtx} {τ τ' : Value} {name : String},
      τ = .var name →
      τ' = .var name →
      StrongEndLifetimes D Δ Γ τ τ'
  | tuple : ∀ {Γ : LftCtx} {τ τ' : Value} {τs τs' : List Value},
      τ = .tuple τs →
      τ' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        StrongEndLifetimes D Δ Γ
          τs[i]
          τs'[i]) →
      StrongEndLifetimes D Δ Γ τ τ'
  | box : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Value},
      τ = .box τ₀ →
      τ' = .box τ'₀ →
      StrongEndLifetimes D Δ Γ τ₀ τ'₀ →
      StrongEndLifetimes D Δ Γ τ τ'
  /-- StrongEnd-Adt-Dead: as for borrows, an ADT that may use a dead lifetime
      is replaced by a compatible bottom. -/
  | adtDead : ∀ {Γ : LftCtx} {τ τ' τ_b : Value} {T : String}
      {αs : List (Option Lifetime)} {τs : List Value},
      τ = .adt T (αs.map LftVar.ofOpt) τs →
      τ' = .bot τ_b →
      (Value.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ →
      Compat D τ_b (.adt T (αs.map LftVar.ofOpt) τs) →
      StrongEndLifetimes D Δ Γ τ τ'
  | adt : ∀ {Γ : LftCtx} {τ τ' : Value} {T : String}
      {αs : List (Option Lifetime)} {τs τs' : List Value},
      τ = .adt T (αs.map LftVar.ofOpt) τs →
      τ' = .adt T (αs.map LftVar.ofOpt) τs' →
      ¬ (Value.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), StrongEndLifetimes D Δ Γ τs[j] τs'[j]) →
      StrongEndLifetimes D Δ Γ τ τ'
  | cons : ∀ {Γ : LftCtx} {τ τ' : Value} {T : String} {n : Nat}
      {τs τs' υs υs' : List Value},
      τ = .cons T n τs υs →
      τ' = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), StrongEndLifetimes D Δ Γ υs[k] υs'[k]) →
      StrongEndLifetimes D Δ Γ τ τ'
  | mutBorrowDead : ∀ {Γ : LftCtx} {τ τ' τ_p τ_c τ_b : Value}
      {α : Option Lifetime},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .bot τ_b →
      (Value.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ →
      Compat D τ_b (.mutBorrow α τ_p τ_c) →
      StrongEndLifetimes D Δ Γ τ τ'
  | mutBorrowLive : ∀ {Γ : LftCtx} {τ τ' τ_p τ_c τ'_p τ'_c : Value}
      {α : Option Lifetime},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow α τ'_p τ'_c →
      ¬ (Value.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ →
      StrongEndLifetimes D Δ Γ τ_p τ'_p →
      StrongEndLifetimes D Δ Γ τ_c τ'_c →
      StrongEndLifetimes D Δ Γ τ τ'
  | shrBorrowDead : ∀ {Γ : LftCtx} {τ τ' τ₀ τ_b : Value}
      {α : Option Lifetime},
      τ = .shrBorrow α τ₀ →
      τ' = .bot τ_b →
      (Value.shrBorrow α τ₀).HasDeadBorrow D Γ →
      Compat D τ_b (.shrBorrow α τ₀) →
      StrongEndLifetimes D Δ Γ τ τ'
  | shrBorrowLive : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow α τ'₀ →
      ¬ (Value.shrBorrow α τ₀).HasDeadBorrow D Γ →
      StrongEndLifetimes D Δ Γ τ₀ τ'₀ →
      StrongEndLifetimes D Δ Γ τ τ'
  | mutLoanDead : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .mutLoan α τ₀ →
      τ' = τ'₀ →
      LftDead Γ α →
      StrongEndLifetimes D Δ Γ τ₀ τ'₀ →
      StrongEndLifetimes D Δ Γ τ τ'
  | mutLoanLive : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan α τ'₀ →
      LftLiveNonempty Γ α →
      StrongEndLifetimes D Δ Γ τ₀ τ'₀ →
      StrongEndLifetimes D Δ Γ τ τ'
  | shrLoanDead : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .shrLoan α τ₀ →
      τ' = τ'₀ →
      LftDead Γ α →
      StrongEndLifetimes D Δ Γ τ₀ τ'₀ →
      StrongEndLifetimes D Δ Γ τ τ'
  | shrLoanLive : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan α τ'₀ →
      LftLiveNonempty Γ α →
      StrongEndLifetimes D Δ Γ τ₀ τ'₀ →
      StrongEndLifetimes D Δ Γ τ τ'
  | resBorrowActivate : ∀ {Γ : LftCtx} {τ τ' τ_p τ_f : Value} {α β : Option Lifetime},
      τ = .resBorrow α τ_p β τ_f →
      LftDead Γ α →
      StrongEndLifetimes D Δ Γ (.mutBorrow β τ_f τ_p) τ' →
      StrongEndLifetimes D Δ Γ τ τ'
  /-- StrongEnd-ReservedBorrow-Dead: a reserved borrow whose activation
      lifetime is live but that may use a dead lifetime is replaced by a
      compatible bottom. -/
  | resBorrowDead : ∀ {Γ : LftCtx} {τ τ' τ_p τ_f τ_b : Value} {α β : Option Lifetime},
      τ = .resBorrow α τ_p β τ_f →
      τ' = .bot τ_b →
      LftLiveNonempty Γ α →
      (Value.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ →
      Compat D τ_b (.resBorrow α τ_p β τ_f) →
      StrongEndLifetimes D Δ Γ τ τ'
  | resBorrowLive : ∀ {Γ : LftCtx} {τ τ' τ_p τ'_p τ_f τ'_f : Value}
      {α β : Option Lifetime},
      τ = .resBorrow α τ_p β τ_f →
      τ' = .resBorrow α τ'_p β τ'_f →
      LftLiveNonempty Γ α →
      ¬ (Value.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ →
      StrongEndLifetimes D Δ Γ τ_p τ'_p →
      StrongEndLifetimes D Δ Γ τ_f τ'_f →
      StrongEndLifetimes D Δ Γ τ τ'
  | resLoanActivate : ∀ {Γ : LftCtx} {τ τ' τ_p τ_c τ_f : Value} {α β : Option Lifetime},
      τ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      StrongEndLifetimes D Δ Γ (.mutLoan β τ_f) τ' →
      StrongEndLifetimes D Δ Γ τ τ'
  | resLoanLive : ∀ {Γ : LftCtx} {τ τ' τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
      {α β : Option Lifetime},
      τ = .resLoan α τ_p τ_c β τ_f →
      τ' = .resLoan α τ'_p τ'_c β τ'_f →
      LftLiveNonempty Γ α →
      StrongEndLifetimes D Δ Γ τ_p τ'_p →
      StrongEndLifetimes D Δ Γ τ_c τ'_c →
      StrongEndLifetimes D Δ Γ τ_f τ'_f →
      StrongEndLifetimes D Δ Γ τ τ'
  /-- StrongEnd-Bottom: as for `End-Bottom`, the annotation may be replaced by
      any compatible type. -/
  | bot : ∀ {Γ : LftCtx} {τ τ' τ_b τ'_b : Value},
      τ = .bot τ_b →
      τ' = .bot τ'_b →
      Compat D τ_b τ'_b →
      StrongEndLifetimes D Δ Γ τ τ'
  /-- StrongEnd-FnPtr-Dead: a function pointer satisfying `has_dead_borrow` (it
      may use a dead lifetime) is replaced by a
      compatible bottom. -/
  | fnPtrDead : ∀ {Γ : LftCtx} {τ τ' τ₀ τ_b : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value},
      τ = .fnPtr n C τs τ₀ →
      τ' = .bot τ_b →
      (Value.fnPtr n C τs τ₀).HasDeadBorrow D Γ →
      Compat D τ_b (.fnPtr n C τs τ₀) →
      StrongEndLifetimes D Δ Γ τ τ'
  /-- StrongEnd-FnPtr-Live: the binder is opened with fresh lifetimes, made live,
      and closed back; the constraints are ended with `endConstraints`. The
      premise `closed(open(β⃗, C))` is a Lean-only artefact, as in `End-FnPtr`. -/
  | fnPtrLive : ∀ {Γ : LftCtx} {Γ' : LftCtx} {τ τ' τ₀ τ'₀ τ''₀ : Value} {n : Nat}
      {C C' : List LftVarConstraint} {τs τs' τs'' : List Value} {βs : List Lifetime},
      τ = .fnPtr n C τs τ₀ →
      τ' = .fnPtr n C' τs' τ'₀ →
      ¬ (Value.fnPtr n C τs τ₀).HasDeadBorrow D Γ →
      Fresh n βs (Γ.lifetimes ∪ τ.allLifetimes) →
      Γ' = Γ.addLives βs →
      (hlen : τs.length = τs''.length) →
      (hlen' : τs.length = τs'.length) →
      /- `∀ k. End(…, τ''_k) ∧ τ'_k = close(β⃗, τ''_k)` is split in two premises:
         Lean does not accept the judgement nested inside a conjunction -/
      (∀ k (hk : k < τs.length), StrongEndLifetimes D Δ Γ' (τs[k].openBody (βs.map some)) τs''[k]) →
      (∀ k (hk : k < τs.length), τs'[k] = τs''[k].closeBody βs) →
      StrongEndLifetimes D Δ Γ' (τ₀.openBody (βs.map some)) τ''₀ →
      τ'₀ = τ''₀.closeBody βs →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) →
      C' = LftOptConstraint.closeBody βs
        (endConstraints Γ' (LftVarConstraint.openFree (βs.map some) C)) →
      StrongEndLifetimes D Δ Γ τ τ'
  | symbolic : ∀ {Γ : LftCtx} {τ τ' : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      τ = .symbolic s τ_lit →
      τ' = .symbolic s τ_lit →
      StrongEndLifetimes D Δ Γ τ τ'
  | ifThenElse : ∀ {Γ : LftCtx} {τ τ' τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId},
      τ = .ifThenElse s τ₀ τ₁ →
      τ' = .ifThenElse s τ'₀ τ'₁ →
      StrongEndLifetimes D Δ Γ τ₀ τ'₀ →
      StrongEndLifetimes D Δ Γ τ₁ τ'₁ →
      StrongEndLifetimes D Δ Γ τ τ'

@[typst "jend" [true, true, true, true]]
def Env.EndLifetimes (D : DeclCtx) (Γ : LftCtx)
    (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Γ p.2 p'.2)
    Ω.bindings Ω'.bindings

@[typst "jstrongend" [true, true, true, true, true]]
def Env.StrongEndLifetimes (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' =>
      p.1 = p'.1 ∧ Value.StrongEndLifetimes D Δ Γ p.2 p'.2)
    Ω.bindings Ω'.bindings

/-- `strong_endable(𝒟, Δ, Γ, τ)`: recursive strong endability of a BC type in the
    supplied target context (`doc/BC/17-strong-reorg.typ`).
    The outermost borrow or ADT satisfying `has_dead_borrow` is replaced by a
    bottom when strongly ending, so it must be forgettable in `Γ` — that is
    exactly what makes the regularly ended value a subtype of that bottom.
    Because the replaced value is the outermost one that may use a dead
    lifetime, replacements only happen at positive positions, so no polarity
    is tracked; the only exception would be the promised type `τ_p` of a
    reserved loan, for which `¬ has_dead_borrow(𝒟, Δ, Γ, τ_p)` is required.
    A function pointer is handled like an ADT, except that a replaced one
    imposes no condition (`true`).

    The reference defines `strong_endable` by equations; it is mechanized as an
    inductive predicate, so that its lifetime metavariables range over optional
    *free* lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention). A conditional
    `if P then A else B` gives a constructor with the premise `P` for `A` and
    one with the premise `¬ P` for `B`; the conjunct `Γ ⊢ α? ≤ β?` of the
    reserved borrow and loan equations is repeated in each of their
    constructors. -/
@[rules "Strong endability of a BC type", "StrongEndable",
  typst "pstrongendable" [true, true, true, true] false]
inductive Value.StrongEndable (D : DeclCtx) (Δ : TyVarCtx) : LftCtx → Value → Prop where
  | lit : ∀ {Γ : LftCtx} {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      StrongEndable D Δ Γ v
  | var : ∀ {Γ : LftCtx} {v : Value} {a : String},
      v = .var a →
      StrongEndable D Δ Γ v
  | tuple : ∀ {Γ : LftCtx} {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), StrongEndable D Δ Γ τs[i]) →
      StrongEndable D Δ Γ v
  | adtDead : ∀ {Γ : LftCtx} {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (Value.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ →
      Forgettable D Δ Γ ∅ false (.adt T (αs.map LftVar.ofOpt) τs) →
      StrongEndable D Δ Γ v
  | adt : ∀ {Γ : LftCtx} {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      ¬ (Value.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ →
      (∀ j (hj : j < τs.length), StrongEndable D Δ Γ τs[j]) →
      StrongEndable D Δ Γ v
  | cons : ∀ {Γ : LftCtx} {v : Value} {T : String} {n : Nat} {τs υs : List Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), StrongEndable D Δ Γ υs[k]) →
      StrongEndable D Δ Γ v
  | box : ∀ {Γ : LftCtx} {v τ : Value},
      v = .box τ →
      StrongEndable D Δ Γ τ →
      StrongEndable D Δ Γ v
  | mutBorrowDead : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      (Value.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ →
      Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) →
      StrongEndable D Δ Γ v
  | mutBorrowLive : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      ¬ (Value.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ →
      StrongEndable D Δ Γ τ_p →
      StrongEndable D Δ Γ τ_c →
      StrongEndable D Δ Γ v
  | shrBorrowDead : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      (Value.shrBorrow α τ).HasDeadBorrow D Γ →
      Forgettable D Δ Γ ∅ false (.shrBorrow α τ) →
      StrongEndable D Δ Γ v
  | shrBorrowLive : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      ¬ (Value.shrBorrow α τ).HasDeadBorrow D Γ →
      StrongEndable D Δ Γ τ →
      StrongEndable D Δ Γ v
  | mutLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      StrongEndable D Δ Γ τ →
      StrongEndable D Δ Γ v
  | shrLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      StrongEndable D Δ Γ τ →
      StrongEndable D Δ Γ v
  | bot : ∀ {Γ : LftCtx} {v τ : Value},
      v = .bot τ →
      StrongEndable D Δ Γ v
  | fnPtrDead : ∀ {Γ : LftCtx} {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value},
      v = .fnPtr n C τs τ →
      (Value.fnPtr n C τs τ).HasDeadBorrow D Γ →
      StrongEndable D Δ Γ v
  | fnPtrLive : ∀ {Γ : LftCtx} {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      ¬ (Value.fnPtr n C τs τ).HasDeadBorrow D Γ →
      Fresh n βs (Γ.lifetimes ∪ v.allLifetimes) →
      (∀ k (hk : k < τs.length),
        StrongEndable D Δ (Γ.addLives βs) (τs[k].openBody (βs.map some))) →
      StrongEndable D Δ (Γ.addLives βs) (τ.openBody (βs.map some)) →
      StrongEndable D Δ Γ v
  | resBorrowActivate : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
      {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftLe Γ α β →
      LftDead Γ α →
      StrongEndable D Δ Γ (.mutBorrow β τ_f τ_p) →
      StrongEndable D Δ Γ v
  | resBorrowDead : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftLe Γ α β →
      ¬ LftDead Γ α →
      (Value.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ →
      Forgettable D Δ Γ ∅ false (.resBorrow α τ_p β τ_f) →
      StrongEndable D Δ Γ v
  | resBorrowLive : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftLe Γ α β →
      ¬ LftDead Γ α →
      ¬ (Value.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ →
      StrongEndable D Δ Γ τ_p →
      StrongEndable D Δ Γ τ_f →
      StrongEndable D Δ Γ v
  | resLoanActivate : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      LftLe Γ α β →
      LftDead Γ α →
      Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) →
      StrongEndable D Δ Γ (.mutLoan β τ_f) →
      StrongEndable D Δ Γ v
  | resLoanLive : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      LftLe Γ α β →
      ¬ LftDead Γ α →
      ¬ τ_p.HasDeadBorrow D Γ →
      StrongEndable D Δ Γ τ_p →
      StrongEndable D Δ Γ τ_c →
      StrongEndable D Δ Γ τ_f →
      StrongEndable D Δ Γ v
  | symbolic : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      StrongEndable D Δ Γ v
  | ifThenElse : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      StrongEndable D Δ Γ τ₀ →
      StrongEndable D Δ Γ τ₁ →
      StrongEndable D Δ Γ v

/-- Pointwise strong endability of a BC environment. -/
@[typst "pstrongendableenv" [true, true, true, true] false]
def Env.StrongEndable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) : Prop :=
  Ω.bindings.Forall (fun p => p.2.StrongEndable D Δ Γ)

/-- Killing the seeds does not kill any frozen lifetime. The seeds need not
    themselves be live or downward closed. -/
@[typst "pnooutlivefrozen" [true, true] false]
def NoOutliveFrozen (Γ : LftCtx) (Alpha : Finset Lifetime) : Prop :=
  ∀ α, α ∈ Γ.frozen → LftLive (Γ.killSet Alpha) α


/-- Pointwise recursive endability of a BC environment. -/
@[typst "pendable" [true, true, true, true] false]
def Endable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.Endable D Δ Γ

/-- Environment subtyping, lifted pointwise at `Α = ∅`.

    `List.Forall₂` on `Env.bindings` is exactly the reference's element-by-element
    recursion: BC environments are plain binding lists, so equal length plus a
    pointwise relation is the same statement. BC subtyping carries no loan set, so
    there is nothing to accumulate — unlike the LLBCα counterpart.

    See `doc/BC/06-subtyping.typ` (§ Environment subtyping). -/
@[typst "jsubenv" [true, true, true, true, true]]
def EnvSubtype (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Subtype D Δ Γ ∅ p.2 p'.2)
    Ω.bindings Ω'.bindings

/-- `Γ ⊢ valid(Ω)` — every binding type has only valid lifetime occurrences. -/
@[typst "jallvalid" [true, true]]
def Env.AllValidLifetimes (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, Value.AllValidLifetimes Γ p.2

/-- `α` is fresh for `Γ`: neither live nor frozen, and absent from every
    constraint (the side condition on the fresh `γ` in `doc/Proofs/llbca.typ`,
    § Function pointers). -/
@[typst "pfresh"]
def LftCtx.fresh (Γ : LftCtx) (α : Lifetime) : Prop :=
  α ∉ Γ.live ∧ α ∉ Γ.frozen ∧
  ∀ c ∈ Γ.constraints,
    c.shorter ≠ α ∧ c.longer ≠ α

@[typst "laddlive" [true, true] false]
def LftCtx.addLive (Γ : LftCtx) (α : Lifetime) : LftCtx :=
  { Γ with
    live := insert α Γ.live
    frozenLive := by grind
    liveValid := by grind }

@[typst "laddconstraint" [true, true, false, false] false]
def LftCtx.addConstraint (Γ : LftCtx) (c : LftConstraint)
    (hshorter : c.shorter ∈ Γ.live := by grind)
    (hlonger : c.longer ∈ Γ.live := by grind) : LftCtx :=
  { Γ with
    constraints := insert c Γ.constraints
    liveValid := by grind }

@[typst "lremoveconstraint" [true, true] false]
def LftCtx.removeConstraint (Γ : LftCtx) (c : LftConstraint) : LftCtx :=
  { Γ with
    constraints := Γ.constraints \ {c}
    liveValid := by grind }

/-! ### Folding

See `doc/BC/12-reorganization.typ` (*Folding*, *Borrow-free paths*). -/

/-- `𝒟, Δ, Γ ⊢ τ ↝^fold_γ⃗ τ'`: fold the constructor application `τ` into the ADT
    `τ'`, binding its existential lifetimes to `γ⃗`. -/
@[rules "Folding a constructor application", "Fold",
  typst "jfold" [true, true, true, true, true, true]]
inductive Fold (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (γs : List Lifetime)
    (v₀ v₁ : Value) : Prop where
  | cons : ∀ {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .cons T n τs υs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      n < T_d.constructors.length →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      γs.length = (T_d.ctorExists n).length →
      γs.Nodup →
      T_d.fieldTypes n αs' τs' (γs.map some) = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), Subtype D Δ Γ ∅ υs[k] τf[k]) →
      Fold D Δ Γ γs v₀ v₁

/-- `fold_path(τ, Π)`: `Π` goes through boxes and fields only (no borrow, no loan).

    The reference defines `fold_path` by equations (`false` otherwise); it is
    mechanized as an inductive judgement with one constructor per equation whose
    right-hand side is not `false`. -/
@[rules "Borrow-free paths", "FoldPath", typst "pfoldpath" [true, true] false]
inductive FoldPath : Value → PathElems → Prop where
  | empty : ∀ {τ : Value} {projs : PathElems},
      projs = [] →
      FoldPath τ projs
  | box : ∀ {v τ : Value} {projs Pi : PathElems},
      v = .box τ →
      projs = .deref :: Pi →
      FoldPath τ Pi →
      FoldPath v projs
  | fieldTuple : ∀ {v τ_i : Value} {τs : List Value} {i : Nat} {projs Pi : PathElems},
      v = .tuple τs →
      τs[i]? = some τ_i →
      projs = .field i :: Pi →
      FoldPath τ_i Pi →
      FoldPath v projs
  | fieldCons : ∀ {v υ_f : Value} {T : String} {n : Nat} {τs υs : List Value} {f : Nat}
      {projs Pi : PathElems},
      v = .cons T n τs υs →
      υs[f]? = some υ_f →
      projs = .field f :: Pi →
      FoldPath υ_f Pi →
      FoldPath v projs

/-- The reorganization judgement without reflexivity and transivity - see `Reorg` below for the full judgement -/
@[rules "BC reorganization rules (without reflexivity and transitivity)", "Reorg",
  typst "jreorg" [true, true, true, true, true, true]]
inductive DirectReorg (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop where
  | endLifetimes : ∀ {Alpha : Finset Lifetime},
      NoOutliveFrozen Γ Alpha →
      Endable D Δ (Γ.killSet Alpha) Ω →
      Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω' →
      Γ' = Γ.killSet Alpha →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | equiv :
      LftCtx.Le Γ Γ' →
      LftCtx.Le Γ' Γ →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | freshLifetime : ∀ {α : Lifetime},
      (hfresh : Γ.fresh α) →
      Γ' = Γ.addLive α →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | addConstraint : ∀ {α β : Lifetime},
      (hα : LftLive Γ α) →
      (hβ : LftLive Γ β) →
      Γ' = Γ.addConstraint ⟨α, β⟩ →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | collapseLifetimes : ∀ {σ : Lifetime → Lifetime} {α β : Lifetime},
      (hmap : σ α = β) →
      (heq : LftEq Γ (some α) (some β)) →
      α ∉ Γ.frozen →
      (hfixed : ∀ α' ≠ α, σ α' = α') →
      Γ' = LftCtx.substLifetimes σ Γ →
      Ω' = Env.substLifetimes σ Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | substLifetimes : ∀ {σ : Lifetime → Lifetime},
      (hinj : Function.Injective σ) →
      (hfixed : ∀ α ∈ Γ.frozen, σ α = α) →
      LftCtx.substLifetimes σ Γ = Γ' →
      Env.substLifetimes σ Ω = Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | subtype :
      Γ' = Γ →
      EnvSubtype D Δ Γ Ω Ω' →
      Env.AllValidLifetimes Γ Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-Fold: fold the constructor application at a place reached with `mut`,
      hiding the lifetimes `γ⃗`. -/
  | fold : ∀ {p : Place} {π : Path} {τ τ' : Value} {γs : List Lifetime},
      EnvAccess Γ Ω p .mut τ π →
      Fold D Δ Γ γs τ τ' →
      γs.toFinset ⊆ Γ.live →
      γs.toFinset ∩ Γ.frozen = ∅ →
      (∀ c ∈ Γ.constraints, c.shorter ≠ c.longer →
        c.shorter ∉ γs.toFinset ∧ c.longer ∉ γs.toFinset) →
      (γs ≠ [] → Endable D Δ Γ Ω) →
      EnvWrite Ω π τ' Ω' →
      Γ' = Γ.killSet γs.toFinset →
      Env.AllValidLifetimes Γ' Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-Unfold: unfold a structure at a place reached with `mut`, revealing its
      existential lifetimes as fresh lifetimes `γ⃗`. -/
  | unfold : ∀ {p : Place} {π : Path} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value} {T_d : TypeDecl} {γs : List Lifetime},
      EnvAccess Γ Ω p .mut (.adt T (αs.map LftVar.ofOpt) τs) π →
      D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 →
      Fresh (T_d.ctorExists 0).length γs Γ.lifetimes →
      Γ' = Γ.extend γs [] →
      EnvWrite Ω π (.cons T 0 τs (T_d.fieldTypes 0 αs τs (γs.map some))) Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-Forget-MutableBorrow: forget a live mutable borrow, whose kill-step may
      fold `n` constructor applications of its current, along borrow-free paths
      `Π_k`, hiding the lifetimes `H`. The lists `τs` (`τ_0, …, τ_n`), `υs` and
      `υs'` and the lengths `n + 1`, `n` and `n` are Lean-only artefacts for the
      indexed families of the reference. -/
  | forgetMutBorrow : ∀ {p : Place} {π : Path} {β : Lifetime} {τ_p τ_c : Value} {n : Nat}
      {Pis : List PathElems} {γss : List (List Lifetime)} {τs υs υs' : List Value}
      {H : Finset Lifetime},
      EnvAccess Γ Ω p .mut (.mutBorrow (some β) τ_p τ_c) π →
      (hlenPi : Pis.length = γss.length) →
      (hlenγ : γss.length = n) →
      (hlenτ : τs.length = n + 1) →
      (hlenυ : υs.length = n) →
      (hlenυ' : υs'.length = n) →
      τs[0] = τ_c →
      H = γss.flatten.toFinset →
      (∀ k (hk : k < n),
        FoldPath τs[k] Pis[k] ∧
        Read τs[k] Pis[k] υs[k] ∧
        Fold D Δ (Γ.kill (some β)) γss[k] υs[k] υs'[k] ∧
        Write τs[k] Pis[k] υs'[k] τs[k + 1]) →
      γss.flatten.Nodup →
      H ⊆ Γ.live →
      H ∩ Γ.frozen = ∅ →
      β ∉ H →
      (∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H) →
      H ∩ (τs[n].lifetimes ∪ τ_p.lifetimes) = ∅ →
      (H ≠ ∅ → Endable D Δ Γ Ω) →
      Subtype D Δ (Γ.kill (some β)) ∅ τs[n] τ_p →
      Forgettable D Δ (Γ.extendConstraints (H.image (fun γ => (⟨β, γ⟩ : LftConstraint))))
        ∅ true τ_c →
      EnvWrite Ω π (.bot (.mutBorrow (some β) τ_p τ_c)) Ω' →
      Γ' = Γ.killSet H →
      Env.AllValidLifetimes Γ' Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | freshSymbolic : ∀ {s : SymbolId} {p : Place} {π : Path} {τ_lit : Literal.Ty},
      s ∉ Ω.symbols →
      EnvAccess Γ Ω p .mut (.lit τ_lit) π →
      EnvWrite Ω π (.symbolic s τ_lit) Ω' →
      Γ' = Γ →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | addIfThenElseTrue : ∀ {s : SymbolId} {p p' : Place} {π π' : Path} {τ τ' : Value},
      EnvAccess Γ Ω p .immut (.symbolic s (.val (.bool true))) π →
      EnvAccess Γ Ω p' .mut τ π' →
      Compat D τ τ' →
      τ'.AllValidLifetimes Γ →
      τ'.WellFormed D Δ →
      EnvWrite Ω π' (.ifThenElse s τ τ') Ω' →
      Γ' = Γ →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | addIfThenElseFalse : ∀ {s : SymbolId} {p p' : Place} {π π' : Path} {τ τ' : Value},
      EnvAccess Γ Ω p .immut (.symbolic s (.val (.bool false))) π →
      EnvAccess Γ Ω p' .mut τ π' →
      Compat D τ τ' →
      τ'.AllValidLifetimes Γ →
      τ'.WellFormed D Δ →
      EnvWrite Ω π' (.ifThenElse s τ' τ) Ω' →
      Γ' = Γ →
      DirectReorg D Δ Γ Ω Γ' Ω'

/-- The full reorganization judgement `𝒟, Δ ⊢ (Γ, Ω) ⟹ (Γ', Ω')`.

    The reference states `Reorg-Refl` and `Reorg-Trans` as rules of the
    judgement itself. Here the judgement is instead the reflexive-transitive
    closure of the *direct* rules above, so those two have no constructor
    of their own and do not appear in the generated document. The two
    presentations are equivalent. -/
@[typst "jreorg" [true, true, true, true, true, true]]
def Reorg (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop :=
  Relation.ReflTransGen
    (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2)
    (Γ, Ω) (Γ', Ω')

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Value.EndLifetimes.lit
attribute [docRule "Var"] Value.EndLifetimes.var
attribute [docRule "Tuple"] Value.EndLifetimes.tuple
attribute [docRule "Box"] Value.EndLifetimes.box
attribute [docRule "MutBorrow-Dead"] Value.EndLifetimes.mutBorrowDead
attribute [docRule "MutBorrow-Live"] Value.EndLifetimes.mutBorrowLive
attribute [docRule "SharedBorrow-Dead"] Value.EndLifetimes.shrBorrowDead
attribute [docRule "SharedBorrow-Live"] Value.EndLifetimes.shrBorrowLive
attribute [docRule "MutLoan-Dead"] Value.EndLifetimes.mutLoanDead
attribute [docRule "MutLoan-Live"] Value.EndLifetimes.mutLoanLive
attribute [docRule "SharedLoan-Dead"] Value.EndLifetimes.shrLoanDead
attribute [docRule "SharedLoan-Live"] Value.EndLifetimes.shrLoanLive
attribute [docRule "ReservedBorrow"] Value.EndLifetimes.resBorrow
attribute [docRule "ReservedLoan"] Value.EndLifetimes.resLoan
attribute [docRule "Bottom"] Value.EndLifetimes.bot
attribute [docRule "FnPtr"] Value.EndLifetimes.fnPtr
attribute [docRule "Adt"] Value.EndLifetimes.adt
attribute [docRule "Cons"] Value.EndLifetimes.cons
attribute [docRule "Symbolic"] Value.EndLifetimes.symbolic
attribute [docRule "IfThenElse"] Value.EndLifetimes.ifThenElse
attribute [docRule "Literal"] Value.StrongEndLifetimes.lit
attribute [docRule "Var"] Value.StrongEndLifetimes.var
attribute [docRule "Tuple"] Value.StrongEndLifetimes.tuple
attribute [docRule "Box"] Value.StrongEndLifetimes.box
attribute [docRule "MutBorrow-Dead"] Value.StrongEndLifetimes.mutBorrowDead
attribute [docRule "MutBorrow-Live"] Value.StrongEndLifetimes.mutBorrowLive
attribute [docRule "SharedBorrow-Dead"] Value.StrongEndLifetimes.shrBorrowDead
attribute [docRule "SharedBorrow-Live"] Value.StrongEndLifetimes.shrBorrowLive
attribute [docRule "MutLoan-Dead"] Value.StrongEndLifetimes.mutLoanDead
attribute [docRule "MutLoan-Live"] Value.StrongEndLifetimes.mutLoanLive
attribute [docRule "SharedLoan-Dead"] Value.StrongEndLifetimes.shrLoanDead
attribute [docRule "SharedLoan-Live"] Value.StrongEndLifetimes.shrLoanLive
attribute [docRule "ReservedBorrow-Activate"] Value.StrongEndLifetimes.resBorrowActivate
attribute [docRule "ReservedBorrow-Dead"] Value.StrongEndLifetimes.resBorrowDead
attribute [docRule "ReservedBorrow-Live"] Value.StrongEndLifetimes.resBorrowLive
attribute [docRule "ReservedLoan-Activate"] Value.StrongEndLifetimes.resLoanActivate
attribute [docRule "ReservedLoan-Live"] Value.StrongEndLifetimes.resLoanLive
attribute [docRule "Bottom"] Value.StrongEndLifetimes.bot
attribute [docRule "FnPtr-Dead"] Value.StrongEndLifetimes.fnPtrDead
attribute [docRule "FnPtr-Live"] Value.StrongEndLifetimes.fnPtrLive
attribute [docRule "Adt-Dead"] Value.StrongEndLifetimes.adtDead
attribute [docRule "Adt"] Value.StrongEndLifetimes.adt
attribute [docRule "Cons"] Value.StrongEndLifetimes.cons
attribute [docRule "Symbolic"] Value.StrongEndLifetimes.symbolic
attribute [docRule "IfThenElse"] Value.StrongEndLifetimes.ifThenElse
attribute [docRule "Literal"] Value.noLifetimeFor.lit
attribute [docRule "Var"] Value.noLifetimeFor.var
attribute [docRule "Tuple"] Value.noLifetimeFor.tuple
attribute [docRule "Box"] Value.noLifetimeFor.box
attribute [docRule "MutBorrow"] Value.noLifetimeFor.mutBorrow
attribute [docRule "SharedBorrow"] Value.noLifetimeFor.shrBorrow
attribute [docRule "ReservedBorrow"] Value.noLifetimeFor.resBorrow
attribute [docRule "MutLoan"] Value.noLifetimeFor.mutLoan
attribute [docRule "SharedLoan"] Value.noLifetimeFor.shrLoan
attribute [docRule "ReservedLoan"] Value.noLifetimeFor.resLoan
attribute [docRule "Adt"] Value.noLifetimeFor.adt
attribute [docRule "Cons"] Value.noLifetimeFor.cons
attribute [docRule "Bottom"] Value.noLifetimeFor.bot
attribute [docRule "Symbolic"] Value.noLifetimeFor.symbolic
attribute [docRule "IfThenElse"] Value.noLifetimeFor.ifThenElse
attribute [docRule "FnPtr"] Value.noLifetimeFor.fnPtr
attribute [docRule "Tuple"] Value.HasDeadBorrow.tuple
attribute [docRule "Adt-Lifetime"] Value.HasDeadBorrow.adtLifetime
attribute [docRule "Adt-Arg"] Value.HasDeadBorrow.adtArg
attribute [docRule "Adt-Call"] Value.HasDeadBorrow.adtCall
attribute [docRule "Cons"] Value.HasDeadBorrow.cons
attribute [docRule "Box"] Value.HasDeadBorrow.box
attribute [docRule "MutBorrow-Dead"] Value.HasDeadBorrow.mutBorrowDead
attribute [docRule "MutBorrow-Promised"] Value.HasDeadBorrow.mutBorrowPromised
attribute [docRule "MutBorrow-Current"] Value.HasDeadBorrow.mutBorrowCurrent
attribute [docRule "SharedBorrow-Dead"] Value.HasDeadBorrow.shrBorrowDead
attribute [docRule "SharedBorrow"] Value.HasDeadBorrow.shrBorrow
attribute [docRule "MutLoan"] Value.HasDeadBorrow.mutLoan
attribute [docRule "SharedLoan"] Value.HasDeadBorrow.shrLoan
attribute [docRule "FnPtr"] Value.HasDeadBorrow.fnPtr
attribute [docRule "ReservedBorrow-Dead"] Value.HasDeadBorrow.resBorrowDead
attribute [docRule "ReservedBorrow-Promised"] Value.HasDeadBorrow.resBorrowPromised
attribute [docRule "ReservedBorrow-Future"] Value.HasDeadBorrow.resBorrowFuture
attribute [docRule "ReservedLoan-Dead"] Value.HasDeadBorrow.resLoanDead
attribute [docRule "ReservedLoan-Promised"] Value.HasDeadBorrow.resLoanPromised
attribute [docRule "ReservedLoan-Current"] Value.HasDeadBorrow.resLoanCurrent
attribute [docRule "ReservedLoan-Future"] Value.HasDeadBorrow.resLoanFuture
attribute [docRule "IfThenElse-Left"] Value.HasDeadBorrow.ifThenElseLeft
attribute [docRule "IfThenElse-Right"] Value.HasDeadBorrow.ifThenElseRight
attribute [docRule "Literal"] Value.StrongEndable.lit
attribute [docRule "Var"] Value.StrongEndable.var
attribute [docRule "Tuple"] Value.StrongEndable.tuple
attribute [docRule "Adt-Dead"] Value.StrongEndable.adtDead
attribute [docRule "Adt"] Value.StrongEndable.adt
attribute [docRule "Cons"] Value.StrongEndable.cons
attribute [docRule "Box"] Value.StrongEndable.box
attribute [docRule "MutBorrow-Dead"] Value.StrongEndable.mutBorrowDead
attribute [docRule "MutBorrow-Live"] Value.StrongEndable.mutBorrowLive
attribute [docRule "SharedBorrow-Dead"] Value.StrongEndable.shrBorrowDead
attribute [docRule "SharedBorrow-Live"] Value.StrongEndable.shrBorrowLive
attribute [docRule "MutLoan"] Value.StrongEndable.mutLoan
attribute [docRule "SharedLoan"] Value.StrongEndable.shrLoan
attribute [docRule "Bottom"] Value.StrongEndable.bot
attribute [docRule "FnPtr-Dead"] Value.StrongEndable.fnPtrDead
attribute [docRule "FnPtr-Live"] Value.StrongEndable.fnPtrLive
attribute [docRule "ReservedBorrow-Activate"] Value.StrongEndable.resBorrowActivate
attribute [docRule "ReservedBorrow-Dead"] Value.StrongEndable.resBorrowDead
attribute [docRule "ReservedBorrow-Live"] Value.StrongEndable.resBorrowLive
attribute [docRule "ReservedLoan-Activate"] Value.StrongEndable.resLoanActivate
attribute [docRule "ReservedLoan-Live"] Value.StrongEndable.resLoanLive
attribute [docRule "Symbolic"] Value.StrongEndable.symbolic
attribute [docRule "IfThenElse"] Value.StrongEndable.ifThenElse
attribute [docRule "EndLifetimes"] DirectReorg.endLifetimes
attribute [docKeepEqualities] DirectReorg.endLifetimes
attribute [docRule "Equiv"] DirectReorg.equiv
attribute [docRule "FreshLifetime"] DirectReorg.freshLifetime
attribute [docRule "AddConstraint"] DirectReorg.addConstraint
attribute [docRule "CollapseLifetimes"] DirectReorg.collapseLifetimes
attribute [docRule "SubstLifetimes"] DirectReorg.substLifetimes
attribute [docRule "Subtype"] DirectReorg.subtype
attribute [docRule "Fold"] DirectReorg.fold
attribute [docRule "Unfold"] DirectReorg.unfold
attribute [docRule "Forget-MutableBorrow"] DirectReorg.forgetMutBorrow
attribute [docRule "FreshSymbolic"] DirectReorg.freshSymbolic
attribute [docRule "Cons"] Fold.cons
attribute [docRule "Empty"] FoldPath.empty
attribute [docRule "Box"] FoldPath.box
attribute [docRule "FieldTuple"] FoldPath.fieldTuple
attribute [docRule "FieldCons"] FoldPath.fieldCons
attribute [docRule "AddIfThenElse-True"] DirectReorg.addIfThenElseTrue
attribute [docRule "AddIfThenElse-False"] DirectReorg.addIfThenElseFalse

end BorrowCheck.BC

end
