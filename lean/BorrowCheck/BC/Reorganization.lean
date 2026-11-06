/-
  BorrowCheck.BC.Reorganization — Lifetime ending, endability and reorganization

  See `doc/BC/12-reorganization.typ`.
-/
module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.EvalPlace
public import BorrowCheck.BC.WellFormed
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- Killing the seeds does not kill any frozen lifetime. The seeds need not
    themselves be live or downward closed. -/
@[typst "pnooutlivefrozen" [true, true] false]
def NoOutliveFrozen (Γ : LftCtx) (Alpha : Finset Lifetime) : Prop :=
  ∀ α, α ∈ Γ.frozen → LftLive (Γ.killSet Alpha) α

open Classical in
/-- `end_Γ(α?) ::= if Γ ⊢ dead(α?) then ∅ else α?`
    (`doc/BC/12-reorganization.typ`, *Definition (end on lifetimes and
    constraints)*). -/
@[typst "pendc" [true, true] false]
noncomputable def LftCtx.endLft (Γ : LftCtx) (α : Option Lifetime) : Option Lifetime :=
  if LftDead Γ α then none else α

/-- `end_Γ(C) ::= {end_Γ(α?) ≤ end_Γ(β?) | (α? ≤ β?) ∈ C}`: replace the dead
    lifetimes of the constraints `C` by `∅`. The resulting trivial constraints
    `∅ ≤ β?` are kept, so that ending lifetimes does not otherwise modify the
    types (`doc/BC/12-reorganization.typ`, *Definition (end on lifetimes and
    constraints)*). -/
@[typst "pendc" [true, true] false]
noncomputable def endConstraints (Γ : LftCtx) (C : List LftOptConstraint) :
    List LftOptConstraint :=
  C.map (fun c => (⟨Γ.endLft c.shorter, Γ.endLft c.longer⟩ : LftOptConstraint))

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
  /-- End-Bottom: a bottom's annotation is only used as layout information, so
      ending may replace it by any compatible type. -/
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
      Fresh n βs (Γ.lifetimes ∪ τ.lifetimes) →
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

@[typst "jend" [true, true, true, true]]
def Env.EndLifetimes (D : DeclCtx) (Γ : LftCtx)
    (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Γ p.2 p'.2)
    Ω.bindings Ω'.bindings

/-- `adt_lft_pending(Γ, α?⃗)`: at least one direct lifetime argument of an ADT
    is dead in `Γ`, including the empty lifetime. Regular endability then
    requires whole-ADT forgettability; otherwise it checks endability of the
    forget-selected type arguments.

    The bound `i < α?⃗.length` is load-bearing: an out-of-range lookup defaults
    to `∅`, so an unbounded existential would be satisfied by every ADT. The
    arguments are optional free lifetimes (`doc/BC/01-grammar.typ`,
    ⚠ Convention). -/
@[typst "padtlftpending" [true, true] false]
def AdtLftPending (Γ : LftCtx)
    (αs : List (Option Lifetime)) : Prop :=
  ∃ i, ∃ _ : i < αs.length, LftDead Γ αs[i]

noncomputable instance (Γ : LftCtx) (αs : List (Option Lifetime)) :
    Decidable (AdtLftPending Γ αs) := Classical.propDecidable _

/-- `endable(𝒟, Δ, Γ, τ)`: recursive endability of a BC type in the supplied
    target context (`doc/BC/12-reorganization.typ`, *Definition (endable)*).
    To end a seed set `Alpha`, callers supply `Γ.killSet Alpha`.
    Mutable-borrow current types are always traversed; their give-back
    obligations are checked when the borrow is dead. An ADT with a dead direct
    lifetime argument must be forgettable outside an indirection; otherwise
    its forget-selected type arguments must be endable.

    The reference defines `endable` by equations; it is mechanized as an
    inductive predicate with one constructor per equation, the conditional of
    the ADT equation giving two constructors (`¬ adt_lft_pending(Γ, α?⃗)` for
    its `else` branch), so that its lifetime metavariables range over optional
    *free* lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention). -/
@[rules "Endable types", "Endable", typst "pendable" [true, true, true, true] false]
inductive Value.Endable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Value → Prop where
  | lit : ∀ {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      Endable D Δ Γ v
  | var : ∀ {v : Value} {a : String},
      v = .var a →
      Endable D Δ Γ v
  | tuple : ∀ {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), Endable D Δ Γ τs[i]) →
      Endable D Δ Γ v
  /-- The recursion into `τ_c` is *unconditional*: skipping it for a borrow
      that is being ended would let an obligation nested inside the current type
      escape the check, which is what breaks preservation of forgettability and
      subtyping under lifetime ending. -/
  | mutBorrow : ∀ {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      (LftDead Γ α → Subtype D Δ Γ ∅ τ_c τ_p) →
      Endable D Δ Γ τ_c →
      Endable D Δ Γ v
  | shrBorrow : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      Endable D Δ Γ v
  | mutLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      Endable D Δ Γ τ →
      Endable D Δ Γ v
  | shrLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      Endable D Δ Γ τ →
      Endable D Δ Γ v
  | resBorrow : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      Endable D Δ Γ τ_p →
      (LftDead Γ β → Subtype D Δ Γ ∅ τ_p τ_f) →
      Endable D Δ Γ v
  | resLoan : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      Endable D Δ Γ τ_c →
      Endable D Δ Γ τ_f →
      (LftDead Γ α → Subtype D Δ Γ ∅
        (.mutBorrow α τ_p τ_c) (.bot (.mutBorrow α τ_p τ_c))) →
      Endable D Δ Γ v
  | box : ∀ {v τ : Value},
      v = .box τ →
      Endable D Δ Γ τ →
      Endable D Δ Γ v
  | bot : ∀ {v τ : Value},
      v = .bot τ →
      Endable D Δ Γ v
  | fnPtr : ∀ {v : Value} {n : Nat} {C : List LftVarConstraint} {τs : List Value}
      {τ : Value},
      v = .fnPtr n C τs τ →
      Endable D Δ Γ v
  /-- The `then` branch of the ADT equation: an ADT with a dead lifetime
      argument must be forgettable outside an indirection. -/
  | adtPending : ∀ {v : Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      AdtLftPending Γ αs →
      Forgettable D Δ Γ ∅ false (.adt T (αs.map LftVar.ofOpt) τs) →
      Endable D Δ Γ v
  /-- The `else` branch of the ADT equation: the forget-selected type arguments
      must be endable. -/
  | adt : ∀ {v : Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      ¬ AdtLftPending Γ αs →
      (∀ j (hj : j < τs.length), T_d.forgetClause j = true → Endable D Δ Γ τs[j]) →
      Endable D Δ Γ v
  | cons : ∀ {v : Value} {T : String} {n : Nat} {τs υs : List Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), Endable D Δ Γ υs[k]) →
      Endable D Δ Γ v
  | symbolic : ∀ {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      Endable D Δ Γ v
  | ifThenElse : ∀ {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      Endable D Δ Γ τ₀ →
      Endable D Δ Γ τ₁ →
      Endable D Δ Γ v

abbrev Values.Endable
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (τs : List Value) : Prop :=
  ∀ τ ∈ τs, τ.Endable D Δ Γ

/-- Pointwise recursive endability of a BC environment. -/
@[typst "pendable" [true, true, true, true] false]
def Endable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.Endable D Δ Γ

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
attribute [docRule "Literal"] Value.Endable.lit
attribute [docRule "Var"] Value.Endable.var
attribute [docRule "Tuple"] Value.Endable.tuple
attribute [docRule "MutBorrow"] Value.Endable.mutBorrow
attribute [docRule "SharedBorrow"] Value.Endable.shrBorrow
attribute [docRule "MutLoan"] Value.Endable.mutLoan
attribute [docRule "SharedLoan"] Value.Endable.shrLoan
attribute [docRule "ReservedBorrow"] Value.Endable.resBorrow
attribute [docRule "ReservedLoan"] Value.Endable.resLoan
attribute [docRule "Box"] Value.Endable.box
attribute [docRule "Bottom"] Value.Endable.bot
attribute [docRule "FnPtr"] Value.Endable.fnPtr
attribute [docRule "Adt-Pending"] Value.Endable.adtPending
attribute [docRule "Adt"] Value.Endable.adt
attribute [docRule "Cons"] Value.Endable.cons
attribute [docRule "Symbolic"] Value.Endable.symbolic
attribute [docRule "IfThenElse"] Value.Endable.ifThenElse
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
attribute [docRule "EndLifetimes"] DirectReorg.endLifetimes
attribute [docKeepEqualities] DirectReorg.endLifetimes
attribute [docRule "Equiv"] DirectReorg.equiv
attribute [docRule "FreshLifetime"] DirectReorg.freshLifetime
attribute [docRule "AddConstraint"] DirectReorg.addConstraint
attribute [docRule "CollapseLifetimes"] DirectReorg.collapseLifetimes
attribute [docRule "SubstLifetimes"] DirectReorg.substLifetimes
attribute [docRule "Subtype"] DirectReorg.subtype
attribute [docRule "FreshSymbolic"] DirectReorg.freshSymbolic
attribute [docRule "AddIfThenElse-True"] DirectReorg.addIfThenElseTrue
attribute [docRule "AddIfThenElse-False"] DirectReorg.addIfThenElseFalse

end BorrowCheck.BC

end
