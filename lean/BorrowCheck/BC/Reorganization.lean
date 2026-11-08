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

/-- `no_outlive_frozen(Γ, Α)`: no lifetime of `Α` outlives a frozen lifetime of
    `Γ`, that is, killing `Α` leaves every frozen lifetime live (we are not
    allowed to end frozen lifetimes). The lifetimes of `Α` need not themselves be
    live (`doc/BC/12-reorganization.typ`, *Definition (no_outlive_frozen)*). -/
@[typst "pnooutlivefrozen" [true, true] false]
def NoOutliveFrozen (Γ : LftCtx) (Α : Finset Lifetime) : Prop :=
  ∀ α, LftFrozen Γ α → LftLive (Γ.killSet Α) α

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

/-- `𝒟, Γ ⊢ τ ≃ τ'`: replace the dead lifetimes of `τ` by `∅`
    (`doc/BC/12-reorganization.typ`, *Definition (end judgement)*). -/
@[rules "BC lifetime-ending rules", "End", typst "jend" [true, true, true, true]]
inductive Value.EndLifetimes (D : DeclCtx) :
    LftCtx →
    Value → Value → Prop where
  /-- End-Literal -/
  | lit : ∀ {Γ : LftCtx} {v v' : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      v' = .lit τ_lit →
      EndLifetimes D Γ v v'
  /-- End-Var -/
  | var : ∀ {Γ : LftCtx} {v v' : Value} {a : String},
      v = .var a →
      v' = .var a →
      EndLifetimes D Γ v v'
  /-- End-Box -/
  | box : ∀ {Γ : LftCtx} {v v' τ τ' : Value},
      v = .box τ →
      v' = .box τ' →
      EndLifetimes D Γ τ τ' →
      EndLifetimes D Γ v v'
  /-- End-MutBorrow-Dead -/
  | mutBorrowDead : ∀ {Γ : LftCtx} {v v' : Value} {α : Option Lifetime}
      {τ_p τ_c τ'_p τ'_c : Value},
      v = .mutBorrow α τ_p τ_c →
      v' = .mutBorrow none τ'_p τ'_c →
      LftDead Γ α →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_c τ'_c →
      EndLifetimes D Γ v v'
  /-- End-MutBorrow-Live -/
  | mutBorrowLive : ∀ {Γ : LftCtx} {v v' : Value} {α : Option Lifetime}
      {τ_p τ_c τ'_p τ'_c : Value},
      v = .mutBorrow α τ_p τ_c →
      v' = .mutBorrow α τ'_p τ'_c →
      LftLiveNonempty Γ α →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_c τ'_c →
      EndLifetimes D Γ v v'
  /-- End-SharedBorrow-Dead -/
  | shrBorrowDead : ∀ {Γ : LftCtx} {v v' : Value} {α : Option Lifetime}
      {τ τ' : Value},
      v = .shrBorrow α τ →
      v' = .shrBorrow none τ' →
      LftDead Γ α →
      EndLifetimes D Γ τ τ' →
      EndLifetimes D Γ v v'
  /-- End-SharedBorrow-Live -/
  | shrBorrowLive : ∀ {Γ : LftCtx} {v v' : Value} {α : Option Lifetime}
      {τ τ' : Value},
      v = .shrBorrow α τ →
      v' = .shrBorrow α τ' →
      LftLiveNonempty Γ α →
      EndLifetimes D Γ τ τ' →
      EndLifetimes D Γ v v'
  /-- End-ReservedBorrow -/
  | resBorrow : ∀ {Γ : LftCtx} {v v' τ_p τ'_p τ_f τ'_f : Value}
      {α α' β β' : Option Lifetime},
      v = .resBorrow α τ_p β τ_f →
      v' = .resBorrow α' τ'_p β' τ'_f →
      α' = Γ.endLft α →
      β' = Γ.endLft β →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_f τ'_f →
      EndLifetimes D Γ v v'
  /-- End-MutLoan-Dead -/
  | mutLoanDead : ∀ {Γ : LftCtx} {v v' : Value} {α : Option Lifetime}
      {τ τ' : Value},
      v = .mutLoan α τ →
      v' = .mutLoan none τ' →
      LftDead Γ α →
      EndLifetimes D Γ τ τ' →
      EndLifetimes D Γ v v'
  /-- End-MutLoan-Live -/
  | mutLoanLive : ∀ {Γ : LftCtx} {v v' : Value} {α : Option Lifetime}
      {τ τ' : Value},
      v = .mutLoan α τ →
      v' = .mutLoan α τ' →
      LftLiveNonempty Γ α →
      EndLifetimes D Γ τ τ' →
      EndLifetimes D Γ v v'
  /-- End-SharedLoan-Dead -/
  | shrLoanDead : ∀ {Γ : LftCtx} {v v' : Value} {α : Option Lifetime}
      {τ τ' : Value},
      v = .shrLoan α τ →
      v' = .shrLoan none τ' →
      LftDead Γ α →
      EndLifetimes D Γ τ τ' →
      EndLifetimes D Γ v v'
  /-- End-SharedLoan-Live -/
  | shrLoanLive : ∀ {Γ : LftCtx} {v v' : Value} {α : Option Lifetime}
      {τ τ' : Value},
      v = .shrLoan α τ →
      v' = .shrLoan α τ' →
      LftLiveNonempty Γ α →
      EndLifetimes D Γ τ τ' →
      EndLifetimes D Γ v v'
  /-- End-ReservedLoan -/
  | resLoan : ∀ {Γ : LftCtx} {v v' τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
      {α α' β β' : Option Lifetime},
      v = .resLoan α τ_p τ_c β τ_f →
      v' = .resLoan α' τ'_p τ'_c β' τ'_f →
      α' = Γ.endLft α →
      β' = Γ.endLft β →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_c τ'_c →
      EndLifetimes D Γ τ_f τ'_f →
      EndLifetimes D Γ v v'
  /-- End-Bottom: a bottom's annotation is only used as layout information, so
      ending may replace it by any compatible type. -/
  | bot : ∀ {Γ : LftCtx} {v v' τ τ' : Value},
      v = .bot τ →
      v' = .bot τ' →
      Compat D τ τ' →
      EndLifetimes D Γ v v'
  /-- End-FnPtr: the binder is opened with fresh lifetimes, made live, and closed
      back; the constraints are ended with `endConstraints`. `end_Γ'(C)` is only
      defined on constraints between optional free lifetimes
      (`doc/BC/01-grammar.typ`, ⚠ Convention): `open(βs, C)` is the coercion
      (`LftOptConstraint.toVar`) of such constraints `C_o`, which the rule ends
      instead (coercion artefact `open(βs, C) = ↑C_o`); the rule does not apply
      when `open` leaves a bound lifetime. -/
  | fnPtr : ∀ {Γ : LftCtx} {Γ' : LftCtx} {v v' τ τ' τ'' : Value} {n : Nat}
      {C C' : List LftVarConstraint} {C_o : List LftOptConstraint}
      {τs τs' τs'' : List Value} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      v' = .fnPtr n C' τs' τ' →
      Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).lifetimes) →
      Γ' = Γ.addLives βs →
      (hlen : τs.length = τs'.length) →
      (hlen' : τs'.length = τs''.length) →
      /- `∀ k. End(…, τ''_k) ∧ τ'_k = close(βs, τ''_k)` is split in two premises:
         Lean does not accept the judgement nested inside a conjunction -/
      (∀ k (hk : k < τs.length), EndLifetimes D Γ' (τs[k].openBody (βs.map some)) τs''[k]) →
      (∀ k (hk : k < τs.length), τs'[k] = τs''[k].closeBody βs) →
      EndLifetimes D Γ' (τ.openBody (βs.map some)) τ'' →
      τ' = τ''.closeBody βs →
      LftVarConstraint.openBody (βs.map some) C = C_o.map LftOptConstraint.toVar →
      C' = LftOptConstraint.closeBody βs (endConstraints Γ' C_o) →
      EndLifetimes D Γ v v'
  /-- End-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {v v' : Value} {τs τs' : List Value},
      v = .tuple τs →
      v' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), EndLifetimes D Γ τs[i] τs'[i]) →
      EndLifetimes D Γ v v'
  /-- End-Adt -/
  | adt : ∀ {Γ : LftCtx} {v v' : Value} {T : String}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      v' = .adt T (αs'.map LftVar.ofOpt) τs' →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length), αs'[i] = Γ.endLft αs[i]) →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), EndLifetimes D Γ τs[j] τs'[j]) →
      EndLifetimes D Γ v v'
  /-- End-Cons -/
  | cons : ∀ {Γ : LftCtx} {v v' : Value} {T : String} {n : Nat}
      {τs τs' υs υs' : List Value},
      v = .cons T n τs υs →
      v' = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), EndLifetimes D Γ υs[k] υs'[k]) →
      EndLifetimes D Γ v v'
  /-- End-Symbolic -/
  | symbolic : ∀ {Γ : LftCtx} {v v' : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      v' = .symbolic s τ_lit →
      EndLifetimes D Γ v v'
  /-- End-IfThenElse -/
  | ifThenElse : ∀ {Γ : LftCtx} {v v' τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId},
      v = .ifThenElse s τ₀ τ₁ →
      v' = .ifThenElse s τ'₀ τ'₁ →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ₁ τ'₁ →
      EndLifetimes D Γ v v'

/-- `𝒟, Γ ⊢ Ω ≃ Ω'`: the ending judgement lifted pointwise to environments:
    the bindings have the same names and the judgement relates each input type to
    the corresponding output type (`doc/BC/12-reorganization.typ`). -/
@[typst "jend" [true, true, true, true]]
def Env.EndLifetimes (D : DeclCtx) (Γ : LftCtx)
    (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Γ p.2 p'.2)
    Ω.bindings Ω'.bindings

/-- `adt_lft_pending(Γ, αs) ::= ∃ i. Γ ⊢ dead(αs[i])`: at least one direct
    lifetime argument of an ADT is dead in `Γ`, including the empty lifetime.
    Regular endability then requires whole-ADT forgettability; otherwise it
    checks endability of the forget-selected type arguments.

    The bound `i < αs.length` is implicit in the reference (`i` is the index of
    the vector `αs`) and load-bearing in Lean: an out-of-range lookup defaults to
    `∅`, so an unbounded existential would be satisfied by every ADT. The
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
    To end a set of lifetimes `Α`, callers supply `Γ.killSet Α`.
    Mutable-borrow current types are always traversed; their give-back
    obligations are checked when the borrow is dead. An ADT with a dead direct
    lifetime argument must be forgettable outside an indirection; otherwise
    its forget-selected type arguments must be endable.

    The reference defines `endable` by equations; it is mechanized as an
    inductive predicate with one constructor per equation, the conditional of
    the ADT equation giving two constructors (`adt_lft_pending(Γ, αs)` for its
    `then` branch, `¬ adt_lft_pending(Γ, αs)` for its `else` branch), so that
    its lifetime metavariables range over optional *free* lifetimes
    (`doc/BC/01-grammar.typ`, ⚠ Convention). -/
@[rules "Endable types", "Endable", typst "pendable" [true, true, true, true] false]
inductive Value.Endable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Value → Prop where
  /-- Endable-Literal -/
  | lit : ∀ {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      Endable D Δ Γ v
  /-- Endable-Var -/
  | var : ∀ {v : Value} {a : String},
      v = .var a →
      Endable D Δ Γ v
  /-- Endable-Tuple -/
  | tuple : ∀ {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), Endable D Δ Γ τs[i]) →
      Endable D Δ Γ v
  /-- Endable-MutBorrow: the recursion into `τ_c` is *unconditional*: skipping
      it for a borrow that is being ended would let an obligation nested inside
      the current type escape the check, which is what breaks preservation of
      forgettability and subtyping under lifetime ending. -/
  | mutBorrow : ∀ {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      (LftDead Γ α → Subtype D Δ Γ ∅ τ_c τ_p) →
      Endable D Δ Γ τ_c →
      Endable D Δ Γ v
  /-- Endable-SharedBorrow -/
  | shrBorrow : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      Endable D Δ Γ v
  /-- Endable-ReservedBorrow -/
  | resBorrow : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      Endable D Δ Γ τ_p →
      (LftDead Γ β → Subtype D Δ Γ ∅ τ_p τ_f) →
      Endable D Δ Γ v
  /-- Endable-MutLoan -/
  | mutLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      Endable D Δ Γ τ →
      Endable D Δ Γ v
  /-- Endable-SharedLoan -/
  | shrLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      Endable D Δ Γ τ →
      Endable D Δ Γ v
  /-- Endable-ReservedLoan -/
  | resLoan : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      Endable D Δ Γ τ_c →
      Endable D Δ Γ τ_f →
      (LftDead Γ α → Subtype D Δ Γ ∅
        (.mutBorrow α τ_p τ_c) (.bot (.mutBorrow α τ_p τ_c))) →
      Endable D Δ Γ v
  /-- Endable-Box -/
  | box : ∀ {v τ : Value},
      v = .box τ →
      Endable D Δ Γ τ →
      Endable D Δ Γ v
  /-- Endable-Bottom -/
  | bot : ∀ {v τ : Value},
      v = .bot τ →
      Endable D Δ Γ v
  /-- Endable-FnPtr -/
  | fnPtr : ∀ {v : Value} {n : Nat} {C : List LftVarConstraint} {τs : List Value}
      {τ : Value},
      v = .fnPtr n C τs τ →
      Endable D Δ Γ v
  /-- Endable-Adt-Pending: the `then` branch of the ADT equation: an ADT with a
      dead lifetime argument must be forgettable outside an indirection. -/
  | adtPending : ∀ {v : Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      AdtLftPending Γ αs →
      Forgettable D Δ Γ ∅ false (.adt T (αs.map LftVar.ofOpt) τs) →
      Endable D Δ Γ v
  /-- Endable-Adt: the `else` branch of the ADT equation: the forget-selected
      type arguments must be endable. -/
  | adt : ∀ {v : Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      ¬ AdtLftPending Γ αs →
      (∀ j (hj : j < τs.length), T_d.forgetClause j = true → Endable D Δ Γ τs[j]) →
      Endable D Δ Γ v
  /-- Endable-Cons -/
  | cons : ∀ {v : Value} {T : String} {n : Nat} {τs υs : List Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), Endable D Δ Γ υs[k]) →
      Endable D Δ Γ v
  /-- Endable-Symbolic -/
  | symbolic : ∀ {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      Endable D Δ Γ v
  /-- Endable-IfThenElse -/
  | ifThenElse : ∀ {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      Endable D Δ Γ τ₀ →
      Endable D Δ Γ τ₁ →
      Endable D Δ Γ v

/-- `endable(𝒟, Δ, Γ, τs)`: endability lifted pointwise to lists of types
    (`doc/BC/12-reorganization.typ`). -/
abbrev Values.Endable
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (τs : List Value) : Prop :=
  ∀ τ ∈ τs, τ.Endable D Δ Γ

/-- `endable(𝒟, Δ, Γ, Ω) ::= ∀ (x, τ) ∈ Ω, endable(𝒟, Δ, Γ, τ)`: endability
    lifted pointwise to environments (`doc/BC/12-reorganization.typ`). -/
@[typst "pendable" [true, true, true, true] false]
def Endable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) : Prop :=
  ∀ x τ, (x, τ) ∈ Ω.bindings → τ.Endable D Δ Γ

/-- `Γ ∪ {α}`: add the free lifetime `α` to the live lifetimes of `Γ`
    (`doc/BC/12-reorganization.typ`, Reorg-FreshLifetime). -/
@[typst "laddlive" [true, true] false]
def LftCtx.addLive (Γ : LftCtx) (α : Lifetime) : LftCtx :=
  { Γ with
    live := insert α Γ.live
    frozenLive := by grind
    liveValid := by grind }

/-- `Γ ∪ {α ≤ β}`: add the constraint `c = α ≤ β` between two live lifetimes
    of `Γ` to its constraints (`doc/BC/12-reorganization.typ`,
    Reorg-AddConstraint). The liveness hypotheses `hshorter`, `hlonger` keep
    the lifetimes of the constraints live. -/
@[typst "laddconstraint" [true, true, false, false] false]
def LftCtx.addConstraint (Γ : LftCtx) (c : LftConstraint)
    (hshorter : c.shorter ∈ Γ.live := by grind)
    (hlonger : c.longer ∈ Γ.live := by grind) : LftCtx :=
  { Γ with
    constraints := insert c Γ.constraints
    liveValid := by grind }

/-- The reorganization judgement `𝒟, Δ ⊢ Γ, Ω ⇛ Γ', Ω'`
    (`doc/BC/12-reorganization.typ`). -/
@[rules "BC reorganization rules", "Reorg",
  typst "jreorg" [true, true, true, true, true, true]]
inductive Reorg (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → Env → LftCtx → Env → Prop where
  /-- Reorg-Refl -/
  | refl : ∀ {Γ : LftCtx} {Ω : Env},
      Reorg D Δ Γ Ω Γ Ω
  /-- Reorg-Trans -/
  | trans : ∀ {Γ Γ₁ Γ' : LftCtx} {Ω Ω₁ Ω' : Env},
      Reorg D Δ Γ Ω Γ₁ Ω₁ →
      Reorg D Δ Γ₁ Ω₁ Γ' Ω' →
      Reorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-EndLifetimes -/
  | endLifetimes : ∀ {Γ Γ' : LftCtx} {Ω Ω' : Env} {Α : Finset Lifetime},
      NoOutliveFrozen Γ Α →
      Endable D Δ (Γ.killSet Α) Ω →
      Env.EndLifetimes D (Γ.killSet Α) Ω Ω' →
      Γ' = Γ.killSet Α →
      Reorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-Equiv -/
  | equiv : ∀ {Γ Γ' : LftCtx} {Ω : Env},
      LftCtx.Le Γ Γ' →
      LftCtx.Le Γ' Γ →
      Reorg D Δ Γ Ω Γ' Ω
  /-- Reorg-FreshLifetime -/
  | freshLifetime : ∀ {Γ : LftCtx} {Ω : Env} {α : Lifetime},
      (hfresh : α ∉ Γ) →
      Reorg D Δ Γ Ω (Γ.addLive α) Ω
  /-- Reorg-AddConstraint -/
  | addConstraint : ∀ {Γ : LftCtx} {Ω : Env} {α β : Lifetime},
      (hα : LftLive Γ α) →
      (hβ : LftLive Γ β) →
      Reorg D Δ Γ Ω (Γ.addConstraint ⟨α, β⟩) Ω
  /-- Reorg-CollapseLifetimes -/
  | collapseLifetimes : ∀ {Γ : LftCtx} {Ω : Env} {σ : Lifetime → Lifetime}
      {α β : Lifetime},
      (hmap : σ α = β) →
      (heq : LftEq Γ (some α) (some β)) →
      α ∉ Γ.frozen →
      (hfixed : ∀ α' ≠ α, σ α' = α') →
      Reorg D Δ Γ Ω (LftCtx.substLifetimes σ Γ) (Env.substLifetimes σ Ω)
  /-- Reorg-SubstLifetimes -/
  | substLifetimes : ∀ {Γ Γ' : LftCtx} {Ω Ω' : Env} {σ : Lifetime → Lifetime},
      (hinj : Function.Injective σ) →
      (hfixed : ∀ α ∈ Γ.frozen, σ α = α) →
      LftCtx.substLifetimes σ Γ = Γ' →
      Env.substLifetimes σ Ω = Ω' →
      Reorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-Subtype -/
  | subtype : ∀ {Γ : LftCtx} {Ω Ω' : Env},
      EnvSubtype D Δ Γ Ω Ω' →
      Env.AllValidLifetimes Γ Ω' →
      Reorg D Δ Γ Ω Γ Ω'
  /-- Reorg-FreshSymbolic -/
  | freshSymbolic : ∀ {Γ : LftCtx} {Ω Ω' : Env} {s : SymbolId} {p : Place} {π : Path}
      {τ_lit : Literal.Ty},
      s ∉ Ω.symbols →
      EnvAccess Γ Ω p .mut (.lit τ_lit) π →
      EnvWrite Ω π (.symbolic s τ_lit) Ω' →
      Reorg D Δ Γ Ω Γ Ω'
  /-- Reorg-AddIfThenElse-True -/
  | addIfThenElseTrue : ∀ {Γ : LftCtx} {Ω Ω' : Env} {s : SymbolId} {p p' : Place}
      {π π' : Path} {τ τ' : Value},
      EnvAccess Γ Ω p .immut (.symbolic s (.val (.bool true))) π →
      EnvAccess Γ Ω p' .mut τ π' →
      Compat D τ τ' →
      τ'.AllValidLifetimes Γ →
      τ'.WellFormed D Δ →
      EnvWrite Ω π' (.ifThenElse s τ τ') Ω' →
      Reorg D Δ Γ Ω Γ Ω'
  /-- Reorg-AddIfThenElse-False -/
  | addIfThenElseFalse : ∀ {Γ : LftCtx} {Ω Ω' : Env} {s : SymbolId} {p p' : Place}
      {π π' : Path} {τ τ' : Value},
      EnvAccess Γ Ω p .immut (.symbolic s (.val (.bool false))) π →
      EnvAccess Γ Ω p' .mut τ π' →
      Compat D τ τ' →
      τ'.AllValidLifetimes Γ →
      τ'.WellFormed D Δ →
      EnvWrite Ω π' (.ifThenElse s τ' τ) Ω' →
      Reorg D Δ Γ Ω Γ Ω'

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Value.EndLifetimes.lit
attribute [docRule "Var"] Value.EndLifetimes.var
attribute [docRule "Box"] Value.EndLifetimes.box
attribute [docRule "MutBorrow-Dead"] Value.EndLifetimes.mutBorrowDead
attribute [docRule "MutBorrow-Live"] Value.EndLifetimes.mutBorrowLive
attribute [docRule "SharedBorrow-Dead"] Value.EndLifetimes.shrBorrowDead
attribute [docRule "SharedBorrow-Live"] Value.EndLifetimes.shrBorrowLive
attribute [docRule "ReservedBorrow"] Value.EndLifetimes.resBorrow
attribute [docRule "MutLoan-Dead"] Value.EndLifetimes.mutLoanDead
attribute [docRule "MutLoan-Live"] Value.EndLifetimes.mutLoanLive
attribute [docRule "SharedLoan-Dead"] Value.EndLifetimes.shrLoanDead
attribute [docRule "SharedLoan-Live"] Value.EndLifetimes.shrLoanLive
attribute [docRule "ReservedLoan"] Value.EndLifetimes.resLoan
attribute [docRule "Bottom"] Value.EndLifetimes.bot
attribute [docRule "FnPtr"] Value.EndLifetimes.fnPtr
attribute [docRule "Tuple"] Value.EndLifetimes.tuple
attribute [docRule "Adt"] Value.EndLifetimes.adt
attribute [docRule "Cons"] Value.EndLifetimes.cons
attribute [docRule "Symbolic"] Value.EndLifetimes.symbolic
attribute [docRule "IfThenElse"] Value.EndLifetimes.ifThenElse
attribute [docRule "Literal"] Value.Endable.lit
attribute [docRule "Var"] Value.Endable.var
attribute [docRule "Tuple"] Value.Endable.tuple
attribute [docRule "MutBorrow"] Value.Endable.mutBorrow
attribute [docRule "SharedBorrow"] Value.Endable.shrBorrow
attribute [docRule "ReservedBorrow"] Value.Endable.resBorrow
attribute [docRule "MutLoan"] Value.Endable.mutLoan
attribute [docRule "SharedLoan"] Value.Endable.shrLoan
attribute [docRule "ReservedLoan"] Value.Endable.resLoan
attribute [docRule "Box"] Value.Endable.box
attribute [docRule "Bottom"] Value.Endable.bot
attribute [docRule "FnPtr"] Value.Endable.fnPtr
attribute [docRule "Adt-Pending"] Value.Endable.adtPending
attribute [docRule "Adt"] Value.Endable.adt
attribute [docRule "Cons"] Value.Endable.cons
attribute [docRule "Symbolic"] Value.Endable.symbolic
attribute [docRule "IfThenElse"] Value.Endable.ifThenElse
attribute [docRule "Refl"] Reorg.refl
attribute [docRule "Trans"] Reorg.trans
attribute [docRule "EndLifetimes"] Reorg.endLifetimes
attribute [docKeepEqualities] Reorg.endLifetimes
attribute [docRule "Equiv"] Reorg.equiv
attribute [docRule "FreshLifetime"] Reorg.freshLifetime
attribute [docRule "AddConstraint"] Reorg.addConstraint
attribute [docRule "CollapseLifetimes"] Reorg.collapseLifetimes
attribute [docRule "SubstLifetimes"] Reorg.substLifetimes
attribute [docRule "Subtype"] Reorg.subtype
attribute [docRule "FreshSymbolic"] Reorg.freshSymbolic
attribute [docRule "AddIfThenElse-True"] Reorg.addIfThenElseTrue
attribute [docRule "AddIfThenElse-False"] Reorg.addIfThenElseFalse

end BorrowCheck.BC

end
