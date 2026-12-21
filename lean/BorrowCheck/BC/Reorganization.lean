/-
  BorrowCheck.BC.Reorganization — Lifetime ending, endability and reorganization

  See `doc/BC/12-reorganization.typ`.
-/
module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.Place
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
  ∀ α, LftFrozen Γ α → LftLive (Γ.kill Α) α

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
inductive Ty.EndLifetimes (D : DeclCtx) :
    LftCtx →
    Ty → Ty → Prop where
  /-- End-Literal -/
  | lit : ∀ {Γ : LftCtx} {v v' : Ty} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      v' = .lit τ_lit →
      EndLifetimes D Γ v v'
  /-- End-Var -/
  | var : ∀ {Γ : LftCtx} {v v' : Ty} {a : String},
      v = .var a →
      v' = .var a →
      EndLifetimes D Γ v v'
  /-- End-Box -/
  | box : ∀ {Γ : LftCtx} {v v' τ τ' : Ty},
      v = .box τ →
      v' = .box τ' →
      EndLifetimes D Γ τ τ' →
      EndLifetimes D Γ v v'
  /-- End-MutBorrow-Dead -/
  | mutBorrowDead : ∀ {Γ : LftCtx} {v v' : Ty} {α : Option Lifetime}
      {τ_p τ_c τ'_p τ'_c : Ty},
      v = .mutBorrow α τ_p τ_c →
      v' = .mutBorrow none τ'_p τ'_c →
      LftDead Γ α →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_c τ'_c →
      EndLifetimes D Γ v v'
  /-- End-MutBorrow-Live -/
  | mutBorrowLive : ∀ {Γ : LftCtx} {v v' : Ty} {α : Option Lifetime}
      {τ_p τ_c τ'_p τ'_c : Ty},
      v = .mutBorrow α τ_p τ_c →
      v' = .mutBorrow α τ'_p τ'_c →
      LftLiveOpt Γ α →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_c τ'_c →
      EndLifetimes D Γ v v'
  /-- End-SharedBorrow-Dead -/
  | shrBorrowDead : ∀ {Γ : LftCtx} {v v' : Ty} {α : Option Lifetime}
      {τ τ' : Ty},
      v = .shrBorrow α τ →
      v' = .shrBorrow none τ' →
      LftDead Γ α →
      EndLifetimes D Γ τ τ' →
      EndLifetimes D Γ v v'
  /-- End-SharedBorrow-Live -/
  | shrBorrowLive : ∀ {Γ : LftCtx} {v v' : Ty} {α : Option Lifetime}
      {τ τ' : Ty},
      v = .shrBorrow α τ →
      v' = .shrBorrow α τ' →
      LftLiveOpt Γ α →
      EndLifetimes D Γ τ τ' →
      EndLifetimes D Γ v v'
  /-- End-ReservedBorrow -/
  | resBorrow : ∀ {Γ : LftCtx} {v v' τ_p τ'_p τ_f τ'_f : Ty}
      {α α' β β' : Option Lifetime},
      v = .resBorrow α τ_p β τ_f →
      v' = .resBorrow α' τ'_p β' τ'_f →
      α' = Γ.endLft α →
      β' = Γ.endLft β →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_f τ'_f →
      EndLifetimes D Γ v v'
  /-- End-MutLoan-Dead -/
  | mutLoanDead : ∀ {Γ : LftCtx} {v v' : Ty} {α : Option Lifetime}
      {τ τ' : Ty},
      v = .mutLoan α τ →
      v' = .mutLoan none τ' →
      LftDead Γ α →
      EndLifetimes D Γ τ τ' →
      EndLifetimes D Γ v v'
  /-- End-MutLoan-Live -/
  | mutLoanLive : ∀ {Γ : LftCtx} {v v' : Ty} {α : Option Lifetime}
      {τ τ' : Ty},
      v = .mutLoan α τ →
      v' = .mutLoan α τ' →
      LftLiveOpt Γ α →
      EndLifetimes D Γ τ τ' →
      EndLifetimes D Γ v v'
  /-- End-SharedLoan-Dead -/
  | shrLoanDead : ∀ {Γ : LftCtx} {v v' : Ty} {α : Option Lifetime}
      {τ τ' : Ty},
      v = .shrLoan α τ →
      v' = .shrLoan none τ' →
      LftDead Γ α →
      EndLifetimes D Γ τ τ' →
      EndLifetimes D Γ v v'
  /-- End-SharedLoan-Live -/
  | shrLoanLive : ∀ {Γ : LftCtx} {v v' : Ty} {α : Option Lifetime}
      {τ τ' : Ty},
      v = .shrLoan α τ →
      v' = .shrLoan α τ' →
      LftLiveOpt Γ α →
      EndLifetimes D Γ τ τ' →
      EndLifetimes D Γ v v'
  /-- End-ReservedLoan -/
  | resLoan : ∀ {Γ : LftCtx} {v v' τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty}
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
  | bot : ∀ {Γ : LftCtx} {v v' τ τ' : Ty},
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
  | fnPtr : ∀ {Γ : LftCtx} {Γ' : LftCtx} {v v' τ τ' τ'' : Ty} {n : Nat}
      {C C' : List LftVarConstraint} {C_o : List LftOptConstraint}
      {τs τs' τs'' : List Ty} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      v' = .fnPtr n C' τs' τ' →
      Fresh n βs (Γ.lifetimes ∪ (Ty.fnPtr n C τs τ).lifetimes) →
      Γ' = Γ.addLives βs →
      (hlen : τs.length = τs'.length) →
      (hlen' : τs'.length = τs''.length) →
      /- `∀ k. End(…, τ''_k) ∧ τ'_k = close(βs, τ''_k)` is split in two premises:
         Lean does not accept the judgement nested inside a conjunction -/
      (∀ k (hk : k < τs.length), EndLifetimes D Γ' (τs[k].open (βs.map some)) τs''[k]) →
      (∀ k (hk : k < τs.length), τs'[k] = τs''[k].close βs) →
      EndLifetimes D Γ' (τ.open (βs.map some)) τ'' →
      τ' = τ''.close βs →
      LftVarConstraint.open (βs.map some) 0 C = C_o.map LftOptConstraint.toVar →
      C' = LftOptConstraint.close βs (endConstraints Γ' C_o) →
      EndLifetimes D Γ v v'
  /-- End-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {v v' : Ty} {τs τs' : List Ty},
      v = .tuple τs →
      v' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), EndLifetimes D Γ τs[i] τs'[i]) →
      EndLifetimes D Γ v v'
  /-- End-Adt -/
  | adt : ∀ {Γ : LftCtx} {v v' : Ty} {T : String}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Ty},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      v' = .adt T (αs'.map LftVar.ofOpt) τs' →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length), αs'[i] = Γ.endLft αs[i]) →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), EndLifetimes D Γ τs[j] τs'[j]) →
      EndLifetimes D Γ v v'
  /-- End-Cons -/
  | cons : ∀ {Γ : LftCtx} {v v' : Ty} {T : String} {n : Nat}
      {τs τs' υs υs' : List Ty},
      v = .cons T n τs υs →
      v' = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), EndLifetimes D Γ υs[k] υs'[k]) →
      EndLifetimes D Γ v v'
  /-- End-Symbolic -/
  | symbolic : ∀ {Γ : LftCtx} {v v' : Ty} {s : SymbolicId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      v' = .symbolic s τ_lit →
      EndLifetimes D Γ v v'
  /-- End-IfThenElse -/
  | ifThenElse : ∀ {Γ : LftCtx} {v v' τ₀ τ₁ τ'₀ τ'₁ : Ty} {s : SymbolicId},
      v = .ifThenElse s τ₀ τ₁ →
      v' = .ifThenElse s τ'₀ τ'₁ →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ₁ τ'₁ →
      EndLifetimes D Γ v v'
  /-- End-Variants. The bound `hk'` is Lean-only: it follows from the preceding
      length premise. -/
  | variants : ∀ {Γ : LftCtx} {v v' : Ty} {T : String} {τs τs' : List Ty}
      {V V' : List (Option (List Ty))},
      v = .variants T τs V →
      v' = .variants T τs' V' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      V.length = V'.length →
      (∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none) →
      (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
        υs.length = υs'.length) →
      (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length),
          EndLifetimes D Γ υs[k] υs'[k]) →
      EndLifetimes D Γ v v'

/-- `𝒟, Γ ⊢ Ω ≃ Ω'`: the ending judgement lifted pointwise to environments:
    the bindings have the same names and the judgement relates each input type to
    the corresponding output type (`doc/BC/12-reorganization.typ`). -/
@[typst "jend" [true, true, true, true]]
def Env.EndLifetimes (D : DeclCtx) (Γ : LftCtx)
    (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Ty.EndLifetimes D Γ p.2 p'.2)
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
    To end a set of lifetimes `Α`, callers supply `Γ.kill Α`.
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
inductive Ty.Endable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Ty → Prop where
  /-- Endable-Literal -/
  | lit : ∀ {v : Ty} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      Endable D Δ Γ v
  /-- Endable-Var -/
  | var : ∀ {v : Ty} {a : String},
      v = .var a →
      Endable D Δ Γ v
  /-- Endable-Tuple -/
  | tuple : ∀ {v : Ty} {τs : List Ty},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), Endable D Δ Γ τs[i]) →
      Endable D Δ Γ v
  /-- Endable-MutBorrow: the recursion into `τ_c` is *unconditional*: skipping
      it for a borrow that is being ended would let an obligation nested inside
      the current type escape the check, which is what breaks preservation of
      forgettability and subtyping under lifetime ending. -/
  | mutBorrow : ∀ {v : Ty} {α : Option Lifetime} {τ_p τ_c : Ty},
      v = .mutBorrow α τ_p τ_c →
      (LftDead Γ α → Subtype D Δ Γ ∅ τ_c τ_p) →
      Endable D Δ Γ τ_c →
      Endable D Δ Γ v
  /-- Endable-SharedBorrow -/
  | shrBorrow : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrBorrow α τ →
      Endable D Δ Γ v
  /-- Endable-ReservedBorrow -/
  | resBorrow : ∀ {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty},
      v = .resBorrow α τ_p β τ_f →
      Endable D Δ Γ τ_p →
      (LftDead Γ β → Subtype D Δ Γ ∅ τ_p τ_f) →
      Endable D Δ Γ v
  /-- Endable-MutLoan -/
  | mutLoan : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .mutLoan α τ →
      Endable D Δ Γ τ →
      Endable D Δ Γ v
  /-- Endable-SharedLoan -/
  | shrLoan : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrLoan α τ →
      Endable D Δ Γ τ →
      Endable D Δ Γ v
  /-- Endable-ReservedLoan -/
  | resLoan : ∀ {v : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      Endable D Δ Γ τ_c →
      Endable D Δ Γ τ_f →
      (LftDead Γ α → Subtype D Δ Γ ∅
        (.mutBorrow α τ_p τ_c) (.bot (.mutBorrow α τ_p τ_c))) →
      Endable D Δ Γ v
  /-- Endable-Box -/
  | box : ∀ {v τ : Ty},
      v = .box τ →
      Endable D Δ Γ τ →
      Endable D Δ Γ v
  /-- Endable-Bottom -/
  | bot : ∀ {v τ : Ty},
      v = .bot τ →
      Endable D Δ Γ v
  /-- Endable-FnPtr -/
  | fnPtr : ∀ {v : Ty} {n : Nat} {C : List LftVarConstraint} {τs : List Ty}
      {τ : Ty},
      v = .fnPtr n C τs τ →
      Endable D Δ Γ v
  /-- Endable-Adt-Pending: the `then` branch of the ADT equation: an ADT with a
      dead lifetime argument must be forgettable outside an indirection. -/
  | adtPending : ∀ {v : Ty} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Ty},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      AdtLftPending Γ αs →
      Forgettable D Δ Γ ∅ false (.adt T (αs.map LftVar.ofOpt) τs) →
      Endable D Δ Γ v
  /-- Endable-Adt: the `else` branch of the ADT equation: the forget-selected
      type arguments must be endable. -/
  | adt : ∀ {v : Ty} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Ty},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      ¬ AdtLftPending Γ αs →
      (∀ j (hj : j < τs.length), T_d.varIsForget j = true → Endable D Δ Γ τs[j]) →
      Endable D Δ Γ v
  /-- Endable-Cons -/
  | cons : ∀ {v : Ty} {T : String} {n : Nat} {τs υs : List Ty},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), Endable D Δ Γ υs[k]) →
      Endable D Δ Γ v
  /-- Endable-Symbolic -/
  | symbolic : ∀ {v : Ty} {s : SymbolicId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      Endable D Δ Γ v
  /-- Endable-IfThenElse -/
  | ifThenElse : ∀ {v : Ty} {s : SymbolicId} {τ₀ τ₁ : Ty},
      v = .ifThenElse s τ₀ τ₁ →
      Endable D Δ Γ τ₀ →
      Endable D Δ Γ τ₁ →
      Endable D Δ Γ v
  /-- Endable-Variants -/
  | variants : ∀ {v : Ty} {T : String} {τs : List Ty} {V : List (Option (List Ty))},
      v = .variants T τs V →
      (∀ n υs, Variants.lookup V n = some υs →
        ∀ k (hk : k < υs.length), Endable D Δ Γ υs[k]) →
      Endable D Δ Γ v

/-- `endable(𝒟, Δ, Γ, Ω) ::= ∀ (x, τ) ∈ Ω, endable(𝒟, Δ, Γ, τ)`: endability
    lifted pointwise to environments (`doc/BC/12-reorganization.typ`). -/
@[typst "pendable" [true, true, true, true] false]
def Env.Endable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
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

/-! ### Folding

See `doc/BC/12-reorganization.typ` (*Folding*, *Borrow-free paths*). -/

/-- `𝒟, Δ, Γ ⊢ τ ↝^fold_γ⃗ τ'`: fold the constructor application `τ` into the ADT
    `τ'`, binding its existential lifetimes to `γ⃗`. -/
@[rules "Folding a constructor application", "Fold",
  typst "jfold" [true, true, true, true, true, true]]
inductive Fold (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (γs : List Lifetime)
    (v₀ v₁ : Ty) : Prop where
  | cons : ∀ {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Ty},
      v₀ = .cons T n τs υs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      n < T_d.constructors.length →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      γs.length = (T_d.ctorExists n).length →
      γs.Nodup →
      T_d.fieldTypesExists n αs' τs' (γs.map some) = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), Subtype D Δ Γ ∅ υs[k] τf[k]) →
      Fold D Δ Γ γs v₀ v₁

/-- `no_borrow_loan_path(τ, Π)`: `Π` goes through boxes and fields only (no borrow, no loan).

    The reference defines `no_borrow_loan_path` by equations (`false` otherwise); it is
    mechanized as an inductive judgement with one constructor per equation whose
    right-hand side is not `false`. -/
@[rules "Borrow-free paths", "NoBorrowLoanPath", typst "pnoborrowloanpath" [true, true] false]
inductive NoBorrowLoanPath : Ty → PathElems → Prop where
  | empty : ∀ {τ : Ty} {projs : PathElems},
      projs = [] →
      NoBorrowLoanPath τ projs
  | box : ∀ {v τ : Ty} {projs Pi : PathElems},
      v = .box τ →
      projs = .deref :: Pi →
      NoBorrowLoanPath τ Pi →
      NoBorrowLoanPath v projs
  | fieldTuple : ∀ {v τ_i : Ty} {τs : List Ty} {i : Nat} {projs Pi : PathElems},
      v = .tuple τs →
      τs[i]? = some τ_i →
      projs = .field i :: Pi →
      NoBorrowLoanPath τ_i Pi →
      NoBorrowLoanPath v projs
  | fieldCons : ∀ {v υ_f : Ty} {T : String} {n : Nat} {τs υs : List Ty} {f : Nat}
      {projs Pi : PathElems},
      v = .cons T n τs υs →
      υs[f]? = some υ_f →
      projs = .field f :: Pi →
      NoBorrowLoanPath υ_f Pi →
      NoBorrowLoanPath v projs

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
      Env.Endable D Δ (Γ.kill Α) Ω →
      Env.EndLifetimes D (Γ.kill Α) Ω Ω' →
      Γ' = Γ.kill Α →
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
  /-- Reorg-EliminateLifetime -/
  | eliminateLifetime : ∀ {Γ Γ' : LftCtx} {Ω : Env} {α : Lifetime},
      α ∉ Γ.frozen →
      α ∉ Ω.lifetimes →
      Γ' = Γ.remove α →
      (∀ β γ : Lifetime, β ≠ α → γ ≠ α →
        LftLe Γ (some β) (some γ) → LftLe Γ' (some β) (some γ)) →
      Reorg D Δ Γ Ω Γ' Ω
  /-- Reorg-SubstLifetimes -/
  | substLifetimes : ∀ {Γ Γ' : LftCtx} {Ω Ω' : Env} {σ : Lifetime → Lifetime},
      (hinj : Function.Injective σ) →
      (hfixed : ∀ α ∈ Γ.frozen, σ α = α) →
      LftCtx.substLifetimes σ Γ = Γ' →
      Env.substLifetimes σ Ω = Ω' →
      Reorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-Subtype -/
  | subtype : ∀ {Γ : LftCtx} {Ω Ω' : Env},
      Env.Subtype D Δ Γ Ω Ω' →
      Env.ValidLifetimes Γ Ω' →
      Reorg D Δ Γ Ω Γ Ω'
  /-- Reorg-Fold: fold the constructor application at a place reached with `mut`,
      hiding the lifetimes `γs`. -/
  | fold : ∀ {Γ Γ' : LftCtx} {Ω Ω' : Env} {p : Place} {π : Path} {τ τ' : Ty}
      {γs : List Lifetime},
      Env.PlaceProj Γ Ω p .mut τ π →
      Fold D Δ Γ γs τ τ' →
      γs.toFinset ⊆ Γ.live →
      γs.toFinset ∩ Γ.frozen = ∅ →
      (∀ c ∈ Γ.constraints, c.shorter ≠ c.longer →
        c.shorter ∉ γs.toFinset ∧ c.longer ∉ γs.toFinset) →
      (γs ≠ [] → Env.Endable D Δ Γ Ω) →
      Env.Write Ω π τ' Ω' →
      Γ' = Γ.kill γs.toFinset →
      Env.ValidLifetimes Γ' Ω' →
      Reorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-Unfold: unfold a structure at a place reached with `mut`, revealing its
      existential lifetimes as fresh lifetimes `γs`. -/
  | unfold : ∀ {Γ Γ' : LftCtx} {Ω Ω' : Env} {p : Place} {π : Path} {T : String}
      {αs : List (Option Lifetime)} {τs : List Ty} {T_d : TypeDecl} {γs : List Lifetime},
      Env.PlaceProj Γ Ω p .mut (.adt T (αs.map LftVar.ofOpt) τs) π →
      D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 →
      Fresh (T_d.ctorExists 0).length γs Γ.lifetimes →
      Γ' = Γ.extend γs [] →
      Env.Write Ω π (.cons T 0 τs (T_d.fieldTypesExists 0 αs τs (γs.map some))) Ω' →
      Reorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-Forget-MutableBorrow: forget a live mutable borrow, whose kill-step may
      fold `n` constructor applications of its current, along borrow-free paths
      `Π_k`, hiding the lifetimes `H`. The lists `τs` (`τ_0, …, τ_n`), `υs` and
      `υs'` and the lengths `n + 1`, `n` and `n` are Lean-only artefacts for the
      indexed families of the reference. -/
  | forgetMutBorrow : ∀ {Γ Γ' : LftCtx} {Ω Ω' : Env} {p : Place} {π : Path} {β : Lifetime}
      {τ_p τ_c : Ty} {n : Nat}
      {Pis : List PathElems} {γss : List (List Lifetime)} {τs υs υs' : List Ty}
      {H : Finset Lifetime},
      Env.PlaceProj Γ Ω p .mut (.mutBorrow (some β) τ_p τ_c) π →
      (hlenPi : Pis.length = γss.length) →
      (hlenγ : γss.length = n) →
      (hlenτ : τs.length = n + 1) →
      (hlenυ : υs.length = n) →
      (hlenυ' : υs'.length = n) →
      τs[0] = τ_c →
      H = γss.flatten.toFinset →
      (∀ k (hk : k < n),
        NoBorrowLoanPath τs[k] Pis[k] ∧
        Ty.Read τs[k] Pis[k] υs[k] ∧
        Fold D Δ (Γ.killOpt (some β)) γss[k] υs[k] υs'[k] ∧
        Ty.Write τs[k] Pis[k] υs'[k] τs[k + 1]) →
      γss.flatten.Nodup →
      H ⊆ Γ.live →
      H ∩ Γ.frozen = ∅ →
      β ∉ H →
      (∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H) →
      H ∩ (τs[n].lifetimes ∪ τ_p.lifetimes) = ∅ →
      (H ≠ ∅ → Env.Endable D Δ Γ Ω) →
      Subtype D Δ (Γ.killOpt (some β)) ∅ τs[n] τ_p →
      Forgettable D Δ (Γ.extendConstraints (H.image (fun γ => (⟨β, γ⟩ : LftConstraint))))
        ∅ true τ_c →
      Env.Write Ω π (.bot (.mutBorrow (some β) τ_p τ_c)) Ω' →
      Γ' = Γ.kill H →
      Env.ValidLifetimes Γ' Ω' →
      Reorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-FreshSymbolic -/
  | freshSymbolic : ∀ {Γ : LftCtx} {Ω Ω' : Env} {s : SymbolicId} {p : Place} {π : Path}
      {τ_lit : Literal.Ty},
      s ∉ Ω.symbolicIds →
      Env.PlaceProj Γ Ω p .mut (.lit τ_lit) π →
      Env.Write Ω π (.symbolic s τ_lit) Ω' →
      Reorg D Δ Γ Ω Γ Ω'
  /-- Reorg-AddIfThenElse-True -/
  | addIfThenElseTrue : ∀ {Γ : LftCtx} {Ω Ω' : Env} {s : SymbolicId} {p p' : Place}
      {π π' : Path} {τ τ' : Ty},
      Env.PlaceProj Γ Ω p .immut (.symbolic s (.val (.bool true))) π →
      Env.PlaceProj Γ Ω p' .mut τ π' →
      Compat D τ τ' →
      τ'.ValidLifetimes Γ →
      τ'.WellFormed D Δ →
      Env.Write Ω π' (.ifThenElse s τ τ') Ω' →
      Reorg D Δ Γ Ω Γ Ω'
  /-- Reorg-AddIfThenElse-False -/
  | addIfThenElseFalse : ∀ {Γ : LftCtx} {Ω Ω' : Env} {s : SymbolicId} {p p' : Place}
      {π π' : Path} {τ τ' : Ty},
      Env.PlaceProj Γ Ω p .immut (.symbolic s (.val (.bool false))) π →
      Env.PlaceProj Γ Ω p' .mut τ π' →
      Compat D τ τ' →
      τ'.ValidLifetimes Γ →
      τ'.WellFormed D Δ →
      Env.Write Ω π' (.ifThenElse s τ' τ) Ω' →
      Reorg D Δ Γ Ω Γ Ω'

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Ty.EndLifetimes.lit
attribute [docRule "Var"] Ty.EndLifetimes.var
attribute [docRule "Box"] Ty.EndLifetimes.box
attribute [docRule "MutBorrow-Dead"] Ty.EndLifetimes.mutBorrowDead
attribute [docRule "MutBorrow-Live"] Ty.EndLifetimes.mutBorrowLive
attribute [docRule "SharedBorrow-Dead"] Ty.EndLifetimes.shrBorrowDead
attribute [docRule "SharedBorrow-Live"] Ty.EndLifetimes.shrBorrowLive
attribute [docRule "ReservedBorrow"] Ty.EndLifetimes.resBorrow
attribute [docRule "MutLoan-Dead"] Ty.EndLifetimes.mutLoanDead
attribute [docRule "MutLoan-Live"] Ty.EndLifetimes.mutLoanLive
attribute [docRule "SharedLoan-Dead"] Ty.EndLifetimes.shrLoanDead
attribute [docRule "SharedLoan-Live"] Ty.EndLifetimes.shrLoanLive
attribute [docRule "ReservedLoan"] Ty.EndLifetimes.resLoan
attribute [docRule "Bottom"] Ty.EndLifetimes.bot
attribute [docRule "FnPtr"] Ty.EndLifetimes.fnPtr
attribute [docRule "Tuple"] Ty.EndLifetimes.tuple
attribute [docRule "Adt"] Ty.EndLifetimes.adt
attribute [docRule "Cons"] Ty.EndLifetimes.cons
attribute [docRule "Symbolic"] Ty.EndLifetimes.symbolic
attribute [docRule "IfThenElse"] Ty.EndLifetimes.ifThenElse
attribute [docRule "Variants"] Ty.EndLifetimes.variants
attribute [docRule "Literal"] Ty.Endable.lit
attribute [docRule "Var"] Ty.Endable.var
attribute [docRule "Tuple"] Ty.Endable.tuple
attribute [docRule "MutBorrow"] Ty.Endable.mutBorrow
attribute [docRule "SharedBorrow"] Ty.Endable.shrBorrow
attribute [docRule "ReservedBorrow"] Ty.Endable.resBorrow
attribute [docRule "MutLoan"] Ty.Endable.mutLoan
attribute [docRule "SharedLoan"] Ty.Endable.shrLoan
attribute [docRule "ReservedLoan"] Ty.Endable.resLoan
attribute [docRule "Box"] Ty.Endable.box
attribute [docRule "Bottom"] Ty.Endable.bot
attribute [docRule "FnPtr"] Ty.Endable.fnPtr
attribute [docRule "Adt-Pending"] Ty.Endable.adtPending
attribute [docRule "Adt"] Ty.Endable.adt
attribute [docRule "Cons"] Ty.Endable.cons
attribute [docRule "Symbolic"] Ty.Endable.symbolic
attribute [docRule "IfThenElse"] Ty.Endable.ifThenElse
attribute [docRule "Variants"] Ty.Endable.variants
attribute [docRule "Refl"] Reorg.refl
attribute [docRule "Trans"] Reorg.trans
attribute [docRule "EndLifetimes"] Reorg.endLifetimes
attribute [docKeepEqualities] Reorg.endLifetimes
attribute [docRule "Equiv"] Reorg.equiv
attribute [docRule "FreshLifetime"] Reorg.freshLifetime
attribute [docRule "AddConstraint"] Reorg.addConstraint
attribute [docRule "CollapseLifetimes"] Reorg.collapseLifetimes
attribute [docRule "EliminateLifetime"] Reorg.eliminateLifetime
attribute [docKeepEqualities] Reorg.eliminateLifetime
attribute [docRule "SubstLifetimes"] Reorg.substLifetimes
attribute [docRule "Subtype"] Reorg.subtype
attribute [docRule "Fold"] Reorg.fold
attribute [docRule "Unfold"] Reorg.unfold
attribute [docRule "Forget-MutableBorrow"] Reorg.forgetMutBorrow
attribute [docRule "FreshSymbolic"] Reorg.freshSymbolic
attribute [docRule "Cons"] Fold.cons
attribute [docRule "Empty"] NoBorrowLoanPath.empty
attribute [docRule "Box"] NoBorrowLoanPath.box
attribute [docRule "FieldTuple"] NoBorrowLoanPath.fieldTuple
attribute [docRule "FieldCons"] NoBorrowLoanPath.fieldCons
attribute [docRule "AddIfThenElse-True"] Reorg.addIfThenElseTrue
attribute [docRule "AddIfThenElse-False"] Reorg.addIfThenElseFalse

end BorrowCheck.BC

end
