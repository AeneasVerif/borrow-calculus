module

public import BorrowCheck.BC.Path
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.EvalRvalue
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

@[typst "lsubst" [true, true] false]
def Value.substLifetimes (σ : Lifetime → Lifetime) : Value → Value
  | .lit l => .lit l
  | .var name => .var name
  | .tuple τs => .tuple (τs.map (Value.substLifetimes σ))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (α.map σ)
        (τ_p.substLifetimes σ) (τ_c.substLifetimes σ)
  | .shrBorrow α τ =>
      .shrBorrow (α.map σ) (τ.substLifetimes σ)
  | .mutLoan α τ =>
      .mutLoan (α.map σ) (τ.substLifetimes σ)
  | .shrLoan α τ =>
      .shrLoan (α.map σ) (τ.substLifetimes σ)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (α.map σ) (τ_p.substLifetimes σ)
        (β.map σ) (τ_f.substLifetimes σ)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (α.map σ) (τ_p.substLifetimes σ) (τ_c.substLifetimes σ)
        (β.map σ) (τ_f.substLifetimes σ)
  | .box τ => .box (τ.substLifetimes σ)
  | .adt T αs τs =>
      .adt T (αs.map (fun α => α.map σ)) (τs.map (Value.substLifetimes σ))
  | .cons T n τs υs =>
      .cons T n (τs.map (Value.substLifetimes σ))
        (υs.map (Value.substLifetimes σ))
  | .bot τ => .bot (τ.substLifetimes σ)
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

@[typst "pnolft" [true, true] false]
def Value.noLifetimeFor (Γ : LftCtx) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => ∀ τ ∈ τs, τ.noLifetimeFor Γ
  | .mutBorrow α τ_p τ_c =>
      LftLiveOpt Γ α ∧
        τ_p.noLifetimeFor Γ ∧ τ_c.noLifetimeFor Γ
  | .shrBorrow α τ => LftLiveOpt Γ α ∧ τ.noLifetimeFor Γ
  | .mutLoan α τ => LftLiveOpt Γ α ∧ τ.noLifetimeFor Γ
  | .shrLoan α τ => LftLiveOpt Γ α ∧ τ.noLifetimeFor Γ
  | .resBorrow α τ_p β τ_f =>
      LftLiveOpt Γ α ∧ LftLiveOpt Γ β ∧
        τ_p.noLifetimeFor Γ ∧ τ_f.noLifetimeFor Γ
  | .resLoan α τ_p τ_c β τ_f =>
      LftLiveOpt Γ α ∧ LftLiveOpt Γ β ∧
        τ_p.noLifetimeFor Γ ∧ τ_c.noLifetimeFor Γ ∧ τ_f.noLifetimeFor Γ
  | .box τ => τ.noLifetimeFor Γ
  /- BC ADT lifetime arguments are inspected; unlike LLBCα runtime cleanup,
     there is no subsequent layer of embedded BC metadata to handle them. -/
  | .adt _ αs τs =>
      (∀ α ∈ αs, LftLiveOpt Γ α) ∧ ∀ τ ∈ τs, τ.noLifetimeFor Γ
  | .cons _ _ _ υs => ∀ υ ∈ υs, υ.noLifetimeFor Γ
  | .bot _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.noLifetimeFor Γ ∧ τ₁.noLifetimeFor Γ

/-- Normalize ADT lifetime arguments that are dead in the target context. -/
@[typst "endlftargs" [true, true] false]
noncomputable def endLftArgs (Γ : LftCtx) (αs : List (Option Lifetime)) :
    List (Option Lifetime) :=
  αs.map (fun α => if LftDead Γ α then none else α)

@[rules "BC lifetime-ending rules", "End", typst "jend" [true, true, true, true]]
inductive Value.EndLifetimes (D : DeclCtx) (Γ : LftCtx) :
    Value → Value → Prop where
  | lit : ∀ {τ τ' : Value} {l : Literal.Ty},
      τ = .lit l →
      τ' = .lit l →
      EndLifetimes D Γ τ τ'
  | var : ∀ {τ τ' : Value} {name : String},
      τ = .var name →
      τ' = .var name →
      EndLifetimes D Γ τ τ'
  | tuple : ∀ {τ τ' : Value} {τs τs' : List Value},
      τ = .tuple τs →
      τ' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        EndLifetimes D Γ τs[i] τs'[i]) →
      EndLifetimes D Γ τ τ'
  | adt : ∀ {τ τ' : Value} {T : String}
      {αs : List (Option Lifetime)} {τs τs' : List Value},
      τ = .adt T αs τs →
      τ' = .adt T (endLftArgs Γ αs) τs' →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), EndLifetimes D Γ τs[j] τs'[j]) →
      EndLifetimes D Γ τ τ'
  | cons : ∀ {τ τ' : Value} {T : String} {n : Nat}
      {τs τs' υs υs' : List Value},
      τ = .cons T n τs υs →
      τ' = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), EndLifetimes D Γ υs[k] υs'[k]) →
      EndLifetimes D Γ τ τ'
  | mutBorrowDead : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ_p τ_c τ'_p τ'_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow none τ'_p τ'_c →
      LftDead Γ α →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_c τ'_c →
      EndLifetimes D Γ τ τ'
  | mutBorrowLive : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ_p τ_c τ'_p τ'_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow α τ'_p τ'_c →
      LftLiveNonempty Γ α →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_c τ'_c →
      EndLifetimes D Γ τ τ'
  | shrBorrowDead : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow none τ'₀ →
      LftDead Γ α →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | shrBorrowLive : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow α τ'₀ →
      LftLiveNonempty Γ α →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | mutLoanDead : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan none τ'₀ →
      LftDead Γ α →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | mutLoanLive : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan α τ'₀ →
      LftLiveNonempty Γ α →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | shrLoanDead : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan none τ'₀ →
      LftDead Γ α →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | shrLoanLive : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan α τ'₀ →
      LftLiveNonempty Γ α →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | resBorrow : ∀ {τ τ' τ_p τ'_p τ_f τ'_f : Value}
      {α α' β β' : Option Lifetime},
      τ = .resBorrow α τ_p β τ_f →
      τ' = .resBorrow α' τ'_p β' τ'_f →
      α' = (if LftDead Γ α then none else α) →
      β' = (if LftDead Γ β then none else β) →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_f τ'_f →
      EndLifetimes D Γ τ τ'
  | resLoan : ∀ {τ τ' τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
      {α α' β β' : Option Lifetime},
      τ = .resLoan α τ_p τ_c β τ_f →
      τ' = .resLoan α' τ'_p τ'_c β' τ'_f →
      α' = (if LftDead Γ α then none else α) →
      β' = (if LftDead Γ β then none else β) →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_c τ'_c →
      EndLifetimes D Γ τ_f τ'_f →
      EndLifetimes D Γ τ τ'
  | box : ∀ {τ τ' τ₀ τ'₀ : Value},
      τ = .box τ₀ →
      τ' = .box τ'₀ →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  /-- End-Bottom: a bottom's annotation is only a memory-layout witness, so
      ending may replace it by any compatible type — in particular by the one
      obtained by normalizing its dead lifetimes. -/
  | bot : ∀ {τ τ' τ₀ τ'₀ : Value},
      τ = .bot τ₀ →
      τ' = .bot τ'₀ →
      Compat D τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | symbolic : ∀ {τ τ' : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      τ = .symbolic s τ_lit →
      τ' = .symbolic s τ_lit →
      EndLifetimes D Γ τ τ'
  | ifThenElse : ∀ {τ τ' τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId},
      τ = .ifThenElse s τ₀ τ₁ →
      τ' = .ifThenElse s τ'₀ τ'₁ →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ₁ τ'₁ →
      EndLifetimes D Γ τ τ'

/-- Strong lifetime ending removes dead loans and replaces dead borrows with
    compatible bottom values. -/
@[rules "BC strong lifetime-ending rules", "StrongEnd", typst "jstrongend" [true, true, true, true]]
inductive Value.StrongEndLifetimes (D : DeclCtx) (Γ : LftCtx) :
    Value → Value → Prop where
  | lit : ∀ {τ τ' : Value} {l : Literal.Ty},
      τ = .lit l →
      τ' = .lit l →
      StrongEndLifetimes D Γ τ τ'
  | var : ∀ {τ τ' : Value} {name : String},
      τ = .var name →
      τ' = .var name →
      StrongEndLifetimes D Γ τ τ'
  | tuple : ∀ {τ τ' : Value} {τs τs' : List Value},
      τ = .tuple τs →
      τ' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        StrongEndLifetimes D Γ
          τs[i]
          τs'[i]) →
      StrongEndLifetimes D Γ τ τ'
  | box : ∀ {τ τ' τ₀ τ'₀ : Value},
      τ = .box τ₀ →
      τ' = .box τ'₀ →
      StrongEndLifetimes D Γ τ₀ τ'₀ →
      StrongEndLifetimes D Γ τ τ'
  | adt : ∀ {τ τ' : Value} {T : String}
      {αs : List (Option Lifetime)} {τs τs' : List Value},
      τ = .adt T αs τs →
      τ' = .adt T (endLftArgs Γ αs) τs' →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), StrongEndLifetimes D Γ τs[j] τs'[j]) →
      StrongEndLifetimes D Γ τ τ'
  | cons : ∀ {τ τ' : Value} {T : String} {n : Nat}
      {τs τs' υs υs' : List Value},
      τ = .cons T n τs υs →
      τ' = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), StrongEndLifetimes D Γ υs[k] υs'[k]) →
      StrongEndLifetimes D Γ τ τ'
  | mutBorrowDead : ∀ {τ τ' τ_p τ_c τ_b : Value}
      {α : Option Lifetime},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .bot τ_b →
      LftDead Γ α →
      Compat D τ_b (.mutBorrow α τ_p τ_c) →
      StrongEndLifetimes D Γ τ τ'
  | mutBorrowLive : ∀ {τ τ' τ_p τ_c τ'_p τ'_c : Value}
      {α : Option Lifetime},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow α τ'_p τ'_c →
      LftLiveNonempty Γ α →
      StrongEndLifetimes D Γ τ_p τ'_p →
      StrongEndLifetimes D Γ τ_c τ'_c →
      StrongEndLifetimes D Γ τ τ'
  | shrBorrowDead : ∀ {τ τ' τ₀ τ_b : Value}
      {α : Option Lifetime},
      τ = .shrBorrow α τ₀ →
      τ' = .bot τ_b →
      LftDead Γ α →
      Compat D τ_b (.shrBorrow α τ₀) →
      StrongEndLifetimes D Γ τ τ'
  | shrBorrowLive : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow α τ'₀ →
      LftLiveNonempty Γ α →
      StrongEndLifetimes D Γ τ₀ τ'₀ →
      StrongEndLifetimes D Γ τ τ'
  | mutLoanDead : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .mutLoan α τ₀ →
      τ' = τ'₀ →
      LftDead Γ α →
      StrongEndLifetimes D Γ τ₀ τ'₀ →
      StrongEndLifetimes D Γ τ τ'
  | mutLoanLive : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan α τ'₀ →
      LftLiveNonempty Γ α →
      StrongEndLifetimes D Γ τ₀ τ'₀ →
      StrongEndLifetimes D Γ τ τ'
  | shrLoanDead : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .shrLoan α τ₀ →
      τ' = τ'₀ →
      LftDead Γ α →
      StrongEndLifetimes D Γ τ₀ τ'₀ →
      StrongEndLifetimes D Γ τ τ'
  | shrLoanLive : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan α τ'₀ →
      LftLiveNonempty Γ α →
      StrongEndLifetimes D Γ τ₀ τ'₀ →
      StrongEndLifetimes D Γ τ τ'
  | resBorrowActivate : ∀ {τ τ' τ_p τ_f : Value} {α β : Option Lifetime},
      τ = .resBorrow α τ_p β τ_f →
      LftDead Γ α →
      StrongEndLifetimes D Γ (.mutBorrow β τ_f τ_p) τ' →
      StrongEndLifetimes D Γ τ τ'
  | resBorrowLive : ∀ {τ τ' τ_p τ'_p τ_f τ'_f : Value}
      {α β : Option Lifetime},
      τ = .resBorrow α τ_p β τ_f →
      τ' = .resBorrow α τ'_p β τ'_f →
      LftLiveNonempty Γ α →
      StrongEndLifetimes D Γ τ_p τ'_p →
      StrongEndLifetimes D Γ τ_f τ'_f →
      StrongEndLifetimes D Γ τ τ'
  | resLoanActivate : ∀ {τ τ' τ_p τ_c τ_f : Value} {α β : Option Lifetime},
      τ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      StrongEndLifetimes D Γ (.mutLoan β τ_f) τ' →
      StrongEndLifetimes D Γ τ τ'
  | resLoanLive : ∀ {τ τ' τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
      {α β : Option Lifetime},
      τ = .resLoan α τ_p τ_c β τ_f →
      τ' = .resLoan α τ'_p τ'_c β τ'_f →
      LftLiveNonempty Γ α →
      StrongEndLifetimes D Γ τ_p τ'_p →
      StrongEndLifetimes D Γ τ_c τ'_c →
      StrongEndLifetimes D Γ τ_f τ'_f →
      StrongEndLifetimes D Γ τ τ'
  /-- StrongEnd-Bottom: as for `End-Bottom`, the annotation may be replaced by
      any compatible type. -/
  | bot : ∀ {τ τ' τ_b τ'_b : Value},
      τ = .bot τ_b →
      τ' = .bot τ'_b →
      Compat D τ_b τ'_b →
      StrongEndLifetimes D Γ τ τ'
  | symbolic : ∀ {τ τ' : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      τ = .symbolic s τ_lit →
      τ' = .symbolic s τ_lit →
      StrongEndLifetimes D Γ τ τ'
  | ifThenElse : ∀ {τ τ' τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId},
      τ = .ifThenElse s τ₀ τ₁ →
      τ' = .ifThenElse s τ'₀ τ'₁ →
      StrongEndLifetimes D Γ τ₀ τ'₀ →
      StrongEndLifetimes D Γ τ₁ τ'₁ →
      StrongEndLifetimes D Γ τ τ'

@[typst "jend" [true, true, true, true]]
def Env.EndLifetimes (D : DeclCtx) (Γ : LftCtx)
    (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Γ p.2 p'.2)
    Ω.bindings Ω'.bindings

@[typst "jstrongend" [true, true, true, true]]
def Env.StrongEndLifetimes (D : DeclCtx) (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' =>
      p.1 = p'.1 ∧ Value.StrongEndLifetimes D Γ p.2 p'.2)
    Ω.bindings Ω'.bindings

/-- `adt_lft_pending(Γ, α?⃗)`: at least one direct lifetime argument of an ADT
    is dead in `Γ`, including the empty lifetime. Regular endability then
    requires whole-ADT forgettability; otherwise it checks endability of the
    forget-selected type arguments. This also guards `AdtLftOk` for strong
    endability.

    The bound `i < α?⃗.length` is load-bearing: an out-of-range lookup defaults
    to `∅`, so an unbounded existential would be satisfied by every ADT. -/
@[typst "padtlftpending" [true, true] false]
def AdtLftPending (Γ : LftCtx)
    (αs : List (Option Lifetime)) : Prop :=
  ∃ i, ∃ _ : i < αs.length, LftDead Γ αs[i]

noncomputable instance (Γ : LftCtx) (αs : List (Option Lifetime)) :
    Decidable (AdtLftPending Γ αs) := Classical.propDecidable _

/-- `adt_lft_ok(𝒟, Γ, T⟨α?⃗, τ⃗⟩)`: ending the lifetime arguments of the ADT
    that are dead in `Γ` is compatible with the lifetime constraints
    declared by the ADT. Used by strong endability, not regular endability.

    The supplied context is already the target context. The declaration lookup
    is unconditional; constraint entailment is required only when a direct
    argument is dead. Unlike `AdtLftForgettable`, this predicate reads the
    constraints at the supplied arguments, not variance-compatible witnesses.
    The guard leaves frozen arguments unconstrained when none has to end. -/
@[typst "padtlftok" [true, true, true, true, true] false]
def AdtLftOk (D : DeclCtx) (Γ : LftCtx)
    (T : String) (αs : List (Option Lifetime)) (_τs : List Value) : Prop :=
  ∃ T_d, D.HasTypeDecl T T_d ∧
    (AdtLftPending Γ αs →
      ∀ c ∈ T_d.lifetimeConstraints,
        LftLe Γ (T_d.lftArg αs c.shorter)
          (T_d.lftArg αs c.longer))

/-- `polarity_ok(variance, p, q)`: the polarities `q` at which a `variance`
    position sitting inside a `p`-position has to be checked. A covariant
    position keeps the polarity, a contravariant one reverses it, and an
    invariant one has to be checked at both. -/
@[typst "ppolarityok" [true, true, true] false,
  equations "Polarity of a position inside a variance"]
def Variance.PolarityOk : (v : Variance) → (p q : Polarity) → Prop
  | .covariant, p, q => q = p
  | .contravariant, p, q => q = p.flip
  | .invariant, _, _ => True

/-- Recursive strong endability of a BC value in the supplied target context,
    tracking the polarity of the current position. -/
@[typst "pstrongendable" [true, true, true, true, true] false,
  equations "Strong endability of a BC type"]
def Value.StrongEndable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (p : Polarity) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs =>
      ∀ τ ∈ τs, τ.StrongEndable D Δ Γ p
  /- A mutable borrow that is being ended is replaced by a bottom, so nothing
     below it is ever used and the recursion stops. What is required instead is
     that the borrow be forgettable in `Γ` — that is exactly what
     makes the regularly ended borrow a subtype of that bottom. Only positive
     polarity is constrained: at negative polarity the goal is
     `⊥ ≤ &∅ mut (τ'_p | τ'_c)`, which `Subtype-MutableBorrow-Dead-Right`
     discharges without it, since `⊥` is forgettable, `∅` is dead, and both
     compatibility premises follow from well-formedness. -/
  | .mutBorrow α τ_p τ_c =>
      if LftDead Γ α then
        p = .positive →
          Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c)
      else
        τ_p.StrongEndable D Δ Γ p.flip ∧
        τ_c.StrongEndable D Δ Γ p
  | .shrBorrow α τ =>
      LftLiveNonempty Γ α → τ.StrongEndable D Δ Γ p
  | .mutLoan _ τ => τ.StrongEndable D Δ Γ p
  | .shrLoan _ τ => τ.StrongEndable D Δ Γ p
  | .resBorrow α τ_p β τ_f =>
      LftLe Γ α β ∧ if LftDead Γ α then
        if LftDead Γ β then
          p = .positive → Forgettable D Δ Γ ∅ false (.mutBorrow β τ_f τ_p)
        else
          τ_f.StrongEndable D Δ Γ p.flip ∧ τ_p.StrongEndable D Δ Γ p
      else
        τ_p.StrongEndable D Δ Γ p ∧ τ_f.StrongEndable D Δ Γ p.flip
  | .resLoan α τ_p τ_c β τ_f =>
      LftLe Γ α β ∧ if LftDead Γ α then
        (p = .positive → Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c)) ∧
          τ_f.StrongEndable D Δ Γ p
      else
        τ_p.StrongEndable D Δ Γ p.flip ∧
          τ_c.StrongEndable D Δ Γ p ∧ τ_f.StrongEndable D Δ Γ p
  | .box τ => τ.StrongEndable D Δ Γ p
  | .adt T αs τs =>
      AdtLftOk D Γ T αs τs ∧
        ∃ T_d, D.HasTypeDecl T T_d ∧
          (∀ j (hj : j < τs.length) (q : Polarity),
            (T_d.tyVarVariance j).PolarityOk p q →
            τs[j].StrongEndable D Δ Γ q)
  | .cons _ _ _ υs => ∀ υ ∈ υs, υ.StrongEndable D Δ Γ p
  | .bot _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ =>
      τ₀.StrongEndable D Δ Γ p ∧ τ₁.StrongEndable D Δ Γ p
termination_by τ => sizeOf τ
decreasing_by
  all_goals
    first
      | (have hmem := List.sizeOf_lt_of_mem (by assumption)
         simp only [Value.tuple.sizeOf_spec, Value.cons.sizeOf_spec]
         omega)
      | (have hmem := List.sizeOf_lt_of_mem (List.getElem_mem (by assumption))
         simp only [Value.adt.sizeOf_spec]
         omega)
      | (simp only [Value.mutBorrow.sizeOf_spec, Value.shrBorrow.sizeOf_spec, Value.mutLoan.sizeOf_spec,
           Value.shrLoan.sizeOf_spec, Value.box.sizeOf_spec,
           Value.resLoan.sizeOf_spec, Value.resBorrow.sizeOf_spec,
           Value.ifThenElse.sizeOf_spec]
         omega)

/-- Pointwise strong endability of a BC environment, at positive polarity. -/
@[typst "pstrongendableenv" [true, true, true, true] false]
def Env.StrongEndable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) : Prop :=
  Ω.bindings.Forall (fun p => p.2.StrongEndable D Δ Γ .positive)

/-- Killing the seeds does not kill any frozen lifetime. The seeds need not
    themselves be live or downward closed. -/
@[typst "pendablelifetimectx" [true, true] false]
def EndableLifetimeCtx (Γ : LftCtx) (Alpha : Finset Lifetime) : Prop :=
  ¬ ∃ α, α ∈ Γ.frozen ∧ LftDead (Γ.killSet Alpha) (some α)

mutual

/-- Recursive endability of a BC value in the supplied target context.
    To end a seed set `Alpha`, callers supply `Γ.killSet Alpha`.
    Mutable-borrow current types are always traversed; their give-back
    obligations are checked when the borrow is dead. An ADT with a dead direct
    lifetime argument must be forgettable outside an indirection; otherwise
    its forget-selected type arguments must be endable. -/
@[typst "pendable" [true, true, true, true] false]
def Value.Endable
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => Values.EndableAll D Δ Γ τs
  /- The recursion into `τ_c` is *unconditional*: skipping it for a borrow that
     is being ended would let an obligation nested inside the current type
     escape the check, which is what breaks preservation of forgettability and
     subtyping under lifetime ending. -/
  | .mutBorrow α τ_p τ_c =>
      (LftDead Γ α → Subtype D Δ Γ ∅ τ_c τ_p) ∧
      τ_c.Endable D Δ Γ
  | .shrBorrow _ _ => True
  | .mutLoan _ τ => τ.Endable D Δ Γ
  | .shrLoan _ τ => τ.Endable D Δ Γ
  | .resBorrow _ τ_p β τ_f =>
      τ_p.Endable D Δ Γ ∧ (LftDead Γ β → Subtype D Δ Γ ∅ τ_p τ_f)
  | .resLoan α τ_p τ_c _ τ_f =>
      τ_c.Endable D Δ Γ ∧ τ_f.Endable D Δ Γ ∧
        (LftDead Γ α → Subtype D Δ Γ ∅
          (.mutBorrow α τ_p τ_c) (.bot (.mutBorrow α τ_p τ_c)))
  | .box τ => τ.Endable D Δ Γ
  | .adt T αs τs =>
      ∃ T_d, D.HasTypeDecl T T_d ∧
        if AdtLftPending Γ αs then
          Forgettable D Δ Γ ∅ false (.adt T αs τs)
        else
          Values.EndableSel D Δ Γ τs T_d.forget
  | .cons _ _ _ υs => Values.EndableAll D Δ Γ υs
  | .bot _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.Endable D Δ Γ ∧ τ₁.Endable D Δ Γ

def Values.EndableAll
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    List Value → Prop
  | [] => True
  | τ :: τs => τ.Endable D Δ Γ ∧ Values.EndableAll D Δ Γ τs

/-- Endability of the type parameters selected by a forget clause. The two
    lists are walked in lockstep; surplus type parameters impose no condition,
    as for `Values.isMoveableSel`. -/
def Values.EndableSel
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    List Value → List Bool → Prop
  | [], _ => True
  | _ :: _, [] => True
  | τ :: τs, b :: bs =>
      (b = true → τ.Endable D Δ Γ) ∧
        Values.EndableSel D Δ Γ τs bs

end

abbrev Values.Endable
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (τs : List Value) : Prop :=
  ∀ τ ∈ τs, τ.Endable D Δ Γ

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

/-- The reorganization judgement without reflexivity and transivity - see `Reorg` below for the full judgement -/
@[rules "BC reorganization rules (without reflexivity and transitivity)", "Reorg",
  typst "jreorg" [true, true, true, true, true, true]]
inductive DirectReorg (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop where
  | endLifetimes : ∀ {Alpha : Finset Lifetime},
      EndableLifetimeCtx Γ Alpha →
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
attribute [docRule "ReservedBorrow-Live"] Value.StrongEndLifetimes.resBorrowLive
attribute [docRule "ReservedLoan-Activate"] Value.StrongEndLifetimes.resLoanActivate
attribute [docRule "ReservedLoan-Live"] Value.StrongEndLifetimes.resLoanLive
attribute [docRule "Bottom"] Value.StrongEndLifetimes.bot
attribute [docRule "Adt"] Value.StrongEndLifetimes.adt
attribute [docRule "Cons"] Value.StrongEndLifetimes.cons
attribute [docRule "Symbolic"] Value.StrongEndLifetimes.symbolic
attribute [docRule "IfThenElse"] Value.StrongEndLifetimes.ifThenElse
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
