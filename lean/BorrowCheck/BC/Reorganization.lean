import BorrowCheck.BC.Path
import BorrowCheck.BC.Subtyping
import BorrowCheck.BC.EvalRvalue
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.BC

/-- Membership of an optional lifetime in a set means that it is non-empty and
    its contained lifetime belongs to the set. -/
@[typst "jlftmem"]
def LftMem (α : Option Lifetime) (Alpha : Finset Lifetime) : Prop :=
  match α with
  | none => False
  | some β => β ∈ Alpha

instance (α : Option Lifetime) (Alpha : Finset Lifetime) :
    Decidable (LftMem α Alpha) := by
  cases α with
  | none =>
      change Decidable False
      exact isFalse id
  | some β =>
      change Decidable (β ∈ Alpha)
      exact inferInstance

def LftConstraint.mentions (c : LftConstraint)
    (Alpha : Finset Lifetime) : Prop :=
  c.shorter ∈ Alpha ∨ c.longer ∈ Alpha

def LftConstraint.substLifetimes
    (σ : Lifetime → Lifetime) (c : LftConstraint) : LftConstraint :=
  ⟨σ c.shorter, σ c.longer⟩

@[typst "lsubst" [true, true] false]
def LftCtx.substLifetimes
    (σ : Lifetime → Lifetime) (Γ : LftCtx) : LftCtx :=
  { live := σ '' Γ.live
    frozen := σ '' Γ.frozen
    constraints := LftConstraint.substLifetimes σ '' Γ.constraints }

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
  | .box τ => .box (τ.substLifetimes σ)
  | .bot τ => .bot (τ.substLifetimes σ)

@[typst "lsubst" [true, true] false]
def Env.substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) : Env :=
  { bindings := Ω.bindings.map
      (fun (x, τ) => (x, τ.substLifetimes σ)) }

/-- Kill `Alpha` and discard constraints mentioning an ended lifetime. -/
@[typst "lend" [true, true] false]
def LftCtx.endLifetimes (Γ : LftCtx) (Alpha : Finset Lifetime) : LftCtx :=
  { Γ.killSet Alpha with
    constraints := Γ.constraints \ { c | c.mentions Alpha } }

def Value.noLifetimeFor (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => ∀ τ ∈ τs, τ.noLifetimeFor Alpha
  | .mutBorrow α τ_p τ_c =>
      ¬ LftMem α Alpha ∧
        τ_p.noLifetimeFor Alpha ∧ τ_c.noLifetimeFor Alpha
  | .shrBorrow α τ => ¬ LftMem α Alpha ∧ τ.noLifetimeFor Alpha
  | .mutLoan α τ => ¬ LftMem α Alpha ∧ τ.noLifetimeFor Alpha
  | .shrLoan α τ => ¬ LftMem α Alpha ∧ τ.noLifetimeFor Alpha
  | .box τ => τ.noLifetimeFor Alpha
  | .bot _ => True

@[rules "BC lifetime-ending rules", "End", typst "jend" [true, true]]
inductive Value.EndLifetimes (Alpha : Finset Lifetime) :
    Value → Value → Prop where
  | lit : ∀ {τ τ' : Value} {l : Literal.Ty},
      τ = .lit l →
      τ' = .lit l →
      EndLifetimes Alpha τ τ'
  | var : ∀ {τ τ' : Value} {name : String},
      τ = .var name →
      τ' = .var name →
      EndLifetimes Alpha τ τ'
  | tuple : ∀ {τ τ' : Value} {τs τs' : List Value},
      τ = .tuple τs →
      τ' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        EndLifetimes Alpha τs[i] τs'[i]) →
      EndLifetimes Alpha τ τ'
  | mutBorrowDead : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ_p τ_c τ'_p τ'_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow none τ'_p τ'_c →
      LftMem α Alpha →
      EndLifetimes Alpha τ_p τ'_p →
      EndLifetimes Alpha τ_c τ'_c →
      EndLifetimes Alpha τ τ'
  | mutBorrowLive : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ_p τ_c τ'_p τ'_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow α τ'_p τ'_c →
      ¬ LftMem α Alpha →
      EndLifetimes Alpha τ_p τ'_p →
      EndLifetimes Alpha τ_c τ'_c →
      EndLifetimes Alpha τ τ'
  | shrBorrowDead : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow none τ'₀ →
      LftMem α Alpha →
      EndLifetimes Alpha τ₀ τ'₀ →
      EndLifetimes Alpha τ τ'
  | shrBorrowLive : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow α τ'₀ →
      ¬ LftMem α Alpha →
      EndLifetimes Alpha τ₀ τ'₀ →
      EndLifetimes Alpha τ τ'
  | mutLoanDead : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan none τ'₀ →
      LftMem α Alpha →
      EndLifetimes Alpha τ₀ τ'₀ →
      EndLifetimes Alpha τ τ'
  | mutLoanLive : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan α τ'₀ →
      ¬ LftMem α Alpha →
      EndLifetimes Alpha τ₀ τ'₀ →
      EndLifetimes Alpha τ τ'
  | shrLoanDead : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan none τ'₀ →
      LftMem α Alpha →
      EndLifetimes Alpha τ₀ τ'₀ →
      EndLifetimes Alpha τ τ'
  | shrLoanLive : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan α τ'₀ →
      ¬ LftMem α Alpha →
      EndLifetimes Alpha τ₀ τ'₀ →
      EndLifetimes Alpha τ τ'
  | box : ∀ {τ τ' τ₀ τ'₀ : Value},
      τ = .box τ₀ →
      τ' = .box τ'₀ →
      EndLifetimes Alpha τ₀ τ'₀ →
      EndLifetimes Alpha τ τ'
  | bot : ∀ {τ τ' τ₀ : Value},
      τ = .bot τ₀ →
      τ' = .bot τ₀ →
      EndLifetimes Alpha τ τ'

/-- Strong lifetime ending removes dead loans and replaces dead borrows with
    compatible bottom values. -/
@[rules "BC strong lifetime-ending rules", "StrongEnd", typst "jstrongend" [true, true, true]]
inductive Value.StrongEndLifetimes (Alpha : Finset Lifetime) :
    Value → Value → Prop where
  | lit : ∀ {τ τ' : Value} {l : Literal.Ty},
      τ = .lit l →
      τ' = .lit l →
      StrongEndLifetimes Alpha τ τ'
  | var : ∀ {τ τ' : Value} {name : String},
      τ = .var name →
      τ' = .var name →
      StrongEndLifetimes Alpha τ τ'
  | tuple : ∀ {τ τ' : Value} {τs τs' : List Value},
      τ = .tuple τs →
      τ' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        StrongEndLifetimes Alpha
          τs[i]
          τs'[i]) →
      StrongEndLifetimes Alpha τ τ'
  | box : ∀ {τ τ' τ₀ τ'₀ : Value},
      τ = .box τ₀ →
      τ' = .box τ'₀ →
      StrongEndLifetimes Alpha τ₀ τ'₀ →
      StrongEndLifetimes Alpha τ τ'
  | mutBorrowDead : ∀ {τ τ' τ_p τ_c τ_b : Value}
      {α : Option Lifetime},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .bot τ_b →
      (α = none ∨ LftMem α Alpha) →
      Compat τ_b (.mutBorrow α τ_p τ_c) →
      StrongEndLifetimes Alpha τ τ'
  | mutBorrowLive : ∀ {τ τ' τ_p τ_c τ'_p τ'_c : Value}
      {α : Option Lifetime},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow α τ'_p τ'_c →
      α ≠ none →
      ¬ LftMem α Alpha →
      StrongEndLifetimes Alpha τ_p τ'_p →
      StrongEndLifetimes Alpha τ_c τ'_c →
      StrongEndLifetimes Alpha τ τ'
  | shrBorrowDead : ∀ {τ τ' τ₀ τ_b : Value}
      {α : Option Lifetime},
      τ = .shrBorrow α τ₀ →
      τ' = .bot τ_b →
      (α = none ∨ LftMem α Alpha) →
      Compat τ_b (.shrBorrow α τ₀) →
      StrongEndLifetimes Alpha τ τ'
  | shrBorrowLive : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow α τ'₀ →
      α ≠ none →
      ¬ LftMem α Alpha →
      StrongEndLifetimes Alpha τ₀ τ'₀ →
      StrongEndLifetimes Alpha τ τ'
  | mutLoanDead : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .mutLoan α τ₀ →
      τ' = τ'₀ →
      (α = none ∨ LftMem α Alpha) →
      StrongEndLifetimes Alpha τ₀ τ'₀ →
      StrongEndLifetimes Alpha τ τ'
  | mutLoanLive : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan α τ'₀ →
      α ≠ none →
      ¬ LftMem α Alpha →
      StrongEndLifetimes Alpha τ₀ τ'₀ →
      StrongEndLifetimes Alpha τ τ'
  | shrLoanDead : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .shrLoan α τ₀ →
      τ' = τ'₀ →
      (α = none ∨ LftMem α Alpha) →
      StrongEndLifetimes Alpha τ₀ τ'₀ →
      StrongEndLifetimes Alpha τ τ'
  | shrLoanLive : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan α τ'₀ →
      α ≠ none →
      ¬ LftMem α Alpha →
      StrongEndLifetimes Alpha τ₀ τ'₀ →
      StrongEndLifetimes Alpha τ τ'
  | bot : ∀ {τ τ' τ_b : Value},
      τ = .bot τ_b →
      τ' = .bot τ_b →
      StrongEndLifetimes Alpha τ τ'

@[typst "jend" [true, true, true]]
def Env.EndLifetimes (Alpha : Finset Lifetime) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes Alpha p.2 p'.2)
    Ω.bindings Ω'.bindings

@[typst "jstrongend" [true, true, true]]
def Env.StrongEndLifetimes (Alpha : Finset Lifetime) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' =>
      p.1 = p'.1 ∧ Value.StrongEndLifetimes Alpha p.2 p'.2)
    Ω.bindings Ω'.bindings

def Value.WellFormed : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => ∀ τ ∈ τs, τ.WellFormed
  | .mutBorrow _ τ_p τ_c =>
      Compat τ_p τ_c ∧ τ_p.WellFormed ∧ τ_c.WellFormed
  | .shrBorrow _ τ => τ.WellFormed
  | .mutLoan _ τ => τ.WellFormed
  | .shrLoan _ τ => τ.WellFormed
  | .box τ => τ.WellFormed
  | .bot _ => True

abbrev Values.WellFormed (τs : List Value) : Prop :=
  ∀ τ ∈ τs, τ.WellFormed

def Env.WellFormed (Ω : Env) : Prop :=
  Ω.bindings.Forall (fun p => p.2.WellFormed)

def Value.StrongEndable (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (positive : Bool) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs =>
      ∀ τ ∈ τs, τ.StrongEndable Δ Γ Alpha positive
  | .mutBorrow α τ_p τ_c =>
      if α = none ∨ LftMem α Alpha then
        if positive then Subtype Δ (Γ.kill α) τ_c τ_p else True
      else
        τ_p.StrongEndable Δ Γ Alpha (!positive) ∧
        τ_c.StrongEndable Δ Γ Alpha positive
  | .shrBorrow _ _ => True
  | .mutLoan _ τ => τ.StrongEndable Δ Γ Alpha positive
  | .shrLoan _ τ => τ.StrongEndable Δ Γ Alpha positive
  | .box τ => τ.StrongEndable Δ Γ Alpha positive
  | .bot _ => True

def Env.StrongEndable (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) : Prop :=
  Ω.bindings.Forall (fun p => p.2.StrongEndable Δ Γ Alpha true)

def Value.isBorrowFor (Alpha : Finset Lifetime) : Value → Prop
  | .mutBorrow α _ _ => LftMem α Alpha
  | .shrBorrow α _ => LftMem α Alpha
  | _ => False

@[typst "pisendlftgroup"]
def IsEndableLftGroup (Γ : LftCtx) (Alpha : Finset Lifetime) : Prop :=
  (∀ α ∈ Alpha, LftLive Γ α) ∧
  (∀ α ∈ Alpha, α ∉ Γ.frozen) ∧
  (∀ α ∈ Alpha, ∀ β, LftLe Γ (some β) (some α) →
    LftDead Γ (some β) ∨ β ∈ Alpha)

def LftCtx.WellFormed (Γ : LftCtx) : Prop :=
  ∀ c ∈ Γ.constraints,
    LftLive Γ c.shorter ∧ LftLive Γ c.longer

/-- Recursive endability of a BC value. Pending mutable borrows are checked
    directly; other mutable borrows recurse into their current type. -/
@[typst "pendable" [true, true, true, true] false]
def Value.Endable
    (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => ∀ τ ∈ τs, τ.Endable Δ Γ Alpha
  | .mutBorrow α τ_p τ_c =>
      if α = none ∨ LftMem α Alpha then
        Subtype Δ (Γ.killSet Alpha) τ_c τ_p
      else
        τ_c.Endable Δ Γ Alpha
  | .shrBorrow _ _ => True
  | .mutLoan _ τ => τ.Endable Δ Γ Alpha
  | .shrLoan _ τ => τ.Endable Δ Γ Alpha
  | .box τ => τ.Endable Δ Γ Alpha
  | .bot _ => True

abbrev Values.Endable
    (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (τs : List Value) : Prop :=
  ∀ τ ∈ τs, τ.Endable Δ Γ Alpha

/-- Pointwise recursive endability of a BC environment. -/
@[typst "pendable" [true, true, true, true] false]
def Endable (Δ : TyVarCtx) (Γ : LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.Endable Δ Γ Alpha

@[typst "jsubenv" [true, true, true, true]]
def EnvSubtype (Δ : TyVarCtx) (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Subtype Δ Γ p.2 p'.2)
    Ω.bindings Ω'.bindings

@[typst "jalllive" [true, true]]
def Env.AllLive (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, Value.AllLive Γ p.2

@[typst "pfresh"]
def LftCtx.fresh (Γ : LftCtx) (α : Lifetime) : Prop :=
  α ∉ Γ.live ∧ α ∉ Γ.frozen ∧
  ∀ c ∈ Γ.constraints,
    c.shorter ≠ α ∧ c.longer ≠ α

@[typst "laddlive" [true, true] false]
def LftCtx.addLive (Γ : LftCtx) (α : Lifetime) : LftCtx :=
  { Γ with live := insert α Γ.live }

@[typst "laddconstraint" [true, true] false]
def LftCtx.addConstraint (Γ : LftCtx) (c : LftConstraint) : LftCtx :=
  { Γ with constraints := insert c Γ.constraints }

@[typst "lremoveconstraint" [true, true] false]
def LftCtx.removeConstraint (Γ : LftCtx) (c : LftConstraint) : LftCtx :=
  { Γ with constraints := Γ.constraints \ {c} }

/-- The reorganization judgement without reflexivity and transivity - see `Reorg` below for the full judgement -/
@[rules "BC reorganization rules (without reflexivity and transitivity)", "Reorg", typst "jreorg" [true, true, true, true, true]]
inductive DirectReorg (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop where
  | subtype :
      Γ' = Γ →
      EnvSubtype Δ Γ Ω Ω' →
      Env.AllLive Γ Ω' →
      DirectReorg Δ Γ Ω Γ' Ω'
  | freshLifetime : ∀ {α : Lifetime},
      Γ.fresh α →
      Γ' = Γ.addLive α →
      Ω' = Ω →
      DirectReorg Δ Γ Ω Γ' Ω'
  | addConstraint : ∀ {α β : Lifetime},
      LftLive Γ α →
      LftLive Γ β →
      Γ' = Γ.addConstraint ⟨α, β⟩ →
      Ω' = Ω →
      DirectReorg Δ Γ Ω Γ' Ω'
  | substLifetimes : ∀ {σ : Lifetime → Lifetime},
      Function.Injective σ →
      (∀ α ∈ Γ.frozen, σ α = α) →
      LftCtx.substLifetimes σ Γ = Γ' →
      Env.substLifetimes σ Ω = Ω' →
      DirectReorg Δ Γ Ω Γ' Ω'
  | endLifetimes : ∀ {Alpha : Finset Lifetime},
      IsEndableLftGroup Γ Alpha →
      Endable Δ Γ Alpha Ω →
      Env.EndLifetimes Alpha Ω Ω' →
      Γ' = Γ.endLifetimes Alpha →
      DirectReorg Δ Γ Ω Γ' Ω'

def Reorg (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop :=
  Relation.ReflTransGen
    (fun s t : LftCtx × Env => DirectReorg Δ s.1 s.2 t.1 t.2)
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
attribute [docRule "Bottom"] Value.EndLifetimes.bot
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
attribute [docRule "Bottom"] Value.StrongEndLifetimes.bot
attribute [docRule "EndLifetimes"] DirectReorg.endLifetimes
attribute [docKeepEqualities] DirectReorg.endLifetimes
attribute [docRule "Subtype"] DirectReorg.subtype
attribute [docRule "FreshLifetime"] DirectReorg.freshLifetime
attribute [docRule "AddConstraint"] DirectReorg.addConstraint
attribute [docRule "SubstLifetimes"] DirectReorg.substLifetimes

end BorrowCheck.BC
