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
  | .pair τ₀ τ₁ =>
      .pair (τ₀.substLifetimes σ) (τ₁.substLifetimes σ)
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
  | .pair τ₀ τ₁ => τ₀.noLifetimeFor Alpha ∧ τ₁.noLifetimeFor Alpha
  | .mutBorrow α τ_p τ_c =>
      ¬ LftMem α Alpha ∧
        τ_p.noLifetimeFor Alpha ∧ τ_c.noLifetimeFor Alpha
  | .shrBorrow α τ => ¬ LftMem α Alpha ∧ τ.noLifetimeFor Alpha
  | .mutLoan α τ => ¬ LftMem α Alpha ∧ τ.noLifetimeFor Alpha
  | .shrLoan α τ => ¬ LftMem α Alpha ∧ τ.noLifetimeFor Alpha
  | .box τ => τ.noLifetimeFor Alpha
  | .bot _ => True

@[rules "BC lifetime-ending rules", "End", typst "jend" [true, true, true]]
def Value.EndLifetimes (Alpha : Finset Lifetime) :
    (τ : Value) → (τ' : Value) → Prop
  | .lit l, τ' => τ' = .lit l
  | .pair τ₀ τ₁, τ' =>
      ∃ τ'₀ τ'₁, τ' = .pair τ'₀ τ'₁ ∧
        τ₀.EndLifetimes Alpha τ'₀ ∧ τ₁.EndLifetimes Alpha τ'₁
  | .mutBorrow α τ_p τ_c, τ' =>
      if LftMem α Alpha then
        ∃ τ'_p τ'_c, τ' = .mutBorrow none τ'_p τ'_c ∧
          τ_p.EndLifetimes Alpha τ'_p ∧
          τ_c.EndLifetimes Alpha τ'_c
      else
        ∃ τ'_p τ'_c, τ' = .mutBorrow α τ'_p τ'_c ∧
          τ_p.EndLifetimes Alpha τ'_p ∧ τ_c.EndLifetimes Alpha τ'_c
  | .shrBorrow α τ, τ' =>
      if LftMem α Alpha then
        ∃ τ'₀, τ' = .shrBorrow none τ'₀ ∧
          τ.EndLifetimes Alpha τ'₀
      else
        ∃ τ'₀, τ' = .shrBorrow α τ'₀ ∧ τ.EndLifetimes Alpha τ'₀
  | .mutLoan α τ, τ' =>
      if LftMem α Alpha then
        ∃ τ'₀, τ' = .mutLoan none τ'₀ ∧
          τ.EndLifetimes Alpha τ'₀
      else
        ∃ τ'₀, τ' = .mutLoan α τ'₀ ∧
          τ.EndLifetimes Alpha τ'₀
  | .shrLoan α τ, τ' =>
      if LftMem α Alpha then
        ∃ τ'₀, τ' = .shrLoan none τ'₀ ∧
          τ.EndLifetimes Alpha τ'₀
      else
        ∃ τ'₀, τ' = .shrLoan α τ'₀ ∧
          τ.EndLifetimes Alpha τ'₀
  | .box τ, τ' =>
      ∃ τ'₀, τ' = .box τ'₀ ∧ τ.EndLifetimes Alpha τ'₀
  | .bot τ, τ' => τ' = .bot τ

/-- Strong lifetime ending removes dead loans and replaces dead borrows with
    compatible bottom values. -/
@[rules "BC strong lifetime-ending rules", "StrongEnd", typst "jstrongend" [true, true, true]]
inductive Value.StrongEndLifetimes (Alpha : Finset Lifetime) :
    Value → Value → Prop where
  | lit : ∀ {τ τ' : Value} {l : Literal.Ty},
      τ = .lit l →
      τ' = .lit l →
      StrongEndLifetimes Alpha τ τ'
  | pair : ∀ {τ τ' τ₀ τ₁ τ'₀ τ'₁ : Value},
      τ = .pair τ₀ τ₁ →
      τ' = .pair τ'₀ τ'₁ →
      StrongEndLifetimes Alpha τ₀ τ'₀ →
      StrongEndLifetimes Alpha τ₁ τ'₁ →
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

def Value.StrongForgettable (Γ : LftCtx) (track : Option Lifetime)
    (inside : Bool) : Value → Prop
  | .lit _ => True
  | .pair τ₀ τ₁ =>
      τ₀.StrongForgettable Γ track inside ∧
      τ₁.StrongForgettable Γ track inside
  | .mutBorrow β τ_p τ_c =>
      Subtype (Γ.kill β) τ_c τ_p ∧
      τ_p.StrongForgettable Γ β true ∧
      τ_c.StrongForgettable Γ β true
  | .shrBorrow _ _ => True
  | .mutLoan β τ =>
      τ.StrongForgettable Γ track inside ∧
      (inside = true ∨ LftDead Γ β)
  | .shrLoan β τ =>
      τ.StrongForgettable Γ track inside ∧
      (inside = true ∨ LftDead Γ β)
  | .box τ => τ.StrongForgettable Γ track inside
  | .bot _ => True

def Value.StrongEndable (Γ : LftCtx) (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ => True
  | .pair τ₀ τ₁ =>
      τ₀.StrongEndable Γ Alpha ∧ τ₁.StrongEndable Γ Alpha
  | .mutBorrow α τ_p τ_c =>
      τ_p.StrongEndable Γ Alpha ∧
      τ_c.StrongEndable Γ Alpha ∧
      ((α = none ∨ LftMem α Alpha) →
        StrongForgettable (Γ.killSet Alpha) none false
          (.mutBorrow α τ_p τ_c))
  | .shrBorrow _ _ => True
  | .mutLoan _ τ => τ.StrongEndable Γ Alpha
  | .shrLoan _ τ => τ.StrongEndable Γ Alpha
  | .box τ => τ.StrongEndable Γ Alpha
  | .bot _ => True

def Env.StrongEndable (Γ : LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) : Prop :=
  Ω.bindings.Forall (fun p => p.2.StrongEndable Γ Alpha)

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
@[typst "pallendable" [true, true, true] false]
def Value.AllEndable
    (Γ : LftCtx) (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ => True
  | .pair τ₀ τ₁ =>
      τ₀.AllEndable Γ Alpha ∧
      τ₁.AllEndable Γ Alpha
  | .mutBorrow α τ_p τ_c =>
      if α = none ∨ LftMem α Alpha then
        Subtype (Γ.killSet Alpha) τ_c τ_p
      else
        τ_c.AllEndable Γ Alpha
  | .shrBorrow _ _ => True
  | .mutLoan _ τ => τ.AllEndable Γ Alpha
  | .shrLoan _ τ => τ.AllEndable Γ Alpha
  | .box τ => τ.AllEndable Γ Alpha
  | .bot _ => True

/-- Pointwise recursive endability of a BC environment. -/
@[typst "pallendable" [true, true, true] false]
def AllEndable (Γ : LftCtx) (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.AllEndable Γ Alpha

@[typst "jsubenv" [true, true, true]]
def EnvSubtype (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Subtype Γ p.2 p'.2)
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
@[rules "BC reorganization rules (without reflexivity and transitivity)", "Reorg", typst "jreorg" [true, true, true, true]]
inductive DirectReorg (Γ : LftCtx) (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop where
  | subtype :
      Γ' = Γ →
      EnvSubtype Γ Ω Ω' →
      Env.AllLive Γ Ω' →
      DirectReorg Γ Ω Γ' Ω'
  | freshLifetime : ∀ {α : Lifetime},
      Γ.fresh α →
      Γ' = Γ.addLive α →
      Ω' = Ω →
      DirectReorg Γ Ω Γ' Ω'
  | addConstraint : ∀ {α β : Lifetime},
      LftLive Γ α →
      LftLive Γ β →
      Γ' = Γ.addConstraint ⟨α, β⟩ →
      Ω' = Ω →
      DirectReorg Γ Ω Γ' Ω'
  | substLifetimes : ∀ {σ : Lifetime → Lifetime},
      Function.Injective σ →
      (∀ α ∈ Γ.frozen, σ α = α) →
      LftCtx.substLifetimes σ Γ = Γ' →
      Env.substLifetimes σ Ω = Ω' →
      DirectReorg Γ Ω Γ' Ω'
  | endLifetimes : ∀ {Alpha : Finset Lifetime},
      IsEndableLftGroup Γ Alpha →
      AllEndable Γ Alpha Ω →
      Env.EndLifetimes Alpha Ω Ω' →
      Γ' = Γ.endLifetimes Alpha →
      DirectReorg Γ Ω Γ' Ω'

def Reorg (Γ : LftCtx) (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop :=
  Relation.ReflTransGen
    (fun s t : LftCtx × Env => DirectReorg s.1 s.2 t.1 t.2)
    (Γ, Ω) (Γ', Ω')

/-! ### DocGen annotations -/
attribute [docRule "Literal" 0] Value.EndLifetimes
attribute [docRule "Pair" 1] Value.EndLifetimes
attribute [docRule "Box" 10] Value.EndLifetimes
attribute [docRule "MutBorrow-Dead" 2] Value.EndLifetimes
attribute [docRule "MutBorrow-Live" 3] Value.EndLifetimes
attribute [docRule "SharedBorrow-Dead" 4] Value.EndLifetimes
attribute [docRule "SharedBorrow-Live" 5] Value.EndLifetimes
attribute [docRule "MutLoan-Dead" 6] Value.EndLifetimes
attribute [docRule "MutLoan-Live" 7] Value.EndLifetimes
attribute [docRule "SharedLoan-Dead" 8] Value.EndLifetimes
attribute [docRule "SharedLoan-Live" 9] Value.EndLifetimes
attribute [docRule "Bottom" 11] Value.EndLifetimes
attribute [docRule "Literal"] Value.StrongEndLifetimes.lit
attribute [docRule "Pair"] Value.StrongEndLifetimes.pair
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
