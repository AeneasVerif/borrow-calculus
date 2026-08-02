import BorrowCheck.BC.Path
import BorrowCheck.BC.Subtyping
import BorrowCheck.BC.EvalRvalue

namespace BorrowCheck.BC

/-- Membership of an optional lifetime in a set means that it is non-empty and
    its contained lifetime belongs to the set. -/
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

/-- Kill `Alpha` and discard constraints mentioning an ended lifetime. -/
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

/-- Simple lifetime ending removes dead loans and replaces dead borrows with
    compatible bottom values. -/
@[rules "BC simple lifetime-ending rules", "SimpleEnd"]
inductive Value.SimpleEndLifetimes (Alpha : Finset Lifetime) :
    Value → Value → Prop where
  | lit : ∀ {τ τ' : Value} {l : Literal.Ty},
      τ = .lit l →
      τ' = .lit l →
      SimpleEndLifetimes Alpha τ τ'
  | pair : ∀ {τ τ' τ₀ τ₁ τ'₀ τ'₁ : Value},
      τ = .pair τ₀ τ₁ →
      τ' = .pair τ'₀ τ'₁ →
      SimpleEndLifetimes Alpha τ₀ τ'₀ →
      SimpleEndLifetimes Alpha τ₁ τ'₁ →
      SimpleEndLifetimes Alpha τ τ'
  | box : ∀ {τ τ' τ₀ τ'₀ : Value},
      τ = .box τ₀ →
      τ' = .box τ'₀ →
      SimpleEndLifetimes Alpha τ₀ τ'₀ →
      SimpleEndLifetimes Alpha τ τ'
  | mutBorrowDead : ∀ {τ τ' τ_p τ_c τ_b : Value}
      {α : Option Lifetime},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .bot τ_b →
      (α = none ∨ LftMem α Alpha) →
      Compat τ_b (.mutBorrow α τ_p τ_c) →
      SimpleEndLifetimes Alpha τ τ'
  | mutBorrowLive : ∀ {τ τ' τ_p τ_c τ'_p τ'_c : Value}
      {α : Option Lifetime},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow α τ'_p τ'_c →
      α ≠ none →
      ¬ LftMem α Alpha →
      SimpleEndLifetimes Alpha τ_p τ'_p →
      SimpleEndLifetimes Alpha τ_c τ'_c →
      SimpleEndLifetimes Alpha τ τ'
  | shrBorrowDead : ∀ {τ τ' τ₀ τ_b : Value}
      {α : Option Lifetime},
      τ = .shrBorrow α τ₀ →
      τ' = .bot τ_b →
      (α = none ∨ LftMem α Alpha) →
      Compat τ_b (.shrBorrow α τ₀) →
      SimpleEndLifetimes Alpha τ τ'
  | shrBorrowLive : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow α τ'₀ →
      α ≠ none →
      ¬ LftMem α Alpha →
      SimpleEndLifetimes Alpha τ₀ τ'₀ →
      SimpleEndLifetimes Alpha τ τ'
  | mutLoanDead : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .mutLoan α τ₀ →
      τ' = τ'₀ →
      (α = none ∨ LftMem α Alpha) →
      SimpleEndLifetimes Alpha τ₀ τ'₀ →
      SimpleEndLifetimes Alpha τ τ'
  | mutLoanLive : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan α τ'₀ →
      α ≠ none →
      ¬ LftMem α Alpha →
      SimpleEndLifetimes Alpha τ₀ τ'₀ →
      SimpleEndLifetimes Alpha τ τ'
  | shrLoanDead : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .shrLoan α τ₀ →
      τ' = τ'₀ →
      (α = none ∨ LftMem α Alpha) →
      SimpleEndLifetimes Alpha τ₀ τ'₀ →
      SimpleEndLifetimes Alpha τ τ'
  | shrLoanLive : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan α τ'₀ →
      α ≠ none →
      ¬ LftMem α Alpha →
      SimpleEndLifetimes Alpha τ₀ τ'₀ →
      SimpleEndLifetimes Alpha τ τ'
  | bot : ∀ {τ τ' τ_b : Value},
      τ = .bot τ_b →
      τ' = .bot τ_b →
      SimpleEndLifetimes Alpha τ τ'

def Env.EndLifetimes (Alpha : Finset Lifetime) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes Alpha p.2 p'.2)
    Ω.bindings Ω'.bindings

def Env.SimpleEndLifetimes (Alpha : Finset Lifetime) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' =>
      p.1 = p'.1 ∧ Value.SimpleEndLifetimes Alpha p.2 p'.2)
    Ω.bindings Ω'.bindings

def Value.isBorrowFor (Alpha : Finset Lifetime) : Value → Prop
  | .mutBorrow α _ _ => LftMem α Alpha
  | .shrBorrow α _ => LftMem α Alpha
  | _ => False

def IsEndableLftGroup (Γ : LftCtx) (Alpha : Finset Lifetime) : Prop :=
  (∀ α ∈ Alpha, LftLive Γ α) ∧
  (∀ α ∈ Alpha, α ∉ Γ.frozen) ∧
  (∀ α ∈ Alpha, ∀ β, LftLe Γ (some β) (some α) →
    LftDead Γ (some β) ∨ β ∈ Alpha)

def AllEndable (Γ : LftCtx) (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ {π : Path} {α : Option Lifetime} {τ_p τ_c : Value},
    EnvRead Ω π (.mutBorrow α τ_p τ_c) →
    (α = none ∨ LftMem α Alpha) →
    (∃ (π' : Path) (β : Option Lifetime) (τ : Value),
      π'.IsPrefix π ∧ π' ≠ π ∧
      EnvRead Ω π' (.shrBorrow β τ)) ∨
    Forgettable (Γ.killSet Alpha) none false
      (.mutBorrow α τ_p τ_c)

def EnvSubtype (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Subtype Γ p.2 p'.2)
    Ω.bindings Ω'.bindings

def Env.AllLive (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, Value.AllLive Γ p.2

def LftCtx.fresh (Γ : LftCtx) (α : Lifetime) : Prop :=
  α ∉ Γ.live ∧ α ∉ Γ.frozen ∧
  ∀ c ∈ Γ.constraints,
    c.shorter ≠ α ∧ c.longer ≠ α

def LftCtx.addLive (Γ : LftCtx) (α : Lifetime) : LftCtx :=
  { Γ with live := insert α Γ.live }

def LftCtx.addConstraint (Γ : LftCtx) (c : LftConstraint) : LftCtx :=
  { Γ with constraints := insert c Γ.constraints }

def LftCtx.removeConstraint (Γ : LftCtx) (c : LftConstraint) : LftCtx :=
  { Γ with constraints := Γ.constraints \ {c} }

/-- The reorganization judgement without reflexivity and transivity - see `Reorg` below for the full judgement -/
@[rules "BC reorganization rules (without reflexivity and transitivity)", "Reorg"]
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

namespace Reorg

theorem refl {Γ : LftCtx} {Ω : Env} : Reorg Γ Ω Γ Ω :=
  Relation.ReflTransGen.refl

theorem trans {Γ Γ₁ Γ' : LftCtx} {Ω Ω₁ Ω' : Env}
    (h₀ : Reorg Γ Ω Γ₁ Ω₁) (h₁ : Reorg Γ₁ Ω₁ Γ' Ω') :
    Reorg Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.trans h₀ h₁

theorem single {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : DirectReorg Γ Ω Γ' Ω') : Reorg Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.single h

end Reorg

end BorrowCheck.BC
