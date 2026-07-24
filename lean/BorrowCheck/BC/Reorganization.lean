import BorrowCheck.BC.Path
import BorrowCheck.BC.Subtyping
import BorrowCheck.BC.EvalRvalue

namespace BorrowCheck.BC

def LftCtx.killSet (Γ : LftCtx) (Alpha : Finset Lifetime) : LftCtx :=
  { live := Γ.live \ (Alpha : Set Lifetime)
    frozen := Γ.frozen \ (Alpha : Set Lifetime)
    constraints := Γ.constraints }

def Value.noLifetimeFor (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ => True
  | .pair τ₀ τ₁ => τ₀.noLifetimeFor Alpha ∧ τ₁.noLifetimeFor Alpha
  | .mutBorrow α τ_p τ_c =>
      α ∉ Alpha ∧ τ_p.noLifetimeFor Alpha ∧ τ_c.noLifetimeFor Alpha
  | .shrBorrow α τ => α ∉ Alpha ∧ τ.noLifetimeFor Alpha
  | .mutLoan α τ => α ∉ Alpha ∧ τ.noLifetimeFor Alpha
  | .shrLoan α τ => α ∉ Alpha ∧ τ.noLifetimeFor Alpha
  | .box τ => τ.noLifetimeFor Alpha
  | .bot _ => True

def Value.EndLifetimes (Alpha : Finset Lifetime) :
    (τ : Value) → (τ' : Value) → Prop
  | .lit l, τ' => τ' = .lit l
  | .pair τ₀ τ₁, τ' =>
      ∃ τ'₀ τ'₁, τ' = .pair τ'₀ τ'₁ ∧
        τ₀.EndLifetimes Alpha τ'₀ ∧ τ₁.EndLifetimes Alpha τ'₁
  | .mutBorrow α τ_p τ_c, τ' =>
      if α ∈ Alpha then
        ∃ τ_b, τ' = .bot τ_b ∧ Compat (.mutBorrow α τ_p τ_c) τ_b
      else
        ∃ τ'_p τ'_c, τ' = .mutBorrow α τ'_p τ'_c ∧
          τ_p.EndLifetimes Alpha τ'_p ∧ τ_c.EndLifetimes Alpha τ'_c
  | .shrBorrow α τ, τ' =>
      if α ∈ Alpha then
        ∃ τ_b, τ' = .bot τ_b ∧ Compat (.shrBorrow α τ) τ_b
      else
        ∃ τ'₀, τ' = .shrBorrow α τ'₀ ∧ τ.EndLifetimes Alpha τ'₀
  | .mutLoan α τ, τ' =>
      if α ∈ Alpha then τ.EndLifetimes Alpha τ'
      else ∃ τ'₀, τ' = .mutLoan α τ'₀ ∧ τ.EndLifetimes Alpha τ'₀
  | .shrLoan α τ, τ' =>
      if α ∈ Alpha then τ.EndLifetimes Alpha τ'
      else ∃ τ'₀, τ' = .shrLoan α τ'₀ ∧ τ.EndLifetimes Alpha τ'₀
  | .box τ, τ' =>
      ∃ τ'₀, τ' = .box τ'₀ ∧ τ.EndLifetimes Alpha τ'₀
  | .bot τ, τ' => τ' = .bot τ

def Env.EndLifetimes (Alpha : Finset Lifetime) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes Alpha p.2 p'.2)
    Ω.bindings Ω'.bindings

def Value.isBorrowFor (Alpha : Finset Lifetime) : Value → Prop
  | .mutBorrow α _ _ => α ∈ Alpha
  | .shrBorrow α _ => α ∈ Alpha
  | _ => False

def IsEndableLftGroup (Γ : LftCtx) (Alpha : Finset Lifetime) : Prop :=
  (∀ α ∈ Alpha, LftLive Γ α) ∧
  (∀ α ∈ Alpha, α ∉ Γ.frozen) ∧
  (∀ α ∈ Alpha, ∀ β, LftLe Γ β α → LftDead Γ β ∨ β ∈ Alpha)

def AllEndable (Γ : LftCtx) (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ {π : Path} {α : Lifetime} {τ_p τ_c : Value},
    EnvRead Ω π (.mutBorrow α τ_p τ_c) →
    α ∈ Alpha →
    (∃ π' β τ, π'.IsPrefix π ∧ π' ≠ π ∧
      EnvRead Ω π' (.shrBorrow β τ)) ∨
    Subtype (Γ.killSet Alpha) (.mutBorrow α τ_p τ_c)
      (.bot (.mutBorrow α τ_p τ_c))

def NoSurvivingOuter (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ {π₀ π₁ : Path} {v₀ v₁ : Value},
    EnvRead Ω π₀ v₀ →
    EnvRead Ω π₁ v₁ →
    π₀.IsPrefix π₁ →
    v₁.isBorrowFor Alpha →
    v₀.isBorrow = true →
    v₀.isBorrowFor Alpha

def EnvSubtype (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Subtype Γ p.2 p'.2)
    Ω.bindings Ω'.bindings

def LftCtx.fresh (Γ : LftCtx) (α : Lifetime) : Prop :=
  α ∉ Γ.live ∧ α ∉ Γ.frozen ∧
  ∀ c ∈ Γ.constraints, c.shorter ≠ α ∧ c.longer ≠ α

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
  | clearConstraint : ∀ {c : LftConstraint} {α β : Lifetime},
      LftDead Γ α →
      (c = ⟨α, β⟩ ∨ c = ⟨β, α⟩) →
      Γ' = Γ.removeConstraint c →
      Ω' = Ω →
      DirectReorg Γ Ω Γ' Ω'
  | endLifetimes : ∀ {Alpha : Finset Lifetime},
      IsEndableLftGroup Γ Alpha →
      AllEndable Γ Alpha Ω →
      NoSurvivingOuter Alpha Ω →
      Γ' = Γ.killSet Alpha →
      Env.EndLifetimes Alpha Ω Ω' →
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
