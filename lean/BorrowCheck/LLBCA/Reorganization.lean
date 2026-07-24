import BorrowCheck.BC.Reorganization
import BorrowCheck.LLBCA.EvalStatement

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftDead)

def Value.noLifetimeFor (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ => True
  | .pair v₀ v₁ => v₀.noLifetimeFor Alpha ∧ v₁.noLifetimeFor Alpha
  | .mutLoan _ α_s α _ _ => α_s ∉ Alpha ∧ α ∉ Alpha
  | .mutBorrow _ α _ v => α ∉ Alpha ∧ v.noLifetimeFor Alpha
  | .virtualMutLoan α_s α v _ _ =>
      α_s ∉ Alpha ∧ α ∉ Alpha ∧ v.noLifetimeFor Alpha
  | .shrLoan _ α v => α ∉ Alpha ∧ v.noLifetimeFor Alpha
  | .shrBorrow _ _ α _ => α ∉ Alpha
  | .box v => v.noLifetimeFor Alpha
  | .bot none _ => True
  | .bot (some v) _ => v.noLifetimeFor Alpha

def Value.killLifetimes (Alpha : Finset Lifetime) : Value → Value
  | .lit l => .lit l
  | .pair v₀ v₁ => .pair (v₀.killLifetimes Alpha) (v₁.killLifetimes Alpha)
  | .mutLoan ℓ α_s α τ_s τ_f =>
      .mutLoan ℓ α_s α (τ_s.killLifetimes Alpha) (τ_f.killLifetimes Alpha)
  | .mutBorrow ℓ α τ_p v =>
      .mutBorrow ℓ α (τ_p.killLifetimes Alpha) (v.killLifetimes Alpha)
  | .virtualMutLoan α_s α v τ_s τ_f =>
      .virtualMutLoan α_s α (v.killLifetimes Alpha)
        (τ_s.killLifetimes Alpha) (τ_f.killLifetimes Alpha)
  | .shrLoan ℓ α v => .shrLoan ℓ α (v.killLifetimes Alpha)
  | .shrBorrow ℓ P α τ => .shrBorrow ℓ P α (τ.killLifetimes Alpha)
  | .box v => .box (v.killLifetimes Alpha)
  | .bot none τ => .bot none τ
  | .bot (some v) τ => .bot (some (v.killLifetimes Alpha)) τ

def Env.noLifetimeFor (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.noLifetimeFor Alpha

def Env.killLifetimes (Alpha : Finset Lifetime) (Ω : Env) : Env :=
  ⟨Ω.bindings.map fun (b, v) =>
    (⟨b.binder, b.ty.killLifetimes Alpha⟩, v.killLifetimes Alpha)⟩

def RetargetFixedLft (Γ : LftCtx) (α_s α γ : Lifetime) : Prop :=
  (LftLive Γ α_s ∧ γ = α_s) ∨ (LftDead Γ α_s ∧ γ = α)

def EnvSubtype (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Subtype Γ Ω.loanSet p.2 p'.2)
    Ω.bindings Ω'.bindings

inductive DirectReorgEnd (Γ : LftCtx) (Alpha : Finset Lifetime)
    (Ω Ω' : Env) : Prop where
  | shrBorrow : ∀ {π : BC.Path} {ℓ : LoanId} {P : Projs}
      {α : Lifetime} {τ τ' : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ P α τ) →
      LftDead Γ α →
      ToBC (.shrBorrow ℓ P α τ) τ' →
      EnvWrite Ω π (.bot none τ') Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | shrLoan : ∀ {π : BC.Path} {ℓ : LoanId} {α : Lifetime} {v : Value},
      EnvRead Ω π (.shrLoan ℓ α v) →
      LftDead Γ α →
      EnvWrite Ω π v Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | mutBorrowKeepLoan : ∀ {π_l π_b : BC.Path} {ℓ : LoanId}
      {α_s α β γ : Lifetime} {τ_s τ_f τ_p τ' : BC.Value}
      {v v' : Value} {Ω₁ : Env},
      EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) →
      EnvRead Ω π_b (.mutBorrow ℓ β τ_p v) →
      LftDead Γ β →
      LftLive Γ α →
      RetargetFixedLft Γ α_s α γ →
      HasType Γ v τ_p →
      Subtype Γ Ω.loanSet v v' →
      SharedSubtypeVT (Γ.kill α) Ω v' τ_s →
      HasType (Γ.kill α) v' τ_f →
      EnvWrite Ω π_l (.virtualMutLoan γ α v' τ_s τ_f) Ω₁ →
      ToBC (.mutBorrow ℓ β τ_p v) τ' →
      EnvWrite Ω₁ π_b (.bot none τ') Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | mutBorrowKillLoan : ∀ {π_l π_b : BC.Path} {ℓ : LoanId}
      {α_s α β : Lifetime} {τ_s τ_f τ_p τ' : BC.Value}
      {v v' : Value} {Ω₁ : Env},
      EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) →
      EnvRead Ω π_b (.mutBorrow ℓ β τ_p v) →
      LftDead Γ β →
      LftDead Γ α →
      HasType Γ v τ_p →
      Subtype Γ Ω.loanSet v v' →
      SharedSubtypeVT (Γ.kill α) Ω v' τ_s →
      ToBC v' (τ_f.killLifetimes Alpha) →
      EnvWrite Ω π_l v' Ω₁ →
      ToBC (.mutBorrow ℓ β τ_p v) τ' →
      EnvWrite Ω₁ π_b (.bot none τ') Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | virtualMutLoanRetargetFixed : ∀ {π : BC.Path}
      {α_s α : Lifetime} {v : Value} {τ_s τ_f : BC.Value},
      EnvRead Ω π (.virtualMutLoan α_s α v τ_s τ_f) →
      LftDead Γ α_s →
      LftLive Γ α →
      EnvWrite Ω π (.virtualMutLoan α α v τ_s τ_f) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | virtualMutLoan : ∀ {π : BC.Path} {α_s α : Lifetime}
      {v v' : Value} {τ_s τ_f : BC.Value},
      EnvRead Ω π (.virtualMutLoan α_s α v τ_s τ_f) →
      LftDead Γ α →
      Subtype Γ Ω.loanSet v v' →
      ToBC v' (τ_f.killLifetimes Alpha) →
      v'.noLifetimeFor Alpha →
      EnvWrite Ω π v' Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'

def ReorgEnd (Γ : LftCtx) (Alpha : Finset Lifetime) (Ω Ω' : Env) : Prop :=
  Relation.ReflTransGen (DirectReorgEnd Γ Alpha) Ω Ω'

namespace ReorgEnd

theorem refl {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} :
    ReorgEnd Γ Alpha Ω Ω :=
  Relation.ReflTransGen.refl

theorem trans {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω₁ Ω' : Env}
    (h₀ : ReorgEnd Γ Alpha Ω Ω₁) (h₁ : ReorgEnd Γ Alpha Ω₁ Ω') :
    ReorgEnd Γ Alpha Ω Ω' :=
  Relation.ReflTransGen.trans h₀ h₁

theorem single {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (h : DirectReorgEnd Γ Alpha Ω Ω') : ReorgEnd Γ Alpha Ω Ω' :=
  Relation.ReflTransGen.single h

end ReorgEnd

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
  | clearConstraint : ∀ {c : BC.LftConstraint} {α β : Lifetime},
      LftDead Γ α →
      (c = ⟨α, β⟩ ∨ c = ⟨β, α⟩) →
      Γ' = Γ.removeConstraint c →
      Ω' = Ω →
      DirectReorg Γ Ω Γ' Ω'
  | endLifetimes : ∀ {Alpha : Finset Lifetime} {Ω₁ : Env},
      BC.IsEndableLftGroup Γ Alpha →
      Γ' = Γ.killSet Alpha →
      ReorgEnd Γ' Alpha Ω Ω₁ →
      Ω₁.noLifetimeFor Alpha →
      Ω' = Ω₁.killLifetimes Alpha →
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

end BorrowCheck.LLBCA
