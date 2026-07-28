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

def Value.EndLifetimes (Alpha : Finset Lifetime) : Value → Value → Prop
  | .lit l, v' => v' = .lit l
  | .pair v₀ v₁, v' =>
      ∃ v'₀ v'₁, v' = .pair v'₀ v'₁ ∧
        v₀.EndLifetimes Alpha v'₀ ∧ v₁.EndLifetimes Alpha v'₁
  | .mutLoan ℓ α_s α τ_s τ_f, v' =>
      ∃ τ'_s τ'_f,
        v' = .mutLoan ℓ α_s α τ'_s τ'_f ∧
        τ_s.EndLifetimes Alpha τ'_s ∧
        τ_f.EndLifetimes Alpha τ'_f
  | .mutBorrow ℓ α τ_p v, v' =>
      ∃ τ'_p v'₀,
        v' = .mutBorrow ℓ α τ'_p v'₀ ∧
        τ_p.EndLifetimes Alpha τ'_p ∧
        v.EndLifetimes Alpha v'₀
  | .virtualMutLoan α_s α v τ_s τ_f, v' =>
      ∃ v'₀ τ'_s τ'_f,
        v' = .virtualMutLoan α_s α v'₀ τ'_s τ'_f ∧
        v.EndLifetimes Alpha v'₀ ∧
        τ_s.EndLifetimes Alpha τ'_s ∧
        τ_f.EndLifetimes Alpha τ'_f
  | .shrLoan ℓ α v, v' =>
      ∃ v'₀, v' = .shrLoan ℓ α v'₀ ∧ v.EndLifetimes Alpha v'₀
  | .shrBorrow ℓ P α τ, v' =>
      ∃ τ'₀, v' = .shrBorrow ℓ P α τ'₀ ∧
        τ.EndLifetimes Alpha τ'₀
  | .box v, v' =>
      ∃ v'₀, v' = .box v'₀ ∧ v.EndLifetimes Alpha v'₀
  | .bot none τ, v' => v' = .bot none τ
  | .bot (some v) τ, v' =>
      ∃ v'₀, v' = .bot (some v'₀) τ ∧ v.EndLifetimes Alpha v'₀
termination_by v => sizeOf v

def Env.noLifetimeFor (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.noLifetimeFor Alpha

def Env.EndLifetimes (Alpha : Finset Lifetime) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' =>
      p.1.binder = p'.1.binder ∧
      BC.Value.EndLifetimes Alpha p.1.ty p'.1.ty ∧
      Value.EndLifetimes Alpha p.2 p'.2)
    Ω.bindings Ω'.bindings

def RetargetFixedLft (Γ : LftCtx) (α_s α γ : Lifetime) : Prop :=
  (LftLive Γ α_s ∧ γ = α_s) ∨ (LftDead Γ α_s ∧ γ = α)

def EnvSubtype (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Subtype Γ Ω.loanSet p.2 p'.2)
    Ω.bindings Ω'.bindings

def EndingHasType (Γ : LftCtx) (Alpha : Finset Lifetime)
    (v : Value) (τ : BC.Value) : Prop :=
  ∃ τ_v τ'_v τ',
    ToBC v τ_v ∧
    BC.Value.EndLifetimes Alpha τ_v τ'_v ∧
    BC.Value.EndLifetimes Alpha τ τ' ∧
    BC.Subtype Γ τ'_v τ'

inductive DirectReorgEnd (Γ : LftCtx) (Alpha : Finset Lifetime)
    (Ω Ω' : Env) : Prop where
  | shrBorrow : ∀ {π : BC.Path} {ℓ : LoanId} {P : Projs}
      {α : Lifetime} {τ τ_b τ_bot : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ P α τ) →
      LftDead Γ α →
      ToBC (.shrBorrow ℓ P α τ) τ_b →
      BC.Compat τ_b τ_bot →
      EnvWrite Ω π (.bot none τ_bot) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | shrBorrowKeep : ∀ {π_l π_b : BC.Path} {ℓ : LoanId} {P : Projs}
      {α β α' : Lifetime} {v : Value} {τ τ_b τ_bot : BC.Value},
      EnvRead Ω π_l (.shrLoan ℓ α v) →
      EnvRead Ω π_b (.shrBorrow ℓ P β τ) →
      LftDead Γ β →
      LftLive Γ α' →
      BC.LftLe Γ α' α →
      ToBC (.shrBorrow ℓ P α' τ) τ_b →
      BC.Compat τ_b τ_bot →
      EnvWrite Ω π_b
        (.bot (some (.shrBorrow ℓ P α' τ)) τ_bot) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | shrLoan : ∀ {π : BC.Path} {ℓ : LoanId} {α : Lifetime} {v : Value},
      EnvRead Ω π (.shrLoan ℓ α v) →
      LftDead Γ α →
      EnvWrite Ω π v Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | mutBorrowKeepLoan : ∀ {π_l π_b : BC.Path} {ℓ : LoanId}
      {α_s α β γ : Lifetime} {τ_s τ_f τ_p τ_b τ_bot : BC.Value}
      {v v' : Value} {Ω₁ : Env},
      EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) →
      EnvRead Ω π_b (.mutBorrow ℓ β τ_p v) →
      LftDead Γ β →
      LftLive Γ α →
      RetargetFixedLft Γ α_s α γ →
      EndingHasType Γ Alpha v τ_p →
      Subtype Γ Ω.loanSet v v' →
      SharedSubtypeVT (Γ.kill α) Ω v' τ_s →
      EndingHasType (Γ.kill α) Alpha v' τ_f →
      EnvWrite Ω π_l (.virtualMutLoan γ α v' τ_s τ_f) Ω₁ →
      ToBC (.mutBorrow ℓ β τ_p v) τ_b →
      BC.Compat τ_b τ_bot →
      EnvWrite Ω₁ π_b (.bot none τ_bot) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | mutBorrowKeepBorrow : ∀ {π_l π_b : BC.Path} {ℓ : LoanId}
      {α_s α β : Lifetime} {τ_s τ_f τ_p τ_b τ_bot : BC.Value}
      {v : Value},
      EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) →
      EnvRead Ω π_b (.mutBorrow ℓ β τ_p v) →
      LftDead Γ β →
      LftLive Γ α_s →
      ToBC (.mutBorrow ℓ β τ_p v) τ_b →
      BC.Compat τ_b τ_bot →
      EnvWrite Ω π_b
        (.bot (some (.mutBorrow ℓ α_s τ_p v)) τ_bot) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | mutBorrowKillLoan : ∀ {π_l π_b : BC.Path} {ℓ : LoanId}
      {α_s α β : Lifetime}
      {τ_s τ_f τ_p τ''_f τ'_f τ_b τ_bot : BC.Value}
      {v v' : Value} {Ω₁ : Env},
      EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) →
      EnvRead Ω π_b (.mutBorrow ℓ β τ_p v) →
      LftDead Γ β →
      LftDead Γ α →
      EndingHasType Γ Alpha v τ_p →
      Subtype Γ Ω.loanSet v v' →
      SharedSubtypeVT (Γ.kill α) Ω v' τ_s →
      EndingHasType (Γ.kill α) Alpha v' τ_f →
      ToBC v' τ''_f →
      BC.Value.EndLifetimes Alpha τ''_f τ'_f →
      BC.Value.EndLifetimes Alpha τ_f τ'_f →
      EnvWrite Ω π_l v' Ω₁ →
      ToBC (.mutBorrow ℓ β τ_p v) τ_b →
      BC.Compat τ_b τ_bot →
      EnvWrite Ω₁ π_b (.bot none τ_bot) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | virtualMutLoanRetargetFixed : ∀ {π : BC.Path}
      {α_s α : Lifetime} {v : Value} {τ_s τ_f : BC.Value},
      EnvRead Ω π (.virtualMutLoan α_s α v τ_s τ_f) →
      LftDead Γ α_s →
      LftLive Γ α →
      EnvWrite Ω π (.virtualMutLoan α α v τ_s τ_f) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | virtualMutLoan : ∀ {π : BC.Path} {α_s α : Lifetime}
      {v v' : Value} {τ_s τ_f τ''_f τ'_f : BC.Value},
      EnvRead Ω π (.virtualMutLoan α_s α v τ_s τ_f) →
      LftDead Γ α →
      Subtype Γ Ω.loanSet v v' →
      ToBC v' τ''_f →
      BC.Value.EndLifetimes Alpha τ''_f τ'_f →
      BC.Value.EndLifetimes Alpha τ_f τ'_f →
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
      Env.EndLifetimes Alpha Ω₁ Ω' →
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
