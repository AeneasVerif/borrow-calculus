import BorrowCheck.BC.Reorganization
import BorrowCheck.LLBCA.EvalStatement

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftDead)

def Value.noLifetimeFor (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ => True
  | .pair v₀ v₁ => v₀.noLifetimeFor Alpha ∧ v₁.noLifetimeFor Alpha
  | .mutLoan _ α_s α _ _ => α_s ∉ Alpha ∧ α ∉ Alpha
  | .deadMutLoan α v => ¬ BC.LftMem α Alpha ∧ v.noLifetimeFor Alpha
  | .mutBorrow _ α₀ α _ v =>
      α₀ ∉ Alpha ∧ ¬ BC.LftMem α Alpha ∧ v.noLifetimeFor Alpha
  | .deadMutBorrow _ v => v.noLifetimeFor Alpha
  | .virtualMutLoan α_s α v _ _ =>
      ¬ BC.LftMem α_s Alpha ∧ ¬ BC.LftMem α Alpha ∧
        v.noLifetimeFor Alpha
  | .fakeMutLoan α v =>
      ¬ BC.LftMem α Alpha ∧ v.noLifetimeFor Alpha
  | .shrLoan _ α v => ¬ BC.LftMem α Alpha ∧ v.noLifetimeFor Alpha
  | .shrBorrow _ _ α₀ _ α _ =>
      α₀ ∉ Alpha ∧ ¬ BC.LftMem α Alpha
  | .deadShrBorrow _ => True
  | .box v => v.noLifetimeFor Alpha
  | .bot none _ => True
  | .bot (some v) _ => v.noLifetimeFor Alpha

def Value.EndLifetimes (Alpha : Finset Lifetime) : Value → Value → Prop
  | .lit l, v' => v' = .lit l
  | .pair v₀ v₁, v' =>
      ∃ v'₀ v'₁, v' = .pair v'₀ v'₁ ∧
        v₀.EndLifetimes Alpha v'₀ ∧ v₁.EndLifetimes Alpha v'₁
  | .mutLoan ℓ α₀ α τ_f τs, v' =>
      ∃ τ'_f τs',
        v' = .mutLoan ℓ α₀ α τ'_f τs' ∧
        τ_f.EndLifetimes Alpha τ'_f ∧
        List.Forall₂ (BC.Value.EndLifetimes Alpha) τs τs'
  | .deadMutLoan α v, v' =>
      ∃ v'₀, v' = .deadMutLoan α v'₀ ∧
        v.EndLifetimes Alpha v'₀
  | .mutBorrow ℓ α₀ α τ_p v, v' =>
      ∃ τ'_p v'₀,
        v' = .mutBorrow ℓ α₀ α τ'_p v'₀ ∧
        τ_p.EndLifetimes Alpha τ'_p ∧
        v.EndLifetimes Alpha v'₀
  | .deadMutBorrow τ_p v, v' =>
      ∃ τ'_p v'₀,
        v' = .deadMutBorrow τ'_p v'₀ ∧
        τ_p.EndLifetimes Alpha τ'_p ∧
        v.EndLifetimes Alpha v'₀
  | .virtualMutLoan α₀ α v τ_f τs, v' =>
      ∃ v'₀ τ'_f τs',
        v' = .virtualMutLoan α₀ α v'₀ τ'_f τs' ∧
        v.EndLifetimes Alpha v'₀ ∧
        τ_f.EndLifetimes Alpha τ'_f ∧
        List.Forall₂ (BC.Value.EndLifetimes Alpha) τs τs'
  | .fakeMutLoan α v, v' =>
      ∃ v'₀, v' = .fakeMutLoan α v'₀ ∧
        v.EndLifetimes Alpha v'₀
  | .shrLoan ℓ α v, v' =>
      ∃ v'₀, v' = .shrLoan ℓ α v'₀ ∧ v.EndLifetimes Alpha v'₀
  | .shrBorrow ℓ P α₀ τ₀ α τ, v' =>
      ∃ τ'₀, v' = .shrBorrow ℓ P α₀ τ₀ α τ'₀ ∧
        τ.EndLifetimes Alpha τ'₀
  | .deadShrBorrow τ, v' =>
      ∃ τ'₀, v' = .deadShrBorrow τ'₀ ∧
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

def AllEndable (Γ : LftCtx) (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ {π : BC.Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value},
    EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v_c) →
    (α = none ∨ BC.LftMem α Alpha) →
    Forgettable (Γ.killSet Alpha) none false
      (.mutBorrow ℓ α₀ α τ_p v_c)

inductive DirectReorgEnd (Γ : LftCtx) (Alpha : Finset Lifetime)
    (Ω Ω' : Env) : Prop where
  | shrBorrow : ∀ {π : BC.Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
      {τ τ_b τ_bot : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
      LftDead Γ α →
      ToBC (.shrBorrow ℓ P α₀ τ₀ α τ) τ_b →
      BC.Compat τ_b τ_bot →
      EnvWrite Ω π (.bot none τ_bot) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | shrBorrowKeep : ∀ {π_l π_b : BC.Path} {ℓ : LoanId} {P : Projs}
      {α₀ α' : Lifetime} {α β : Option Lifetime}
      {τ₀ : BC.Value} {v : Value} {τ τ_b τ_bot : BC.Value},
      EnvRead Ω π_l (.shrLoan ℓ α v) →
      EnvRead Ω π_b (.shrBorrow ℓ P α₀ τ₀ β τ) →
      LftDead Γ β →
      LftLive Γ α' →
      BC.LftLe Γ (some α') α →
      ToBC (.shrBorrow ℓ P α₀ τ₀ (some α') τ) τ_b →
      BC.Compat τ_b τ_bot →
      EnvWrite Ω π_b
        (.bot (some (.shrBorrow ℓ P α₀ τ₀ (some α') τ)) τ_bot) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | shrLoan : ∀ {π : BC.Path} {ℓ : LoanId}
      {α : Option Lifetime} {v : Value},
      EnvRead Ω π (.shrLoan ℓ α v) →
      LftDead Γ α →
      EnvWrite Ω π v Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | mutBorrowKeepLoan : ∀ {π_l π_b : BC.Path} {ℓ : LoanId}
      {α₀ α γ : Lifetime} {β : Option Lifetime}
      {τ_f τ_p τ_b τ_bot : BC.Value} {τs : List BC.Value}
      {v v' : Value} {Ω₁ : Env},
      EnvRead Ω π_l (.mutLoan ℓ α₀ α τ_f τs) →
      EnvRead Ω π_b (.mutBorrow ℓ α₀ β τ_p v) →
      LftDead Γ β →
      LftLive Γ α →
      RetargetFixedLft Γ α₀ α γ →
      Subtype Γ Ω.loanSet v v' →
      subtypeSequence (Γ.kill (some α)) τ_f τs →
      EndingHasType (Γ.kill (some α)) Alpha v' τ_f →
      EnvWrite Ω π_l
        (.virtualMutLoan (some γ) (some α) v' τ_f τs) Ω₁ →
      ToBC (.mutBorrow ℓ α₀ β τ_p v) τ_b →
      BC.Compat τ_b τ_bot →
      EnvWrite Ω₁ π_b (.bot none τ_bot) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | mutBorrowKeepBorrow : ∀ {π_l π_b : BC.Path} {ℓ : LoanId}
      {α₀ α : Lifetime} {β : Option Lifetime}
      {τ_f τ_p τ_b τ_bot : BC.Value} {τs : List BC.Value}
      {v : Value},
      EnvRead Ω π_l (.mutLoan ℓ α₀ α τ_f τs) →
      EnvRead Ω π_b (.mutBorrow ℓ α₀ β τ_p v) →
      LftDead Γ β →
      LftLive Γ α₀ →
      ToBC (.mutBorrow ℓ α₀ β τ_p v) τ_b →
      BC.Compat τ_b τ_bot →
      EnvWrite Ω π_b
        (.bot (some (.mutBorrow ℓ α₀ (some α₀) τ_p v)) τ_bot) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | mutBorrowKillLoan : ∀ {π_l π_b : BC.Path} {ℓ : LoanId}
      {α₀ α : Lifetime} {β : Option Lifetime}
      {τ_f τ_p τ''_f τ'_f τ_b τ_bot : BC.Value}
      {τs : List BC.Value}
      {v v' : Value} {Ω₁ : Env},
      EnvRead Ω π_l (.mutLoan ℓ α₀ α τ_f τs) →
      EnvRead Ω π_b (.mutBorrow ℓ α₀ β τ_p v) →
      LftDead Γ β →
      LftDead Γ (some α) →
      Subtype Γ Ω.loanSet v v' →
      subtypeSequence (Γ.kill (some α)) τ_f τs →
      EndingHasType (Γ.kill (some α)) Alpha v' τ_f →
      ToBC v' τ''_f →
      BC.Value.EndLifetimes Alpha τ''_f τ'_f →
      BC.Value.EndLifetimes Alpha (latestFuture τ_f τs) τ'_f →
      EnvWrite Ω π_l v' Ω₁ →
      ToBC (.mutBorrow ℓ α₀ β τ_p v) τ_b →
      BC.Compat τ_b τ_bot →
      EnvWrite Ω₁ π_b (.bot none τ_bot) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | virtualMutLoanRetargetFixed : ∀ {π : BC.Path}
      {α₀ : Option Lifetime} {α : Lifetime}
      {v : Value} {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs) →
      LftDead Γ α₀ →
      LftLive Γ α →
      EnvWrite Ω π
        (.virtualMutLoan (some α) (some α) v τ_f τs) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | virtualMutLoan : ∀ {π : BC.Path} {α₀ α : Option Lifetime}
      {v v' : Value} {τ_f τ''_f τ'_f : BC.Value}
      {τs : List BC.Value},
      EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs) →
      LftDead Γ α →
      Subtype Γ Ω.loanSet v v' →
      ToBC v' τ''_f →
      BC.Value.EndLifetimes Alpha τ''_f τ'_f →
      BC.Value.EndLifetimes Alpha (latestFuture τ_f τs) τ'_f →
      EnvWrite Ω π v' Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | fakeMutLoan : ∀ {π : BC.Path} {α : Option Lifetime} {v : Value},
      EnvRead Ω π (.fakeMutLoan α v) →
      LftDead Γ α →
      EnvWrite Ω π (.fakeMutLoan none v) Ω' →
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
      Env.AllValidLifetimes Γ Ω' →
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
      BC.IsEndableLftGroup Γ Alpha →
      AllEndable Γ Alpha Ω →
      Γ' = Γ.endLifetimes Alpha →
      ReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' →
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
