import BorrowCheck.BC.Reorganization
import BorrowCheck.LLBCA.EvalStatement

namespace BorrowCheck.BC

/-- Proof-local recursive endability for BC values. It follows `Read`:
    mutable-borrow current types and loan payloads are recursive, while
    shared borrows and bottom annotations are opaque. -/
def Value.recAllEndable
    (Γ : LftCtx) (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ => True
  | .pair τ₀ τ₁ =>
      τ₀.recAllEndable Γ Alpha ∧
      τ₁.recAllEndable Γ Alpha
  | .mutBorrow α τ_p τ_c =>
      ((α = none ∨ LftMem α Alpha) →
        Forgettable (Γ.killSet Alpha) none false
          (.mutBorrow α τ_p τ_c)) ∧
      τ_c.recAllEndable Γ Alpha
  | .shrBorrow _ _ => True
  | .mutLoan _ τ => τ.recAllEndable Γ Alpha
  | .shrLoan _ τ => τ.recAllEndable Γ Alpha
  | .box τ => τ.recAllEndable Γ Alpha
  | .bot _ => True

/-- Pointwise proof-local recursive endability of a BC environment. -/
def Env.recAllEndable
    (Γ : LftCtx) (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.recAllEndable Γ Alpha

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftDead)

def Value.noLifetimeFor (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ => True
  | .pair v₀ v₁ => v₀.noLifetimeFor Alpha ∧ v₁.noLifetimeFor Alpha
  | .mutLoan _ α_s α _ _ => α_s ∉ Alpha ∧ α ∉ Alpha
  | .mutBorrow _ α₀ α _ v =>
      α₀ ∉ Alpha ∧ ¬ BC.LftMem α Alpha ∧ v.noLifetimeFor Alpha
  | .deadMutBorrow α _ _ none => ¬ BC.LftMem α Alpha
  | .deadMutBorrow α _ _ (some v) =>
      ¬ BC.LftMem α Alpha ∧ v.noLifetimeFor Alpha
  | .virtualMutLoan α_s α v _ _ =>
      ¬ BC.LftMem α_s Alpha ∧ ¬ BC.LftMem α Alpha ∧
        v.noLifetimeFor Alpha
  | .fakeMutLoan α v =>
      ¬ BC.LftMem α Alpha ∧ v.noLifetimeFor Alpha
  | .shrLoan _ α v => ¬ BC.LftMem α Alpha ∧ v.noLifetimeFor Alpha
  | .shrBorrow _ _ α₀ _ α _ =>
      α₀ ∉ Alpha ∧ ¬ BC.LftMem α Alpha
  | .deadShrBorrow α _ none => ¬ BC.LftMem α Alpha
  | .deadShrBorrow α _ (some v) =>
      ¬ BC.LftMem α Alpha ∧ v.noLifetimeFor Alpha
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
  | .mutBorrow ℓ α₀ α τ_p v, v' =>
      ∃ τ'_p v'₀,
        v' = .mutBorrow ℓ α₀ α τ'_p v'₀ ∧
        τ_p.EndLifetimes Alpha τ'_p ∧
        v.EndLifetimes Alpha v'₀
  | .deadMutBorrow α τ_p τ_c none, v' =>
      ∃ τ'_p τ'_c,
        v' = .deadMutBorrow α τ'_p τ'_c none ∧
        τ_p.EndLifetimes Alpha τ'_p ∧
        τ_c.EndLifetimes Alpha τ'_c
  | .deadMutBorrow α τ_p τ_c (some v), v' =>
      ∃ τ'_p τ'_c v'₀,
        v' = .deadMutBorrow α τ'_p τ'_c (some v'₀) ∧
        τ_p.EndLifetimes Alpha τ'_p ∧
        τ_c.EndLifetimes Alpha τ'_c ∧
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
      ∃ τ'₀ τ', v' = .shrBorrow ℓ P α₀ τ'₀ α τ' ∧
        τ₀.EndLifetimes Alpha τ'₀ ∧
        τ.EndLifetimes Alpha τ'
  | .deadShrBorrow α τ none, v' =>
      ∃ τ', v' = .deadShrBorrow α τ' none ∧
        τ.EndLifetimes Alpha τ'
  | .deadShrBorrow α τ (some v), v' =>
      ∃ τ' v'₀, v' = .deadShrBorrow α τ' (some v'₀) ∧
        τ.EndLifetimes Alpha τ' ∧
        v.EndLifetimes Alpha v'₀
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

def Value.substLifetimes (σ : Lifetime → Lifetime) : Value → Value
  | .lit l => .lit l
  | .pair v₀ v₁ =>
      .pair (v₀.substLifetimes σ) (v₁.substLifetimes σ)
  | .mutLoan ℓ α₀ α τ_f τs =>
      .mutLoan ℓ (σ α₀) (σ α)
        (τ_f.substLifetimes σ) (τs.map (BC.Value.substLifetimes σ))
  | .mutBorrow ℓ α₀ α τ_p v =>
      .mutBorrow ℓ (σ α₀) (α.map σ)
        (τ_p.substLifetimes σ) (v.substLifetimes σ)
  | .deadMutBorrow α τ_p τ_c none =>
      .deadMutBorrow (α.map σ)
        (τ_p.substLifetimes σ) (τ_c.substLifetimes σ)
        none
  | .deadMutBorrow α τ_p τ_c (some v) =>
      .deadMutBorrow (α.map σ)
        (τ_p.substLifetimes σ) (τ_c.substLifetimes σ)
        (some (v.substLifetimes σ))
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan (σ α₀) (σ α) (v.substLifetimes σ)
        (τ_f.substLifetimes σ) (τs.map (BC.Value.substLifetimes σ))
  | .fakeMutLoan α v =>
      .fakeMutLoan (α.map σ) (v.substLifetimes σ)
  | .shrLoan ℓ α v =>
      .shrLoan ℓ (α.map σ) (v.substLifetimes σ)
  | .shrBorrow ℓ P α₀ τ₀ α τ =>
      .shrBorrow ℓ P (σ α₀) (τ₀.substLifetimes σ)
        (α.map σ) (τ.substLifetimes σ)
  | .deadShrBorrow α τ none =>
      .deadShrBorrow (α.map σ) (τ.substLifetimes σ)
        none
  | .deadShrBorrow α τ (some v) =>
      .deadShrBorrow (α.map σ) (τ.substLifetimes σ)
        (some (v.substLifetimes σ))
  | .box v => .box (v.substLifetimes σ)
  | .bot none τ =>
      .bot none (τ.substLifetimes σ)
  | .bot (some v) τ =>
      .bot (some (v.substLifetimes σ)) (τ.substLifetimes σ)

def substTypedBinderLifetimes
    (σ : Lifetime → Lifetime) (b : TypedBinder) : TypedBinder :=
  { binder := b.binder
    ty := b.ty.substLifetimes σ }

def Env.substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) : Env :=
  { bindings := Ω.bindings.map (fun (b, v) =>
      (substTypedBinderLifetimes σ b, v.substLifetimes σ)) }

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

/-- Recursive endability for LLBCα values. `hidden` is true inside values
    omitted from the current BC environment. -/
def Value.AllEndable
    (Γ : LftCtx) (Alpha : Finset Lifetime)
    (hidden : Bool) : Value → Prop
  | .lit _ => True
  | .pair v₀ v₁ =>
      v₀.AllEndable Γ Alpha hidden ∧
      v₁.AllEndable Γ Alpha hidden
  | .mutLoan _ _ _ τ_f τs =>
      τ_f.recAllEndable Γ Alpha ∧
      ∀ τ ∈ τs, τ.recAllEndable Γ Alpha
  | .mutBorrow ℓ α₀ α τ_p v_c =>
      ((α = none ∨ BC.LftMem α Alpha) →
        Forgettable (Γ.killSet Alpha) none false
          (.mutBorrow ℓ α₀ α τ_p v_c)) ∧
      v_c.AllEndable Γ Alpha hidden
  | .deadMutBorrow _ _ _ none => True
  | .deadMutBorrow _ _ _ (some v) =>
      v.AllEndable Γ Alpha true
  | .virtualMutLoan _ _ v τ_f τs =>
      v.AllEndable Γ Alpha true ∧
      τ_f.recAllEndable Γ Alpha ∧
      ∀ τ ∈ τs, τ.recAllEndable Γ Alpha
  | .fakeMutLoan _ v =>
      v.AllEndable Γ Alpha hidden
  | .shrLoan _ _ v =>
      v.AllEndable Γ Alpha hidden
  | .shrBorrow .. => True
  | .deadShrBorrow _ _ none => True
  | .deadShrBorrow _ _ (some v) =>
      v.AllEndable Γ Alpha true
  | .box v => v.AllEndable Γ Alpha hidden
  | .bot none _ => True
  | .bot (some v) _ => v.AllEndable Γ Alpha true

/-- Recursive endability of an LLBCα environment. Named bindings are visible
    to BC; anonymous bindings are hidden. -/
def AllEndable
    (Γ : LftCtx) (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings,
    p.2.AllEndable Γ Alpha
      (match p.1.binder with
       | .anon => true
       | .named _ => false)

inductive DirectReorgEnd (Γ : LftCtx) (Alpha : Finset Lifetime)
    (Ω Ω' : Env) : Prop where
  | deadMutBorrow : ∀ {π : BC.Path} {α : Option Lifetime}
      {τ_p τ_c : BC.Value} {v_inner : Option Value},
      EnvRead Ω π (.deadMutBorrow α τ_p τ_c v_inner) →
      EnvWrite Ω π (.deadMutBorrow none τ_p τ_c v_inner) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | deadShrBorrow : ∀ {π : BC.Path} {α : Option Lifetime}
      {τ : BC.Value} {v_inner : Option Value},
      EnvRead Ω π (.deadShrBorrow α τ v_inner) →
      EnvWrite Ω π (.deadShrBorrow none τ v_inner) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | shrBorrowKeep : ∀ {π : BC.Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
      {τ : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
      LftDead Γ α →
      LftLive Γ α₀ →
      EnvWrite Ω π (.shrBorrow ℓ P α₀ τ₀ none τ) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | shrBorrowKill : ∀ {π : BC.Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
      {τ : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
      LftDead Γ (some α₀) →
      EnvWrite Ω π (.deadShrBorrow none τ none) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | shrLoan : ∀ {π : BC.Path} {ℓ : LoanId}
      {α : Option Lifetime} {v : Value},
      EnvRead Ω π (.shrLoan ℓ α v) →
      LftDead Γ α →
      EnvWrite Ω π (.shrLoan ℓ none v) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | mutBorrowKeep : ∀ {π : BC.Path} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p : BC.Value} {v_c : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v_c) →
      LftDead Γ α →
      LftLive Γ α₀ →
      EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p v_c) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | mutBorrowKill : ∀ {π_b π_l : BC.Path} {ℓ : LoanId}
      {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
      {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
      {v_c v_f : Value} {Ω₁ : Env},
      EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p v_c) →
      EnvRead Ω π_l (.mutLoan ℓ α₀ α_l τ_f τs) →
      BC.Path.Disjoint π_b π_l →
      LftDead Γ (some α₀) →
      ((LftLive Γ α_l ∧ α'_l = some α_l) ∨
        (LftDead Γ (some α_l) ∧ α'_l = none)) →
      ToBC v_c τ_c →
      EnvWrite Ω π_b (.deadMutBorrow none τ_p τ_c none) Ω₁ →
      subtypedValSequence Γ Ω.loanSet v_c (τ_f :: τs) v_f →
      EnvWrite Ω₁ π_l (.fakeMutLoan α'_l v_f) Ω' →
      DirectReorgEnd Γ Alpha Ω Ω'
  | virtualMutLoan : ∀ {π : BC.Path} {α₀ α : Lifetime}
      {α' : Option Lifetime} {v v_f : Value}
      {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs) →
      LftDead Γ (some α₀) →
      ((LftLive Γ α ∧ α' = some α) ∨
        (LftDead Γ (some α) ∧ α' = none)) →
      subtypedValSequence Γ Ω.loanSet v (τ_f :: τs) v_f →
      EnvWrite Ω π (.fakeMutLoan α' v_f) Ω' →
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
  | substLifetimes : ∀ {σ : Lifetime → Lifetime},
      Function.Injective σ →
      (∀ α ∈ Γ.frozen, σ α = α) →
      BC.LftCtx.substLifetimes σ Γ = Γ' →
      Env.substLifetimes σ Ω = Ω' →
      DirectReorg Γ Ω Γ' Ω'
  | endLifetimes : ∀ {Alpha : Finset Lifetime} {Ωe : Env},
      BC.IsEndableLftGroup Γ Alpha →
      AllEndable Γ Alpha Ω →
      Γ' = Γ.endLifetimes Alpha →
      ReorgEnd (Γ.killSet Alpha) Alpha Ω Ωe →
      Ωe.noLifetimeFor Alpha →
      Env.EndLifetimes Alpha Ωe Ω' →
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
