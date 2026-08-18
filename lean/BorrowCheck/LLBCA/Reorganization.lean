import BorrowCheck.BC.Reorganization
import BorrowCheck.LLBCA.EvalStatement

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftDead)

def Value.noLifetimeFor (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ => True
  | .var _ v => v.noLifetimeFor Alpha
  | .tuple vs => ∀ v ∈ vs, v.noLifetimeFor Alpha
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
  -- The lifetime parameters of an ADT designate no loan or borrow, so the
  -- reorganization rules cannot eliminate them: they are ignored here and
  -- eliminated by the lifetime-ending judgement instead.
  | .adt _ _ _ _ _ _ _ vs => ∀ v ∈ vs, v.noLifetimeFor Alpha
  | .bot none _ => True
  | .bot (some v) _ => v.noLifetimeFor Alpha

abbrev Values.noLifetimeFor
    (Alpha : Finset Lifetime) (vs : List Value) : Prop :=
  ∀ v ∈ vs, v.noLifetimeFor Alpha

inductive Value.EndLifetimes (D : BC.DeclCtx) (Alpha : Finset Lifetime) :
    Value → Value → Prop where
  | lit : ∀ {v v' : Value} {l : Literal},
      v = .lit l →
      v' = .lit l →
      EndLifetimes D Alpha v v'
  | var : ∀ {v v' v_inner v'_inner : Value} {name : String},
      v = .var name v_inner →
      v' = .var name v'_inner →
      EndLifetimes D Alpha v_inner v'_inner →
      EndLifetimes D Alpha v v'
  | tuple : ∀ {v v' : Value} {vs vs' : List Value},
      v = .tuple vs →
      v' = .tuple vs' →
      (hlen : vs.length = vs'.length) →
      (∀ i (hi : i < vs.length),
        EndLifetimes D Alpha vs[i] vs'[i]) →
      EndLifetimes D Alpha v v'
  | mutLoan : ∀ {v v' : Value} {ℓ : LoanId}
      {α₀ α : Lifetime} {τ_f τ'_f : BC.Value}
      {τs τs' : List BC.Value},
      v = .mutLoan ℓ α₀ α τ_f τs →
      v' = .mutLoan ℓ α₀ α τ'_f τs' →
      τ_f.EndLifetimes D Alpha τ'_f →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        BC.Value.EndLifetimes D Alpha τs[i] τs'[i]) →
      EndLifetimes D Alpha v v'
  | mutBorrow : ∀ {v v' v_c v'_c : Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p τ'_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p v_c →
      v' = .mutBorrow ℓ α₀ α τ'_p v'_c →
      τ_p.EndLifetimes D Alpha τ'_p →
      EndLifetimes D Alpha v_c v'_c →
      EndLifetimes D Alpha v v'
  | deadMutBorrowNone : ∀ {v v' : Value} {α : Option Lifetime}
      {τ_p τ'_p τ_c τ'_c : BC.Value},
      v = .deadMutBorrow α τ_p τ_c none →
      v' = .deadMutBorrow α τ'_p τ'_c none →
      τ_p.EndLifetimes D Alpha τ'_p →
      τ_c.EndLifetimes D Alpha τ'_c →
      EndLifetimes D Alpha v v'
  | deadMutBorrowSome : ∀ {v v' v₀ v'₀ : Value}
      {α : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Value},
      v = .deadMutBorrow α τ_p τ_c (some v₀) →
      v' = .deadMutBorrow α τ'_p τ'_c (some v'₀) →
      τ_p.EndLifetimes D Alpha τ'_p →
      τ_c.EndLifetimes D Alpha τ'_c →
      EndLifetimes D Alpha v₀ v'₀ →
      EndLifetimes D Alpha v v'
  | virtualMutLoan : ∀ {v v' v₀ v'₀ : Value}
      {α₀ α : Lifetime} {τ_f τ'_f : BC.Value}
      {τs τs' : List BC.Value},
      v = .virtualMutLoan α₀ α v₀ τ_f τs →
      v' = .virtualMutLoan α₀ α v'₀ τ'_f τs' →
      EndLifetimes D Alpha v₀ v'₀ →
      τ_f.EndLifetimes D Alpha τ'_f →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        BC.Value.EndLifetimes D Alpha τs[i] τs'[i]) →
      EndLifetimes D Alpha v v'
  | fakeMutLoan : ∀ {v v' v₀ v'₀ : Value}
      {α : Option Lifetime},
      v = .fakeMutLoan α v₀ →
      v' = .fakeMutLoan α v'₀ →
      EndLifetimes D Alpha v₀ v'₀ →
      EndLifetimes D Alpha v v'
  | shrLoan : ∀ {v v' v₀ v'₀ : Value} {ℓ : LoanId}
      {α : Option Lifetime},
      v = .shrLoan ℓ α v₀ →
      v' = .shrLoan ℓ α v'₀ →
      EndLifetimes D Alpha v₀ v'₀ →
      EndLifetimes D Alpha v v'
  | shrBorrow : ∀ {v v' : Value} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ₀ τ'₀ τ τ' : BC.Value},
      v = .shrBorrow ℓ P α₀ τ₀ α τ →
      v' = .shrBorrow ℓ P α₀ τ'₀ α τ' →
      τ₀.EndLifetimes D Alpha τ'₀ →
      τ.EndLifetimes D Alpha τ' →
      EndLifetimes D Alpha v v'
  | deadShrBorrowNone : ∀ {v v' : Value} {α : Option Lifetime}
      {τ τ' : BC.Value},
      v = .deadShrBorrow α τ none →
      v' = .deadShrBorrow α τ' none →
      τ.EndLifetimes D Alpha τ' →
      EndLifetimes D Alpha v v'
  | deadShrBorrowSome : ∀ {v v' v₀ v'₀ : Value}
      {α : Option Lifetime} {τ τ' : BC.Value},
      v = .deadShrBorrow α τ (some v₀) →
      v' = .deadShrBorrow α τ' (some v'₀) →
      τ.EndLifetimes D Alpha τ' →
      EndLifetimes D Alpha v₀ v'₀ →
      EndLifetimes D Alpha v v'
  | box : ∀ {v v' v₀ v'₀ : Value},
      v = .box v₀ →
      v' = .box v'₀ →
      EndLifetimes D Alpha v₀ v'₀ →
      EndLifetimes D Alpha v v'
  | adt : ∀ {v v' : Value} {T : String} {n? : Option Nat} {cons : Bool}
      {αs βs : List (Option Lifetime)} {τs τs' ρs ρs' : List BC.Value}
      {υs υs' : List Value},
      v = .adt T n? cons αs τs βs τs' υs →
      v' = .adt T n? cons (BC.endLftArgs Alpha αs) ρs
             (BC.endLftArgs Alpha βs) ρs' υs' →
      (hlenτ : τs.length = ρs.length) →
      (∀ j (hj : j < τs.length), BC.Value.EndLifetimes D Alpha τs[j] ρs[j]) →
      (hlenτ' : τs'.length = ρs'.length) →
      (∀ j (hj : j < τs'.length), BC.Value.EndLifetimes D Alpha τs'[j] ρs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), EndLifetimes D Alpha υs[k] υs'[k]) →
      EndLifetimes D Alpha v v'
  /-- EndValue-Bottom-None: as in BC, the stored BC type is only a
      memory-layout witness, so it may be replaced by any compatible type. -/
  | botNone : ∀ {v v' : Value} {τ τ' : BC.Value},
      v = .bot none τ →
      v' = .bot none τ' →
      BC.Compat D τ τ' →
      EndLifetimes D Alpha v v'
  /-- EndValue-Bottom-Some -/
  | botSome : ∀ {v v' v₀ v'₀ : Value} {τ τ' : BC.Value},
      v = .bot (some v₀) τ →
      v' = .bot (some v'₀) τ' →
      EndLifetimes D Alpha v₀ v'₀ →
      BC.Compat D τ τ' →
      EndLifetimes D Alpha v v'

def Env.noLifetimeFor (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.noLifetimeFor Alpha

def Env.EndLifetimes (D : BC.DeclCtx) (Alpha : Finset Lifetime)
    (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' =>
      p.1.binder = p'.1.binder ∧
      BC.Value.EndLifetimes D Alpha p.1.ty p'.1.ty ∧
      Value.EndLifetimes D Alpha p.2 p'.2)
    Ω.bindings Ω'.bindings

def Value.substLifetimes (σ : Lifetime → Lifetime) : Value → Value
  | .lit l => .lit l
  | .var name v => .var name (v.substLifetimes σ)
  | .tuple vs => .tuple (vs.map (Value.substLifetimes σ))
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
  | .adt T n? cons αs τs βs τs' vs =>
      .adt T n? cons (αs.map (fun α => α.map σ))
        (τs.map (BC.Value.substLifetimes σ))
        (βs.map (fun β => β.map σ))
        (τs'.map (BC.Value.substLifetimes σ))
        (vs.map (Value.substLifetimes σ))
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

def EnvSubtype (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Subtype D Δ Γ Ω.loanSet p.2 p'.2)
    Ω.bindings Ω'.bindings

def EndingHasType (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (v : Value) (τ : BC.Value) : Prop :=
  ∃ τ_v τ'_v τ',
    ToBC v τ_v ∧
    BC.Value.EndLifetimes D Alpha τ_v τ'_v ∧
    BC.Value.EndLifetimes D Alpha τ τ' ∧
    BC.Subtype D Δ.toBC Γ τ'_v τ'

/-- Recursive endability for LLBCα values. `hidden` is true inside values
    omitted from the current BC environment. -/
def Value.Endable
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (hidden : Bool) : Value → Prop
  | .lit _ => True
  | .var _ v => v.Endable D Δ Γ Alpha hidden
  | .tuple vs => ∀ v ∈ vs, v.Endable D Δ Γ Alpha hidden
  | .mutLoan _ _ _ τ_f τs =>
      hidden = false →
      (latestFuture τ_f τs).Endable D Δ.toBC Γ Alpha
  | .mutBorrow _ _ α τ_p v_c =>
      if hidden then
        True
      else if α = none ∨ BC.LftMem α Alpha then
        HasType D Δ (Γ.killSet Alpha) v_c τ_p
      else
        v_c.Endable D Δ Γ Alpha hidden
  | .deadMutBorrow _ _ _ none => True
  | .deadMutBorrow _ _ _ (some v) =>
      v.Endable D Δ Γ Alpha true
  | .virtualMutLoan _ _ v τ_f τs =>
      v.Endable D Δ Γ Alpha true ∧
      (hidden = false →
        (latestFuture τ_f τs).Endable D Δ.toBC Γ Alpha)
  | .fakeMutLoan _ v =>
      v.Endable D Δ Γ Alpha hidden
  | .shrLoan _ _ v =>
      v.Endable D Δ Γ Alpha hidden
  | .shrBorrow .. => True
  | .deadShrBorrow _ _ none => True
  | .deadShrBorrow _ _ (some v) =>
      v.Endable D Δ Γ Alpha true
  | .box v => v.Endable D Δ Γ Alpha hidden
  -- Folded ADT fields are omitted from BC and are therefore hidden. A visible
  -- folded ADT retains BC endability for its declared field types.
  | .adt T _ cons _ _ βs τs' vs =>
      (hidden = false ∧ cons = false →
        (BC.Value.adt T βs τs').Endable D Δ.toBC Γ Alpha) ∧
      ∀ v ∈ vs, v.Endable D Δ Γ Alpha (if cons then hidden else true)
  | .bot none _ => True
  | .bot (some v) _ => v.Endable D Δ Γ Alpha true

abbrev Values.Endable
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (hidden : Bool) (vs : List Value) : Prop :=
  ∀ v ∈ vs, v.Endable D Δ Γ Alpha hidden

/-- Recursive endability of an LLBCα environment. Named bindings are visible
    to BC; anonymous bindings are hidden. -/
def Endable
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings,
    p.2.Endable D Δ Γ Alpha
      (match p.1.binder with
       | .anon => true
       | .named _ => false)

inductive DirectReorgEnd (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Alpha : Finset Lifetime)
    (Ω Ω' : Env) : Prop where
  | deadMutBorrow : ∀ {π : BC.Path} {α : Option Lifetime}
      {τ_p τ_c : BC.Value} {v_inner : Option Value},
      EnvRead Ω π (.deadMutBorrow α τ_p τ_c v_inner) →
      EnvWrite Ω π (.deadMutBorrow none τ_p τ_c v_inner) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  | deadShrBorrow : ∀ {π : BC.Path} {α : Option Lifetime}
      {τ : BC.Value} {v_inner : Option Value},
      EnvRead Ω π (.deadShrBorrow α τ v_inner) →
      EnvWrite Ω π (.deadShrBorrow none τ v_inner) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  | shrBorrowKeep : ∀ {π : BC.Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
      {τ : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
      LftDead Γ α →
      LftLive Γ α₀ →
      EnvWrite Ω π (.shrBorrow ℓ P α₀ τ₀ none τ) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  | shrBorrowKill : ∀ {π : BC.Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
      {τ : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
      LftDead Γ (some α₀) →
      EnvWrite Ω π (.deadShrBorrow none τ none) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  | shrLoan : ∀ {π : BC.Path} {ℓ : LoanId}
      {α : Option Lifetime} {v : Value},
      EnvRead Ω π (.shrLoan ℓ α v) →
      LftDead Γ α →
      EnvWrite Ω π (.shrLoan ℓ none v) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  | mutBorrowKeep : ∀ {π : BC.Path} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p : BC.Value} {v_c : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v_c) →
      LftDead Γ α →
      LftLive Γ α₀ →
      EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p v_c) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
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
      subtypedValSequence D Δ Γ Ω.loanSet v_c (τ_f :: τs) v_f →
      EnvWrite Ω₁ π_l (.fakeMutLoan α'_l v_f) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  | virtualMutLoan : ∀ {π : BC.Path} {α₀ α : Lifetime}
      {α' : Option Lifetime} {v v_f : Value}
      {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs) →
      LftDead Γ (some α₀) →
      ((LftLive Γ α ∧ α' = some α) ∨
        (LftDead Γ (some α) ∧ α' = none)) →
      subtypedValSequence D Δ Γ Ω.loanSet v (τ_f :: τs) v_f →
      EnvWrite Ω π (.fakeMutLoan α' v_f) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  | fakeMutLoan : ∀ {π : BC.Path} {α : Option Lifetime} {v : Value},
      EnvRead Ω π (.fakeMutLoan α v) →
      LftDead Γ α →
      EnvWrite Ω π (.fakeMutLoan none v) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'

def ReorgEnd (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Alpha : Finset Lifetime) (Ω Ω' : Env) : Prop :=
  Relation.ReflTransGen (DirectReorgEnd D Δ Γ Alpha) Ω Ω'

inductive DirectReorg (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop where
  | subtype :
      Γ' = Γ →
      EnvSubtype D Δ Γ Ω Ω' →
      Env.AllValidLifetimes Γ Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | freshLifetime : ∀ {α : Lifetime},
      Γ.fresh α →
      Γ' = Γ.addLive α →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | addConstraint : ∀ {α β : Lifetime},
      LftLive Γ α →
      LftLive Γ β →
      Γ' = Γ.addConstraint ⟨α, β⟩ →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | substLifetimes : ∀ {σ : Lifetime → Lifetime},
      Function.Injective σ →
      (∀ α ∈ Γ.frozen, σ α = α) →
      BC.LftCtx.substLifetimes σ Γ = Γ' →
      Env.substLifetimes σ Ω = Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | endLifetimes : ∀ {Alpha : Finset Lifetime} {Ωe : Env},
      BC.IsEndableLftGroup Γ Alpha →
      Endable D Δ Γ Alpha Ω →
      Γ' = Γ.endLifetimes Alpha →
      ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω Ωe →
      Ωe.noLifetimeFor Alpha →
      Env.EndLifetimes D Alpha Ωe Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'

def Reorg (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop :=
  Relation.ReflTransGen
    (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2)
    (Γ, Ω) (Γ', Ω')

end BorrowCheck.LLBCA
