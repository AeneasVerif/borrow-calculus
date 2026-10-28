module

public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetLoan

@[expose] public section

/-!
# The `chain_forget` head decomposition at an if-then-else (D-N3)

As at a box (`ChainForgetBox.lean`), a chain from `ifThenElse(s, σ₀, σ₁)` may wrap it in loans,
step under them, remove them, step the branches (ExtSubtype-IfThenElse), compose in the sealed
context, or forget the whole wrapped value (a *stop*). `IteSpine side a ρ` relates such a
wrapped if-then-else to the branch `side` under its shared-loan wrappers.

Unlike a box, a branch is forgotten at the `inside` of the if-then-else, so the decomposition
keeps `inside`. A stop forgets the branch at `inside = false` (ExtSubtype-Bot), or at
`inside = true` while the chain value holds a loan blocking forgettability outside a mutable
borrow (`FalseBlock`: the live loan wrapped by ExtSubtype-MutableLoan-Right, or a shared-loan
wrapper below no enclosing lifetime), which no later step removes
(`BC.ExtSubtype.falseBlock`); a dead ExtSubtype-MutableLoan-Right wrapper is transparent. When
a stop is rewrapped in a shared loan outside a mutable borrow, the enclosing lifetimes witnessing
its side condition must not be bindable: the chain contexts forbid none of the enclosing
shared-loan lifetimes (the budget avoids them).

Proof-only. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}

/-- `a` is an if-then-else wrapped in loans, and `ρ` is its branch `side` under the shared-loan
    wrappers of `a` (the mutable and reserved loan wrappers are dropped). Proof-only. -/
inductive IteSpine (side : Bool) : BC.Value → BC.Value → Prop where
  | head {a τ₀ τ₁ : BC.Value} {s : SymbolId} :
      a = .ifThenElse s τ₀ τ₁ → IteSpine side a (cond side τ₁ τ₀)
  | mutLoan {a a' ρ : BC.Value} {α : Option Lifetime} :
      a = .mutLoan α a' → IteSpine side a' ρ → IteSpine side a ρ
  | resLoan {a a' τ_p τ_c ρ : BC.Value} {α β : Option Lifetime} :
      a = .resLoan α τ_p τ_c β a' → IteSpine side a' ρ → IteSpine side a ρ
  | shrLoan {a a' ρ ρ' : BC.Value} {α : Option Lifetime} :
      a = .shrLoan α a' → ρ = .shrLoan α ρ' → IteSpine side a' ρ' → IteSpine side a ρ

/-- The heads an `IteSpine` source may have. -/
def IteSpineHead : BC.Value → Prop
  | .ifThenElse _ _ _ => True
  | .mutLoan _ _ => True
  | .shrLoan _ _ => True
  | .resLoan _ _ _ _ _ => True
  | _ => False

namespace IteSpine

variable {side : Bool}

theorem head_ok {a ρ : BC.Value} (h : IteSpine side a ρ) : IteSpineHead a := by
  cases h with
  | head he => subst he; trivial
  | mutLoan he _ => subst he; trivial
  | resLoan he _ => subst he; trivial
  | shrLoan he _ _ => subst he; trivial

theorem ite_inv {s : SymbolId} {τ₀ τ₁ ρ : BC.Value} (h : IteSpine side (.ifThenElse s τ₀ τ₁) ρ) :
    ρ = cond side τ₁ τ₀ := by
  cases h with
  | head he => cases he; rfl
  | mutLoan he _ => cases he
  | resLoan he _ => cases he
  | shrLoan he _ _ => cases he

theorem mutLoan_inv {α : Option BC.LftVar} {τ ρ : BC.Value} (h : IteSpine side (.mutLoan α τ) ρ) :
    IteSpine side τ ρ := by
  cases h with
  | mutLoan he hi =>
    injection he with _ hτ
    subst hτ
    exact hi
  | head he => cases he
  | resLoan he _ => cases he
  | shrLoan he _ _ => cases he

theorem resLoan_inv {α β : Option BC.LftVar} {τ_p τ_c τ_f ρ : BC.Value}
    (h : IteSpine side (.resLoan α τ_p τ_c β τ_f) ρ) : IteSpine side τ_f ρ := by
  cases h with
  | resLoan he hi =>
    injection he with _ _ _ _ hτ
    subst hτ
    exact hi
  | head he => cases he
  | mutLoan he _ => cases he
  | shrLoan he _ _ => cases he

theorem shrLoan_inv {α : Option Lifetime} {τ ρ : BC.Value} (h : IteSpine side (.shrLoan α τ) ρ) :
    ∃ ρ', ρ = .shrLoan α ρ' ∧ IteSpine side τ ρ' := by
  cases h with
  | shrLoan he hρ hi =>
    injection he with hα hτ
    rw [BC.LftVar.monadLift_inj] at hα
    subst hα hτ
    exact ⟨_, hρ, hi⟩
  | head he => cases he
  | mutLoan he _ => cases he
  | resLoan he _ => cases he

end IteSpine

/-- Replacing dead lifetimes keeps an `IteSpine` head. -/
theorem IteSpineHead.replaceDead_ne_fnPtr {τ : BC.Value} (h : IteSpineHead τ) {Γ : BC.LftCtx}
    {γ : Lifetime} {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value}
    {τ' : BC.Value} :
    BC.Value.replaceDead Γ γ τ ≠ .fnPtr n C τs τ' := by
  cases τ with
  | ifThenElse _ _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | mutLoan _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | shrLoan _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | resLoan _ _ _ _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | lit _ | var _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | resBorrow _ _ _ _
  | bot _ | fnPtr _ _ _ _ | adt _ _ _ | cons _ _ _ _ | symbolic _ _ | box _ =>
    simp [IteSpineHead] at h

/-! ### Forgetting a wrapped if-then-else -/

section Forget

variable {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool}

theorem _root_.BorrowCheck.BC.ExtForgettable.ifThenElse_inv' {s : SymbolId} {τ₀ τ₁ : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.ifThenElse s τ₀ τ₁)) :
    BC.ExtForgettable D Δ Γ μ Α inside τ₀ ∧ BC.ExtForgettable D Δ Γ μ Α inside τ₁ := by
  cases h with
  | ifThenElse hv h₀ h₁ => cases hv; exact ⟨h₀, h₁⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
  | shrLoan hv | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv
  | struct hv | symbolic hv => cases hv

theorem _root_.BorrowCheck.BC.ExtForgettable.shrLoan_inv_full {α : Option Lifetime}
    {τ : BC.Value} (h : BC.ExtForgettable D Δ Γ μ Α inside (.shrLoan α τ)) :
    Γ.NotForbidden α ∧ BC.ExtForgettable D Δ (Γ.restrict α) μ (insert α Α) inside τ ∧
      (inside = true ∨ BC.LftDead Γ.ctx α ∨
        ∃ γ ∈ Α, Γ.NotForbidden γ ∧ BC.LftLe Γ.ctx α γ) := by
  cases h with
  | shrLoan hv hnf hτ hor =>
      injection hv with hα hτ'
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hτ'
      exact ⟨hnf, hτ, hor⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

end Forget

/-- Forgetting at `inside = true` from forgetting at either `inside`. -/
theorem xf_true_of {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {i : Bool}
    {τ : BC.Value} (h : BC.ExtForgettable D Δ Γ μ Α i τ) :
    BC.ExtForgettable D Δ Γ μ Α true τ := by
  cases i with
  | false => exact h.inside_true
  | true => exact h

/-- Rewrapping a component forgotten in a context binding a part of the restricted bindable
    lifetimes in its shared loan, at any `inside`. -/
theorem xf_shrLoan_rewrap {Γ : BC.ExtLftCtx} {α : Option Lifetime} {X : Finset Lifetime}
    {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {ρ : BC.Value}
    (hnf : ∀ a, α = some a → a ∉ X) (hX : X ⊆ (Γ.restrict α).exists)
    (hx : BC.ExtForgettable D Δ ⟨Γ.ctx, X, ∅⟩ μ (insert α Α) inside ρ)
    (hor : inside = true ∨ BC.LftDead Γ.ctx α ∨
      ∃ γ ∈ Α, Γ.NotForbidden γ ∧ BC.LftLe Γ.ctx α γ) :
    BC.ExtForgettable D Δ ⟨Γ.ctx, X, ∅⟩ μ Α inside (.shrLoan α ρ) := by
  have hle : ∀ γ ∈ X, BC.LftLe Γ.ctx α (some γ) := by
    intro γ hγ
    have := hX hγ
    simp only [BC.ExtLftCtx.restrict, Finset.mem_filter] at this
    exact this.2
  have hXΓ : X ⊆ Γ.exists := hX.trans (restrict_exists_subset Γ α)
  refine .shrLoan rfl ?_ ?_ ?_
  · intro a ha hmem
    simp only [BC.ExtLftCtx.forbidden, Finset.union_empty] at hmem
    exact hnf a ha hmem
  · rw [restrict_of_le hle]
    exact hx
  · rcases hor with h | h | ⟨γ, hγ, hnfγ, hαγ⟩
    case inl => exact Or.inl h
    case inr.inl => exact Or.inr (Or.inl h)
    case inr.inr => exact Or.inr (Or.inr ⟨γ, hγ, notForbidden_sub hnfγ hXΓ, hαγ⟩)

/-- **Forgetting a wrapped if-then-else forgets its branch**, at the same `μ^?` and `inside`, in
    a context binding a part of the bindable lifetimes. -/
theorem IteSpine.xf {side : Bool} {Γ₀ : BC.LftCtx} :
    ∀ {a ρ : BC.Value}, IteSpine side a ρ → ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
      {Α : BC.LftSet} {inside : Bool}, Γ.ctx = Γ₀ →
      BC.ExtForgettable D Δ Γ μ Α inside a →
      ∃ X ⊆ Γ.exists, BC.ExtForgettable D Δ ⟨Γ₀, X, ∅⟩ μ Α inside ρ := by
  intro a ρ h
  induction h with
  | head he =>
    intro Γ μ Α inside hΓ hf
    subst he
    obtain ⟨h₀, h₁⟩ := hf.ifThenElse_inv'
    refine ⟨Γ.exists, subset_refl _, ?_⟩
    rw [← hΓ]
    cases side with
    | false => exact xf_dropConsumed h₀
    | true => exact xf_dropConsumed h₁
  | mutLoan he _ ih =>
    intro Γ μ Α inside hΓ hf
    subst he
    obtain ⟨X, hX, hx⟩ := ih (Γ := Γ.seal) hΓ hf.mutLoan_inv'
    exact ⟨X, hX.trans (by simp), hx⟩
  | resLoan he _ ih =>
    intro Γ μ Α inside hΓ hf
    subst he
    obtain ⟨X, hX, hx⟩ := ih (Γ := Γ.seal) hΓ hf.resLoan_inv'.mutLoan_inv'
    exact ⟨X, hX.trans (by simp), hx⟩
  | @shrLoan a a' ρ ρ' α he hρ _ ih =>
    intro Γ μ Α inside hΓ hf
    subst he hρ hΓ
    obtain ⟨hnf, hin, hor⟩ := hf.shrLoan_inv_full
    obtain ⟨X, hX, hx⟩ := ih (Γ := Γ.restrict α) rfl hin
    refine ⟨X, hX.trans (restrict_exists_subset Γ α), ?_⟩
    exact xf_shrLoan_rewrap (fun a ha hmem => hnf a ha
      (Finset.mem_union_left _ (restrict_exists_subset Γ α (hX hmem)))) hX hx hor

/-! ### One step -/

/-- A stop: the branch is forgotten at `μ^? = ∅`, as it is (binding a part of the bindable
    lifetimes of `Γ`) or after one step binding nothing (binding nothing), at `inside = false`,
    or at `inside = true` while the step's result `b` holds a blocking loan. Proof-only. -/
def IteStop (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ₀ : BC.LftCtx) (Γ : BC.ExtLftCtx)
    (Α : BC.LftSet) (b ρ : BC.Value) : Prop :=
  (∃ X ⊆ Γ.exists, ∃ i : Bool, BC.ExtForgettable D Δ ⟨Γ₀, X, ∅⟩ none Α i ρ ∧
      (i = false ∨ FalseBlock Γ₀ Α b)) ∨
    ∃ ρ', BC.ExtSubtype D Δ (.ext Γ₀) Α .regular ρ ρ' ∧ ∃ i : Bool,
      BC.ExtForgettable D Δ (.ext Γ₀) none Α i ρ' ∧ (i = false ∨ FalseBlock Γ₀ Α b)

/-- The outcome of one step from a wrapped if-then-else. Proof-only. -/
def IteStepResult (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (side : Bool) (Γ₀ : BC.LftCtx)
    (Γ : BC.ExtLftCtx) (Α : BC.LftSet) (b ρ : BC.Value) : Prop :=
  (∃ ρ', IteSpine side b ρ' ∧ BoxSeg D Δ Γ₀ Γ Α ρ ρ') ∨ IteStop D Δ Γ₀ Γ Α b ρ

namespace IteStop

variable {Γ₀ : BC.LftCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {b b' ρ : BC.Value}

/-- A stop whose blocking loan is kept by the step's result. -/
theorem mapB (h : IteStop D Δ Γ₀ Γ Α b ρ) (f : FalseBlock Γ₀ Α b → FalseBlock Γ₀ Α b') :
    IteStop D Δ Γ₀ Γ Α b' ρ := by
  rcases h with ⟨X, hX, i, hx, hb⟩ | ⟨ρ', hs, i, hx, hb⟩
  case inl => exact Or.inl ⟨X, hX, i, hx, hb.imp_right f⟩
  case inr => exact Or.inr ⟨ρ', hs, i, hx, hb.imp_right f⟩

/-- A stop in the sealed context is a stop. -/
theorem ofSeal (h : IteStop D Δ Γ.ctx Γ.seal Α b ρ) : IteStop D Δ Γ.ctx Γ Α b ρ := by
  rcases h with ⟨X, hX, i, hx, hb⟩ | h
  case inl =>
    refine Or.inl ⟨X, ?_, i, hx, hb⟩
    intro x hx'
    exact absurd (hX hx') (by simp)
  case inr => exact Or.inr h

/-- A segment binding nothing followed by a stop in the sealed context is a stop. -/
theorem ofSeal_after {ρ₁ : BC.Value} (hs : BoxBaseSeg D Δ Γ.ctx Α ρ ρ₁)
    (h : IteStop D Δ Γ.ctx Γ.seal Α b ρ₁) : IteStop D Δ Γ.ctx Γ Α b ρ := by
  rcases hs with rfl | hs
  case inl => exact h.ofSeal
  case inr =>
    rcases h with ⟨X, hX, i, hx, hb⟩ | ⟨ρ', hs', i, hx, hb⟩
    case inl =>
      have hX0 : X = ∅ := Finset.subset_empty.mp (by simpa using hX)
      subst hX0
      exact Or.inr ⟨ρ₁, hs, i, hx, hb⟩
    case inr =>
      rcases BoxBaseSeg.trans (Or.inr hs) (Or.inr hs') with h | h
      case inl =>
        subst h
        exact Or.inl ⟨∅, Finset.empty_subset _, i, hx, hb⟩
      case inr => exact Or.inr ⟨_, h, i, hx, hb⟩

end IteStop

/-- The enclosing shared-loan lifetimes are not forbidden in the sealed context. -/
theorem nfA_seal {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    (h : ∀ γ ∈ Α, Γ.NotForbidden γ) : ∀ γ ∈ Α, Γ.seal.NotForbidden γ :=
  fun γ hγ => (h γ hγ).mono (by rw [BC.ExtLftCtx.forbidden_seal])

theorem nfA_restrict {Γ : BC.ExtLftCtx} {Α : BC.LftSet} (α : Option Lifetime)
    (h : ∀ γ ∈ Α, Γ.NotForbidden γ) : ∀ γ ∈ Α, (Γ.restrict α).NotForbidden γ :=
  fun γ hγ => (h γ hγ).mono (by rw [BC.ExtLftCtx.forbidden_restrict])

theorem nfA_insert {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {β : Option Lifetime}
    (h : ∀ γ ∈ Α, Γ.NotForbidden γ) (hβ : Γ.NotForbidden β) :
    ∀ γ ∈ insert β Α, Γ.NotForbidden γ := by
  intro γ hγ
  rcases Finset.mem_insert.mp hγ with rfl | hγ
  case inl => exact hβ
  case inr => exact h γ hγ

theorem live_seal {Γ : BC.ExtLftCtx} :
    ∀ γ ∈ Γ.seal.exists, ¬ BC.LftDead Γ.seal.ctx (some γ) := by
  intro γ hγ
  exact absurd hγ (by simp)

/-- A stop at a shared loan whose lifetime grows from `α` to `β`, or is removed (then
    `β ∈ Α`), or is dead (then `β = α`): the stop of the payload, at the enclosing set
    `insert β Α` (grows) or `Α` (removed, dead), rewrapped in the component's shared loan of
    lifetime `α`. Outside a mutable borrow, either the result blocks (`β` below no lifetime of
    `Α`), or `β` is dead or below a non-forbidden lifetime of `Α`, which then witnesses the side
    condition of the rewrap. -/
theorem rewrap_first {Γ : BC.ExtLftCtx} {Α Αin : BC.LftSet} {α β : Option Lifetime}
    {X : Finset Lifetime} {i : Bool} {ρ_in b b_in : BC.Value}
    (hnfα : ∀ a, α = some a → a ∉ X) (hX : X ⊆ (Γ.restrict α).exists)
    (hx : BC.ExtForgettable D Δ ⟨Γ.ctx, X, ∅⟩ none Αin i ρ_in)
    (hin : Αin ⊆ insert β Α) (hle : BC.LftLe Γ.ctx α β)
    (hβ : (BC.LftDead Γ.ctx β ∨ ∃ γ ∈ Α, Γ.NotForbidden γ ∧ BC.LftLe Γ.ctx β γ) ∨
      FalseBlock Γ.ctx Α b)
    (hb : i = false ∨ FalseBlock Γ.ctx Αin b_in)
    (hpush : FalseBlock Γ.ctx Αin b_in → FalseBlock Γ.ctx Α b) :
    ∃ i' : Bool, BC.ExtForgettable D Δ ⟨Γ.ctx, X, ∅⟩ none Α i' (.shrLoan α ρ_in) ∧
      (i' = false ∨ FalseBlock Γ.ctx Α b) := by
  have hXΓ : X ⊆ Γ.exists := hX.trans (restrict_exists_subset Γ α)
  have htrue : BC.ExtForgettable D Δ ⟨Γ.ctx, X, ∅⟩ none Α true (.shrLoan α ρ_in) :=
    xf_shrLoan_rewrap hnfα hX (xf_true_of hx).change_alpha_inside (Or.inl rfl)
  rcases hb with rfl | hB
  case inr => exact ⟨true, htrue, Or.inr (hpush hB)⟩
  case inl =>
    rcases hβ with hgood | hB
    case inr => exact ⟨true, htrue, Or.inr hB⟩
    case inl =>
      refine ⟨false, xf_shrLoan_rewrap hnfα hX (hx.change_alpha fun γ hγ => ?_) ?_, Or.inl rfl⟩
      · rcases Finset.mem_insert.mp (hin hγ) with rfl | hγ'
        case inl =>
          rcases hgood with hd | ⟨δ, hδ, hnfδ, hβδ⟩
          case inl => exact Or.inr (Or.inl hd)
          case inr =>
            exact Or.inr (Or.inr (Or.inr ⟨δ, Finset.mem_insert_of_mem hδ,
              notForbidden_sub hnfδ hXΓ, hβδ⟩))
        case inr => exact Or.inr (Or.inr (Or.inl (Finset.mem_insert_of_mem hγ')))
      · rcases hgood with hd | ⟨δ, hδ, hnfδ, hβδ⟩
        case inl => exact Or.inr (Or.inl (hd.leDead hle))
        case inr => exact Or.inr (Or.inr ⟨δ, hδ, hnfδ, .trans hle hβδ⟩)

/-- The side condition of a shared loan of lifetime `β` at `Α`: it holds (dead, or below a
    lifetime of `Α`, all of which are non-forbidden) or the loan blocks. -/
theorem shr_side {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {β : Option Lifetime}
    (hnfΑ : ∀ γ ∈ Α, Γ.NotForbidden γ) {τ : BC.Value} :
    (BC.LftDead Γ.ctx β ∨ ∃ γ ∈ Α, Γ.NotForbidden γ ∧ BC.LftLe Γ.ctx β γ) ∨
      FalseBlock Γ.ctx Α (.shrLoan β τ) := by
  rcases shrLoan_bad_or_good Γ.ctx Α β with ⟨hl, hnb⟩ | hgood
  case inl => exact Or.inr (.shrLoanBad rfl hl hnb)
  case inr =>
    rcases hgood with hd | ⟨γ, hγ, hβγ⟩
    case inl => exact Or.inl (Or.inl hd)
    case inr => exact Or.inl (Or.inr ⟨γ, hγ, hnfΑ γ hγ, hβγ⟩)

/-- A second-form stop (one step binding nothing, then forgetting binding nothing) rewrapped in
    a shared loan of lifetime `β`, in `ext(Γ₀)` (where nothing is forbidden). -/
theorem rewrap_ext {Γ₀ : BC.LftCtx} {Α Αin : BC.LftSet} {β : Option Lifetime}
    {i : Bool} {ρ' b b_in : BC.Value}
    (hx : BC.ExtForgettable D Δ (.ext Γ₀) none (insert β Α) i ρ')
    (hβ : (BC.LftDead Γ₀ β ∨ ∃ γ ∈ Α, BC.LftLe Γ₀ β γ) ∨ FalseBlock Γ₀ Α b)
    (hb : i = false ∨ FalseBlock Γ₀ Αin b_in)
    (hpush : FalseBlock Γ₀ Αin b_in → FalseBlock Γ₀ Α b) :
    ∃ i' : Bool, BC.ExtForgettable D Δ (.ext Γ₀) none Α i' (.shrLoan β ρ') ∧
      (i' = false ∨ FalseBlock Γ₀ Α b) := by
  have nf := BC.ExtLftCtx.notForbidden_ext Γ₀
  have htrue : BC.ExtForgettable D Δ (.ext Γ₀) none Α true (.shrLoan β ρ') := by
    refine .shrLoan rfl (nf _) ?_ (Or.inl rfl)
    rw [BC.ExtLftCtx.restrict_ext]
    exact xf_true_of hx
  rcases hb with rfl | hB
  case inr => exact ⟨true, htrue, Or.inr (hpush hB)⟩
  case inl =>
    rcases hβ with hgood | hB
    case inr => exact ⟨true, htrue, Or.inr hB⟩
    case inl =>
      refine ⟨false, .shrLoan rfl (nf _) (by rw [BC.ExtLftCtx.restrict_ext]; exact hx) ?_,
        Or.inl rfl⟩
      rcases hgood with hd | ⟨γ, hγ, hβγ⟩
      case inl => exact Or.inr (Or.inl hd)
      case inr => exact Or.inr (Or.inr ⟨γ, hγ, nf _, hβγ⟩)

theorem shr_side_ext {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {β : Option Lifetime}
    {τ : BC.Value} :
    (BC.LftDead Γ₀ β ∨ ∃ γ ∈ Α, BC.LftLe Γ₀ β γ) ∨ FalseBlock Γ₀ Α (.shrLoan β τ) := by
  rcases shrLoan_bad_or_good Γ₀ Α β with ⟨hl, hnb⟩ | hgood
  case inl => exact Or.inr (.shrLoanBad rfl hl hnb)
  case inr => exact Or.inl hgood

/-- **One step from a wrapped if-then-else** in a regular-mode chain context: the step is
    simulated on the branch by at most one step, or is a stop. The bindable lifetimes are not
    dead, and the enclosing shared-loan lifetimes are not forbidden. -/
theorem IteSpine.step {side : Bool} {Γ₀ : BC.LftCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value} (h : BC.ExtSubtype D Δ Γ Α m a b)
    (hm : m = .regular) (hΓ : Γ.ctx = Γ₀) (hlive : ∀ γ ∈ Γ.exists, ¬ BC.LftDead Γ₀ (some γ))
    (hnfΑ : ∀ γ ∈ Α, Γ.NotForbidden γ)
    {ρ : BC.Value} (hR : IteSpine side a ρ) : IteStepResult D Δ side Γ₀ Γ Α b ρ := by
  subst hΓ
  revert hR
  revert ρ
  revert hnfΑ
  revert hlive
  revert hm
  apply BC.ExtSubtype.recAll
    (motive_1 := fun Γ Α m a b _ => m = .regular →
      (∀ γ ∈ Γ.exists, ¬ BC.LftDead Γ.ctx (some γ)) → (∀ γ ∈ Α, Γ.NotForbidden γ) →
      ∀ ρ : BC.Value, IteSpine side a ρ → IteStepResult D Δ side Γ.ctx Γ Α b ρ)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case covariant | contravariant | invariant | fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr
    | fTuple | fMutLoan | fShrLoan | fMutBorrow | fResBorrow | fResLoan | fAdt | fCons
    | fConsExists | fStruct | fSymbolic | fIfThenElse =>
    intros
    trivial
  case literalValue | mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight
    | tuple | adt | cons | consAdt | adtStruct | symbolicElim | symbolicSubtype | box =>
    intros
    subst_vars
    exact absurd ‹IteSpine _ _ _›.head_ok (by simp [IteSpineHead])
  case sharedShrLoanLeft | sharedBot | sharedMutLoanRight | sharedResLoan
    | sharedResLoanActivate =>
    intros
    subst_vars
    exact absurd ‹BC.ExtSubtypeMode.IsShared _› (by simp [BC.ExtSubtypeMode.IsShared])
  case mutBorrowExists | sharedMutLoanExists | sharedResLoanExists | sharedResBorrowExists
    | sharedAdtStructView | sharedConsAdtView =>
    intros
    subst_vars
    contradiction
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrep
    intros
    exact absurd hrep ‹IteSpine _ _ _›.head_ok.replaceDead_ne_fnPtr
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ _ _ ρ hR
    subst he₀ he₁
    exact Or.inl ⟨ρ, hR, Or.inl rfl⟩
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ s₀ s₁ ih₀ ih₁ hm hlive hnfΑ ρ hR
    have hnfS := nfA_seal hnfΑ
    rcases ih₀ hm live_seal hnfS ρ hR with ⟨ρ₁, hR₁, hs₁⟩ | hst
    case inl =>
      rcases ih₁ hm live_seal hnfS ρ₁ hR₁ with ⟨ρ₂, hR₂, hs₂⟩ | hst
      case inl =>
        exact Or.inl ⟨ρ₂, hR₂, (BoxSeg.ofSeal hs₁).trans (BoxSeg.ofSeal hs₂) |>.toSeg⟩
      case inr => exact Or.inr (IteStop.ofSeal_after (BoxSeg.ofSeal hs₁) hst)
    case inr =>
      subst hm
      exact Or.inr (hst.mapB (fun hB => s₁.falseBlock (by simp [BC.ExtSubtypeMode.IsShared])
        hB)).ofSeal
  case ifThenElse =>
    intro Γ Α m v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ h₀ h₁ _ _ hm _ _ ρ hR
    subst he₀ he₁ hm
    rw [hR.ite_inv]
    refine Or.inl ⟨cond side τ'₁ τ'₀, .head rfl, Or.inr (Or.inl ?_)⟩
    cases side with
    | false => exact h₀
    | true => exact h₁
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ _ hxf _ _ _ _ _ _ ρ hR
    subst he₀
    obtain ⟨X, hX, hx⟩ := hR.xf rfl hxf
    exact Or.inr (Or.inl ⟨X, hX, false, hx, Or.inl rfl⟩)
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ hxf ih _ hm _ hnfΑ ρ hR
    subst he₀ he₁ hm
    by_cases hd : BC.LftDead Γ.ctx α
    case pos =>
      have hk : Γ.seal.kill α = Γ.seal := by
        simp [BC.ExtLftCtx.kill, BC.ExtLftCtx.seal, BC.LftCtx.kill_eq_of_dead hd]
      have ih' := ih rfl (by rw [hk]; exact live_seal) (by rw [hk]; exact nfA_seal hnfΑ) ρ hR
      rw [hk] at ih'
      rcases ih' with ⟨ρ', hR', hs⟩ | hst
      case inl => exact Or.inl ⟨ρ', .mutLoan rfl hR', (BoxSeg.ofSeal hs).toSeg⟩
      case inr => exact Or.inr (hst.mapB (fun hB => .mutLoanInner rfl hB)).ofSeal
    case neg =>
      obtain ⟨X, hX, hx⟩ := hR.xf rfl hxf
      exact Or.inr (Or.inl ⟨X, hX, true, hx, Or.inr (.mutLoanLive rfl hd)⟩)
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hm _ hnfΑ ρ hR
    subst he₀ he₁ hm
    rcases ih rfl live_seal (nfA_seal hnfΑ) ρ hR.mutLoan_inv with ⟨ρ', hR', hs⟩ | hst
    case inl => exact Or.inl ⟨ρ', .mutLoan rfl hR', (BoxSeg.ofSeal hs).toSeg⟩
    case inr => exact Or.inr (hst.mapB (fun hB => .mutLoanInner rfl hB)).ofSeal
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hm _ hnfΑ ρ hR
    subst he₀ he₁ hm
    rcases ih rfl live_seal (nfA_seal hnfΑ) ρ hR with ⟨ρ', hR', hs⟩ | hst
    case inl => exact Or.inl ⟨ρ', .mutLoan rfl hR', (BoxSeg.ofSeal hs).toSeg⟩
    case inr => exact Or.inr (hst.mapB (fun hB => .mutLoanInner rfl hB)).ofSeal
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ihf hm
      _ hnfΑ ρ hR
    subst he₀ he₁ hm
    rcases ihf rfl live_seal (nfA_seal hnfΑ) ρ hR.resLoan_inv with ⟨ρ', hR', hs⟩ | hst
    case inl => exact Or.inl ⟨ρ', .resLoan rfl hR', (BoxSeg.ofSeal hs).toSeg⟩
    case inr => exact Or.inr (hst.mapB (fun hB => .resLoanInner rfl hB)).ofSeal
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ihf hm _ hnfΑ ρ hR
    subst he₀ he₁ hm
    rcases ihf rfl live_seal (nfA_seal hnfΑ) ρ hR.resLoan_inv with ⟨ρ', hR', hs⟩ | hst
    case inl => exact Or.inl ⟨ρ', .mutLoan rfl hR', (BoxSeg.ofSeal hs).toSeg⟩
    case inr => exact Or.inr (hst.mapB (fun hB => .mutLoanInner rfl hB)).ofSeal
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ _ _ ρ hR
    subst he₀ he₁
    exact Or.inl ⟨ρ, .resLoan rfl hR.mutLoan_inv, Or.inl rfl⟩
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm hlive hnfΑ ρ hR
    subst he₀ he₁ hm
    exact ih rfl hlive hnfΑ ρ hR.mutLoan_inv
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle hnf _ ih hm hlive hnfΑ ρ hR
    subst he₀ he₁ hm
    obtain ⟨ρ_in, rfl, hR'⟩ := hR.shrLoan_inv
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    have hnfR : ∀ γ ∈ insert β Α, (Γ.restrict α).NotForbidden γ :=
      nfA_restrict α (nfA_insert hnfΑ hnf.2)
    have nf := BC.ExtLftCtx.notForbidden_ext Γ.ctx
    rcases ih rfl hlR hnfR ρ_in hR' with ⟨ρ', hR'', hs⟩ | hst
    case inl =>
      refine Or.inl ⟨.shrLoan β ρ', .shrLoan rfl rfl hR'', ?_⟩
      rcases hs with rfl | hs | hs
      case inl =>
        refine Or.inr (Or.inr (.shrLoan rfl rfl hle ⟨nf _, nf _⟩ ?_))
        rw [BC.ExtLftCtx.restrict_ext]
        exact BC.ExtSubtype.refl_ext _
      case inr.inl => exact Or.inr (Or.inl (.shrLoan rfl rfl hle hnf hs))
      case inr.inr =>
        refine Or.inr (Or.inr (.shrLoan rfl rfl hle ⟨nf _, nf _⟩ ?_))
        rw [BC.ExtLftCtx.restrict_ext]
        exact hs
    case inr =>
      rcases hst with ⟨X, hX, i, hx, hb⟩ | ⟨ρ', hs, i, hx, hb⟩
      case inl =>
        obtain ⟨i', hx', hb'⟩ := rewrap_first (b := .shrLoan β _)
          (fun a ha hmem => hnf.1 a ha
            (Finset.mem_union_left _ (restrict_exists_subset Γ α (hX hmem))))
          hX hx subset_rfl hle (shr_side hnfΑ) hb (fun hB => .shrLoanInner rfl hB)
        exact Or.inr (Or.inl ⟨X, hX.trans (restrict_exists_subset Γ α), i', hx', hb'⟩)
      case inr =>
        obtain ⟨i', hx', hb'⟩ := rewrap_ext (b := .shrLoan β _) hx shr_side_ext hb
          (fun hB => .shrLoanInner rfl hB)
        refine Or.inr (Or.inr ⟨.shrLoan β ρ', .shrLoan rfl rfl hle ⟨nf _, nf _⟩ ?_, i', hx', hb'⟩)
        rw [BC.ExtLftCtx.restrict_ext]
        exact hs
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hfn hβ hle hnf _ ih hm hlive hnfΑ ρ hR
    subst he₀ he₁ hm
    obtain ⟨ρ_in, rfl, hR'⟩ := hR.shrLoan_inv
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    have nf := BC.ExtLftCtx.notForbidden_ext Γ.ctx
    rcases ih rfl hlR (nfA_restrict α hnfΑ) ρ_in hR' with ⟨ρ', hR'', hs⟩ | hst
    case inl =>
      refine Or.inl ⟨ρ', hR'', ?_⟩
      rcases hs with rfl | hs | hs
      case inl =>
        refine Or.inr (Or.inr (.shrLoanSubsumed rfl rfl hfn hβ hle ⟨nf _, nf _⟩ ?_))
        rw [BC.ExtLftCtx.restrict_ext]
        exact BC.ExtSubtype.refl_ext _
      case inr.inl => exact Or.inr (Or.inl (.shrLoanSubsumed rfl rfl hfn hβ hle hnf hs))
      case inr.inr =>
        refine Or.inr (Or.inr (.shrLoanSubsumed rfl rfl hfn hβ hle ⟨nf _, nf _⟩ ?_))
        rw [BC.ExtLftCtx.restrict_ext]
        exact hs
    case inr =>
      rcases hst with ⟨X, hX, i, hx, hb⟩ | ⟨ρ', hs, i, hx, hb⟩
      case inl =>
        obtain ⟨i', hx', hb'⟩ := rewrap_first (β := β)
          (fun a ha hmem => hnf.1 a ha
            (Finset.mem_union_left _ (restrict_exists_subset Γ α (hX hmem))))
          hX hx (Finset.subset_insert _ _) hle
          (Or.inl (Or.inr ⟨β, hβ, hnf.2, .refl rfl⟩)) hb id
        exact Or.inr (Or.inl ⟨X, hX.trans (restrict_exists_subset Γ α), i', hx', hb'⟩)
      case inr =>
        refine Or.inr (Or.inr ⟨ρ', .shrLoanSubsumed rfl rfl hfn hβ hle ⟨nf _, nf _⟩ ?_,
          i, hx, hb⟩)
        rw [BC.ExtLftCtx.restrict_ext]
        exact hs
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hfn hdead _ ih hm hlive hnfΑ ρ hR
    subst he₀ he₁ hm
    obtain ⟨ρ_in, rfl, hR'⟩ := hR.shrLoan_inv
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    rcases ih rfl hlR (nfA_restrict α hnfΑ) ρ_in hR' with ⟨ρ', hR'', hs⟩ | hst
    case inl =>
      refine Or.inl ⟨ρ', hR'', ?_⟩
      rcases hs with rfl | hs | hs
      case inl =>
        refine Or.inr (Or.inr (.shrLoanDeadLeft rfl rfl hfn hdead ?_))
        rw [BC.ExtLftCtx.restrict_ext]
        exact BC.ExtSubtype.refl_ext _
      case inr.inl => exact Or.inr (Or.inl (.shrLoanDeadLeft rfl rfl hfn hdead hs))
      case inr.inr =>
        refine Or.inr (Or.inr (.shrLoanDeadLeft rfl rfl hfn hdead ?_))
        rw [BC.ExtLftCtx.restrict_ext]
        exact hs
    case inr =>
      rcases hst with ⟨X, hX, i, hx, hb⟩ | ⟨ρ', hs, i, hx, hb⟩
      case inl =>
        obtain ⟨i', hx', hb'⟩ := rewrap_first (β := α)
          (fun a ha hmem => by
            subst ha
            exact hlive a (restrict_exists_subset Γ _ (hX hmem)) hdead)
          hX hx (Finset.subset_insert _ _) (.refl rfl) (Or.inl (Or.inl hdead)) hb id
        exact Or.inr (Or.inl ⟨X, hX.trans (restrict_exists_subset Γ α), i', hx', hb'⟩)
      case inr =>
        refine Or.inr (Or.inr ⟨ρ', .shrLoanDeadLeft rfl rfl hfn hdead ?_, i, hx, hb⟩)
        rw [BC.ExtLftCtx.restrict_ext]
        exact hs
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hnf _ ih hm hlive hnfΑ ρ hR
    subst he₀ he₁ hm
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    have hnfR : ∀ γ ∈ insert α Α, (Γ.restrict α).NotForbidden γ :=
      nfA_restrict α (nfA_insert hnfΑ hnf)
    have nf := BC.ExtLftCtx.notForbidden_ext Γ.ctx
    rcases ih rfl hlR hnfR ρ hR with ⟨ρ', hR'', hs⟩ | hst
    case inl =>
      refine Or.inl ⟨.shrLoan α ρ', .shrLoan rfl rfl hR'', ?_⟩
      rcases hs with rfl | hs | hs
      case inl =>
        refine Or.inr (Or.inr (.shrLoanRight rfl rfl (nf _) ?_))
        rw [BC.ExtLftCtx.restrict_ext]
        exact BC.ExtSubtype.refl_ext _
      case inr.inl => exact Or.inr (Or.inl (.shrLoanRight rfl rfl hnf hs))
      case inr.inr =>
        refine Or.inr (Or.inr (.shrLoanRight rfl rfl (nf _) ?_))
        rw [BC.ExtLftCtx.restrict_ext]
        exact hs
    case inr =>
      rcases hst with ⟨X, hX, i, hx, hb⟩ | ⟨ρ', hs, i, hx, hb⟩
      case inl =>
        have hXΓ : X ⊆ Γ.exists := hX.trans (restrict_exists_subset Γ α)
        refine Or.inr (Or.inl ⟨X, hXΓ, ?_⟩)
        rcases hb with rfl | hB
        case inr => exact ⟨true, (xf_true_of hx).change_alpha_inside, Or.inr (.shrLoanInner rfl hB)⟩
        case inl =>
          rcases shr_side (τ := τ') hnfΑ with hgood | hB
          case inr => exact ⟨true, hx.inside_true.change_alpha_inside, Or.inr hB⟩
          case inl =>
            refine ⟨false, hx.change_alpha fun γ hγ => ?_, Or.inl rfl⟩
            rcases Finset.mem_insert.mp hγ with rfl | hγ'
            case inl =>
              rcases hgood with hd | ⟨δ, hδ, hnfδ, hαδ⟩
              case inl => exact Or.inr (Or.inl hd)
              case inr => exact Or.inr (Or.inr (Or.inr ⟨δ, hδ, notForbidden_sub hnfδ hXΓ, hαδ⟩))
            case inr => exact Or.inr (Or.inr (Or.inl hγ'))
      case inr =>
        obtain ⟨i', hx', hb'⟩ := rewrap_ext (b := .shrLoan α _) hx shr_side_ext hb
          (fun hB => .shrLoanInner rfl hB)
        refine Or.inr (Or.inr ⟨.shrLoan α ρ', .shrLoanRight rfl rfl (nf _) ?_, i', hx', hb'⟩)
        rw [BC.ExtLftCtx.restrict_ext]
        exact hs

/-! ### Along a chain -/

section ChainLevel

variable {Δ : TyVarCtx}

/-- The outcome of a chain from a wrapped if-then-else: the branch follows the chain within the
    same budget, or stops (binding with the chain prefix at most the budget), at `inside = false`
    or while the chain's end holds a blocking loan. Proof-only. -/
def IteChainResult (D : BC.DeclCtx) (Δ : TyVarCtx) (side : Bool) (Γ₀ : BC.LftCtx)
    (Α : BC.LftSet) (Y : LftMultiset) (b ρ : BC.Value) : Prop :=
  (∃ ρ', IteSpine side b ρ' ∧ Chain D Δ (.ext Γ₀) Y Α .regular ρ ρ') ∨
    ∃ (Y' : LftMultiset) (X : Finset Lifetime) (ρ' : BC.Value) (i : Bool),
      (∀ γ, Y'.count γ + (if γ ∈ X then 1 else 0) ≤ Y.count γ) ∧
      Chain D Δ (.ext Γ₀) Y' Α .regular ρ ρ' ∧
      BC.ExtForgettable D Δ.toBC ⟨Γ₀, X, ∅⟩ none Α i ρ' ∧ (i = false ∨ FalseBlock Γ₀ Α b)

private theorem IteSpine.chain_aux {side : Bool} {Γ₀ : BC.LftCtx} {Α : BC.LftSet}
    {a ρ : BC.Value} (hR : IteSpine side a ρ) :
    ∀ (n : Nat) (τs : Fin (n + 1) → BC.Value) (Xs : Fin n → Finset Lifetime) (Y : LftMultiset),
      τs 0 = a →
      (∀ γ, (Finset.univ.filter (fun i => γ ∈ Xs i)).card ≤ Y.count γ) →
      (∀ i, ∀ γ ∈ Xs i, ¬ BC.LftDead Γ₀ (some γ)) →
      (∀ i, ∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Xs i) →
      (∀ i, BC.ExtSubtype D Δ.toBC
        ((BC.ExtLftCtx.ext Γ₀).withExists ((BC.ExtLftCtx.ext Γ₀).exists ∪ Xs i)) Α .regular
        (τs i.castSucc) (τs i.succ)) →
      IteChainResult D Δ side Γ₀ Α Y (τs (Fin.last n)) ρ := by
  intro n
  induction n with
  | zero =>
    intro τs Xs Y h0 _ _ _ _
    have e : τs (Fin.last 0) = τs 0 := rfl
    rw [e, h0]
    exact Or.inl ⟨ρ, hR, Chain.refl ρ⟩
  | succ n ih =>
    intro τs Xs Y h0 hY hlive hnfΑ hsteps
    let Ypre : LftMultiset :=
      ⟨fun γ => (Finset.univ.filter (fun i : Fin n => γ ∈ Xs i.castSucc)).card⟩
    have hYpre : ∀ γ, Ypre.count γ + (if γ ∈ Xs (Fin.last n) then 1 else 0) ≤ Y.count γ := by
      intro γ
      have h := hY γ
      rw [LftMultiset.card_filter_castSucc] at h
      exact h
    have hpre := ih (fun i => τs i.castSucc) (fun i => Xs i.castSucc) Ypre h0 (fun _ => le_rfl)
      (fun i => hlive i.castSucc) (fun i => hnfΑ i.castSucc) (fun i => hsteps i.castSucc)
    have hlast := hsteps (Fin.last n)
    rw [extCtx_withExists] at hlast
    have elast : τs (Fin.last (n + 1)) = τs (Fin.last n).succ := by rw [Fin.succ_last]
    rw [elast]
    have hnfL : ∀ γ ∈ Α, (⟨Γ₀, Xs (Fin.last n), ∅⟩ : BC.ExtLftCtx).NotForbidden γ := by
      intro γ hγ a ha hmem
      simp only [BC.ExtLftCtx.forbidden, Finset.union_empty] at hmem
      exact hnfΑ (Fin.last n) γ hγ a ha hmem
    rcases hpre with ⟨ρ₁, hR₁, hc⟩ | ⟨Y', X, ρ', i, hb, hc, hx, hB⟩
    case inr =>
      refine Or.inr ⟨Y', X, ρ', i, fun γ => ?_, hc, hx,
        hB.imp_right fun hB => hlast.falseBlock (by simp [BC.ExtSubtypeMode.IsShared]) hB⟩
      have h₁ := hb γ
      have h₂ := hYpre γ
      omega
    case inl =>
      rcases IteSpine.step hlast rfl rfl (hlive (Fin.last n)) hnfL hR₁ with
        ⟨ρ₂, hR₂, hs⟩ | ⟨X, hX, i, hx, hB⟩ | ⟨ρ₂, hs, i, hx, hB⟩
      case inl =>
        refine Or.inl ⟨ρ₂, hR₂, ?_⟩
        rcases hs with rfl | hs | hs
        case inl =>
          exact hc.mono_budget (fun γ => (Nat.le_add_right _ _).trans (hYpre γ))
        case inr.inl =>
          refine hc.snoc_bind (X := Xs (Fin.last n)) ?_ hYpre
          rw [extCtx_withExists]
          exact hs
        case inr.inr =>
          exact (hc.snoc hs).mono_budget (fun γ => (Nat.le_add_right _ _).trans (hYpre γ))
      case inr.inl =>
        refine Or.inr ⟨Ypre, X, ρ₁, i, fun γ => ?_, hc, hx, hB⟩
        have h₂ := hYpre γ
        by_cases hγ : γ ∈ X
        case pos =>
          have hγ' : γ ∈ Xs (Fin.last n) := hX hγ
          simp only [hγ, hγ', if_true] at h₂ ⊢
          exact h₂
        case neg =>
          simp only [hγ, if_false]
          omega
      case inr.inr =>
        refine Or.inr ⟨Ypre, ∅, ρ₂, i, fun γ => ?_, hc.snoc hs, hx, hB⟩
        have h₂ := hYpre γ
        simp only [Finset.notMem_empty, if_false]
        omega

/-- **A chain from a wrapped if-then-else**, whose bindable lifetimes are not dead and avoid the
    enclosing shared-loan lifetimes. -/
theorem IteSpine.chain {side : Bool} {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {Y : LftMultiset}
    {a b ρ : BC.Value} (h : Chain D Δ (.ext Γ₀) Y Α .regular a b)
    (hlive : ∀ γ, 0 < Y.count γ → ¬ BC.LftDead Γ₀ (some γ))
    (hΑY : ∀ γ ∈ Α, ∀ a, γ = some a → ¬ 0 < Y.count a) (hR : IteSpine side a ρ) :
    IteChainResult D Δ side Γ₀ Α Y b ρ := by
  obtain ⟨n, τs, Xs, h0, hn, hX, hsteps⟩ := h
  rw [← hn]
  exact IteSpine.chain_aux hR n τs Xs Y h0 hX
    (fun i γ hγ => hlive γ (LftMultiset.Covers.bounds hX i γ hγ))
    (fun i γ hγ a ha hmem => hΑY γ hγ a ha (LftMultiset.Covers.bounds hX i a hmem)) hsteps

private theorem count_finset_val (X : Finset Lifetime) (γ : Lifetime) :
    X.val.count γ = if γ ∈ X then 1 else 0 := by
  by_cases hγ : γ ∈ X
  case pos =>
    rw [if_pos hγ]
    exact Multiset.count_eq_one_of_mem X.nodup hγ
  case neg =>
    rw [if_neg hγ]
    exact Multiset.count_eq_zero.mpr hγ

/-- **The `chain_forget` decomposition at an if-then-else head**: a `chain_forget` of
    `ifThenElse(s, σ₀, σ₁)` in `ext(Γ₀)` gives one of each branch at the same `inside`, at the
    same `μ^?`, or at `μ^? = ∅` when the chain stops, provided the budget binds no dead lifetime
    and no enclosing shared-loan lifetime. -/
theorem chainForget.ite_inv (side : Bool) {Γ₀ : BC.LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {s : SymbolId} {σ₀ σ₁ : BC.Value}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.ifThenElse s σ₀ σ₁))
    (hlive : ∀ γ ∈ Y, ¬ BC.LftDead Γ₀ (some γ))
    (hΑY : ∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Y) :
    chainForget D Δ (.ext Γ₀) μ Α Y inside (cond side σ₁ σ₀) ∨
      chainForget D Δ (.ext Γ₀) none Α Y inside (cond side σ₁ σ₀) := by
  obtain ⟨Y₁, X, τ', hle, _, hc, hxf⟩ := h
  have hY₁ : Y₁ ≤ Y := le_trans (Multiset.le_add_right _ _) hle
  have hlive₁ : ∀ γ, 0 < (LftMultiset.ofMultiset Y₁).count γ → ¬ BC.LftDead Γ₀ (some γ) :=
    fun γ hγ => hlive γ (Multiset.mem_of_le hY₁ (Multiset.count_pos.mp hγ))
  have hΑY₁ : ∀ γ ∈ Α, ∀ a, γ = some a → ¬ 0 < (LftMultiset.ofMultiset Y₁).count a :=
    fun γ hγ a ha hpos => hΑY γ hγ a ha (Multiset.mem_of_le hY₁ (Multiset.count_pos.mp hpos))
  rw [extCtx_withExists] at hxf
  rcases IteSpine.chain (side := side) hc hlive₁ hΑY₁ (.head rfl) with
    ⟨ρ, hR, hc'⟩ | ⟨Y', X', ρ', i, hb, hc', hx, hB⟩
  case inl =>
    obtain ⟨X', hX', hx'⟩ := hR.xf rfl hxf
    refine Or.inl ⟨Y₁, X', ρ, le_trans (Multiset.add_le_add_iff_left.mpr
      (Finset.val_le_iff.mpr hX')) hle, by simp [BC.ExtLftCtx.ext], hc', ?_⟩
    rw [extCtx_withExists]
    exact hx'
  case inr =>
    have hx' : BC.ExtForgettable D Δ.toBC ⟨Γ₀, X', ∅⟩ none Α inside ρ' := by
      cases inside with
      | true => exact xf_true_of hx
      | false =>
        rcases hB with rfl | hB
        case inl => exact hx
        case inr => exact absurd hB (hxf.not_falseBlock rfl)
    refine Or.inr ⟨Y₁ - X'.val, X', ρ', ?_, by simp [BC.ExtLftCtx.ext], ?_, ?_⟩
    · rw [Multiset.le_iff_count]
      intro γ
      have h₁ := hb γ
      have h₂ := Multiset.le_iff_count.mp hle γ
      rw [Multiset.count_add, Multiset.count_sub, count_finset_val]
      rw [Multiset.count_add, count_finset_val] at h₂
      change Y'.count γ + _ ≤ Y₁.count γ at h₁
      generalize (if γ ∈ X' then 1 else 0) = c at h₁ ⊢
      generalize (if γ ∈ X then 1 else 0) = d at h₂
      omega
    · refine hc'.mono_budget (fun γ => ?_)
      have h₁ := hb γ
      change Y'.count γ ≤ (Y₁ - X'.val).count γ
      change Y'.count γ + _ ≤ Y₁.count γ at h₁
      rw [Multiset.count_sub, count_finset_val]
      omega
    · rw [extCtx_withExists]
      exact hx'

/-- `chainForget.ite_inv` without residual: the stop branch moved from `μ^? = ∅` to `μ^?` by
    `chainForget.none_mu` (no lifetime of the budget below `μ^?`). -/
theorem chainForget.ite_inv_mu (hD : D.WellFormed) (side : Bool) {Γ₀ : BC.LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {s : SymbolId} {σ₀ σ₁ : BC.Value}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.ifThenElse s σ₀ σ₁))
    (hlive : ∀ γ ∈ Y, ¬ BC.LftDead Γ₀ (some γ))
    (hΑY : ∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Y)
    (hw : (cond side σ₁ σ₀).WellFormed D Δ.toBC) (hnb : ∀ x ∈ Y, ¬ BC.LftLe Γ₀ (some x) μ) :
    chainForget D Δ (.ext Γ₀) μ Α Y inside (cond side σ₁ σ₀) := by
  rcases h.ite_inv side hlive hΑY with h | h
  case inl => exact h
  case inr => exact h.none_mu hD hw hnb

end ChainLevel

end BorrowCheck.LLBCA

end
