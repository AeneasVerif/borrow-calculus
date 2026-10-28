module

public import BorrowCheck.LLBCA.Proofs.Typing.HasType
public import BorrowCheck.BC.Proofs.ExtModes
public import BorrowCheck.BC.Proofs.ExtEquivCtx
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.DeadLifetimes

@[expose] public section

/-!
# The `chain_forget` head decomposition at a box (D-N3, first head)

A chain of `chain_forget` starting at `box(σ)` may wrap the box in loans (ExtSubtype-
MutableLoan-Right / -Same, -SharedLoan-Right, -ReservedLoan-Dead-Right), step under them, remove
them again (-MutableLoan-Dead-Left, -SharedLoan-Subsumed / -Dead-Left, -ReservedLoan-Activate),
step the content of the box (ExtSubtype-Box), compose in the sealed context (ExtSubtype-Trans),
or forget the whole wrapped box (ExtSubtype-Bot, the forgettability premise of
-MutableLoan-Right), which is a *stop*.

`BoxSpine a ρ` relates such a wrapped box `a` to its *component* `ρ`: the content of the box
under the shared-loan wrappers only. Mutable and reserved loan wrappers are transparent: their
premises step the wrapped type in the sealed context, whose steps bind nothing and are steps of
`ext(Γ₀)` (`ExtSubtype.unseal`). Shared-loan wrappers are kept, as their premises move the
enclosing shared-loan set.

A step from `a` is simulated by at most one step from `ρ`, either in the step's own context
(binding what it binds) or in `ext(Γ₀)` (binding nothing, where reflexivity needs no
side condition), or ends in a stop: the component is extended forgettable at `inside = true` and
`μ^? = ∅` in a context binding a part of the step's lifetimes.

Proof-only. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}

/-- `a` is a box wrapped in loans, and `ρ` is its content under the shared-loan wrappers of `a`
    (the mutable and reserved loan wrappers are dropped). Proof-only. -/
inductive BoxSpine : BC.Value → BC.Value → Prop where
  | head {a σ : BC.Value} : a = .box σ → BoxSpine a σ
  | mutLoan {a a' ρ : BC.Value} {α : Option Lifetime} :
      a = .mutLoan α a' → BoxSpine a' ρ → BoxSpine a ρ
  | resLoan {a a' τ_p τ_c ρ : BC.Value} {α β : Option Lifetime} :
      a = .resLoan α τ_p τ_c β a' → BoxSpine a' ρ → BoxSpine a ρ
  | shrLoan {a a' ρ ρ' : BC.Value} {α : Option Lifetime} :
      a = .shrLoan α a' → ρ = .shrLoan α ρ' → BoxSpine a' ρ' → BoxSpine a ρ

/-- The heads a `BoxSpine` source may have. -/
def BoxSpineHead : BC.Value → Prop
  | .box _ => True
  | .mutLoan _ _ => True
  | .shrLoan _ _ => True
  | .resLoan _ _ _ _ _ => True
  | _ => False

namespace BoxSpine

theorem head_ok {a ρ : BC.Value} (h : BoxSpine a ρ) : BoxSpineHead a := by
  cases h with
  | head he => subst he; trivial
  | mutLoan he _ => subst he; trivial
  | resLoan he _ => subst he; trivial
  | shrLoan he _ _ => subst he; trivial

theorem box_inv {σ ρ : BC.Value} (h : BoxSpine (.box σ) ρ) : ρ = σ := by
  cases h with
  | head he => cases he; rfl
  | mutLoan he _ => cases he
  | resLoan he _ => cases he
  | shrLoan he _ _ => cases he

theorem mutLoan_inv {α : Option BC.LftVar} {τ ρ : BC.Value} (h : BoxSpine (.mutLoan α τ) ρ) :
    BoxSpine τ ρ := by
  cases h with
  | mutLoan he hi =>
    injection he with _ hτ
    subst hτ
    exact hi
  | head he => cases he
  | resLoan he _ => cases he
  | shrLoan he _ _ => cases he

theorem resLoan_inv {α β : Option BC.LftVar} {τ_p τ_c τ_f ρ : BC.Value}
    (h : BoxSpine (.resLoan α τ_p τ_c β τ_f) ρ) : BoxSpine τ_f ρ := by
  cases h with
  | resLoan he hi =>
    injection he with _ _ _ _ hτ
    subst hτ
    exact hi
  | head he => cases he
  | mutLoan he _ => cases he
  | shrLoan he _ _ => cases he

theorem shrLoan_inv {α : Option Lifetime} {τ ρ : BC.Value}
    (h : BoxSpine (.shrLoan α τ) ρ) : ∃ ρ', ρ = .shrLoan α ρ' ∧ BoxSpine τ ρ' := by
  cases h with
  | shrLoan he hρ hi =>
    injection he with hα hτ
    rw [BC.LftVar.monadLift_inj] at hα
    subst hα hτ
    exact ⟨_, hρ, hi⟩
  | head he => cases he
  | mutLoan he _ => cases he
  | resLoan he _ => cases he

end BoxSpine

/-- Replacing dead lifetimes keeps a `BoxSpine` head. -/
theorem BoxSpineHead.replaceDead_ne_fnPtr {τ : BC.Value} (h : BoxSpineHead τ) {Γ : BC.LftCtx}
    {γ : Lifetime} {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value}
    {τ' : BC.Value} :
    BC.Value.replaceDead Γ γ τ ≠ .fnPtr n C τs τ' := by
  cases τ with
  | box _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | mutLoan _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | shrLoan _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | resLoan _ _ _ _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | lit _ | var _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | resBorrow _ _ _ _
  | bot _ | fnPtr _ _ _ _ | adt _ _ _ | cons _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ =>
    simp [BoxSpineHead] at h

/-! ### Inversions of extended forgettability at the spine heads -/

section Inversions

variable {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool}

theorem _root_.BorrowCheck.BC.ExtForgettable.box_inv' {τ : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.box τ)) : BC.ExtForgettable D Δ Γ μ Α true τ := by
  cases h with
  | box hv hτ => cases hv; exact hτ
  | var hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv | shrLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

theorem _root_.BorrowCheck.BC.ExtForgettable.mutLoan_inv' {α : Option BC.LftVar} {τ : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.mutLoan α τ)) :
    BC.ExtForgettable D Δ Γ.seal μ Α inside τ := by
  cases h with
  | mutLoan hv _ hτ _ =>
      injection hv with _ hτ'
      subst hτ'
      exact hτ
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | shrLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

theorem _root_.BorrowCheck.BC.ExtForgettable.resLoan_inv' {α β : Option BC.LftVar} {τ_p τ_c τ_f : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.resLoan α τ_p τ_c β τ_f)) :
    BC.ExtForgettable D Δ Γ μ Α inside (.mutLoan β τ_f) := by
  cases h with
  | resLoan hv _ hl =>
      injection hv with _ _ _ hβ hτ
      subst hβ hτ
      exact hl
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
  | shrLoan hv | mutBorrow hv | resBorrow hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

theorem _root_.BorrowCheck.BC.ExtForgettable.shrLoan_inv' {α : Option Lifetime} {τ : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.shrLoan α τ)) :
    Γ.NotForbidden α ∧ BC.ExtForgettable D Δ (Γ.restrict α) μ (insert α Α) inside τ := by
  cases h with
  | shrLoan hv hnf hτ _ =>
      injection hv with hα hτ'
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hτ'
      exact ⟨hnf, hτ⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

end Inversions

/-! ### Contexts binding a part of the step's lifetimes -/

/-- An extended context with the lifetime context `Γ₀` consuming nothing. -/
theorem extCtx_withExists (Γ₀ : BC.LftCtx) (X : Finset Lifetime) :
    (BC.ExtLftCtx.ext Γ₀).withExists ((BC.ExtLftCtx.ext Γ₀).exists ∪ X) = ⟨Γ₀, X, ∅⟩ := by
  simp [BC.ExtLftCtx.withExists, BC.ExtLftCtx.ext]

/-- Restricting a context consuming nothing whose bindable lifetimes are all above `α`. -/
theorem restrict_of_le {Γ₀ : BC.LftCtx} {X : Finset Lifetime} {α : Option Lifetime}
    (hX : ∀ γ ∈ X, BC.LftLe Γ₀ α (some γ)) :
    (⟨Γ₀, X, ∅⟩ : BC.ExtLftCtx).restrict α = ⟨Γ₀, X, ∅⟩ := by
  classical
  unfold BC.ExtLftCtx.restrict
  have h1 : X.filter (fun γ => BC.LftLe Γ₀ α (some γ)) = X := Finset.filter_true_of_mem hX
  have h2 : X.filter (fun γ => ¬ BC.LftLe Γ₀ α (some γ)) = ∅ :=
    Finset.filter_false_of_mem (fun γ hγ h => h (hX γ hγ))
  simp only [h1, h2, Finset.empty_union]

/-- Dropping the consumed lifetimes of a forgettability derivation. -/
theorem xf_dropConsumed {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool}
    {τ : BC.Value} (h : BC.ExtForgettable D Δ Γ μ Α inside τ) :
    BC.ExtForgettable D Δ ⟨Γ.ctx, Γ.exists, ∅⟩ μ Α inside τ :=
  BC.ExtSubtype.equiv_all.2 h _
    ⟨BC.Ctx.Le.refl _, BC.Ctx.Le.refl _, rfl, Finset.empty_subset _⟩

/-- A lifetime not forbidden in `Γ` is not among a subset of its bindable lifetimes. -/
theorem notForbidden_sub {Γ : BC.ExtLftCtx} {Γ₀ : BC.LftCtx} {X : Finset Lifetime}
    {α : Option Lifetime} (hα : Γ.NotForbidden α) (hX : X ⊆ Γ.exists) :
    (⟨Γ₀, X, ∅⟩ : BC.ExtLftCtx).NotForbidden α := by
  intro a ha hmem
  simp only [BC.ExtLftCtx.forbidden, Finset.union_empty] at hmem
  exact hα a ha (Finset.mem_union_left _ (hX hmem))

/-- **Forgetting a wrapped box forgets its component** at `inside = true`, in a context
    binding a part of the bindable lifetimes. -/
theorem BoxSpine.xf {Γ₀ : BC.LftCtx} :
    ∀ {a ρ : BC.Value}, BoxSpine a ρ → ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
      {Α : BC.LftSet} {inside : Bool}, Γ.ctx = Γ₀ →
      BC.ExtForgettable D Δ Γ μ Α inside a →
      ∃ X ⊆ Γ.exists, BC.ExtForgettable D Δ ⟨Γ₀, X, ∅⟩ μ Α true ρ := by
  intro a ρ h
  induction h with
  | head he =>
    intro Γ μ Α inside hΓ hf
    subst he
    have hx := xf_dropConsumed hf.box_inv'
    rw [hΓ] at hx
    exact ⟨Γ.exists, subset_refl _, hx⟩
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
    subst he hρ
    obtain ⟨hnf, hin⟩ := hf.shrLoan_inv'
    obtain ⟨X, hX, hx⟩ := ih (Γ := Γ.restrict α) hΓ hin
    have hXΓ : X ⊆ Γ.exists := by
      intro x hx
      have := hX hx
      simp only [BC.ExtLftCtx.restrict, Finset.mem_filter] at this
      exact this.1
    refine ⟨X, hXΓ, .shrLoan rfl (notForbidden_sub hnf hXΓ) ?_ (Or.inl rfl)⟩
    have hle : ∀ γ ∈ X, BC.LftLe Γ₀ α (some γ) := by
      intro γ hγ
      have := hX hγ
      simp only [BC.ExtLftCtx.restrict, Finset.mem_filter] at this
      rw [← hΓ]
      exact this.2
    rw [restrict_of_le hle]
    exact hx.change_alpha_inside

/-! ### One step -/

/-- The component moves by at most one step: in the step's own context `Γ`, or in `ext(Γ₀)`
    binding nothing. Proof-only. -/
def BoxSeg (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ₀ : BC.LftCtx) (Γ : BC.ExtLftCtx)
    (Α : BC.LftSet) (ρ ρ' : BC.Value) : Prop :=
  ρ = ρ' ∨ BC.ExtSubtype D Δ Γ Α .regular ρ ρ' ∨ BC.ExtSubtype D Δ (.ext Γ₀) Α .regular ρ ρ'

/-- The component moves by at most one step binding nothing. Proof-only. -/
def BoxBaseSeg (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ₀ : BC.LftCtx) (Α : BC.LftSet)
    (ρ ρ' : BC.Value) : Prop :=
  ρ = ρ' ∨ BC.ExtSubtype D Δ (.ext Γ₀) Α .regular ρ ρ'

/-- A stop: the component is forgettable at `inside = true` and `μ^? = ∅`, either as it is,
    binding a part of the bindable lifetimes of `Γ`, or after one step binding nothing, binding
    nothing. Proof-only. -/
def BoxStop (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ₀ : BC.LftCtx) (Γ : BC.ExtLftCtx)
    (Α : BC.LftSet) (ρ : BC.Value) : Prop :=
  (∃ X ⊆ Γ.exists, BC.ExtForgettable D Δ ⟨Γ₀, X, ∅⟩ none Α true ρ) ∨
    ∃ ρ', BC.ExtSubtype D Δ (.ext Γ₀) Α .regular ρ ρ' ∧
      BC.ExtForgettable D Δ (.ext Γ₀) none Α true ρ'

theorem BoxBaseSeg.toSeg {Γ₀ : BC.LftCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {ρ ρ' : BC.Value}
    (h : BoxBaseSeg D Δ Γ₀ Α ρ ρ') : BoxSeg D Δ Γ₀ Γ Α ρ ρ' := by
  rcases h with h | h
  case inl => exact Or.inl h
  case inr => exact Or.inr (Or.inr h)

/-- A segment in the sealed context binds nothing. -/
theorem BoxSeg.ofSeal {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {ρ ρ' : BC.Value}
    (h : BoxSeg D Δ Γ.ctx Γ.seal Α ρ ρ') : BoxBaseSeg D Δ Γ.ctx Α ρ ρ' := by
  rcases h with h | h | h
  case inl => exact Or.inl h
  case inr.inl => exact Or.inr h.unseal
  case inr.inr => exact Or.inr h

theorem BoxBaseSeg.trans {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {ρ₀ ρ₁ ρ₂ : BC.Value}
    (h₀ : BoxBaseSeg D Δ Γ₀ Α ρ₀ ρ₁) (h₁ : BoxBaseSeg D Δ Γ₀ Α ρ₁ ρ₂) :
    BoxBaseSeg D Δ Γ₀ Α ρ₀ ρ₂ := by
  rcases h₀ with rfl | h₀
  case inl => exact h₁
  case inr =>
    rcases h₁ with rfl | h₁
    case inl => exact Or.inr h₀
    case inr =>
      refine Or.inr (.transRule (v₁ := ρ₁) ?_ ?_)
      · rw [BC.ExtLftCtx.seal_ext]
        exact h₀
      · rw [BC.ExtLftCtx.seal_ext]
        exact h₁

/-- A stop in the sealed context is a stop. -/
theorem BoxStop.ofSeal {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {ρ : BC.Value}
    (h : BoxStop D Δ Γ.ctx Γ.seal Α ρ) : BoxStop D Δ Γ.ctx Γ Α ρ := by
  rcases h with ⟨X, hX, hx⟩ | h
  case inl =>
    refine Or.inl ⟨X, ?_, hx⟩
    intro x hx'
    exact absurd (hX hx') (by simp)
  case inr => exact Or.inr h

/-- A segment binding nothing followed by a stop in the sealed context is a stop. -/
theorem BoxStop.ofSeal_after {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {ρ ρ₁ : BC.Value}
    (hs : BoxBaseSeg D Δ Γ.ctx Α ρ ρ₁) (h : BoxStop D Δ Γ.ctx Γ.seal Α ρ₁) :
    BoxStop D Δ Γ.ctx Γ Α ρ := by
  rcases hs with rfl | hs
  case inl => exact h.ofSeal
  case inr =>
    rcases h with ⟨X, hX, hx⟩ | ⟨ρ', hs', hx⟩
    case inl =>
      have hX0 : X = ∅ := Finset.subset_empty.mp (by simpa using hX)
      subst hX0
      exact Or.inr ⟨ρ₁, hs, hx⟩
    case inr =>
      rcases BoxBaseSeg.trans (Or.inr hs) (Or.inr hs') with h | h
      case inl =>
        subst h
        exact Or.inl ⟨∅, Finset.empty_subset _, hx⟩
      case inr => exact Or.inr ⟨_, h, hx⟩

/-- Forgetting a shared loan over a component forgotten in a context whose bindable lifetimes are
    above the loan. -/
theorem xf_shrLoan_of_restrict {Γ : BC.ExtLftCtx} {α : Option Lifetime} {X : Finset Lifetime}
    {μ : Option Lifetime} {Α Α' : BC.LftSet} {ρ : BC.Value}
    (hnf : ∀ a, α = some a → a ∉ X) (hX : X ⊆ (Γ.restrict α).exists)
    (hx : BC.ExtForgettable D Δ ⟨Γ.ctx, X, ∅⟩ μ Α' true ρ) :
    BC.ExtForgettable D Δ ⟨Γ.ctx, X, ∅⟩ μ Α true (.shrLoan α ρ) := by
  have hle : ∀ γ ∈ X, BC.LftLe Γ.ctx α (some γ) := by
    intro γ hγ
    have := hX hγ
    simp only [BC.ExtLftCtx.restrict, Finset.mem_filter] at this
    exact this.2
  refine .shrLoan rfl ?_ ?_ (Or.inl rfl)
  · intro a ha hmem
    simp only [BC.ExtLftCtx.forbidden, Finset.union_empty] at hmem
    exact hnf a ha hmem
  · rw [restrict_of_le hle]
    exact hx.change_alpha_inside

theorem restrict_exists_subset (Γ : BC.ExtLftCtx) (α : Option Lifetime) :
    (Γ.restrict α).exists ⊆ Γ.exists := by
  intro x hx
  simp only [BC.ExtLftCtx.restrict, Finset.mem_filter] at hx
  exact hx.1

/-- The outcome of one step from a wrapped box. Proof-only. -/
def BoxStepResult (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ₀ : BC.LftCtx) (Γ : BC.ExtLftCtx)
    (Α : BC.LftSet) (b ρ : BC.Value) : Prop :=
  (∃ ρ', BoxSpine b ρ' ∧ BoxSeg D Δ Γ₀ Γ Α ρ ρ') ∨ BoxStop D Δ Γ₀ Γ Α ρ

/-- **One step from a wrapped box** in a regular-mode chain context: the step is simulated on
    the component by at most one step, or is a stop. The bindable lifetimes are not dead (so a
    dead shared loan removed by ExtSubtype-SharedLoan-Dead-Left is not bindable). -/
theorem BoxSpine.step {Γ₀ : BC.LftCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value} (h : BC.ExtSubtype D Δ Γ Α m a b)
    (hm : m = .regular) (hΓ : Γ.ctx = Γ₀) (hlive : ∀ γ ∈ Γ.exists, ¬ BC.LftDead Γ₀ (some γ))
    {ρ : BC.Value} (hR : BoxSpine a ρ) : BoxStepResult D Δ Γ₀ Γ Α b ρ := by
  subst hΓ
  revert hR
  revert ρ
  revert hlive
  revert hm
  apply BC.ExtSubtype.recAll
    (motive_1 := fun Γ Α m a b _ => m = .regular →
      (∀ γ ∈ Γ.exists, ¬ BC.LftDead Γ.ctx (some γ)) → ∀ ρ : BC.Value, BoxSpine a ρ →
      BoxStepResult D Δ Γ.ctx Γ Α b ρ)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case covariant | contravariant | invariant | fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr
    | fTuple | fMutLoan | fShrLoan | fMutBorrow | fResBorrow | fResLoan | fAdt | fCons
    | fConsExists | fStruct | fSymbolic | fIfThenElse =>
    intros
    trivial
  case literalValue | mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight
    | tuple | adt | cons | consAdt | adtStruct | symbolicElim | symbolicSubtype | ifThenElse =>
    intros
    subst_vars
    exact absurd ‹BoxSpine _ _›.head_ok (by simp [BoxSpineHead])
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
    exact absurd hrep ‹BoxSpine _ _›.head_ok.replaceDead_ne_fnPtr
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ _ ρ hR
    subst he₀ he₁
    exact Or.inl ⟨ρ, hR, Or.inl rfl⟩
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ s₀ s₁ ih₀ ih₁ hm hlive ρ hR
    have hlS : ∀ γ ∈ Γ.seal.exists, ¬ BC.LftDead Γ.seal.ctx (some γ) := by
      intro γ hγ
      exact absurd hγ (by simp)
    rcases ih₀ hm hlS ρ hR with ⟨ρ₁, hR₁, hs₁⟩ | hst
    case inl =>
      rcases ih₁ hm hlS ρ₁ hR₁ with ⟨ρ₂, hR₂, hs₂⟩ | hst
      case inl =>
        exact Or.inl ⟨ρ₂, hR₂, (BoxSeg.ofSeal hs₁).trans (BoxSeg.ofSeal hs₂) |>.toSeg⟩
      case inr => exact Or.inr (BoxStop.ofSeal_after (BoxSeg.ofSeal hs₁) hst)
    case inr => exact Or.inr hst.ofSeal
  case box =>
    intro Γ Α m v₀ v₁ τ τ' he₀ he₁ hsub _ hm _ ρ hR
    subst he₀ he₁ hm
    rw [hR.box_inv]
    exact Or.inl ⟨τ', .head rfl, Or.inr (Or.inl hsub)⟩
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ _ hxf _ _ _ _ _ ρ hR
    subst he₀
    obtain ⟨X, hX, hx⟩ := hR.xf rfl hxf
    exact Or.inr (Or.inl ⟨X, hX, hx⟩)
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ _ _ _ _ hxf _ _ _ _ ρ hR
    subst he₀
    obtain ⟨X, hX, hx⟩ := hR.xf rfl hxf
    exact Or.inr (Or.inl ⟨X, hX, hx⟩)
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hm hlive ρ hR
    subst he₀ he₁ hm
    have hlS : ∀ γ ∈ Γ.seal.exists, ¬ BC.LftDead Γ.seal.ctx (some γ) := by
      intro γ hγ
      exact absurd hγ (by simp)
    rcases ih rfl hlS ρ hR.mutLoan_inv with ⟨ρ', hR', hs⟩ | hst
    case inl => exact Or.inl ⟨ρ', .mutLoan rfl hR', (BoxSeg.ofSeal hs).toSeg⟩
    case inr => exact Or.inr hst.ofSeal
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hm hlive ρ hR
    subst he₀ he₁ hm
    have hlS : ∀ γ ∈ Γ.seal.exists, ¬ BC.LftDead Γ.seal.ctx (some γ) := by
      intro γ hγ
      exact absurd hγ (by simp)
    rcases ih rfl hlS ρ hR with ⟨ρ', hR', hs⟩ | hst
    case inl => exact Or.inl ⟨ρ', .mutLoan rfl hR', (BoxSeg.ofSeal hs).toSeg⟩
    case inr => exact Or.inr hst.ofSeal
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ihf hm
      hlive ρ hR
    subst he₀ he₁ hm
    have hlS : ∀ γ ∈ Γ.seal.exists, ¬ BC.LftDead Γ.seal.ctx (some γ) := by
      intro γ hγ
      exact absurd hγ (by simp)
    rcases ihf rfl hlS ρ hR.resLoan_inv with ⟨ρ', hR', hs⟩ | hst
    case inl => exact Or.inl ⟨ρ', .resLoan rfl hR', (BoxSeg.ofSeal hs).toSeg⟩
    case inr => exact Or.inr hst.ofSeal
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ihf hm hlive ρ hR
    subst he₀ he₁ hm
    have hlS : ∀ γ ∈ Γ.seal.exists, ¬ BC.LftDead Γ.seal.ctx (some γ) := by
      intro γ hγ
      exact absurd hγ (by simp)
    rcases ihf rfl hlS ρ hR.resLoan_inv with ⟨ρ', hR', hs⟩ | hst
    case inl => exact Or.inl ⟨ρ', .mutLoan rfl hR', (BoxSeg.ofSeal hs).toSeg⟩
    case inr => exact Or.inr hst.ofSeal
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ _ ρ hR
    subst he₀ he₁
    exact Or.inl ⟨ρ, .resLoan rfl hR.mutLoan_inv, Or.inl rfl⟩
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm hlive ρ hR
    subst he₀ he₁ hm
    exact ih rfl hlive ρ hR.mutLoan_inv
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle hnf _ ih hm hlive ρ hR
    subst he₀ he₁ hm
    obtain ⟨ρ_in, rfl, hR'⟩ := hR.shrLoan_inv
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    have nf := BC.ExtLftCtx.notForbidden_ext Γ.ctx
    rcases ih rfl hlR ρ_in hR' with ⟨ρ', hR'', hs⟩ | hst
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
      rcases hst with ⟨X, hX, hx⟩ | ⟨ρ', hs, hx⟩
      case inl =>
        refine Or.inr (Or.inl ⟨X, hX.trans (restrict_exists_subset Γ α), ?_⟩)
        exact xf_shrLoan_of_restrict (fun a ha hmem => hnf.1 a ha
          (Finset.mem_union_left _ (restrict_exists_subset Γ α (hX hmem)))) hX hx
      case inr =>
        refine Or.inr (Or.inr ⟨.shrLoan β ρ', .shrLoan rfl rfl hle ⟨nf _, nf _⟩ ?_,
          .shrLoan rfl (nf _) ?_ (Or.inl rfl)⟩)
        · rw [BC.ExtLftCtx.restrict_ext]
          exact hs
        · rw [BC.ExtLftCtx.restrict_ext]
          exact hx
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hfn hβ hle hnf _ ih hm hlive ρ hR
    subst he₀ he₁ hm
    obtain ⟨ρ_in, rfl, hR'⟩ := hR.shrLoan_inv
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    have nf := BC.ExtLftCtx.notForbidden_ext Γ.ctx
    rcases ih rfl hlR ρ_in hR' with ⟨ρ', hR'', hs⟩ | hst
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
      rcases hst with ⟨X, hX, hx⟩ | ⟨ρ', hs, hx⟩
      case inl =>
        refine Or.inr (Or.inl ⟨X, hX.trans (restrict_exists_subset Γ α), ?_⟩)
        exact xf_shrLoan_of_restrict (fun a ha hmem => hnf.1 a ha
          (Finset.mem_union_left _ (restrict_exists_subset Γ α (hX hmem)))) hX hx
      case inr =>
        refine Or.inr (Or.inr ⟨ρ', .shrLoanSubsumed rfl rfl hfn hβ hle ⟨nf _, nf _⟩ ?_, hx⟩)
        rw [BC.ExtLftCtx.restrict_ext]
        exact hs
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hfn hdead _ ih hm hlive ρ hR
    subst he₀ he₁ hm
    obtain ⟨ρ_in, rfl, hR'⟩ := hR.shrLoan_inv
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    rcases ih rfl hlR ρ_in hR' with ⟨ρ', hR'', hs⟩ | hst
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
      rcases hst with ⟨X, hX, hx⟩ | ⟨ρ', hs, hx⟩
      case inl =>
        refine Or.inr (Or.inl ⟨X, hX.trans (restrict_exists_subset Γ α), ?_⟩)
        refine xf_shrLoan_of_restrict (fun a ha hmem => ?_) hX hx
        subst ha
        exact hlive a (restrict_exists_subset Γ _ (hX hmem)) hdead
      case inr =>
        refine Or.inr (Or.inr ⟨ρ', .shrLoanDeadLeft rfl rfl hfn hdead ?_, hx⟩)
        rw [BC.ExtLftCtx.restrict_ext]
        exact hs
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hnf _ ih hm hlive ρ hR
    subst he₀ he₁ hm
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    have nf := BC.ExtLftCtx.notForbidden_ext Γ.ctx
    rcases ih rfl hlR ρ hR with ⟨ρ', hR'', hs⟩ | hst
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
      rcases hst with ⟨X, hX, hx⟩ | ⟨ρ', hs, hx⟩
      case inl =>
        exact Or.inr (Or.inl ⟨X, hX.trans (restrict_exists_subset Γ α),
          hx.change_alpha_inside⟩)
      case inr =>
        refine Or.inr (Or.inr ⟨.shrLoan α ρ', .shrLoanRight rfl rfl (nf _) ?_,
          .shrLoan rfl (nf _) ?_ (Or.inl rfl)⟩)
        · rw [BC.ExtLftCtx.restrict_ext]
          exact hs
        · rw [BC.ExtLftCtx.restrict_ext]
          exact hx

/-! ### Along a chain -/

section ChainLevel

variable {Δ : TyVarCtx}

/-- The outcome of a chain from a wrapped box: the component follows the chain within the same
    budget, or stops, binding with the chain prefix at most the budget. Proof-only. -/
def BoxChainResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Α : BC.LftSet)
    (Y : LftMultiset) (b ρ : BC.Value) : Prop :=
  (∃ ρ', BoxSpine b ρ' ∧ Chain D Δ (.ext Γ₀) Y Α .regular ρ ρ') ∨
    ∃ (Y' : LftMultiset) (X : Finset Lifetime) (ρ' : BC.Value),
      (∀ γ, Y'.count γ + (if γ ∈ X then 1 else 0) ≤ Y.count γ) ∧
      Chain D Δ (.ext Γ₀) Y' Α .regular ρ ρ' ∧
      BC.ExtForgettable D Δ.toBC ⟨Γ₀, X, ∅⟩ none Α true ρ'

private theorem BoxSpine.chain_aux {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {a ρ : BC.Value}
    (hR : BoxSpine a ρ) :
    ∀ (n : Nat) (τs : Fin (n + 1) → BC.Value) (Xs : Fin n → Finset Lifetime) (Y : LftMultiset),
      τs 0 = a →
      (∀ γ, (Finset.univ.filter (fun i => γ ∈ Xs i)).card ≤ Y.count γ) →
      (∀ i, ∀ γ ∈ Xs i, ¬ BC.LftDead Γ₀ (some γ)) →
      (∀ i, BC.ExtSubtype D Δ.toBC
        ((BC.ExtLftCtx.ext Γ₀).withExists ((BC.ExtLftCtx.ext Γ₀).exists ∪ Xs i)) Α .regular
        (τs i.castSucc) (τs i.succ)) →
      BoxChainResult D Δ Γ₀ Α Y (τs (Fin.last n)) ρ := by
  intro n
  induction n with
  | zero =>
    intro τs Xs Y h0 _ _ _
    have e : τs (Fin.last 0) = τs 0 := rfl
    rw [e, h0]
    exact Or.inl ⟨ρ, hR, Chain.refl ρ⟩
  | succ n ih =>
    intro τs Xs Y h0 hY hlive hsteps
    let Ypre : LftMultiset :=
      ⟨fun γ => (Finset.univ.filter (fun i : Fin n => γ ∈ Xs i.castSucc)).card⟩
    have hYpre : ∀ γ, Ypre.count γ + (if γ ∈ Xs (Fin.last n) then 1 else 0) ≤ Y.count γ := by
      intro γ
      have h := hY γ
      rw [LftMultiset.card_filter_castSucc] at h
      exact h
    have hpre := ih (fun i => τs i.castSucc) (fun i => Xs i.castSucc) Ypre h0 (fun _ => le_rfl)
      (fun i => hlive i.castSucc) (fun i => hsteps i.castSucc)
    have hlast := hsteps (Fin.last n)
    rw [extCtx_withExists] at hlast
    have elast : τs (Fin.last (n + 1)) = τs (Fin.last n).succ := by rw [Fin.succ_last]
    rw [elast]
    rcases hpre with ⟨ρ₁, hR₁, hc⟩ | ⟨Y', X, ρ', hb, hc, hx⟩
    case inr =>
      refine Or.inr ⟨Y', X, ρ', fun γ => ?_, hc, hx⟩
      have h₁ := hb γ
      have h₂ := hYpre γ
      omega
    case inl =>
      rcases BoxSpine.step hlast rfl rfl (hlive (Fin.last n)) hR₁ with
        ⟨ρ₂, hR₂, hs⟩ | ⟨X, hX, hx⟩ | ⟨ρ₂, hs, hx⟩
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
        refine Or.inr ⟨Ypre, X, ρ₁, fun γ => ?_, hc, hx⟩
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
        refine Or.inr ⟨Ypre, ∅, ρ₂, fun γ => ?_, hc.snoc hs, hx⟩
        have h₂ := hYpre γ
        simp only [Finset.notMem_empty, if_false]
        omega

/-- **A chain from a wrapped box**, whose bindable lifetimes are not dead. -/
theorem BoxSpine.chain {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {Y : LftMultiset} {a b ρ : BC.Value}
    (h : Chain D Δ (.ext Γ₀) Y Α .regular a b)
    (hlive : ∀ γ, 0 < Y.count γ → ¬ BC.LftDead Γ₀ (some γ)) (hR : BoxSpine a ρ) :
    BoxChainResult D Δ Γ₀ Α Y b ρ := by
  obtain ⟨n, τs, Xs, h0, hn, hX, hsteps⟩ := h
  rw [← hn]
  exact BoxSpine.chain_aux hR n τs Xs Y h0 hX
    (fun i γ hγ => hlive γ (LftMultiset.Covers.bounds hX i γ hγ)) hsteps

private theorem count_finset_val (X : Finset Lifetime) (γ : Lifetime) :
    X.val.count γ = if γ ∈ X then 1 else 0 := by
  by_cases hγ : γ ∈ X
  case pos =>
    rw [if_pos hγ]
    exact Multiset.count_eq_one_of_mem X.nodup hγ
  case neg =>
    rw [if_neg hγ]
    exact Multiset.count_eq_zero.mpr hγ

/-- **The `chain_forget` decomposition at a box head**: a `chain_forget` of `box(σ)` in
    `ext(Γ₀)` gives one of `σ` at `inside = true`, at the same `μ^?`, or at `μ^? = ∅` when the
    chain stops (ExtSubtype-Bot, the forgettability premise of ExtSubtype-MutableLoan-Right),
    provided the budget binds no dead lifetime. -/
theorem chainForget.box_inv {Γ₀ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y : Multiset Lifetime} {inside : Bool} {σ : BC.Value}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.box σ))
    (hlive : ∀ γ ∈ Y, ¬ BC.LftDead Γ₀ (some γ)) :
    chainForget D Δ (.ext Γ₀) μ Α Y true σ ∨ chainForget D Δ (.ext Γ₀) none Α Y true σ := by
  obtain ⟨Y₁, X, τ', hle, _, hc, hxf⟩ := h
  have hY₁ : Y₁ ≤ Y := le_trans (Multiset.le_add_right _ _) hle
  have hlive₁ : ∀ γ, 0 < (LftMultiset.ofMultiset Y₁).count γ → ¬ BC.LftDead Γ₀ (some γ) :=
    fun γ hγ => hlive γ (Multiset.mem_of_le hY₁ (Multiset.count_pos.mp hγ))
  rw [extCtx_withExists] at hxf
  rcases BoxSpine.chain hc hlive₁ (.head rfl) with ⟨ρ, hR, hc'⟩ | ⟨Y', X', ρ', hb, hc', hx⟩
  case inl =>
    obtain ⟨X', hX', hx'⟩ := hR.xf rfl hxf
    refine Or.inl ⟨Y₁, X', ρ, le_trans (Multiset.add_le_add_iff_left.mpr (Finset.val_le_iff.mpr hX')) hle,
      by simp [BC.ExtLftCtx.ext], hc', ?_⟩
    rw [extCtx_withExists]
    exact hx'
  case inr =>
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
      exact hx

/-- `chainForget.box_inv` at a dead `μ^?` (e.g. the lifetime of a cyclic mutable borrow): the
    stop branch `μ^? = ∅` is the same judgement. -/
theorem chainForget.box_inv_dead {Γ₀ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y : Multiset Lifetime} {inside : Bool} {σ : BC.Value}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.box σ))
    (hlive : ∀ γ ∈ Y, ¬ BC.LftDead Γ₀ (some γ)) (hμ : BC.LftDead Γ₀ μ) :
    chainForget D Δ (.ext Γ₀) μ Α Y true σ := by
  rcases h.box_inv hlive with h | h
  case inl => exact h
  case inr => exact h.none_mu_dead hμ

end ChainLevel

end BorrowCheck.LLBCA

end
