/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeMonoB — `SharedSubtypeVT.mono` for the bounded
  shared view `SharedSubtypeVTB U` (Lean-only proof device, see `SharedSubtypeBounded.lean`).

  The structure follows `SharedSubtypeVT.mono`. The extra hypothesis `hsatU` (the recorded hidden
  constraints at every mode lifetime bounded by `U`) closes the SharedSubtype-Lower and
  SharedSubtype-ReservedLoan-Exists cases, whose inner views are in a mode above the view's
  mode but below the bounds. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTransB

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftDead LftGe LftLe)

/-- A component recording the same constraints as `v` in every `shared-exists(λ)`. -/
theorem Value.SatBelowModes.child {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {v w : Value}
    (heq : ∀ «λ» : Lifetime,
      Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v =
        Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) w)
    (h : Value.SatBelowModes Γ' H U v) : Value.SatBelowModes Γ' H U w :=
  h.sub (fun «λ» => (heq «λ»).symm.subset)

/-- The recorded constraints at a mode lifetime bounded by `U`, whether or not it is in `H`
    (the lifetimes below it which are not in `H` are themselves bounded by `U`). -/
theorem Value.SatBelowModes.atAny {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {v : Value} {ρ : Option Lifetime}
    (h : Value.SatBelowModes Γ' H U v) (hρ : ∀ u ∈ U, LftLe Γ' ρ u) :
    Value.SatBelowMode Γ' H (.sharedExists ρ) v := by
  intro r hm «λ» hlam hle c hc
  have hr : ρ = some r := by
    injection hm
  subst hr
  exact h (some «λ») (fun u hu => hle.trans (hρ u hu))
    (fun r' hr' => by cases hr'; exact hlam) «λ» rfl «λ» hlam (LftLe.refl rfl) c hc

/-- The mode lifetime of the content of a mutable borrow or a reserved loan of initial lifetime
    `α₀` crossed at `γ ≤ α₀`, from a mode `shared-exists(μ)` bounded by `U`, is bounded by
    `α₀ :: U`. -/
theorem lftLe_bounds_cross {Γ' : LftCtx} {U : List (Option Lifetime)} {μ γ ρc : Option Lifetime}
    {α₀ : Lifetime} (hμ : ∀ u ∈ U, BC.LftLe Γ' μ u) (hγ : BC.LftLe Γ' γ (some α₀))
    (hc : BC.ExtSubtypeMode.cross Γ' (.sharedExists μ) γ = .sharedExists ρc) :
    ∀ u ∈ some α₀ :: U, BC.LftLe Γ' ρc u := by
  simp only [BC.ExtSubtypeMode.cross] at hc
  by_cases h₁ : BC.LftLe Γ' μ γ
  case pos =>
    rw [if_pos h₁] at hc
    cases hc
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    case inl => exact h₁.trans hγ
    case inr => exact hμ u hu
  case neg =>
    rw [if_neg h₁] at hc
    by_cases h₂ : BC.LftLe Γ' γ μ
    case pos =>
      rw [if_pos h₂] at hc
      cases hc
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      case inl => exact hγ
      case inr => exact h₂.trans (hμ u hu)
    case neg =>
      rw [if_neg h₂] at hc
      cases hc

/-- Lean-only: the recorded constraints below every mode lifetime bounded by `U`
    (`Value.SatBelowModes Γ' ∅ U v`) when the mode is `shared-exists`: the hypothesis of the
    bounded view transports at their SharedSubtype-Lower nodes (a view in `shared-strict` has
    none, so the hypothesis is void there, in particular in the killed contexts of the
    mutable-loan rules). Proof-only. -/
def Value.SatBelowModesIf (Γ' : LftCtx) (U : List (Option Lifetime)) (m : BC.ExtSubtypeMode)
    (v : Value) : Prop :=
  ∀ ρ, m = .sharedExists ρ → Value.SatBelowModes Γ' ∅ U v

namespace Value.SatBelowModesIf

variable {Γ' : LftCtx} {U : List (Option Lifetime)}

theorem sharedStrict {v : Value} : Value.SatBelowModesIf Γ' U .sharedStrict v := by
  intro ρ h
  cases h

theorem modeStrict {m : BC.ExtSubtypeMode} {v : Value} :
    Value.SatBelowModesIf Γ' U m.strict v := by
  intro ρ h
  cases m with
  | sharedExists _ => cases h
  | regular => cases h
  | fnptr => cases h
  | sharedStrict => cases h

theorem sub {m : BC.ExtSubtypeMode} {v w : Value}
    (hsub : ∀ «λ» : Lifetime,
      Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) w ⊆
        Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v)
    (h : Value.SatBelowModesIf Γ' U m v) : Value.SatBelowModesIf Γ' U m w :=
  fun ρ hm => (h ρ hm).sub hsub

theorem child {m : BC.ExtSubtypeMode} {v w : Value}
    (heq : ∀ «λ» : Lifetime,
      Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v =
        Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) w)
    (h : Value.SatBelowModesIf Γ' U m v) : Value.SatBelowModesIf Γ' U m w :=
  h.sub (fun «λ» => (heq «λ»).symm.subset)

/-- The hypothesis at the inner mode of a SharedSubtype-Lower node. -/
theorem lower {ρ ρ' : Option Lifetime} {m : BC.ExtSubtypeMode} {v : Value}
    (hm : m = .sharedExists ρ') (h : Value.SatBelowModesIf Γ' U m v) :
    Value.SatBelowModesIf Γ' U (.sharedExists ρ) v :=
  fun _ _ => h ρ' hm

/-- The recorded constraints at the inner mode of a SharedSubtype-Lower node. -/
theorem atLower {ρ ρ' : Option Lifetime} {m : BC.ExtSubtypeMode} {v : Value}
    (hm : m = .sharedExists ρ') (h : Value.SatBelowModesIf Γ' U m v)
    (hU : ∀ u ∈ U, BC.LftLe Γ' ρ u) : Value.SatBelowMode Γ' ∅ (.sharedExists ρ) v :=
  (h ρ' hm).atAny hU

/-- The content of a mutable borrow of initial lifetime `α₀`, with `α₀` added to the bounds. -/
theorem crossMutBorrow {ρ : Option Lifetime} {m m' : BC.ExtSubtypeMode} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (hm : m = .sharedExists ρ)
    (h : Value.SatBelowModesIf Γ' U m (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    Value.SatBelowModesIf Γ' (some α₀ :: U) m' v_c :=
  fun _ _ => (h ρ hm).crossMutBorrow

/-- The content of a reserved loan of initial lifetime `α₀`, with `α₀` added to the bounds. -/
theorem crossResLoan {ρ : Option Lifetime} {m m' : BC.ExtSubtypeMode} {res vis : Bool}
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Value}
    {τs : List BC.Value} {v_c : Value} (hm : m = .sharedExists ρ)
    (h : Value.SatBelowModesIf Γ' U m (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)) :
    Value.SatBelowModesIf Γ' (some α₀ :: U) m' v_c :=
  fun _ _ => (h ρ hm).crossResLoan

/-- The recorded constraints of the content of a reserved loan of initial lifetime `α₀` at
    the mode `cross(Γ', shared-exists(μ), γ)` of SharedSubtype-ReservedLoan-Exists, for a `μ`
    bounded by `U` and `γ ≤ α₀`. -/
theorem atCrossResLoan {ρ μ γ : Option Lifetime} {m : BC.ExtSubtypeMode} {res vis : Bool}
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Value}
    {τs : List BC.Value} {v_c : Value} (hm : m = .sharedExists ρ)
    (h : Value.SatBelowModesIf Γ' U m (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs))
    (hμ : ∀ u ∈ U, BC.LftLe Γ' μ u) (hγ : BC.LftLe Γ' γ (some α₀)) :
    Value.SatBelowMode Γ' ∅ (BC.ExtSubtypeMode.cross Γ' (.sharedExists μ) γ) v_c := by
  have hc := (h ρ hm).crossResLoan
  generalize hcm : BC.ExtSubtypeMode.cross Γ' (.sharedExists μ) γ = mc
  intro r hr
  subst hr
  exact hc.atAny (lftLe_bounds_cross hμ hγ hcm) r rfl

end Value.SatBelowModesIf

/-- Lean-only: the hypothesis of the bounded view transports: the recorded constraints below the
    mode (`Value.SatBelowMode Γ' ∅ m v`, the hypothesis of the unbounded ones) and below every
    mode lifetime bounded by `U` (`Value.SatBelowModesIf Γ' U m v`). Proof-only. -/
def Value.SatBelowModeB (Γ' : LftCtx) (U : List (Option Lifetime)) (m : BC.ExtSubtypeMode)
    (v : Value) : Prop :=
  Value.SatBelowMode Γ' ∅ m v ∧ Value.SatBelowModesIf Γ' U m v

namespace Value.SatBelowModeB

variable {Γ' : LftCtx} {U : List (Option Lifetime)}

theorem sharedStrict {v : Value} : Value.SatBelowModeB Γ' U .sharedStrict v :=
  ⟨Value.SatBelowMode.sharedStrict, Value.SatBelowModesIf.sharedStrict⟩

theorem modeStrict {m : BC.ExtSubtypeMode} {v : Value} :
    Value.SatBelowModeB Γ' U m.strict v :=
  ⟨Value.SatBelowMode.modeStrict, Value.SatBelowModesIf.modeStrict⟩

theorem sub {m : BC.ExtSubtypeMode} {v w : Value}
    (hsub : ∀ «λ» : Lifetime,
      Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) w ⊆
        Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v)
    (h : Value.SatBelowModeB Γ' U m v) : Value.SatBelowModeB Γ' U m w :=
  ⟨h.1.sub hsub, h.2.sub hsub⟩

theorem child {m : BC.ExtSubtypeMode} {v w : Value}
    (heq : ∀ «λ» : Lifetime,
      Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v =
        Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) w)
    (h : Value.SatBelowModeB Γ' U m v) : Value.SatBelowModeB Γ' U m w :=
  ⟨h.1.child heq, h.2.child heq⟩

/-- The hypothesis at the inner mode of a SharedSubtype-Lower node. -/
theorem lower {ρ ρ' : Option Lifetime} {m : BC.ExtSubtypeMode} {v : Value}
    (hm : m = .sharedExists ρ') (hU : ∀ u ∈ U, LftLe Γ' ρ u)
    (h : Value.SatBelowModeB Γ' U m v) : Value.SatBelowModeB Γ' U (.sharedExists ρ) v :=
  ⟨h.2.atLower hm hU, h.2.lower hm⟩

/-- The content of a mutable borrow of initial lifetime `α₀`, crossed at `γ ≤ α₀`, with `α₀`
    added to the bounds (SharedSubtype-MutableBorrow-Exists). -/
theorem crossMutBorrow {ρ γ : Option Lifetime} {m : BC.ExtSubtypeMode} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (hm : m = .sharedExists ρ) (hγ : LftLe Γ' γ (some α₀))
    (h : Value.SatBelowModeB Γ' U m (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    Value.SatBelowModeB Γ' (some α₀ :: U) (BC.ExtSubtypeMode.cross Γ' m γ) v_c :=
  ⟨h.1.crossMutBorrow hm hγ, h.2.crossMutBorrow hm⟩

/-- The content of a reserved loan of initial lifetime `α₀` at the mode
    `cross(Γ', shared-exists(μ), γ)` of SharedSubtype-ReservedLoan-Exists, for a `μ` bounded by
    `U` and `γ ≤ α₀`, with `α₀` added to the bounds. -/
theorem crossResLoan {ρ μ γ : Option Lifetime} {m : BC.ExtSubtypeMode} {res vis : Bool}
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Value}
    {τs : List BC.Value} {v_c : Value} (hm : m = .sharedExists ρ)
    (hμ : ∀ u ∈ U, LftLe Γ' μ u) (hγ : LftLe Γ' γ (some α₀))
    (h : Value.SatBelowModeB Γ' U m (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)) :
    Value.SatBelowModeB Γ' (some α₀ :: U)
      (BC.ExtSubtypeMode.cross Γ' (.sharedExists μ) γ) v_c :=
  ⟨h.2.atCrossResLoan hm hμ hγ, h.2.crossResLoan hm⟩

/-- Along a subtyping step (which records no new hidden constraint). -/
theorem subtype {m : BC.ExtSubtypeMode} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γx : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γx Α Λ v v') (h : Value.SatBelowModeB Γ' U m v) :
    Value.SatBelowModeB Γ' U m v' :=
  h.sub (fun «λ» => hsub.sharedHiddenConstraints_subset Γ' (.sharedExists (some «λ»)))

end Value.SatBelowModeB

/-- `SharedSubtypeVT.mono_strict` for a bounded view in `shared-strict`. -/
theorem SharedSubtypeVTB.mono_sharedStrict {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hw : BC.Value.WellFormed D Δ.toBC τ)
    (h : SharedSubtypeVTB D Δ U Γ m v τ) (hm : m = .sharedStrict) :
    SharedSubtypeVTB D Δ U Γ' m v τ := by
  subst hm
  exact (h.toVT.mono_strict hD hΓΓ' hw).toVTB_strict rfl U

/-- Lean-only: the mode reached by crossing a mutable borrow or a reserved loan in `Γ'`, from
    the one reached in `Γ`: the same; or `shared-exists(λ)` where `Γ` reaches `shared-strict`,
    for a lifetime `λ` not hidden below the mode lifetime and the witness; or, when `K` holds,
    `shared-exists(ρ)` where `Γ` reaches `shared-exists(γ)` (the witness `γ`), with
    `Γ' ⊢ ρ ≤ γ`. Proof-only. -/
def LftCtx.CrossWeaken (K : Prop) (Γ Γ' : LftCtx) : Prop :=
  ∀ ρ γ : Option Lifetime,
    BC.ExtSubtypeMode.cross Γ' (.sharedExists ρ) γ =
        BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) γ ∨
      (BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) γ = .sharedStrict ∧
        ∃ ρ₀ «λ», ρ = some ρ₀ ∧
          BC.ExtSubtypeMode.cross Γ' (.sharedExists ρ) γ = .sharedExists (some «λ») ∧
          «λ» ∉ Γ.hidden ∧ BC.LftLe Γ' (some «λ») ρ ∧ BC.LftLe Γ' (some «λ») γ) ∨
      (K ∧ BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) γ = .sharedExists γ ∧
        BC.ExtSubtypeMode.cross Γ' (.sharedExists ρ) γ = .sharedExists ρ ∧ BC.LftLe Γ' ρ γ)

/-- A weakening with new hidden facts changes the crossed modes as in `cross_newHidden`. -/
theorem LftCtx.NewHiddenFacts.crossWeaken {Γ Γ' : LftCtx} (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hnew : Γ.NewHiddenFacts Γ') : LftCtx.CrossWeaken False Γ Γ' := by
  intro ρ γ
  rcases cross_newHidden hΓΓ' hnew ρ γ with h | h
  case inl => exact Or.inl h
  case inr => exact Or.inr (Or.inl h)

/-- **`SharedSubtypeVTB.mono` for an abstract change of the crossed modes**
    (`LftCtx.CrossWeaken K`). When `K` holds, a crossing may reach `shared-exists(ρ)` in `Γ'`
    where it reached `shared-exists(γ)` in `Γ`, with `Γ' ⊢ ρ ≤ γ`; the content view is then
    lowered (SharedSubtype-Lower), which needs the mode lifetime to be bounded by `U` (`hmU`). -/
theorem SharedSubtypeVTB.mono_gen {K : Prop} {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {m : BC.ExtSubtypeMode}
    {v : Value} {τ : BC.Value} (hD : D.WellFormed) (hsh : m.IsShared)
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hnew : LftCtx.CrossWeaken K Γ Γ')
    (hmU : K → ∀ ρ, m = .sharedExists ρ → ∀ u ∈ U, LftLe Γ ρ u)
    (hw : BC.Value.WellFormed D Δ.toBC τ)
    (hsat : Value.SatBelowMode Γ' Γ.hidden m v)
    (hsatU : Value.SatBelowModes Γ' Γ.hidden U v)
    (h : SharedSubtypeVTB D Δ U Γ m v τ) :
    SharedSubtypeVTB D Δ U Γ' m v τ := by
  induction h generalizing Γ' with
  | lit hv hτ hs => exact .lit hv hτ (hs.mono_ext hD hΓΓ' (.lit rfl))
  | symbolicElim hv hτ hs ih =>
      exact .symbolicElim hv hτ (ih hsh hΓΓ' hnew hmU (.lit rfl)
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | symbolicSubtype hv hτ hs ih =>
      exact .symbolicSubtype hv hτ (ih hsh hΓΓ' hnew hmU (.lit rfl)
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | ifThenElseTrue hv hτ hs hc ih =>
      rw [hτ, BC.Value.WellFormed.ifThenElse_iff] at hw
      have hin := ih hsh hΓΓ' hnew hmU hw.2.1
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
        (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
      rcases hsh with rfl | ⟨ρ, rfl⟩
      case inl =>
        exact .ifThenElseTrue hv hτ hin
          ((Pin.mono_sharedStrict hD hΓΓ' hw.2.2 hc.toPin).toPinB_of_ne (fun _ h => by cases h) _)
      case inr =>
        -- TODO(exadt-w3): a pinned view in `m = shared-exists(ρ)` under the one-way
        -- weakening: `BC.ExtSubtype.mono_gen` carries a step binding `X` to `⟨Γ', X, ∅⟩` only
        -- when `ρ ∉ X` (`ModeOk`), which pins do not record. A step may bind `ρ`
        -- (ExtSubtype-Cons-Adt) while a nested `cross(Γ, m, β)` = `shared-strict` becomes
        -- `shared-exists(ρ)` in `Γ'`, whose `-Exists` steps need `ρ ∉ X`. Missing: the pin
        -- `pin(ext(Γ'), ∅, m, τ_c, τ'_c)`.
        exact .ifThenElseTrue hv hτ hin sorry
  | ifThenElseFalse hv hτ hc hs ih =>
      rw [hτ, BC.Value.WellFormed.ifThenElse_iff] at hw
      have hin := ih hsh hΓΓ' hnew hmU hw.2.2
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
        (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
      rcases hsh with rfl | ⟨ρ, rfl⟩
      case inl =>
        exact .ifThenElseFalse hv hτ
          ((Pin.mono_sharedStrict hD hΓΓ' hw.2.1 hc.toPin).toPinB_of_ne (fun _ h => by cases h) _) hin
      case inr =>
        -- TODO(exadt-w3): a pinned view in `m = shared-exists(ρ)` under the one-way
        -- weakening (see SharedSubtype-IfThenElse-True): `ModeOk` (`ρ ∉ X` for every step)
        -- is not recorded by pins. Missing: the pin `pin(ext(Γ'), ∅, m, τ_c, τ'_c)`.
        exact .ifThenElseFalse hv hτ sorry hin
  | var hv hτ hcontains => exact .var hv hτ hcontains
  | fnPtr hv hτ hs => exact .fnPtr hv hτ (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | tuple hv hτ hlen _ ih =>
      rw [hτ, BC.Value.WellFormed.tuple_iff] at hw
      exact .tuple hv hτ hlen (fun i hi => ih i hi hsh hΓΓ' hnew hmU (hw _ (List.getElem_mem _))
        (hsat.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_tuple_subset i hi))
        (hsatU.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_tuple_subset i hi)))
  | mutBorrow hv hτ hα hp hc _ =>
      rw [hτ, BC.Value.WellFormed.mutBorrow_iff] at hw
      exact .mutBorrow hv hτ (hΓΓ'.lftLe hα) (hp.mono_ext hD hΓΓ' hw.2.1)
        (hc.mono_sharedStrict hD hΓΓ' hw.2.2.1 hsh.strict_eq)
  | @mutBorrowExists U Γ₀ _ _ _ ρ _ α₀ _ γ _ _ _ _ τ''_c _ _ v_c hv hτ hm hγ hβ hc hcontent hs
      ih =>
      subst hm hv
      rw [hτ] at hw
      have hwsrc := hs.wf_bwd hD hw
      have hwc := (BC.Value.WellFormed.mutBorrow_iff.mp hwsrc).2.2.1
      have hγ' := hΓΓ'.lftLe hγ
      refine .mutBorrowExists rfl hτ rfl hγ' (hΓΓ'.lftLe hβ) hc ?_
        (hs.mono_ext hD hΓΓ' hwsrc)
      have hmUc : K → ∀ ρc, BC.ExtSubtypeMode.cross Γ₀ (.sharedExists ρ) γ = .sharedExists ρc →
          ∀ u ∈ some α₀ :: U, LftLe Γ₀ ρc u :=
        fun hK _ hc => lftLe_bounds_cross (hmU hK ρ rfl) hγ hc
      rcases hnew ρ γ with heq | ⟨hstrict, ρ₀, «λ», rfl, hcross, hlam, hlamρ, hlamγ⟩ |
          ⟨hK, hcΓ, hcΓ', hργ⟩
      case inl =>
        rw [heq]
        refine ih ((BC.ExtSubtypeMode.isShared_sharedExists _).cross_isShared _ _) hΓΓ' hnew hmUc
          hwc ?_ hsatU.crossMutBorrow
        rw [← heq]
        exact hsat.cross hγ' (fun «λ» hlam => shc_mutBorrow_eq «λ» hlam)
      case inr.inr =>
        -- `Γ` reaches `shared-exists(γ)` and `Γ'` `shared-exists(ρ)` with `ρ ≤ γ`: lower the
        -- content view (`γ` is bounded by `α₀ :: U` since `γ ≤ ρ` and `ρ` is bounded by `U`)
        rw [hcΓ']
        have hγU : ∀ u ∈ some α₀ :: U, LftLe Γ' γ u :=
          fun u hu => hΓΓ'.lftLe (hmUc hK γ hcΓ u hu)
        have hin := ih ((BC.ExtSubtypeMode.isShared_sharedExists _).cross_isShared _ _) hΓΓ' hnew
          hmUc hwc (by rw [hcΓ]; exact hsatU.crossMutBorrow.atAny hγU) hsatU.crossMutBorrow
        rw [hcΓ] at hin
        exact .lower rfl hργ hγU hin
      case inr.inl =>
        rw [hcross]
        have hstrictView : SharedSubtypeVTB D Δ (some α₀ :: U) Γ' .sharedStrict v_c τ''_c := by
          rw [hstrict] at hcontent
          exact hcontent.mono_sharedStrict hD hΓΓ' hwc rfl
        have hα : BC.LftLe Γ' (some «λ») (some α₀) := hlamγ.trans hγ'
        refine hstrictView.liftStrict Γ' (BC.ExtSubtypeMode.isShared_sharedExists _) ?_
        rw [← shc_mutBorrow_eq «λ» hα]
        exact hsat ρ₀ rfl «λ» hlam hlamρ
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      rw [hτ, BC.Value.WellFormed.mutBorrow_iff] at hw
      have hcur := Pin.mono_sharedStrict hD hΓΓ' hw.2.2.1 (hsh.strict_eq ▸ hcurrent)
      exact .cyclicMutBorrow hv hτ (hΓΓ'.lftLe hα)
        (hpromise.mono_ext hD hΓΓ' hw.2.1) (hsh.strict_eq ▸ hcur)
  | cyclicMutBorrowExists hv hτ hm hα hc hcurrent =>
      -- TODO(exadt-w3): a pinned view in `m = shared-exists(ρ)` under the one-way weakening:
      -- `BC.ExtSubtype.mono_gen` carries each step binding `X` to `⟨Γ', X, ∅⟩` only when
      -- `ρ ∉ X` (`ModeOk`), which pins do not record (a stronger context may turn a `cross`
      -- result into `shared-exists(ρ)`). Missing: the pin
      -- `pin(ext(Γ'), ∅, m, &mut α τ_p,0 τ_c,0, &mut β τ'_p τ'_c)`.
      exact .cyclicMutBorrowExists hv hτ hm (hΓΓ'.lftLe hα) hc sorry
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      rw [hτ, BC.Value.WellFormed.mutBorrow_iff] at hw
      have hcur := Pin.mono_sharedStrict hD hΓΓ' hw.2.2.1 (hsh.strict_eq ▸ hcurrent)
      exact .deadMutBorrow hv hτ (hΓΓ'.lftLe hα)
        (hpromise.mono_ext hD hΓΓ' hw.2.1) (hsh.strict_eq ▸ hcur)
  | deadMutBorrowExists hv hτ hm hα hc hcurrent =>
      -- TODO(exadt-w3): a pinned view in `m = shared-exists(ρ)` under the one-way weakening
      -- (see SharedSubtype-CyclicMutableBorrow-Exists): `ModeOk` is not recorded by pins.
      -- Missing: the pin `pin(ext(Γ'), ∅, m, &mut α τ_p,0 τ_c,0, &mut β τ'_p τ'_c)`.
      exact .deadMutBorrowExists hv hτ hm (hΓΓ'.lftLe hα) hc sorry
  | shrBorrow hv hτ hα hshared =>
      rw [hτ] at hw
      exact .shrBorrow hv hτ (hΓΓ'.lftLe hα) (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | deadShrBorrow hv hτ hα hshared =>
      rw [hτ] at hw
      exact .deadShrBorrow hv hτ (hΓΓ'.lftLe hα)
        (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | mutLoan hv hα hmem hshared =>
      exact .mutLoan hv (hΓΓ'.lftLe hα) hmem (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | mutLoanExists hv hm hα hmem hshared =>
      exact .mutLoanExists hv hm (hΓΓ'.lftLe hα) hmem
        (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | virtualMutLoan hv hα hmem hshared =>
      exact .virtualMutLoan hv (hΓΓ'.lftLe hα) hmem
        (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | virtualMutLoanExists hv hm hα hmem hshared =>
      exact .virtualMutLoanExists hv hm (hΓΓ'.lftLe hα) hmem
        (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | @cyclicMutLoan U₀ Γ₀ m₀ v₀ τ₀ vis ℓ Α_c α β τ_f τ_view τ_seq hv hmem hshared =>
      rcases hsh with rfl | ⟨ρ, rfl⟩
      · exact .cyclicMutLoan hv hmem (Pin.mono_sharedStrict hD hΓΓ' hw hshared)
      · -- TODO(exadt-w3): SharedSubtype-CyclicMutableLoan uses the pinned relation; as in
        -- `SharedSubtypeVT.mono`, a pin in `shared-exists(ρ)` under the one-way weakening
        -- needs `ModeOk` for each step, which pins do not record. Missing:
        -- `pin(ext(Γ'), ∅, shared-exists(ρ), &mut_loan β τ_view, τ)`.
        exact .cyclicMutLoan (β := β) hv hmem sorry
  | fakeMutLoan hv hτ hα hi _ =>
      rw [hτ, BC.Value.WellFormed.mutLoan_iff] at hw
      exact .fakeMutLoan hv hτ (hΓΓ'.lftLe hα) (hi.mono_sharedStrict hD hΓΓ' hw.1 hsh.strict_eq)
  | fakeMutLoanExists hv hτ hm hα hi _ =>
      rw [hτ, BC.Value.WellFormed.mutLoan_iff] at hw
      exact .fakeMutLoanExists hv hτ hm (hΓΓ'.lftLe hα) (hi.mono_sharedStrict hD hΓΓ' hw.1 rfl)
  | virtualMutLoanSkip hv _ ih =>
      exact .virtualMutLoanSkip hv (ih hsh hΓΓ' hnew hmU hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | fakeMutLoanSkip hv _ ih =>
      exact .fakeMutLoanSkip hv (ih hsh hΓΓ' hnew hmU hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | shrLoan hv hτ _ ih =>
      rw [hτ, BC.Value.WellFormed.shrLoan_iff] at hw
      exact .shrLoan hv hτ (ih hsh hΓΓ' hnew hmU hw.1
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | resBorrow hv ha hb hmem hf hs =>
      have hrb := BC.Value.WellFormed.resBorrow_iff.mp (hs.wf_bwd hD hw)
      exact .resBorrow hv (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hmem (hf.mono_ext hD hΓΓ' hrb.2.2.1)
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | resBorrowExists hv hm ha hb hmem hf hs =>
      exact .resBorrowExists hv hm (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hmem hf
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | cyclicResBorrow hv ht hb hmem hf hc =>
      rw [ht, BC.Value.WellFormed.mutBorrow_iff] at hw
      exact .cyclicResBorrow hv ht (hΓΓ'.lftLe hb) hmem (hf.mono_ext hD hΓΓ' hw.2.1)
        (hc.mono_ext hD hΓΓ' (hc.wf_bwd hD hw.2.2.1))
  | cyclicResBorrowExists hv ht hm hb hmem hf hc =>
      -- TODO(exadt-w1): SharedSubtype-CyclicReservedBorrow-Exists now has a pinned premise in
      -- `m = shared-exists(ρ)`; as for SharedSubtype-CyclicMutableBorrow-Exists, carrying a
      -- step binding `X` to `⟨Γ', X, ∅⟩` by `BC.ExtSubtype.mono_gen` needs `ρ ∉ X`, which pins
      -- do not record. Missing: `pin(ext(Γ'), ∅, m, &β₀ mut (τ_f,0 | τ_view), τ)`.
      exact .cyclicResBorrowExists hv ht hm (hΓΓ'.lftLe hb) hmem hf sorry
  | activatedResBorrow hv ht hi ih =>
      rw [ht, BC.Value.WellFormed.resBorrow_iff] at hw
      exact .activatedResBorrow hv ht (ih hsh hΓΓ' hnew hmU (BC.Value.WellFormed.mutBorrow_iff.mpr
        ⟨BC.Compat.symm hw.1, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩)
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | activatedResBorrowSkip hv hi ih =>
      exact .activatedResBorrowSkip hv (ih hsh hΓΓ' hnew hmU hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | resBorrowRight hτ hinner ih =>
      rw [hτ, BC.Value.WellFormed.resBorrow_iff] at hw
      exact .resBorrowRight hτ (ih hsh hΓΓ' hnew hmU (BC.Value.WellFormed.mutBorrow_iff.mpr
        ⟨BC.Compat.symm hw.1, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩) hsat hsatU)
  | resLoan hv ha hb hp hi hmem hs _ =>
      have hrl := BC.Value.WellFormed.resLoan_iff.mp (hs.wf_bwd hD hw)
      exact .resLoan hv (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hp
        (hi.mono_sharedStrict hD hΓΓ' hrl.2.2.2.1 hsh.strict_eq) hmem
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | @resLoanExists U Γ₀ _ _ v_c _ _ _ _ τ'_c _ _ _ _ _ _ α₀ _ _ α' _ _ μ hv hm hμ hμU ha hb hp
      hcontent hmem hs ih =>
      subst hm hv
      have hwsrc := hs.wf_bwd hD hw
      have hwc := (BC.Value.WellFormed.resLoan_iff.mp hwsrc).2.2.2.1
      have hμU' : ∀ u ∈ U, LftLe Γ' μ u := fun u hu => hΓΓ'.lftLe (hμU u hu)
      have ha' := hΓΓ'.lftLe ha
      refine .resLoanExists rfl rfl (hΓΓ'.lftLe hμ) hμU' ha' (hΓΓ'.lftLe hb) hp ?_ hmem
        (hs.mono_ext hD hΓΓ' hwsrc)
      have hsatμ := hsatU.atAny hμU'
      have hmUc : K → ∀ ρc, BC.ExtSubtypeMode.cross Γ₀ (.sharedExists μ) α' = .sharedExists ρc →
          ∀ u ∈ some α₀ :: U, LftLe Γ₀ ρc u :=
        fun _ _ hc => lftLe_bounds_cross hμU ha hc
      rcases hnew μ α' with heq | ⟨hstrict, μ₀, «λ», rfl, hcross, hlam, hlamμ, hlamα⟩ |
          ⟨hK, hcΓ, hcΓ', hμα⟩
      case inl =>
        rw [heq]
        refine ih ((BC.ExtSubtypeMode.isShared_sharedExists _).cross_isShared _ _) hΓΓ' hnew hmUc
          hwc ?_ hsatU.crossResLoan
        rw [← heq]
        exact hsatμ.cross ha' (fun «λ» hlam => shc_resLoan_eq «λ» hlam)
      case inr.inr =>
        -- `Γ` reaches `shared-exists(α')` and `Γ'` `shared-exists(μ)` with `μ ≤ α'`: lower the
        -- content view
        rw [hcΓ']
        have hαU : ∀ u ∈ some α₀ :: U, LftLe Γ' α' u :=
          fun u hu => hΓΓ'.lftLe (hmUc hK α' hcΓ u hu)
        have hin := ih ((BC.ExtSubtypeMode.isShared_sharedExists _).cross_isShared _ _) hΓΓ' hnew
          hmUc hwc (by rw [hcΓ]; exact hsatU.crossResLoan.atAny hαU) hsatU.crossResLoan
        rw [hcΓ] at hin
        exact .lower rfl hμα hαU hin
      case inr.inl =>
        rw [hcross]
        have hstrictView : SharedSubtypeVTB D Δ (some α₀ :: U) Γ' .sharedStrict v_c τ'_c := by
          rw [hstrict] at hcontent
          exact hcontent.mono_sharedStrict hD hΓΓ' hwc rfl
        have hα : BC.LftLe Γ' (some «λ») (some α₀) := hlamα.trans ha'
        refine hstrictView.liftStrict Γ' (BC.ExtSubtypeMode.isShared_sharedExists _) ?_
        rw [← shc_resLoan_eq «λ» hα]
        exact hsatμ μ₀ rfl «λ» hlam hlamμ
  | cyclicResLoan hv hb hmem hs =>
      exact .cyclicResLoan hv (hΓΓ'.lftLe hb) hmem (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | cyclicResLoanExists hv hm hb hmem hs =>
      exact .cyclicResLoanExists hv hm (hΓΓ'.lftLe hb) hmem
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | activatedResLoan hv ht hd hp hc hi ih =>
      rw [ht, BC.Value.WellFormed.resLoan_iff] at hw
      exact .activatedResLoan hv ht (hΓΓ'.lftDead hd) hp
        (hc.mono_ext hD hΓΓ' (hc.wf_bwd hD hw.2.2.2.1))
        (ih hsh hΓΓ' hnew hmU (BC.Value.WellFormed.mutLoan_iff.mpr ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩)
          (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | ghost hv hi ih =>
      exact .ghost hv (ih hsh hΓΓ' hnew hmU hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | activatedResLoanSkip hv hi ih =>
      exact .activatedResLoanSkip hv (ih hsh hΓΓ' hnew hmU hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | resLoanDeadRight hτ hdead hpc hcf hinner ih =>
      rw [hτ, BC.Value.WellFormed.resLoan_iff] at hw
      exact .resLoanDeadRight hτ (hΓΓ'.lftDead hdead) hpc hcf
        (ih hsh hΓΓ' hnew hmU (BC.Value.WellFormed.mutLoan_iff.mpr ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩)
          hsat hsatU)
  | box hv hτ _ ih =>
      rw [hτ, BC.Value.WellFormed.box_iff] at hw
      exact .box hv hτ (ih hsh hΓΓ' hnew hmU hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | botBot hv hτ hcompat => exact .botBot hv hτ hcompat
  | botEnter hv _ ih =>
      exact .botEnter hv (ih hsh hΓΓ' hnew hmU hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | bot hτ hcompat => exact .bot hτ hcompat
  | shrLoanLeft hv _ ih =>
      exact .shrLoanLeft hv (ih hsh hΓΓ' hnew hmU hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | mutLoanRight hτ hinner _ =>
      rw [hτ, BC.Value.WellFormed.mutLoan_iff] at hw
      exact .mutLoanRight hτ (hinner.mono_sharedStrict hD (LftCtx.ctxLe_kill hΓΓ' _) hw.1 rfl)
  | shrLoanRight hτ _ ih =>
      rw [hτ, BC.Value.WellFormed.shrLoan_iff] at hw
      exact .shrLoanRight hτ (ih hsh hΓΓ' hnew hmU hw.1 hsat hsatU)
  | mutLoanRightExists hτ hm _ hs ih =>
      rw [hτ] at hw
      exact .mutLoanRightExists hτ hm (ih hsh hΓΓ' hnew hmU (hs.wf_bwd hD hw) hsat hsatU)
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | resBorrowRightExists hτ hm _ hs ih =>
      rw [hτ] at hw
      exact .resBorrowRightExists hτ hm (ih hsh hΓΓ' hnew hmU (hs.wf_bwd hD hw) hsat hsatU)
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | @lower U _ _ _ _ ρ _ hm hle hU _ ih =>
      have hU' : ∀ u ∈ U, LftLe Γ' ρ u := fun u hu => hΓΓ'.lftLe (hU u hu)
      exact .lower hm (hΓΓ'.lftLe hle) hU'
        (ih (BC.ExtSubtypeMode.isShared_sharedExists _) hΓΓ' hnew
          (fun _ ρ₁ h₁ => by cases h₁; exact hU) hw (hsatU.atAny hU') hsatU)
  | adt hv hτ hd hlenα hlenτ hcompat hm hηs hηρ hfield hlen _ ih =>
      rw [hτ] at hw
      exact .adt hv hτ hd hlenα hlenτ hcompat hm hηs
        (fun ρ hmρ l hl => hΓΓ'.lftLe (hηρ ρ hmρ l hl)) hfield hlen
        (fun k hk hk' => ih k hk hk' hsh hΓΓ' hnew hmU (by
          subst hfield
          exact BC.TypeDecl.fieldTypes_wellFormed hD hd hw k hk')
          (hsat.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_adt_subset k hk))
          (hsatU.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_adt_subset k hk)))
  | adtView hv hτ hmρ hd hlenα hlenτ hcompat hm hfield hlen _ ih =>
      rw [hτ] at hw
      exact .adtView hv hτ hmρ hd hlenα hlenτ hcompat hm hfield hlen
        (fun k hk hk' => ih k hk hk' hsh hΓΓ' hnew hmU (by
          subst hfield
          exact BC.TypeDecl.fieldTypes_wellFormed hD hd hw k hk')
          (hsat.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_adt_subset k hk))
          (hsatU.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_adt_subset k hk)))
  | cons hv hτ hlenτ hcompat hlen _ ih =>
      rw [hτ, BC.Value.WellFormed.cons_iff] at hw
      exact .cons hv hτ hlenτ hcompat hlen
        (fun k hk => ih k hk hsh hΓΓ' hnew hmU (hw.2.2 _ (List.getElem_mem _))
          (hsat.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_adt_subset k hk))
          (hsatU.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_adt_subset k hk)))


theorem SharedSubtypeVTB.mono {U : List (Option Lifetime)} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {m : BC.ExtSubtypeMode}
    {v : Value} {τ : BC.Value} (hD : D.WellFormed) (hsh : m.IsShared)
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hnew : Γ.NewHiddenFacts Γ')
    (hw : BC.Value.WellFormed D Δ.toBC τ)
    (hsat : Value.SatBelowMode Γ' Γ.hidden m v)
    (hsatU : Value.SatBelowModes Γ' Γ.hidden U v)
    (h : SharedSubtypeVTB D Δ U Γ m v τ) :
    SharedSubtypeVTB D Δ U Γ' m v τ :=
  h.mono_gen hD hsh hΓΓ' (hnew.crossWeaken hΓΓ') (fun hK => hK.elim) hw hsat hsatU

end BorrowCheck.LLBCA

end
