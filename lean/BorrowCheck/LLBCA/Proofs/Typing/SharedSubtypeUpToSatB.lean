/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeUpToSatB — bounded shared views up to the
  saturation of the hidden constraints (Lean-only proof device).

  `SharedSubtypeVTB.UpToSat U` is `SharedSubtypeVT.UpToSat` for the bounded judgement
  `SharedSubtypeVTB U`: the view holds in every extension of the context by orderings of a
  lifetime which is not hidden below a hidden one, in which the hidden constraints justified
  inside the value below every lifetime bounded by `U` hold (`Value.SatBelowBound`). The bounds
  of the view of a value read below a shared loan are the lifetime of that loan and the initial
  lifetimes of the mutable borrows and reserved loans crossed in between
  (`Env.LoansHiddenSat.satBelowBound`): the saturation of the hidden constraints then provides
  the hypothesis. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeMonoB
public import BorrowCheck.LLBCA.Proofs.Typing.ViewSatLoans

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLe)

/-! ### Saturation below a bound from the shared loans of the environment -/

/-- Prepending a read path satisfying the path conditions to a logical read. -/
theorem HiddenLogicalRead.prepend {Γ : BC.LftCtx} {Ω : Env} {«λ» : Lifetime} :
    ∀ {Q : PathElems} {w v x : Value}, Read w Q v → ShcPath Γ «λ» w Q →
      HiddenLogicalRead Γ Ω «λ» v x → HiddenLogicalRead Γ Ω «λ» w x := by
  intro Q
  induction Q with
  | nil =>
      intro w v x hr _ h
      have hv : v = w := Read.det hr (Read.base rfl rfl)
      subst hv
      exact h
  | cons e Q ih =>
      intro w v x hr hP h
      obtain ⟨w₁, hc, hr₁⟩ := Read.cons_iff.mp hr
      refine HiddenLogicalRead.step hc ?_ ?_ (ih hr₁ (hP.tail hc) h)
      case refine_1 =>
        intro ℓ' α₀ α τ_p_0 τ_p v_c he hw
        subst he hw
        exact hP.1 [] Q ℓ' α₀ α τ_p_0 τ_p v_c rfl (Read.base rfl rfl)
      case refine_2 =>
        intro res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs he hw
        subst he hw
        exact hP.2 [] Q res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs rfl (Read.base rfl rfl)

/-- The path conditions for every lifetime bounded by `U`, when the initial lifetimes of the
    mutable borrows dereferenced and of the reserved loans entered along the path are bounds. -/
theorem ShcPath.of_bounds {Γ : BC.LftCtx} {U : List (Option Lifetime)} {w : Value}
    {Q : PathElems}
    (hmb : ∀ P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c, Q = P₁ ++ PathElem.deref :: P₂ →
      Read w P₁ (.mutBorrow ℓ' α₀ α τ_p_0 τ_p v_c) → some α₀ ∈ U)
    (hrl : ∀ P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs, Q = P₁ ++ PathElem.loan :: P₂ →
      Read w P₁ (.resLoan res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs) → some α₀ ∈ U)
    {ρ : Lifetime} (hρ : ∀ u ∈ U, LftLe Γ (some ρ) u) : ShcPath Γ ρ w Q :=
  ⟨fun P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hr => hρ _ (hmb P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hr),
    fun P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hP hr =>
      hρ _ (hrl P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hP hr)⟩

/-- **Saturation below an admissible bound.** A value read at `Q` below the content of a shared
    loan of lifetime `ρ_o`, along a path whose conditions hold for every lifetime bounded by
    `U ∋ ρ_o`, is saturated below every bounded lifetime which is not hidden (the constraints are
    justified by that loan, as in `hidden_constraints_valid`). -/
theorem Env.LoansHiddenSat.satBelowBound {Γ : LftCtx} {Ω : Env} (h : Env.LoansHiddenSat Γ Ω)
    {π_o : Path} {vis : Bool} {ℓ : LoanId} {ρ_o : Option Lifetime} {w : Value}
    (hl : EnvRead Ω π_o (.shrLoan vis ℓ ρ_o w)) {Q : PathElems} {v : Value} (hr : Read w Q v)
    {U : List (Option Lifetime)} (hU : ρ_o ∈ U)
    (hpath : ∀ ρ : Lifetime, (∀ u ∈ U, LftLe Γ (some ρ) u) → ShcPath Γ ρ w Q) :
    Value.SatBelowBound Γ Γ.hidden U v := by
  intro ρ hρ hρU lam η P hlam hadt hP _
  obtain ⟨T, n, cons, αs?, τs, vs, ηs, hrP, hη⟩ := hadt
  have hlamU : ∀ u ∈ U, LftLe Γ (some lam) u := fun u hu => hlam.trans (hρU u hu)
  exact h hl (hρU ρ_o hU) hρ lam η _ hlam
    (HiddenLogicalRead.prepend hr (hpath lam hlamU) (.read hrP hP))
    ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩

/-! ### Bounded views up to saturation -/

/-- Lean-only: the bounded shared view `v ⊑ τ` in the mode `m` holds *up to the saturation of
    the hidden constraints below the bounds* `U`: in every context `Γ'` extending `Γ` only by
    orderings of a lifetime which is not hidden below a hidden one, in which the hidden
    constraints justified inside `v` below every lifetime bounded by `U` which is not hidden hold
    (`Value.SatBelowBound`). Proof-only. -/
def SharedSubtypeVTB.UpToSat (U : List (Option Lifetime)) (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Γ : LftCtx) (m : BC.ExtSubtypeMode) (v : Value) (τ : BC.Value) : Prop :=
  BC.Value.WellFormed D Δ.toBC τ → ∀ Γ' : LftCtx, BC.Ctx.Le Γ Γ' → Γ.NewHiddenFacts Γ' →
    Value.SatBelowBound Γ' Γ.hidden U v → SharedSubtypeVTB U D Δ Γ' m v τ

/-- At a context saturated below the bounds, a bounded view up to saturation holds. -/
theorem SharedSubtypeVTB.UpToSat.here {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTB.UpToSat U D Δ Γ m v τ) (hw : BC.Value.WellFormed D Δ.toBC τ)
    (hsat : Value.SatBelowBound Γ Γ.hidden U v) : SharedSubtypeVTB U D Δ Γ m v τ :=
  h hw Γ (BC.Ctx.Le.refl _) (LftCtx.NewHiddenFacts.refl Γ) hsat

/-- A bounded view whose mode lifetime is bounded by `U` holds up to saturation
    (`SharedSubtypeVTB.mono`). -/
theorem SharedSubtypeVTB.UpToSat.of_view {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} (hD : D.WellFormed)
    (hsh : m.IsShared) (hmU : ∀ ρ, m = .sharedExists ρ → ∀ u ∈ U, LftLe Γ ρ u)
    (h : SharedSubtypeVTB U D Δ Γ m v τ) : SharedSubtypeVTB.UpToSat U D Δ Γ m v τ := by
  intro hw Γ' hle hnew hsat
  have hsatU := hsat.toSatBelowModes
  have hsatm : Value.SatBelowMode Γ' Γ.hidden m v := by
    rcases hsh with rfl | ⟨ρ, rfl⟩
    case inl => exact Value.SatBelowMode.sharedStrict
    case inr => exact hsatU.atAny (fun u hu => hle.lftLe (hmU ρ rfl u hu))
  exact h.mono hD hsh hle hnew hw hsatm hsatU

/-- Fewer bounds. -/
theorem SharedSubtypeVTB.UpToSat.weaken {U₁ U₂ : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} (hU : U₂ ⊆ U₁)
    (hsat : ∀ {Γ' : LftCtx}, Value.SatBelowBound Γ' Γ.hidden U₂ v →
      Value.SatBelowBound Γ' Γ.hidden U₁ v)
    (h : SharedSubtypeVTB.UpToSat U₁ D Δ Γ m v τ) : SharedSubtypeVTB.UpToSat U₂ D Δ Γ m v τ :=
  fun hw Γ' hle hnew hs => (h hw Γ' hle hnew (hsat hs)).weaken U₂ hU

/-- A bounded view up to saturation is a view up to saturation when the saturation below the mode
    gives the saturation below the bounds (e.g. when a bound is below the mode lifetime). -/
theorem SharedSubtypeVTB.UpToSat.toVT {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ : LftCtx} {α₀ : Lifetime} {v : Value} {τ : BC.Value}
    (hU : ∀ {Γ' : LftCtx}, BC.Ctx.Le Γ Γ' →
      Value.SatBelow Γ' Γ.hidden (.sharedExists (some α₀)) v →
      Value.SatBelowBound Γ' Γ.hidden U v)
    (h : SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some α₀)) v τ) :
    SharedSubtypeVT.UpToSat D Δ Γ (.sharedExists (some α₀)) v τ :=
  fun hw Γ' hle hnew hs => (h hw Γ' hle hnew (hU hle hs)).toVT

end BorrowCheck.LLBCA

end
