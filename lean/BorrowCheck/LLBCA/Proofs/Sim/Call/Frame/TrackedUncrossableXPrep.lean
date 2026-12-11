module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXCore
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDOpen

/-!
# P3 at exposed borrows: the refinement and the preparations (round m23, w1)

The X twins of `TrackedUncrossablePrep.lean` (`reports/bc3-w3-m28.md` §3). A shared borrow's
retype is a leaf write (`Env.TrackedUncrossableX.envWrite_leaf_m23`); a cyclic representation pulls
the exposure back along the spine-fixed rewrite (`DirectRefine.cyclic`'s premise
`Value.SpineFixed v v'`: `Value.BelowBotD.spineFixed_tuD`, `Value.InArlArbContent.spineFixed_tuD`).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- **The exposure pulls back across a spine-fixed cyclic representation.** -/
theorem Value.ExposedMB.of_cyclicRepr_m23 {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value}
    {S : PathElems} (hrel : CyclicRepr D Δ Γ v v') (hsf : Value.SpineFixed v v')
    (h : v'.ExposedMB D S) : v.ExposedMB D S := by
  have hs := CyclicRepr.foldedSpineAlong_back S hrel h.1
  exact ⟨hs, fun hb => h.2.1 (hb.spineFixed_tuD hsf hs),
    fun ha => h.2.2 (ha.spineFixed_tuD hsf hs)⟩

/-- **P3-X across the replacement of a whole binding by a spine-fixed cyclic representation of
    it** (twin of `Env.TrackedUncrossable.envWrite_cyclicRepr`, with `DirectRefine.cyclic`'s
    premise `hsf`). -/
theorem Env.TrackedUncrossableX.envWrite_cyclicRepr_m23 {Δ : TyVarCtx} {Γ : LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} {i : Nat} {v v' : Value}
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) (hl : Ω.lookup i = some v)
    (hrel : _root_.BorrowCheck.LLBCA.CyclicRepr D Δ Γ v v') (hsf : Value.SpineFixed v v')
    (hw : EnvWrite Ω ⟨i, []⟩ v' Ω') : Env.TrackedUncrossableX D L Φ Ω' := by
  obtain rfl := EnvWrite.eq_update_tuD hl hw
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = v at hroot
  subst hroot
  refine hP3.update_m23 hget fun k x _ S ℓ α₀ α τ_p_0 τ_p w hrr htr hx hcr => ?_
  obtain ⟨r, hr₀, hrr₀⟩ := hrel.read_back hrr
  obtain ⟨w₀, rfl⟩ := CyclicRepr.mutBorrow_back_tu hrr₀
  exact ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hr₀, htr, hx.of_cyclicRepr_m23 hrel hsf,
    Value.WrapCrossableAt.of_cyclicRepr hrel hcr⟩

/-- **P3-X across the rewrite of one shared borrow's type annotations** (twin of
    `Env.TrackedUncrossable.shrBorrow_retype`): a leaf write. -/
theorem Env.TrackedUncrossableX.shrBorrow_retype_m23 {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} {i : Nat} {v v' : Value} {Pi : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {τ'₀ τ' : BC.Ty} {α : Option Lifetime} (hP3 : Env.TrackedUncrossableX D L Φ Ω)
    (hl : Ω.lookup i = some v) (hwv : Write v Pi (.shrBorrow ℓ α₀ τ'₀ α τ') v')
    (hw : EnvWrite Ω ⟨i, []⟩ v' Ω') : Env.TrackedUncrossableX D L Φ Ω' := by
  obtain rfl := EnvWrite.eq_update_tuD hl hw
  refine hP3.envWrite_leaf_m23 (π := ⟨i, Pi⟩) (.base hl hwv rfl) ?_ ?_
    (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
  · intro e Y hY
    simp [Value.BoxBorrowIteAlong] at hY
  · intro e Y hY
    simp [Value.FoldedSpineAlong] at hY

/-- **P3-X across one checked refinement step** (twin of `Env.TrackedUncrossable.directRefine`). -/
theorem Env.TrackedUncrossableX.directRefine_m23 {Δ : TyVarCtx} {Γ : LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (hP3 : Env.TrackedUncrossableX D L Φ Ω)
    (h : DirectRefine D Δ Γ Ω Ω') : Env.TrackedUncrossableX D L Φ Ω' := by
  cases h with
  | physical hl _ _ _ _ hw hi _ =>
      cases hw with
      | base _ _ hΩ =>
          subst hΩ
          exact hP3.of_outFrames_eq (Env.outFrames_update_of_lt Ω _ _ hi)
  | initial hl _ _ _ hwv _ hw => exact hP3.shrBorrow_retype_m23 hl hwv hw
  | current hl _ _ _ _ hwv _ hw => exact hP3.shrBorrow_retype_m23 hl hwv hw
  | cyclic hl hrel _ _ _ _ hw hsf => exact hP3.envWrite_cyclicRepr_m23 hl hrel hsf hw

/-- P3-X across a checked refinement (twin of `Env.TrackedUncrossable.refine`). -/
theorem Env.TrackedUncrossableX.refine_m23 {Δ : TyVarCtx} {Γ : LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (h : Refine D Δ Γ Ω Ω')
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω' := by
  induction h with
  | refl h => exact h ▸ hP3
  | step h₁ _ ih => exact ih (hP3.directRefine_m23 h₁)

/-- P3-X across the initial preparation (twin of
    `Env.TrackedUncrossable.initialPreparation`). -/
theorem Env.TrackedUncrossableX.initialPreparation_m23 {Δ : TyVarCtx} {Γ : LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (h : InitialPreparation D Δ Γ Ω Ω')
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω' :=
  hP3.refine_m23 h.refinement

/-- P3-X across the cyclic preparation (twin of
    `Env.TrackedUncrossable.cyclicPreparation`). -/
theorem Env.TrackedUncrossableX.cyclicPreparation_m23 {Δ : TyVarCtx} {Γ : LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (h : CyclicPreparation D Δ Γ Ω Ω')
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω' :=
  hP3.refine_m23 h.refinement

end BorrowCheck.LLBCA

end
