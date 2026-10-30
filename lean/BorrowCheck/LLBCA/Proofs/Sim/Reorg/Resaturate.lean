/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.Resaturate — re-saturation of the hidden constraints
  after a change of the environment or of the lifetime context (Lean-only simulation
  structure).

  `Env.SimInvariant.saturate` saturates from a state satisfying the whole simulation invariant.
  Re-saturating after a step that breaks the shared views (a give-back below a live shared loan,
  or `shc_close` making a lifetime not hidden comparable with a hidden one) only has the
  validity of the hidden constraints: the Reorg-AddHiddenConstraint steps need nothing else.
  The re-saturated context entails every justified hidden constraint, so the contents of the
  shared loans satisfy the hypothesis of the view transports there
  (`Env.LoansHiddenSat.satBelowMode`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Saturate
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeMono

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **Re-saturation**: from valid hidden constraints, finitely many Reorg-AddHiddenConstraint
    steps reach a saturated hidden extension, keeping the environment and the validity of the
    hidden constraints. -/
theorem HiddenConstraintsValid.resaturate {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hhcv : HiddenConstraintsValid Γ Ω) :
    ∃ Γs, Reorg D Δ Γ Ω Γs Ω ∧ Γ.HiddenExt Γs ∧ HiddenConstraintsValid Γs Ω ∧
      HiddenSaturated Γs Ω := by
  classical
  let cand : LftCtx → Finset (Lifetime × Lifetime) := fun Γ₁ =>
    ((Γ.live \ Γ.hidden) ×ˢ Γ.hidden).filter
      (fun p => ¬ BC.LftLe Γ₁ (some p.1) (some p.2))
  have key : ∀ n, ∀ Γ₁ : LftCtx, (cand Γ₁).card ≤ n → Γ.HiddenExt Γ₁ →
      Reorg D Δ Γ Ω Γ₁ Ω → HiddenConstraintsValid Γ₁ Ω →
      ∃ Γ', Reorg D Δ Γ Ω Γ' Ω ∧ Γ.HiddenExt Γ' ∧ HiddenConstraintsValid Γ' Ω ∧
        HiddenSaturated Γ' Ω := by
    intro n
    induction n with
    | zero =>
        intro Γ₁ hcard hext hr hhcv₁
        refine ⟨Γ₁, hr, hext, hhcv₁, ?_⟩
        intro c hlive hη hj
        by_contra hnot
        have hmem : (c.shorter, c.longer) ∈ cand Γ₁ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hnot⟩
          · rw [← hext.1, ← hext.2.2.1]
            exact hlive
          · rw [← hext.2.2.1]
            exact hη
        have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
    | succ n ih =>
        intro Γ₁ hcard hext hr hhcv₁
        by_cases hsat : HiddenSaturated Γ₁ Ω
        case pos => exact ⟨Γ₁, hr, hext, hhcv₁, hsat⟩
        case neg =>
          simp only [HiddenSaturated, not_forall] at hsat
          obtain ⟨c, hlive, hη, hj, hnot⟩ := hsat
          obtain ⟨hext₂, hle₂, hhcv₂⟩ := LftCtx.addHiddenConstraint_step hlive hη hj.rooted hhcv₁
          have hstep : DirectReorg D Δ Γ₁ Ω
              (Γ₁.addConstraint c (Finset.mem_sdiff.mp hlive).1 (Γ₁.hiddenLive hη)
                (Finset.mem_sdiff.mp hlive).2) Ω :=
            DirectReorg.addHiddenConstraint («λ» := c.shorter) (η := c.longer) hlive hη rfl
              hhcv₂ rfl
          refine ih _ ?_ (hext.trans hext₂) (Reorg.trans hr (Reorg.single hstep)) hhcv₂
          have hmem : (c.shorter, c.longer) ∈ cand Γ₁ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hnot⟩
            · rw [← hext.1, ← hext.2.2.1]
              exact hlive
            · rw [← hext.2.2.1]
              exact hη
          have hsub : cand (Γ₁.addConstraint c (Finset.mem_sdiff.mp hlive).1
              (Γ₁.hiddenLive hη) (Finset.mem_sdiff.mp hlive).2) ⊂ cand Γ₁ := by
            refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨_, hmem, ?_⟩
            · intro p hp
              obtain ⟨hp₁, hp₂⟩ := Finset.mem_filter.mp hp
              exact Finset.mem_filter.mpr ⟨hp₁, fun h => hp₂ (hle₂.lftLe h)⟩
            · intro hp
              apply (Finset.mem_filter.mp hp).2
              apply BC.LftLe.assum
              exact Finset.mem_insert_self c _
          have := Finset.card_lt_card hsub
          omega
  exact key _ Γ le_rfl (LftCtx.HiddenExt.refl Γ) Reorg.refl hhcv

/-- At a re-saturated context, the content of every shared loan satisfies the hypothesis of
    the view transports in `shared-exists(ρ)`, for every lifetime `ρ` not hidden below the
    loan's lifetime. -/
theorem HiddenConstraintsValid.resaturate_satBelowMode {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (hhcv : HiddenConstraintsValid Γ Ω)
    (hH : Ω.hiddenOf.toFinset ⊆ Γ.hidden) :
    ∃ Γs, Reorg D Δ Γ Ω Γs Ω ∧ Γ.HiddenExt Γs ∧ HiddenConstraintsValid Γs Ω ∧
      HiddenSaturated Γs Ω ∧
      ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {ρ_ℓ : Option Lifetime} {v_l : Value}
        {ρ : Lifetime} {H : Finset Lifetime},
        EnvRead Ω π_l (.shrLoan vis ℓ ρ_ℓ v_l) → BC.LftLe Γs (some ρ) ρ_ℓ → ρ ∉ Γ.hidden →
        Value.SatBelowMode Γs H (.sharedExists (some ρ)) v_l := by
  obtain ⟨Γs, hr, hext, hhcv', hsat⟩ := hhcv.resaturate (D := D) (Δ := Δ)
  have hHs : Ω.hiddenOf.toFinset ⊆ Γs.hidden := by
    rw [hext.2.2.1]
    exact hH
  refine ⟨Γs, hr, hext, hhcv', hsat, ?_⟩
  intro π_l vis ℓ ρ_ℓ v_l ρ H hl hρ hρh
  exact Env.LoansHiddenSat.satBelowMode (hsat.loansHiddenSat hHs) hl hρ
    (by rw [hext.2.2.1]; exact hρh)

end BorrowCheck.LLBCA

end
