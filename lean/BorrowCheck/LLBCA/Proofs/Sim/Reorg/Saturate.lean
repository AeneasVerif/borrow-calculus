/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.Saturate — saturation of the hidden constraints by
  Reorg-AddHiddenConstraint steps (Lean-only simulation structure).

  From any state satisfying the simulation invariant, finitely many Reorg-AddHiddenConstraint
  steps reach a context entailing every hidden constraint justified as in
  `hidden_constraints_valid` (`HiddenSaturated`). The candidate constraints `λ ≤ η` range over
  the finite set `(live(Γ) ∖ hidden(Γ)) × hidden(Γ)`, which the steps do not change; each step
  entails one more candidate. The steps keep `toBC(Γ)`, and the invariant holds at the end
  (`shc_closed` follows from the saturation, `ShcClosed.of_saturated`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenSaturated

@[expose] public section

namespace BorrowCheck.LLBCA

theorem LftCtx.HiddenExt.refl (Γ : LftCtx) : Γ.HiddenExt Γ :=
  ⟨rfl, rfl, rfl, fun _ hc => hc, fun _ hc hn => absurd hc hn⟩

theorem LftCtx.HiddenExt.trans {Γ₁ Γ₂ Γ₃ : LftCtx} (h₁₂ : Γ₁.HiddenExt Γ₂)
    (h₂₃ : Γ₂.HiddenExt Γ₃) : Γ₁.HiddenExt Γ₃ := by
  obtain ⟨hl₁, hf₁, hh₁, hs₁, hn₁⟩ := h₁₂
  obtain ⟨hl₂, hf₂, hh₂, hs₂, hn₂⟩ := h₂₃
  refine ⟨hl₂.trans hl₁, hf₂.trans hf₁, hh₂.trans hh₁, hs₁.trans hs₂, ?_⟩
  intro c hc hnot
  by_cases hc₂ : c ∈ Γ₂.constraints
  case pos => exact hn₁ c hc₂ hnot
  case neg =>
    have h := hn₂ c hc hc₂
    rw [hh₁] at h
    exact h

theorem LftCtx.HiddenExt.toBC_eq {Γ Γ' : LftCtx} (h : Γ.HiddenExt Γ') : Γ'.toBC = Γ.toBC := by
  obtain ⟨hl, hf, hh, hs, hn⟩ := h
  apply LftCtx.toBC_eq_of_hiddenConstraints hh hl hf
  intro c
  constructor
  · intro hc
    by_cases hc₀ : c ∈ Γ.constraints
    case pos => exact Or.inl hc₀
    case neg => exact Or.inr ⟨(hn c hc hc₀).2, hc⟩
  · rintro (hc | ⟨-, hc⟩)
    · exact hs hc
    · exact hc

/-- One Reorg-AddHiddenConstraint step for a justified constraint `λ ≤ η` (`λ` visible to BC,
    `η` hidden): the extended context is a hidden extension, and keeps
    `hidden_constraints_valid`. -/
theorem LftCtx.addHiddenConstraint_step {Γ : LftCtx} {Ω : Env} {c : BC.LftConstraint}
    (hlive : BC.LftLive Γ.toBC c.shorter) (hη : c.longer ∈ Γ.hidden)
    (hj : HiddenConstraintJustified Γ Ω c) (hhcv : HiddenConstraintsValid Γ Ω) :
    Γ.HiddenExt (Γ.addConstraint c (Finset.mem_sdiff.mp hlive).1 (Γ.hiddenLive hη)
        (Finset.mem_sdiff.mp hlive).2) ∧
      BC.Ctx.Le Γ (Γ.addConstraint c (Finset.mem_sdiff.mp hlive).1 (Γ.hiddenLive hη)
        (Finset.mem_sdiff.mp hlive).2) ∧
      HiddenConstraintsValid (Γ.addConstraint c (Finset.mem_sdiff.mp hlive).1 (Γ.hiddenLive hη)
        (Finset.mem_sdiff.mp hlive).2) Ω := by
  have hle : BC.Ctx.Le Γ (Γ.addConstraint c (Finset.mem_sdiff.mp hlive).1 (Γ.hiddenLive hη)
      (Finset.mem_sdiff.mp hlive).2) :=
    BC.Ctx.Le.addConstraint (Γ := Γ.toLftCtx) c (Finset.mem_sdiff.mp hlive).1 (Γ.hiddenLive hη)
  refine ⟨⟨rfl, rfl, rfl, fun _ hc => Finset.mem_insert_of_mem hc, ?_⟩, hle, ?_⟩
  case refine_1 =>
    intro c' hc' hnot
    simp only [LftCtx.addConstraint, BC.LftCtx.addConstraint] at hc'
    rcases Finset.mem_insert.mp hc' with rfl | hc''
    case inl => exact ⟨(Finset.mem_sdiff.mp hlive).2, hη⟩
    case inr => exact absurd hc'' hnot
  case refine_2 =>
    intro c' hc'
    obtain ⟨hmem, hlong⟩ := Finset.mem_filter.mp hc'
    simp only [LftCtx.addConstraint, BC.LftCtx.addConstraint] at hmem
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    case inl =>
      obtain ⟨v₀, v, hadt, hroot, hlog⟩ := (hj.mono hle).valid
      exact ⟨v₀, v, hadt, hroot, hlog⟩
    case inr =>
      obtain ⟨v₀, v, hadt, hroot, hlog⟩ := hhcv c' (Finset.mem_filter.mpr ⟨hmem', hlong⟩)
      exact ⟨v₀, v, hadt, hroot.mono hle.lftLe, hlog.mono hle⟩

/-- **Saturation of the hidden constraints**: from a context whose hidden constraints are valid,
    finitely many Reorg-AddHiddenConstraint steps (keeping the environment) reach a saturated
    hidden extension, whose hidden constraints are still valid. -/
theorem LftCtx.exists_hiddenSaturated {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hhcv₀ : HiddenConstraintsValid Γ Ω) :
    ∃ Γ', Reorg D Δ Γ Ω Γ' Ω ∧ Γ.HiddenExt Γ' ∧ HiddenConstraintsValid Γ' Ω ∧
      HiddenSaturated Γ' Ω := by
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
        intro Γ₁ hcard hext hr hhcv
        refine ⟨Γ₁, hr, hext, hhcv, ?_⟩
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
        intro Γ₁ hcard hext hr hhcv
        by_cases hsat : HiddenSaturated Γ₁ Ω
        case pos => exact ⟨Γ₁, hr, hext, hhcv, hsat⟩
        case neg =>
          simp only [HiddenSaturated, not_forall] at hsat
          obtain ⟨c, hlive, hη, hj, hnot⟩ := hsat
          obtain ⟨hext₂, hle₂, hhcv₂⟩ := LftCtx.addHiddenConstraint_step hlive hη hj hhcv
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
  exact key _ Γ le_rfl (LftCtx.HiddenExt.refl Γ) Reorg.refl hhcv₀

/-- **Saturation is reachable**: from a state satisfying the simulation invariant, finitely
    many Reorg-AddHiddenConstraint steps reach a saturated context, keeping the environment,
    BC's view of the context and the invariant. -/
theorem Env.SimInvariant.saturate {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Γ', Reorg D Δ Γ Ω Γ' Ω ∧ Γ.HiddenExt Γ' ∧ Γ'.toBC = Γ.toBC ∧
      Env.SimInvariant D Δ Γ' [] Ω ∧ HiddenSaturated Γ' Ω := by
  obtain ⟨Γ', hr, hext, hhcv, hsat⟩ := LftCtx.exists_hiddenSaturated (D := D) (Δ := Δ)
    (by simpa only [Env.consAnonList_nil] using hinv.hiddenConstraintsValid)
  have hwf := hinv.core.wellFormedAndLive.toWellFormed
  have hsb₀ : Env.SharedBorrowsBelowLoans Γ (Env.consAnonList [] Ω) :=
    hwf.sharedBorrowsBelowLoans
  rw [Env.consAnonList_nil] at hsb₀
  have hsb : Env.SharedBorrowsBelowLoans Γ' Ω := hsb₀.mono hext.ctxLe
  have hH : Ω.hiddenOf.toFinset ⊆ Γ'.hidden := by
    rw [hext.2.2.1]
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf.2.1.2.2
  have hshc : ShcClosed Γ' Ω := ShcClosed.of_saturated hsb hH hsat
  refine ⟨Γ', hr, hext, hext.toBC_eq, ?_, hsat⟩
  exact hinv.addHidden hext (by simpa only [Env.consAnonList_nil] using hhcv)
    (by simpa only [Env.consAnonList_nil] using hshc)

end BorrowCheck.LLBCA

end
