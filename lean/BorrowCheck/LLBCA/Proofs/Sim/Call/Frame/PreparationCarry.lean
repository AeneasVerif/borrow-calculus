module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealRefineCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.MixedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.PreparationFrame

/-!
# The kill-step carry across the preparation of a `match`

The refinements of a `match` keep the frames and the hidden lifetimes. The initial-view
preparation keeps the BC views of the contents of the mutable borrows, in every frame. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- **The carry across an initial-view preparation.** -/
theorem Env.KillCarry.initialPreparation {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : InitialPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) : Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  refine ⟨fun k F _ hk => ?_, Env.RevealCarry.refine h.refinement hinv,
    Env.FrzCarry.of_bindings (refine_frames h.refinement).symm (fun i => ?_)
      (fun p hp => (h.refinement.anchors_iff hinv.core.wellFormedAndLive.declsWf p).mpr hp),
    .ofReal fun k _ _ _ _ hk => ?_⟩
  swap
  · have hv := h.views i
    revert hv
    cases Ω.bindings[i]? <;> cases Ω'.bindings[i]? <;> intro hv <;> cases hv
    · exact .none
    · rename_i hpq
      exact .some ⟨hpq.1, (InitialViews.initLfts_eq hpq.2).le⟩
  all_goals
    simp only [(Env.hctx_congr (fun x => by rw [h.refinement.hidden_eq])
      (h.refinement.anchors_iff hinv.core.wellFormedAndLive.declsWf))]
    obtain ⟨hfr, hb⟩ :=
      Env.iterate_outFrames_bindingsRel (refine_frames h.refinement).symm h.views k
    exact hk.initialViews hfr hb

/-- **The carry across a cyclic preparation of a `match`**, in the step's own context: the
    contents of the mutable borrows only lower, in that very context
    (`Env.CallerKillSteps.cyclicRepr`). -/
theorem Env.KillCarry.cyclicPreparation {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : CyclicPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) : Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  refine ⟨fun k F _ hk => ?_, Env.RevealCarry.refine h.refinement hinv,
    Env.FrzCarry.of_bindings (refine_frames h.refinement).symm (fun i => ?_)
      (fun p hp => (h.refinement.anchors_iff hD p).mpr hp), .ofReal fun k _ _ _ _ hk => ?_⟩
  swap
  · have hv := h.views i
    have him := h.images i
    have hsv := h.spineVis i
    revert hv him hsv
    cases Ω.bindings[i]? <;> cases Ω'.bindings[i]? <;> intro hv him hsv <;> cases hv
    · exact .none
    · rename_i hpq
      cases him with
      | some him =>
        cases hsv with
        | some hsv => exact .some ⟨hpq.1, (CyclicRepr.initLfts_eq hpq.2 hsv him.2).le⟩
  all_goals
    simp only [(Env.hctx_congr (fun x => by rw [h.refinement.hidden_eq])
      (h.refinement.anchors_iff hD))]
    let R : Binder × Value → Binder × Value → Prop := fun p q => p.1 = q.1 ∧
      (LLBCA.CyclicRepr D Δ (Env.hctx Γ Ω) p.2 q.2 ∧
        CyclicRepr.OrdinaryBases D Δ (Env.hctx Γ Ω) p.2 q.2 ∧
        p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ false)
    have hb : ∀ i : Nat, Option.Rel R Ω.bindings[i]? Ω'.bindings[i]? := by
      intro i
      have hr := h.views i
      generalize hget : Ω.bindings[i]? = o at hr ⊢
      generalize hget' : Ω'.bindings[i]? = o' at hr ⊢
      cases hr with
      | none => exact .none
      | @some p q hpq =>
          obtain ⟨b, v⟩ := p
          obtain ⟨b', v'⟩ := q
          have hl : Ω.lookup i = some v := by simp [Env.lookup, hget]
          have hl' : Ω'.lookup i = some v' := by simp [Env.lookup, hget']
          have hwf := hinv.core.wellFormedAndLive.bindingsWf (b, v) (List.mem_of_getElem? hget)
          simp only [Env.consAnonList] at hwf
          exact .some ⟨hpq.1, hpq.2, h.ordinaryBases i v v' hl hl', hwf⟩
    obtain ⟨hfrk, hbk⟩ := Env.iterate_outFrames_bindingsRel (refine_frames h.refinement).symm hb k
    refine hk.cyclicRepr (Γs := Env.hctx Γ Ω) (Γw := Env.hctx Γ Ω)
      (allowDead := false) hD hfrk (fun i => ?_) (fun {i b b' v v'} hg hg' => ?_)
      (Env.hctx_le_thaw Γ Ω)
    · have := hbk i
      revert this
      cases (Env.outFrames^[k] Ω).bindings[i]? <;>
        cases (Env.outFrames^[k] Ω').bindings[i]? <;> intro hr <;> cases hr
      · exact .none
      · rename_i hpq
        exact .some ⟨hpq.1, hpq.2.1⟩
    · have := hbk i
      rw [hg, hg'] at this
      cases this with
      | some hpq => exact hpq.2.2

/-- **The carry across the preparation of a `match`.** -/
theorem _root_.BorrowCheck.LLBCA.MatchPreparation.killCarry {D : BC.DeclCtx} {Δ : TyVarCtx}
    {L Φ : Nat → Finset Lifetime} {Γ : BC.LftCtx} {Ω Ω' : Env} (h : MatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) : Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  revert hinv
  induction h with
  | initial h => exact fun hinv => Env.KillCarry.initialPreparation h hinv
  | cyclic h => exact fun hinv => Env.KillCarry.cyclicPreparation h hinv
  | trans h₁ _ ih₁ ih₂ =>
      exact fun hinv => (ih₁ hinv).trans (ih₂ (h₁.refinement.preserves hinv))

/-- The carry of a refinement keeping the outer frames. -/
theorem _root_.BorrowCheck.LLBCA.Refine.killCarry_of_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx}
    {L Φ : Nat → Finset Lifetime} {Γ Ξ : BC.LftCtx} {Ω Ω' : Env} (h : Refine D Δ Γ Ω Ω')
    (hD : D.WellFormed) (hout : Ω'.outFrames = Ω.outFrames) : Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' :=
  Env.KillCarry.of_outFrames_eq hout (fun a ha => by rwa [h.hidden_eq] at ha)
    fun p hp => (h.anchors_iff hD p).mpr hp

end BorrowCheck.LLBCA.Call
