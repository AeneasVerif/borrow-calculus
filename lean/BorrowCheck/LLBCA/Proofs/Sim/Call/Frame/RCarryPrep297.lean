module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarry297
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PreparationCarry

/-!
# The reach-tracked carry across the preparation of a `match` (round m297A)

A match preparation refines every frame (initial views, cyclic representations) keeping the hidden
lifetimes and the anchor pairs (`Refine.hidden_eq`, `Refine.anchors_iff`), so the subjects; the
outer-view clause transports (`Call.Env.CallerKillStepsV.initialViews`, `.cyclicRepr`) are generic
in the pairs and in every typing context above the step's, so they carry each component of the
reach-tracked forms. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)
open Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **A step keeping the hidden lifetimes and the anchor pairs (one way) and the run context,
    whose outer-view clause transport holds in every context above the step's.** -/
theorem Env.RCarryF_m297A.of_transport_m297A {L : Finset Lifetime} {Ξ : LftCtx} {Ω Ω' : Env}
    (hanc : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hK : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hstep : ∀ (k : Nat) (P : Lifetime → Lifetime → Prop) (Θ : LftCtx),
      BC.Ctx.Le (Env.hctx Ξ Ω) Θ →
      Call.Env.CallerKillStepsV D Δ P Θ (Env.outFrames^[k] Ω) →
      Call.Env.CallerKillStepsV D Δ P Θ (Env.outFrames^[k] Ω')) :
    Env.RCarryF_m297A D Δ L Ξ Ω Ξ Ω' := by
  intro k F _ h x
  rw [hK]
  exact (hstep k _ _ ((Env.hctx_le_thaw Ξ Ω).trans (BC.Ctx.Le.kill_self _ x)) (h x)).mono
    (fun α₀ a hP => by
      cases x with
      | none => exact ⟨Env.reach_mono_of_anchors subset_rfl hanc hP.1,
          List.mem_toFinset.mpr (hhid a (List.mem_toFinset.mp hP.2))⟩
      | some y => exact ⟨hP.1, Env.reach_mono_of_anchors subset_rfl hanc hP.2⟩)
    (BC.Ctx.Le.refl _)

/-- **The reach-tracked carry across an initial-view preparation.** -/
theorem Env.RCarryF_m297A.initialPreparation_m297A {L : Finset Lifetime} {Γ : LftCtx}
    {Ω Ω' : Env} (h : InitialPreparation D Δ Γ Ω Ω') (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.RCarryF_m297A D Δ L Γ Ω Γ Ω' := by
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  refine Env.RCarryF_m297A.of_transport_m297A
    (fun p hp => (h.refinement.anchors_iff hD p).mp hp)
    (fun a ha => by rwa [h.refinement.hidden_eq] at ha)
    (Env.hctx_congr (fun x => by rw [h.refinement.hidden_eq]) (h.refinement.anchors_iff hD))
    fun k _ _ _ hk => ?_
  obtain ⟨hfr, hb⟩ := Env.iterate_outFrames_bindingsRel (refine_frames h.refinement).symm h.views k
  exact hk.initialViews hfr hb

/-- **The reach-tracked carry across a cyclic preparation of a `match`.** -/
theorem Env.RCarryF_m297A.cyclicPreparation_m297A {L : Finset Lifetime} {Γ : LftCtx}
    {Ω Ω' : Env} (h : CyclicPreparation D Δ Γ Ω Ω') (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.RCarryF_m297A D Δ L Γ Ω Γ Ω' := by
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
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
  have relOf : ∀ {Ω₁ Ω₂ : Env}, (∀ i : Nat, Option.Rel R Ω₁.bindings[i]? Ω₂.bindings[i]?) →
      Env.CyclicRepr D Δ (Env.hctx Γ Ω) Ω₁ Ω₂ := fun {Ω₁ Ω₂} hbk i => by
    have hr := hbk i
    generalize Ω₁.bindings[i]? = o at hr ⊢
    generalize Ω₂.bindings[i]? = o' at hr ⊢
    cases hr with
    | none => exact .none
    | some hpq => exact .some ⟨hpq.1, hpq.2.1⟩
  have obOf : ∀ {Ω₁ Ω₂ : Env}, (∀ i : Nat, Option.Rel R Ω₁.bindings[i]? Ω₂.bindings[i]?) →
      ∀ {i : Nat} {b b' : Binder} {v v' : Value}, Ω₁.bindings[i]? = some (b, v) →
        Ω₂.bindings[i]? = some (b', v') →
        CyclicRepr.OrdinaryBases D Δ (Env.hctx Γ Ω) v v' ∧
          v.WellFormed D Δ (Env.hctx Γ Ω) ∅ false := fun {Ω₁ Ω₂} hbk {i _ _ _ _} hg hg' => by
    have hr := hbk i
    rw [hg, hg'] at hr
    cases hr with
    | some hpq => exact hpq.2.2
  refine Env.RCarryF_m297A.of_transport_m297A
    (fun p hp => (h.refinement.anchors_iff hD p).mp hp)
    (fun a ha => by rwa [h.refinement.hidden_eq] at ha)
    (Env.hctx_congr (fun x => by rw [h.refinement.hidden_eq]) (h.refinement.anchors_iff hD))
    fun k _ _ hle hk => ?_
  obtain ⟨hfrk, hbk⟩ := Env.iterate_outFrames_bindingsRel (refine_frames h.refinement).symm hb k
  exact hk.cyclicRepr (Γs := Env.hctx Γ Ω) (Γw := Env.hctx Γ Ω) (allowDead := false) hD hfrk
    (relOf hbk) (obOf hbk) hle

/-- **The reach-tracked carry across the preparation of a `match`.** -/
theorem MatchPreparation.rCarryF_m297A {L : Finset Lifetime} {Γ : LftCtx} {Ω Ω' : Env}
    (h : MatchPreparation D Δ Γ Ω Ω') (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.RCarryF_m297A D Δ L Γ Ω Γ Ω' := by
  revert hinv
  induction h with
  | initial h => exact fun hinv => Env.RCarryF_m297A.initialPreparation_m297A h hinv
  | cyclic h => exact fun hinv => Env.RCarryF_m297A.cyclicPreparation_m297A h hinv
  | trans h₁ _ ih₁ ih₂ =>
      exact fun hinv => (ih₁ hinv).trans (ih₂ (h₁.refinement.preserves hinv))

end BorrowCheck.LLBCA

end
