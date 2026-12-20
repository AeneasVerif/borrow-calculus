module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealRefineCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.MixedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.PreparationFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.AnchCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchSkel
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchCyclicRepr

/-!
# The kill-step carry across the preparation of a `match`

The refinements of a `match` keep the frames and the hidden lifetimes. The initial-view
preparation keeps the BC views of the contents of the mutable borrows, in every frame. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- Round m173B: **an initial-view change keeps the skeleton of the peeled root**: it changes
    only the initial types of shared borrows, which the skeleton forgets. -/
theorem InitialViews.skel_peelW_m173B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : InitialViews D Δ Γ v w) :
    w.peelW_m155I.skel_m166A = v.peelW_m155I.skel_m166A := by
  unfold InitialViews at h
  split at h
  case h_2 =>
      simp only [Value.peelW_m155I, Value.skel_m166A, InitialViewsList.skel_peelW_m173B h]
  case h_3 =>
      simp only [Value.peelW_m155I, Value.skel_m166A, InitialViews.skel_peelW_m173B h]
  case h_1 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_12 | h_13 | h_14 | h_15 | h_16 | h_17 | h_18
    | h_19 =>
      obtain ⟨hh, hc⟩ := h
      cases hh
      simp only [Value.peelW_m155I, Value.skel_m166A, InitialViews.skel_peelW_m173B hc]
  case h_10 =>
      obtain ⟨hh, -⟩ := h
      cases hh
      simp only [Value.peelW_m155I, Value.skel_m166A]
  case h_11 | h_20 =>
      obtain ⟨hh, hc⟩ := h
      cases hh
      simp only [Value.peelW_m155I, Value.skel_m166A, InitialViewsList.skel_peelW_m173B hc]
  case h_21 =>
      cases h
      rfl
termination_by sizeOf v

theorem InitialViewsList.skel_peelW_m173B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vs ws : List Value} (h : InitialViewsList D Δ Γ vs ws) :
    Values.skel_m166A (Values.peelW_m155I ws) = Values.skel_m166A (Values.peelW_m155I vs) := by
  cases vs with
  | nil =>
      cases ws with
      | nil => rfl
      | cons w ws => cases h
  | cons v vs =>
      cases ws with
      | nil => cases h
      | cons w ws =>
          simp only [Values.peelW_m155I, Values.skel_m166A, InitialViews.skel_peelW_m173B h.1,
            InitialViewsList.skel_peelW_m173B h.2]
termination_by sizeOf vs
end

/-- Round m173B: an initial-view change of a root is a root step of the anchor carry (same BC
    view, same initial lifetimes, same skeleton of the peel). -/
theorem InitialViews.anchRootStep_m173B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : InitialViews D Δ Γ v w) : v.AnchRootStep_m167B w := by
  refine ⟨le_of_eq (by rw [h.toBC_eq, InitialViews.initLfts_eq h]), fun G _ hA => ?_⟩
  unfold Value.AnchStoredP_m155I at hA ⊢
  exact hA.of_skel_m166A h.skel_peelW_m173B

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

/-- **The carry across an initial-view preparation.** (Round m173B: the anchor carry binding by
    binding, `InitialViews.anchRootStep_m173B`.) -/
theorem Env.KillCarry.initialPreparation {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : InitialPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) : Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  have hanch : Env.AnchCarryP_m155I L Ω Ω' := by
    refine Env.AnchCarryP_m155I.of_bindingsRel_m167B (refine_frames h.refinement).symm
      (fun i _ => ?_)
      (fun p hp => (h.refinement.anchors_iff hinv.core.wellFormedAndLive.declsWf p).mpr hp)
    have hv := h.views i
    generalize Ω.bindings[i]? = o at hv ⊢
    generalize Ω'.bindings[i]? = o' at hv ⊢
    cases hv with
    | none => exact .none
    | some hpq => exact .some ⟨hpq.1, hpq.2.anchRootStep_m173B⟩
  have hold : Env.KillCarryOld D Δ L Φ Γ Ω Γ Ω' := by
    refine ⟨fun k F _ hk => ?_, Env.RevealCarry.refine h.refinement hinv,
      Env.FrzCarry.of_bindings (refine_frames h.refinement).symm (fun i => ?_)
        (fun p hp => (h.refinement.anchors_iff hinv.core.wellFormedAndLive.declsWf p).mpr hp),
      .ofReal (Env.KillStepsCarryV.of_pairs_m290B fun k _ _ hk => ?_), hanch⟩
    · simp only [(Env.hctx_congr (fun x => by rw [h.refinement.hidden_eq])
        (h.refinement.anchors_iff hinv.core.wellFormedAndLive.declsWf)
        h.refinement.upConstraints_eq)]
      obtain ⟨hfr, hb⟩ :=
        Env.iterate_outFrames_bindingsRel (refine_frames h.refinement).symm h.views k
      exact hk.initialViews hfr hb
    · have hv := h.views i
      generalize Ω.bindings[i]? = o at hv ⊢
      generalize Ω'.bindings[i]? = o' at hv ⊢
      cases hv with
      | none => exact .none
      | some hpq => exact .some ⟨hpq.1, (InitialViews.initLfts_eq hpq.2).le⟩
    · simp only [(Env.hctx_congr (fun x => by rw [h.refinement.hidden_eq])
        (h.refinement.anchors_iff hinv.core.wellFormedAndLive.declsWf)
        h.refinement.upConstraints_eq)]
      obtain ⟨hfr, hb⟩ :=
        Env.iterate_outFrames_bindingsRel (refine_frames h.refinement).symm h.views k
      exact hk.initialViews hfr hb
  exact Env.KillCarry.ofOld hold (Env.OuterFormsCarry.touch_TODO (.initialPreparation h hinv))

/-- **The carry across a cyclic preparation of a `match`**, in the step's own context: the
    contents of the mutable borrows only lower, in that very context
    (`Env.CallerKillSteps.cyclicRepr`). -/
theorem Env.KillCarry.cyclicPreparation {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : CyclicPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) : Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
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
  /- the relation at each depth, as `Env.CallerKillSteps(V).cyclicRepr` take it -/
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
  /- the anchor carry, binding by binding (round m173B): same BC view (`images`), same initial
     lifetimes (`CyclicRepr.initLfts_eq`), and the peeled per-root form by
     `Value.AnchStoredP_m155I.cyclicRepr_m170A` (`views`, `spineFixed`) -/
  have hanch : Env.AnchCarryP_m155I L Ω Ω' := by
    refine Env.AnchCarryP_m155I.of_bindingsRel_m167B (refine_frames h.refinement).symm
      (fun i _ => ?_) (fun p hp => (h.refinement.anchors_iff hD p).mpr hp)
    have hv := h.views i
    have him := h.images i
    have hsv := h.spineVis i
    have hsf := h.spineFixed i
    generalize Ω.bindings[i]? = o at hv him hsv hsf ⊢
    generalize Ω'.bindings[i]? = o' at hv him hsv hsf ⊢
    cases hv with
    | none => exact .none
    | some hpq =>
      cases him with
      | some him =>
        cases hsv with
        | some hsv =>
          cases hsf with
          | some hsf =>
            refine .some ⟨hpq.1, le_of_eq ?_, fun _ _ hA => hA.cyclicRepr_m170A hpq.2 hsf⟩
            rw [CyclicRepr.initLfts_eq hpq.2 hsv him.2, him.2]
  have hold : Env.KillCarryOld D Δ L Φ Γ Ω Γ Ω' := by
    refine ⟨fun k F _ hk => ?_, Env.RevealCarry.refine h.refinement hinv,
      Env.FrzCarry.of_bindings (refine_frames h.refinement).symm (fun i => ?_)
        (fun p hp => (h.refinement.anchors_iff hD p).mpr hp), .ofReal (Env.KillStepsCarryV.of_pairs_m290B fun k _ _ hk => ?_),
      hanch⟩
    · simp only [(Env.hctx_congr (fun x => by rw [h.refinement.hidden_eq])
        (h.refinement.anchors_iff hD) h.refinement.upConstraints_eq)]
      obtain ⟨hfrk, hbk⟩ := Env.iterate_outFrames_bindingsRel (refine_frames h.refinement).symm hb k
      exact hk.cyclicRepr (Γs := Env.hctx Γ Ω) (Γw := Env.hctx Γ Ω) (allowDead := false) hD hfrk
        (relOf hbk) (obOf hbk) (Env.hctx_le_thaw Γ Ω)
    · have hv := h.views i
      have him := h.images i
      have hsv := h.spineVis i
      generalize Ω.bindings[i]? = o at hv him hsv ⊢
      generalize Ω'.bindings[i]? = o' at hv him hsv ⊢
      cases hv with
      | none => exact .none
      | some hpq =>
        cases him with
        | some him =>
          cases hsv with
          | some hsv => exact .some ⟨hpq.1, (CyclicRepr.initLfts_eq hpq.2 hsv him.2).le⟩
    · simp only [(Env.hctx_congr (fun x => by rw [h.refinement.hidden_eq])
        (h.refinement.anchors_iff hD) h.refinement.upConstraints_eq)]
      obtain ⟨hfrk, hbk⟩ := Env.iterate_outFrames_bindingsRel (refine_frames h.refinement).symm hb k
      exact hk.cyclicRepr (Γs := Env.hctx Γ Ω) (Γw := Env.hctx Γ Ω) (allowDead := false) hD hfrk
        (relOf hbk) (obOf hbk) (Env.hctx_le_thaw Γ Ω)
  exact Env.KillCarry.ofOld hold (Env.OuterFormsCarry.touch_TODO (.cyclicPreparation h hinv))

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
    (fun p hp => (h.anchors_iff hD p).mpr hp)
    (Env.hctx_up_of_sub (by rw [h.upConstraints_eq])
      (fun x hx => .inl (by rwa [h.hidden_eq]))
      (fun _ _ hl hnh => ⟨hl, fun hm => hnh (by rwa [h.hidden_eq] at hm)⟩))

end BorrowCheck.LLBCA.Call
