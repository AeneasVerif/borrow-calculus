module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealExitCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDrop
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RunArrival
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitPhase
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndPhaseChains
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SoftSlots
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem dropDeadHidden_outFrames (Ω : Env) :
    Ω.dropDeadHidden.outFrames = Ω.outFrames.dropDeadHidden := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

theorem dropDeadHidden_outer_frozen {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterFramesFrozen Γ Ω) : Env.OuterFramesFrozen Γ Ω.dropDeadHidden :=
  h.dropDeadHidden

theorem cleanup_caller_provenance {Ω Ω' : Env}
    (h : Ω'.outFrames = Ω.outFrames.dropDeadHidden) :
    Ω'.outFrames.toBC = Ω.outFrames.toBC ∧
      ∀ Γ₀, Env.OuterFramesFrozen Γ₀ Ω.outFrames →
        Env.OuterFramesFrozen Γ₀ Ω'.outFrames := by
  rw [h]
  exact ⟨Env.toBC_dropDeadHidden _, fun _ hf => dropDeadHidden_outer_frozen hf⟩

theorem iterate_outFrames_dropDeadHidden (k : Nat) (Ω : Env) :
    Env.outFrames^[k] Ω.dropDeadHidden = (Env.outFrames^[k] Ω).dropDeadHidden := by
  induction k generalizing Ω with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, dropDeadHidden_outFrames, ih]

/-- The caller kill-steps in a thawed reference context, read as `Env.KillStepsOutside` in the
    thawed typing context (both frozen sets are empty). -/
theorem Env.CallerKillSteps.toOutside {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ Θ : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} (h : Env.CallerKillSteps D Δ Ξ.thaw F Θ Ω) :
    Env.KillStepsOutside D Δ Θ.thaw F [] Ω :=
  h.mono_ctx (by rw [BC.LftCtx.extend_nil_nil]; exact BC.Ctx.Le.thaw_self Θ)
    fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩

/-- The converse of `Env.CallerKillSteps.toOutside`. -/
theorem Env.KillStepsOutside.toCaller {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ Θ : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} (h : Env.KillStepsOutside D Δ Θ.thaw F [] Ω) :
    Env.CallerKillSteps D Δ Ξ.thaw F Θ Ω :=
  Env.CallerKillSteps.mono_ctx (Γ := Θ.thaw) (Θ := Θ.thaw.extend [] [])
    (by rw [BC.LftCtx.extend_nil_nil]; exact BC.Ctx.Le.of_thaw Θ)
    (fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩) h

/-- The outer-view kill-steps across the closing drop of the dead hidden loans (twin of
    `Env.KillStepsOutside.dropDeadHidden`): the drop keeps the mutable borrows and the BC views
    of their contents. -/
theorem Env.CallerKillStepsV.dropDeadHidden {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx} {Ω : Env}
    (h : Env.CallerKillStepsV D Δ P Θ Ω) : Env.CallerKillStepsV D Δ P Θ Ω.dropDeadHidden := by
  refine Env.CallerKillStepsV.transport (fun {π'} {ℓ α₀ a τ_p_0 τ_p c} hr hnv hout _ => ?_) h
  obtain ⟨p, Q⟩ := π'
  obtain ⟨root', hl, hrd⟩ : ∃ r, Ω.dropDeadHidden.lookup p = some r ∧
      Read r Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p c) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  have hget : ∃ b r, Ω.bindings[p]? = some (b, r) ∧ root' = r.dropDeadHidden := by
    simp only [Env.lookup, Env.bindings_dropDeadHidden, List.getElem?_map] at hl
    obtain ⟨⟨b, r⟩, hbr, hroot⟩ := Option.map_eq_some_iff.mp
      (Option.map_map _ _ _ ▸ hl)
    exact ⟨b, r, hbr, by simpa using hroot.symm⟩
  obtain ⟨b, r, hbr, rfl⟩ := hget
  have hgetD : Ω.dropDeadHidden.bindings[p]? = some (b, r.dropDeadHidden) := by
    simp [Env.bindings_dropDeadHidden, hbr]
  have hlr : Ω.lookup p = some r := by simp [Env.lookup, hbr]
  obtain ⟨Q', u', hr', hcorr, hu⟩ := Read.dropDeadHidden_corr Q hrd
  obtain ⟨c', rfl, hcc⟩ : ∃ c', u' = .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p c' ∧
      c.toBC = c'.toBC := by
    rcases hu with hu | ⟨hu, hx⟩
    · exact ⟨c, hu.symm, rfl⟩
    · cases u' with
      | mutBorrow =>
          simp only [Value.dropDeadHidden, Value.mutBorrow.injEq] at hu
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hu
          exact ⟨_, rfl, Value.toBC_dropDeadHidden _⟩
      | shrLoan vis ℓ' a' w =>
          cases vis with
          | false =>
              cases a' with
              | none => exact absurd rfl (hx ℓ' w)
              | some => simp [Value.dropDeadHidden] at hu
          | true => cases a' with | none | some _ => simp [Value.dropDeadHidden] at hu
      | bot v => cases v with | _ => simp [Value.dropDeadHidden] at hu
      | _ => simp [Value.dropDeadHidden] at hu
  have hout₀ : Ω.OutsideCurFrame ⟨p, Q'⟩ := by
    unfold Env.OutsideCurFrame at hout ⊢
    simpa using hout
  have hnv₀ : ¬ Ω.VisiblePath ⟨p, Q'⟩ := by
    rintro ⟨x, v, hv, hvis⟩
    rw [hbr] at hv
    cases hv
    exact hnv ⟨x, r.dropDeadHidden, hgetD, hcorr.visibleAlong_iff.mp hvis⟩
  exact ⟨⟨p, Q'⟩, c', .base hlr hr', hcc, hnv₀, hout₀⟩

/-- The outer-view kill-steps across the metadata End (twin of `Env.KillStepsOutside.endRel`):
    the mutable borrows keep their current lifetime, and their contents follow the End. -/
theorem Env.CallerKillStepsV.endRel {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Ξ K : BC.LftCtx} {Ω Ω' : Env} (hD : D.WellFormed)
    (h : Env.CallerKillStepsV D Δ P K Ω) (hend : Env.EndRel D Ξ Ω Ω')
    (hdead : ∀ a, BC.LftDead Ξ (some a) → BC.LftDead K (some a))
    (hsrc : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      w.noLifetimeFor Ξ ∧ w.toBC.WellFormed D Δ.toBC ∧ τ_p.WellFormed D Δ.toBC) :
    Env.CallerKillStepsV D Δ P K Ω' := by
  intro π_b ℓ α₀ a τ_p_0 τ_p w' hr hnv hout hP
  obtain ⟨src, hsrc', hendv⟩ := Env.EndRel.read_right hend hr
  obtain ⟨σ_p_0, σ_p, w, rfl, -, hendp, hendc⟩ := hendv.mutBorrow_right_inv
  have hout₀ : Ω.OutsideCurFrame π_b := by
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [Env.curFrame_bindings_length_of_frames hend.1]
  have h₂ := h π_b ℓ α₀ a σ_p_0 σ_p w hsrc' (fun hv => hnv ((Env.EndRel.visiblePath_iff hend π_b).mpr hv))
    hout₀ hP
  obtain ⟨hnone, hwc, hwp⟩ := hsrc π_b ℓ α₀ (some a) σ_p_0 σ_p w hsrc'
  have hctx := BC.EndCtx.of_dead (K := K) hdead
  have hendw := hendc.toBC_of_noLifetimeFor hnone
  have hk : BC.Ctx.Le (K.killOpt (Ξ.endLft (some a))) (K.killOpt (some a)) := by
    by_cases hd : BC.LftDead Ξ (some a)
    · rw [show Ξ.endLft (some a) = none from if_pos hd]
      exact BC.Ctx.Le.kill_self K (some a)
    · rw [show Ξ.endLft (some a) = some a from if_neg hd]
      exact BC.Ctx.Le.refl _
  unfold HasType
  exact (BC.Subtype.endLifetimesCtx hD (hctx.kill (some a)) h₂ hwc hendw hendp
    hwp.closed).mono hk

/-- **The carry across the closing drop of the dead hidden loans.** -/
theorem Env.KillCarry.dropDeadHidden {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} (Ω : Env) : Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω.dropDeadHidden := by
  refine Env.KillCarry.ofOld ⟨fun k F _ hk => ?_, fun k F _ hk => ?_, ?_, .ofReal fun k _ _ _ _ hk => ?_⟩
    (Env.OuterFormsCarry.touch_TODO (.dropDeadHidden Ω))
  rotate_right 2
  · refine Env.FrzCarry.of_bindings (Env.frames_dropDeadHidden Ω).symm (fun i => ?_)
      (fun p hp => by rwa [Env.anchors, Env.folds_dropDeadHidden])
    rw [Env.bindings_dropDeadHidden, List.getElem?_map]
    cases Ω.bindings[i]? with
    | none => exact .none
    | some p => exact .some ⟨rfl, (Value.initLfts_dropDeadHidden p.2).le⟩
  · simp only [Env.hctx_dropDeadHidden]
    rw [iterate_outFrames_dropDeadHidden]
    exact hk.dropDeadHidden
  · simp only [Env.hctx_dropDeadHidden]
    rw [iterate_outFrames_dropDeadHidden]
    exact Env.KillStepsOutside.toCaller (Env.KillStepsOutside.dropDeadHidden hk.toOutside)
  · simp only [Env.hctx_dropDeadHidden]
    rw [iterate_outFrames_dropDeadHidden]
    exact hk.dropDeadHidden

theorem Env.EndRel.iterate_outFrames {D : BC.DeclCtx} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndRel D Ξ Ω Ω') (k : Nat) :
    Env.EndRel D Ξ (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω') := by
  induction k generalizing Ω Ω' with
  | zero => exact h
  | succ k ih =>
      simp only [Function.iterate_succ_apply]
      exact ih h.outFrames

/-- **The carry across the metadata End of Reorg-EndLifetimes**, in the context of the run: the
    lifetimes it ends are dead there, and the contents it rewrites store no lifetime it ends. -/
theorem Env.KillCarry.endLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env} {allowDead : Bool} (hD : D.WellFormed)
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Ξ Ω) ∅ allowDead)
    (hnone : Ω.noLifetimeFor Ξ) (hend : Env.EndLifetimes D Ξ Ω Ω') (hL : ∀ k, L k ⊆ Ξ.live) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  have hrel : Env.EndRel D (Env.hctx Ξ Ω) Ω Ω' := Env.EndLifetimes.iff_hctx.mp hend
  refine Env.KillCarry.ofOld
    ⟨fun k F _ hk => ?_, fun k F _ hk => ?_, fun k F hF hk x v' hm => ?_,
    .ofReal fun k _ _ _ _ hk => ?_⟩
    (Env.OuterFormsCarry.touch_TODO (.endLifetimes hD hwf hnone hend hL))
  rotate_right 2
  · obtain ⟨-, hb⟩ := Env.EndRel.iterate_outFrames hrel (k + 1)
    obtain ⟨i, hi', hi⟩ := List.getElem_of_mem hm
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hb
    have hi₀ : i < (Env.outFrames^[k + 1] Ω).bindings.length := hlen ▸ hi'
    obtain ⟨hx, hv⟩ := hget i hi₀ hi'
    simp only [List.get_eq_getElem, hi] at hx hv
    rw [Env.EndLifetimes.reach_eq hend (hF.trans (hL k)), hv.initLfts_eq]
    exact hk x _ (by rw [← hx]; exact List.getElem_mem hi₀)
  · simp only [Env.EndLifetimes.hctx_eq_of_live (Γ' := Ξ.thaw) hend rfl]
    refine hk.endRel hD (Env.EndRel.iterate_outFrames hrel k)
      (fun _ hd => (Env.hctx_le_thaw Ξ Ω).lftDead hd) ?_
    intro π_b ℓ α₀ α τ_p_0 τ_p w hr
    obtain ⟨π', hr'⟩ := EnvRead.of_iterate_outFrames k hr
    have hn := Env.noLifetimeFor_read hnone hr'
    simp only [Value.noLifetimeFor] at hn
    have hv := Env.wellFormed_read_at hwf hr'
    exact ⟨hn.2.2, (hv.2.2.2.1.weak hD).toBCWF, hv.2.2.2.2⟩
  swap
  · simp only [Env.EndLifetimes.hctx_eq_of_live (Γ' := Ξ.thaw) hend rfl]
    exact hk.endRel hD (Env.EndRel.iterate_outFrames hrel k)
      (fun p hp => hwf p (Env.mem_bindings_of_mem_iterate_outFrames _ hp))
      (fun p hp => Value.noLifetimeFor.hctx_iff_hctx.mp
        (hnone p (Env.mem_bindings_of_mem_iterate_outFrames _ hp)))
      (Env.hctx_thaw_le Ξ Ω) (Env.hctx_le_thaw Ξ Ω)
  simp only [Env.EndLifetimes.hctx_eq_of_live (Γ' := Ξ.thaw) hend rfl]
  refine Env.KillStepsOutside.toCaller
    (Env.KillStepsOutside.endRel hD hk.toOutside (Env.EndRel.iterate_outFrames hrel k)
    (fun _ hd => ?_) ?_)
  · rw [BC.LftCtx.extend_nil_nil]
    exact ((Env.hctx_le_thaw Ξ Ω).trans (BC.Ctx.Le.thaw_self _)).lftDead hd
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr
  obtain ⟨π', hr'⟩ := EnvRead.of_iterate_outFrames k hr
  have hn := Env.noLifetimeFor_read hnone hr'
  simp only [Value.noLifetimeFor] at hn
  have hv := Env.wellFormed_read_at hwf hr'
  exact ⟨hn.2.2, (hv.2.2.2.1.weak hD).toBCWF, hv.2.2.2.2⟩

/-! ### The pending kill-steps across the metadata End and the closing drop (round m40, w3) -/

/-- **The pending caller kill-steps across the metadata End** (twin of
    `Env.KillStepsOutside.endRel`, round m40): positions are kept, a pending subject stays
    pending. -/
theorem Env.CallerKillStepsQ.endRel_m40w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ Θ : BC.LftCtx}
    {F : Finset Lifetime} {Pd : Path → Prop} {Ω Ω' : Env} (hD : D.WellFormed)
    (h : Env.CallerKillStepsQ D Δ Γ F Θ Pd Ω) (hend : Env.EndRel D Ξ Ω Ω')
    (hdead : ∀ a, BC.LftDead Ξ (some a) → BC.LftDead Θ (some a))
    (hsrc : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      w.noLifetimeFor Ξ ∧ w.toBC.WellFormed D Δ.toBC ∧ τ_p.WellFormed D Δ.toBC) :
    Env.CallerKillStepsQ D Δ Γ F Θ Pd Ω' := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w' hr hnv hout hF hfr hfold
  obtain ⟨src, hsrc', hendv⟩ := hend.read_right hr
  obtain ⟨σ_p_0, σ_p, w, rfl, -, hendp, hendc⟩ := hendv.mutBorrow_right_inv
  have hout₀ : Ω.OutsideCurFrame π_b := by
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [Env.curFrame_bindings_length_of_frames hend.1]
  obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α σ_p_0 σ_p w hsrc'
    (fun hv => hnv ((hend.visiblePath_iff π_b).mpr hv)) hout₀ hF hfr
    (hfold.imp_right fun hn hi => hn (hend.insideFoldedHiding hi))
  obtain ⟨hnone, hwc, hwp⟩ := hsrc π_b ℓ α₀ α σ_p_0 σ_p w hsrc'
  have hctx := BC.EndCtx.of_dead (K := Θ) hdead
  have hendw := hendc.toBC_of_noLifetimeFor hnone
  refine ⟨fun ha => (h₁ (ha.imp_right hend.insideFoldedNotHiding)).imp_left fun ht => ?_,
    fun ha => ?_⟩
  · unfold HasType
    exact BC.Subtype.endLifetimesCtx hD hctx ht hwc hendw hendp hwp.closed
  · have hk : BC.Ctx.Le (Θ.killOpt (Ξ.endLft (some α₀))) (Θ.killOpt (some α₀)) := by
      by_cases hd : BC.LftDead Ξ (some α₀)
      · rw [show Ξ.endLft (some α₀) = none from if_pos hd]
        exact BC.Ctx.Le.kill_self Θ (some α₀)
      · rw [show Ξ.endLft (some α₀) = some α₀ from if_neg hd]
        exact BC.Ctx.Le.refl _
    unfold HasType
    exact (BC.Subtype.endLifetimesCtx hD (hctx.kill (some α₀)) (h₂ ha) hwc hendw hendp
      hwp.closed).mono hk

/-- **The pending caller kill-steps across the closing drop** (twin of
    `Env.KillStepsOutside.dropDeadHidden`, round m40). -/
theorem Env.CallerKillStepsQ.dropDeadHidden_m40w3 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Θ : BC.LftCtx} {F : Finset Lifetime} {Pd : Path → Prop} {Ω : Env}
    (h : Env.CallerKillStepsQ D Δ Γ F Θ Pd Ω) :
    Env.CallerKillStepsQ D Δ Γ F Θ (Env.DropPd_m40w3 Ω Pd) Ω.dropDeadHidden := by
  intro ⟨p, Q⟩ ℓ α₀ α τ_p_0 τ_p c hr hnv hout hF hfr hfold
  obtain ⟨root', hl, hrd⟩ : ∃ r, Ω.dropDeadHidden.lookup p = some r ∧
      Read r Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  have hget : ∃ b r, Ω.bindings[p]? = some (b, r) ∧ root' = r.dropDeadHidden := by
    simp only [Env.lookup, Env.bindings_dropDeadHidden, List.getElem?_map] at hl
    obtain ⟨⟨b, r⟩, hbr, hroot⟩ := Option.map_eq_some_iff.mp
      (Option.map_map _ _ _ ▸ hl)
    exact ⟨b, r, hbr, by simpa using hroot.symm⟩
  obtain ⟨b, r, hbr, rfl⟩ := hget
  have hgetD : Ω.dropDeadHidden.bindings[p]? = some (b, r.dropDeadHidden) := by
    simp [Env.bindings_dropDeadHidden, hbr]
  have hlr : Ω.lookup p = some r := by simp [Env.lookup, hbr]
  obtain ⟨Q', u', hr', hcorr, hu⟩ := Read.dropDeadHidden_corr Q hrd
  obtain ⟨c', rfl, hcc⟩ : ∃ c', u' = .mutBorrow ℓ α₀ α τ_p_0 τ_p c' ∧ c.toBC = c'.toBC := by
    rcases hu with hu | ⟨hu, hx⟩
    · exact ⟨c, hu.symm, rfl⟩
    · cases u' with
      | mutBorrow =>
          simp only [Value.dropDeadHidden, Value.mutBorrow.injEq] at hu
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hu
          exact ⟨_, rfl, Value.toBC_dropDeadHidden _⟩
      | shrLoan vis ℓ' a w =>
          cases vis with
          | false =>
            cases a with
            | none => exact absurd rfl (hx ℓ' w)
            | some => simp [Value.dropDeadHidden] at hu
          | true => cases a with | none | some => simp [Value.dropDeadHidden] at hu
      | bot v =>
          cases v with | none | some => simp [Value.dropDeadHidden] at hu
      | _ => simp [Value.dropDeadHidden] at hu
  have hout₀ : Ω.OutsideCurFrame ⟨p, Q'⟩ := by
    unfold Env.OutsideCurFrame at hout ⊢
    simpa using hout
  have hnv₀ : ¬ Ω.VisiblePath ⟨p, Q'⟩ := by
    rintro ⟨x, v, hv, hvis⟩
    rw [hbr] at hv
    cases hv
    exact hnv ⟨x, r.dropDeadHidden, hgetD, hcorr.visibleAlong_iff.mp hvis⟩
  have hfold₀ : α = none ∨ ¬ Ω.InsideFoldedHiding ⟨p, Q'⟩ α₀ := by
    refine hfold.imp_right fun hn hi => hn ?_
    obtain ⟨v, hv, hiv⟩ := Env.insideFoldedHiding_iff_along_lookup.mp hi
    rw [hlr] at hv
    cases hv
    exact Env.insideFoldedHiding_iff_along_lookup.mpr ⟨_, hl, hcorr.insideFoldedHidingAlong hiv⟩
  obtain ⟨h₁, h₂⟩ := h ⟨p, Q'⟩ ℓ α₀ α τ_p_0 τ_p c' (.base hlr hr') hnv₀ hout₀ hF hfr hfold₀
  have hty : ∀ {K : BC.LftCtx}, HasType D Δ K ∅ c' τ_p → HasType D Δ K ∅ c τ_p := by
    intro K hk
    unfold HasType at hk ⊢
    rwa [hcc]
  refine ⟨fun ha => (h₁ (ha.imp_right fun hi => ?_)).imp hty
    fun ⟨hne, hp⟩ => ⟨hne, Q', r, hlr, hcorr, hp⟩, fun ha => hty (h₂ ha)⟩
  obtain ⟨x, v, hv, hiv⟩ := Env.insideFoldedNotHiding_iff_along.mp hi
  rw [hgetD] at hv
  cases hv
  exact Env.insideFoldedNotHiding_iff_along.mpr ⟨x, r, hbr, hcorr.insideFoldedNotHidingAlong hiv⟩

/-- **The release of the pending caller kill-steps** (round m40, w3; the `Env.CallerKillStepsQ`
    twin of `Env.KillStepsOutsideP.plain_of_released`): a pending subject has a view, so its live
    form is asked only inside a folded value not hiding its initial lifetime; when no pending
    position is, the kill-steps are the plain ones. -/
theorem Env.CallerKillStepsQ.plain_of_released_m40w3 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Θ : BC.LftCtx} {F : Finset Lifetime} {Pd : Path → Prop} {Ω : Env}
    (h : Env.CallerKillStepsQ D Δ Γ F Θ Pd Ω)
    (hrel : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Pd q → EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      ¬ Ω.InsideFoldedNotHiding q α₀) :
    Env.CallerKillSteps D Δ Γ F Θ Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  refine ⟨fun hc => (h₁ hc).resolve_right fun ⟨hne, hp⟩ => ?_, h₂⟩
  cases α with
  | none => exact hne rfl
  | some a =>
      rcases hc with hc | hc
      · cases hc
      · exact hrel π_b ℓ α₀ a τ_p_0 τ_p w hp hr hc

/-- **The pending carry across the metadata End** (round m40, w3): the pending positions kept. -/
theorem Env.KillStepsCarryQ.endLifetimes_m40w3 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω' : Env} {allowDead : Bool}
    {Pd : Nat → Path → Prop} (hD : D.WellFormed)
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Ξ Ω) ∅ allowDead)
    (hnone : Ω.noLifetimeFor Ξ) (hend : Env.EndLifetimes D Ξ Ω Ω') :
    Env.KillStepsCarryQ D Δ L Φ Ξ Ω Ξ Ω' Pd Pd := by
  have hrel : Env.EndRel D (Env.hctx Ξ Ω) Ω Ω' := Env.EndLifetimes.iff_hctx.mp hend
  intro k F _ hk
  simp only [Env.EndLifetimes.hctx_eq_of_live (Γ' := Ξ.thaw) hend rfl]
  refine hk.endRel_m40w3 hD (Env.EndRel.iterate_outFrames hrel k)
    (fun _ hd => (Env.hctx_le_thaw Ξ Ω).lftDead hd) ?_
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr
  obtain ⟨π', hr'⟩ := EnvRead.of_iterate_outFrames k hr
  have hn := Env.noLifetimeFor_read hnone hr'
  simp only [Value.noLifetimeFor] at hn
  have hv := Env.wellFormed_read_at hwf hr'
  exact ⟨hn.2.2, (hv.2.2.2.1.weak hD).toBCWF, hv.2.2.2.2⟩

/-- **The pending carry across the closing drop** (round m40, w3): the pending positions follow
    the erased hidden shared loans (`Env.DropPd_m40w3`). -/
theorem Env.KillStepsCarryQ.dropDeadHidden_m40w3 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Pd : Nat → Path → Prop} (Ω : Env) :
    Env.KillStepsCarryQ D Δ L Φ Ξ Ω Ξ Ω.dropDeadHidden Pd
      (fun k => Env.DropPd_m40w3 (Env.outFrames^[k] Ω) (Pd k)) := by
  intro k F _ hk
  simp only [Env.hctx_dropDeadHidden]
  rw [iterate_outFrames_dropDeadHidden]
  exact hk.dropDeadHidden_m40w3

/-- **Explicit hypothesis: the End-exit pins carry the caller kill steps** (design v17,
    Revision 18: TRUE). Policy P's pins at
    the End exit (`end_pins_exit_carry_of`), from the invariant kit in its exit form
    (`Env.ExitKit`, as `Env.postPhaseWalk_kit` produces it), with, in addition, `Env.KillCarry` of
    the caller frames across them, for every tracked family `L` bounded by `F`, and the transport
    of P3 (`Env.TrackedUncrossable`, every tracked family; round 20). Round 23: BC's `endable`
    of the roots in `E` at the exit (`Env.ExitEndable`, w3's F1 plumbing) and the depth-`1` outer
    forms for the escape `F` at the pass's entry (w3's R-PDF-OUT), so that the final kit needs no
    `kitTODO`. Discharged by `Env.EndPinsExitCarry.of_stepCarry` (`Env.KillCarry.endPinsExitOF`). -/
def Env.EndPinsExitCarry (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (F : Finset Lifetime)
    (Γ : BC.LftCtx) (E : String → Prop) : Prop :=
  ∀ Ω : Env, Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
    Env.ExitKit D Δ Γ Ω → Env.ExitEndable D Δ Γ E Ω →
    (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
    Env.OuterFormsF D Δ (Env.hctx Γ.thaw Ω) F 1 Ω →
    ∀ Fz : Finset Lifetime, (∀ a ∈ Fz, a ∈ Ω.hidden → a ∈ Env.prot Γ Ω) →
    ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
      FrameTransport Ω.outFrames Ω₁.outFrames ∧
      (∀ b ∈ Ω₁.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ F) → Env.KillCarry D Δ L Φ Γ Ω Γ Ω₁) ∧
      ∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ Ω₁

/-- TODO(selfref): **the open parts of P3 across the End phase** (B8's residue; round 22,
    `reports/bc3-w1-r22.md` part 2). The End phase's transport of P3 (`Env.TrackedUncrossable`)
    is mechanized in `Env.TrackedUncrossable.endPhase` for every step but these facts:

    (i) **P3 at the End's entry** `Ω`: **removed from this residue in round m2 (w3)**. It was
       FALSE as a Lean proposition for a free `Φ` (crate C361 at `Φ = fun _ => Γ₀.frozen`). P3 at
       the entry is now a premise of `Env.TrackedUncrossable.endPhase` and of B8
       (`reorganization_endLifetimes_caller_framed_of`, which also returns P3 at its exit),
       threaded through `PreparedReorgFrameResult`, `Call.OutcomeCarry` (the carry of
       `Call.OutcomeFrame`) and the premises of the source and call interfaces
       (`SourceBlockAt`, `CallFrozenInductionStep`, …), established at the top level (where
       `Φ = fun _ => Γ.frozen` tracks nothing) and at each call entry
       (`Env.TrackedUncrossable.callEntry` and the residue `Env.P3DTransportOpen.p3CallEntry`).
       The steps without a mechanized P3 transport go through the `Env.P3DTransportOpen` rows
       `p3ReorgRun`, `p3EvalStmt`, `p3CallEntry`, `p3LiftFrozen` (verdicts there).
    (ii) **P3 across the give-back steps** (`DirectReorgEnd.GiveBack`) of the runtime cleanup:
       UNKNOWN. P3 says nothing about the borrows of a mutable borrow's content in the current
       frame, nor about loan positions; giving such a content back into an outer loan can put
       its borrows (or its folded values, through a fake loan's `loan` edge) on a crossable path.
       Round m23 (w3): owed only for the give-backs that change the frames below the current one
       (`b.outFrames ≠ a.outFrames`); the others keep P3 (`Env.TrackedUncrossable.of_outFrames_eq`,
       in `Env.TrackedUncrossable.endPhase`). What remains is a give-back writing into a frame
       below the current one: its content arriving in an outer loan slot (an arrival, through a
       revealed hidden lifetime of a caller fold, crate DA of `reports/bc3-w3-m20.md`), or its
       dead-borrow write at an outer borrow. Verdict: UNKNOWN. Round m24: the BC fact
       `BC.SubtypeTF.loanLeftTarget_m24w3` (a live loan type is a subtype only of a loan,
       reservation, `⊥` or Dead-Right borrow head) replaces m23's claim "only below a `⊥`",
       which is FALSE as stated: Subtype-MutableLoan types a live callee loan `mut_loan 'r` at a
       caller node `mut_loan 'y` when `'r ≤ 'y` (`reports/bc3-w3-m24.md` §2).
    Round 26 (M3a): the former part (iii), P3 across the dead-hidden cleanup, is proved
    (`Env.TrackedUncrossable.dropDeadHidden`: box/borrow paths now pass the loan nodes folded
    spines pass, so the removed hidden shared loans were transparent already).

    Round 31: the vacuous `hΦ : ∀ k, Γ₀.frozen ⊆ Φ k` (with `Γ₀` free, it held at `Γ₀.frozen = ∅`)
    is removed; `Φ` is the run's only through the callers.

    Round 40 (w3, the switch of B8 to the new walk `Env.postPhaseWalk_kit`): (iii) **P3D at the
    start of the post-phase walk** at the walk's families (`Γ'.live` tracked against `Γ.frozen`,
    `Γ' = Γ.endLifetimes Alpha`). Round 45: derived by the caller from `Env.P3D.endPhase_dl`
    (the give-backs' landing half proved, `Env.OuterLoansLandedD.giveBack`; the dying outer loans
    from `loans_landed` and `NoOutliveFrozen`); the TU half at the entry is `sim_inv`'s
    `tracked_uncrossable`. Open here are only its other premises: (iii-a) the landing half at the
    entry: **removed round 49** (Fix B of `reports/bc3-inv-entrycut.md`: the landing reads the
    whole environment, so it follows from `loans_landed`,
    `Env.OuterLoansLandedD.of_loansLanded_kst`);
    (iii-e) **round 59 (w3, K11″ K-END): dropped.** The End run is moved to the K11 form
    `Env.P3DK`: its landing half is `Env.P3D.endPhase_dl` at the empty tracked family (no TU-D
    obligation; the give-backs' landing half proved), its promise half (iii-k) below; the
    former entry TU-D (FALSE: crates InvK11N, DesK11R, `reports/bc3-design-k11.md` K2) and the
    give-backs' TU-D half (iii-b) are gone;
    (iii-k) **the promise half at the walk's start**: `Env.TrackedCrossPromise` at the walk's
    families, carried from `promise_landed` at the entry (`Env.PromiseLandedInv.outer`, K11′2
    "Derived") across the End run by the TCP-S rows of `reports/bc3-design-k11.md` §3.1/§K″3
    (give-back G-SLOT, ARB activation, `resBorrowCyclic` with `Env.CyclicSoftLanded`, the TCP-S
    kit twins of K-KIT). TRUE-argued (K″3 producer table); (iii-c) the anchor-chain
    inclusions across the give-backs at the depths their moved content leaves
    (`DirectReorgEnd.GiveBackCrossAt`: source in the frames below, receiving slot newer; UNKNOWN,
    `reports/bc3-inv-gbcyc.md` §5, claim GB-10). Round 50: the other depths and the in-place
    give-backs are proved (`DirectReorgEnd.GiveBack.chainSub_tuD`). Round 46: the chains across
    the other steps of the runtime cleanup (`DirectReorgEnd.chainSub_tuD`) and across the
    metadata End (`Env.EndLifetimes.chainSub_tuD`) are proved. P3D along the walk is
    `Env.P3DNext`, by `Env.PostWalkStep.p3DNext` (w3, round 59).

    **B8's open dependencies** (`reorganization_endLifetimes_caller_framed_of`; the transitive
    constants of its proof, a `getUsedConstants` walk, rounds 31–32), besides this lemma:
    * `Env.OuterFormsCarry.touchOpen_TODO`, at the rows `mbKeepProt` (UNKNOWN), `landingOpen`
      (UNKNOWN), `outerWrapAtUnc` (TRUE-argued, not mechanised, with `hcrossH`), `walkCrossH`
      (UNKNOWN; deleted round 41, unused) and `outerWrapAt` (TRUE-argued; through
      `touch_TODO`'s dispatcher). Round 32:
      `srcPhase` closed by `ReorgEnd.CheckedAt`, `outerWrapAtLegacy` deleted;
    * `Env.CallerContainerBelow.residual_open_live_TODO` (`belowWrite`, `mbKeepContainer`;
      UNKNOWN);
    * `Env.ProgressOpen.residue_TODO` (round m7; the former `Env.postWalk_progress_TODO`) and
      `Env.WalkOpen.residue_TODO` (w3, `Env.postPhaseWalk_kit`;
      round 40) and
      `ReorgEnd.tckResidual_open_TODO` (`Core/FksExit.lean`, through `ReorgEnd.tckResidual_rest`).
    Its `hX` (the exit pins' carry) is discharged by its callers
    (`reorganization_endLifetimes_frameTransport(_of)`), which add
    `Env.exitStep_outerKillCarry_TODO`, `Env.ExitWrapVStep.carry_TODO`,
    `Env.exitLive_arlOther_TODO`, `Env.arlPath_deadClause_adtRest_TODO` and w3's `exitLiveWalk_*`
    residues (`reorganization_endLifetimes_frameTransport`'s docstring). -/
theorem Env.TrackedUncrossable.endPhase_TODO {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hL : ∀ k, L k ⊆ Γ.frozen) :
      (∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
          (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
        DirectReorgEnd.GiveBack D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
        b.outFrames ≠ a.outFrames →
        Env.TrackedUncrossable D L Φ a → Env.TrackedUncrossable D L Φ b) ∧
      (∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
          (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
        DirectReorgEnd.GiveBack D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
        ∀ k, DirectReorgEnd.GiveBackCrossAt a b k →
          Env.ChainSubTuD (Env.outFrames^[k] a) (Env.outFrames^[k] b)) ∧
      Env.TrackedCrossPromise D (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen)
        Ω'.dropDeadHidden := by
  sorry

/-- **P3 at the start of the post-phase wrap walk** (round 22): P3 at the End's entry, carried
    across the ending of the hard shared borrows (`Env.TrackedUncrossable.shrEnvEnd`), the runtime
    cleanup (`ReorgEnd.Checked.trackedUncrossable`: leaf writes and same-children rewrites; the
    give-backs are open), the metadata End (`Env.TrackedUncrossable.endLifetimes`) and the
    dead-hidden cleanup. The open parts are `Env.TrackedUncrossable.endPhase_TODO`'s. -/
theorem Env.TrackedUncrossable.endPhase {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hL : ∀ k, L k ⊆ Γ.frozen) (hP3 : Env.TrackedUncrossable D L Φ Ω) :
    Env.TrackedUncrossable D L Φ Ω'.dropDeadHidden := by
  obtain ⟨hgb₀, -⟩ :=
    Env.TrackedUncrossable.endPhase_TODO hinv hgroup hchecked hmetadata hL
  /- A give-back keeping the frames below the current one keeps P3 (round m23); the others are
     the residue's part (ii). -/
  have hgb : ∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      DirectReorgEnd.GiveBack D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
      Env.TrackedUncrossable D L Φ a → Env.TrackedUncrossable D L Φ b := by
    intro a b ha hg hP
    by_cases hout : b.outFrames = a.outFrames
    · exact hP.of_outFrames_eq hout
    · exact hgb₀ a b ha hg hout hP
  have hs : Env.TrackedUncrossable D L Φ
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    hP3.shrEnvEnd (Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
      (fun _ hα => BC.LftDead.dead rfl hα) Ω)
  exact ((hchecked.trackedUncrossable hgb hs).endLifetimes hmetadata).dropDeadHidden

/-- Actual lifetime-ending realization with caller-image preservation. The BC view and the
initial lifetimes of every named caller binding are kept by the runtime cleanup, by the metadata
ending (chosen to keep them, `select_metadata_named_outer`) and by the functional dead-hidden
cleanup. The caller kill-steps are carried outside the per-depth frozen sets `Φ` of the run
(above the base frozen set). The pin premises need R1′ when a root is not endable (`hR1'`,
`Env.VisibleHiddenProtIfHard`, `reports/bc3-audit-r1.md` §2.4), and `hdying`
(`Env.DyingLoansIfHard`, `reports/bc3-inv-g19.md` §3.2) likewise. -/
theorem reorganization_endLifetimes_caller_framed_of
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hendable : Env.EndableOrNoHard D Δ (Γ.kill Alpha)
      (Env.hctx (Γ.kill Alpha) Ω) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.kill Alpha) Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hX : ∀ E, Env.EndPinsExitCarry D Δ Γ₀ Γ.frozen (Γ.endLifetimes Alpha) E)
    (hR1' : Env.VisibleHiddenProtIfHard D Δ (Γ.kill Alpha) Ω)
    (hdying : Env.DyingLoansIfHard D Δ (Γ.kill Alpha) Ω) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → (∀ k, Γ₀.frozen ⊆ Φ k) →
          Env.TrackedUncrossable D L Φ Ω →
          Env.KillCarry D Δ L Φ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
            Env.TrackedUncrossable D L Φ Ω' := by
  have hi := hinv.toReorgInvariantOf hgroup hendable hend
  have hclosed : Ω.ClosedCycles := hinv.closedCycles
  have houter : Env.OuterFrozen Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen
  obtain ⟨Ω_f, hsteps, hchecked, hif, hnone, hclosedf, hvf, hframe, hkf⟩ :=
    cleanup_run_caller_framed hf hi hinv houter hclosed hvars
  have hof : Env.OuterFrozen Γ Ω_f := Env.OuterFrozen.reorgEnd_exit hgroup houter hclosed hsteps
  obtain ⟨Ω_m, hmetadata₀, hwm, hdm, hcm, -, htom⟩ := hif.finish hnone hclosedf
  have hD : D.WellFormed := hif.wellFormed.declsWf
  have hmemOut : ∀ {b}, b ∈ Ω_f.outFrames.bindings → b ∈ Ω_f.bindings := fun hb => by
    rw [Env.bindings_eq_curFrame_append]
    exact List.mem_append_right _ (by rwa [← Env.outFrames_bindings])
  obtain ⟨Ω', hmetadata', hcur, hmetaFrame⟩ := select_metadata_named_outer hD
    (Env.EndLifetimes.iff_extend.mp hmetadata₀)
    (fun b hb => (hif.wellFormed.bindingsWf b (hmemOut hb)).weak hD)
    (fun b hb => Value.noLifetimeFor.hctx_iff.mp (hnone b (hmemOut hb)))
    (fun x v hm a ha => by
      rcases Finset.mem_union.mp (hof x v hm (Finset.mem_union_left _ ha)) with h | h
      · exact (BC.LftCtx.extend_nil_live _ _ a).2 (Or.inl (hgroup.frozen_live h))
      · exact (BC.LftCtx.extend_nil_live _ _ a).2
          (Or.inr (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω_f h))))
  have hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω' :=
    Env.EndLifetimes.iff_extend.mpr hmetadata'
  have hto' : Ω'.toBC = Ω_r := by
    simpa only [Env.toBC, hcur] using htom
  obtain ⟨hw', hd', hc', hhw'⟩ := hif.finish_chosen hnone hclosedf hmetadata
  have hv' := envEnding_preserves_var_frozen
    (fun _ ha => hgroup.frozen_live (hf ha)) hmetadata hvf
  obtain ⟨hf', hp'⟩ := hinv.outerFrozenPinned_exit hgroup hsteps hnone hmetadata
  have hdeadΞ : ∀ α, ¬ BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α →
      BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α) :=
    fun _ hα => BC.LftDead.dead rfl hα
  /- The post-phase walk (`Env.postPhaseWalk_kit`, round 40; its termination rests on w3's
     `Env.postWalk_progress_m7w3` (open cases `Env.ProgressOpen`), with P3D along the walk,
     `Env.P3DNext` (round 59, K11″ D8): at
     its start `Env.P3DK` (part (iii-k) of `Env.TrackedUncrossable.endPhase_TODO` and the landing
     half of `Env.P3D.endPhase_dl`), and `Env.PostWalkStep.p3DNext` along it), and its kill carry for every `L ⊆ Γ.frozen` and every `Φ`
     under P3 at the walk's start (`Env.TrackedUncrossable`): `Env.WalkOpen.walkKillCarry`.
     P3 at the walk's start is `Env.TrackedUncrossable.endPhase`, whose open parts are
     `Env.TrackedUncrossable.endPhase_TODO`'s (round 22, `reports/bc3-w1-r22.md` part 2). -/
  have hpl' : Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω' := hif.pinnedLinks_endLifetimes hmetadata
  have horc' : Env.OuterRevealedCovered D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
    (hinv.outerRevealed_endLifetimes hgroup).2 Ω_f Ω' _ hchecked hif hnone hclosedf
    hmetadata
  have hac' : Env.AnchorsContained (Γ.endLifetimes Alpha) Ω' :=
    hif.anchorsContained_finish hmetadata
  have hacyc' : Ω'.BorrowDepAcyclic := hmetadata.borrowDepAcyclic hif.borrowDepAcyclic
  have hvf' : Env.VarPayloadsFrozen (Γ.endLifetimes Alpha) Ω' :=
    Env.VarPayloadsFrozen.mono hv' (fun a ha => by
      change a ∈ (Γ.kill Alpha).frozen
      rw [hgroup.killSet_frozen]
      exact hf ha)
  obtain ⟨-, hCg, hTCP⟩ :=
    Env.TrackedUncrossable.endPhase_TODO (L := fun _ => ∅) (Φ := fun _ => ∅) hinv hgroup hchecked
      hmetadata (fun _ => Finset.empty_subset _)
  have hLL : Env.LoansLanded D Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.loansLanded
  /- The End run in the K11 form (round 59, K-END): the landing half by `Env.P3D.endPhase_dl` at
     the empty tracked family (its TU-D half vacuous), the promise half `hTCP`. -/
  have hTU0 : ∀ E : Env, Env.TrackedUncrossableD D (fun _ => ∅) (fun _ => Γ.frozen) E :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ htr => by simp at htr
  have hP3s : Env.P3DK D (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen)
      Ω'.dropDeadHidden :=
    ⟨hTCP, (Env.P3D.endPhase_dl (L := fun _ => ∅) hchecked hmetadata
      ⟨hTU0 _, Env.OuterLoansLandedD.of_loansLanded_kst hLL fun _ => subset_rfl⟩
      hLL hgroup (fun _ b _ _ _ _ => hTU0 b)
      (fun a b ha hs => hs.chainSub_tuD fun hg => hg.chainSub_tuD (hCg a b ha hg))
      hmetadata.chainSub_tuD (fun _ ha => ReorgEnd.Checked.softSlotsLanded houter hclosed hgroup ha)
      (Env.hctx_frozen_live_tuD hgroup)).2⟩
  have hstart : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden ∧
      Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := by
    have haa : Env.AnchorsAcyclic Ω' :=
      (hif.anchorsAcyclic.mono fun _ hp => (hmetadata.mem_anchors.mp hp).1).real
    have hfks : Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
      Env.FrozenKillStepsPreWrap.reorgEnd_exit hinv (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked
        hif hmetadata hi.sourceAt_endableRoots_batch (fun hm he => Env.mem_endableRootPos hm he)
        (fun _ h => h)
    obtain ⟨-, hst, -⟩ := Env.dropDeadHidden_simPreWrap hw'.declsWf hw' hd' hc' hacyc' hhw' hf'
      hp' hpl' hfks horc' hac' hvf' haa
    exact ⟨hst.toCore, hst.frozenKillStepsPre.preWrap⟩
  have hP3W : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω'.dropDeadHidden Ω₁ →
      Env.P3DNext D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω'.dropDeadHidden)
        (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen) Ω₁ := by
    intro Ω₁ hreach
    induction hreach with
    | refl => exact hP3s.toNext
    | tail hr hs ih =>
        obtain ⟨-, hc₁, -, -, hh₁, ha₁, -⟩ := Env.postWalk_carry hr hstart.1 hstart.2
        obtain ⟨-, -, -, -, hh₂, ha₂, -⟩ := Env.postWalk_carry (hr.tail hs) hstart.1 hstart.2
        exact hs.p3DNext hc₁ ih
          (fun _ a ha => by rwa [BC.LftCtx.endLifetimes, hgroup.killSet_frozen] at ha)
          (Env.ChainSubTuD.of_perm (fun a => by rw [hh₁, hh₂]) fun p => by rw [ha₁, ha₂])
          (Env.hctx_congr (fun a => by rw [hh₁]) fun p => by rw [ha₁])
  have hΓW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω'.dropDeadHidden Ω₁ →
      Env.hctx (Γ.endLifetimes Alpha) Ω'.dropDeadHidden = Env.hctx (Γ.endLifetimes Alpha) Ω₁ := by
    intro Ω₁ hreach
    obtain ⟨-, -, -, -, hh, ha, -⟩ := Env.postWalk_carry hreach hstart.1 hstart.2
    exact Env.hctx_congr (fun a => by rw [hh]) fun p => by rw [ha]
  obtain ⟨Ω_w, hdrop, hpend, hbc, hvw, hpreW, hwft, -, hwa, -, hnl, -, hkit⟩ :=
    Env.postPhaseWalk_kit hinv (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked hif hmetadata hw' hd'
      hc' hacyc' hhw' hf' hp' hpl' horc' hac' hvf' hgroup
      (by simpa only [Env.consAnonList_nil] using hinv.loansLanded) hP3W hΓW
      hi.sourceAt_endableRoots_batch (fun hm he => Env.mem_endableRootPos hm he) (fun _ h => h)
  have hkw : Env.ExitKit D Δ (Γ.endLifetimes Alpha) Ω_w :=
    (hkit _ (Env.ExitKitRest.walkStable Δ _)
      (Env.ExitKitRest.endPhase hinv (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked
        hmetadata)).toExitKit
  have hwkc : ∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) →
      Env.TrackedUncrossable D L Φ Ω'.dropDeadHidden →
      Env.KillCarry D Δ L Φ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden
        (Γ.endLifetimes Alpha) Ω_w ∧ Env.TrackedUncrossable D L Φ Ω_w := by
    intro L Φ _ hP3
    have hK := hkit
      (fun X => Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) X ∧
        Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) X ∧
        Env.TrackedUncrossable D L Φ X ∧
        Env.KillCarry D Δ L Φ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden (Γ.endLifetimes Alpha) X)
      (fun Tr X X' hs hX => by
        obtain ⟨hc₀, hf₀, hp₀, hk₀⟩ := hX
        obtain ⟨-, hc₁, hf₁, -⟩ := hs.carry hc₀ hf₀
        obtain ⟨hkc, hp₁⟩ :=
          Env.WalkOpen.residue_TODO (.walkKillCarry hc₀ hf₀ hs hp₀ (Γ.endLifetimes Alpha))
        exact ⟨hc₁, hf₁, hp₁, hk₀.trans hkc⟩)
      ⟨hstart.1, hstart.2, hP3, Env.KillCarry.refl _ _⟩
    exact ⟨hK.2.2.2, hK.2.2.1⟩
  /- The phase's caller carry from the End's entry to the post-wrap state `Ω_w`, given P3 at the
     walk's start. -/
  have hcarryW : ∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) →
      (∀ k, Γ₀.frozen ⊆ Φ k) → Env.TrackedUncrossable D L Φ Ω'.dropDeadHidden →
      Env.KillCarry D Δ L Φ Γ Ω (Γ.endLifetimes Alpha) Ω_w := by
    intro L Φ hL hΦ hP3
    have hwff : ∀ p ∈ Ω_f.bindings,
        p.2.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω_f) ∅ true :=
      hif.wellFormed.bindingsWf
    have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenWf.not_live
    have hctx : Env.KillCarry D Δ L Φ Γ Ω (Γ.kill Alpha) Ω :=
      Env.KillCarry.of_ctxLe (BC.Ctx.Le.killSet_self Γ Alpha) hX
        fun x hx hl => by
          cases (BC.Ctx.Le.killSet_self Γ Alpha).2 x (hX x hx) with
          | emptyDead hα_eq => cases hα_eq
          | dead hα_eq hn => cases hα_eq; exact hn hl
    /- round m33 (F-a1): the End run carries the landed live-viewed IFNH subjects pending
       (`Env.KillCarryQ`); the walk's landing wrap releases them (`Env.ProgressOpen.walkStepQ_m41w3`,
       round m40) -/
    obtain ⟨Pd', hQ, hPd⟩ := hkf Φ hΦ L
    have hQ' := (Env.KillCarryQ.ofCarry (Pd := fun _ _ => False) hctx).trans hQ
    have hP : Env.KillCarry D Δ L Φ (Γ.kill Alpha) Ω_f (Γ.endLifetimes Alpha) Ω_w :=
      (Env.KillCarry.endLifetimes hD hwff hnone hmetadata fun k _ ha =>
        hgroup.frozen_live (hL k ha)).trans
        ((Env.KillCarry.dropDeadHidden Ω').trans (hwkc L Φ hL hP3).1)
    /- round m40–m41 (w3): the pending carry through the metadata End and the closing drop
       (proved), the landing invariant at the walk's start (`pendingRunLanded_m41w3`), the walk's
       pending carry step by step with the invariant (`walkStepQ_m41w3`, along the walk as
       `hwkc`), and the release at the walk's end from `¬ Env.LandingTrigger` -/
    have hLI₀ := Env.ProgressOpen.residue_TODO (.pendingRunLanded_m41w3 hinv
      (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked hmetadata hPd)
    obtain ⟨-, -, -, Pd_w, hW, hrelW⟩ := hkit
      (fun X => Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) X ∧
        Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) X ∧
        Env.TrackedUncrossable D L Φ X ∧
        ∃ Pd_X : Nat → Path → Prop, Env.KillStepsCarryQ D Δ L Φ (Γ.endLifetimes Alpha)
          Ω'.dropDeadHidden (Γ.endLifetimes Alpha) X
          (fun k => Env.DropPd_m40w3 (Env.outFrames^[k] Ω') (Pd' k)) Pd_X ∧
          Env.PendingLandedInv_m41w3 Ω X Pd_X)
      (fun Tr X X' hs hX => by
        obtain ⟨hc₀, hf₀, hp₀, Pd_X, hq₀, hl₀⟩ := hX
        obtain ⟨-, hc₁, hf₁, -⟩ := hs.carry hc₀ hf₀
        obtain ⟨-, hp₁⟩ :=
          Env.WalkOpen.residue_TODO (.walkKillCarry hc₀ hf₀ hs hp₀ (Γ.endLifetimes Alpha))
        obtain ⟨Pd_Y, hq, hl⟩ := Env.ProgressOpen.residue_TODO
          (.walkStepQ_m41w3 hc₀ hf₀ hs hp₀ (Γ.endLifetimes Alpha) hl₀)
        exact ⟨hc₁, hf₁, hp₁, Pd_Y, hq₀.trans hq, hl⟩)
      ⟨hstart.1, hstart.2, hP3, _, fun _ _ _ hk => hk, hLI₀⟩
    have hQall := ((hQ'.steps.trans (Env.KillStepsCarryQ.endLifetimes_m40w3 hD hwff hnone
      hmetadata)).trans (Env.KillStepsCarryQ.dropDeadHidden_m40w3 Ω')).trans hW
    have hsteps : Env.KillStepsCarry D Δ L Φ Γ Ω (Γ.endLifetimes Alpha) Ω_w :=
      fun k F hF hk => (hQall k F hF (Env.CallerKillStepsQ.of_plain hk)).plain_of_released_m40w3
        fun q ℓ α₀ a τ_p_0 τ_p w hp hr => by
          rcases hrelW k q ℓ α₀ a τ_p_0 τ_p w hp hr with hn | ⟨P, S, α₁, hq, hslot⟩
          · exact hn
          · obtain ⟨p, Q⟩ := q
            simp only at hq
            subst hq
            exact Env.not_ifnh_of_noLandingTrigger_m40w3 hnl
              (BorrowCheck.LLBCA.Env.iterate_outFrames_getElem? k Ω_w p) hslot hr α₀
    exact ⟨hsteps,
      hQ'.reveal.trans hP.reveal, hQ'.frz.trans hP.frz,
      Env.KillStepsCarryV.trans hQ'.stepsV hP.stepsV, hQ'.outer.trans hP.outer⟩
  /- The depth-`1` outer forms at the exit pass's entry (w3's R-PDF-OUT): the entry's, carried by
     the `outer` field of the phase's carry for the family `Γ.frozen`, which tracks nothing
     against itself (P3 is vacuous there, `Env.TrackedUncrossable.of_untracked`). -/
  have hof : Env.OuterFormsF D Δ (Env.hctx (Γ.endLifetimes Alpha).thaw Ω_w) Γ.frozen 1 Ω_w :=
    (hcarryW (fun _ => Γ.frozen) (fun _ => Γ.frozen) (fun _ => subset_rfl) (fun _ => hf)
      (Env.TrackedUncrossable.of_untracked fun _ _ h => h)).outer 0 Γ.frozen subset_rfl
      hinv.outerFormsF_thaw
  have hvout := hvw Γ₀ hv'
  obtain ⟨Ω₁, hpins, hsim, hto₁, hout₁, hv₁, hkc₁, htu₁⟩ :=
    hX _ Ω_w hpend
      (hpreW (Env.EndableOrNoHard.endPinPremises hinv hend hchecked hmetadata hw' hhw' hto'
        hR1' hdying))
      hkw (Env.ExitEndable.of_endableEntryRoots hinv hend (hbc.trans hto')) hvout hof
      (Env.frz Γ Ω) fun _ ha _ =>
        Env.outerProt_exit (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked hmetadata hgroup hwa ha
  have hrun : Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' :=
    Reorg.single (.endLifetimes hgroup (hi.endableDying (hinv.phaseOuterFacts_entry hgroup)) rfl
      hsteps hnone hclosedf hmetadata)
  refine ⟨Ω₁, (hrun.trans hdrop).trans hpins, hsim, hto₁.trans (hbc.trans hto'), hv₁,
    (hframe.trans hmetaFrame).trans ?_, fun L hL hΦ hP3 => ?_⟩
  · refine FrameTransport.trans ?_ hout₁
    refine FrameTransport.trans ?_ hwft
    rw [dropDeadHidden_outFrames Ω']
    exact FrameTransport.dropDeadHidden Ω'.outFrames
  · have hP3w := Env.TrackedUncrossable.endPhase hinv hgroup hchecked hmetadata hL hP3
    exact ⟨(hcarryW L Φ hL hΦ hP3w).trans (hkc₁ L _ hL), htu₁ L Φ (hwkc L Φ hL hP3w).2⟩

end BorrowCheck.LLBCA.Call
