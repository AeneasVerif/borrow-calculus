module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealExitCarry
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

/-- The lift of the closing `jend` keeps what live lifetimes reach: it drops only the anchor
    pairs of dead lifetimes. -/
theorem Env.EndLifetimes.reach_eq {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') {F : Finset Lifetime} (hF : F ⊆ Γ.live) :
    Ω'.reach F = Ω.reach F := by
  have hlive : ∀ x ∈ Ω.hidden, x ∈ (Env.hctx Γ Ω).live :=
    fun x hx => Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
  have hstep : ∀ a b, Env.AnchorStep Ω' a b ↔ Env.AnchorStep Ω a b ∧ a ∈ (Env.hctx Γ Ω).live :=
    fun a b => by simp only [Env.anchorStep_iff, h.mem_anchors]
  have hlast : ∀ {a b}, Relation.TransGen (Env.AnchorStep Ω) a b → b ∈ Ω.hidden := by
    intro a b hab
    cases hab with
    | single hs => exact hs.2
    | tail _ hs => exact hs.2
  have hkey : ∀ {a b}, Relation.TransGen (Env.AnchorStep Ω) a b →
      a ∈ (Env.hctx Γ Ω).live → Relation.TransGen (Env.AnchorStep Ω') a b := by
    intro a b hab
    induction hab with
    | single hs => exact fun ha => .single ((hstep _ _).mpr ⟨hs, ha⟩)
    | tail hab' hs ih => exact fun ha => .tail (ih ha) ((hstep _ _).mpr ⟨hs, hlive _ (hlast hab')⟩)
  ext η
  simp only [Env.mem_reach, Env.Reaches]
  constructor
  · rintro ⟨ζ, hζ, hr⟩
    refine ⟨ζ, hζ, ?_⟩
    induction hr with
    | single hs => exact .single ((hstep _ _).mp hs).1
    | tail _ hs ih => exact .tail ih ((hstep _ _).mp hs).1
  · rintro ⟨ζ, hζ, hr⟩
    exact ⟨ζ, hζ, hkey hr (Finset.mem_union_left _ (hF hζ))⟩

/-- The lift of the closing `jend` keeps `Γ'^Ω` for every context `Γ'` with the live lifetimes of
    the ending one (the proof of `Env.EndLifetimes.hctx_eq`, for the thawed carry context). -/
theorem Env.EndLifetimes.hctx_eq_of_live {D : BC.DeclCtx} {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') (hl : Γ'.live = Γ.live) :
    Env.hctx Γ' Ω' = Env.hctx Γ' Ω := by
  have hh := h.mem_hidden
  have hreach : Ω'.reach Γ'.frozen = Ω.reach Γ'.frozen :=
    Env.EndLifetimes.reach_eq h fun _ hζ => hl ▸ Γ'.frozenLive hζ
  apply BC.LftCtx.ext
  · change Γ'.live ∪ Ω'.hidden.toFinset = Γ'.live ∪ Ω.hidden.toFinset
    congr 1
    ext x
    simp only [List.mem_toFinset, hh]
  · change Γ'.frozen ∪ Ω'.reach Γ'.frozen = Γ'.frozen ∪ Ω.reach Γ'.frozen
    rw [hreach]
  · change Γ'.constraints ∪ Env.hctxAnchors Γ' Ω' = Γ'.constraints ∪ Env.hctxAnchors Γ' Ω
    congr 1
    ext c
    simp only [Env.mem_hctxAnchors, h.mem_anchors, hh, Env.hctx_live, Finset.mem_union,
      List.mem_toFinset, hl]
    tauto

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
          cases vis <;> cases a'
          · exact absurd rfl (hx ℓ' w)
          all_goals simp [Value.dropDeadHidden] at hu
      | bot v => cases v <;> simp [Value.dropDeadHidden] at hu
      | deadMutBorrow _ _ _ _ _ o =>
          cases o with
          | none => simp [Value.dropDeadHidden] at hu
          | some _ => simp [Value.dropDeadHidden] at hu
      | deadShrBorrow _ _ _ o =>
          cases o with
          | none => simp [Value.dropDeadHidden] at hu
          | some _ => simp [Value.dropDeadHidden] at hu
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
  refine ⟨fun k F _ hk => ?_, fun k F _ hk => ?_, ?_, .ofReal fun k _ _ _ _ hk => ?_⟩
  rotate_right 2
  · refine Env.FrzCarry.of_bindings (Env.frames_dropDeadHidden Ω).symm (fun i => ?_)
      (fun p hp => by rwa [Env.anchors, Env.folds_dropDeadHidden])
    rw [Env.bindings_dropDeadHidden, List.getElem?_map]
    cases Ω.bindings[i]? with
    | none => exact .none
    | some p => exact .some ⟨rfl, (Value.initLfts_dropDeadHidden p.2).le⟩
  all_goals (simp only [Env.hctx_dropDeadHidden]; rw [iterate_outFrames_dropDeadHidden])
  · exact hk.dropDeadHidden
  · exact Env.KillStepsOutside.toCaller (Env.KillStepsOutside.dropDeadHidden hk.toOutside)
  · exact hk.dropDeadHidden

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
  refine ⟨fun k F _ hk => ?_, fun k F _ hk => ?_, fun k F hF hk x v' hm => ?_,
    .ofReal fun k _ _ _ _ hk => ?_⟩
  rotate_right 2
  · obtain ⟨-, hb⟩ := Env.EndRel.iterate_outFrames hrel (k + 1)
    obtain ⟨i, hi', hi⟩ := List.getElem_of_mem hm
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hb
    have hi₀ : i < (Env.outFrames^[k + 1] Ω).bindings.length := hlen ▸ hi'
    obtain ⟨hx, hv⟩ := hget i hi₀ hi'
    simp only [List.get_eq_getElem, hi] at hx hv
    rw [Env.EndLifetimes.reach_eq hend (hF.trans (hL k)), hv.initLfts_eq]
    exact hk x _ (by rw [← hx]; exact List.getElem_mem hi₀)
  all_goals simp only [Env.EndLifetimes.hctx_eq_of_live (Γ' := Ξ.thaw) hend rfl]
  · refine hk.endRel hD (Env.EndRel.iterate_outFrames hrel k)
      (fun _ hd => (Env.hctx_le_thaw Ξ Ω).lftDead hd) ?_
    intro π_b ℓ α₀ α τ_p_0 τ_p w hr
    obtain ⟨π', hr'⟩ := EnvRead.of_iterate_outFrames k hr
    have hn := Env.noLifetimeFor_read hnone hr'
    simp only [Value.noLifetimeFor] at hn
    have hv := Env.wellFormed_read_at hwf hr'
    exact ⟨hn.2.2, (hv.2.2.2.1.weak hD).toBCWF, hv.2.2.2.2⟩
  swap
  · exact hk.endRel hD (Env.EndRel.iterate_outFrames hrel k)
      (fun p hp => hwf p (Env.mem_bindings_of_mem_iterate_outFrames _ hp))
      (fun p hp => Value.noLifetimeFor.hctx_iff_hctx.mp
        (hnone p (Env.mem_bindings_of_mem_iterate_outFrames _ hp)))
      (Env.hctx_thaw_le Ξ Ω) (Env.hctx_le_thaw Ξ Ω)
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

/-- **Explicit hypothesis: the End-exit pins carry the caller kill steps** (design v17,
    Revision 18: TRUE; to be discharged by w3's `Env.KillCarry.endPinsExit`). Policy P's pins at
    the End exit (`end_pins_framed`, i.e. `end_pins_exit`) with, in addition, `Env.KillCarry` of
    the caller frames across them, for every tracked family `L` bounded by `F`. Under the stage-7
    alias it is `Env.EndPinsExitCarry.of_alias`, its only remaining alias consumer. -/
def Env.EndPinsExitCarry (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (F : Finset Lifetime)
    (Γ : BC.LftCtx) : Prop :=
  ∀ Ω : Env, Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
    (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
    ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
      FrameTransport Ω.outFrames Ω₁.outFrames ∧
      (∀ b ∈ Ω₁.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      ∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ F) → Env.KillCarry D Δ L Φ Γ Ω Γ Ω₁

/-- `Env.EndPinsExitCarry` under the stage-7 alias (`end_pins_aux`, outer frames kept). -/
theorem Env.EndPinsExitCarry.of_alias {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {F : Finset Lifetime} {Γ : BC.LftCtx} : Env.EndPinsExitCarry D Δ Γ₀ F Γ := by
  intro Ω hpend hpre hvars
  obtain ⟨Ω₁, hr, hs, hto, hout, hhid, hanc, hvar⟩ := end_pins_aux _ Ω rfl hpend hpre
  exact ⟨Ω₁, hr, hs, hto, FrameTransport.of_outFrames_eq hout,
    binding_var_frozen_iff.mpr fun hx => binding_var_frozen_iff.mp hvars (hvar hx),
    fun _ _ _ => Env.KillCarry.of_outFrames_eq hout (fun a ha => by rwa [hhid] at ha)
      fun p hp => hanc.mem_iff.mpr hp⟩

/-- Actual lifetime-ending realization with caller-image preservation. The BC view and the
initial lifetimes of every named caller binding are kept by the runtime cleanup, by the metadata
ending (chosen to keep them, `select_metadata_named_outer`) and by the functional dead-hidden
cleanup. The caller kill-steps are carried outside the per-depth frozen sets `Φ` of the run
(above the base frozen set). The pin premises need R1′ when a root is not endable (`hR1'`,
`Env.VisibleHiddenProtIfHard`, `reports/bc3-audit-r1.md` §2.4). -/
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
    (hX : Env.EndPinsExitCarry D Δ Γ₀ Γ.frozen (Γ.endLifetimes Alpha))
    (hR1' : Env.VisibleHiddenProtIfHard D Δ (Γ.kill Alpha) Ω) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → (∀ k, Γ₀.frozen ⊆ Φ k)
          → Env.KillCarry D Δ L Φ Γ Ω (Γ.endLifetimes Alpha) Ω' := by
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
  /- `Env.postPhaseWrap` carries `KillCarry` only for the arrival-restricted `L` (depth `k`:
     `Env.OuterBelowBot` on `outFrames^[k] Ω'.dropDeadHidden`), while this lemma's conclusion
     tracks every `L ⊆ Γ.frozen` outside the per-depth frozen sets `Φ`. What is claimed instead is
     that *some* walk carries the unrestricted implication carry. With `Φ k` the lifetimes present
     when the frames read at depth `k` became outer (design v17 R21.1, built by `ExecutionStep`),
     the tracked borrows of the outer frames are the arrivals: crate A's caller-born `E` of
     `bc3-assess-g17.md` is untracked, and crate B's wrap is in the current frame. -/
  obtain ⟨Ω_w, hdrop, hpend, hbc, hvw, hpreW, hwft, hwkc⟩ :
      ∃ Ω_w, Reorg D Δ (Γ.endLifetimes Alpha) Ω' (Γ.endLifetimes Alpha) Ω_w ∧
        Env.SimInvariantPending D Δ (Γ.endLifetimes Alpha) Ω_w ∧ Ω_w.toBC = Ω'.toBC ∧
        (∀ Γ₀ : BC.LftCtx, (∀ b ∈ Ω'.bindings, ∀ {P name w},
            Read b.2 P (.var name w) → w.Frozen Γ₀) →
          ∀ b ∈ Ω_w.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
        (Env.EndPinPremises D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden →
          Env.EndPinPremises D Δ (Γ.endLifetimes Alpha) Ω_w) ∧
        FrameTransport Ω'.dropDeadHidden.outFrames Ω_w.outFrames ∧
        ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → (∀ k, Γ₀.frozen ⊆ Φ k) →
          Env.KillCarry D Δ L Φ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden
            (Γ.endLifetimes Alpha) Ω_w := by
    /- TODO(selfref): PARKED — FALSE as a Lean proposition (free `Φ`; crate C361), believed
       TRUE for the simulation's `Φ`; known false-statement debt, to be replaced by a vetted
       restatement (design v17 R18.5′–R24; `reports/bc3-swap-l7l8-aliases.md` Rounds 64–69).
       U-21 (non-RL routes; proof-side plan in bc3-assess-u21.md §5 item 2:
       fold_hidden_not_visible, outermost-⊥ wrap, NORM+PIN before wrap). Claim: the post-phase
       wrap walk of `Env.postPhaseWrap` can be chosen so that, besides its proved conclusions used
       here, it carries `KillCarry L Φ` from `Ω'.dropDeadHidden` for every `L ⊆ Γ.frozen`. With
       `Φ` the per-depth sets built by `ExecutionStep` (design v17 R21.1), crate C361's `E` is
       untracked. Caveat: `Φ` is a parameter here, constrained only by `Γ₀.frozen ⊆ Φ k`; at
       `Φ = fun _ => Γ₀.frozen` the statement is C361's counterexample, so it is believed TRUE
       only for the simulation's `Φ` (`reports/bc3-swap-l7l8-aliases.md` Round 66). -/
    sorry
  have hvout := hvw Γ₀ hv'
  obtain ⟨Ω₁, hpins, hsim, hto₁, hout₁, hv₁, hkc₁⟩ :=
    hX Ω_w hpend
      (hpreW (hendable.endPinPremises hinv hgroup hend hchecked hif hmetadata hw' hhw' hto'
        hR1'))
      hvout
  have hrun : Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' :=
    Reorg.single (.endLifetimes hgroup (hi.endableDying (hinv.phaseOuterFacts_entry hgroup)) rfl
      hsteps hnone hclosedf hmetadata)
  refine ⟨Ω₁, (hrun.trans hdrop).trans hpins, hsim, hto₁.trans (hbc.trans hto'), hv₁,
    (hframe.trans hmetaFrame).trans ?_, fun L hL hΦ => ?_⟩
  · refine FrameTransport.trans ?_ hout₁
    refine FrameTransport.trans ?_ hwft
    rw [dropDeadHidden_outFrames Ω']
    exact FrameTransport.dropDeadHidden Ω'.outFrames
  · have hwff : ∀ p ∈ Ω_f.bindings,
        p.2.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω_f) ∅ true :=
      hif.wellFormed.bindingsWf
    have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenWf.not_live
    have hctx : Env.KillCarry D Δ L Φ Γ Ω (Γ.kill Alpha) Ω :=
      Env.KillCarry.of_ctxLe (BC.Ctx.Le.killSet_self Γ Alpha) hX
        fun x hx hl => by
          cases (BC.Ctx.Le.killSet_self Γ Alpha).2 x (hX x hx) with
          | dead hdeq hn => cases hdeq; exact hn hl
          | emptyDead hdeq => cases hdeq
    exact ((hctx.trans (hkf hΦ L)).trans
      (Env.KillCarry.endLifetimes hD hwff hnone hmetadata fun k _ ha =>
        hgroup.frozen_live (hL k ha))).trans
      ((Env.KillCarry.dropDeadHidden Ω').trans
        ((hwkc L hL hΦ).trans (hkc₁ L _ hL)))

end BorrowCheck.LLBCA.Call
