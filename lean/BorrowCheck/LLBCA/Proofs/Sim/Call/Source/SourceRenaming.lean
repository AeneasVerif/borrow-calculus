module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.ReorgFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableRename
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXRename
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CarryR262Subst
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeKit315
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarryKit342
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SynSubst372
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step


@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private bindings_toBC_wellFormed bindings_toBC_closed bindings_toBC_allValid
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

/-- P7 inside a call. The hidden lifetimes of `Ω` are moved away from a finite set `X` of
    lifetimes absent from the saved caller environment, keeping `sim_inv`, the BC view, the
    provenance of opaque payloads and the caller frames (`FrameTransport`). As
    `reorganization_renameHiddenAway_sim`: Reorg-SubstLifetimes exchanges the hidden lifetimes
    of `X` with fresh ones, then Reorg-Subtype restores the layout annotations of the current
    frame. The exchange fixes the saved caller (neither side of it occurs there), hence the
    named caller views (`rename_caller_frameTransportOn`). -/
theorem reorganization_renameHiddenAway_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} (X : Finset Lifetime)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hf : Γ₀.frozen ⊆ Γ.frozen) :
    ∃ Ω₂, Reorg D Δ Γ Ω Γ Ω₂ ∧ Env.SimInvariant D Δ Γ [] Ω₂ ∧ Ω₂.toBC = Ω.toBC ∧
      (∀ b ∈ Ω₂.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransportOn Γ.frozen Ω.outFrames Ω₂.outFrames ∧ (∀ x ∈ X, x ∉ Ω₂.hidden) ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → Env.KillCarry D Δ L Φ Γ Ω Γ Ω₂) ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) →
        Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω₂) ∧
      Env.NCarryR_m262B D Γ.frozen Ω Ω₂ ∧ Env.RCarryB_m342 D Δ Γ.frozen Γ Ω Γ Ω₂ ∧
      Env.SynCarry_m372B Γ.frozen Ω Ω₂ ∧
      (∀ Γ_bc : BC.LftCtx, (∀ a ∈ Γ_bc.lifetimes, a ∈ Γ.lifetimes) →
        Env.UpIsolated Γ_bc Γ Ω → Env.UpIsolated Γ_bc Γ Ω₂) := by
  classical
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hhw : Env.HiddenWf Γ Ω := hcons ▸ hinv.hiddenWf
  have hw : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hw.declsWf
  let H : List Lifetime := Ω.hidden.filter (· ∈ X)
  let V : Finset Lifetime := (Ω.toBC.bindings.flatMap fun p => p.2.lifetimes.toList).toFinset
  obtain ⟨H', hlen, hnd', hfresh⟩ := BorrowCheck.BC.Lifetime.exists_fresh_list
    (X ∪ Γ.lifetimes ∪ Ω.hidden.toFinset ∪ V) H.length
  let ρ := BC.Lifetime.swapList H H'
  have hnd : H.Nodup := hhw.1.filter _
  have hHhid : ∀ h ∈ H, h ∈ Ω.hidden := fun h hh => (List.mem_filter.mp hh).1
  have hdisj : ∀ h ∈ H, h ∉ H' := fun h hh hh' =>
    hfresh h hh' (by simp [hHhid h hh])
  have hfix : ∀ a, a ∉ Ω.hidden → a ∉ H' → ρ a = a := fun a ha ha' =>
    BC.Lifetime.swapList_fix (fun hh => ha (hHhid a hh)) ha'
  have hΓfix : ∀ a ∈ Γ.lifetimes, ρ a = a := by
    intro a ha
    refine hfix a (fun hh => ?_) (fun hh => hfresh a hh (by simp [ha]))
    have hmem : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, ha⟩
    rw [hhw.2.1] at hmem
    exact Finset.notMem_empty a hmem
  have hfrozen : ∀ a ∈ Γ.frozen, ρ a = a := fun a ha =>
    hΓfix a (by simp [BC.LftCtx.lifetimes, ha])
  have hΓ : BC.LftCtx.substLifetimes ρ Γ = Γ := BC.LftCtx.substLifetimes_eq_self ρ hΓfix
  have hinv₁ := hinv.substLifetimes_of_injective ρ ρ.injective hfrozen Env.exposedSubstBack_m258B
    (hp3f := fun _ => Env.SimInvariant.outerSubstLoans_m98I ρ (.of_injective ρ.injective) hinv
      (.of_injective ρ.injective _))
    (hplf := fun _ => Env.SimInvariant.outerSubstPromise_m98I ρ (.of_injective ρ.injective) hinv
      (.of_injective ρ.injective _))
    (hnff := fun _ => Env.SimInvariant.outerNFSynSubst_m354A ρ (.of_injective ρ.injective) hinv)
    (hmbf := fun _ => Env.SimInvariant.outerMbSynSubst_m367B ρ (.of_injective ρ.injective) hinv)
  rw [hΓ] at hinv₁
  have hnamed : ∀ p ∈ Ω.toBC.bindings, ∀ a ∈ p.2.lifetimes, ρ a = a := by
    intro p hp a ha
    refine hfix a ?_ (fun hh => hfresh a hh (by
      simp only [Finset.mem_union]
      exact Or.inr (List.mem_toFinset.mpr
        (List.mem_flatMap.mpr ⟨p, hp, by simpa using ha⟩))))
    obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hp
    cases b with
    | anon => simp at he
    | named x =>
        simp only [Option.some.injEq] at he
        subst p
        exact hhw.not_mem_named (Env.mem_bindings_of_mem_curFrame hm) a ha
  have hsub : BC.Env.Subtype D Δ.toBC Γ (Ω.substLifetimes ρ).toBC Ω.toBC := by
    rw [Env.toBC_substLifetimes, BC.Env.Subtype.iff_forall₂]
    unfold BC.Env.substLifetimes
    refine List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun p hp => ⟨rfl, ?_⟩)
    have hwf := bindings_toBC_wellFormed hw p hp
    have hcl := bindings_toBC_closed hw p hp
    have hle := BC.Ty.layoutEquivalent_mapOptLifetimes hD (k := Option.map ρ) rfl p.2 hwf
      hcl (fun x hx => by simp [hnamed p hp x hx])
    rw [← BC.Ty.substLifetimes_eq_mapOpt] at hle
    exact (hle.subtypeRecCS hD .regular Δ.toBC Γ ∅ hcl
      (BC.Ty.ClosedIn.substLifetimes ρ _ hcl) hwf
      (BC.Ty.WellFormedL.substLifetimes ρ hwf)).2
  have hup₁ : ∀ c ∈ (Ω.substLifetimes ρ).upConstraints, ∀ β,
      BC.LftLe Γ (some c.longer) (some β) → ∀ x τ, (x, τ) ∈ Ω.toBC.bindings → β ∉ τ.lifetimes := by
    intro c hc β hle x τ hmem
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    have hup₀ : Env.UpWf Γ Ω := hcons ▸ hinv.upWf
    have hlg : ρ c₀.longer = c₀.longer :=
      hΓfix c₀.longer (BC.LftCtx.live_sub_lifetimes Γ c₀.longer (hup₀.1 c₀ hc₀).2)
    change BC.LftLe Γ (some (ρ c₀.longer)) (some β) at hle
    rw [hlg] at hle
    obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hmem
    cases b with
    | anon => simp at he
    | named y =>
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact hup₀.2.1 c₀ hc₀ β hle y v (Env.mem_bindings_of_mem_curFrame hm)
  obtain ⟨out, hr, hs, hi₂, hb₂⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hinv₁ hsub (bindings_toBC_allValid hw hhw) hD hup₁
  have hhw₁ : Env.HiddenWf Γ (Ω.substLifetimes ρ) := by
    simpa [Env.consAnonList] using hinv₁.hiddenWf
  have hsubH := (hr.hiddenWf_selfref hhw₁).1
  have hout : ((Ω.substLifetimes ρ).withCurFrame out).outFrames =
      (Ω.substLifetimes ρ).outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1) ∅)
      (Env.afterCurFrame_withCurFrame _ out)
  have hup_ret : ∀ c ∈ (Ω.substLifetimes ρ).upConstraints,
      c.shorter ∈ (Ω.substLifetimes ρ).hidden → c.longer ∈ Γ.live →
      c.longer ∉ (Ω.substLifetimes ρ).hidden →
      BC.LftLe (Env.hctx Γ.thaw ((Ω.substLifetimes ρ).withCurFrame out))
        (some c.shorter) (some c.longer) := by
    have hup₂ : Env.UpWf Γ ((Ω.substLifetimes ρ).withCurFrame out) := by
      simpa only [Env.consAnonList_nil] using hi₂.upWf
    intro c hc _ hcl hcnh
    exact Env.lftLe_hctx_of_mem_up hc
      (List.mem_toFinset.mp (hup₂.1 c hc).1) hcl (fun hm => hcnh (hsubH _ hm))
  /- round m342B: the reach-tracked carry — the injective renaming fixing the frozen lifetimes
     (`Env.RCarryB_m342.substInj_m342`), then the retargeting of the current frame -/
  have hRB : Env.RCarryB_m342 D Δ Γ.frozen Γ Ω Γ ((Ω.substLifetimes ρ).withCurFrame out) := by
    have hR₁ := Env.RCarryB_m342.substInj_m342 (D := D) (Δ := Δ) (Ξ := Γ) (Ω := Ω) ρ ρ.injective
      hfrozen
    rw [hΓ] at hR₁
    exact hR₁.trans_m342 (Env.NCarryR_m262B.substLifetimes_fix_m262B ρ.injective hfrozen)
      (.ofF_m342 fun _ => Env.RCarryF_m297A.of_outFrames hout
        (fun q hq => by rwa [RetargetedBindings.anchors_eq hr] at hq) hsubH
        (Env.hctx_le_of_anchors hsubH (fun q hq => by rwa [RetargetedBindings.anchors_eq hr]) hup_ret))
  refine ⟨(Ω.substLifetimes ρ).withCurFrame out,
    (Reorg.single (DirectReorg.substLifetimes ρ.injective hfrozen hΓ rfl)).trans
      (Reorg.single (DirectReorg.subtype rfl hs hi₂.core.wellFormedAndLive.allLive
        (Env.VariantsValid.of_hidden hi₂.core.wellFormedAndLive.allLive hi₂.hiddenWf.2.2.1))),
    hi₂, hb₂, envSubtype_preserves_var_frozen hs
      (rename_env_var_frozen (fun a ha => hfrozen a (hf ha)) hvars), ?_, ?_, ?_, ?_,
    /- round m262B: an injective renaming fixing the frozen lifetimes, then a retargeting of the
       current frame keeping the anchor pairs -/
    (Env.NCarryR_m262B.substLifetimes_fix_m262B ρ.injective hfrozen).trans
      (Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout)
        fun p => by rw [RetargetedBindings.anchors_eq hr]), hRB,
    /- round m372B: the renaming fixing the frozen lifetimes, then the current frame's
       retargeting (anchor pairs kept) -/
    (Env.SynCarry_m372B.substLifetimes_m372B ρ hfrozen).trans
      (Env.SynCarry_m372B.of_outFramesAnc_m372B hout fun q hq => by
        rwa [RetargetedBindings.anchors_eq hr]), ?_⟩
  · rw [hout]
    exact rename_caller_frameTransportOn hinv ρ.injective hfrozen
  · intro x hx hxH
    have hx₁ := hsubH x hxH
    rw [Env.hidden_substLifetimes] at hx₁
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx₁
    by_cases hH : h ∈ H
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hH
      have hρ : ρ H[i] = H'[i]'(hlen ▸ hi) :=
        BC.Lifetime.swapList_getElem hnd hnd' hdisj hlen.symm i hi
      rw [hρ] at hx
      exact hfresh _ (List.getElem_mem _) (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hx)))
    · have hh' : h ∉ H' := fun hh' => hfresh h hh' (by simp [hh])
      rw [show ρ h = h from BC.Lifetime.swapList_fix hH hh'] at hx
      exact hH (List.mem_filter.mpr ⟨hh, by simpa using hx⟩)
  · /- the renaming is injective and fixes the frozen lifetimes; the retargeting is in the
       current frame and adds no hidden lifetime -/
    intro L Φ hL
    have hk := Env.KillCarry.substLifetimes (D := D) (Δ := Δ) (Φ := Φ) (Ξ := Γ) (Ω := Ω) ρ ρ.injective
      fun k a ha => hfrozen a (hL k ha)
    rw [hΓ] at hk
    exact hk.trans (Env.KillCarry.of_outFrames_eq hout hsubH (fun q hq => by
      rwa [RetargetedBindings.anchors_eq hr]) hup_ret)
  · /- P3 (round 19): an injective renaming fixing the frozen lifetimes, then a retargeting of
       the current frame -/
    intro L Φ hL hP3
    exact (hP3.substLifetimes_fix_m262B (σ := ρ) ρ.injective fun k a ha => hfrozen a (hL k ha)).of_outFrames_eq
      hout
  · intro Γ_bc hsubΓ hiso
    have hΓ_bc : Γ_bc.substLifetimes ρ = Γ_bc :=
      BC.LftCtx.substLifetimes_eq_self ρ fun a ha => hΓfix a (hsubΓ a ha)
    have hiso₁ := hiso.substLifetimes_inj ρ.injective
    rw [hΓ_bc, hΓ] at hiso₁
    exact hiso₁.envSubtype hs

/-- Framed elimination-away renaming: move all eliminated lifetimes (`Γ_rt.live \ Γ_bc.live`)
    and hidden lifetimes (`Ω.hidden`) colliding with a finite set `X` (disjoint from
    `Γ_bc.live ∪ Γ_rt.frozen`) to fresh names, keeping `Γ_bc`, `Ω.toBC`, `ConservativeExt`,
    `Γ_rt.frozen`, `FrozenElimPreserved`, `Env.UpIsolated`, and all caller-frame transports
    and carries. -/
theorem reorganization_renameElimAway_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ_bc Γ_rt : BC.LftCtx} {Ω : Env} (X : Finset Lifetime)
    (hX : ∀ x ∈ X, x ∉ Γ_bc.live ∧ x ∉ Γ_rt.frozen)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_rt)
    (hiso : Env.UpIsolated Γ_bc Γ_rt Ω)
    (hvalid_bc : BC.Env.ValidLifetimes Γ_bc Ω.toBC)
    (hinv : Env.SimInvariant D Δ Γ_rt [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hf : Γ₀.frozen ⊆ Γ_rt.frozen) :
    ∃ Γ'_rt Ω₂,
      Reorg D Δ Γ_rt Ω Γ'_rt Ω₂ ∧
      Env.SimInvariant D Δ Γ'_rt [] Ω₂ ∧
      Ω₂.toBC = Ω.toBC ∧
      BC.LftCtx.ConservativeExt Γ_bc Γ'_rt ∧
      Γ'_rt.frozen = Γ_rt.frozen ∧
      BC.LftCtx.FrozenElimPreserved Γ_bc Γ_rt Γ_bc Γ'_rt ∧
      Env.UpIsolated Γ_bc Γ'_rt Ω₂ ∧
      (∀ b ∈ Ω₂.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransportOn Γ_rt.frozen Ω.outFrames Ω₂.outFrames ∧
      (∀ x ∈ X, x ∉ Γ'_rt.lifetimes) ∧
      (∀ x ∈ X, x ∉ Ω₂.hidden) ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ_rt.frozen) →
        Env.KillCarry D Δ L Φ Γ_rt Ω Γ'_rt Ω₂) ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ_rt.frozen) →
        Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω₂) ∧
      Env.NCarryR_m262B D Γ_rt.frozen Ω Ω₂ ∧
      Env.RCarryB_m342 D Δ Γ_rt.frozen Γ_rt Ω Γ'_rt Ω₂ ∧
      Env.SynCarry_m372B Γ_rt.frozen Ω Ω₂ := by
  classical
  have hcons0 : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hw : Env.WellFormedAndLive D Δ Γ_rt Ω := hcons0 ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hw.declsWf
  let H : List Lifetime := (X ∩ (Γ_rt.live ∪ Ω.hidden.toFinset)).toList
  obtain ⟨H', hlen, hnd', hfresh⟩ := BorrowCheck.BC.Lifetime.exists_fresh_list
    (X ∪ Γ_rt.lifetimes ∪ Ω.hidden.toFinset ∪ Γ_bc.lifetimes) H.length
  let ρ := BC.Lifetime.swapList H H'
  have hnd : H.Nodup := Finset.nodup_toList _
  have hHX : ∀ h ∈ H, h ∈ X := fun h hh => (Finset.mem_inter.mp (Finset.mem_toList.mp hh)).1
  have hdisj : ∀ h ∈ H, h ∉ H' := fun h hh hh' =>
    hfresh h hh' (by simp [hHX h hh])
  have hfix : ∀ a, a ∉ H → a ∉ H' → ρ a = a := fun a ha ha' =>
    BC.Lifetime.swapList_fix ha ha'
  have hΓ_bc_fix : ∀ a ∈ Γ_bc.lifetimes, ρ a = a := by
    intro a ha
    have hal : a ∈ Γ_bc.live := (BC.LftCtx.mem_lifetimes_iff_live Γ_bc).mp ha
    exact hfix a (fun hh => (hX a (hHX a hh)).1 hal) (fun hh => hfresh a hh (by simp [ha]))
  have hΓ_bc_eq : Γ_bc.substLifetimes ρ = Γ_bc :=
    BC.LftCtx.substLifetimes_eq_self ρ hΓ_bc_fix
  have hfrozen_rt : ∀ a ∈ Γ_rt.frozen, ρ a = a := fun a ha =>
    hfix a (fun hh => (hX a (hHX a hh)).2 ha)
      (fun hh => hfresh a hh (by simp [BC.LftCtx.live_sub_lifetimes Γ_rt a (Γ_rt.frozenLive ha)]))
  let Γ'_rt := Γ_rt.substLifetimes ρ
  have hcons₁ : BC.LftCtx.ConservativeExt Γ_bc Γ'_rt := by
    rw [← hΓ_bc_eq]
    exact hcons.substLifetimes_inj ρ.injective
  have hfrz₁ : Γ'_rt.frozen = Γ_rt.frozen := by
    change Γ_rt.frozen.image ρ = Γ_rt.frozen
    rw [Finset.image_congr (fun a ha => hfrozen_rt a ha), Finset.image_id']
  have hfep₁ : BC.LftCtx.FrozenElimPreserved Γ_bc Γ_rt Γ_bc Γ'_rt := by
    have h := BC.LftCtx.ConservativeExt.frozenElimPreserved_substLifetimes_inj (Γ_bc := Γ_bc)
      (Γ_l := Γ_rt) ρ.injective
      (fun a ha => hΓ_bc_fix a (BC.LftCtx.live_sub_lifetimes Γ_bc a (Γ_bc.frozenLive ha)))
      hfrozen_rt
    rwa [hΓ_bc_eq] at h
  have hiso₁ : Env.UpIsolated Γ_bc Γ'_rt (Ω.substLifetimes ρ) := by
    rw [← hΓ_bc_eq]
    exact hiso.substLifetimes_inj ρ.injective
  have hinv₁ : Env.SimInvariant D Δ Γ'_rt [] (Ω.substLifetimes ρ) :=
    hinv.substLifetimes_of_injective ρ ρ.injective hfrozen_rt Env.exposedSubstBack_m258B
      (hp3f := fun _ => Env.SimInvariant.outerSubstLoans_m98I ρ (.of_injective ρ.injective) hinv
        (.of_injective ρ.injective _))
      (hplf := fun _ => Env.SimInvariant.outerSubstPromise_m98I ρ (.of_injective ρ.injective) hinv
        (.of_injective ρ.injective _))
      (hnff := fun _ => Env.SimInvariant.outerNFSynSubst_m354A ρ (.of_injective ρ.injective) hinv)
      (hmbf := fun _ => Env.SimInvariant.outerMbSynSubst_m367B ρ (.of_injective ρ.injective) hinv)
  have hnamed : ∀ p ∈ Ω.toBC.bindings, ∀ a ∈ p.2.lifetimes, ρ a = a := fun p hp a ha =>
    hΓ_bc_fix a (BC.LftCtx.live_sub_lifetimes Γ_bc a
      (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalid_bc p.1 p.2 hp) a ha))
  have hsub : BC.Env.Subtype D Δ.toBC Γ'_rt (Ω.substLifetimes ρ).toBC Ω.toBC := by
    rw [Env.toBC_substLifetimes, BC.Env.Subtype.iff_forall₂]
    unfold BC.Env.substLifetimes
    refine List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun p hp => ⟨rfl, ?_⟩)
    have hwf := bindings_toBC_wellFormed hw p hp
    have hcl := bindings_toBC_closed hw p hp
    have hle := BC.Ty.layoutEquivalent_mapOptLifetimes hD (k := Option.map ρ) rfl p.2 hwf
      hcl (fun x hx => by simp [hnamed p hp x hx])
    rw [← BC.Ty.substLifetimes_eq_mapOpt] at hle
    exact (hle.subtypeRecCS hD .regular Δ.toBC Γ'_rt ∅ hcl
      (BC.Ty.ClosedIn.substLifetimes ρ _ hcl) hwf
      (BC.Ty.WellFormedL.substLifetimes ρ hwf)).2
  obtain ⟨out, hr, hs, hi₂, hb₂⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hinv₁ hsub (hcons₁.validLifetimes_env hvalid_bc) hD
      (hiso₁.hup_r' hvalid_bc)
  have hhw₁ : Env.HiddenWf Γ'_rt (Ω.substLifetimes ρ) := by
    simpa [Env.consAnonList] using hinv₁.hiddenWf
  have hsubH := (hr.hiddenWf_selfref hhw₁).1
  let Ω₂ := (Ω.substLifetimes ρ).withCurFrame out
  have hout : Ω₂.outFrames = (Ω.substLifetimes ρ).outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1) ∅)
      (Env.afterCurFrame_withCurFrame _ out)
  have hup_ret : ∀ c ∈ (Ω.substLifetimes ρ).upConstraints,
      c.shorter ∈ (Ω.substLifetimes ρ).hidden → c.longer ∈ Γ'_rt.live →
      c.longer ∉ (Ω.substLifetimes ρ).hidden →
      BC.LftLe (Env.hctx Γ'_rt.thaw Ω₂) (some c.shorter) (some c.longer) := by
    have hup₂ : Env.UpWf Γ'_rt Ω₂ := by
      simpa only [Env.consAnonList_nil] using hi₂.upWf
    intro c hc _ hcl hcnh
    exact Env.lftLe_hctx_of_mem_up hc
      (List.mem_toFinset.mp (hup₂.1 c hc).1) hcl (fun hm => hcnh (hsubH _ hm))
  have hnot_map : ∀ y, (y ∈ Γ_rt.live ∨ y ∈ Ω.hidden) → ρ y ∉ X := by
    intro y hy hρy
    by_cases hH : y ∈ H
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hH
      have hρ : ρ H[i] = H'[i]'(hlen ▸ hi) :=
        BC.Lifetime.swapList_getElem hnd hnd' hdisj hlen.symm i hi
      rw [hρ] at hρy
      exact hfresh _ (List.getElem_mem _)
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hρy)))
    · have hy' : y ∉ H' := fun hh' => hfresh y hh' (by
        rcases hy with hl | hh
        · simp [BC.LftCtx.live_sub_lifetimes Γ_rt y hl]
        · simp [hh])
      rw [hfix y hH hy'] at hρy
      refine hH (Finset.mem_toList.mpr (Finset.mem_inter.mpr ⟨hρy, ?_⟩))
      rcases hy with hl | hh
      · exact Finset.mem_union_left _ hl
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hh)
  have hRB : Env.RCarryB_m342 D Δ Γ_rt.frozen Γ_rt Ω Γ'_rt Ω₂ := by
    have hR₁ := Env.RCarryB_m342.substInj_m342 (D := D) (Δ := Δ) (Ξ := Γ_rt) (Ω := Ω) ρ ρ.injective
      hfrozen_rt
    exact hR₁.trans_m342 (Env.NCarryR_m262B.substLifetimes_fix_m262B ρ.injective hfrozen_rt)
      (.ofF_m342 fun _ => Env.RCarryF_m297A.of_outFrames hout
        (fun q hq => by rwa [RetargetedBindings.anchors_eq hr] at hq) hsubH
        (Env.hctx_le_of_anchors hsubH (fun q hq => by rwa [RetargetedBindings.anchors_eq hr]) hup_ret))
  refine ⟨Γ'_rt, Ω₂,
    (Reorg.single (DirectReorg.substLifetimes ρ.injective hfrozen_rt rfl rfl)).trans
      (Reorg.single (DirectReorg.subtype rfl hs hi₂.core.wellFormedAndLive.allLive
        (Env.VariantsValid.of_hidden hi₂.core.wellFormedAndLive.allLive hi₂.hiddenWf.2.2.1))),
    hi₂, hb₂, hcons₁, hfrz₁, hfep₁, hiso₁.envSubtype hs,
    envSubtype_preserves_var_frozen hs
      (rename_env_var_frozen (fun a ha => hfrozen_rt a (hf ha)) hvars),
    by rw [hout]; exact rename_caller_frameTransportOn hinv ρ.injective hfrozen_rt,
    ?_, ?_, ?_, ?_,
    (Env.NCarryR_m262B.substLifetimes_fix_m262B ρ.injective hfrozen_rt).trans
      (Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout)
        fun p => by rw [RetargetedBindings.anchors_eq hr]),
    hRB,
    (Env.SynCarry_m372B.substLifetimes_m372B ρ hfrozen_rt).trans
      (Env.SynCarry_m372B.of_outFramesAnc_m372B hout fun q hq => by
        rwa [RetargetedBindings.anchors_eq hr])⟩
  · intro x hx hxl
    have hlive : x ∈ Γ'_rt.live := (BC.LftCtx.mem_lifetimes_iff_live Γ'_rt).mp hxl
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hlive
    exact hnot_map y (.inl hy) hx
  · intro x hx hxH
    have hx₁ := hsubH x hxH
    rw [Env.hidden_substLifetimes] at hx₁
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx₁
    exact hnot_map y (.inr hy) hx
  · intro L Φ hL
    have hk := Env.KillCarry.substLifetimes (D := D) (Δ := Δ) (Φ := Φ) (Ξ := Γ_rt) (Ω := Ω) ρ
      ρ.injective fun k a ha => hfrozen_rt a (hL k ha)
    exact hk.trans (Env.KillCarry.of_outFrames_eq hout hsubH (fun q hq => by
      rwa [RetargetedBindings.anchors_eq hr]) hup_ret)
  · intro L Φ hL hP3
    exact (hP3.substLifetimes_fix_m262B (σ := ρ) ρ.injective fun k a ha =>
      hfrozen_rt a (hL k ha)).of_outFrames_eq hout

/-- Inside a call, the hidden lifetimes are moved away from the lifted images of two source
    lifetimes, the first of which is off the signature (a source lifetime that a lifted
    Reorg-CollapseLifetimes collapses, or that a lifted Reorg-FreshLifetime adds). An
    off-signature image is fresh for the saved caller (`SubstFresh`); a signature image is
    frozen, hence not hidden (`hidden_wf`). -/
theorem callee_hiddenAway {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {τs : List BC.Ty}
    {saved E : Env} {α β : Lifetime}
    (hfull : SubstFreshFull σ f_d τs saved)
    (hsig : ∀ γ ∈ f_d.lifetimes, γ ∈ Ξ.frozen)
    (hi : Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hf₀ : Γ₀.frozen ⊆ (liftContext Γ Ξ σ.applyLft).frozen)
    (ha : α ∉ f_d.lifetimes) :
    ∃ E₂, Reorg D Δ (liftContext Γ Ξ σ.applyLft) E (liftContext Γ Ξ σ.applyLft) E₂ ∧
      Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E₂ ∧ E₂.toBC = E.toBC ∧
      (∀ b ∈ E₂.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransportOn (liftContext Γ Ξ σ.applyLft).frozen E.outFrames E₂.outFrames ∧
      σ.applyLft α ∉ E₂.hidden ∧ σ.applyLft β ∉ E₂.hidden ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ (liftContext Γ Ξ σ.applyLft).frozen) →
        Env.KillCarry D Δ L Φ (liftContext Γ Ξ σ.applyLft) E (liftContext Γ Ξ σ.applyLft) E₂) ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ (liftContext Γ Ξ σ.applyLft).frozen) →
        Env.TrackedUnexposed D L Φ E → Env.TrackedUnexposed D L Φ E₂) ∧
      Env.NCarryR_m262B D (liftContext Γ Ξ σ.applyLft).frozen E E₂ ∧
      Env.RCarryB_m342 D Δ (liftContext Γ Ξ σ.applyLft).frozen (liftContext Γ Ξ σ.applyLft) E
        (liftContext Γ Ξ σ.applyLft) E₂ ∧
      Env.SynCarry_m372B (liftContext Γ Ξ σ.applyLft).frozen E E₂ := by
  classical
  let X : Finset Lifetime :=
    if β ∈ f_d.lifetimes then {σ.applyLft α} else {σ.applyLft α, σ.applyLft β}
  have hX : ∀ x ∈ X, x ∉ saved.fullLifetimeSet := by
    intro x hx
    by_cases hβ : β ∈ f_d.lifetimes
    · simp only [X, if_pos hβ, Finset.mem_singleton] at hx
      subst hx
      exact (hfull α ha).2
    · simp only [X, if_neg hβ, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (hfull α ha).2
      · exact (hfull β hβ).2
  obtain ⟨E₂, hr, hi₂, hto, hv₂, hfr, hX₂, hk₂, hU₂, hN₂, hR₂, hSy₂, -⟩ :=
    reorganization_renameHiddenAway_framed X hi hv hf₀
  refine ⟨E₂, hr, hi₂, hto, hv₂, hfr, hX₂ _ ?_, ?_, hk₂, hU₂, hN₂, hR₂, hSy₂⟩
  · by_cases hβ : β ∈ f_d.lifetimes
    · simp [X, hβ]
    · simp [X, hβ]
  · by_cases hβ : β ∈ f_d.lifetimes
    · intro hH
      have hfr' : σ.applyLft β ∈ (liftContext Γ Ξ σ.applyLft).frozen :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hsig β hβ))
      have hmem : σ.applyLft β ∈ (Env.consAnonList [] E₂).hidden.toFinset ∩
          (liftContext Γ Ξ σ.applyLft).lifetimes :=
        Finset.mem_inter.mpr ⟨by simpa [Env.consAnonList] using hH,
          by simp [BC.LftCtx.lifetimes, hfr']⟩
      rw [hi₂.hiddenWf.2.1] at hmem
      exact Finset.notMem_empty _ hmem
    · exact hX₂ _ (by simp [X, hβ])

/-- A real reorganization from `Ω` to `Ω₂` in the same context, transporting the caller
    frames, can precede a framed reorganization from `Ω₂`. -/
theorem ReorgFrameResult.prefix {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γ' : BC.LftCtx}
    {Ω Ω₂ : Env} {Ω_r' : BC.Env} (hr : Reorg D Δ Γ Ω Γ Ω₂)
    (hf : FrameTransportOn Γ.frozen Ω.outFrames Ω₂.outFrames)
    (h : ReorgFrameResult D Δ Γ₀ Γ Ω₂ Γ' Ω_r') : ReorgFrameResult D Δ Γ₀ Γ Ω Γ' Ω_r' := by
  obtain ⟨Ω', hr', hi, himg, hv, hf'⟩ := h
  exact ⟨Ω', hr.trans hr', hi, himg, hv, hf.trans hf'⟩

/-- Realize an actual source-body rename, choosing its lifted map and
discharging saved-caller identity from the actual CALL freshness witness. -/
theorem callee_rename_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved Ω : Env} {Ω_s : BC.Env} {ρ : Lifetime → Lifetime}
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs saved) (hfull : SubstFreshFull σ f_d τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live)
    (hinv : Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] Ω)
    (himage : Ω.toBC = substEnv σ Ω_s)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hinj : Function.Injective ρ) (hfixed : ∀ α ∈ Ξ.frozen, ρ α = α) :
    ReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) Ω
      (liftContext Γ (Ξ.substLifetimes ρ) σ.applyLft)
      (substEnv σ (Ω_s.substLifetimes ρ)) := by
  obtain ⟨ρ', hinj', hcomm, hcaller, hargs, -⟩ :=
    exists_renaming_lift_framed hσlft hfresh hfull hinj (fun α ha => hfixed α (hsig α ha))
  have hfixLift : ∀ α ∈ (liftContext Γ Ξ σ.applyLft).frozen, ρ' α = α := by
    intro α ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hcaller α ha
    · obtain ⟨β, hb, rfl⟩ := Finset.mem_image.mp ha
      rw [hcomm β, hfixed β hb]
  have hf₀ : Γ₀.frozen ⊆ (liftContext Γ Ξ σ.applyLft).frozen :=
    fun α ha => liftContext_caller_frozen Γ Ξ σ.applyLft (hΓ₀ ha)
  have hresult := reorganization_rename_frameTransport hinv hvars hf₀ hinj' hfixLift
  have hcontext := liftContext_substLifetimes Γ Ξ σ.applyLft ρ ρ' hcomm hcaller
  have himages := substEnv_substLifetimes_comm hcomm
    (typeVariables_rename_fixed hσty hfallback hargs) Ω_s
  rw [hcontext, himage, himages] at hresult
  exact hresult

/-- Source collapse may identify an off-signature name with a signature
image. Its real lift still fixes every saved caller lifetime and layout. -/
theorem callee_collapse_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved Ω : Env} {Ω_s : BC.Env} {ρ : Lifetime → Lifetime} {α β : Lifetime}
    (hσlft : ∀ (i : Nat) γ, f_d.lifetimes[i]? = some γ → αs[i]? = some (σ.applyLft γ))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs saved) (hfull : SubstFreshFull σ f_d τs saved)
    (hsig : ∀ γ ∈ f_d.lifetimes, γ ∈ Ξ.frozen)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live)
    (hinv : Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] Ω)
    (himage : Ω.toBC = substEnv σ Ω_s)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hmap : ρ α = β) (heq : BC.LftEq Ξ (some α) (some β))
    (hnot : α ∉ Ξ.frozen) (hfixed : ∀ γ ≠ α, ρ γ = γ) :
    ReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) Ω
      (liftContext Γ (Ξ.substLifetimes ρ) σ.applyLft)
      (substEnv σ (Ω_s.substLifetimes ρ)) := by
  have ha : α ∉ f_d.lifetimes := fun h => hnot (hsig α h)
  have hf₀ : Γ₀.frozen ⊆ (liftContext Γ Ξ σ.applyLft).frozen :=
    fun γ hγ => liftContext_caller_frozen Γ Ξ σ.applyLft (hΓ₀ hγ)
  obtain ⟨Ω₂, hr₂, hinv₂, hto₂, hvars₂, hfr₂, hαH, hβH, -⟩ :=
    callee_hiddenAway (β := β) hfull hsig hinv hvars hf₀ ha
  let ρ' : Lifetime → Lifetime := fun γ => if γ = σ.applyLft α then σ.applyLft β else γ
  have hcomm : ∀ γ, ρ' (σ.applyLft γ) = σ.applyLft (ρ γ) := by
    intro γ
    by_cases hg : γ = α
    · subst γ
      simp only [ρ', if_pos rfl, hmap]
    · have hne : σ.applyLft γ ≠ σ.applyLft α :=
        fun he => hg (off_signature_subst_unique hσlft hfresh ha he)
      simp only [ρ', if_neg hne, hfixed γ hg]
  have hcaller : ∀ γ ∈ Γ.live, ρ' γ = γ := by
    intro γ hg
    have hne : γ ≠ σ.applyLft α := fun he => (hfresh.2 α ha).1 (he ▸ hg)
    simp only [ρ', if_neg hne]
  have hargs : ∀ τ ∈ τs, ∀ γ ∈ τ.fullLifetimes, ρ' γ = γ := by
    intro τ hτ γ hg
    have hne : γ ≠ σ.applyLft α := fun he => (hfull α ha).1 τ hτ (he ▸ hg)
    simp only [ρ', if_neg hne]
  have hnot' : σ.applyLft α ∉ (liftContext Γ Ξ σ.applyLft).frozen := by
    intro hf
    rcases Finset.mem_union.mp hf with hf | hf
    · exact (hfresh.2 α ha).1 hf
    · obtain ⟨γ, hg, he⟩ := Finset.mem_image.mp hf
      exact hnot ((off_signature_subst_unique hσlft hfresh ha he) ▸ hg)
  have hm := liftContext_source_morphism hσlft hfresh
    (fun γ hg => Ξ.frozenLive (hsig γ hg))
  have hmap' : ρ' (σ.applyLft α) = σ.applyLft β := by simp only [ρ', if_pos rfl]
  have hfix' : ∀ γ ≠ σ.applyLft α, ρ' γ = γ :=
    fun γ hg => if_neg hg
  have hresult := reorganization_collapse_frameTransport hinv₂ hvars₂ hf₀ hmap'
    ⟨hm.le heq.1, hm.le heq.2⟩ hnot' hfix' hαH hβH
  have hcontext := liftContext_substLifetimes Γ Ξ σ.applyLft ρ ρ' hcomm hcaller
  have himages := substEnv_substLifetimes_comm hcomm
    (typeVariables_rename_fixed hσty hfallback hargs) Ω_s
  rw [hcontext, hto₂, himage, himages] at hresult
  exact ReorgFrameResult.prefix hr₂ hfr₂ hresult

end BorrowCheck.LLBCA.Call
