module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatementMap
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.NonOpaqueWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.BorrowFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallCarry
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step
public import BorrowCheck.LLBCA.Proofs.WfCtxP3
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXRename
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallR262
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarryKit342
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RGate342

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FreshBelow

@[expose] public section

open scoped Classical

namespace BorrowCheck.LLBCA.Call

open private freshSymbolic_place_invariant literal_of_mutable_image access_of_namespace
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
open private envSubtype_substSymbolicIds bindings_toBCWithSymbolicIds_wellFormed
  bindings_toBCWithSymbolicIds_closed bcEnvRead_validLifetimes
  bcEnvSubtype_forward env_lifetimes_avoid_diff_of_valid
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

/-- The original framed reorganization guarantees, decoupled into `(Γ_bc, Γ_rt) ↦ (Γ'_bc, Γ'_rt)`,
    threading `ConservativeExt`, `Γ'_rt.frozen = Γ_rt.frozen`, `FrozenElimPreserved`,
    `UpIsolated`, and `ValidLifetimes Γ'_bc Ω_r'`, together with the selected result map
    retaining the imported and continuation namespace and all caller-frame carries. -/
def PreparedReorgFrameResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx)
    (Φ : Nat → Finset Lifetime) (Γ_bc Γ_rt : BC.LftCtx)
    (Ω : Env) (Γ'_bc : BC.LftCtx) (Ω_r' : BC.Env)
    (ν₀ : SymbolicId → SymbolicId) (support : Finset SymbolicId) : Prop :=
  ∃ (Γ'_rt : BC.LftCtx) (Ω' : Env) (ν' : SymbolicId → SymbolicId),
    Reorg D Δ Γ_rt Ω Γ'_rt Ω' ∧ Env.SimInvariant D Δ Γ'_rt [] Ω' ∧
    BC.LftCtx.ConservativeExt Γ'_bc Γ'_rt ∧
    Γ'_rt.frozen = Γ_rt.frozen ∧
    BC.LftCtx.FrozenElimPreserved Γ_bc Γ_rt Γ'_bc Γ'_rt ∧
    Env.UpIsolated Γ'_bc Γ'_rt Ω' ∧
    BC.Env.ValidLifetimes Γ'_bc Ω_r' ∧
    Function.Injective ν' ∧ NamespaceAgrees support ν₀ ν' ∧
    Ω'.toBCWithSymbolicIds ν' = Ω_r' ∧
    (∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
    FrameTransportOn Γ_rt.frozen Ω.outFrames Ω'.outFrames ∧
    (∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ_rt.frozen) → (∀ k, Γ₀.frozen ⊆ Φ k) →
      Env.TrackedUnexposed D L Φ Ω →
      Env.KillCarry D Δ L Φ Γ_rt Ω Γ'_rt Ω' ∧ Env.TrackedUnexposed D L Φ Ω') ∧
    Env.NCarryR_m262B D Γ_rt.frozen Ω Ω' ∧ Env.RCarryB_m342 D Δ Γ_rt.frozen Γ_rt Ω Γ'_rt Ω' ∧
    Env.SynCarry_m372B Γ_rt.frozen Ω Ω'

theorem runtime_namespace_permutation (E : Env) {ν : SymbolicId → SymbolicId}
    (hν : Function.Injective ν) (S : Finset SymbolicId) :
    ∃ η : Equiv.Perm SymbolicId, E.toBCWithSymbolicIds η = E.toBCWithSymbolicIds ν ∧
      NamespaceAgrees S ν η := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hν (E.symbolicIds ∪ S)
  exact ⟨η, E.toBCWithSymbolicIds_congr_of_symbolicIds
    (fun s hs => hη s (Finset.mem_union_left _ hs)),
    fun s hs => hη s (Finset.mem_union_right _ hs)⟩

theorem PreparedReorgFrameResult.rebase
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ_bc Γ_rt Γ'_bc : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {E : Env} {E_r : BC.Env} {ν₀ ν : SymbolicId → SymbolicId} {S : Finset SymbolicId}
    (h : PreparedReorgFrameResult D Δ Γ₀ Φ Γ_bc Γ_rt E Γ'_bc E_r ν S)
    (ha : NamespaceAgrees S ν₀ ν) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ_bc Γ_rt E Γ'_bc E_r ν₀ S := by
  obtain ⟨Γ'_rt, E', ν', hr, hi, hcons, hfrz, hfep, hiso, hval, hn, ha', hb, hv, hf, hk, hN, hR,
    hSy⟩ := h
  exact ⟨Γ'_rt, E', ν', hr, hi, hcons, hfrz, hfep, hiso, hval, hn,
    fun s hs => (ha' s hs).trans (ha s hs), hb, hv, hf, hk, hN, hR, hSy⟩

theorem runtime_fresh_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ_bc Γ_rt : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {E : Env} {ν : SymbolicId → SymbolicId} {S : Finset SymbolicId}
    {p : BC.Place} {π : BC.Path} {l : BC.Literal.Ty} {s : SymbolicId} {E_r : BC.Env}
    (hi : Env.SimInvariant D Δ Γ_rt [] E) (hν : Function.Injective ν)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_rt)
    (hiso : Env.UpIsolated Γ_bc Γ_rt E)
    (hvalid_bc : BC.Env.ValidLifetimes Γ_bc (E.toBCWithSymbolicIds ν))
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (ha : BC.Env.PlaceProj Γ_bc (E.toBCWithSymbolicIds ν) p .mut (.lit l) π)
    (hfresh : s ∉ (E.toBCWithSymbolicIds ν).symbolicIds)
    (havoid : s ∉ S.image ν)
    (hw : BC.Env.Write (E.toBCWithSymbolicIds ν) π (.symbolic s l) E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ_bc Γ_rt E Γ_bc E_r ν S := by
  have ha_rt : BC.Env.PlaceProj Γ_rt (E.toBCWithSymbolicIds ν) p .mut (.lit l) π :=
    (hcons.placeProj_env_forward ha (env_lifetimes_avoid_diff_of_valid hvalid_bc)
      (fun _ hc => by cases hc)).1
  have hVU : E.toBC.symbolicIds ∪ S ⊆ E.symbolicIds ∪ S :=
    Finset.union_subset_union E.toBC_symbolicIds_subset (Finset.Subset.refl _)
  have hs : s ∉ (E.toBC.symbolicIds ∪ S).image ν := by
    rw [Finset.image_union]
    intro hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact hfresh (by simpa only [Env.symbolicIds_toBCWithSymbolicIds] using hs)
    · exact havoid hs
  obtain ⟨t, ν', ht, hν', he, hfix⟩ := BC.SymbolicId.fresh_namespace hν hVU hs
  have hphysical : t ∉ E.symbolicIds := fun hm => ht (Finset.mem_union_left _ hm)
  have hinput : E.toBCWithSymbolicIds ν' = E.toBCWithSymbolicIds ν :=
    E.toBCWithSymbolicIds_congr (fun a ha => hfix a (Finset.mem_union_left _ ha))
  obtain ⟨i, Pi⟩ := π
  have ha₀ := access_of_namespace hν ha_rt
  obtain ⟨v, j, hp, hto, hal, hu, hm⟩ :=
    access_toBC_mut_supported (Ω := E) hi.core.wellFormedAndLive hi.hiddenWf hi.closedCycles ha₀
  have hr : EnvRead E ⟨j, Pi.toLLBCA⟩ v := by
    cases hp with
    | base hf hl he => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) he rfl
  obtain ⟨tag, lv, rfl, htag, hl⟩ :=
    literal_of_mutable_image (hm.wellFormed hi.core.wellFormedAndLive.bindingsWf hr)
      (Value.AllValidLifetimes.hctx_iff.mpr hal) hi.closedCycles
      (BC.PathElems.cycle_not_mem_toLLBCA Pi) hr hto
  obtain ⟨E', hwrite, hi'⟩ := freshSymbolic_place_invariant hi hp htag hu hm
    (BC.PathElems.bot_not_mem_toLLBCA Pi) hphysical
  have hnew : (Value.lit (some (t, true)) lv).toBCWithSymbolicIds ν' = .symbolic s l := by
    simp only [Value.toBCWithSymbolicIds, Value.toBC, BC.Ty.substSymbolicIds, he, hl]
  have ha' : BC.Env.PlaceProj Γ_rt (E.toBCWithSymbolicIds ν') p .mut (.lit l) ⟨i, Pi⟩ := by
    rw [hinput]; exact ha_rt
  have hw' : BC.Env.Write (E.toBCWithSymbolicIds ν') ⟨i, Pi⟩
      ((Value.lit (some (t, true)) lv).toBCWithSymbolicIds ν') E_r := by
    rw [hinput, hnew]; exact hw
  have hv' := write_var_frozen hv hr hwrite
    (empty_payloads_var_frozen (by simp [varPayloads])) (fun _ => trivial)
  have hout := write_outFrames_current
    (mutable_place_current hi.core.wellFormedAndLive.toWellFormed hi.closedCycles hp) hwrite
  have hvalid' : BC.Env.ValidLifetimes Γ_bc E_r :=
    BC.Env.Write.allValid hw hvalid_bc (BC.Ty.ValidLifetimes_symbolic.mpr trivial)
  have hiso' : Env.UpIsolated Γ_bc Γ_rt E' :=
    hiso.envWrite hwrite
      (fun a ha => by rwa [EnvWrite.hidden_eq hwrite hr (by simp only [Value.hidden])] at ha)
      (Env.anchors_mem_of_folds fun f hf =>
        (EnvWrite.folds_perm_of_eq hwrite hr (by simp only [Value.folds])).mem_iff.mp hf)
  have hup_eq : E'.upConstraints = E.upConstraints := by
    cases hwrite with | base _ _ hE' => subst hE'; exact Env.upConstraints_update ..
  refine ⟨Γ_rt, E', ν', .single (.freshSymbolic hphysical hp htag hwrite rfl), hi',
    hcons, rfl, BC.LftCtx.ConservativeExt.frozenElimPreserved_refl Γ_bc Γ_rt, hiso', hvalid', hν',
    fun a ha => hfix a (Finset.mem_union_right _ ha),
    envWrite_toBCWithSymbolicIds (hp.findVarPos_of_closed hi.closedCycles) ha' hwrite hw' hm hu,
    hv', ?_, fun _ _ _ hP3 => ⟨Env.KillCarry.of_outFrames_folds hout (fun f =>
      (EnvWrite.folds_perm_of_eq hwrite hr (by simp only [Value.folds])).mem_iff)
      (by rw [hup_eq]),
      hP3.of_outFrames_eq hout⟩,
    Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout)
      (Env.anchors_iff_of_folds_m262B fun f =>
        (EnvWrite.folds_perm_of_eq hwrite hr (by simp only [Value.folds])).mem_iff),
    .ofF_m342 fun _ => Env.RCarryF_m297A.of_folds_eq_m342 hout (fun f =>
      (EnvWrite.folds_perm_of_eq hwrite hr (by simp only [Value.folds])).mem_iff) hup_eq,
    Env.SynCarry_m372B.of_outFramesIff_m372B hout
      (fun a => by rw [EnvWrite.hidden_eq hwrite hr (by simp only [Value.hidden])])
      (Env.anchors_iff_of_folds_m262B fun f =>
        (EnvWrite.folds_perm_of_eq hwrite hr (by simp only [Value.folds])).mem_iff)⟩
  rw [hout]
  exact .refl _

/-- `runtime_subtype_framed` in the pulled-back form: a BC subtyping step of `Ω.toBC` to the
    pull-back of `E_r` along a namespace permutation `η` in `Γ_rt`, with target valid in `Γ_bc`. -/
theorem runtime_subtype_framed_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ_bc Γ_rt : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {E : Env} {ν₀ : SymbolicId → SymbolicId} {E_r : BC.Env}
    (S : Finset SymbolicId) (η : Equiv.Perm SymbolicId) (hagree : NamespaceAgrees S ν₀ η)
    (hi : Env.SimInvariant D Δ Γ_rt [] E)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_rt)
    (hiso : Env.UpIsolated Γ_bc Γ_rt E)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hs₀ : BC.Env.Subtype D Δ.toBC Γ_rt E.toBC (E_r.substSymbolicIds η.symm))
    (hl₀_bc : BC.Env.ValidLifetimes Γ_bc (E_r.substSymbolicIds η.symm)) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ_bc Γ_rt E Γ_bc E_r ν₀ S := by
  have hD := hi.core.wellFormedAndLive.declsWf
  obtain ⟨bs, hr, hs', hi', hb⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hi hs₀ (hcons.validLifetimes_env hl₀_bc) hD
      (hiso.hup_r' hl₀_bc)
  have hout : (E.withCurFrame bs).outFrames = E.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1) ∅)
      (Env.afterCurFrame_withCurFrame E bs)
  have hvalid_bc : BC.Env.ValidLifetimes Γ_bc E_r := by
    intro x τ hq
    have h := (allValidLifetimes_substSymbolicIds η Γ_bc (τ.substSymbolicIds η.symm)).mpr
      (hl₀_bc x (τ.substSymbolicIds η.symm) (List.mem_map.mpr ⟨(x, τ), hq, rfl⟩))
    rwa [substSymbolicIds_perm_symm] at h
  have hup_ret : ∀ c ∈ E.upConstraints, c.shorter ∈ E.hidden → c.longer ∈ Γ_rt.live →
      c.longer ∉ E.hidden →
      BC.LftLe (Env.hctx Γ_rt.thaw (E.withCurFrame bs)) (some c.shorter) (some c.longer) := by
    have hup' : Env.UpWf Γ_rt (E.withCurFrame bs) := by
      simpa only [Env.consAnonList_nil] using hi'.upWf
    intro c hc _ hcl hcnh
    exact Env.lftLe_hctx_of_mem_up hc (List.mem_toFinset.mp (hup'.1 c hc).1) hcl
      (fun hm => hcnh ((EnvSubtype.hidden_eq hs') ▸ hm))
  refine ⟨Γ_rt, E.withCurFrame bs, η,
    .single (.subtype rfl hs' hi'.core.wellFormedAndLive.allLive
      (Env.VariantsValid.of_hidden hi'.core.wellFormedAndLive.allLive hi'.hiddenWf.2.2.1)),
    hi', hcons, rfl, BC.LftCtx.ConservativeExt.frozenElimPreserved_refl Γ_bc Γ_rt,
    hiso.envSubtype hs', hvalid_bc, η.injective,
    hagree, (congrArg (BC.Env.substSymbolicIds η) hb).trans (env_substSymbolicIds_perm_symm ..),
    envSubtype_preserves_var_frozen hs' hv, ?_,
    fun _ _ _ hP3 => ⟨Env.KillCarry.of_outFrames_eq hout (fun a ha => by
      rwa [EnvSubtype.hidden_eq hs'] at ha) (fun q hq => by rwa [RetargetedBindings.anchors_eq hr])
      hup_ret,
      hP3.of_outFrames_eq hout⟩,
    Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout)
      (fun p => by rw [RetargetedBindings.anchors_eq hr]),
    .ofF_m342 fun _ => Env.RCarryF_m297A.of_hidAnc_m342 hout
      (fun a => by rw [EnvSubtype.hidden_eq hs']) (fun p => by rw [RetargetedBindings.anchors_eq hr])
      rfl,
    Env.SynCarry_m372B.of_outFramesIff_m372B hout (fun a => by rw [EnvSubtype.hidden_eq hs'])
      fun p => by rw [RetargetedBindings.anchors_eq hr]⟩
  rw [hout]
  exact .refl _

/-- `runtime_subtype_framed` when subtyping is already stated in `Γ_rt` (e.g. after `reveal`
    or layout-only renaming), with target lifetimes valid in `Γ_bc`. -/
theorem runtime_subtype_framed_rt
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ_bc Γ_rt : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {E : Env} {ν : SymbolicId → SymbolicId} {E_r : BC.Env}
    (S : Finset SymbolicId) (hi : Env.SimInvariant D Δ Γ_rt [] E) (hν : Function.Injective ν)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_rt)
    (hiso : Env.UpIsolated Γ_bc Γ_rt E)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hs : BC.Env.Subtype D Δ.toBC Γ_rt (E.toBCWithSymbolicIds ν) E_r)
    (hl_bc : BC.Env.ValidLifetimes Γ_bc E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ_bc Γ_rt E Γ_bc E_r ν S := by
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hν S
  rw [← hinput] at hs
  have hD := hi.core.wellFormedAndLive.declsWf
  have hw := bindings_toBCWithSymbolicIds_wellFormed hi.core.wellFormedAndLive η
  have hs₀ := envSubtype_substSymbolicIds η.symm hD hw
    (bindings_toBCWithSymbolicIds_closed hi.core.wellFormedAndLive η) hs
  rw [toBCWithSymbolicIds_perm_pullback] at hs₀
  have hl₀ : BC.Env.ValidLifetimes Γ_bc (E_r.substSymbolicIds η.symm) := by
    intro x τ hp
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
    exact (allValidLifetimes_substSymbolicIds η.symm Γ_bc q.2).mpr (hl_bc q.1 q.2 hq)
  exact runtime_subtype_framed_pullback S η hagree hi hcons hiso hv hs₀ hl₀

theorem runtime_subtype_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ_bc Γ_rt : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {E : Env} {ν : SymbolicId → SymbolicId} {E_r : BC.Env}
    (S : Finset SymbolicId) (hi : Env.SimInvariant D Δ Γ_rt [] E) (hν : Function.Injective ν)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_rt)
    (hiso : Env.UpIsolated Γ_bc Γ_rt E)
    (hvalid_bc : BC.Env.ValidLifetimes Γ_bc (E.toBCWithSymbolicIds ν))
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hs : BC.Env.Subtype D Δ.toBC Γ_bc (E.toBCWithSymbolicIds ν) E_r)
    (hl : BC.Env.ValidLifetimes Γ_bc E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ_bc Γ_rt E Γ_bc E_r ν S := by
  have hD := hi.core.wellFormedAndLive.declsWf
  have hs_rt := bcEnvSubtype_forward hD hcons
    (fun q hq =>
      ⟨bindings_toBCWithSymbolicIds_wellFormed hi.core.wellFormedAndLive ν q hq,
       bindings_toBCWithSymbolicIds_closed hi.core.wellFormedAndLive ν q hq⟩)
    hs hvalid_bc hl
  exact runtime_subtype_framed_rt S hi hν hcons hiso hv hs_rt hl

theorem runtime_conditional_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ_bc Γ_rt : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {E : Env} {ν : SymbolicId → SymbolicId} {E_r : BC.Env}
    {p p' : BC.Place} {π π' : BC.Path} {s : SymbolicId} {τ τ' : BC.Ty}
    (S : Finset SymbolicId) (b : Bool)
    (hi : Env.SimInvariant D Δ Γ_rt [] E) (hν : Function.Injective ν)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_rt)
    (hiso : Env.UpIsolated Γ_bc Γ_rt E)
    (hvalid_bc : BC.Env.ValidLifetimes Γ_bc (E.toBCWithSymbolicIds ν))
    (hv : ∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hg : BC.Env.PlaceProj Γ_bc (E.toBCWithSymbolicIds ν) p .immut (.symbolic s (.val (.bool b))) π)
    (ha : BC.Env.PlaceProj Γ_bc (E.toBCWithSymbolicIds ν) p' .mut τ π')
    (hc : BC.Compat D τ τ') (hl : τ'.ValidLifetimes Γ_bc)
    (ht : τ'.WellFormed D Δ.toBC)
    (hw : BC.Env.Write (E.toBCWithSymbolicIds ν) π'
      (if b then .ifThenElse s τ τ' else .ifThenElse s τ' τ) E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ_bc Γ_rt E Γ_bc E_r ν S := by
  have hg_rt : BC.Env.PlaceProj Γ_rt (E.toBCWithSymbolicIds ν) p .immut
      (.symbolic s (.val (.bool b))) π :=
    (hcons.placeProj_env_forward hg (env_lifetimes_avoid_diff_of_valid hvalid_bc)
      (fun _ hc => by cases hc)).1
  have ha_rt : BC.Env.PlaceProj Γ_rt (E.toBCWithSymbolicIds ν) p' .mut τ π' :=
    (hcons.placeProj_env_forward ha (env_lifetimes_avoid_diff_of_valid hvalid_bc)
      (fun _ hc => by cases hc)).1
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hν S
  rw [← hinput] at hg_rt ha_rt hw
  have hg₀ := hg_rt.substSymbolicIds η.symm
  have ha₀ := ha_rt.substSymbolicIds η.symm
  have hw₀ := hw.substSymbolicIds η.symm
  rw [toBCWithSymbolicIds_perm_pullback] at hg₀ ha₀ hw₀
  simp only [BC.Ty.substSymbolicIds] at hg₀
  obtain ⟨vis, transparent, πflag, ρflag, hpflag, hrflag⟩ :=
    access_symbolic_singleton_place hi hg₀
  obtain ⟨i, Pi⟩ := π'
  obtain ⟨v, j, hp, hto, hal, hu, hm⟩ :=
    access_toBC_mut_supported (Ω := E) hi.core.wellFormedAndLive hi.hiddenWf hi.closedCycles ha₀
  have hc₀ : BC.Compat D v.toBC (τ'.substSymbolicIds η.symm) := by
    rw [hto]
    exact hc.substSymbolicIdsRec
      (access_toBCWithSymbolicIds_wellFormed η hi.core.wellFormedAndLive ha_rt) ht.toL
      (BC.Ty.ClosedIn.toLCv
        ((BC.Compat.closed_iff hi.core.wellFormedAndLive.declsWf hc).mpr ht.closed))
      (BC.Ty.ClosedIn.toLCv ht.closed) η.symm
  have hl₀_bc := (allValidLifetimes_substSymbolicIds η.symm Γ_bc τ').mpr hl
  have hl₀ := hcons.validLifetimes_ty hl₀_bc
  have ht₀ := ht.substSymbolicIds η.symm
  have hτUp : ∀ c ∈ E.upConstraints, ∀ β, BC.LftLe Γ_rt (some c.longer) (some β) →
      β ∉ (τ'.substSymbolicIds η.symm).lifetimes := fun c hc β hle hβ =>
    hiso.target_isolated c hc β
      (BC.Ty.allValidLifetimes_iff_lifetimes.mp hl₀_bc β hβ) hle
  obtain ⟨E', hwrite⟩ :=
    writeExists_of_place hp (.ifThenElse (η.symm s) b v (τ'.substSymbolicIds η.symm)
      (τ'.substSymbolicIds η.symm))
  have hi' := conditional_write_preserves hi hp hu hm
    (BC.PathElems.bot_not_mem_toLLBCA Pi) hrflag hc₀ hl₀ ht₀ hτUp hwrite
  have hnew : (Value.ifThenElse (η.symm s) b v (τ'.substSymbolicIds η.symm)
      (τ'.substSymbolicIds η.symm)).toBC =
      (if b then BC.Ty.ifThenElse s τ τ' else .ifThenElse s τ' τ).substSymbolicIds η.symm := by
    cases b with
    | false => simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.substSymbolicIds, hto]
    | true => simp only [Value.toBC, ↓reduceIte, BC.Ty.substSymbolicIds, hto]
  have hb := envWrite_toBC hp ha₀ hwrite hw₀ hnew hi.closedCycles hm hu
  have hr : EnvRead E ⟨j, Pi.toLLBCA⟩ v := by
    cases hp with
    | base hf hl he => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) he rfl
  have hv' := write_var_frozen_no_var hv hwrite
    (place_no_var hi.core.wellFormedAndLive.toWellFormed
        hi.varFrozen
        hi.closedCycles hp
      (by simp) (fun _ => by simp))
    (read_payloads_var_frozen hv hr (by simp only [varPayloads]))
  have hout := write_outFrames_current
    (mutable_place_current hi.core.wellFormedAndLive.toWellFormed hi.closedCycles hp) hwrite
  have hvalid' : BC.Env.ValidLifetimes Γ_bc E_r := by
    have hτ_val : τ.ValidLifetimes Γ_bc :=
      bcEnvRead_validLifetimes (envAccess_read ha) hvalid_bc
    have hite_val : (if b then BC.Ty.ifThenElse s τ τ' else .ifThenElse s τ' τ).ValidLifetimes
        Γ_bc := by
      cases b with
      | false => exact BC.Ty.ValidLifetimes_ifThenElse.mpr ⟨hl, hτ_val⟩
      | true => exact BC.Ty.ValidLifetimes_ifThenElse.mpr ⟨hτ_val, hl⟩
    exact BC.Env.Write.allValid (hinput ▸ hw) hvalid_bc hite_val
  have hup_eq : E'.upConstraints = E.upConstraints := by
    cases hwrite with | base _ _ hE' => subst hE'; exact Env.upConstraints_update ..
  have hiso' : Env.UpIsolated Γ_bc Γ_rt E' :=
    hiso.envWrite hwrite
      (fun a ha => by rwa [EnvWrite.hidden_eq hwrite hr (by simp only [Value.hidden])] at ha)
      (Env.anchors_mem_of_folds fun f hf =>
        (EnvWrite.folds_perm_of_eq hwrite hr (by simp only [Value.folds])).mem_iff.mp hf)
  refine ⟨Γ_rt, E', η, ?_, hi', hcons, rfl,
    BC.LftCtx.ConservativeExt.frozenElimPreserved_refl Γ_bc Γ_rt, hiso', hvalid',
    η.injective, hagree,
    (congrArg (BC.Env.substSymbolicIds η) hb).trans (env_substSymbolicIds_perm_symm ..), hv', ?_,
    fun _ _ _ hP3 => ⟨Env.KillCarry.of_outFrames_folds hout (fun f =>
      (EnvWrite.folds_perm_of_eq hwrite hr (by simp only [Value.folds])).mem_iff)
      (by rw [hup_eq]),
      hP3.of_outFrames_eq hout⟩,
    Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout)
      (Env.anchors_iff_of_folds_m262B fun f =>
        (EnvWrite.folds_perm_of_eq hwrite hr (by simp only [Value.folds])).mem_iff),
    .ofF_m342 fun _ => Env.RCarryF_m297A.of_folds_eq_m342 hout (fun f =>
      (EnvWrite.folds_perm_of_eq hwrite hr (by simp only [Value.folds])).mem_iff) hup_eq,
    Env.SynCarry_m372B.of_outFramesIff_m372B hout
      (fun a => by rw [EnvWrite.hidden_eq hwrite hr (by simp only [Value.hidden])])
      (Env.anchors_iff_of_folds_m262B fun f =>
        (EnvWrite.folds_perm_of_eq hwrite hr (by simp only [Value.folds])).mem_iff)⟩
  · cases b with
    | false => exact .single (.addIfThenElseFalse hpflag hp hc₀ hl₀ ht₀ hwrite rfl)
    | true => exact .single (.addIfThenElseTrue hpflag hp hc₀ hl₀ ht₀ hwrite rfl)
  · rw [hout]
    exact .refl _

theorem runtime_lifetime_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ_bc Γ'_bc Γ_rt : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {E : Env} {ν : SymbolicId → SymbolicId} {ρ : Lifetime → Lifetime}
    (S : Finset SymbolicId) (hi : Env.SimInvariant D Δ Γ_rt [] E) (hν : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ_rt.frozen)
    (hv : ∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hsim : Env.SimInvariant D Δ (Γ_rt.substLifetimes ρ) [] (E.substLifetimes ρ))
    (hcons' : BC.LftCtx.ConservativeExt Γ'_bc (Γ_rt.substLifetimes ρ))
    (hfep : BC.LftCtx.FrozenElimPreserved Γ_bc Γ_rt Γ'_bc (Γ_rt.substLifetimes ρ))
    (hiso' : Env.UpIsolated Γ'_bc (Γ_rt.substLifetimes ρ) (E.substLifetimes ρ))
    (hvalid' : BC.Env.ValidLifetimes Γ'_bc ((E.toBCWithSymbolicIds ν).substLifetimes ρ))
    (hfixed : ∀ α ∈ Γ_rt.frozen, ρ α = α) (hρH : ∀ a ∈ E.hidden, ρ a ∉ Γ_rt.frozen)
    (hstep : DirectReorg D Δ Γ_rt E (Γ_rt.substLifetimes ρ) (E.substLifetimes ρ))
    (hk : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ_rt.frozen)
        → Env.KillCarry D Δ L Φ Γ_rt E (Γ_rt.substLifetimes ρ) (E.substLifetimes ρ))
    (hP3 : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ_rt.frozen) →
      Env.TrackedUnexposed D L Φ E → Env.TrackedUnexposed D L Φ (E.substLifetimes ρ))
    (hN : Env.NCarryR_m262B D Γ_rt.frozen E (E.substLifetimes ρ))
    (hR : Env.RCarryB_m342 D Δ Γ_rt.frozen Γ_rt E (Γ_rt.substLifetimes ρ) (E.substLifetimes ρ))
    (hSy : Env.SynCarry_m372B Γ_rt.frozen E (E.substLifetimes ρ)) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ_bc Γ_rt E Γ'_bc
      ((E.toBCWithSymbolicIds ν).substLifetimes ρ) ν S := by
  have hb : (E.substLifetimes ρ).toBCWithSymbolicIds ν = (E.toBCWithSymbolicIds ν).substLifetimes ρ := by
    rw [Env.toBCWithSymbolicIds, Env.toBC_substLifetimes]
    exact env_substSymbolicIds_substLifetimes ν ρ E.toBC
  have hfrz' : (Γ_rt.substLifetimes ρ).frozen = Γ_rt.frozen := by
    change Γ_rt.frozen.image ρ = Γ_rt.frozen
    rw [Finset.image_congr (fun a ha => hfixed a ha), Finset.image_id']
  exact ⟨Γ_rt.substLifetimes ρ, E.substLifetimes ρ, ν, .single hstep, hsim,
    hcons', hfrz', hfep, hiso', hvalid',
    hν, fun _ _ => rfl, hb, rename_env_var_frozen (fun α ha => hfixed α (hf ha)) hv,
    rename_outFrames_frameTransportOn hi hfixed hρH,
    fun L hL _ hp => ⟨hk L hL, hP3 L hL hp⟩, hN, hR, hSy⟩

theorem runtime_end_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ_bc Γ_rt : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {E : Env} {ν : SymbolicId → SymbolicId} {E_r : BC.Env} {Alpha : Finset Lifetime}
    (S : Finset SymbolicId) (hi : Env.SimInvariant D Δ Γ_rt [] E) (hν : Function.Injective ν)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_rt)
    (hiso : Env.UpIsolated Γ_bc Γ_rt E)
    (hvalid_bc : BC.Env.ValidLifetimes Γ_bc (E.toBCWithSymbolicIds ν))
    (hf : Γ₀.frozen ⊆ Γ_rt.frozen)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hg : BC.NoOutliveFrozen Γ_bc Alpha)
    (hl : BC.Env.Endable D Δ.toBC (Γ_bc.kill Alpha) (E.toBCWithSymbolicIds ν))
    (he : BC.Env.EndLifetimes D (Γ_bc.kill Alpha) (E.toBCWithSymbolicIds ν) E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ_bc Γ_rt E (Γ_bc.endLifetimes Alpha) E_r ν S := by
  let Α' := Alpha.filter (· ∈ Γ_bc.live)
  have hD := hi.core.wellFormedAndLive.declsWf
  have hg_rt : BC.NoOutliveFrozen Γ_rt Α' := hcons.noOutliveFrozen hg
  have hcons' : BC.LftCtx.ConservativeExt (Γ_bc.kill Alpha) (Γ_rt.kill Α') := hcons.kill hg
  have hfep' : BC.LftCtx.FrozenElimPreserved Γ_bc Γ_rt (Γ_bc.kill Alpha) (Γ_rt.kill Α') :=
    BC.LftCtx.ConservativeExt.frozenElimPreserved_kill hcons hg
  have hiso_pre : Env.UpIsolated (Γ_bc.kill Alpha) (Γ_rt.kill Α') E := hiso.kill Alpha
  have hnot_diff : ∀ z ∈ (Γ_rt.kill Α').live \ (Γ_bc.kill Alpha).live,
      z ∉ (E.toBCWithSymbolicIds ν).lifetimes := by
    intro z hz hm
    obtain ⟨⟨x, τ⟩, hmem, hzτ⟩ := BC.Env.mem_lifetimes_iff.mp hm
    have hz_bc : z ∈ Γ_bc.live :=
      BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalid_bc x τ hmem) z hzτ
    obtain ⟨hz_l, hz_nk⟩ := Finset.mem_sdiff.mp hz
    have hex : ∃ a ∈ Alpha, BC.LftLe Γ_bc (some z) (some a) := by
      by_contra hno
      exact hz_nk (Finset.mem_filter.mpr ⟨hz_bc, hno⟩)
    obtain ⟨a, ha, hle_bc⟩ := hex
    have ha_bc : a ∈ Γ_bc.live := hle_bc.live hz_bc
    exact (Finset.mem_filter.mp hz_l).2 ⟨a, Finset.mem_filter.mpr ⟨ha, ha_bc⟩,
      hcons.lftLe_of_live hz_bc hle_bc⟩
  have hl_rt : BC.Env.Endable D Δ.toBC (Γ_rt.kill Α') (E.toBCWithSymbolicIds ν) :=
    hcons'.endable_env_forward hD
      (fun q hq =>
        ⟨bindings_toBCWithSymbolicIds_wellFormed hi.core.wellFormedAndLive ν q hq,
         bindings_toBCWithSymbolicIds_closed hi.core.wellFormedAndLive ν q hq⟩)
      hl hnot_diff
  have he_rt : BC.Env.EndLifetimes D (Γ_rt.kill Α') (E.toBCWithSymbolicIds ν) E_r :=
    hcons'.endLifetimes_env_forward hD
      (fun q hq => (bindings_toBCWithSymbolicIds_wellFormed hi.core.wellFormedAndLive ν q hq).toLayout
        (bindings_toBCWithSymbolicIds_closed hi.core.wellFormedAndLive ν q hq))
      he hnot_diff
  have hvalid' : BC.Env.ValidLifetimes (Γ_bc.kill Alpha) E_r := by
    intro x τ hm
    obtain ⟨i, hi', hget⟩ := List.getElem_of_mem hm
    obtain ⟨hlen, hrel⟩ := List.forall₂_iff_get.mp he
    have hrel_i := hrel i (hlen ▸ hi') hi'
    simp only [List.get_eq_getElem, hget] at hrel_i
    exact hrel_i.2.allValid_right
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hν S
  rw [← hinput] at hl_rt he_rt
  have hw := bindings_toBCWithSymbolicIds_wellFormed hi.core.wellFormedAndLive η
  have hl₀ := hl_rt.substSymbolicIdsRec hD hw
    (bindings_toBCWithSymbolicIds_closed hi.core.wellFormedAndLive η) η.symm
  have he₀ := he_rt.substSymbolicIds η.symm
  rw [toBCWithSymbolicIds_perm_pullback] at hl₀ he₀
  obtain ⟨E', hr, hi', hb, hv', hframe, hk, hN, hH, hRG, hSy, hup', hanc'⟩ :=
    reorganization_endLifetimes_frameTransport hf hi hg_rt hiso_pre.hup_live hl₀ he₀ hv
  exact ⟨Γ_rt.endLifetimes Α', E', η, hr, hi', hcons', hg_rt.killSet_frozen, hfep',
    hiso_pre.of_anchors_hidden hup' (fun _ h => (hH _).mp h) hanc', hvalid',
    η.injective, hagree,
    (congrArg (BC.Env.substSymbolicIds η) hb).trans (env_substSymbolicIds_perm_symm ..), hv',
    hframe.toOn _, hk, hN, fun L hL => (hRG L hL).toR_m342 hi' hH fun a ha =>
      (Γ_rt.endLifetimes Α').frozenLive (by
        rw [BC.LftCtx.endLifetimes, hg_rt.killSet_frozen]
        exact hL ha), hSy⟩

end BorrowCheck.LLBCA.Call
