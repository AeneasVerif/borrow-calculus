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

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private freshSymbolic_place_invariant literal_of_mutable_image access_of_namespace
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
open private envSubtype_substSymbolicIds bindings_toBCWithSymbolicIds_wellFormed
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

/-- The original framed reorganization guarantees, with a selected result map
    retaining the imported and continuation namespace. Round m315B: the family clause also took
    the tracked-free fact `Env.TrackedFree_m312A` at the source and returned it at the target
    (removed in round m364A, round I3 of way I).
    Round m342B (R5 of `reports/bc3-wI-m311.md`): the last conjunct is the reach-tracked carry
    `Env.RCarry_m297A` for every family below the frozen lifetimes (`Env.RCarryB_m342`, the m262B
    pattern; formerly only Reorg-Fold's twin `PreparedReorgFrameResultR_m314`). -/
def PreparedReorgFrameResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx)
    (Φ : Nat → Finset Lifetime) (Γ : BC.LftCtx)
    (Ω : Env) (Γ' : BC.LftCtx) (Ω_r' : BC.Env)
    (ν₀ : SymbolicId → SymbolicId) (support : Finset SymbolicId) : Prop :=
  ∃ (Ω' : Env) (ν' : SymbolicId → SymbolicId),
    Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
    Function.Injective ν' ∧ NamespaceAgrees support ν₀ ν' ∧
    Ω'.toBCWithSymbolicIds ν' = Ω_r' ∧
    (∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
    FrameTransportOn Γ.frozen Ω.outFrames Ω'.outFrames ∧
    (∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → (∀ k, Γ₀.frozen ⊆ Φ k) →
      Env.TrackedUnexposed D L Φ Ω →
      Env.KillCarry D Δ L Φ Γ Ω Γ' Ω' ∧ Env.TrackedUnexposed D L Φ Ω') ∧
    Env.NCarryR_m262B D Γ.frozen Ω Ω' ∧ Env.RCarryB_m342 D Δ Γ.frozen Γ Ω Γ' Ω' ∧
    Env.SynCarry_m372B Γ.frozen Ω Ω'

theorem runtime_namespace_permutation (E : Env) {ν : SymbolicId → SymbolicId}
    (hν : Function.Injective ν) (S : Finset SymbolicId) :
    ∃ η : Equiv.Perm SymbolicId, E.toBCWithSymbolicIds η = E.toBCWithSymbolicIds ν ∧
      NamespaceAgrees S ν η := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hν (E.symbolicIds ∪ S)
  exact ⟨η, E.toBCWithSymbolicIds_congr_of_symbolicIds
    (fun s hs => hη s (Finset.mem_union_left _ hs)),
    fun s hs => hη s (Finset.mem_union_right _ hs)⟩

theorem PreparedReorgFrameResult.rebase
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γ' : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {E : Env} {E_r : BC.Env} {ν₀ ν : SymbolicId → SymbolicId} {S : Finset SymbolicId}
    (h : PreparedReorgFrameResult D Δ Γ₀ Φ Γ E Γ' E_r ν S)
    (ha : NamespaceAgrees S ν₀ ν) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ E Γ' E_r ν₀ S := by
  obtain ⟨E', ν', hr, hi, hn, ha', hb, hv, hf, hk, hN, hR, hSy⟩ := h
  exact ⟨E', ν', hr, hi, hn, fun s hs => (ha' s hs).trans (ha s hs), hb, hv, hf, hk, hN, hR, hSy⟩

theorem runtime_fresh_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {E : Env} {ν : SymbolicId → SymbolicId} {S : Finset SymbolicId}
    {p : BC.Place} {π : BC.Path} {l : BC.Literal.Ty} {s : SymbolicId} {E_r : BC.Env}
    (hi : Env.SimInvariant D Δ Γ [] E) (hν : Function.Injective ν)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (ha : BC.Env.PlaceProj Γ (E.toBCWithSymbolicIds ν) p .mut (.lit l) π)
    (hfresh : s ∉ (E.toBCWithSymbolicIds ν).symbolicIds)
    (havoid : s ∉ S.image ν)
    (hw : BC.Env.Write (E.toBCWithSymbolicIds ν) π (.symbolic s l) E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ E Γ E_r ν S := by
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
  have ha₀ := access_of_namespace hν ha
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
  have ha' : BC.Env.PlaceProj Γ (E.toBCWithSymbolicIds ν') p .mut (.lit l) ⟨i, Pi⟩ := by
    rw [hinput]; exact ha
  have hw' : BC.Env.Write (E.toBCWithSymbolicIds ν') ⟨i, Pi⟩
      ((Value.lit (some (t, true)) lv).toBCWithSymbolicIds ν') E_r := by
    rw [hinput, hnew]; exact hw
  have hv' := write_var_frozen hv hr hwrite
    (empty_payloads_var_frozen (by simp [varPayloads])) (fun _ => trivial)
  have hout := write_outFrames_current
    (mutable_place_current hi.core.wellFormedAndLive.toWellFormed hi.closedCycles hp) hwrite
  refine ⟨E', ν', .single (.freshSymbolic hphysical hp htag hwrite rfl), hi', hν',
    fun a ha => hfix a (Finset.mem_union_right _ ha),
    envWrite_toBCWithSymbolicIds (hp.findVarPos_of_closed hi.closedCycles) ha' hwrite hw' hm hu,
    hv', ?_, fun _ _ _ hP3 => ⟨Env.KillCarry.of_outFrames_folds hout fun f =>
      (EnvWrite.folds_perm_of_eq hwrite hr (by simp only [Value.folds])).mem_iff,
      hP3.of_outFrames_eq hout⟩,
    Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout)
      (Env.anchors_iff_of_folds_m262B fun f =>
        (EnvWrite.folds_perm_of_eq hwrite hr (by simp only [Value.folds])).mem_iff),
    .ofF_m342 fun _ => Env.RCarryF_m297A.of_folds_eq_m342 hout fun f =>
      (EnvWrite.folds_perm_of_eq hwrite hr (by simp only [Value.folds])).mem_iff,
    Env.SynCarry_m372B.of_outFramesIff_m372B hout
      (fun a => by rw [EnvWrite.hidden_eq hwrite hr (by simp only [Value.hidden])])
      (Env.anchors_iff_of_folds_m262B fun f =>
        (EnvWrite.folds_perm_of_eq hwrite hr (by simp only [Value.folds])).mem_iff)⟩
  rw [hout]
  exact .refl _

/-- `runtime_subtype_framed` in the pulled-back form: a BC subtyping step of `Ω.toBC` to the
    pull-back of `E_r` along a namespace permutation `η`. -/
theorem runtime_subtype_framed_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {E : Env} {ν₀ : SymbolicId → SymbolicId} {E_r : BC.Env}
    (S : Finset SymbolicId) (η : Equiv.Perm SymbolicId) (hagree : NamespaceAgrees S ν₀ η)
    (hi : Env.SimInvariant D Δ Γ [] E)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hs₀ : BC.Env.Subtype D Δ.toBC Γ E.toBC (E_r.substSymbolicIds η.symm))
    (hl₀ : BC.Env.ValidLifetimes Γ (E_r.substSymbolicIds η.symm)) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ E Γ E_r ν₀ S := by
  have hD := hi.core.wellFormedAndLive.declsWf
  obtain ⟨bs, hr, hs', hi', hb⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hi hs₀ hl₀ hD
  have hout : (E.withCurFrame bs).outFrames = E.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame E bs)
  refine ⟨E.withCurFrame bs, η,
    .single (.subtype rfl hs' hi'.core.wellFormedAndLive.allLive
      (Env.VariantsValid.of_hidden hi'.core.wellFormedAndLive.allLive hi'.hiddenWf.2.2.1)),
    hi', η.injective,
    hagree, (congrArg (BC.Env.substSymbolicIds η) hb).trans (env_substSymbolicIds_perm_symm ..),
    envSubtype_preserves_var_frozen hs' hv, ?_,
    fun _ _ _ hP3 => ⟨Env.KillCarry.of_outFrames_eq hout (fun a ha => by
      rwa [EnvSubtype.hidden_eq hs'] at ha) fun q hq => by rwa [RetargetedBindings.anchors_eq hr],
      hP3.of_outFrames_eq hout⟩,
    Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout)
      (fun p => by rw [RetargetedBindings.anchors_eq hr]),
    .ofF_m342 fun _ => Env.RCarryF_m297A.of_hidAnc_m342 hout
      (fun a => by rw [EnvSubtype.hidden_eq hs']) fun p => by rw [RetargetedBindings.anchors_eq hr],
    Env.SynCarry_m372B.of_outFramesIff_m372B hout (fun a => by rw [EnvSubtype.hidden_eq hs'])
      fun p => by rw [RetargetedBindings.anchors_eq hr]⟩
  rw [hout]
  exact .refl _

theorem runtime_subtype_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {E : Env} {ν : SymbolicId → SymbolicId} {E_r : BC.Env}
    (S : Finset SymbolicId) (hi : Env.SimInvariant D Δ Γ [] E) (hν : Function.Injective ν)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hs : BC.Env.Subtype D Δ.toBC Γ (E.toBCWithSymbolicIds ν) E_r)
    (hl : BC.Env.ValidLifetimes Γ E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ E Γ E_r ν S := by
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hν S
  rw [← hinput] at hs
  have hD := hi.core.wellFormedAndLive.declsWf
  have hw := bindings_toBCWithSymbolicIds_wellFormed hi.core.wellFormedAndLive η
  have hs₀ := envSubtype_substSymbolicIds η.symm hD hw
    (bindings_toBCWithSymbolicIds_closed hi.core.wellFormedAndLive η) hs
  rw [toBCWithSymbolicIds_perm_pullback] at hs₀
  have hl₀ : BC.Env.ValidLifetimes Γ (E_r.substSymbolicIds η.symm) := by
    intro x τ hp
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
    exact (allValidLifetimes_substSymbolicIds η.symm Γ q.2).mpr (hl q.1 q.2 hq)
  exact runtime_subtype_framed_pullback S η hagree hi hv hs₀ hl₀

theorem runtime_conditional_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {E : Env} {ν : SymbolicId → SymbolicId} {E_r : BC.Env}
    {p p' : BC.Place} {π π' : BC.Path} {s : SymbolicId} {τ τ' : BC.Ty}
    (S : Finset SymbolicId) (b : Bool)
    (hi : Env.SimInvariant D Δ Γ [] E) (hν : Function.Injective ν)
    (hv : ∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hg : BC.Env.PlaceProj Γ (E.toBCWithSymbolicIds ν) p .immut (.symbolic s (.val (.bool b))) π)
    (ha : BC.Env.PlaceProj Γ (E.toBCWithSymbolicIds ν) p' .mut τ π')
    (hc : BC.Compat D τ τ') (hl : τ'.ValidLifetimes Γ)
    (ht : τ'.WellFormed D Δ.toBC)
    (hw : BC.Env.Write (E.toBCWithSymbolicIds ν) π'
      (if b then .ifThenElse s τ τ' else .ifThenElse s τ' τ) E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ E Γ E_r ν S := by
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hν S
  rw [← hinput] at hg ha hw
  have hg₀ := hg.substSymbolicIds η.symm
  have ha₀ := ha.substSymbolicIds η.symm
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
      (access_toBCWithSymbolicIds_wellFormed η hi.core.wellFormedAndLive ha) ht.toL
      (BC.Ty.ClosedIn.toLCv
        ((BC.Compat.closed_iff hi.core.wellFormedAndLive.declsWf hc).mpr ht.closed))
      (BC.Ty.ClosedIn.toLCv ht.closed) η.symm
  have hl₀ := (allValidLifetimes_substSymbolicIds η.symm Γ τ').mpr hl
  have ht₀ := ht.substSymbolicIds η.symm
  obtain ⟨E', hwrite⟩ :=
    writeExists_of_place hp (.ifThenElse (η.symm s) b v (τ'.substSymbolicIds η.symm)
      (τ'.substSymbolicIds η.symm))
  have hi' := conditional_write_preserves hi hp hu hm
    (BC.PathElems.bot_not_mem_toLLBCA Pi) hrflag hc₀ hl₀ ht₀ hwrite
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
  refine ⟨E', η, ?_, hi', η.injective, hagree,
    (congrArg (BC.Env.substSymbolicIds η) hb).trans (env_substSymbolicIds_perm_symm ..), hv', ?_,
    fun _ _ _ hP3 => ⟨Env.KillCarry.of_outFrames_folds hout fun f =>
      (EnvWrite.folds_perm_of_eq hwrite hr (by simp only [Value.folds])).mem_iff,
      hP3.of_outFrames_eq hout⟩,
    Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout)
      (Env.anchors_iff_of_folds_m262B fun f =>
        (EnvWrite.folds_perm_of_eq hwrite hr (by simp only [Value.folds])).mem_iff),
    .ofF_m342 fun _ => Env.RCarryF_m297A.of_folds_eq_m342 hout fun f =>
      (EnvWrite.folds_perm_of_eq hwrite hr (by simp only [Value.folds])).mem_iff,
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {E : Env} {ν : SymbolicId → SymbolicId} {ρ : Lifetime → Lifetime}
    (S : Finset SymbolicId) (hi : Env.SimInvariant D Δ Γ [] E) (hν : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hv : ∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hsim : Env.SimInvariant D Δ (Γ.substLifetimes ρ) [] (E.substLifetimes ρ))
    (hfixed : ∀ α ∈ Γ.frozen, ρ α = α) (hρH : ∀ a ∈ E.hidden, ρ a ∉ Γ.frozen)
    (hstep : DirectReorg D Δ Γ E (Γ.substLifetimes ρ) (E.substLifetimes ρ))
    (hk : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen)
        → Env.KillCarry D Δ L Φ Γ E (Γ.substLifetimes ρ) (E.substLifetimes ρ))
    (hP3 : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) →
      Env.TrackedUnexposed D L Φ E → Env.TrackedUnexposed D L Φ (E.substLifetimes ρ))
    (hN : Env.NCarryR_m262B D Γ.frozen E (E.substLifetimes ρ))
    (hR : Env.RCarryB_m342 D Δ Γ.frozen Γ E (Γ.substLifetimes ρ) (E.substLifetimes ρ))
    (hSy : Env.SynCarry_m372B Γ.frozen E (E.substLifetimes ρ)) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ E (Γ.substLifetimes ρ)
      ((E.toBCWithSymbolicIds ν).substLifetimes ρ) ν S := by
  have hb : (E.substLifetimes ρ).toBCWithSymbolicIds ν = (E.toBCWithSymbolicIds ν).substLifetimes ρ := by
    rw [Env.toBCWithSymbolicIds, Env.toBC_substLifetimes]
    exact env_substSymbolicIds_substLifetimes ν ρ E.toBC
  exact ⟨E.substLifetimes ρ, ν, .single hstep, hsim,
    hν, fun _ _ => rfl, hb, rename_env_var_frozen (fun α ha => hfixed α (hf ha)) hv,
    rename_outFrames_frameTransportOn hi hfixed hρH,
    fun L hL _ hp => ⟨hk L hL, hP3 L hL hp⟩, hN, hR, hSy⟩

theorem runtime_end_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {E : Env} {ν : SymbolicId → SymbolicId} {E_r : BC.Env} {Alpha : Finset Lifetime}
    (S : Finset SymbolicId) (hi : Env.SimInvariant D Δ Γ [] E) (hν : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hg : BC.NoOutliveFrozen Γ Alpha)
    (hl : BC.Env.Endable D Δ.toBC (Γ.kill Alpha) (E.toBCWithSymbolicIds ν))
    (he : BC.Env.EndLifetimes D (Γ.kill Alpha) (E.toBCWithSymbolicIds ν) E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ E (Γ.endLifetimes Alpha) E_r ν S := by
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hν S
  rw [← hinput] at hl he
  have hD := hi.core.wellFormedAndLive.declsWf
  have hw := bindings_toBCWithSymbolicIds_wellFormed hi.core.wellFormedAndLive η
  have hl₀ := hl.substSymbolicIdsRec hD hw
    (bindings_toBCWithSymbolicIds_closed hi.core.wellFormedAndLive η) η.symm
  have he₀ := he.substSymbolicIds η.symm
  rw [toBCWithSymbolicIds_perm_pullback] at hl₀ he₀
  obtain ⟨E', hr, hi', hb, hv', hframe, hk, hN, hH, hRG, hSy⟩ :=
    reorganization_endLifetimes_frameTransport hf hi hg hl₀ he₀ hv
  /- round m342B: the End's gated reach-tracked carry (B8), the gate removed at the exit -/
  exact ⟨E', η, hr, hi', η.injective, hagree,
    (congrArg (BC.Env.substSymbolicIds η) hb).trans (env_substSymbolicIds_perm_symm ..), hv',
    hframe.toOn _, hk, hN, fun L hL => (hRG L hL).toR_m342 hi' hH fun a ha =>
      (Γ.endLifetimes Alpha).frozenLive (by
        rw [BC.LftCtx.endLifetimes, hg.killSet_frozen]
        exact hL ha), hSy⟩

end BorrowCheck.LLBCA.Call
