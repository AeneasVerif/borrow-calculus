module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.SimInvariantRes
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersUnexposedSame248
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.KillStepsOuter
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.R3Forall2
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDSame
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndLandShape
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DrCrossGoodHeader
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.KeptKitKS
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRewriteLow
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedCrossPromiseKit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterNFSynWrite354
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterMbSynSame367B
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynSame354

/-!
# `sim_inv` across a Reorg-Subtype at one binding

The common `sim_inv` step of NORM and WRAP (`reports/bc3-hcs-design-v17.md` §3.0): a retargeting
that rewrites one named binding, in any frame, keeping its BC view, the hidden lifetimes and the
unreserved loans, keeps `sim_inv`.

R10.4 split: each step lemma first produces `Env.RetargetFacts` from the FKS-free part of the source
(`Env.SimInvariantCore`); `Env.RetargetFacts.simInvariantCore` (core part, no FKS) and
`Env.RetargetFacts.simInvariantKept` (full FKS) then conclude. In an outer frame the latter needs
the outer-class kill-steps of the rewritten binding: the pass steps give their write path, the
borrows off it are kept (`Env.update_keptFrom_pass`), and the positions it crosses are the residue
`Env.RetargetFacts.passCrossed_m144A` (`reports/bc3-w1-r3.md` tasks 2′, 2″).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The lifetimes of the other variants of a set of variants are lifetimes of its BC view (a
    local copy of `Value.lifetimes_variants_set_none_subset_toBC`, `Environment/VariantsValid.lean`,
    which this module does not import). -/
private theorem Value.lifetimes_variants_set_none_subset_toBC_ro {T : String} {n : Nat}
    {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))} :
    (BC.Ty.variants T τs (V.set n none)).lifetimes ⊆
      (Value.variants T n τs vs V).toBC.lifetimes := by
  intro x hx
  obtain ⟨υs, hυs, υ, hυ, hx⟩ := BC.Ty.mem_lifetimes_variants.mp hx
  obtain ⟨m, hm, he⟩ := List.getElem_of_mem hυs
  have hmn : m ≠ n := by
    rintro rfl
    simp at he
  rw [List.getElem_set_ne (Ne.symm hmn)] at he
  simp only [Value.toBC]
  refine BC.Ty.mem_lifetimes_variants.mpr ⟨υs, List.mem_iff_getElem.mpr ⟨m, by simpa using hm, ?_⟩,
    υ, hυ, hx⟩
  rw [List.getElem_set_ne (Ne.symm hmn)]
  exact he

/-- `Env.VariantsValid` from `Env.AllValidLifetimes` and the third conjunct of `hidden_wf` (a local
    copy of `Env.VariantsValid.of_hidden`, `Environment/VariantsValid.lean`). -/
private theorem Env.VariantsValid.of_hidden_ro {Γ : BC.LftCtx} {Ω : Env}
    (hal : Env.AllValidLifetimes Γ Ω)
    (h3 : ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings →
      Ω.hidden.toFinset ∩ v.toBC.lifetimes = ∅) : Env.VariantsValid Γ Ω := by
  intro x v hv P T n τs vs V hvis hr
  have hV : (BC.Ty.variants T τs V).ValidLifetimes (Env.hctx Γ Ω) := ((hal _ hv).read hr).2
  rw [BC.Ty.allValidLifetimes_iff_lifetimes] at hV ⊢
  intro a ha
  have hlive := hV a (BC.Ty.mem_lifetimes_variants.mpr
    (by
      obtain ⟨υs, hυs, υ, hυ, hx⟩ := BC.Ty.mem_lifetimes_variants.mp ha
      exact ⟨υs, (List.mem_or_eq_of_mem_set hυs).resolve_right (by simp), υ, hυ, hx⟩))
  have hbc := Read.toBC_lifetimes_subset hr hvis
    (Value.lifetimes_variants_set_none_subset_toBC_ro ha)
  rcases Finset.mem_union.mp hlive with h | h
  · exact h
  · have hmem : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes := Finset.mem_inter.mpr ⟨h, hbc⟩
    rw [h3 x v hv] at hmem
    simp at hmem

/-- **The data of a one-binding retarget** that `sim_inv` and its FKS-free part
    (`Env.SimInvariantCore`) need across it (`reports/bc3-hcs-design-v17.md` R10.4): the retargeted
    bindings, the kept hidden lifetimes, `hidden_wf`, the outer bindings' lifetimes,
    `outer_revealed_covered`, and the kept unreserved loans. WRAP and NORM produce it from the
    FKS-free part of the source alone (`Env.RetargetFacts.wrapAtDepthF_outer`,
    `Env.RetargetFacts.normStepAtDepthF`). Proof-side. -/
structure Env.RetargetFacts (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop where
  bindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings
  hidden : Ω'.hidden = Ω.hidden
  hiddenWf : Env.HiddenWf Γ Ω'
  /-- The outer named bindings come from the source's, with fewer BC-view and initial lifetimes
      and the per-root step of `outer_anchor` (round m166A). -/
  out : Env.RetargetOut_m166A Ω Ω'
  curLen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length
  orc : Env.OuterRevealedCovered D Δ Γ Ω'
  res : BindingsResKept Ω.bindings Ω'.bindings
  one : ∃ i : Nat, ∀ j : Nat, j ≠ i → Ω'.bindings[j]? = Ω.bindings[j]?
  /-- The target is a one-binding update of the source (so it has the source's frame structure). -/
  upd : ∃ (k : Nat) (v : Value), Ω' = Ω.update k v
  /-- Every named binding of the target has the BC view of some named binding of the source. -/
  toBC_eq : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.bindings →
    ∃ x₀ v₀, (BC.Binder.named x₀, v₀) ∈ Ω.bindings ∧ v'.toBC = v₀.toBC

theorem Env.RetargetFacts.upEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.RetargetFacts D Δ Γ Ω Ω') : Ω'.upConstraints = Ω.upConstraints := by
  obtain ⟨k, v, rfl⟩ := h.upd
  exact Env.upConstraints_update Ω k v

theorem Env.RetargetFacts.upWf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.RetargetFacts D Δ Γ Ω Ω') (hup : Env.UpWf Γ Ω) : Env.UpWf Γ Ω' := by
  refine hup.congr (le_of_eq h.upEq)
    (fun a ha => by rwa [h.hidden]) (fun p hp => by rwa [h.bindings.anchors_eq] at hp) ?_
  intro x v' hm β hβ
  obtain ⟨x₀, v₀, hm₀, hto⟩ := h.toBC_eq x v' hm
  exact ⟨x₀, v₀, hm₀, hto ▸ hβ⟩

/-- **The FKS-free part of `sim_inv` across a retarget** (R10.4, core part): it needs only the
    FKS-free part of the source. -/
theorem Env.RetargetFacts.simInvariantCore {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.RetargetFacts D Δ Γ Ω Ω') (hinv : Env.SimInvariantCore D Δ Γ Ω) :
    Env.SimInvariantCore D Δ Γ Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden := fun a ha => h.hidden ▸ ha
  obtain ⟨-, hval, -⟩ := RetargetedBindings.hiddenWf_selfref hinv.hiddenWf h.bindings
  obtain ⟨hfrozen, houter⟩ := hinv.hiddenPinnedPending.outerPinned.outerFacts
    (by simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen) hinv.hiddenWf hhid
    (fun p hp => by rw [h.bindings.anchors_eq]; exact hp) h.out.lfts
  have hdrop : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω := by
    intro b v hm
    exact hinv.core.anonDroppable (by simpa [Env.consAnonList] using hm)
  obtain ⟨hcore, hclosed', hacyc', hhidden''⟩ := h.bindings.coreFacts_of_shrink hD
    hwf.mono_allowDead hdrop hinv.closedCycles hinv.borrowDepAcyclic hval h.hiddenWf hfrozen
    (h.bindings.outerAnchOut_m166A h.out hfrozen
      (by simpa only [Env.consAnonList_nil] using hinv.core.outerAnch) (hU := h.upEq))
    (hU := h.upEq)
  have hwal' : Env.WellFormedAndLive D Δ Γ Ω' := by
    simpa only [Env.consAnonList_nil] using hcore.wellFormedAndLive
  have hup' : Env.UpWf Γ Ω' :=
    h.upWf (by simpa only [Env.consAnonList_nil] using hinv.upWf)
  exact ⟨hcore, hclosed', hacyc', hhidden'', Env.HiddenPinnedPending.of_wf hwal' hhidden'' hup' houter,
    h.bindings.pinnedLinks hD hwf.mono_allowDead hinv.pinnedLinks (hU := h.upEq), h.orc,
    h.bindings.anchorsContained hhid (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf.2.2.2)
      hinv.anchorsContained (hu := le_of_eq h.upEq.symm), h.bindings.varFrozen hinv.varFrozen,
    hinv.anchorsAcyclic.of_anchors_eq h.bindings.anchors_eq, hup'⟩

/-- **`sim_inv` across a retarget re-deriving one binding `i`, given the outer-class kill-steps
    of `i` and `outer_prot_forms` of the target** (`reports/bc3-hcs-design-v17.md` R24.2): the residual kill-steps are
    `RetargetedBindings.residualKillStepsOnFH` on `S = {i}`, with the G-7 discharge
    `RetargetedBindings.forgetContextKillSteps'`. -/
theorem Env.RetargetFacts.simInvariantOn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.RetargetFacts D Δ Γ Ω Ω') (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {i : Nat} (hrest : ∀ j, j ≠ i → Ω'.bindings[j]? = Ω.bindings[j]?)
    (houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω Ω' {i})
    (hdo : Env.OuterProtForms D Δ Γ Ω')
    (hp3f : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.LoansLandedOuter D Γ (Env.consAnonList [] Ω'))
    (hksf : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.SimKitKS D Δ Γ [] Ω')
    (hplf : Env.CoreSimInvariant D Δ Γ [] Ω' →
        Env.PromiseLandedOuter D Γ (Env.consAnonList [] Ω'))
    (hfvf : Env.CoreSimInvariant D Δ Γ [] Ω' →
        Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [] Ω'))
    /- round m248B: `outer_unexposed` of the target (no default since round m268B) -/
    (houf : Env.CoreSimInvariant D Δ Γ [] Ω' →
        Env.MembersUnexposed_m210C D Γ (Env.consAnonList [] Ω'))
    (hnff : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.OuterNFSyn_m349I Γ (Env.consAnonList [] Ω'))
    /- round m367B: `outer_mb_syn` of the target (no default) -/
    (hmbf : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.OuterMbSyn_m353I Γ (Env.consAnonList [] Ω'))
    (hpin2V : Env.CurHiddenPinned2V Γ Ω') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨-, hval, -⟩ := RetargetedBindings.hiddenWf_selfref
    (show Env.HiddenWf Γ Ω from hinv.hiddenWf) h.bindings
  have hrest' : ∀ j ∉ ({i} : Finset Nat), Ω'.bindings[j]? = Ω.bindings[j]? :=
    fun j hj => hrest j fun he => hj (Finset.mem_singleton.mpr he)
  have hresS : ∀ j ∈ ({i} : Finset Nat), ∀ q q', Ω.bindings[j]? = some q →
      Ω'.bindings[j]? = some q' → q.2.ResKept q'.2 :=
    fun _ _ _ _ hq hq' => List.Forall₂.rel_of_getElem? h.res hq hq'
  exact h.bindings.simInvariant_of_sim_resCoreO hD hinv (fun a ha => h.hidden ▸ ha) hval
    h.hiddenWf h.out h.curLen h.orc h.res
    (h.bindings.residualKillStepsOnFH {i} hinv h.curLen hrest' hresS houtcls
      (RetargetedBindings.forgetContextKillSteps' hD h.bindings hinv (hU := h.upEq)) (hU := h.upEq))
    hdo hp3f hksf hplf hfvf
    (houf := houf) (hnff := hnff) (hmbf := hmbf) (hrb₀ := hinv.rbNil_m418B)
    (hpin2V := hpin2V) (hup' := h.upWf (by simpa only [Env.consAnonList_nil] using hinv.upWf))
    (hu := h.upEq)

/-- `Env.RetargetFacts.simInvariantOn` without the P3D and outer kill-step fields (F6″ D6): no
    bridge. -/
theorem Env.RetargetFacts.simInvariantOnNoP3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.RetargetFacts D Δ Γ Ω Ω') (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω)
    {i : Nat} (hrest : ∀ j, j ≠ i → Ω'.bindings[j]? = Ω.bindings[j]?)
    (houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω Ω' {i})
    (hdo : Env.OuterProtForms D Δ Γ Ω')
    (hpin2V : Env.CurHiddenPinned2V Γ Ω') :
    Env.SimInvariantNoP3 D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨-, hval, -⟩ := RetargetedBindings.hiddenWf_selfref
    (show Env.HiddenWf Γ Ω from hinv.hiddenWf) h.bindings
  have hrest' : ∀ j ∉ ({i} : Finset Nat), Ω'.bindings[j]? = Ω.bindings[j]? :=
    fun j hj => hrest j fun he => hj (Finset.mem_singleton.mpr he)
  have hresS : ∀ j ∈ ({i} : Finset Nat), ∀ q q', Ω.bindings[j]? = some q →
      Ω'.bindings[j]? = some q' → q.2.ResKept q'.2 :=
    fun _ _ _ _ hq hq' => List.Forall₂.rel_of_getElem? h.res hq hq'
  exact h.bindings.simInvariant_of_sim_resCoreONoP3 hD hinv (fun a ha => h.hidden ▸ ha) hval
    h.hiddenWf h.out h.curLen h.orc h.res
    (h.bindings.residualKillStepsOnFH {i} hinv h.curLen hrest' hresS houtcls
      (RetargetedBindings.forgetContextKillSteps' hD h.bindings hinv (hU := h.upEq)) (hU := h.upEq))
    hdo (hpin2V := hpin2V) (hup' := h.upWf (by simpa only [Env.consAnonList_nil] using hinv.upWf))
    (hu := h.upEq)


/-- **`Env.KeptFrom` from environment-level facts**: a borrow of the target at `π'` stands for
    the source borrow at `π₀` (same binding) with the same content view, when `π₀` is invisible in
    the source, its folded ancestors hiding a lifetime are ancestors of `π'`, and the live-form
    clause at `π'` is one at `π₀`. -/
theorem Env.KeptFrom.of_env {Ω Ω' : Env} {π' π₀ : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {w : Value} (hpos : π₀.pos = π'.pos)
    (hb : ∃ b v v', Ω.bindings[π'.pos]? = some (b, v) ∧ Ω'.bindings[π'.pos]? = some (b, v'))
    (hr : EnvRead Ω π₀ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hnv : ¬ Ω.VisiblePath π₀)
    (hw : w.toBC = τ_c) (hH : ∀ a, Ω.InsideFoldedHiding π₀ a → Ω'.InsideFoldedHiding π' a)
    (hN : Ω'.InsideFoldedNotHiding π' α₀ → α = none ∨ Ω.InsideFoldedNotHiding π₀ α₀) :
    Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, τ_c⟩ := by
  obtain ⟨b, v, v', hsrc, htgt⟩ := hb
  have hsrc₀ : Ω.bindings[π₀.pos]? = some (b, v) := by rw [hpos]; exact hsrc
  have hrP : Read v π₀.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd =>
        simp only [Env.lookup, hsrc₀, Option.map_some, Option.some.injEq] at hl
        subst hl
        exact hrd
  refine ⟨b, v, v', hsrc, htgt, π₀.projs, w, hrP, ?_, hw, fun a ha => ?_, fun hn => ?_⟩
  · cases b with
    | anon => exact .inl rfl
    | named x => exact .inr fun hv => hnv ⟨x, v, hsrc₀, hv⟩
  · obtain ⟨b', v'', h', ha'⟩ :=
      Env.insideFoldedHiding_iff_along.mp (hH a (Env.insideFoldedHiding_iff_along.mpr
        ⟨b, v, hsrc₀, ha⟩))
    rw [htgt, Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    exact ha'
  · rcases hN hn with h | h
    · exact .inl h
    · obtain ⟨x, v₀, h₀, hal⟩ := Env.insideFoldedNotHiding_iff_along.mp h
      rw [hsrc₀, Option.some.injEq, Prod.mk.injEq] at h₀
      obtain ⟨-, rfl⟩ := h₀
      exact .inr hal

/-- **Write-local `Env.KeptFrom`, off the write path** (`reports/bc3-w1-r3.md` task 2′): a borrow
    of the state a write at `π` reaches, at a position not strictly below `π` where the source has
    the same borrow, is kept from it: the write keeps the visibility, the folded ancestors hiding a
    lifetime and the live-form clause of every such position (`EnvWrite.visiblePath_iff`,
    `EnvWrite.insideFoldedHiding_iff`, `EnvWrite.insideFoldedNotHiding_iff`). -/
theorem EnvWrite.keptFrom_off {Ω Ω' : Env} {π q : Path} {nt : Value} (hw : EnvWrite Ω π nt Ω')
    (hq : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S))
    (hb : ∃ b v v', Ω.bindings[q.pos]? = some (b, v) ∧ Ω'.bindings[q.pos]? = some (b, v'))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hnv : ¬ Ω'.VisiblePath q) :
    Env.KeptFrom Ω Ω' q ⟨ℓ, α₀, α, τ_p_0, τ_p, w.toBC⟩ :=
  Env.KeptFrom.of_env rfl hb hr (fun h => hnv ((hw.visiblePath_iff q hq).mpr h)) rfl
    (fun _ h => (hw.insideFoldedHiding_iff q hq).mpr h)
    (fun h => .inr ((hw.insideFoldedNotHiding_iff q hq).mp h))

/-- **Write-local `Env.KeptFrom`, strictly below the written node**: a borrow below the node
    written at `π` is the source's at the same position when the new node has the old node's
    children along the path (`hread`) and the write transports the folded ancestors hiding a
    lifetime (`hH`) and back-transports the live-form clause (`hN`) there; `hinvis` is the
    invisibility of the source position. Instances: `Value.SameShape` (NORM,
    `EnvWrite.keptFrom_belowSameShape`) and `Value.SameFold` (LOWER,
    `EnvWrite.keptFrom_belowSameFold`, deleted in round m144A with its only user). -/
theorem EnvWrite.keptFrom_below {Ω Ω' : Env} {π : Path} {old nt : Value}
    (hr₀ : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω') {e : PathElem} {S : PathElems}
    (hread : ∀ {x : Value}, Read nt (e :: S) x → Read old (e :: S) x)
    (hH : ∀ a, Ω.InsideFoldedHiding (π ++ (e :: S)) a → Ω'.InsideFoldedHiding (π ++ (e :: S)) a)
    (hN : ∀ a, Ω'.InsideFoldedNotHiding (π ++ (e :: S)) a →
      Ω.InsideFoldedNotHiding (π ++ (e :: S)) a)
    (hb : ∃ b v v', Ω.bindings[π.pos]? = some (b, v) ∧ Ω'.bindings[π.pos]? = some (b, v'))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω' (π ++ (e :: S)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hinvis : ¬ Ω.VisiblePath (π ++ (e :: S))) :
    Env.KeptFrom Ω Ω' (π ++ (e :: S)) ⟨ℓ, α₀, α, τ_p_0, τ_p, w.toBC⟩ := by
  obtain ⟨u, hu, hus⟩ := EnvRead.split hr
  obtain rfl := EnvRead.det hu hw.read_written
  exact Env.KeptFrom.of_env rfl hb (EnvRead.append hr₀ (hread hus)) hinvis rfl hH
    (fun h => .inr (hN α₀ h))

/-- `EnvWrite.keptFrom_below` for a node written with the same shape (NORM's node:
    `Value.SameShape`; `EnvWrite.insideFoldedHiding_below`,
    `EnvWrite.insideFoldedNotHiding_below`). -/
theorem EnvWrite.keptFrom_belowSameShape {Ω Ω' : Env} {π : Path} {old nt : Value}
    (hr₀ : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω') (hs : old.SameShape nt) {e : PathElem}
    {S : PathElems}
    (hb : ∃ b v v', Ω.bindings[π.pos]? = some (b, v) ∧ Ω'.bindings[π.pos]? = some (b, v'))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω' (π ++ (e :: S)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hinvis : ¬ Ω.VisiblePath (π ++ (e :: S))) :
    Env.KeptFrom Ω Ω' (π ++ (e :: S)) ⟨ℓ, α₀, α, τ_p_0, τ_p, w.toBC⟩ :=
  EnvWrite.keptFrom_below hr₀ hw hs.read.mp
    (fun _ h => (hw.insideFoldedHiding_below hr₀ hs e S).mpr h)
    (fun _ h => hw.insideFoldedNotHiding_below hr₀ hs e S h) hb hr hinvis

/-- **Write-local `Env.KeptFrom`, below a ⊥ inserted over the written node** (WRAP's node): a
    borrow below the new `⊥` is the source's one `⊥` shallower, with its folded ancestors hiding a
    lifetime kept, and inside no folded value not hiding a lifetime
    (`EnvWrite.insertBot_back`). -/
theorem EnvWrite.keptFrom_insertBot {Ω Ω' : Env} {π : Path} {c : Value} {τ_b : BC.Ty}
    (hr₀ : EnvRead Ω π c) (hw : EnvWrite Ω π (.bot (some c) τ_b) Ω') {T' : PathElems}
    (hb : ∃ b v v', Ω.bindings[π.pos]? = some (b, v) ∧ Ω'.bindings[π.pos]? = some (b, v'))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω (π ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hinvis : ¬ Ω.VisiblePath (π ++ T')) :
    Env.KeptFrom Ω Ω' (π ++ (PathElem.bot :: T')) ⟨ℓ, α₀, α, τ_p_0, τ_p, w.toBC⟩ :=
  Env.KeptFrom.of_env (π₀ := π ++ T') rfl hb hr hinvis rfl
    (fun _ h => Call.EnvWrite.insideFoldedHiding_insertBot hr₀ hw h)
    (fun h => absurd h (Call.EnvWrite.not_insideFoldedNotHiding_insertBot hw T' α₀))

/-- The first residue row of a one-binding update of the binding `i` at the positions `C`
    (`Env.RetargetFacts.simInvariantKept`'s `hres`, first conjunct): the outer-class kill-steps of
    the residual invisible borrows with a non-hidden initial lifetime (round 57). -/
def Env.PassRows1 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) (i : Nat)
    (C : PathElems → Prop) : Prop :=
  ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w' : Value), π'.pos = i → C π'.projs → Ω'.OutsideCurFrame π' →
    EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → ¬ Ω'.VisiblePath π' →
    α₀ ∉ Ω'.hidden.toFinset →
    Env.RetargetResidual D Δ Γ Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ →
    (α₀ ∉ Γ.frozen → (¬ Ω'.InsideFoldedHidingChain π' α₀) →
      (α = none ∨ Ω'.InsideFoldedNotHiding π' α₀ →
          HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
        (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p)) ∧
    (∀ a, α = some a → a ∉ Ω'.hidden.toFinset → (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
      HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p)

/-- The second residue row (`hres`, second conjunct): the form of `outer_prot_forms` of the
    residual dead borrows with a hidden, protected, not frozen-reached initial lifetime. -/
def Env.PassRows2 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) (i : Nat)
    (C : PathElems → Prop) : Prop :=
  ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
    π'.pos = i → C π'.projs → Ω'.OutsideCurFrame π' →
    EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') → ¬ Ω'.VisiblePath π' →
    ¬ Ω'.InsideFoldedHidingChain π' α₀ → α₀ ∈ Ω'.hidden.toFinset → α₀ ∈ Env.prot Γ Ω' →
    α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω' →
    Env.RetargetResidual D Δ Γ Ω Ω' π' ⟨ℓ, α₀, none, τ_p_0, τ_p, w'.toBC⟩ →
    HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p

/-- The residue rows at the positions `C`: the two outer-class rows and (round m200B, plan K2 of
    `reports/bc3-wC-m193.md`) the kill-step rows `Env.PassRowsKS_m193C`, which
    `Env.RetargetFacts.simInvariantKept` reads for `Env.SimKitKS` of the target
    (`Env.SimKitKS.of_keptOne_m197A`) in place of the row `Env.SimKitOpen.subtypeRetargetKS`. -/
def Env.PassRowsAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) (i : Nat)
    (C : PathElems → Prop) : Prop :=
  Env.PassRows1 D Δ Γ Ω Ω' i C ∧ Env.PassRows2 D Δ Γ Ω Ω' i C ∧
    Env.PassRowsKS_m193C D Δ Γ Ω' i C

/-- The residue rows at the union of two sets of positions. -/
theorem Env.PassRowsAt.union {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {i : Nat} {C C₁ C₂ : PathElems → Prop} (hC : ∀ q, C q → C₁ q ∨ C₂ q)
    (h₁ : Env.PassRowsAt D Δ Γ Ω Ω' i C₁) (h₂ : Env.PassRowsAt D Δ Γ Ω Ω' i C₂) :
    Env.PassRowsAt D Δ Γ Ω Ω' i C :=
  ⟨fun π' ℓ α₀ α τ_p_0 τ_p w' hp hc => (hC _ hc).elim (h₁.1 π' ℓ α₀ α τ_p_0 τ_p w' hp)
      (h₂.1 π' ℓ α₀ α τ_p_0 τ_p w' hp),
    fun π' ℓ α₀ τ_p_0 τ_p w' hp hc => (hC _ hc).elim (h₁.2.1 π' ℓ α₀ τ_p_0 τ_p w' hp)
      (h₂.2.1 π' ℓ α₀ τ_p_0 τ_p w' hp),
    fun π' ℓ α₀ a τ_p_0 τ_p w' hp hc => (hC _ hc).elim (h₁.2.2 π' ℓ α₀ a τ_p_0 τ_p w' hp)
      (h₂.2.2 π' ℓ α₀ a τ_p_0 τ_p w' hp)⟩

/-- **`loans_landed` across a same-shape write at any binding** (round m12: NORM's view
    rewrite): a subject of the new binding is one of the old binding, whose landing carries over
    (`Value.LandSubjectAt.write_back_same_tuD`); the frame shape is kept. -/
theorem Env.LoansLanded.update_same_m12 {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out x n : Value} {W : PathElems} (h : Env.LoansLanded D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out) (hr : Read root W n)
    (hH₁ : Value.WalkHeadEqTuD n x) (hA₁ : Value.AnchorHeadEqTuD n x)
    (hH₂ : Value.WalkHeadEqTuD x n) (hA₂ : Value.AnchorHeadEqTuD x n)
    (hL : ∀ α₀, x.HardLoanAt [] α₀ → n.HardLoanAt [] α₀)
    (hS : ∀ α₀, x.SoftNode α₀ → n.SoftNode α₀)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Ω.update i out) := by
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r P α₀ hb hl hc
  have hc₀ : α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ α₀ ∉ Γ.frozen) := by
    rcases hc with hc | ⟨hj, hf⟩
    · exact .inl ((hH α₀).mp hc)
    · exact .inr ⟨hcur ▸ hj, hf⟩
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    obtain ⟨hl₀, hlift⟩ := Value.LandSubjectAt.write_back_same_tuD (E := Ω.update j out) hw hr
      hH₁ hA₁ hH₂ hA₂ (hL α₀) (hS α₀) hl
    exact hlift ((h j x' root P α₀ hget hl₀ hc₀).of_chain_kst (hC α₀))
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hl hc₀).of_chain_kst (hC α₀)


/-- **The stored-clause twin of `Env.LoansLanded.update_same_m12`** (round m98I, LL-HS/EC: the same proof for the
    bindings below the current frame). -/
theorem Env.LoansLandedOuter.update_same_m98I {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out x n : Value} {W : PathElems} (h : Env.LoansLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out) (hr : Read root W n)
    (hH₁ : Value.WalkHeadEqTuD n x) (hA₁ : Value.AnchorHeadEqTuD n x)
    (hH₂ : Value.WalkHeadEqTuD x n) (hA₂ : Value.AnchorHeadEqTuD x n)
    (hL : ∀ α₀, x.HardLoanAt [] α₀ → n.HardLoanAt [] α₀)
    (hS : ∀ α₀, x.SoftNode α₀ → n.SoftNode α₀)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Ω.update i out) := by
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r P α₀ hb hl hle hc
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have hc₀ : α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen := by
    rcases hc with hc | hf
    · exact .inl ((hH α₀).mp hc)
    · exact .inr hf
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    obtain ⟨hl₀, hlift⟩ := Value.LandSubjectAt.write_back_same_tuD (E := Ω.update j out) hw hr
      hH₁ hA₁ hH₂ hA₂ (hL α₀) (hS α₀) hl
    exact hlift ((h j x' root P α₀ hget hl₀ hle₀ hc₀).of_chain_kst (hC α₀))
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hl hle₀ hc₀).of_chain_kst (hC α₀)

/-- **The promise twin of `Env.LoansLandedOuter.update_same_m98I`** (round m203A, plan K4 of
    `reports/bc3-wC-m193.md`): `promise_landed` of the frames below the current one across a
    same-shape rewrite (both ways) of one binding, where a rewritten mutable borrow keeps its
    initial lifetime, promise and content and keeps its view or loses it (`hmb`: NORM, the lowering
    of policy P). A subject borrow of the target pulls back to one of the source
    (`Value.TCPBack_m55A.same`), whose view is the same or was lowered to `∅`; in the second case
    it is a subject of the source by its initial lifetime, the only disjunct of
    `Env.PromiseSubject` a view `∅` leaves. Other bindings: the source's clause, the chain kept. -/
theorem Env.PromiseLandedOuter.update_same_m203A {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {b : Binder} {root out x n : Value} {W : PathElems}
    (h : Env.PromiseLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out) (hr : Read root W n)
    (hH₁ : Value.WalkHeadEqTuD n x) (hA₁ : Value.AnchorHeadEqTuD n x)
    (hH₂ : Value.WalkHeadEqTuD x n) (hA₂ : Value.AnchorHeadEqTuD x n)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ α', n = .mutBorrow ℓ α₀ α' τ_p_0 τ_p w ∧ (α = α' ∨ α = none))
    (hL : ∀ α₀, x.HardLoanAt [] α₀ → n.HardLoanAt [] α₀)
    (hS : ∀ α₀, x.SoftNode α₀ → n.SoftNode α₀)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.PromiseLandedOuter D Γ (Ω.update i out) := by
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrd hle hsub hexp hl hc
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have hc₀ : a ∈ Ω.hidden ∨ a ∉ Γ.frozen := hc.imp (hH a).mp id
  /- the subject class of the source: same initial lifetime, the view kept or lowered to `∅` -/
  have hsub₀ : ∀ α', (α = α' ∨ α = none) → Env.PromiseSubject Γ Ω j α₀ α' := by
    intro α' hα
    rcases hsub with (h0 | ⟨b', rfl, hb'⟩) | ⟨-, h1 | ⟨b', rfl, hb'⟩⟩
    · exact .inl (.inl ((hH α₀).mp h0))
    · rcases hα with rfl | hα
      · exact .inl (.inr ⟨b', rfl, (hH b').mp hb'⟩)
      · cases hα
    · exact .inr ⟨hle₀, .inl h1⟩
    · rcases hα with rfl | hα
      · exact .inr ⟨hle₀, .inr ⟨b', rfl, hb'⟩⟩
      · cases hα
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    rcases Value.TCPBack_m55A.same (N := fun _ => False) hw hr hH₁ hA₁ hH₂ hA₂ hmb hL hS hC
        S ℓ α₀ α τ_p_0 τ_p w X a hrd hexp hl with
      hpl | ⟨S₀, ℓ', α', τ₁, τ₂, w₀, X₀, a₀, hrd₀, hα, hexp₀, hl₀, ha₀, htr⟩
    · exact hpl
    · obtain rfl : a₀ = a := ha₀.resolve_right id
      exact htr (h j x' root S₀ ℓ' α₀ α' τ₁ τ₂ w₀ X₀ a₀ hget hrd₀ hle₀ (hsub₀ α' hα) hexp₀ hl₀
        hc₀)
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrd hle₀ (hsub₀ α (.inl rfl)) hexp hl
      hc₀).of_chain_m55A hC

/-- **`loans_landed` across the write of a dead end at any binding** (round m10: the DEAD-RIGHT-F
    wrap): a subject of the new binding is landed (off every folded spine below the dead end) or
    is the old binding's subject, whose landing carries over
    (`Value.LandSubjectAt.write_back_deadEnd_tuD`); the frame shape is kept. -/
theorem Env.LoansLanded.update_deadEnd_m10 {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out x : Value} {W : PathElems} (h : Env.LoansLanded D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ α, ¬ x.LoanAt [] α)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hxs : ∀ α, ¬ x.SoftNode α := by intro _ h; simp [Value.SoftNode] at h) :
    Env.LoansLanded D Γ (Ω.update i out) := by
  obtain ⟨u, hr⟩ := Write.read_source_tuD hw
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r P α₀ hb hl hc
  have hc₀ : α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ α₀ ∉ Γ.frozen) := by
    rcases hc with hc | ⟨hj, hf⟩
    · exact .inl ((hH α₀).mp hc)
    · exact .inr ⟨hcur ▸ hj, hf⟩
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rcases Value.LandSubjectAt.write_back_deadEnd_tuD (E := Ω.update j out) hw hr hxS hxL hxs hl
      with hL | ⟨hl₀, hlift⟩
    · exact hL
    · cases b with
      | anon => exact absurd hb (by simp [])
      | named y =>
          exact hlift ((h j y root P α₀ hget hl₀ hc₀).of_chain_kst (hC α₀))
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hl hc₀).of_chain_kst (hC α₀)


/-- **The stored-clause twin of `Env.LoansLanded.update_deadEnd_m10`** (round m98I, LL-HS/EC: the same proof for the
    bindings below the current frame). -/
theorem Env.LoansLandedOuter.update_deadEnd_m98I {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out x : Value} {W : PathElems} (h : Env.LoansLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ α, ¬ x.LoanAt [] α)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hxs : ∀ α, ¬ x.SoftNode α := by intro _ h; simp [Value.SoftNode] at h) :
    Env.LoansLandedOuter D Γ (Ω.update i out) := by
  obtain ⟨u, hr⟩ := Write.read_source_tuD hw
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r P α₀ hb hl hle hc
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have hc₀ : α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen := by
    rcases hc with hc | hf
    · exact .inl ((hH α₀).mp hc)
    · exact .inr hf
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rcases Value.LandSubjectAt.write_back_deadEnd_tuD (E := Ω.update j out) hw hr hxS hxL hxs hl
      with hL | ⟨hl₀, hlift⟩
    · exact hL
    · cases b with
      | anon => exact absurd hb (by simp)
      | named y =>
          exact hlift ((h j y root P α₀ hget hl₀ hle₀ hc₀).of_chain_kst (hC α₀))
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hl hle₀ hc₀).of_chain_kst (hC α₀)

/-- **A landing subject after the write of a node no folded spine leaves** (round m14, the
    WRAP-V-F wrap): at the written position it is the written node's own subject; strictly below
    it, it is landed (off every folded spine); elsewhere it was a subject before, whose landing
    carries over. -/
theorem Value.LandSubjectAt.write_back_top_m14 {D : BC.DeclCtx} {E : Env}
    {root root' x u : Value} {W P : PathElems} {α₀ : Lifetime} (hw : Write root W x root')
    (hr : Read root W u) (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (h : root'.LandSubjectAt P α₀) :
    (P = W ∧ x.LandSubjectAt [] α₀) ∨ root'.LandedAt D E P α₀ ∨
      (root.LandSubjectAt P α₀ ∧ (root.LandedAt D E P α₀ → root'.LandedAt D E P α₀)) := by
  by_cases hWP : W <+: P
  · obtain ⟨T, rfl⟩ := hWP
    cases T with
    | nil =>
        obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD h
        rw [List.append_nil] at hrn ⊢
        obtain rfl := Read.det hrn hw.readback
        exact .inl ⟨rfl, hn⟩
    | cons e Y =>
        exact .inr (.inl (.inl fun hs => hxS e Y
          (((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2)))
  · exact .inr (.inr ⟨Value.LandSubjectAt.write_tuD h (Write.reverse_tuD hw hr) hWP,
      fun hl => hl.write_tuD hw hr hWP fun h => absurd h (Value.not_holds_of_noSpine_m284A hxS)⟩)

/-- **`loans_landed` across the write of a node no folded spine leaves** (round m14, the WRAP-V-F
    wrap), at any binding: as `Env.LoansLanded.update_deadEnd_m10`, the written node's own
    subjects being landed by `hxW`. -/
theorem Env.LoansLanded.update_top_m14 {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out x : Value} {W : PathElems} (h : Env.LoansLanded D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxW : ∀ a, x.LandSubjectAt [] a →
      (a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ i ∧ a ∉ Γ.frozen)) → out.LandedAt D Ω W a)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Ω.update i out) := by
  obtain ⟨u, hr⟩ := Write.read_source_tuD hw
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r P α₀ hb hl hc
  have hc₀ : α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ α₀ ∉ Γ.frozen) := by
    rcases hc with hc | ⟨hj, hf⟩
    · exact .inl ((hH α₀).mp hc)
    · exact .inr ⟨hcur ▸ hj, hf⟩
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rcases Value.LandSubjectAt.write_back_top_m14 (D := D) (E := Ω.update j out) hw hr hxS hl
      with ⟨rfl, hx⟩ | hL | ⟨hl₀, hlift⟩
    · exact (hxW α₀ hx hc₀).of_chain_kst (hC α₀)
    · exact hL
    · cases b with
      | anon => exact absurd hb (by simp [])
      | named y =>
          exact hlift ((h j y root P α₀ hget hl₀ hc₀).of_chain_kst (hC α₀))
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hl hc₀).of_chain_kst (hC α₀)


/-- **The stored-clause twin of `Env.LoansLanded.update_top_m14`** (round m98I, LL-HS/EC: the same proof for the
    bindings below the current frame). -/
theorem Env.LoansLandedOuter.update_top_m98I {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out x : Value} {W : PathElems} (h : Env.LoansLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxW : ∀ a, x.LandSubjectAt [] a → Ω.curFrame.bindings.length ≤ i →
      (a ∈ Ω.hidden ∨ a ∉ Γ.frozen) → out.LandedAt D Ω W a)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Ω.update i out) := by
  obtain ⟨u, hr⟩ := Write.read_source_tuD hw
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r P α₀ hb hl hle hc
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have hc₀ : α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen := by
    rcases hc with hc | hf
    · exact .inl ((hH α₀).mp hc)
    · exact .inr hf
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rcases Value.LandSubjectAt.write_back_top_m14 (D := D) (E := Ω.update j out) hw hr hxS hl
      with ⟨rfl, hx⟩ | hL | ⟨hl₀, hlift⟩
    · exact (hxW α₀ hx hle₀ hc₀).of_chain_kst (hC α₀)
    · exact hL
    · cases b with
      | anon => exact absurd hb (by simp)
      | named y =>
          exact hlift ((h j y root P α₀ hget hl₀ hle₀ hc₀).of_chain_kst (hC α₀))
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hl hle₀ hc₀).of_chain_kst (hC α₀)

/-- A hiding-chain fold strictly above the written position survives the write (round m14). -/
theorem Value.InsideFoldedHidingChainAlong.write_at_m14 {E : Env} {root root' x : Value}
    {W : PathElems} {α₀ : Lifetime} (h : root.InsideFoldedHidingChainAlong E W α₀)
    (hw : Write root W x root') : root'.InsideFoldedHidingChainAlong E W α₀ := by
  obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hW, hr, hη⟩ := h
  have hW₀ : ¬ W <+: Q := fun h' => by
    have := h'.length_le
    rw [hW, List.length_append, List.length_cons] at this
    omega
  obtain ⟨u', hru', hu'⟩ := Write.read_not_below_tuD hw hr hW₀
  rcases hu' with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hW, hru', hη⟩
  · obtain ⟨υs', rfl⟩ := Write.adt_fwd_tuD hwZ hZ
    exact ⟨Q, e, S, T, n, αs, τs, υs', ηs, ζ, φ, hW, hru', hη⟩

/-- **`sim_inv` across a retarget of one binding of the current frame** (round m144A, the
    current-frame branch of `Env.RetargetFacts.simInvariantKept`, on its own): the frames below are
    unchanged, so `outer_prot_forms`, the outer kill-step kit and the stored landing clauses are the
    source's (`Env.SimInvariant.outerShift_m98I`, kernel-checked as
    `Env.RetargetFacts.outerLanding_cur_m142DD`, `Tests/M142DDGlueScratch.lean`): neither the row
    `Env.SimKitOpen.subtypeRetarget` nor `subtypeRetargetKS` is used; F‴ₕ is `hfvf` (no default since
    round m272B: every caller supplies it). -/
theorem Env.RetargetFacts.curHiddenPinned2V_of_outer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.RetargetFacts D Δ Γ Ω Ω')
    (hp2V : Env.CurHiddenPinned2V Γ Ω) {i : Nat} (hi : Ω.curFrame.bindings.length ≤ i)
    (hrest : ∀ j, j ≠ i → Ω'.bindings[j]? = Ω.bindings[j]?) :
    Env.CurHiddenPinned2V Γ Ω' := by
  refine hp2V.transport ?_ (fun a ha => by rwa [h.hidden] at ha)
    (Env.prot_congr rfl h.hidden.symm h.bindings.anchors_eq.symm).subset
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnotcur hpin _
  have hlt : π.pos < Ω.curFrame.bindings.length := by
    unfold Env.OutsideCurFrame at hnotcur
    have := h.curLen
    omega
  have hne : π.pos ≠ i := by omega
  have hget : Ω'.bindings[π.pos]? = Ω.bindings[π.pos]? := hrest π.pos hne
  have hlk : Ω'.lookup π.pos = Ω.lookup π.pos := by simp [Env.lookup, hget]
  refine ⟨π, ℓ, α₀, τ_p_0, τ_p, w, ?_, fun ho => hnotcur (by unfold Env.OutsideCurFrame at ho ⊢; rw [h.curLen]; exact ho), ?_⟩
  · cases hr with
    | base hl hrd => exact .base (hlk ▸ hl) hrd
  · obtain ⟨x, root, hb, hal⟩ := hpin
    rw [hget] at hb
    refine ⟨x, root, hb, ?_⟩
    simpa only [Env.chain_congr h.hidden h.bindings.anchors_eq] using hal

theorem Env.RetargetFacts.simInvariantCur_m144A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.RetargetFacts D Δ Γ Ω Ω') (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {i : Nat} (hrest : ∀ j, j ≠ i → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hi : i < Ω.curFrame.bindings.length)
    (hfvf : Env.CoreSimInvariant D Δ Γ [] Ω' →
        Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [] Ω'))
    (hpin2V : Env.CurHiddenPinned2V Γ Ω') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hop : Env.OuterProtForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtForms
  have hA : Ω'.anchors = Ω.anchors := h.bindings.anchors_eq
  have hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]? :=
    fun j hj => hrest j fun he => by
      subst he
      omega
  have hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun a => by rw [h.hidden]
  have hA' : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hA]
  have hoF : Ω'.outFrames = Ω.outFrames := by
    obtain ⟨k, v, hk⟩ := h.upd
    subst hk
    exact Env.outFrames_update_of_rest_kst hi hrest
  /- `outer_prot_forms` and the kill-step kit: the outer bindings are unchanged; the stored
     landing clauses likewise (round m144A, `Env.SimInvariant.outerShift_m98I`, kernel-checked
     as `Env.RetargetFacts.outerLanding_cur_m142DD` in `Tests/M142DDGlueScratch.lean`: no row
     `Env.SimKitOpen.subtypeRetarget` at a current-frame retarget; `hllf` is not read here) -/
  have hshift : ∀ k, Ω'.bindings[k + Ω'.curFrame.bindings.length]? =
      Ω.bindings[k + Ω.curFrame.bindings.length]? := fun k => by
    rw [h.curLen]
    exact hrest _ (by omega)
  have hland := hinv.outerShift_m98I (held' := []) (Ω' := Ω') hshift hH
    (fun p hp => (hA' p).mpr hp)
  exact h.simInvariantOn hinv hrest (.of_curFrame h.curLen fun j hj =>
    (Finset.mem_singleton.mp hj) ▸ hi) (hop.of_outerSame h.curLen hout hH hA' h.upEq)
    (hp3f := fun _ => hland.1) (hplf := fun _ => hland.2)
    (hksf := fun _ => Env.SimKitKS.of_outerSame hinv h.curLen hout hH hA' h.upEq) (hfvf := hfvf)
    /- round m248B: `outer_unexposed` (a current-frame retarget) -/
    (houf := fun _ => hinv.outerUnexposed_outerSame_m248B h.curLen hout hA')
    /- round m354A: `outer_nf_syn` (outer bindings kept) -/
    (hnff := fun _ => hinv.outerNFSyn_outerSame_m354A h.curLen hout hH hA')
    (hmbf := fun _ => hinv.outerMbSyn_outerSame_m367B h.curLen hout hH hA')
    (hpin2V := hpin2V)

/-- **`sim_inv` across a retarget re-deriving one binding `i`, the borrows of `i` off the
    positions `C` being kept** (`hkept`): the outer-class kill-steps of a kept borrow transport
    (`RetargetedBindings.outerClass_of_keptFrom1`), those at `C` are `hres` (for the pass steps, the
    rows `Env.RetargetFacts.passCrossed_m144A`); both are vacuous in the current frame.
    `outer_prot_forms` likewise: a kept subject has the source's form
    (`Env.OuterProtForms.form_of_keptFrom`), a residual one at `C` is the second half of `hres`. -/
theorem Env.RetargetFacts.simInvariantKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.RetargetFacts D Δ Γ Ω Ω') (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {i : Nat} (hrest : ∀ j, j ≠ i → Ω'.bindings[j]? = Ω.bindings[j]?) (C : PathElems → Prop)
    (hkept : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value), π'.pos = i → ¬ C π'.projs →
      Ω'.OutsideCurFrame π' → EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ¬ Ω'.VisiblePath π' → Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩)
    (hres : Ω.curFrame.bindings.length ≤ i → Env.PassRowsAt D Δ Γ Ω Ω' i C)
    (hllf : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.LoansLandedOuter D Γ (Env.consAnonList [] Ω'))
    (hplf : Env.CoreSimInvariant D Δ Γ [] Ω' →
        Env.PromiseLandedOuter D Γ (Env.consAnonList [] Ω'))
    (hfvf : Env.CoreSimInvariant D Δ Γ [] Ω' →
        Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [] Ω'))
    /- round m248B: `outer_unexposed` of the target at an outer binding (no default since round
       m268B) -/
    (houf : Env.CoreSimInvariant D Δ Γ [] Ω' →
        Env.MembersUnexposed_m210C D Γ (Env.consAnonList [] Ω'))
    (hnff : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.OuterNFSyn_m349I Γ (Env.consAnonList [] Ω'))
    /- round m367B: `outer_mb_syn` of the target (no default) -/
    (hmbf : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.OuterMbSyn_m353I Γ (Env.consAnonList [] Ω'))
    (hpin2V : i < Ω.curFrame.bindings.length → Env.CurHiddenPinned2V Γ Ω') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hrest' : ∀ j ∉ ({i} : Finset Nat), Ω'.bindings[j]? = Ω.bindings[j]? :=
    fun j hj => hrest j fun he => hj (Finset.mem_singleton.mpr he)
  have hop : Env.OuterProtForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtForms
  have hA : Ω'.anchors = Ω.anchors := h.bindings.anchors_eq
  by_cases hi : i < Ω.curFrame.bindings.length
  · exact h.simInvariantCur_m144A hinv hrest hi (hfvf := hfvf) (hpin2V := hpin2V hi)
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω') := by
    rw [h.bindings.hctx_eq h.upEq]
    exact BC.Ctx.Le.refl _
  /- `outer_prot_forms`: a kept subject has the source's form, a residual one at `C` is the second
    half of `hres` -/
  have hdo : Env.OuterProtForms D Δ Γ Ω' :=
    h.bindings.outerProtForms_of_residualOn hD
      (fun p hp => UnfoldedClean.of_wellFormed hD (hwf.bindingsWf p hp))
      hinv.core.anonDroppable hop (fun a ha => h.hidden ▸ ha) h.curLen {i} hrest'
      (fun π' ℓ α₀ τ_p_0 τ_p w' hpos hr hex hout hnv hh hp hfz hkres => by
        have hpi : π'.pos = i := Finset.mem_singleton.mp hpos
        by_cases hC : C π'.projs
        · exact (hres (Nat.le_of_not_lt hi)).2.1 π' ℓ α₀ τ_p_0 τ_p w' hpi hC hout hr hnv hex hh hp
            hfz hkres
        · exact hop.form_of_keptFrom (fun a ha => h.hidden ▸ ha) hA hle h.curLen hex hout hh hp
            hfz (hkept π' ℓ α₀ none τ_p_0 τ_p w' hpi hC hout hr hnv)) h.upEq
  /- round m200B (plan K2): the kill-step kit of the target from the kept borrows and the
     kill-step rows at `C`, no row `Env.SimKitOpen.subtypeRetargetKS` -/
  refine h.simInvariantOn hinv hrest
    (fun π' ℓ α₀ α τ_p_0 τ_p w' hpos hout hr hnv hα₀ hkres => ?_) hdo
    (hp3f := hllf) (hplf := hplf) (hfvf := hfvf) (houf := houf) (hnff := hnff) (hmbf := hmbf)
    (hpin2V := h.curHiddenPinned2V_of_outer
      (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V) (Nat.le_of_not_lt hi) hrest)
    (hksf := fun _ => Env.SimKitKS.of_keptOne_m197A hinv hA h.hidden (h.bindings.hctx_eq h.upEq) h.curLen
      hrest C hkept (hres (Nat.le_of_not_lt hi)).2.2)
  have hpi : π'.pos = i := Finset.mem_singleton.mp hpos
  by_cases hC : C π'.projs
  · exact (hres (Nat.le_of_not_lt hi)).1 π' ℓ α₀ α τ_p_0 τ_p w' hpi hC hout hr hnv hα₀ hkres
  · exact RetargetedBindings.outerClass_of_keptFrom1 h.bindings hinv h.curLen hout hα₀
      (hkept π' ℓ α₀ α τ_p_0 τ_p w' hpi hC hout hr hnv) h.upEq

/-- **`Env.RetargetFacts.simInvariantKept` without the P3D and outer kill-step fields** (F6″ D6,
    `reports/bc3-design-f6b.md` §9.1): the state of the landing realization pass; no bridge. -/
theorem Env.RetargetFacts.simInvariantKeptNoP3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.RetargetFacts D Δ Γ Ω Ω') (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω)
    {i : Nat} (hrest : ∀ j, j ≠ i → Ω'.bindings[j]? = Ω.bindings[j]?) (C : PathElems → Prop)
    (hkept : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value), π'.pos = i → ¬ C π'.projs →
      Ω'.OutsideCurFrame π' → EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ¬ Ω'.VisiblePath π' → Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩)
    (hres : Ω.curFrame.bindings.length ≤ i → Env.PassRowsAt D Δ Γ Ω Ω' i C)
    (hpin2V : i < Ω.curFrame.bindings.length → Env.CurHiddenPinned2V Γ Ω') :
    Env.SimInvariantNoP3 D Δ Γ [] Ω' := by
  have hrest' : ∀ j ∉ ({i} : Finset Nat), Ω'.bindings[j]? = Ω.bindings[j]? :=
    fun j hj => hrest j fun he => hj (Finset.mem_singleton.mpr he)
  have hop : Env.OuterProtForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtForms
  have hA : Ω'.anchors = Ω.anchors := h.bindings.anchors_eq
  by_cases hi : i < Ω.curFrame.bindings.length
  · have hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]? :=
      fun j hj => hrest j fun he => by
        subst he
        omega
    have hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun a => by rw [h.hidden]
    have hA' : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hA]
    /- `outer_prot_forms`: the outer bindings are unchanged -/
    exact h.simInvariantOnNoP3 hinv hrest (.of_curFrame h.curLen fun j hj =>
      (Finset.mem_singleton.mp hj) ▸ hi) (hop.of_outerSame h.curLen hout hH hA' h.upEq)
      (hpin2V hi)
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω') := by
    rw [h.bindings.hctx_eq h.upEq]
    exact BC.Ctx.Le.refl _
  /- `outer_prot_forms`: a kept subject has the source's form, a residual one at `C` is the second
    half of `hres` -/
  have hdo : Env.OuterProtForms D Δ Γ Ω' :=
    h.bindings.outerProtForms_of_residualOn hD
      (fun p hp => UnfoldedClean.of_wellFormed hD (hwf.bindingsWf p hp))
      hinv.core.anonDroppable hop (fun a ha => h.hidden ▸ ha) h.curLen {i} hrest'
      (fun π' ℓ α₀ τ_p_0 τ_p w' hpos hr hex hout hnv hh hp hfz hkres => by
        have hpi : π'.pos = i := Finset.mem_singleton.mp hpos
        by_cases hC : C π'.projs
        · exact (hres (Nat.le_of_not_lt hi)).2.1 π' ℓ α₀ τ_p_0 τ_p w' hpi hC hout hr hnv hex hh hp
            hfz hkres
        · exact hop.form_of_keptFrom (fun a ha => h.hidden ▸ ha) hA hle h.curLen hex hout hh hp
            hfz (hkept π' ℓ α₀ none τ_p_0 τ_p w' hpi hC hout hr hnv)) h.upEq
  refine h.simInvariantOnNoP3 hinv hrest
    (fun π' ℓ α₀ α τ_p_0 τ_p w' hpos hout hr hnv hα₀ hkres => ?_) hdo
    (h.curHiddenPinned2V_of_outer
      (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V) (Nat.le_of_not_lt hi) hrest)
  have hpi : π'.pos = i := Finset.mem_singleton.mp hpos
  by_cases hC : C π'.projs
  · exact (hres (Nat.le_of_not_lt hi)).1 π' ℓ α₀ α τ_p_0 τ_p w' hpi hC hout hr hnv hα₀ hkres
  · exact RetargetedBindings.outerClass_of_keptFrom1 h.bindings hinv h.curLen hout hα₀
      (hkept π' ℓ α₀ α τ_p_0 τ_p w' hpi hC hout hr hnv) h.upEq


/-- The positions crossed by a write at `Pw`, the written position included: `q` is a prefix of
    `Pw`. The residue of the pass steps (`Env.RetargetFacts.passCrossed_m144A`). -/
def Env.PassCrossedAt (Pw q : PathElems) : Prop := ∃ S, Pw = q ++ S

/-- **The written node's rows are vacuous when it is not a mutable borrow** (WRAP's `⊥`, LOWER's
    folded value, the generic leaf's non-borrow node; round 57). -/
theorem Env.PassRowsAt.of_node {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {i : Nat} {Pw : PathElems} {u : Value} (hr : EnvRead Ω' ⟨i, Pw⟩ u)
    (hu : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.PassRowsAt D Δ Γ Ω Ω' i (· = Pw) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, q⟩ ℓ α₀ α τ_p_0 τ_p w' hp hc - hr'
    simp only at hp hc
    subst hp hc
    exact absurd (EnvRead.det hr' hr).symm (hu _ _ _ _ _ _)
  · rintro ⟨p, q⟩ ℓ α₀ τ_p_0 τ_p w' hp hc - hr'
    simp only at hp hc
    subst hp hc
    exact absurd (EnvRead.det hr' hr).symm (hu _ _ _ _ _ _)
  · rintro ⟨p, q⟩ ℓ α₀ a τ_p_0 τ_p w' hp hc - hr'
    simp only at hp hc
    subst hp hc
    exact absurd (EnvRead.det hr' hr).symm (hu _ _ _ _ _ _)

/-- **The written node's kill-step rows are vacuous when it is no mutable borrow with a view**
    (round m200B; NORM's normed borrow `MB(ℓ, α₀, ∅, …)`): both kill-step rows ask a borrow
    `MB(…, some a, …)`. -/
theorem Env.PassRowsKS_m193C.of_node_m200B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω' : Env} {i : Nat} {Pw : PathElems} {u : Value} (hr : EnvRead Ω' ⟨i, Pw⟩ u)
    (hu : ∀ ℓ α₀ a τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :
    Env.PassRowsKS_m193C D Δ Γ Ω' i (· = Pw) := by
  rintro ⟨p, q⟩ ℓ α₀ a τ_p_0 τ_p w' hp hc - hr'
  simp only at hp hc
  subst hp hc
  exact absurd (EnvRead.det hr' hr).symm (hu _ _ _ _ _ _)

/-- A path strictly below the field `e₀` of a folded value read at `Q` is invisible. -/
theorem Env.not_visiblePath_below_folded {Ω : Env} {i : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) {Q : PathElems} {T : String} {n : Nat}
    {αs : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (hK : Read root Q (.adt T n false αs τs vs ηs ζ φ))
    (e₀ : PathElem) (R : PathElems) : ¬ Ω.VisiblePath ⟨i, Q ++ e₀ :: R⟩ := by
  rintro ⟨y, v, hv, hvis⟩
  change Ω.bindings[i]? = _ at hv
  rw [hget, Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨-, rfl⟩ := hv
  exact Value.VisibleAlong.not_cross_folded hvis hK

/-- The binding of a one-binding update keeps its binder. -/
theorem Env.update_sameBinder {Ω : Env} {i : Nat} {b : BC.Binder} {root : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (out : Value) :
    ∃ b v v', Ω.bindings[i]? = some (b, v) ∧ (Ω.update i out).bindings[i]? = some (b, v') :=
  ⟨b, root, out, hget, by
    rw [Env.bindings_update Ω i out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1⟩

/-- The bindings other than `i` of a one-binding update are unchanged. -/
theorem Env.update_rest {Ω : Env} {i : Nat} {b : BC.Binder} {root : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (out : Value) :
    ∀ j, j ≠ i → (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj => by
  rw [Env.bindings_update Ω i out hget]
  exact List.getElem?_set_ne fun h => hj h.symm

/-- **The kept borrows of a one-binding pass write** (`reports/bc3-w1-r3.md` task 2′): the
    binding `i` of `Ω` is rewritten by a write at `Pw` (the node `u` becomes `u'`). Every borrow of
    `i` in the target at a position not crossed by `Pw` (`Env.PassCrossedAt`) is kept from the
    source: off the write path by `EnvWrite.keptFrom_off`, strictly below the written node by
    `hbelow`, which may instead leave the position to the residue `Cb`. -/
theorem Env.update_keptFrom_pass {Ω : Env} {i : Nat} {x : String} {root out : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) {Pw : PathElems} {u' : Value}
    (hw : Write root Pw u' out) (Cb : PathElems → Prop)
    (hbelow : ∀ (e : PathElem) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value), ¬ Cb (Pw ++ e :: S) →
      EnvRead (Ω.update i out) ⟨i, Pw ++ e :: S⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      Env.KeptFrom Ω (Ω.update i out) ⟨i, Pw ++ e :: S⟩ ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩) :
    ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w' : Value), π'.pos = i → ¬ (Env.PassCrossedAt Pw π'.projs ∨ Cb π'.projs) →
      (Ω.update i out).OutsideCurFrame π' →
      EnvRead (Ω.update i out) π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ¬ (Ω.update i out).VisiblePath π' →
      Env.KeptFrom Ω (Ω.update i out) π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ := by
  intro π' ℓ α₀ α τ_p_0 τ_p w' hpi hC _ hr hnv
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨i, Pw⟩ u' (Ω.update i out) := .base hl hw rfl
  obtain ⟨p, q⟩ := π'
  change p = i at hpi
  subst hpi
  have hb := Env.update_sameBinder hget out
  rcases EnvWrite.read_cases hew hr with ⟨hd, hrsrc⟩ | ⟨S, hS, hrS⟩ | ⟨S, hS, -, -⟩
  · refine EnvWrite.keptFrom_off hew (fun e S he => hd.1 ?_) hb hrsrc hnv
    rw [he]
    exact ⟨rfl, List.prefix_append _ _⟩
  · cases S with
    | nil =>
        refine absurd (.inl ⟨[], ?_⟩) hC
        have h' : q = Pw ++ [] := congrArg Path.projs hS
        simp [h']
    | cons e S =>
        have h' : q = Pw ++ e :: S := congrArg Path.projs hS
        subst h'
        exact hbelow e S ℓ α₀ α τ_p_0 τ_p w' (fun h => hC (.inr h)) hr
  · exact absurd (.inl ⟨S, congrArg Path.projs hS⟩) hC

/-- NORM's node keeps its shape: a mutable borrow whose current lifetime changes. -/
theorem Value.SameShape.mutBorrowView (ℓ : LoanId) (α₀ : Lifetime) (α β : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) :
    (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).SameShape (.mutBorrow ℓ α₀ β τ_p_0 τ_p w) where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  visible e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  upToFolded e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  notFolded _ _ _ _ _ _ _ _ := ⟨Value.noConfusion, Value.noConfusion⟩

/-- Proof-only (round m22): **the good-header gate of an outer DEAD-RIGHT-F step at a crossed
    borrow** (the pass twin of w3's `Env.DrStepGated_m20w3`): the mutable borrow read at `P₁` of the
    field `k` of the folded value read at `Q`, whose content the step rewrites (`f'` the new field),
    is in the good case (`Value.DrCrossGood_m19w3`) in every context `G ≥ Γ^Ω` where its old
    content is typed at its promise. -/
def Env.DrCrossGoodAt_m22 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (k : Nat) (f' : Value) (P₁ : PathElems) : Prop :=
  ∀ (c : Value) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w w' : Value), vs[k]? = some c → Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
    ∀ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Γ Ω) G → HasType D Δ G ∅ w τ_p →
    ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        Value.DrCrossGood_m19w3 D Δ (Env.hctx Γ Ω) G (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁ α

/-- Proof-only: **the header data of a P-RELAX** from `T<αs, τs>` to `T<αs', τs'>` (the existentials
    `ηs`, at index `Α` of `Γ`): BC Subtype-Adt's premises (variances), or a structure round trip
    (header subtyping and field-wise subtyping of the field types). (Moved here from
    `Reorg/FoldRelax.lean` in round m54C, for the row `relaxLanding`, deleted in round m144A.) -/
def Env.RelaxHeaderData (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (T : String) (T_d : BC.TypeDecl) (n : Nat) (αs αs' : List (Option Lifetime))
    (τs τs' : List BC.Ty) (ηs : List Lifetime) : Prop :=
  (∃ (hlen : αs.length = αs'.length) (hlenτ : τs.length = τs'.length),
    (∀ j (hj : j < αs.length), BC.LftComp Γ (T_d.lftVariance j) αs[j] (αs'[j]'(hlen ▸ hj))) ∧
    (∀ j (hj : j < τs.length), BC.SubtypeMV D Δ.toBC Γ (T_d.adtMode j .regular)
      (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
    (∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
    (∀ v ∈ τs', v.WellFormed D Δ.toBC)) ∨
  (∃ (hlen : αs.length = αs'.length) (hlenτ : τs.length = τs'.length),
    (∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
    (∀ v ∈ τs', v.WellFormed D Δ.toBC) ∧
    BC.Subtype D Δ.toBC Γ Α (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs'.map BC.LftVar.ofOpt) τs') ∧
    ∀ k (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      BC.Subtype D Δ.toBC Γ Α (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
        ((T_d.fieldTypesExists n αs' τs' (ηs.map some))[k]'(by
          simpa only [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hk)))

/-- Proof-only (round m144A): **the good-header gate at NORM's own node** (the m19 gate
    `Value.DrCrossGood_m19w3` at the normed borrow, with its new view `∅`, in `Γ^Ω`), for every
    declaration of the folded value's ADT. -/
def Env.NormNodeGate_m144A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (τs : List BC.Ty) (ηs : List Lifetime) (k : Nat) (f' : Value) (P : PathElems) : Prop :=
  ∀ T_d, D.HasTypeDecl T T_d →
    ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      Value.DrCrossGood_m19w3 D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f' (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
        P none

/-- Proof-only (round m172A, `reports/bc3-wC-m171.md` cp. 2.1): **zero crossing** — the write at
    `P` of the field value `f` crosses no mutable borrow of `f`. (Replaces round m169A's
    `Value.WrapSel_m169A`, whose second disjunct "the folded value is not deep below `⊥`" let an
    outer WRAP cross borrows.) -/
def Value.ZeroCross_m171C (f : Value) (P : PathElems) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), P = P₁ ++ .deref :: P₂ → ¬ Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)

/-- Proof-only (round m172A, G1 of `reports/bc3-wC-m171.md` cp. 2.2): **every position crossed by
    the write at `P` of the field `k` passes the m22 good-header gate** (`Env.DrCrossGoodAt_m22`).
    The guard of an outer DEAD-RIGHT-F and the first half of the guard of an outer NORM. -/
def Env.CrossAllGood_m171C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (k : Nat) (f' : Value)
    (P : PathElems) : Prop :=
  ∀ P₁ R, P = P₁ ++ R → R ≠ [] → Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁

/-- Proof-only (round m172A, G1 of `reports/bc3-wC-m171.md` cp. 2.2): **the guard of an outer
    NORM**: every crossed position gated (`Env.CrossAllGood_m171C`) and the node gate
    (`Env.NormNodeGate_m144A`). -/
def Env.NormGuard_m171C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (k : Nat) (f' : Value)
    (P : PathElems) : Prop :=
  Env.CrossAllGood_m171C D Δ Γ Ω root Q T n αs τs vs ηs k f' P ∧
    Env.NormNodeGate_m144A D Δ Γ Ω root Q T n αs τs ηs k f' P

/-- Zero crossing is the vacuous case of the crossing gate (round m172A, port of m171C's
    kernel-checked scratch lemma). -/
theorem Env.CrossAllGood_m171C.of_zeroCross {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {k : Nat} (hk : k < vs.length) {f' u : Value} {P : PathElems}
    (hz : vs[k].ZeroCross_m171C P) (hrN : Read vs[k] P u) :
    Env.CrossAllGood_m171C D Δ Γ Ω root Q T n αs τs vs ηs k f' P := by
  intro P₁ R hP hR c ℓ α₀ α τ_p_0 τ_p w _ hc hr _
  exfalso
  rw [List.getElem?_eq_getElem hk] at hc
  cases hc
  subst hP
  obtain ⟨m, hm, hmR⟩ := Read.split hrN
  cases Read.det hm hr
  cases R with
  | nil => exact hR rfl
  | cons e R' =>
      obtain ⟨c', hc', -⟩ := Read.cons_iff.mp hmR
      cases e with
      | deref => exact hz P₁ R' ℓ α₀ α τ_p_0 τ_p w rfl hr
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc'

/-- **The outer-class rows at the good crossings of an outer DEAD-RIGHT-F step** (round m22): a
    borrow crossed strictly above the written node, above the folded value `K` keeps its content's
    BC view (`K` is a content container), and inside `K`'s field, where the good-header gate holds,
    its new content is typed wherever the old one is (`Value.DrCrossGood_m19w3.hasType`); the rows
    of the old content are the source's (`RetargetedBindings.outerClass_of_keptFrom1`,
    `Env.OuterProtForms.form_of_keptFrom`, with `Env.KeptFrom` off the write path). -/
theorem Env.passRowsCrossGood_m22 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out : Value} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hf : Env.RetargetFacts D Δ Γ Ω (Ω.update i out))
    (hget : Ω.bindings[i]? = some (.named x, root)) {Q P : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {f' x₀ old : Value}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out)
    (hrN : Read vs[k] P old) (hwP : Write vs[k] P x₀ f')
    (hwf' : f'.toBC.WellFormed D Δ.toBC)
    (hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hTd : ∃ T_d, D.HasTypeDecl T T_d ∧
      k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    Env.PassRowsAt D Δ Γ Ω (Ω.update i out) i (fun q =>
      (Env.PassCrossedAt (Q ++ .field k :: P) q ∧ q ≠ Q ++ .field k :: P) ∧
        ¬ ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁ ∧
          ¬ Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁) := by
  have hD : D.WellFormed := by
    have h : Env.WellFormedAndLive D Δ Γ (Env.consAnonList [] Ω) := hinv.core.wellFormedAndLive
    exact h.declsWf
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hkc : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hrAll : Read root (Q ++ .field k :: P) old := hrK.append (.fieldAdt rfl hkc rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) x₀ out :=
    Write.append hrK (.fieldAdt rfl hkc rfl rfl hwP) hwK
  have hrev := Write.reverse_tuD hwAll hrAll
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ x₀ (Ω.update i out) := .base hl hwAll rfl
  have hb := Env.update_sameBinder hget out
  have hctxE : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := hf.bindings.hctx_eq
  have hleE : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ (Ω.update i out)) := by
    rw [hctxE]
    exact BC.Ctx.Le.refl _
  have hlu : (Ω.update i out).lookup i = some out := Env.lookup_update_self hl
  have hrK' : Read out Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    hwK.readback
  have hkc' : (vs.set k f')[k]? = some f' := List.getElem?_set_self hk
  /- the common part: a crossed borrow of the target, the source's at the same position, and the
     transfer of its content's typings -/
  have key : ∀ (q : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value),
      ((Env.PassCrossedAt (Q ++ .field k :: P) q ∧ q ≠ Q ++ .field k :: P) ∧
        ¬ ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁ ∧
          ¬ Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁) →
      Read out q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ∃ w, EnvRead Ω ⟨i, q⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ∀ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Γ Ω) G → HasType D Δ G ∅ w τ_p →
          HasType D Δ G ∅ w' τ_p := by
    intro q ℓ α₀ α τ_p_0 τ_p w' ⟨⟨⟨S, hS⟩, hne⟩, hgood⟩ hrq
    have hnot : ¬ (Q ++ .field k :: P) <+: q := fun ⟨Z, hZ⟩ => hne (by
      have h1 := congrArg List.length hZ
      have h2 := congrArg List.length hS
      simp only [List.length_append] at h1 h2
      have hZ0 : Z = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hZ0
      simpa using hZ.symm)
    obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hrev hrq hnot
    obtain ⟨w, rfl⟩ : ∃ w, n' = .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
      rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact ⟨w', rfl⟩
      · exact Write.mutBorrow_fwd_tuD hwZ hZ
    refine ⟨w, .base hl hrn', fun G hG hold => ?_⟩
    -- inside the field `k`, or above the folded value
    by_cases hin : ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁
    · obtain ⟨P₁, R, hPR, hR, rfl⟩ := hin
      have hgate : Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁ :=
        Classical.byContradiction fun hng => hgood ⟨P₁, R, hPR, hR, rfl, hng⟩
      have hr₁ : Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
        have h₁ := Read.down_m18 hrK hrn'
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h₁
        simp only [Value.childAt, hkc, Option.some.injEq] at hc
        subst hc
        exact hcr
      have hr₂ : Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
        have h₁ := Read.down_m18 hrK' hrq
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h₁
        simp only [Value.childAt, hkc', Option.some.injEq] at hc
        subst hc
        exact hcr
      obtain ⟨T_d, hT, hk'⟩ := hTd
      exact (hgate vs[k] ℓ α₀ α τ_p_0 τ_p w w' hkc hr₁ hr₂ G hG hold T_d hT hk').hasType hD hG
        hwf' (hre T_d hT hk') hr₂
    · -- above the folded value: the content's view is kept
      have hqQ : q <+: Q := by
        obtain ⟨S', hS'⟩ : q <+: Q ++ .field k :: P := ⟨S, hS.symm⟩
        rcases List.prefix_or_prefix_of_prefix ⟨S, hS.symm⟩ (List.prefix_append Q (.field k :: P))
          with h₁ | ⟨Z, hZ⟩
        · exact h₁
        · exfalso
          cases Z with
          | nil =>
              simp only [List.append_nil] at hZ
              subst hZ
              cases Read.det hrq hrK'
          | cons e Z =>
              have h₂ : Q ++ e :: Z <+: Q ++ .field k :: P := ⟨S', by rw [hZ]; exact hS'⟩
              obtain ⟨rfl, hZP⟩ := List.cons_prefix_cons.mp ((List.prefix_append_right_inj Q).mp h₂)
              obtain ⟨R, hR⟩ := hZP
              refine hin ⟨Z, R, hR.symm, fun hR0 => ?_, hZ.symm⟩
              subst hR0
              simp only [List.append_nil] at hR
              subst hR
              exact hne hZ.symm
      obtain ⟨Z, rfl⟩ := hqQ
      cases Z with
      | nil =>
          rw [List.append_nil] at hrK'
          cases Read.det hrq hrK'
      | cons e Z =>
      have hwe : Write root (q ++ e :: Z ++ [.field k]) f' out :=
        Write.append hrK (.fieldAdt rfl hkc rfl rfl (.base rfl rfl)) hwK
      obtain ⟨n₁, out₁, hr₁, hw₁, hw₂⟩ := Write.split (by simpa [List.append_assoc] using hwe)
      obtain rfl := Read.det hr₁ hrn'
      obtain rfl := Read.det hw₂.readback hrq
      have hrKq : Read (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (e :: Z)
          (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) := Read.down_m18 hrn' hrK
      have hto := Write.toBC_through hw₁ hrKq (by simp [Value.IsContentContainer])
      simp only [Value.toBC, BC.Ty.mutBorrow.injEq] at hto
      unfold HasType at hold ⊢
      rw [hto.2.2]
      exact hold
  refine ⟨?_, ?_, ?_⟩
  · intro π' ℓ α₀ α τ_p_0 τ_p w' hpi hC hout hr hnv hα₀ _
    obtain ⟨p, q⟩ := π'
    change p = i at hpi
    subst hpi
    have hrq : Read out q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
      cases hr with
      | base hl' hrd =>
          rw [hlu] at hl'
          cases hl'
          exact hrd
    obtain ⟨w, hrw, htr⟩ := key q ℓ α₀ α τ_p_0 τ_p w' hC hrq
    have hkept : Env.KeptFrom Ω (Ω.update p out) ⟨p, q⟩ ⟨ℓ, α₀, α, τ_p_0, τ_p, w.toBC⟩ :=
      EnvWrite.keptFrom_off hew (fun e S he => by
        have h₁ := congrArg Path.projs he
        change q = (Q ++ .field k :: P) ++ e :: S at h₁
        exact hC.1.2 (by
          obtain ⟨⟨S', hS'⟩, -⟩ := hC.1
          have h₂ := congrArg List.length h₁
          have h₃ := congrArg List.length hS'
          simp only [List.length_append, List.length_cons] at h₂ h₃
          omega)) hb hrw hnv
    have hrows := RetargetedBindings.outerClass_of_keptFrom1 (w' := w) hf.bindings hinv
      hf.curLen hout hα₀ hkept
    rw [hctxE] at hrows ⊢
    refine ⟨fun hfr hex => ⟨fun h' => htr _ (BC.Ctx.Le.refl _) ((hrows.1 hfr hex).1 h'),
      fun h' => htr _ (BC.Ctx.Le.kill_self _ _) ((hrows.1 hfr hex).2 h')⟩,
      fun a ha hah hfr => htr _ (BC.Ctx.Le.kill_self _ _) (hrows.2 a ha hah hfr)⟩
  · intro π' ℓ α₀ τ_p_0 τ_p w' hpi hC hout hr hnv hex hh hp hfz _
    obtain ⟨p, q⟩ := π'
    change p = i at hpi
    subst hpi
    have hrq : Read out q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') := by
      cases hr with
      | base hl' hrd =>
          rw [hlu] at hl'
          cases hl'
          exact hrd
    obtain ⟨w, hrw, htr⟩ := key q ℓ α₀ none τ_p_0 τ_p w' hC hrq
    have hkept : Env.KeptFrom Ω (Ω.update p out) ⟨p, q⟩ ⟨ℓ, α₀, none, τ_p_0, τ_p, w.toBC⟩ :=
      EnvWrite.keptFrom_off hew (fun e S he => by
        have h₁ := congrArg Path.projs he
        change q = (Q ++ .field k :: P) ++ e :: S at h₁
        exact hC.1.2 (by
          obtain ⟨⟨S', hS'⟩, -⟩ := hC.1
          have h₂ := congrArg List.length h₁
          have h₃ := congrArg List.length hS'
          simp only [List.length_append, List.length_cons] at h₂ h₃
          omega)) hb hrw hnv
    have hop : Env.OuterProtForms D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerProtForms
    have hform := hop.form_of_keptFrom (w' := w) (fun a ha => hf.hidden ▸ ha)
      hf.bindings.anchors_eq hleE hf.curLen hex hout hh hp hfz hkept
    rw [hctxE] at hform ⊢
    exact htr _ (BC.Ctx.Le.refl _) hform
  · /- round m200B (plan K2): the kill-step rows, by the source's kill-step kit at the same
       borrow (`Env.OuterProtKillForms.form_of_keptFrom_m193C`,
       `Env.FksViewKillProt.form_of_keptFrom_m193C`) and the same transfer `key` -/
    intro π' ℓ α₀ a τ_p_0 τ_p w' hpi hC hout hr hnv
    obtain ⟨p, q⟩ := π'
    change p = i at hpi
    subst hpi
    have hrq : Read out q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
      cases hr with
      | base hl' hrd =>
          rw [hlu] at hl'
          cases hl'
          exact hrd
    obtain ⟨w, hrw, htr⟩ := key q ℓ α₀ (some a) τ_p_0 τ_p w' hC hrq
    have hkept : Env.KeptFrom Ω (Ω.update p out) ⟨p, q⟩ ⟨ℓ, α₀, some a, τ_p_0, τ_p, w.toBC⟩ :=
      EnvWrite.keptFrom_off hew (fun e S he => by
        have h₁ := congrArg Path.projs he
        change q = (Q ++ .field k :: P) ++ e :: S at h₁
        exact hC.1.2 (by
          obtain ⟨⟨S', hS'⟩, -⟩ := hC.1
          have h₂ := congrArg List.length h₁
          have h₃ := congrArg List.length hS'
          simp only [List.length_append, List.length_cons] at h₂ h₃
          omega)) hb hrw hnv
    have hok : Env.OuterProtKillForms D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerProtKillForms
    have hvk : Env.FksViewKillProt D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt
    have hokH : Env.OuterProtKillFormsH_m281I D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerProtKillFormsH
    have hH : ∀ a, a ∈ (Ω.update p out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hf.hidden]
    refine ⟨fun hh hex hp hfz => ?_, fun hh hah haf => ?_, fun ha hp hfz hne => ?_⟩
    · have hform := hok.form_of_keptFrom_m193C (w' := w) hH hf.bindings.anchors_eq hleE hf.curLen
        hex hout hh hp hfz hkept
      rw [hctxE] at hform ⊢
      exact htr _ (BC.Ctx.Le.kill_self _ _) hform
    · have hform := hvk.form_of_keptFrom_m193C (w' := w) hH hleE hf.curLen
        hout hh hah haf hkept
      rw [hctxE] at hform ⊢
      exact htr _ (BC.Ctx.Le.kill_self _ _) hform
    · have hform := hokH.form_of_keptFrom_m287A (w' := w) hH hf.bindings.anchors_eq hleE
        hf.curLen hout ha hp hfz hne hkept
      rw [hctxE] at hform ⊢
      exact htr _ (BC.Ctx.Le.kill_self _ _) hform

/-! ### Round 8c: the WRAP inside a fold of activated content (round m182B) -/

/-- The residue rows at a set of positions hold at every smaller set. -/
theorem Env.PassRowsAt.mono_m182B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {i : Nat} {C C' : PathElems → Prop} (hC : ∀ q, C q → C' q)
    (h : Env.PassRowsAt D Δ Γ Ω Ω' i C') : Env.PassRowsAt D Δ Γ Ω Ω' i C :=
  Env.PassRowsAt.union (C₁ := C') (C₂ := C') (fun q hq => .inl (hC q hq)) h h

/-- A position inside a folded value not hiding `α₀` is visible up to folded values. -/
theorem Env.InsideFoldedNotHiding.visibleUpToFolded_m182B {Ω : Env} {π : Path} {α₀ : Lifetime}
    (h : Ω.InsideFoldedNotHiding π α₀) : Ω.VisiblePathUpToFolded π := by
  obtain ⟨π_f, k, S, Tau, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hproj, ⟨y, v, hb, hv⟩, hr, -, hυ,
    hS⟩ := h
  have hrd : Read v π_f.projs (.adt Tau n false αs τs υs ηs ζ φ) := by
    cases hr with
    | base hl hrd =>
        have hl' : Ω.lookup π_f.pos = some v := by simp [Env.lookup, hb]
        rw [hl'] at hl
        cases hl
        exact hrd
  refine ⟨y, v, hpos ▸ hb, ?_⟩
  rw [hproj, Read.visibleAlongUpToFolded_append hrd]
  exact ⟨hv, ⟨υ, hυ, hS.upToFolded⟩⟩

/-- Proof-only (round m182B, m179C's (K′), `reports/bc3-wC-m179.md` cp. 5.4): **what the stored
    rows owe at a crossed borrow below an activated node** — it is LIVE, its initial lifetime is
    not hidden, and it keeps its two kill-step typings (at its initial lifetime and at its view)
    across the write `f ↦ f'`. The unkilled ("full") form is NOT asked: it is owed only at a dead
    borrow, at a position visible up to folded values (none below an activated node), or at a
    hidden unprotected `α₀` on a revealable path (excluded by `α₀ ∉ Ω.hidden`). m176C's premise
    "`Env.ActCrossKeptT_m131A` on the field" also asks the unkilled context and is FALSE at KFF's
    `X1` (m165C `kff_wrapM2_X1_fullForm_fails`). -/
def Env.CrossKilledKept_m179C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (f f' : Value) (P : PathElems) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w w' : Value), P = P₁ ++ .deref :: P₂ →
    Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
    α₀ ∉ Ω.hidden ∧ (∃ a, α = some a) ∧
      (HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w' τ_p) ∧
      ∀ a, α = some a → HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w' τ_p

/-- Proof-only (round m182B, m179C's statement `Env.PassRowsActFoldKept_m179C_stmt`, cp. 5.4):
    **the stored-rows half of the A2 step** — for a `⊥`-wrap inside the field `k` of a folded value
    `K` read at `Q`, `K` not visible up to folded values (below an activated node), under (K′),
    the outer rows hold at every crossed position. Proved: `Env.passRowsActFoldKept_m182B`. -/
def Env.PassRowsActFoldKept_m179C_stmt (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String} {root out : Value},
    Env.SimInvariant D Δ Γ [] Ω → Env.RetargetFacts D Δ Γ Ω (Ω.update i out) →
    Ω.bindings[i]? = some (.named x, root) →
    ∀ {Q P : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
      (_ : k < vs.length) {f' c : Value} {τ_b : BC.Ty},
      Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) →
      Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out →
      Read vs[k] P c → Write vs[k] P (.bot (some c) τ_b) f' →
      ¬ root.VisibleAlongUpToFolded Q →
      Env.CrossKilledKept_m179C D Δ Γ Ω vs[k] f' P →
      Env.PassRowsAt D Δ Γ Ω (Ω.update i out) i (fun q =>
        Env.PassCrossedAt (Q ++ .field k :: P) q ∧ q ≠ Q ++ .field k :: P)

/-! ### The owed class of a crossed mutable borrow (round m192B; port of m187I's kernel-checked
    `Tests/M187IOwedScratch.lean`, `reports/bc3-wI-m187.md` cp. 2) -/

section OwedClass_m192B

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The stored owed class** at the borrow `(α₀, α)` read at `π` of `Ω`, in the context `Γ`:
    `b = none` is the full form (typing in `Γ^Ω`), `b = some β` the kill-step form in
    `(Γ^Ω).kill β`. One disjunct per stored conjunct: `frozen_kill_steps` 1 (full / kill at `α₀`),
    `frozen_kill_steps` 2 (outer view), `fks_view_hid`, `Env.FksViewKillProt`,
    `outer_prot_forms` (dead half / live half), and (round m287A, `reports/bc3-wC-m283.md`
    correction 5) P2-K-H (`Env.OuterProtKillFormsH_m281I`, at the view). -/
def Env.OwStored_m187I (Γ : BC.LftCtx) (Ω : Env) (π : Path) (α₀ : Lifetime)
    (α : Option Lifetime) (b : Option Lifetime) : Prop :=
  ¬ Ω.VisiblePath π ∧
    (((α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
          (Ω.OutsideCurFrame π ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) ∧
        ¬ Ω.InsideFoldedHidingChain π α₀ ∧
        ((b = none ∧ (α = none ∨ Ω.InsideFoldedNotHiding π α₀ ∨
            (α₀ ∈ Ω.hidden.toFinset ∧ Ω.RevealablePath π))) ∨
          (b = some α₀ ∧ α ≠ none))) ∨
      (∃ a, α = some a ∧ b = some a ∧ Ω.OutsideCurFrame π ∧ α₀ ∉ Ω.hidden.toFinset ∧
        a ∉ Ω.hidden.toFinset ∧ (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen)) ∨
      (∃ a, α = some a ∧ b = some a ∧ a ≠ α₀ ∧
        ((α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain π α₀) ∨
          (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain π a))) ∨
      (∃ a, α = some a ∧ b = some a ∧ Ω.OutsideCurFrame π ∧ α₀ ∈ Ω.hidden.toFinset ∧
        a ∉ Ω.hidden.toFinset ∧ a ∉ Γ.frozen) ∨
      (¬ Ω.InsideFoldedHidingChain π α₀ ∧ Ω.OutsideCurFrame π ∧ α₀ ∈ Ω.hidden.toFinset ∧
        α₀ ∈ Env.prot Γ Ω ∧ α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω ∧
        ((α = none ∧ b = none) ∨ (α ≠ none ∧ b = some α₀))) ∨
      (∃ a, α = some a ∧ b = some a ∧ Ω.OutsideCurFrame π ∧ a ∈ Ω.hidden.toFinset ∧
        a ∈ Env.prot Γ Ω ∧ a ∉ Env.frz Γ Ω ∧ a ≠ α₀))

/-- **The stored invariant types every borrow at its stored owed class** (so `Ow` asks nothing
    that is not stored). -/
theorem Env.SimInvariant.typed_of_owStored_m187I {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) {b : Option Lifetime}
    (hO : Env.OwStored_m187I Γ Ω π α₀ α b) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p := by
  have hfks : Env.FrozenKillStepsV2 D Δ Γ Ω := by
    have := h.frozenKillSteps2
    simp only [Env.consAnonList_nil] at this
    exact And.left this
  have hvh : Env.FksViewHidUnprot_m112D D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using h.fksViewHidUnprot
  have hvk : Env.FksViewKillProt D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using h.fksViewKillProt
  have hop : Env.OuterProtForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using h.outerProtForms
  have hok : Env.OuterProtKillForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using h.outerProtKillForms
  have hokH : Env.OuterProtKillFormsH_m281I D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using h.outerProtKillFormsH
  obtain ⟨hnv, hO⟩ := hO
  obtain ⟨hf1, hf2⟩ := hfks
  rcases hO with ⟨hc, hex, hb⟩ | ⟨a, rfl, rfl, hout, hnh, hnha, hfr⟩ | ⟨a, rfl, rfl, hne, hnp⟩ |
    ⟨a, rfl, rfl, hout, hh, hah, haf⟩ | ⟨hex, hout, hh, hp, hfz, hb⟩ |
    ⟨a, rfl, rfl, hout, ha, hp, hfz, hne⟩
  · obtain ⟨h₁, h₂⟩ := hf1 π ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hc, hex⟩
    rcases hb with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
    · exact h₁ hl
    · exact h₂ hl
  · exact hf2 π ℓ α₀ a τ_p_0 τ_p w ⟨hr, hnv, hout, hnh, hnha, hfr⟩
  · exact hvh π ℓ α₀ a τ_p_0 τ_p w hr hnv hne hnp
  · exact hvk π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hh hah haf
  · rcases hb with ⟨rfl, rfl⟩ | ⟨hl, rfl⟩
    · exact hop π ℓ α₀ τ_p_0 τ_p w hr hex hout hnv hh hp hfz
    · obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hl
      exact hok π ℓ α₀ a τ_p_0 τ_p w hr hex hout hnv hh hp hfz
  · exact hokH π ℓ α₀ a τ_p_0 τ_p w hr hout hnv ha hp hfz hne

/-- **Exactness**: typing at the stored owed class IS the six stored conjuncts (FKS v2, both
    conjuncts; `fks_view_hid`; `Env.FksViewKillProt`; both halves of `outer_prot_forms`; P2-K-H,
    round m287A). -/
theorem Env.owStored_exact_m187I {Γ : BC.LftCtx} {Ω : Env}
    (h : ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value) (b : Option Lifetime), EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Env.OwStored_m187I Γ Ω π α₀ α b → HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) :
    Env.FrozenKillStepsV2 D Δ Γ Ω ∧ Env.FksViewHidUnprot_m112D D Δ Γ Ω ∧
      Env.FksViewKillProt D Δ Γ Ω ∧ Env.OuterProtForms D Δ Γ Ω ∧
      Env.OuterProtKillForms D Δ Γ Ω ∧ Env.OuterProtKillFormsH_m281I D Δ Γ Ω := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro π ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hc, hex⟩
    exact ⟨fun hl => h π ℓ α₀ α τ_p_0 τ_p w none hr ⟨hnv, .inl ⟨hc, hex, .inl ⟨rfl, hl⟩⟩⟩,
      fun hl => h π ℓ α₀ α τ_p_0 τ_p w (some α₀) hr ⟨hnv, .inl ⟨hc, hex, .inr ⟨rfl, hl⟩⟩⟩⟩
  · rintro π ℓ α₀ a τ_p_0 τ_p w ⟨hr, hnv, hout, hnh, hnha, hfr⟩
    exact h π ℓ α₀ (some a) τ_p_0 τ_p w (some a) hr
      ⟨hnv, .inr (.inl ⟨a, rfl, rfl, hout, hnh, hnha, hfr⟩)⟩
  · intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hne hnp
    exact h π ℓ α₀ (some a) τ_p_0 τ_p w (some a) hr
      ⟨hnv, .inr (.inr (.inl ⟨a, rfl, rfl, hne, hnp⟩))⟩
  · intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hh hah haf
    exact h π ℓ α₀ (some a) τ_p_0 τ_p w (some a) hr
      ⟨hnv, .inr (.inr (.inr (.inl ⟨a, rfl, rfl, hout, hh, hah, haf⟩)))⟩
  · intro π ℓ α₀ τ_p_0 τ_p w hr hex hout hnv hh hp hfz
    exact h π ℓ α₀ none τ_p_0 τ_p w none hr
      ⟨hnv, .inr (.inr (.inr (.inr (.inl ⟨hex, hout, hh, hp, hfz, .inl ⟨rfl, rfl⟩⟩))))⟩
  · intro π ℓ α₀ a τ_p_0 τ_p w hr hex hout hnv hh hp hfz
    exact h π ℓ α₀ (some a) τ_p_0 τ_p w (some α₀) hr
      ⟨hnv, .inr (.inr (.inr (.inr (.inl ⟨hex, hout, hh, hp, hfz, .inr ⟨by simp, rfl⟩⟩))))⟩
  · intro π ℓ α₀ a τ_p_0 τ_p w hr hout hnv ha hp hfz hne
    exact h π ℓ α₀ (some a) τ_p_0 τ_p w (some a) hr
      ⟨hnv, .inr (.inr (.inr (.inr (.inr ⟨a, rfl, rfl, hout, ha, hp, hfz, hne⟩))))⟩

/-- **The shape of the class** (an upper bound with no gate): a live borrow owes its two
    kill-step forms; the full form is owed only at a dead borrow, inside a folded value not hiding
    `α₀` (visible up to folded values), or at a hidden `α₀` on a revealable path. -/
def Env.OwShape_m187I (Ω : Env) (π : Path) (α₀ : Lifetime) (α : Option Lifetime)
    (b : Option Lifetime) : Prop :=
  (b = none ∧ (α = none ∨ Ω.InsideFoldedNotHiding π α₀ ∨
      (α₀ ∈ Ω.hidden.toFinset ∧ Ω.RevealablePath π))) ∨
    (α ≠ none ∧ (b = some α₀ ∨ b = α))

theorem Env.OwStored_m187I.shape {Γ : BC.LftCtx} {Ω : Env} {π : Path} {α₀ : Lifetime}
    {α b : Option Lifetime} (h : Env.OwStored_m187I Γ Ω π α₀ α b) :
    Env.OwShape_m187I Ω π α₀ α b := by
  obtain ⟨-, h⟩ := h
  rcases h with ⟨-, -, hb⟩ | ⟨a, rfl, rfl, -⟩ | ⟨a, rfl, rfl, -⟩ | ⟨a, rfl, rfl, -⟩ |
    ⟨-, -, -, -, -, hb⟩ | ⟨a, rfl, rfl, -⟩
  · rcases hb with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
    · exact .inl ⟨rfl, hl⟩
    · exact .inr ⟨hl, .inl rfl⟩
  · exact .inr ⟨by simp, .inr rfl⟩
  · exact .inr ⟨by simp, .inr rfl⟩
  · exact .inr ⟨by simp, .inr rfl⟩
  · rcases hb with ⟨rfl, rfl⟩ | ⟨hl, rfl⟩
    · exact .inl ⟨rfl, .inl rfl⟩
    · exact .inr ⟨hl, .inl rfl⟩
  · exact .inr ⟨by simp, .inr rfl⟩

/-- m179C's (K′) class (m184I's `Env.OwKill_m184I`). -/
def Env.OwKill_m187I (α₀ : Lifetime) (α : Option Lifetime) (b : Option Lifetime) : Prop :=
  b = some α₀ ∨ (b = α ∧ ∃ a, α = some a)

/-- **Where the owed class is the kill class**: a LIVE borrow whose position is inside no folded
    value not hiding `α₀`, and whose `α₀` is not hidden (a revealed or frozen lifetime below an
    activated node, or in a fold that is not visible up to folded values): only the two kill-step
    forms are owed. This is (K′) of `Env.WrapGuardA_m182B`. -/
theorem Env.OwStored_m187I.kill_of_live {Γ : BC.LftCtx} {Ω : Env} {π : Path} {α₀ a : Lifetime}
    {b : Option Lifetime} (h : Env.OwStored_m187I Γ Ω π α₀ (some a) b)
    (hnh : ¬ Ω.InsideFoldedNotHiding π α₀) (hh : α₀ ∉ Ω.hidden.toFinset) :
    Env.OwKill_m187I α₀ (some a) b := by
  rcases h.shape with ⟨-, hl | hl | ⟨hl, -⟩⟩ | ⟨-, hb | hb⟩
  · cases hl
  · exact absurd hl hnh
  · exact absurd hl hh
  · exact .inl hb
  · exact .inr ⟨hb, a, rfl⟩

/-- **Nothing is stored at a frozen borrow with a non-hidden initial lifetime**, live or dead
    (KFFC's collapsed `X1`, m179C's three-frame borrow): the stored class is empty; only the carry
    can owe it. -/
theorem Env.OwStored_m187I.not_frozen {Γ : BC.LftCtx} {Ω : Env} {π : Path} {α₀ : Lifetime}
    {α b : Option Lifetime} (hhw : Env.HiddenWf Γ Ω) (h : Env.OwStored_m187I Γ Ω π α₀ α b)
    (hf : α₀ ∈ Γ.frozen) (hv : ∀ a, α = some a → a ∈ Γ.frozen) : α₀ ∈ Ω.hidden.toFinset := by
  by_contra hh
  obtain ⟨-, h⟩ := h
  rcases h with ⟨hc, -⟩ | ⟨a, rfl, -, -, -, -, hfr⟩ | ⟨a, rfl, -, -, hnp⟩ |
    ⟨a, -, -, -, hh', -⟩ | ⟨-, -, hh', -⟩ | ⟨a, rfl, -, -, hah, -⟩
  · rcases hc with hc | ⟨-, hc⟩
    · exact hh (And.left (Finset.mem_sdiff.mp hc))
    · exact hc (Finset.mem_union_left _ hf)
  · rcases hfr with hfr | hfr
    · exact hfr (hv a rfl)
    · exact hfr hf
  · rcases hnp with ⟨hh', -⟩ | ⟨hah, -⟩
    · exact hh hh'
    · exact hhw.not_live a (List.mem_toFinset.mp hah) (Γ.frozenLive (hv a rfl))
  · exact hh hh'
  · exact hh hh'
  · exact hhw.not_live a (List.mem_toFinset.mp hah) (Γ.frozenLive (hv a rfl))

/-- **The carry's owed class** at a borrow at `π` of the frames `E = outFrames^[d] Ω` (family
    `(L, Φ)`, depth `d`), from `Env.CallerKillSteps` / `Env.CallerKillStepsV`. Its typing context
    is `Γ.thaw^Ω`, equivalent to `Γ^Ω` (`Env.hctx_le_thaw`, `Env.hctx_thaw_le`). -/
def Env.OwCarryAt_m187I (L Φ : Nat → Finset Lifetime) (d : Nat) (E : Env) (π : Path)
    (α₀ : Lifetime) (α : Option Lifetime) (b : Option Lifetime) : Prop :=
  ¬ E.VisiblePath π ∧ E.OutsideCurFrame π ∧
    ((α₀ ∈ L d ∧ α₀ ∉ Φ d ∧ (α = none ∨ ¬ E.InsideFoldedHiding π α₀) ∧
        ((b = none ∧ (α = none ∨ E.InsideFoldedNotHiding π α₀)) ∨ (b = some α₀ ∧ α ≠ none))) ∨
      (∃ a, α = some a ∧ b = some a ∧ α₀ ∈ L d ∧ a ∈ L d ∧ (α₀ ∉ Φ d ∨ a ∉ Φ d)))

/-- The carried kill-steps type every borrow at the carry's owed class. -/
theorem Env.typed_of_owCarry_m187I {L Φ : Nat → Finset Lifetime} {d : Nat} {Ξ : BC.LftCtx}
    {Θ : BC.LftCtx} {E : Env}
    (hs : Call.Env.CallerKillSteps D Δ Ξ.thaw (L d \ Φ d) Θ E)
    (hv : Call.Env.CallerKillStepsV D Δ
      (fun α₀ a => α₀ ∈ L d ∧ a ∈ L d ∧ (α₀ ∉ Φ d ∨ a ∉ Φ d)) Θ E)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead E π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) {b : Option Lifetime}
    (hO : Env.OwCarryAt_m187I L Φ d E π α₀ α b) :
    HasType D Δ (Θ.killOpt b) ∅ w τ_p := by
  obtain ⟨hnv, hout, hO⟩ := hO
  rcases hO with ⟨hL, hΦ, hfold, hb⟩ | ⟨a, rfl, rfl, hL, hLa, hΦ⟩
  · obtain ⟨h₁, h₂⟩ := hs π ℓ α₀ α τ_p_0 τ_p w hr hnv hout
      (Finset.mem_sdiff.mpr (And.intro hL hΦ)) (by simp [BC.LftCtx.thaw]) hfold
    rcases hb with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
    · exact h₁ hl
    · exact h₂ hl
  · exact hv π ℓ α₀ a τ_p_0 τ_p w hr hnv hout (And.intro hL (And.intro hLa hΦ))

/-- **The owed class `Ow`** at the position `q` of the binding `i` of `Ω`, in the form of the
    parameter of m184I's `Env.KeptCand_m184I` (family `(L, Φ)` fixed): stored, or carried at some
    depth whose outer frames contain the binding. -/
def Env.Ow_m187I (L Φ : Nat → Finset Lifetime) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (q : PathElems) (α₀ : Lifetime) (α : Option Lifetime) (b : Option Lifetime) : Prop :=
  Env.OwStored_m187I Γ Ω ⟨i, q⟩ α₀ α b ∨
    ∃ d, Call.Env.outOffset (d + 1) Ω ≤ i ∧
      Env.OwCarryAt_m187I L Φ d (Env.outFrames^[d] Ω) ⟨i - Call.Env.outOffset d Ω, q⟩ α₀ α b

/-- (K) relative to an owed class (m184I's `Env.CrossOwedKept_m184I`, copied). -/
def Env.CrossOwedKept_m187I (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx)
    (Ow : PathElems → Lifetime → Option Lifetime → Option Lifetime → Prop) (c c' : Value)
    (P : PathElems) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w w' : Value), P = P₁ ++ .deref :: P₂ →
    Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Read c' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
    ∀ b : Option Lifetime, Ow P₁ α₀ α b →
      HasType D Δ (Ξ.killOpt b) ∅ w τ_p → HasType D Δ (Ξ.killOpt b) ∅ w' τ_p

/-- **The pointwise stored (STEP)**: at a crossed position whose owed class in the target is owed
    in the source (`hT`, the gate transfer: the existing `Env.KeptFrom` / `EnvWrite.wrapAt_back`
    lemmas), in the same typing context, (K) at the stored class gives the target's typing at its
    stored class — i.e. the five stored conjuncts at that borrow (`Env.owStored_exact_m187I`). -/
theorem Env.SimInvariant.owStored_step_m187I {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) (hctx : Env.hctx Γ Ω' = Env.hctx Γ Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w w' : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) {b : Option Lifetime}
    (hT : Env.OwStored_m187I Γ Ω' π α₀ α b → Env.OwStored_m187I Γ Ω π α₀ α b)
    (hK : Env.OwStored_m187I Γ Ω π α₀ α b → HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p →
      HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w' τ_p)
    (hO : Env.OwStored_m187I Γ Ω' π α₀ α b) :
    HasType D Δ ((Env.hctx Γ Ω').killOpt b) ∅ w' τ_p := by
  rw [hctx]
  exact hK (hT hO) (h.typed_of_owStored_m187I hr (hT hO))

/-- **The stored rows of the pass at the owed class** (m187I's statement; proved by
    `Env.passRowsOwedKept_m192B`; `Env.passRowsActFoldKept_m182B` is its instance at a fold not
    visible up to folded values with (K′)): for a `⊥`-wrap inside the field `k` of a folded value
    read at `Q` of an outer binding, (K) at the stored class gives both rows at every crossed
    position. -/
def Env.PassRowsOwedKept_m187I_stmt (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String} {root out : Value},
    Env.SimInvariant D Δ Γ [] Ω → Env.RetargetFacts D Δ Γ Ω (Ω.update i out) →
    Ω.bindings[i]? = some (.named x, root) →
    ∀ {Q P : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
      (_ : k < vs.length) {f' c : Value} {τ_b : BC.Ty},
      Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) →
      Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out →
      Read vs[k] P c → Write vs[k] P (.bot (some c) τ_b) f' →
      Env.CrossOwedKept_m187I D Δ (Env.hctx Γ Ω)
        (fun P₁ => Env.OwStored_m187I Γ Ω ⟨i, Q ++ .field k :: P₁⟩) vs[k] f' P →
      Env.PassRowsAt D Δ Γ Ω (Ω.update i out) i (fun q =>
        Env.PassCrossedAt (Q ++ .field k :: P) q ∧ q ≠ Q ++ .field k :: P)

/-- **The stored owed class is transported back across a write off the position** (round m192B,
    m187I's "gate transfer"): at a position `q` that is not strictly below the written one, with the
    hidden lifetimes, the anchors and the current frame's length kept, every gate of the owed class
    of the target is the source's (`EnvWrite.visiblePath_iff`, `EnvWrite.insideFoldedHiding_iff`,
    `EnvWrite.insideFoldedNotHiding_iff`, `EnvWrite.revealablePath_iff`; `prot`, `frz` and
    `chain` read only the hidden lifetimes and the anchors). -/
theorem EnvWrite.owStored_off_m192B {Γ : BC.LftCtx} {Ω Ω' : Env} {π q : Path} {nt : Value}
    (hw : EnvWrite Ω π nt Ω') (hq : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S))
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    {α₀ : Lifetime} {α b : Option Lifetime} (hO : Env.OwStored_m187I Γ Ω' q α₀ α b) :
    Env.OwStored_m187I Γ Ω q α₀ α b := by
  have hP : ∀ Γ' : BC.LftCtx, Env.prot Γ' Ω' = Env.prot Γ' Ω := fun Γ' =>
    Env.prot_congr_perm rfl fun p => by rw [ha]
  have hF : Env.frz Γ Ω' = Env.frz Γ Ω := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => by rw [← ha]; exact hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => by rw [ha]; exact hp)
  have hC : ∀ a, Env.chain Ω' a = Env.chain Ω a :=
    Env.chain_congr_perm (fun x => by rw [hh]) (fun p => by rw [ha])
  have hout : Ω'.OutsideCurFrame q → Ω.OutsideCurFrame q := fun h => by
    unfold Env.OutsideCurFrame at h ⊢
    rw [← hcur]
    exact h
  have hex : ∀ a, ¬ Ω'.InsideFoldedHidingChain q a → ¬ Ω.InsideFoldedHidingChain q a := by
    intro a hn hi
    refine hn (Env.InsideFoldedHidingChain.iff_exists.mpr ?_)
    rcases Env.InsideFoldedHidingChain.iff_exists.mp hi with hi | ⟨η, hη, hi⟩
    · exact .inl ((hw.insideFoldedHiding_iff q hq).mpr hi)
    · exact .inr ⟨η, by rw [hC]; exact hη, (hw.insideFoldedHiding_iff q hq).mpr hi⟩
  have hnh : Ω'.InsideFoldedNotHiding q α₀ → Ω.InsideFoldedNotHiding q α₀ :=
    (hw.insideFoldedNotHiding_iff q hq).mp
  have hrev : Ω'.RevealablePath q → Ω.RevealablePath q := (hw.revealablePath_iff q hq).mp
  simp only [Env.OwStored_m187I, hh, hP, hF] at hO
  obtain ⟨hnv, hO⟩ := hO
  refine ⟨fun hv => hnv ((hw.visiblePath_iff q hq).mpr hv), ?_⟩
  rcases hO with ⟨hc, hx, hb⟩ | ⟨a, h₁, h₂, ho, h₃, h₄, h₅⟩ | ⟨a, h₁, h₂, hne, h₃⟩ |
    ⟨a, h₁, h₂, ho, h₃, h₄, h₅⟩ | ⟨hx, ho, h₁, h₂, h₃, hb⟩ |
    ⟨a, h₁, h₂, ho, h₃, h₄, h₅, h₆⟩
  · refine .inl ⟨hc.imp_right fun h => ⟨hout h.1, h.2⟩, hex α₀ hx, ?_⟩
    exact hb.imp_left fun h => ⟨h.1, h.2.imp_right fun h' =>
      h'.imp hnh fun h'' => ⟨h''.1, hrev h''.2⟩⟩
  · exact .inr (.inl ⟨a, h₁, h₂, hout ho, h₃, h₄, h₅⟩)
  · exact .inr (.inr (.inl ⟨a, h₁, h₂, hne,
      h₃.imp (fun ⟨ha, hp, hx⟩ => ⟨ha, hp, hex α₀ hx⟩)
        (fun ⟨ha, hp, hx⟩ => ⟨ha, hp, hex a hx⟩)⟩))
  · exact .inr (.inr (.inr (.inl ⟨a, h₁, h₂, hout ho, h₃, h₄, h₅⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨hex α₀ hx, hout ho, h₁, h₂, h₃, hb⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨a, h₁, h₂, hout ho, h₃, h₄, h₅, h₆⟩))))

/-- **The stored rows of a `⊥`-wrap inside a folded field at the owed class** (round m192B, ROWS-OW
    of `reports/bc3-wI-m187.md` cp. 6; m187I's `Env.PassRowsOwedKept_m187I_stmt`). The proof of
    `Env.passRowsActFoldKept_m182B` with two local changes: a crossed borrow inside the field keeps
    its typing in every killed context of its SOURCE owed class (the class-indexed transfer replaces
    (K′)'s three conjuncts), and at each row the target's gates give the source's owed class at the
    same position (`EnvWrite.owStored_off_m192B`: the write is strictly below it) — so the full form
    is transferred where it is owed, instead of being refuted. A crossed borrow above the fold
    keeps its content's BC view (the fold is a content container). -/
theorem Env.passRowsOwedKept_m192B : Env.PassRowsOwedKept_m187I_stmt D Δ := by
  intro Γ Ω i x root out hinv hf hget Q P T n αs θ₀ τs vs ηs φ k hk f' c τ_b hrK hwK hrN hwP hK'
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hkc : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hrAll : Read root (Q ++ .field k :: P) c := hrK.append (.fieldAdt rfl hkc rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.bot (some c) τ_b) out :=
    Write.append hrK (.fieldAdt rfl hkc rfl rfl hwP) hwK
  have hrev := Write.reverse_tuD hwAll hrAll
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.bot (some c) τ_b) (Ω.update i out) :=
    .base hl hwAll rfl
  have hb := Env.update_sameBinder hget out
  have hctxE : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := hf.bindings.hctx_eq
  have hleE : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ (Ω.update i out)) := by
    rw [hctxE]
    exact BC.Ctx.Le.refl _
  have hlu : (Ω.update i out).lookup i = some out := Env.lookup_update_self hl
  have hrK' : Read out Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    hwK.readback
  have hkc' : (vs.set k f')[k]? = some f' := List.getElem?_set_self hk
  /- a crossed position is not strictly below the written one -/
  have hoff : ∀ q : PathElems, (Env.PassCrossedAt (Q ++ .field k :: P) q ∧
      q ≠ Q ++ .field k :: P) → ∀ (e : PathElem) (S : PathElems),
      (⟨i, q⟩ : Path) ≠ (⟨i, Q ++ .field k :: P⟩ : Path) ++ (e :: S) := by
    intro q hC e S he
    have h₁ := congrArg Path.projs he
    change q = (Q ++ .field k :: P) ++ e :: S at h₁
    obtain ⟨⟨S', hS'⟩, -⟩ := hC
    have h₂ := congrArg List.length h₁
    have h₃ := congrArg List.length hS'
    simp only [List.length_append, List.length_cons] at h₂ h₃
    omega
  have hgate : ∀ (q : PathElems), (Env.PassCrossedAt (Q ++ .field k :: P) q ∧
      q ≠ Q ++ .field k :: P) → ∀ (α₀ : Lifetime) (α b : Option Lifetime),
      Env.OwStored_m187I Γ (Ω.update i out) ⟨i, q⟩ α₀ α b → Env.OwStored_m187I Γ Ω ⟨i, q⟩ α₀ α b :=
    fun q hC _ _ _ => EnvWrite.owStored_off_m192B hew (hoff q hC) hf.hidden
      hf.bindings.anchors_eq hf.curLen
  /- the common part: a crossed borrow of the target, the source's at the same position, and the
     transfer of its content's typings (all of them above the fold; inside, at the source's owed
     class) -/
  have key : ∀ (q : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value),
      (Env.PassCrossedAt (Q ++ .field k :: P) q ∧ q ≠ Q ++ .field k :: P) →
      Read out q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ∃ w, EnvRead Ω ⟨i, q⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p) ∨
          ∀ b : Option Lifetime, Env.OwStored_m187I Γ Ω ⟨i, q⟩ α₀ α b →
            HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p →
            HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w' τ_p) := by
    intro q ℓ α₀ α τ_p_0 τ_p w' ⟨⟨S, hS⟩, hne⟩ hrq
    have hnot : ¬ (Q ++ .field k :: P) <+: q := fun ⟨Z, hZ⟩ => hne (by
      have h1 := congrArg List.length hZ
      have h2 := congrArg List.length hS
      simp only [List.length_append] at h1 h2
      have hZ0 : Z = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hZ0
      simpa using hZ.symm)
    obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hrev hrq hnot
    obtain ⟨w, rfl⟩ : ∃ w, n' = .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
      rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact ⟨w', rfl⟩
      · exact Write.mutBorrow_fwd_tuD hwZ hZ
    refine ⟨w, .base hl hrn', ?_⟩
    -- inside the field `k`, or above the folded value
    by_cases hin : ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁
    · obtain ⟨P₁, R, hPR, hR, rfl⟩ := hin
      have hr₁ : Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
        have h₁ := Read.down_m18 hrK hrn'
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h₁
        simp only [Value.childAt, hkc, Option.some.injEq] at hc
        subst hc
        exact hcr
      have hr₂ : Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
        have h₁ := Read.down_m18 hrK' hrq
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h₁
        simp only [Value.childAt, hkc', Option.some.injEq] at hc
        subst hc
        exact hcr
      obtain ⟨P₂, rfl⟩ : ∃ P₂, R = .deref :: P₂ := by
        subst hPR
        obtain ⟨m, hm, hmR⟩ := Read.split hrN
        cases Read.det hm hr₁
        cases R with
        | nil => exact absurd rfl hR
        | cons e R' =>
            obtain ⟨c', hc', -⟩ := Read.cons_iff.mp hmR
            cases e with
            | deref => exact ⟨R', rfl⟩
            | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc'
      exact .inr fun b hO => hK' P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPR hr₁ hr₂ b hO
    · -- above the folded value: the content's view is kept
      refine .inl fun G hold => ?_
      have hqQ : q <+: Q := by
        obtain ⟨S', hS'⟩ : q <+: Q ++ .field k :: P := ⟨S, hS.symm⟩
        rcases List.prefix_or_prefix_of_prefix ⟨S, hS.symm⟩ (List.prefix_append Q (.field k :: P))
          with h₁ | ⟨Z, hZ⟩
        · exact h₁
        · exfalso
          cases Z with
          | nil =>
              simp only [List.append_nil] at hZ
              subst hZ
              cases Read.det hrq hrK'
          | cons e Z =>
              have h₂ : Q ++ e :: Z <+: Q ++ .field k :: P := ⟨S', by rw [hZ]; exact hS'⟩
              obtain ⟨rfl, hZP⟩ := List.cons_prefix_cons.mp ((List.prefix_append_right_inj Q).mp h₂)
              obtain ⟨R, hR⟩ := hZP
              refine hin ⟨Z, R, hR.symm, fun hR0 => ?_, hZ.symm⟩
              subst hR0
              simp only [List.append_nil] at hR
              subst hR
              exact hne hZ.symm
      obtain ⟨Z, rfl⟩ := hqQ
      cases Z with
      | nil =>
          rw [List.append_nil] at hrK'
          cases Read.det hrq hrK'
      | cons e Z =>
      have hwe : Write root (q ++ e :: Z ++ [.field k]) f' out :=
        Write.append hrK (.fieldAdt rfl hkc rfl rfl (.base rfl rfl)) hwK
      obtain ⟨n₁, out₁, hr₁, hw₁, hw₂⟩ := Write.split (by simpa [List.append_assoc] using hwe)
      obtain rfl := Read.det hr₁ hrn'
      obtain rfl := Read.det hw₂.readback hrq
      have hrKq : Read (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (e :: Z)
          (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) := Read.down_m18 hrn' hrK
      have hto := Write.toBC_through hw₁ hrKq (by simp [Value.IsContentContainer])
      simp only [Value.toBC, BC.Ty.mutBorrow.injEq] at hto
      unfold HasType at hold ⊢
      rw [hto.2.2]
      exact hold
  refine ⟨?_, ?_, ?_⟩
  · intro π' ℓ α₀ α τ_p_0 τ_p w' hpi hC hout hr hnv hα₀ _
    obtain ⟨p, q⟩ := π'
    change p = i at hpi
    subst hpi
    have hrq : Read out q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
      cases hr with
      | base hl' hrd =>
          rw [hlu] at hl'
          cases hl'
          exact hrd
    obtain ⟨w, hrw, htr⟩ := key q ℓ α₀ α τ_p_0 τ_p w' hC hrq
    have hkept : Env.KeptFrom Ω (Ω.update p out) ⟨p, q⟩ ⟨ℓ, α₀, α, τ_p_0, τ_p, w.toBC⟩ :=
      EnvWrite.keptFrom_off hew (hoff q hC) hb hrw hnv
    have hrows := RetargetedBindings.outerClass_of_keptFrom1 (w' := w) hf.bindings hinv
      hf.curLen hout hα₀ hkept
    rw [hctxE] at hrows ⊢
    rcases htr with htr | htr
    · exact ⟨fun hfr hex => ⟨fun h' => htr _ ((hrows.1 hfr hex).1 h'),
        fun h' => htr _ ((hrows.1 hfr hex).2 h')⟩,
        fun a ha hah hfr => htr _ (hrows.2 a ha hah hfr)⟩
    · have hnf : ∀ hfr : α₀ ∉ Γ.frozen, α₀ ∉ Γ.frozen ∪ (Ω.update p out).hidden.toFinset :=
        fun hfr hm => (Finset.mem_union.mp hm).elim hfr hα₀
      refine ⟨fun hfr hex => ⟨fun h' => htr none (hgate q hC α₀ α none
          ⟨hnv, .inl ⟨.inr ⟨hout, hnf hfr⟩, hex, .inl ⟨rfl, h'.imp_right .inl⟩⟩⟩)
          ((hrows.1 hfr hex).1 h'),
        fun h' => htr (some α₀) (hgate q hC α₀ α (some α₀)
          ⟨hnv, .inl ⟨.inr ⟨hout, hnf hfr⟩, hex, .inr ⟨rfl, h'⟩⟩⟩)
          ((hrows.1 hfr hex).2 h')⟩,
        fun a ha hah hfr => htr (some a) (hgate q hC α₀ α (some a)
          ⟨hnv, .inr (.inl ⟨a, ha, rfl, hout, hα₀, hah, hfr⟩)⟩) (hrows.2 a ha hah hfr)⟩
  · intro π' ℓ α₀ τ_p_0 τ_p w' hpi hC hout hr hnv hex hh hp hfz _
    obtain ⟨p, q⟩ := π'
    change p = i at hpi
    subst hpi
    have hrq : Read out q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') := by
      cases hr with
      | base hl' hrd =>
          rw [hlu] at hl'
          cases hl'
          exact hrd
    obtain ⟨w, hrw, htr⟩ := key q ℓ α₀ none τ_p_0 τ_p w' hC hrq
    have hkept : Env.KeptFrom Ω (Ω.update p out) ⟨p, q⟩ ⟨ℓ, α₀, none, τ_p_0, τ_p, w.toBC⟩ :=
      EnvWrite.keptFrom_off hew (hoff q hC) hb hrw hnv
    have hop : Env.OuterProtForms D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerProtForms
    have hform := hop.form_of_keptFrom (w' := w) (fun a ha => hf.hidden ▸ ha)
      hf.bindings.anchors_eq hleE hf.curLen hex hout hh hp hfz hkept
    rw [hctxE] at hform ⊢
    rcases htr with htr | htr
    · exact htr _ hform
    · exact htr none (hgate q hC α₀ none none
        ⟨hnv, .inr (.inr (.inr (.inr (.inl ⟨hex, hout, hh, hp, hfz, .inl ⟨rfl, rfl⟩⟩))))⟩) hform
  · /- round m200B (plan K2): the kill-step rows, at the source's owed class (its last two
       stored disjuncts are the two kill-step conjuncts, `Env.owStored_exact_m187I`) -/
    intro π' ℓ α₀ a τ_p_0 τ_p w' hpi hC hout hr hnv
    obtain ⟨p, q⟩ := π'
    change p = i at hpi
    subst hpi
    have hrq : Read out q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
      cases hr with
      | base hl' hrd =>
          rw [hlu] at hl'
          cases hl'
          exact hrd
    obtain ⟨w, hrw, htr⟩ := key q ℓ α₀ (some a) τ_p_0 τ_p w' hC hrq
    have hkept : Env.KeptFrom Ω (Ω.update p out) ⟨p, q⟩ ⟨ℓ, α₀, some a, τ_p_0, τ_p, w.toBC⟩ :=
      EnvWrite.keptFrom_off hew (hoff q hC) hb hrw hnv
    have hok : Env.OuterProtKillForms D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerProtKillForms
    have hvk : Env.FksViewKillProt D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt
    have hokH : Env.OuterProtKillFormsH_m281I D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerProtKillFormsH
    have hH : ∀ a, a ∈ (Ω.update p out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hf.hidden]
    refine ⟨fun hh hex hp hfz => ?_, fun hh hah haf => ?_, fun ha hp hfz hne => ?_⟩
    · have hform := hok.form_of_keptFrom_m193C (w' := w) hH hf.bindings.anchors_eq hleE hf.curLen
        hex hout hh hp hfz hkept
      rw [hctxE] at hform ⊢
      rcases htr with htr | htr
      · exact htr _ hform
      · exact htr (some α₀) (hgate q hC α₀ (some a) (some α₀)
          ⟨hnv, .inr (.inr (.inr (.inr (.inl ⟨hex, hout, hh, hp, hfz, .inr ⟨by simp, rfl⟩⟩))))⟩) hform
    · have hform := hvk.form_of_keptFrom_m193C (w' := w) hH hleE hf.curLen
        hout hh hah haf hkept
      rw [hctxE] at hform ⊢
      rcases htr with htr | htr
      · exact htr _ hform
      · exact htr (some a) (hgate q hC α₀ (some a) (some a)
          ⟨hnv, .inr (.inr (.inr (.inl ⟨a, rfl, rfl, hout, hh, hah, haf⟩)))⟩) hform
    · /- round m287A: P2-K-H's row, at the source's owed class (the sixth stored disjunct) -/
      have hform := hokH.form_of_keptFrom_m287A (w' := w) hH hf.bindings.anchors_eq hleE
        hf.curLen hout ha hp hfz hne hkept
      rw [hctxE] at hform ⊢
      rcases htr with htr | htr
      · exact htr _ hform
      · exact htr (some a) (hgate q hC α₀ (some a) (some a)
          ⟨hnv, .inr (.inr (.inr (.inr (.inr ⟨a, rfl, rfl, hout, ha, hp, hfz,
            hne⟩))))⟩) hform

/-- **The stored rows of the WRAP inside a fold of activated content** (round m182B, round 8c of
    `reports/bc3-wC-m179.md`; twin of `Env.passRowsCrossGood_m22`). Round m192B: an instance of the
    rows at the owed class (`Env.passRowsOwedKept_m192B`; m182B's own 190-line proof is that
    lemma's with (K′) in place of the class-indexed transfer). (K′) gives the transfer at the owed
    class: a crossed borrow inside the field is live with a non-hidden `α₀`, and is inside no
    folded value not hiding `α₀` (else `K`'s position would be visible up to folded values,
    `Env.InsideFoldedNotHiding.visibleUpToFolded_m182B`, against the premise), so its owed class is
    the kill class (`Env.OwStored_m187I.kill_of_live`), which (K′) keeps. -/
theorem Env.passRowsActFoldKept_m182B {D : BC.DeclCtx} {Δ : TyVarCtx} :
    Env.PassRowsActFoldKept_m179C_stmt D Δ := by
  intro Γ Ω i x root out hinv hf hget Q P T n αs θ₀ τs vs ηs φ k hk f' c τ_b hrK hwK hrN hwP hnvQ
    hK'
  refine Env.passRowsOwedKept_m192B hinv hf hget hk hrK hwK hrN hwP ?_
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ b hO ht
  obtain ⟨hh, ⟨a, rfl⟩, h0, hva⟩ := hK' P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂
  have hnNH : ¬ Ω.InsideFoldedNotHiding ⟨i, Q ++ .field k :: P₁⟩ α₀ := fun hin => by
    obtain ⟨y, v, hbv, hv⟩ := hin.visibleUpToFolded_m182B
    change Ω.bindings[i]? = _ at hbv
    rw [hget] at hbv
    cases hbv
    exact hnvQ ((Read.visibleAlongUpToFolded_append hrK _).mp hv).1
  rcases hO.kill_of_live hnNH (fun hm => hh (List.mem_toFinset.mp hm)) with rfl | ⟨rfl, -⟩
  · exact h0 ht
  · exact hva a rfl ht

end OwedClass_m192B

/-- **The rows at NORM's own node at a good gate** (round m144A, port of
    `passRowsNode_of_gate_m142DC`, `Tests/M142DCScratch.lean`): when the m19 gate holds at the
    normed borrow itself (in `Γ^Ω`), its content is typed at its promise
    (`Value.DrCrossGood_m19w3.hasType`), which is all both rows ask of a borrow whose view is
    `∅`. -/
theorem Env.passRowsNode_of_gate_m144A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {out f' : Value} {Q P : PathElems} {k : Nat} {ℓ : LoanId}
    {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {Α : BC.LftSet} {τf : BC.Ty}
    (hD : D.WellFormed) (hctx : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω)
    (hrw : EnvRead (Ω.update i out) ⟨i, Q ++ .field k :: P⟩
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hrf : Read f' P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hwf' : f'.toBC.WellFormed D Δ.toBC)
    (hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α f'.toBC τf)
    (hg : Value.DrCrossGood_m19w3 D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) Α f' τf P none) :
    Env.PassRowsAt D Δ Γ Ω (Ω.update i out) i (· = Q ++ .field k :: P) := by
  have ht : HasType D Δ (Env.hctx Γ (Ω.update i out)) ∅ w τ_p := by
    rw [hctx]
    exact hg.hasType hD (BC.Ctx.Le.refl _) hwf' hre hrf
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, q⟩ ℓ' α₀' α' τ0' τp' w' hp hc - hr' - - -
    simp only at hp hc
    subst hp hc
    have he := EnvRead.det hrw hr'
    simp only [Value.mutBorrow.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
    exact ⟨fun _ _ => ⟨fun _ => ht, fun h => absurd rfl h⟩, fun a ha => by cases ha⟩
  · rintro ⟨p, q⟩ ℓ' α₀' τ0' τp' w' hp hc - hr' - - - - - -
    simp only at hp hc
    subst hp hc
    have he := EnvRead.det hrw hr'
    simp only [Value.mutBorrow.injEq] at he
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl⟩ := he
    exact ht
  · exact Env.PassRowsKS_m193C.of_node_m200B hrw fun _ _ _ _ _ _ h => by cases h

/-- The positions of a pass write's residue (no `below` set since round m144A): strictly crossed,
    or the written node. -/
theorem Env.passCrossed_split_m144A {Pw : PathElems} (q : PathElems)
    (h : Env.PassCrossedAt Pw q ∨ (false = true ∧ ∃ e S, q = Pw ++ e :: S)) :
    (Env.PassCrossedAt Pw q ∧ q ≠ Pw) ∨ q = Pw := by
  by_cases hq : q = Pw
  · exact .inr hq
  · rcases h with h | ⟨h, -⟩
    · exact .inl ⟨h, hq⟩
    · cases h

/-- **The crossing rows of a gated pass write** (round m172A): where every crossed position passes
    the m22 gate (`Env.CrossAllGood_m171C`), the set of gate-failing crossed positions is empty, so
    its rows hold vacuously. (Part (1) of the deleted row `crossGate_m142D`, proved under the
    guard.) -/
theorem Env.crossGateRows_of_crossAllGood_m172A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {k : Nat} {P : PathElems} {f' : Value}
    (hcg : Env.CrossAllGood_m171C D Δ Γ Ω root Q T n αs τs vs ηs k f' P) :
    Env.PassRowsAt D Δ Γ Ω Ω' i (fun q =>
      ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁ ∧
        ¬ Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁) := by
  refine ⟨fun π' ℓ α₀ α τ_p_0 τ_p w' _ hc => ?_, fun π' ℓ α₀ τ_p_0 τ_p w' _ hc => ?_,
    fun π' ℓ α₀ a τ_p_0 τ_p w' _ hc => ?_⟩
  · obtain ⟨P₁, R, hP, hR, -, hng⟩ := hc
    exact absurd (hcg P₁ R hP hR) hng
  · obtain ⟨P₁, R, hP, hR, -, hng⟩ := hc
    exact absurd (hcg P₁ R hP hR) hng
  · obtain ⟨P₁, R, hP, hR, -, hng⟩ := hc
    exact absurd (hcg P₁ R hP hR) hng

/-- **Under the guard the conclusion of the deleted row `crossGate_m142D` is proved** (round
    m172A, port of m171C's kernel-checked `Env.crossGate_of_guard_m171C`): its position set is
    empty and its part (2) is not asked. A guarded outer pass step reads no row. -/
theorem Env.crossGate_of_guard_m171C {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {k : Nat} {P : PathElems} {u u' f' : Value}
    (hg : Env.NormGuard_m171C D Δ Γ Ω root Q T n αs τs vs ηs k f' P) :
    Env.PassRowsAt D Δ Γ Ω Ω' i (fun q =>
        ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁ ∧
          ¬ Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁) ∧
      ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        u = .mutBorrow ℓ α₀ α τ_p_0 τ_p w → u' = .mutBorrow ℓ α₀ none τ_p_0 τ_p w →
        ¬ Env.NormNodeGate_m144A D Δ Γ Ω root Q T n αs τs ηs k f' P →
        Env.PassRows1 D Δ Γ Ω Ω' i (· = Q ++ .field k :: P) ∧
        ((∀ a, α = some a → ¬ BC.LftDead (Env.hctx Γ Ω) (some a)) →
          Env.PassRows2 D Δ Γ Ω Ω' i (· = Q ++ .field k :: P)) :=
  ⟨Env.crossGateRows_of_crossAllGood_m172A hg.1,
    fun _ _ _ _ _ _ _ _ hng => absurd hg.2 hng⟩

/-! ### The guard of the gated outer crossing WRAP (round m182B, port of m176C / m179C) -/

/-- Proof-only (round m182B, port of m176C's `Env.CrossExposedGoodAt_m176C`,
    `reports/bc3-wC-m176.md` cp. 2.2): **the guard at one crossed position `P₁`** of the field `k`
    of the folded value read at `Q`: a mutable borrow read there is EXPOSED (`Value.ExposedMB`: not
    deep below `⊥`, not in activated content), and either passes the m22 good-header gate or is
    FROZEN (initial lifetime and view in `Γ.frozen`, where both stored outer rows are vacuous). -/
def Env.CrossExposedGoodAt_m176C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (k : Nat) (f' : Value)
    (P₁ : PathElems) : Prop :=
  (∀ (c : Value) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      vs[k]? = some c → Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      root.ExposedMB D (Q ++ .field k :: P₁)) ∧
    (Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁ ∨
      ∀ (c : Value) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w : Value), vs[k]? = some c → Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        α₀ ∈ Γ.frozen ∧ ∀ a, α = some a → a ∈ Γ.frozen)

/-- Proof-only (round m182B, port of m176C's `Env.CrossAllExposedGood_m176C`): **the guard of an
    outer crossing WRAP** — every crossed borrow is exposed, and is frozen or passes the m22 gate
    (`Env.CrossExposedGoodAt_m176C` at every position strictly above the written node). Zero
    crossing is its vacuous case (`Env.CrossAllExposedGood_m176C.of_zeroCross`). The stored rows
    read the "frozen or gate" half (`Env.crossGateRows_of_exposedGood_m176C`); the caller-frame
    carry reads the exposure half, through P3-X at the state of the wrap
    (`Env.FoldPassCarryX.wrapGuarded_m179C`): the guard is sound only together with P3-X
    (`reports/bc3-wC-m179.md` cp. 3, the three-frame shape: a bottom-frame borrow live and not
    frozen for the middle frame is frozen for the top one, passes the frozen disjunct, and is
    tracked at depth 1 with its full form owed to the middle frame; exposure + P3-X exclude it). -/
def Env.CrossAllExposedGood_m176C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (k : Nat) (f' : Value)
    (P : PathElems) : Prop :=
  ∀ P₁ R, P = P₁ ++ R → R ≠ [] →
    Env.CrossExposedGoodAt_m176C D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁

/-- Zero crossing is the vacuous case of the guard (round m182B, port of m176C's kernel-checked
    lemma (Z)). -/
theorem Env.CrossAllExposedGood_m176C.of_zeroCross {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {root : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {k : Nat} (hk : k < vs.length) {f' u : Value}
    {P : PathElems} (hz : vs[k].ZeroCross_m171C P) (hrN : Read vs[k] P u) :
    Env.CrossAllExposedGood_m176C D Δ Γ Ω root Q T n αs τs vs ηs k f' P := by
  intro P₁ R hP hR
  have key : ∀ (c : Value) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), vs[k]? = some c → Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → False := by
    intro c ℓ α₀ α τ_p_0 τ_p w hc hr
    rw [List.getElem?_eq_getElem hk] at hc
    cases hc
    subst hP
    obtain ⟨m, hm, hmR⟩ := Read.split hrN
    cases Read.det hm hr
    cases R with
    | nil => exact hR rfl
    | cons e R' =>
        obtain ⟨c', hc', -⟩ := Read.cons_iff.mp hmR
        cases e with
        | deref => exact hz P₁ R' ℓ α₀ α τ_p_0 τ_p w rfl hr
        | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc'
  exact ⟨fun c ℓ α₀ α τ_p_0 τ_p w hc hr => (key c ℓ α₀ α τ_p_0 τ_p w hc hr).elim,
    .inr fun c ℓ α₀ α τ_p_0 τ_p w hc hr => (key c ℓ α₀ α τ_p_0 τ_p w hc hr).elim⟩

/-- **(R) Under the guard the stored outer rows hold at the gate-failing crossings** (round m182B,
    port of m176C's kernel-checked lemma (R)): a crossed borrow failing the m22 gate is frozen, and
    both rows are vacuous at a frozen borrow. The write keeps the header of a borrow strictly above
    the written node. -/
theorem Env.crossGateRows_of_exposedGood_m176C {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {x : String}
    {root out : Value} (hget : Ω.bindings[i]? = some (.named x, root)) {Q P : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {f' x₀ old : Value}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out)
    (hrN : Read vs[k] P old) (hwP : Write vs[k] P x₀ f')
    (hg : Env.CrossAllExposedGood_m176C D Δ Γ Ω root Q T n αs τs vs ηs k f' P)
    (hhw : Env.HiddenWf Γ (Ω.update i out)) :
    Env.PassRowsAt D Δ Γ Ω (Ω.update i out) i (fun q =>
      ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁ ∧
        ¬ Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hkc : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hrAll : Read root (Q ++ .field k :: P) old := hrK.append (.fieldAdt rfl hkc rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) x₀ out :=
    Write.append hrK (.fieldAdt rfl hkc rfl rfl hwP) hwK
  have hrev := Write.reverse_tuD hwAll hrAll
  have hlu : (Ω.update i out).lookup i = some out := Env.lookup_update_self hl
  /- a crossed borrow of the target failing the gate: the source's borrow at the same position has
     the same header, and it is frozen -/
  have key : ∀ (q : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value),
      (∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁ ∧
        ¬ Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁) →
      Read out q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      α₀ ∈ Γ.frozen ∧ ∀ a, α = some a → a ∈ Γ.frozen := by
    intro q ℓ α₀ α τ_p_0 τ_p w' ⟨P₁, R, hPR, hR, hq, hng⟩ hrq
    subst hq
    have hnot : ¬ (Q ++ .field k :: P) <+: (Q ++ .field k :: P₁) := fun ⟨Z, hZ⟩ => hR (by
      have h1 := congrArg List.length hZ
      have h2 := congrArg List.length hPR
      simp only [List.length_append, List.length_cons] at h1 h2
      exact List.eq_nil_of_length_eq_zero (by omega))
    obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hrev hrq hnot
    obtain ⟨w, rfl⟩ : ∃ w, n' = .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
      rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact ⟨w', rfl⟩
      · exact Write.mutBorrow_fwd_tuD hwZ hZ
    have hr₁ : Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      have h₁ := Read.down_m18 hrK hrn'
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h₁
      simp only [Value.childAt, hkc, Option.some.injEq] at hc
      subst hc
      exact hcr
    rcases (hg P₁ R hPR hR).2 with hgood | hfrz
    · exact absurd hgood hng
    · exact hfrz vs[k] ℓ α₀ α τ_p_0 τ_p w hkc hr₁
  refine ⟨?_, ?_, ?_⟩
  · intro π' ℓ α₀ α τ_p_0 τ_p w' hpi hC _ hr _ _ _
    obtain ⟨p, q⟩ := π'
    change p = i at hpi
    subst hpi
    have hrq : Read out q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
      cases hr with
      | base hl' hrd =>
          rw [hlu] at hl'
          cases hl'
          exact hrd
    obtain ⟨hf₀, hfa⟩ := key q ℓ α₀ α τ_p_0 τ_p w' hC hrq
    exact ⟨fun hnf => absurd hf₀ hnf, fun a ha _ hor => hor.elim (fun h => absurd (hfa a ha) h)
      (fun h => absurd hf₀ h)⟩
  · intro π' ℓ α₀ τ_p_0 τ_p w' hpi hC _ hr _ _ _ _ hfz _
    obtain ⟨p, q⟩ := π'
    change p = i at hpi
    subst hpi
    have hrq : Read out q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') := by
      cases hr with
      | base hl' hrd =>
          rw [hlu] at hl'
          cases hl'
          exact hrd
    obtain ⟨hf₀, -⟩ := key q ℓ α₀ none τ_p_0 τ_p w' hC hrq
    exact absurd (Finset.mem_union_left _ hf₀) hfz
  · /- round m200B: the kill-step rows are vacuous at a frozen borrow too -/
    intro π' ℓ α₀ a τ_p_0 τ_p w' hpi hC _ hr _
    obtain ⟨p, q⟩ := π'
    change p = i at hpi
    subst hpi
    have hrq : Read out q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
      cases hr with
      | base hl' hrd =>
          rw [hlu] at hl'
          cases hl'
          exact hrd
    obtain ⟨hf₀, hfa⟩ := key q ℓ α₀ (some a) τ_p_0 τ_p w' hC hrq
    exact ⟨fun _ _ _ hfz => absurd (Finset.mem_union_left _ hf₀) hfz,
      fun _ _ haf => absurd (hfa a rfl) haf,
      fun ha _ _ _ => absurd
        (Finset.mem_inter.mpr ⟨ha, BC.LftCtx.live_sub_lifetimes Γ a (Γ.frozenLive (hfa a rfl))⟩)
        (by rw [hhw.2.1]; exact Finset.notMem_empty a)⟩

/-- **G-1, the outer rows of the pass steps** (round m144A; replaces the row-valued
    `Env.RetargetFacts.passCrossed_TODO` of `reports/bc3-w1-r3.md` tasks 2′, 2″). An outer-frame
    pass step rewrites the named binding `i` (`hi`) by a write `u ↦ u'` at `Pw = Q ++ .field k :: P`
    inside the field `k` of an unanchored folded value `K` read at `Q` (the new field `f'`,
    re-checked against `K`'s field type in `Γ^Ω`, `hre`). The outer-class rows
    (`Env.PassRowsAt`) hold (part 1) at the borrows strictly crossed by `Pw`, and (part 2, NORM)
    at the normed borrow `MB(ℓ, α₀, ∅, …)` (source view `α`): the first row, and the second when
    the source view is not dead. Proved at the good crossings (`Env.passRowsCrossGood_m22`, which
    is generic in the written node) and at a good node (`Env.passRowsNode_of_gate_m144A`).
    **Round m172A (G1 of `reports/bc3-wC-m171.md`):** the step is GUARDED — every crossed position
    passes the m22 gate (`hcg`, `Env.CrossAllGood_m171C`) and, for NORM, the node gate holds
    (`hng`) — so no gate-failing position is left and the former row
    `Env.FoldPassOpen.crossGate_m142D` (false at m171C's crate KFFON, where the outer NORM was
    taken across a gate-failing crossing) is deleted; its conclusion under the guard is
    `Env.crossGate_of_guard_m171C`. The callers supply the guard: WRAP by zero crossing
    (`Env.CrossAllGood_m171C.of_zeroCross`, node premise void: `u'` is `⊥`), NORM by
    `Value.NormReadyGuarded_m171C`, DEAD-RIGHT-F by `Env.DrOuterGuard_m172A` (node premise void:
    `u'` is a dead borrow); unguarded outer states go to the open residue of `fold_pass_residual`.
    **Round m182B:** the crossing premise is the rows at the GATE-FAILING crossed positions
    (`hbad`) rather than the absence of such positions: the m172A guard gives them vacuously
    (`Env.crossGateRows_of_crossAllGood_m172A`), the gated crossing WRAP's guard
    (`Env.CrossAllExposedGood_m176C`: a gate-failing crossed borrow is frozen) by
    `Env.crossGateRows_of_exposedGood_m176C`.
    History: the former row `passCrossed` also had the instances LEAF (`below = true`) and LOWER,
    deleted in round m144A (LEAF: every caller is of the current frame,
    `Env.LeafStepAtDepthF.simInvariant_cur`; LOWER: `Env.LowerStepAtDepthF.simInvariant_outer`
    had no caller); its anchored case `ζ ≠ none` is vacuous (`hidden_wf`: a fold on a `⊥`-free
    path of a binding has no anchor), the callers discharge it. -/
theorem Env.RetargetFacts.passCrossed_m144A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {x : String} {root out : Value}
    (h : Env.RetargetFacts D Δ Γ Ω (Ω.update i out)) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (.named x, root))
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {u u' f' : Value}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out)
    (hrN : Read vs[k] P u) (hwP : Write vs[k] P u' f')
    (hwf' : f'.toBC.WellFormed D Δ.toBC)
    (hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hTd : ∃ T_d, D.HasTypeDecl T T_d ∧
      k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hbad : Env.PassRowsAt D Δ Γ Ω (Ω.update i out) i (fun q =>
      ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁ ∧
        ¬ Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁))
    (hng : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      u = .mutBorrow ℓ α₀ α τ_p_0 τ_p w → u' = .mutBorrow ℓ α₀ none τ_p_0 τ_p w →
      Env.NormNodeGate_m144A D Δ Γ Ω root Q T n αs τs ηs k f' P) :
    Env.PassRowsAt D Δ Γ Ω (Ω.update i out) i (fun q =>
      Env.PassCrossedAt (Q ++ .field k :: P) q ∧ q ≠ Q ++ .field k :: P) ∧
    ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      u = .mutBorrow ℓ α₀ α τ_p_0 τ_p w → u' = .mutBorrow ℓ α₀ none τ_p_0 τ_p w →
      Env.PassRows1 D Δ Γ Ω (Ω.update i out) i (· = Q ++ .field k :: P) ∧
      ((∀ a, α = some a → ¬ BC.LftDead (Env.hctx Γ Ω) (some a)) →
        Env.PassRows2 D Δ Γ Ω (Ω.update i out) i (· = Q ++ .field k :: P)) := by
  have hD : D.WellFormed := by
    have h' : Env.WellFormedAndLive D Δ Γ (Env.consAnonList [] Ω) := hinv.core.wellFormedAndLive
    exact h'.declsWf
  have hgood := Env.passRowsCrossGood_m22 hinv h hget hk hrK hwK hrN hwP hwf' hre hTd
  refine ⟨Env.PassRowsAt.union (fun q hq => ?_) hgood hbad, ?_⟩
  · by_cases hb : ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁ ∧
        ¬ Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁
    · exact .inr hb
    · exact .inl ⟨hq, hb⟩
  intro ℓ α₀ α τ_p_0 τ_p w hu hu'
  have hg := hng ℓ α₀ α τ_p_0 τ_p w hu hu'
  subst hu'
  obtain ⟨T_d, hT, hk'⟩ := hTd
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwAll : Write root (Q ++ .field k :: P) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hrw : EnvRead (Ω.update i out) ⟨i, Q ++ .field k :: P⟩
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) :=
    (EnvWrite.base (π := ⟨i, Q ++ .field k :: P⟩) hl hwAll rfl).read_written
  have hn := Env.passRowsNode_of_gate_m144A hD h.bindings.hctx_eq hrw hwP.readback hwf'
    (hre T_d hT hk') (hg T_d hT hk')
  exact ⟨hn.1, fun _ => hn.2.1⟩

/-- `Env.RetargetFacts` of a one-binding update keeping the BC view of the binding, from its
    outer-binding and `outer_revealed_covered` parts. -/
theorem Env.RetargetFacts.update {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out : Value} (hhw : Env.HiddenWf Γ Ω)
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hb : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hto : out.toBC = root.toBC)
    (hres : root.ResKept out)
    (hout : Env.RetargetOut_m166A Ω (Ω.update i out))
    (horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out)) :
    Env.RetargetFacts D Δ Γ Ω (Ω.update i out) := by
  refine ⟨hb, hhid, ?_, hout, Env.curFrame_bindings_length_update Ω i out, horc,
    BindingsResKept.update hget hres, ⟨i, fun j hj => by
      rw [Env.bindings_update Ω i out hget]
      exact List.getElem?_set_ne fun h => hj h.symm⟩, ⟨i, out, rfl⟩, fun y v' hm => by
      rw [Env.bindings_update Ω i out hget] at hm
      rcases List.mem_or_eq_of_mem_set hm with hm | hm
      · exact ⟨y, v', hm, rfl⟩
      · simp only [Prod.mk.injEq] at hm
        obtain ⟨-, rfl⟩ := hm
        exact ⟨x, root, List.mem_of_getElem? hget, hto⟩⟩
  refine (hb.hiddenWf_selfref hhw).2.2 fun y v' hm a hav hah => ?_
  rw [Env.bindings_update Ω i out hget] at hm
  rcases List.mem_or_eq_of_mem_set hm with hm | hm
  · exact (Finset.eq_empty_iff_forall_notMem.mp (hhw.2.2.1 y v' hm) a)
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, hav⟩)
  · simp only [Prod.mk.injEq] at hm
    obtain ⟨-, rfl⟩ := hm
    rw [hto] at hav
    exact (Finset.eq_empty_iff_forall_notMem.mp
      (hhw.2.2.1 x root (List.mem_of_getElem? hget)) a)
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, hav⟩)

/-- `Env.RetargetFacts` of a one-binding update of the current frame: the outer frames, hence
    `outer_revealed_covered`, are untouched. -/
theorem Env.RetargetFacts.updateCur {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out : Value} (hhw : Env.HiddenWf Γ Ω)
    (horc : Env.OuterRevealedCovered D Δ Γ Ω)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
    (hb : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hto : out.toBC = root.toBC)
    (hres : root.ResKept out) :
    Env.RetargetFacts D Δ Γ Ω (Ω.update i out) := by
  have houtEq := Env.outFrames_update_of_lt Ω i out hi
  refine Env.RetargetFacts.update hhw hget hb hhid hto hres
    (.of_outFrames fun p hp => by rwa [houtEq] at hp) ?_
  unfold Env.OuterRevealedCovered at horc ⊢
  rw [houtEq, hhid, hb.hctx_eq]
  exact horc

/-- `Env.RetargetFacts` of a one-binding update at any frame whose new value keeps the BC view
    and the initial lifetimes, from `outer_revealed_covered` of the target. -/
theorem Env.RetargetFacts.updateAny {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out : Value} (hhw : Env.HiddenWf Γ Ω)
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hb : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hto : out.toBC = root.toBC)
    (hin : out.initLfts = root.initLfts) (hres : root.ResKept out)
    (horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out))
    (hanch : Ω.curFrame.bindings.length ≤ i → root.AnchStep_m155I out) :
    Env.RetargetFacts D Δ Γ Ω (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact Env.RetargetFacts.update hhw hget hb hhid hto hres
    (.update hl (by rw [hto, hin]) hanch) horc

/-- **The FKS-free part of `sim_inv` across a one-binding retarget of the current frame**
    (R10.4, core part). -/
theorem Env.SimInvariantCore.updateCur_retarget {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String} {root out : Value}
    (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
    (hb : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hto : out.toBC = root.toBC)
    (hres : root.ResKept out) :
    Env.SimInvariantCore D Δ Γ (Ω.update i out) :=
  (Env.RetargetFacts.updateCur hinv.hiddenWf hinv.outerRevealedCovered hget hi hb hhid hto
    hres).simInvariantCore hinv

/-- **WRAP at a binding of the current frame, retarget data** (R6.2, R10.4): a depth wrap below
    folded values (`Env.WrapStepAtDepthF`) is a Reorg-Subtype keeping the BC view and the anchor
    pairs, with `Env.RetargetFacts` from the FKS-free part of the source, given that the wrap path
    crosses no dead mutable borrow of the declared field type (`Env.WrapStepPathLive`). -/
theorem Env.WrapStepAtDepthF.retargetFacts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (h : Env.WrapStepAtDepthF D Δ Γ Ω Ω')
    (hlive : Env.WrapStepPathLive D Γ Ω Ω')
    (hcur : ∀ i x root out, Ω.bindings[i]? = some (.named x, root) → Ω' = Ω.update i out →
      i < Ω.curFrame.bindings.length) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ := h.reorg hwf hinv.borrowDepAcyclic hinv.closedCycles
    hlive (Env.VariantsValid.of_hidden_ro hwf.allLive hinv.hiddenWf.2.2.1)
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
    hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, hΩ'⟩ := h
  have hi := hcur i x root out hget hΩ'
  subst hΩ'
  have htoK : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC := Value.toBC_wrapFoldedField k _
  exact ⟨hr, Env.RetargetFacts.updateCur hinv.hiddenWf hinv.outerRevealedCovered hget hi hb hh
    (hwK.toBC_congr hrK htoK) (Write.resKept_wrapAtDepth hk hrK hwK hrc hwP), hto, ha⟩

/-- **WRAP keeps the FKS-free part of `sim_inv`** (R10.4, core part): a depth wrap below folded
    values (`Env.WrapStepAtDepthF`) at a binding of the current frame, given
    `Env.WrapStepPathLive`. -/
theorem Env.WrapStepAtDepthF.simInvariantCore {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (h : Env.WrapStepAtDepthF D Δ Γ Ω Ω')
    (hlive : Env.WrapStepPathLive D Γ Ω Ω')
    (hcur : ∀ i x root out, Ω.bindings[i]? = some (.named x, root) → Ω' = Ω.update i out →
      i < Ω.curFrame.bindings.length) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := h.retargetFacts hinv hlive hcur
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

/-- A NORM inside the field `k` of a folded value read at `Q` keeps the unreserved loans. -/
theorem Write.resKept_normAtDepth {root out f' w : Value} {Q P : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (hk : k < vs.length)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hrc : Read vs[k] P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hwP : Write vs[k] P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) f') : root.ResKept out := by
  have hget : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK' : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl hget rfl rfl hwP
  have hrK' : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .fieldAdt rfl hget rfl hrc
  exact hwK.resKept_of fun r hr => by
    obtain rfl := hr.det hrK
    exact hwK'.resKept_of fun r' hr' x hx => by
      obtain rfl := hr'.det hrK'
      simpa [Value.resFalseLoans] using hx

/-- Boxes keep their walk shape. -/
theorem Value.walkShape_box (w w' : Value) : (Value.box w).WalkShape (.box w') where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := rfl

/-- Mutable borrows keep their walk shape. -/
theorem Value.walkShape_mutBorrow (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w w' : Value) :
    (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).WalkShape (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := rfl

/-- Tuples keep their walk shape across a component update. -/
theorem Value.walkShape_tuple {vs : List Value} {i : Nat} (hi : i < vs.length) (u : Value) :
    (Value.tuple vs).WalkShape (.tuple (vs.set i u)) where
  child e := by
    cases e with
    | field j =>
        simp only [Value.childAt]
        by_cases hji : j = i
        · subst hji
          simp [hi]
        · simp [List.getElem?_set_ne (Ne.symm hji)]
    | _ => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := rfl

/-- Constructed ADT values keep their walk shape across a field update. -/
theorem Value.walkShape_adt {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {i : Nat}
    (hi : i < vs.length) (u : Value) :
    (Value.adt T n true h τs vs ηs ζ φ).WalkShape (.adt T n true h τs (vs.set i u) ηs ζ φ) where
  child e := by
    cases e with
    | field j =>
        simp only [Value.childAt]
        by_cases hji : j = i
        · subst hji
          simp [hi]
        · simp [List.getElem?_set_ne (Ne.symm hji)]
    | _ => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := rfl

theorem Value.walkShape_variants {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value}
    {V : List (Option (List BC.Ty))} {i : Nat} (hi : i < vs.length) (u : Value) :
    (Value.variants T n τs vs V).WalkShape (.variants T n τs (vs.set i u) V) where
  child e := by
    cases e with
    | field j =>
        simp only [Value.childAt]
        by_cases hji : j = i
        · subst hji
          simp [hi]
        · simp [List.getElem?_set_ne (Ne.symm hji)]
    | _ => simp [Value.childAt]
  source e := by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := rfl

theorem Value.childAt_box_eq {w c : Value} {e : PathElem}
    (h : (Value.box w).childAt e = some c) : e = .deref ∧ c = w := by
  cases e with
  | deref => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
  | _ => simp [Value.childAt] at h

theorem Value.childAt_mutBorrow_eq {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w c : Value} {e : PathElem}
    (h : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).childAt e = some c) : e = .deref ∧ c = w := by
  cases e with
  | deref => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
  | _ => simp [Value.childAt] at h

theorem Value.childAt_tuple_eq {vs : List Value} {c : Value} {e : PathElem}
    (h : (Value.tuple vs).childAt e = some c) : ∃ j, e = .field j ∧ vs[j]? = some c := by
  cases e with
  | field j => exact ⟨j, rfl, h⟩
  | _ => simp [Value.childAt] at h

/-- The crossed-node property of a walk below a wrap at `P`: every crossed node has no hard
    initial lifetime, except the wrapped node itself (at `P`). -/
def Value.WalkTree.WrapGood {v v' : Value} (P : PathElems) (t : Value.WalkTree v v') : Prop :=
  ∀ P' x, t.Crossed P' → Read v P' x → x.hardInitLfts = ∅ ∨ P' = P

theorem Value.WalkTree.wrapGood_same {v : Value} {P : PathElems} :
    (Value.WalkTree.same v).WrapGood P :=
  fun _ _ hcr _ => nomatch hcr

/-- **The walk of a write at depth crosses only its spine and the written node**: along a
    structural path the crossed nodes have no hard initial lifetime; at the endpoint, the walk of
    the node `c` to the new node `nv` is given (`Value.walkTree_wrapAt`, with the crossed nodes
    tracked). -/
theorem Value.walkTree_writeAt_crossed {c nv : Value}
    (hleaf : Nonempty {t : Value.WalkTree c nv // t.WrapGood []}) :
    ∀ (P : PathElems) {v v' : Value}, v.StructAlong P → Read v P c → Write v P nv v' →
      Nonempty {t : Value.WalkTree v v' // t.WrapGood P}
  | [], v, v', _, hr, hw => by
      obtain rfl := Read.det hr (.base rfl rfl)
      cases hw with
      | base _ ho =>
          subst ho
          exact hleaf
      | _ => simp_all
  | e :: P, v, v', hP, hr, hw => by
      cases v with
      | box w =>
          cases e with
          | deref =>
              simp only [Value.StructAlong] at hP
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  obtain ⟨-, rfl⟩ := Value.childAt_box_eq hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_crossed hleaf P hP hdr hin
                  refine ⟨⟨.node (Value.walkShape_box _ _) (fun e c c' _ hc hc' => by
                      rw [(Value.childAt_box_eq hc).2, (Value.childAt_box_eq hc').2]
                      exact t), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨rfl, rfl⟩ := Value.childAt_box_eq hc₁
                      obtain ⟨-, rfl⟩ := Value.childAt_box_eq hc₁'
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      obtain ⟨-, rfl⟩ := Value.childAt_box_eq hd
                      exact (ht P₁ x hcr₁ hdx).imp_right (congrArg _)
              | _ => simp_all
          | _ => exact hP.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref =>
              simp only [Value.StructAlong] at hP
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_crossed hleaf P hP hdr hin
                  refine ⟨⟨.node (Value.walkShape_mutBorrow _ _ _ _ _ _ _)
                    (fun e c c' _ hc hc' => by
                      rw [(Value.childAt_mutBorrow_eq hc).2, (Value.childAt_mutBorrow_eq hc').2]
                      exact t), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨rfl, rfl⟩ := Value.childAt_mutBorrow_eq hc₁
                      obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hc₁'
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hd
                      exact (ht P₁ x hcr₁ hdx).imp_right (congrArg _)
              | _ => simp_all
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨u, hu, hPu⟩ := hP
              cases hw with
              | fieldTuple hv hget hp ho hin =>
                  cases hv; cases hp; subst ho
                  rw [hu] at hget
                  cases hget
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hu, Option.some.injEq] at hd
                  subst hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_crossed hleaf P hPu hdr hin
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hu).1
                  rename_i vi
                  refine ⟨⟨.node (Value.walkShape_tuple hi _) (fun e c c' _ hc hc' => by
                    cases e with
                    | field j =>
                        have hc2 : vs[j]? = some c := hc
                        exact if hj : j = i then
                          have h1 : u = c := Option.some.inj (hu.symm.trans (hj ▸ hc2))
                          have hc3 : (vs.set i vi)[j]? = some c' := hc'
                          have h2 : vi = c' := Option.some.inj
                            ((List.getElem?_set_self hi).symm.trans (hj ▸ hc3))
                          h1 ▸ h2 ▸ t
                        else
                          have hc3 : (vs.set i vi)[j]? = some c' := hc'
                          have h3 : c = c' := Option.some.inj (hc2.symm.trans
                            ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                          h3 ▸ .same c
                    | _ => exact absurd hc (by simp [Value.childAt])), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
                      subst hdc
                      cases e₁ with
                      | field j =>
                          have hc2 : vs[j]? = some c₁ := hc₁
                          dsimp only at hcr₁
                          by_cases hj : j = i
                          · subst hj
                            have e1 : u = c₁ := Option.some.inj (hu.symm.trans hc2)
                            have hc3 : (vs.set j vi)[j]? = some c₁' := hc₁'
                            have e2 : vi = c₁' := Option.some.inj
                              ((List.getElem?_set_self hi).symm.trans hc3)
                            subst e1 e2
                            rw [dif_pos rfl] at hcr₁
                            exact (ht P₁ x hcr₁ hdx).imp_right (congrArg _)
                          · rw [dif_neg hj] at hcr₁
                            have hc3 : (vs.set i vi)[j]? = some c₁' := hc₁'
                            have e3 : c₁ = c₁' := Option.some.inj (hc2.symm.trans
                              ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                            subst e3
                            exact .inl ((Value.WalkTree.wrapGood_same (P := P₁ ++ [.bot]) P₁ x hcr₁ hdx).resolve_right
                              (by simp))
                      | _ => exact absurd hc₁ (by simp [Value.childAt])
              | _ => simp_all
          | _ => exact hP.elim
      | adt T n cons h τs vs ηs ζ φ =>
          cases e with
          | field i =>
              cases cons with
              | false => exact hP.elim
              | true =>
                  obtain ⟨u, hu, hPu⟩ := hP
                  cases hw with
                  | fieldAdt hv hget hp ho hin =>
                      cases hv; cases hp; subst ho
                      rw [hu] at hget
                      cases hget
                      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, hu, Option.some.injEq] at hd
                      subst hd
                      obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_crossed hleaf P hPu hdr hin
                      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hu).1
                      rename_i vi
                      refine ⟨⟨.node (Value.walkShape_adt hi _) (fun e c c' _ hc hc' => by
                        cases e with
                        | field j =>
                            have hc2 : vs[j]? = some c := hc
                            exact if hj : j = i then
                              have h1 : u = c := Option.some.inj (hu.symm.trans (hj ▸ hc2))
                              have hc3 : (vs.set i vi)[j]? = some c' := hc'
                              have h2 : vi = c' := Option.some.inj
                                ((List.getElem?_set_self hi).symm.trans (hj ▸ hc3))
                              h1 ▸ h2 ▸ t
                            else
                              have hc3 : (vs.set i vi)[j]? = some c' := hc'
                              have h3 : c = c' := Option.some.inj (hc2.symm.trans
                                ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                              h3 ▸ .same c
                        | _ => exact absurd hc (by simp [Value.childAt])), fun P' x hcr hx => ?_⟩⟩
                      cases hcr with
                      | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                      | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                          obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                          have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
                          subst hdc
                          cases e₁ with
                          | field j =>
                              have hc2 : vs[j]? = some c₁ := hc₁
                              dsimp only at hcr₁
                              by_cases hj : j = i
                              · subst hj
                                have e1 : u = c₁ := Option.some.inj (hu.symm.trans hc2)
                                have hc3 : (vs.set j vi)[j]? = some c₁' := hc₁'
                                have e2 : vi = c₁' := Option.some.inj
                                  ((List.getElem?_set_self hi).symm.trans hc3)
                                subst e1 e2
                                rw [dif_pos rfl] at hcr₁
                                exact (ht P₁ x hcr₁ hdx).imp_right (congrArg _)
                              · rw [dif_neg hj] at hcr₁
                                have hc3 : (vs.set i vi)[j]? = some c₁' := hc₁'
                                have e3 : c₁ = c₁' := Option.some.inj (hc2.symm.trans
                                  ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                                subst e3
                                exact .inl ((Value.WalkTree.wrapGood_same (P := P₁ ++ [.bot]) P₁ x hcr₁ hdx).resolve_right
                                  (by simp))
                          | _ => exact absurd hc₁ (by simp [Value.childAt])
                  | _ => simp_all
          | _ => exact hP.elim
      | _ =>
          cases e with
          | _ => exact hP.elim

/-- The crossed-node property of a walk along a spine `P`: every crossed node has no hard
    initial lifetime or lies on `P`. -/
def Value.WalkTree.SpineGood {v v' : Value} (P : PathElems) (t : Value.WalkTree v v') : Prop :=
  ∀ P' x, t.Crossed P' → Read v P' x → x.hardInitLfts = ∅ ∨ ∃ S, P = P' ++ S

theorem Value.WalkTree.WrapGood.spineGood {v v' : Value} {t : Value.WalkTree v v'}
    (h : t.WrapGood []) : t.SpineGood [] := fun P' x hcr hx =>
  (h P' x hcr hx).imp_right fun h' => ⟨[], by rw [h']; rfl⟩

/-- Fake mutable loans keep their walk shape. -/
theorem Value.walkShape_fakeMutLoan (α : Option Lifetime) (w w' : Value) :
    (Value.fakeMutLoan α w).WalkShape (.fakeMutLoan α w') where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := subset_rfl
  ctor := rfl
  fold := rfl
  init := rfl

/-- Shared loans keep their walk shape. -/
theorem Value.walkShape_shrLoan (vis : Bool) (ℓ : LoanId) (α : Option Lifetime) (w w' : Value) :
    (Value.shrLoan vis ℓ α w).WalkShape (.shrLoan vis ℓ α w') where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := subset_rfl
  ctor := rfl
  fold := rfl
  init := rfl

/-- Reserved loans (`res = true`) keep their walk shape. -/
theorem Value.walkShape_resLoan (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p : BC.Ty) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
    (τs : List BC.Ty) (w w' : Value) :
    (Value.resLoan true ℓ α₀ α τ_p w vis β₀ β τ_f τs).WalkShape
      (.resLoan true ℓ α₀ α τ_p w' vis β₀ β τ_f τs) where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := subset_rfl
  ctor := rfl
  fold := rfl
  init := rfl

/-- Conditionals keep their walk shape. -/
theorem Value.walkShape_ifThenElse (s : SymbolicId) (b : Bool) (τ_i_0 τ : BC.Ty)
    (w w' : Value) :
    (Value.ifThenElse s b w τ_i_0 τ).WalkShape (.ifThenElse s b w' τ_i_0 τ) where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := subset_rfl
  ctor := rfl
  fold := rfl
  init := rfl

/-- Activated reserved borrows keep their walk shape. -/
theorem Value.walkShape_activatedResBorrow (α : Option Lifetime) (τ_p : BC.Ty)
    (β : Option Lifetime) (τ_f : BC.Ty) (w w' : Value) :
    (Value.activatedResBorrow α τ_p β τ_f w).WalkShape (.activatedResBorrow α τ_p β τ_f w') where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := subset_rfl
  ctor := rfl
  fold := rfl
  init := rfl

/-- Activated reserved loans keep their walk shape. -/
theorem Value.walkShape_activatedResLoan (α : Option Lifetime) (τ_p τ_c : BC.Ty)
    (β : Option Lifetime) (τ_f : BC.Ty) (w w' : Value) :
    (Value.activatedResLoan α τ_p τ_c β τ_f w).WalkShape
      (.activatedResLoan α τ_p τ_c β τ_f w') where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := subset_rfl
  ctor := rfl
  fold := rfl
  init := rfl

/-- The walk through a node with a single child `w` at `e`, kept in shape. -/
theorem Value.walkTree_single {v v' w w' : Value} {e : PathElem} {P : PathElems}
    (hs : v.WalkShape v') (hc : ∀ e' c, v.childAt e' = some c → e' = e ∧ c = w)
    (hc' : ∀ e' c, v'.childAt e' = some c → e' = e ∧ c = w')
    (t : {t : Value.WalkTree w w' // t.SpineGood P}) :
    Nonempty {t : Value.WalkTree v v' // t.SpineGood (e :: P)} := by
  obtain ⟨t, ht⟩ := t
  refine ⟨⟨.node hs (fun e₁ c c' _ h1 h2 => by
      rw [(hc e₁ c h1).2, (hc' e₁ c' h2).2]
      exact t), fun P' x hcr hx => ?_⟩⟩
  cases hcr with
  | node => exact .inr ⟨e :: P, rfl⟩
  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
      obtain ⟨rfl, rfl⟩ := hc e₁ c₁ hc₁
      obtain ⟨-, rfl⟩ := hc' _ c₁' hc₁'
      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
      obtain ⟨-, rfl⟩ := hc _ d hd
      exact (ht P₁ x hcr₁ hdx).imp_right fun ⟨S, hS⟩ => ⟨S, by rw [hS]; rfl⟩

/-- **The walk of a write along a loan spine** (`Value.LoanSpineAlong`): as
    `Value.walkTree_writeAt_crossed`; every crossed node has no hard initial lifetime or lies on
    the spine (a reserved loan crossed keeps its hard initial lifetimes). -/

theorem Value.walkTree_writeAt_spine {c nv : Value} {act : Bool}
    (hleaf : Nonempty {t : Value.WalkTree c nv // t.SpineGood []}) :
    ∀ (P : PathElems) {v v' : Value}, v.LoanSpineAlong act P → Read v P c → Write v P nv v' →
      Nonempty {t : Value.WalkTree v v' // t.SpineGood P}
  | [], v, v', _, hr, hw => by
      obtain rfl := Read.det hr (.base rfl rfl)
      cases hw with
      | base _ ho =>
          subst ho
          exact hleaf
      | _ => simp_all
  | e :: P, v, v', hP, hr, hw => by
      cases v with
      | box w =>
          cases e with
          | deref =>
              simp only [Value.LoanSpineAlong] at hP
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  obtain ⟨-, rfl⟩ := Value.childAt_box_eq hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine hleaf P hP hdr hin
                  refine ⟨⟨.node (Value.walkShape_box _ _) (fun e c c' _ hc hc' => by
                      rw [(Value.childAt_box_eq hc).2, (Value.childAt_box_eq hc').2]
                      exact t), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨rfl, rfl⟩ := Value.childAt_box_eq hc₁
                      obtain ⟨-, rfl⟩ := Value.childAt_box_eq hc₁'
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      obtain ⟨-, rfl⟩ := Value.childAt_box_eq hd
                      exact (ht P₁ x hcr₁ hdx).imp_right
                        fun ⟨S, hS⟩ => ⟨S, by rw [hS]; rfl⟩
              | _ => simp_all
          | _ => exact hP.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref =>
              simp only [Value.LoanSpineAlong] at hP
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine hleaf P hP hdr hin
                  refine ⟨⟨.node (Value.walkShape_mutBorrow _ _ _ _ _ _ _)
                    (fun e c c' _ hc hc' => by
                      rw [(Value.childAt_mutBorrow_eq hc).2, (Value.childAt_mutBorrow_eq hc').2]
                      exact t), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨rfl, rfl⟩ := Value.childAt_mutBorrow_eq hc₁
                      obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hc₁'
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hd
                      exact (ht P₁ x hcr₁ hdx).imp_right
                        fun ⟨S, hS⟩ => ⟨S, by rw [hS]; rfl⟩
              | _ => simp_all
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨u, hu, hPu⟩ := hP
              cases hw with
              | fieldTuple hv hget hp ho hin =>
                  cases hv; cases hp; subst ho
                  rw [hu] at hget
                  cases hget
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hu, Option.some.injEq] at hd
                  subst hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine hleaf P hPu hdr hin
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hu).1
                  rename_i vi
                  refine ⟨⟨.node (Value.walkShape_tuple hi _) (fun e c c' _ hc hc' => by
                    cases e with
                    | field j =>
                        have hc2 : vs[j]? = some c := hc
                        exact if hj : j = i then
                          have h1 : u = c := Option.some.inj (hu.symm.trans (hj ▸ hc2))
                          have hc3 : (vs.set i vi)[j]? = some c' := hc'
                          have h2 : vi = c' := Option.some.inj
                            ((List.getElem?_set_self hi).symm.trans (hj ▸ hc3))
                          h1 ▸ h2 ▸ t
                        else
                          have hc3 : (vs.set i vi)[j]? = some c' := hc'
                          have h3 : c = c' := Option.some.inj (hc2.symm.trans
                            ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                          h3 ▸ .same c
                    | _ => exact absurd hc (by simp [Value.childAt])), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
                      subst hdc
                      cases e₁ with
                      | field j =>
                          have hc2 : vs[j]? = some c₁ := hc₁
                          dsimp only at hcr₁
                          by_cases hj : j = i
                          · subst hj
                            have e1 : u = c₁ := Option.some.inj (hu.symm.trans hc2)
                            have hc3 : (vs.set j vi)[j]? = some c₁' := hc₁'
                            have e2 : vi = c₁' := Option.some.inj
                              ((List.getElem?_set_self hi).symm.trans hc3)
                            subst e1 e2
                            rw [dif_pos rfl] at hcr₁
                            exact (ht P₁ x hcr₁ hdx).imp_right
                              fun ⟨S, hS⟩ => ⟨S, by rw [hS]; rfl⟩
                          · rw [dif_neg hj] at hcr₁
                            have hc3 : (vs.set i vi)[j]? = some c₁' := hc₁'
                            have e3 : c₁ = c₁' := Option.some.inj (hc2.symm.trans
                              ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                            subst e3
                            exact .inl ((Value.WalkTree.wrapGood_same (P := P₁ ++ [.bot]) P₁ x hcr₁ hdx).resolve_right
                              (by simp))
                      | _ => exact absurd hc₁ (by simp [Value.childAt])
              | _ => simp_all
          | _ => exact hP.elim
      | adt T n cons h τs vs ηs ζ φ =>
          cases e with
          | field i =>
              cases cons with
              | false => exact hP.elim
              | true =>
                  obtain ⟨u, hu, hPu⟩ := hP
                  cases hw with
                  | fieldAdt hv hget hp ho hin =>
                      cases hv; cases hp; subst ho
                      rw [hu] at hget
                      cases hget
                      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, hu, Option.some.injEq] at hd
                      subst hd
                      obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine hleaf P hPu hdr hin
                      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hu).1
                      rename_i vi
                      refine ⟨⟨.node (Value.walkShape_adt hi _) (fun e c c' _ hc hc' => by
                        cases e with
                        | field j =>
                            have hc2 : vs[j]? = some c := hc
                            exact if hj : j = i then
                              have h1 : u = c := Option.some.inj (hu.symm.trans (hj ▸ hc2))
                              have hc3 : (vs.set i vi)[j]? = some c' := hc'
                              have h2 : vi = c' := Option.some.inj
                                ((List.getElem?_set_self hi).symm.trans (hj ▸ hc3))
                              h1 ▸ h2 ▸ t
                            else
                              have hc3 : (vs.set i vi)[j]? = some c' := hc'
                              have h3 : c = c' := Option.some.inj (hc2.symm.trans
                                ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                              h3 ▸ .same c
                        | _ => exact absurd hc (by simp [Value.childAt])), fun P' x hcr hx => ?_⟩⟩
                      cases hcr with
                      | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                      | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                          obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                          have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
                          subst hdc
                          cases e₁ with
                          | field j =>
                              have hc2 : vs[j]? = some c₁ := hc₁
                              dsimp only at hcr₁
                              by_cases hj : j = i
                              · subst hj
                                have e1 : u = c₁ := Option.some.inj (hu.symm.trans hc2)
                                have hc3 : (vs.set j vi)[j]? = some c₁' := hc₁'
                                have e2 : vi = c₁' := Option.some.inj
                                  ((List.getElem?_set_self hi).symm.trans hc3)
                                subst e1 e2
                                rw [dif_pos rfl] at hcr₁
                                exact (ht P₁ x hcr₁ hdx).imp_right
                                  fun ⟨S, hS⟩ => ⟨S, by rw [hS]; rfl⟩
                              · rw [dif_neg hj] at hcr₁
                                have hc3 : (vs.set i vi)[j]? = some c₁' := hc₁'
                                have e3 : c₁ = c₁' := Option.some.inj (hc2.symm.trans
                                  ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                                subst e3
                                exact .inl ((Value.WalkTree.wrapGood_same (P := P₁ ++ [.bot]) P₁ x hcr₁ hdx).resolve_right
                                  (by simp))
                          | _ => exact absurd hc₁ (by simp [Value.childAt])
                  | _ => simp_all
          | _ => exact hP.elim
      | fakeMutLoan α w =>
          cases e with
          | loan =>
              cases hw with
              | fakeMutLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spine hleaf P hP hdr hin
                  exact Value.walkTree_single (Value.walkShape_fakeMutLoan α _ _) (fun e' c h => by
                      cases e' with
                      | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | shrLoan vis ℓ α w =>
          cases e with
          | loan =>
              cases hw with
              | shrLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spine hleaf P hP hdr hin
                  exact Value.walkTree_single (Value.walkShape_shrLoan vis ℓ α _ _) (fun e' c h => by
                      cases e' with
                      | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | ifThenElse s b w τ_i_0 τ =>
          cases e with
          | ifThenElse =>
              cases hw with
              | ifThenElse hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spine hleaf P hP hdr hin
                  exact Value.walkTree_single (Value.walkShape_ifThenElse s b τ_i_0 τ _ _) (fun e' c h => by
                      cases e' with
                      | ifThenElse => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | ifThenElse => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
          cases res with
          | false =>
              cases e with
              | _ => exact hP.elim
          | true =>
              cases e with
              | loan =>
                  cases hw with
                  | resLoan hv hp ho hin =>
                      cases hv; cases hp; subst ho
                      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                      obtain ⟨t⟩ := Value.walkTree_writeAt_spine hleaf P hP hdr hin
                      exact Value.walkTree_single
                        (Value.walkShape_resLoan ℓ α₀ α τ_p vis β₀ β τ_f τs _ _) (fun e' c h => by
                          cases e' with
                          | loan =>
                              simp only [Value.childAt, Option.some.injEq] at h
                              exact ⟨rfl, h.symm⟩
                          | _ => simp [Value.childAt] at h)
                        (fun e' c h => by
                          cases e' with
                          | loan =>
                              simp only [Value.childAt, Option.some.injEq] at h
                              exact ⟨rfl, h.symm⟩
                          | _ => simp [Value.childAt] at h) t
                  | _ => simp_all
              | _ => exact hP.elim
      | activatedResBorrow α τ_p β τ_f w =>
          cases e with
          | loan =>
              obtain ⟨-, hPv⟩ := hP
              cases hw with
              | activatedResBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spine hleaf P hPv hdr hin
                  exact Value.walkTree_single (Value.walkShape_activatedResBorrow α τ_p β τ_f _ _) (fun e' c h => by
                      cases e' with
                      | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | activatedResLoan α τ_p τ_c β τ_f w =>
          cases e with
          | loan =>
              obtain ⟨-, hPv⟩ := hP
              cases hw with
              | activatedResLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spine hleaf P hPv hdr hin
                  exact Value.walkTree_single (Value.walkShape_activatedResLoan α τ_p τ_c β τ_f _ _) (fun e' c h => by
                      cases e' with
                      | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨u, hu, hPu⟩ := hP
              cases hw with
              | fieldVariants hv hget hp ho hin =>
                  cases hv; cases hp; subst ho
                  rw [hu] at hget
                  cases hget
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hu, Option.some.injEq] at hd
                  subst hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine hleaf P hPu hdr hin
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hu).1
                  rename_i vi
                  refine ⟨⟨.node (Value.walkShape_variants hi _) (fun e c c' _ hc hc' => by
                    cases e with
                    | field j =>
                        have hc2 : vs[j]? = some c := hc
                        exact if hj : j = i then
                          have h1 : u = c := Option.some.inj (hu.symm.trans (hj ▸ hc2))
                          have hc3 : (vs.set i vi)[j]? = some c' := hc'
                          have h2 : vi = c' := Option.some.inj
                            ((List.getElem?_set_self hi).symm.trans (hj ▸ hc3))
                          h1 ▸ h2 ▸ t
                        else
                          have hc3 : (vs.set i vi)[j]? = some c' := hc'
                          have h3 : c = c' := Option.some.inj (hc2.symm.trans
                            ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                          h3 ▸ .same c
                    | _ => exact absurd hc (by simp [Value.childAt])), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
                      subst hdc
                      cases e₁ with
                      | field j =>
                          have hc2 : vs[j]? = some c₁ := hc₁
                          dsimp only at hcr₁
                          by_cases hj : j = i
                          · subst hj
                            have e1 : u = c₁ := Option.some.inj (hu.symm.trans hc2)
                            have hc3 : (vs.set j vi)[j]? = some c₁' := hc₁'
                            have e2 : vi = c₁' := Option.some.inj
                              ((List.getElem?_set_self hi).symm.trans hc3)
                            subst e1 e2
                            rw [dif_pos rfl] at hcr₁
                            exact (ht P₁ x hcr₁ hdx).imp_right
                              fun ⟨S, hS⟩ => ⟨S, by rw [hS]; rfl⟩
                          · rw [dif_neg hj] at hcr₁
                            have hc3 : (vs.set i vi)[j]? = some c₁' := hc₁'
                            have e3 : c₁ = c₁' := Option.some.inj (hc2.symm.trans
                              ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                            subst e3
                            exact .inl ((Value.WalkTree.wrapGood_same (P := P₁ ++ [.bot]) P₁ x hcr₁ hdx).resolve_right
                              (by simp))
                      | _ => exact absurd hc₁ (by simp [Value.childAt])
              | _ => simp_all
          | _ => exact hP.elim
      | _ =>
          cases e with
          | _ => exact hP.elim

/-- **The walk of a wrap at depth crosses only its spine and the wrapped node** (the wrap
    instance of `Value.walkTree_writeAt_crossed`). -/
theorem Value.walkTree_wrapAt_crossed (τ_b : BC.Ty) (P : PathElems) {v c v' : Value}
    (hP : v.StructAlong P) (hr : Read v P c) (hw : Write v P (.bot (some c) τ_b) v') :
    Nonempty {t : Value.WalkTree v v' // t.WrapGood P} :=
  Value.walkTree_writeAt_crossed ⟨⟨.wrapBot τ_b (.same _), fun P' x hcr hx => by
    cases hcr with
    | wrapBot hcr' => exact Value.WalkTree.wrapGood_same P' x hcr' hx
    | wrapBotSelf => exact .inr rfl⟩⟩ P hP hr hw

/-- **Outer WRAP, retarget data, given the field retyping** (`reports/bc3-hcs-design-v17.md` R6.2,
    R10.4, any frame): a depth
    wrap below folded values (`Env.WrapStepAtDepthF`, its data given explicitly) at a named binding
    of any frame, outer frames included, is a Reorg-Subtype keeping the BC view and the anchor
    pairs, with `Env.RetargetFacts` from the FKS-free part of the source. `outer_revealed_covered`
    is carried by `Env.OuterRevealedCovered.walk` along the wrap's walk, whose crossed nodes other
    than the wrapped node `c` have no hard initial lifetime (`Value.walkTree_wrapAt_crossed`); for
    `c` itself P37 (b) is the hypothesis `hP37`. The retyping of the wrapped field against its
    declared type at the folded value's index is the premise `hrt`. -/
theorem Env.RetargetFacts.wrapAtDepthF_outerRt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {c : Value} {τ_b : BC.Ty} {f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].StructAlong P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hrt : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] →
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c)
    (hcomp : CompatType D c τ_b) (hτb : BC.Ty.WellFormed D Δ.toBC τ_b)
    (hP37 : vs[k].ForgetFreeAlong P → ∀ a ∈ c.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.RetargetFacts D Δ Γ Ω (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ := Env.wrapAtDepthF_reorg hwf hinv.borrowDepAcyclic
    hinv.closedCycles hk hget hQ hrK hwK hwfK hP hrc hwP hcwf hforg hcomp hτb hrt
    (Env.VariantsValid.of_hidden_ro hwf.allLive hinv.hiddenWf.2.2.1)
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq (by simp [Value.IsContentContainer])])
  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_wrapAt_crossed τ_b P hP hrc hwP
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
    refine Env.OuterRevealedCovered.walk hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK
      hctK hKc hwe t (fun P' y hcr hy hff a ha' => ?_) (fun a => by rw [hh]) hb.hctx_eq
    rcases ht P' y hcr hy with h0 | rfl
    · rw [h0] at ha'
      exact absurd ha' (Finset.notMem_empty a)
    · cases Read.det hy hrc
      exact hP37 hff a ha'
  exact ⟨hr, Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin'
    (Write.resKept_wrapAtDepth hk hrK hwK hrc hwP) horc
    (fun _ => Value.AnchStep_m155I.fold_m158I hrK hwK), hto, ha⟩

/-- **Outer WRAP, retarget data** (`reports/bc3-hcs-design-v17.md` R6.2, R10.4, any frame): a depth
    wrap below folded values (`Env.WrapStepAtDepthF`, its data given explicitly) at a named binding
    of any frame, outer frames included, is a Reorg-Subtype keeping the BC view and the anchor
    pairs, with `Env.RetargetFacts` from the FKS-free part of the source. `outer_revealed_covered`
    is carried by `Env.OuterRevealedCovered.walk` along the wrap's walk, whose crossed nodes other
    than the wrapped node `c` have no hard initial lifetime (`Value.walkTree_wrapAt_crossed`); for
    `c` itself P37 (b) is the hypothesis `hP37`. The field retyping (`BC.Subtype.replace_botAt`)
    needs the wrap path to cross no dead mutable borrow of the declared field type in its context
    (`hlive`). -/
theorem Env.RetargetFacts.wrapAtDepthF_outer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {c : Value} {τ_b A : BC.Ty} {f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].StructAlong P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hbot : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.bot A) ∧
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC)
    (hlive : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.PathLive ((Env.hctx Γ Ω).killOpt ζ) (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
          (PathElems.toBCBB P))
    (hcA : BC.Compat D A (.bot τ_b))
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c)
    (hcomp : CompatType D c τ_b) (hτb : BC.Ty.WellFormed D Δ.toBC τ_b)
    (hP37 : vs[k].ForgetFreeAlong P → ∀ a ∈ c.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.RetargetFacts D Δ Γ Ω (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).anchors = Ω.anchors := by
  have hD : D.WellFormed := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive.declsWf
  refine Env.RetargetFacts.wrapAtDepthF_outerRt hinv hk hget hQ hrK hwK hwfK hP hrc hwP ?_ hcwf
    hforg hcomp hτb hP37
  intro T_d hT hk' htf
  obtain ⟨hst, hwfτ⟩ := hbot T_d hT hk'
  have hl := hlive T_d hT hk'
  rw [PathElems.toBCBB_eq_toBCS] at hl
  exact BC.Subtype.replace_botAt hD htf (((hwfK.foldedField hk).1.weak hD).toBCWF) hwfτ
    (by simpa only [Value.toBC] using Write.toBC_replaceAt_struct P hP hrc hwP) hst hcA hl

/-- **F‴ₕ across a rewrite of a node inside a folded field of a named binding, from the source's
    `sim_inv`** (round m203A, plan K3 of `reports/bc3-wC-m193.md`): the folded field `k` of the
    fold read at the folded spine `Q`, a folded spine `P` in it to the rewritten node `N`, the new
    node `u` with the rider `Value.MbFoldBackLeK_m126D`; `Env.FksViewHidUnprot_m112D.rewrite_m119D`
    at the folded spine `Q ++ .field k :: P` (not visible: inside a folded value). No row
    `Env.SimKitOpen.fksVA`. -/
theorem Env.SimInvariant.fksField_m203A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {N u f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false αs τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false αs τs (vs.set k f') ηs ζ φ) out)
    (hPf : vs[k].FoldedSpineAlong P) (hrN : Read vs[k] P N) (hwP : Write vs[k] P u f')
    (hH : (Ω.update i out).hidden = Ω.hidden) (hA : (Ω.update i out).anchors = Ω.anchors)
    (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N u)
    (hcrossV : Ω.curFrame.bindings.length ≤ i →
      ∀ (P₁ : PathElems) (e : PathElem) (T' : PathElems) (ℓ : LoanId) (α₀ a : Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w w' : Value),
        P = P₁ ++ e :: T' → Read vs[k] P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        Read f' P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
        a ≠ α₀ → a ∈ Ω.hidden → a ∉ Env.prot Γ Ω →
        ¬ Ω.InsideFoldedHidingChain ⟨i, Q ++ .field k :: P₁⟩ a →
        HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w' τ_p) :
    Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [] (Ω.update i out)) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hkc : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hkc' : (vs.set k f')[k]? = some f' := List.getElem?_set_self hk
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl hkc rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) u out :=
    Write.append hrK (.fieldAdt rfl hkc rfl rfl hwP) hwK
  have hsK : (Value.adt T n false αs τs vs ηs ζ φ).FoldedSpineAlong (.field k :: P) :=
    show ∃ v, vs[k]? = some v ∧ v.FoldedSpineAlong P from ⟨vs[k], hkc, hPf⟩
  have hsp : root.FoldedSpineAlong (Q ++ .field k :: P) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, hsK⟩
  have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot
  have hp2 : Env.HiddenPinned2 Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenPinned2
  have hp2V : Env.CurHiddenPinned2V Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
  have hcons := Value.WellFormed.cons_hidden hD (hwf.bindingsWf _ hmem)
  rw [Env.consAnonList_nil]
  by_cases hi : i < Ω.curFrame.bindings.length
  · exact hsrc.rewrite_m119D hp2 hp2V hcons hi hget (fun a => by rw [hH]) (fun p => by rw [hA]) hsp
      (Value.not_visibleAlong_foldField_m77B hrK) hrAll hwAll hmb
  · refine hsrc.rewriteNV_guard_m375B hp2 hcons hget (fun a => by rw [hH]) (fun p => by rw [hA])
      hsp (fun R' _ _ _ _ _ _ _ => Value.not_visibleAlong_ext_m77B hrAll
        (Value.not_visibleAlong_foldField_m77B hrK) R') hrAll hwAll hmb ?_
    intro S e T' ℓ α₀ a τ_p_0 τ_p w w' hS hrS hrS' hnv' hne ha hanp hex
    rcases List.append_eq_append_iff.mp hS with ⟨Z, hSZ, hZP⟩ | ⟨Z, hQZ, hZT⟩
    · cases Z with
      | nil =>
          rw [List.append_nil] at hSZ
          subst hSZ
          cases Read.det hrK hrS
      | cons e' P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hZP
          obtain ⟨rfl, hPeq⟩ := hZP
          have hr₁ : Read vs[k] P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
            have h₁ := Read.down_m18 hrK (hSZ ▸ hrS)
            obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h₁
            simp only [Value.childAt, hkc, Option.some.injEq] at hc
            subst hc; exact hcr
          have hr₂ : Read f' P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
            have h₁ := Read.down_m18 hwK.readback (hSZ ▸ hrS')
            obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h₁
            simp only [Value.childAt, hkc', Option.some.injEq] at hc
            subst hc; exact hcr
          exact hcrossV (Nat.le_of_not_lt hi) P₁ e T' ℓ α₀ a τ_p_0 τ_p w w' hPeq hr₁ hr₂ hne ha hanp
            (hSZ ▸ hex)
    · cases Z with
      | nil =>
          rw [List.append_nil] at hQZ
          subst hQZ
          cases Read.det hrK hrS
      | cons e' Z' =>
          have hwe : Write root (Q ++ [.field k]) f' out :=
            Write.append hrK (.fieldAdt rfl hkc rfl rfl (.base rfl rfl)) hwK
          have hwe' : Write root (S ++ (e' :: Z' ++ [.field k])) f' out := by
            simpa only [hQZ, List.append_assoc] using hwe
          obtain ⟨n₁, out₁, hr₁, hw₁, hw₂⟩ := Write.split hwe'
          obtain rfl := Read.det hr₁ hrS
          obtain rfl := Read.det hw₂.readback hrS'
          have hrKS : Read (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) (e' :: Z')
              (.adt T n false αs τs vs ηs ζ φ) := Read.down_m18 hrS (hQZ ▸ hrK)
          have hto := Write.toBC_through hw₁ hrKS (by simp [Value.IsContentContainer])
          simp only [Value.toBC, BC.Ty.mutBorrow.injEq] at hto
          have hnv₀ : ¬ Ω.VisiblePath ⟨i, S⟩ := by
            intro hv
            have hq : ∀ (e₀ : PathElem) (R₀ : PathElems),
                (⟨i, S⟩ : Path) ≠ (⟨i, Q ++ .field k :: P⟩ : Path) ++ (e₀ :: R₀) := fun e₀ R₀ he => by
              have hl := congrArg (fun p : Path => p.projs.length) he
              simp [hQZ] at hl
            exact hnv' ((EnvWrite.visiblePath_iff (.base (by simp [Env.lookup, hget]) hwAll rfl)
              ⟨i, S⟩ hq).mpr hv)
          have hfold := hsrc ⟨i, S⟩ ℓ α₀ a τ_p_0 τ_p w (.base (by simp [Env.lookup, hget]) hrS)
            hnv₀ hne (.inr ⟨List.mem_toFinset.mpr ha, hanp, hex⟩)
          unfold HasType at hfold ⊢
          rwa [hto.2.2]

/-- **The rider of NORM** (round m203A): `MB(ℓ, α₀, α, …, w)` rewritten into `MB(ℓ, α₀, ∅, …, w)`;
    the new node is no live borrow with a current lifetime, its children are the old ones (and it
    is no fold). -/
theorem Value.MbFoldBack_m119D.mutBorrowNone_m203A {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} :
    Value.MbFoldBack_m119D (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
  refine ⟨fun R ℓ' α₀' a τ' τ'' w' h => ?_, fun R name w' h => ?_⟩
  · rcases Read.head_cases_frf h with ⟨-, he⟩ | ⟨e, R', c, rfl, hc, hcr⟩
    · cases he
    · refine ⟨e :: R', Read.cons_iff.mpr ⟨c, (Value.childAt_mutBorrow_view e).trans hc, hcr⟩,
        fun _ ch hi => ?_⟩
      obtain ⟨Q_f, e', S', T, n, αs, τs, υs, ηs, ζ, φ, hQ, hrf, hη⟩ := hi
      cases Q_f with
      | nil => cases Read.det (.base rfl rfl) hrf
      | cons e₁ Q₁ =>
          obtain ⟨c₁, hc₁, hcr₁⟩ := Read.cons_iff.mp hrf
          exact ⟨e₁ :: Q₁, e', S', T, n, αs, τs, υs, ηs, ζ, φ, hQ,
            Read.cons_iff.mpr ⟨c₁, (Value.childAt_mutBorrow_view e₁).trans hc₁, hcr₁⟩, hη⟩
  · rcases Read.head_cases_frf h with ⟨-, he⟩ | ⟨e, R', c, rfl, hc, hcr⟩
    · cases he
    · exact ⟨e :: R', Read.cons_iff.mpr ⟨c, (Value.childAt_mutBorrow_view e).trans hc, hcr⟩⟩

/-- **Outer WRAP keeps `sim_inv`, given the field retyping** (`hrt`):
    `Env.RetargetFacts.wrapAtDepthF_outerRt` with the full FKS wrapper. Round m172A: in an outer
    frame the wrap crosses no mutable borrow of the field (`hnb`, `Value.ZeroCross_m171C`), so every
    crossed position passes the gate vacuously (`Env.CrossAllGood_m171C.of_zeroCross`) and no row is
    read. Round m182B: `hnb` is the rows at the gate-failing crossed positions, in an outer frame
    (given the step's `Env.RetargetFacts`): vacuous at zero crossing
    (`Env.crossGateRows_of_crossAllGood_m172A`), proved under the gated crossing WRAP's guard
    (`Env.crossGateRows_of_exposedGood_m176C`); the good crossings by `Env.passRowsCrossGood_m22`
    inside `Env.RetargetFacts.passCrossed_m144A`. -/
theorem Env.SimInvariant.wrapAtDepthF_outerRt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {c : Value} {τ_b : BC.Ty} {f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].StructAlong P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hrt : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] →
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c)
    (hcomp : CompatType D c τ_b) (hτb : BC.Ty.WellFormed D Δ.toBC τ_b)
    (hP37 : vs[k].ForgetFreeAlong P → ∀ a ∈ c.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (hnb : Ω.curFrame.bindings.length ≤ i → Env.RetargetFacts D Δ Γ Ω (Ω.update i out) →
      Env.PassRowsAt D Δ Γ Ω (Ω.update i out) i (fun q =>
        ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁ ∧
          ¬ Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁))
    (hnbV : Ω.curFrame.bindings.length ≤ i →
      ∀ (P₁ : PathElems) (e : PathElem) (T' : PathElems) (ℓ : LoanId) (α₀ a : Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w w' : Value),
        P = P₁ ++ e :: T' → ¬ Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁ →
        Read vs[k] P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        Read f' P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
        a ≠ α₀ → a ∈ Ω.hidden → a ∉ Env.prot Γ Ω →
        ¬ Ω.InsideFoldedHidingChain ⟨i, Q ++ .field k :: P₁⟩ a →
        HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w' τ_p) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).hidden = Ω.hidden ∧
      (Ω.update i out).anchors = Ω.anchors := by
  /- round m144A: the folded value is unanchored (`hidden_wf`: no fold on a `⊥`-free path of a
     binding has an anchor) -/
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hrK.anchorsHidden
    (Value.FoldedSpineAlong.bot_not_mem_tuD hQ) (hhw.2.2.2 _ _ hmem)
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.wrapAtDepthF_outerRt hinv.toCore hk hget hQ hrK hwK hwfK hP hrc hwP
    hrt hcwf hforg hcomp hτb hP37
  /- the write path `Q ++ .field k :: P` (`reports/bc3-w1-r3.md` task 2′): the borrows off it
     and below the new `⊥` are kept; the residue is at the crossed positions -/
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwAll : Write root (Q ++ .field k :: P) (.bot (some c) τ_b) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hr₀ : EnvRead Ω ⟨i, Q ++ .field k :: P⟩ c :=
    .base hl (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc))
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.bot (some c) τ_b) (Ω.update i out) :=
    .base hl hwAll rfl
  /- round m144A: the crossing rows (`Env.RetargetFacts.passCrossed_m144A`), from the new field's
     well-formedness (as in `Env.wrapAtDepthF_reorg`) and the field re-check in `Γ^Ω` -/
  have hD : D.WellFormed := by
    have h' : Env.WellFormedAndLive D Δ Γ (Env.consAnonList [] Ω) := hinv.core.wellFormedAndLive
    exact h'.declsWf
  have hkill : (Env.hctx Γ Ω).killOpt none = Env.hctx Γ Ω :=
    BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  have hwff' : f'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD
      (Subtype.write_struct P hP hwff hrc hwP hrf.loanSet_subset fun Λ'' _ =>
        Subtype.bot_wrap hforg hcomp Λ''))
      (by unfold Value.WellFormed; exact ⟨hforg, hcomp, hcwf, hτb⟩)
  have hTd : ∃ T_d, D.HasTypeDecl T T_d ∧
      k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by
    have hwfK'' := hwfK
    obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -⟩ := hwfK''
    simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
    exact ⟨T_d, hT, hlen ▸ hk⟩
  have hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := fun T_d hT hk' => by
    have h' := hrt T_d hT hk' (hfield T_d hT hk').2
    rwa [hkill] at h'
  refine ⟨hr, hf.simInvariantKept hinv (Env.update_rest hget out)
    (fun q => Env.PassCrossedAt (Q ++ .field k :: P) q ∨
      (false = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S))
    (Env.update_keptFrom_pass hget hwAll
      (fun q => false = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S)
      fun e S _ _ _ _ _ _ _ hrd => ?_)
    (fun hi => Env.PassRowsAt.union Env.passCrossed_split_m144A
      (hf.passCrossed_m144A hinv hget hk hrK hwK hrc hwP (hwff'.weak hD).toBCWF hre hTd
        (hnb hi hf) fun _ _ _ _ _ _ _ h => by cases h).1
      (Env.PassRowsAt.of_node hew.read_written fun _ _ _ _ _ _ h => by cases h))
    (hllf := fun _ => by
      simpa [Env.consAnonList] using Env.LoansLandedOuter.update_deadEnd_m98I
        (by simpa [Env.consAnonList] using hinv.loansLandedOuter) hget hwAll
        (fun e Y hs => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
        (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
          (fun _ _ _ _ _ he => by cases he))
        (fun a => by rw [hf.hidden]) (fun p => by rw [hf.bindings.anchors_eq]))
    /- round m200B (plan K2): the promise clause across the `⊥`-wrap, no row
       `Env.SimKitOpen.subtypeRetarget` -/
    (hplf := fun _ => (hinv.outerLanding_botWrap_m193C hr₀ hew (fun a => by rw [hf.hidden])
      (fun p => by rw [hf.bindings.anchors_eq])).2)
    /- round m203A (plan K3): F‴ₕ across the `⊥`-wrap, no row `Env.SimKitOpen.fksVA` -/
    (hfvf := fun _ => hinv.fksField_m203A hk hget hQ hrK hwK
      (Value.LoanSpineAlong.foldedSpine (act := false) P (Value.StructAlong.loanSpine P hP)) hrc hwP
      hf.hidden ha (Value.MbFoldBack_m119D.botWrap_m119D.toK_m126D _)
      (fun hi P₁ e T' ℓ α₀ a τ_p_0 τ_p w w' hPeq hr₁ hr₂ hne ha' hanp hex => by
        by_cases hgood : Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁
        · obtain ⟨T_d, hT, hk'⟩ := hTd
          have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ Ω := by
            simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot
          have hr₀' : EnvRead Ω ⟨i, Q ++ .field k :: P₁⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
            .base hl (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hr₁))
          have hfold := hsrc _ ℓ α₀ a τ_p_0 τ_p w hr₀'
            (Env.not_visiblePath_below_folded hget hrK (.field k) P₁) hne
            (.inr ⟨List.mem_toFinset.mpr ha', hanp, hex⟩)
          exact (hgood vs[k] ℓ α₀ (some a) τ_p_0 τ_p w w' (List.getElem?_eq_getElem hk) hr₁ hr₂
            ((Env.hctx Γ Ω).killOpt (some a)) (BC.Ctx.Le.kill_self _ _) hfold T_d hT hk').hasType
            hD (BC.Ctx.Le.kill_self _ _) (hwff'.weak hD).toBCWF (hre T_d hT hk') hr₂
        · exact hnbV hi P₁ e T' ℓ α₀ a τ_p_0 τ_p w w' hPeq hgood hr₁ hr₂ hne ha' hanp hex))
    /- round m248B (R3 of `reports/bc3-wI-m238.md`): `outer_unexposed` across the `⊥`-wrap, a
       leaf write (`Env.MembersUnexposed_m210C.leaf_m248B`) -/
    (houf := fun _ => by
      simpa only [Env.consAnonList_nil] using
        (show Env.MembersUnexposed_m210C D Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerUnexposed).leaf_m248B hget
          (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc)) hwAll
          (fun e Y hs => by cases e <;> simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ he => by cases he) (by simp [Value.HoldsLiveRes])
          (fun p => by rw [ha]))
    /- round m354A: `outer_nf_syn` across the leaf write (`Env.OuterNFSyn_m349I.leaf_m354A`) -/
    (hnff := fun _ => by
      simpa only [Env.consAnonList_nil] using
        (show Env.OuterNFSyn_m349I Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerNFSyn).leaf_m354A hget
        (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc)) hwAll
        (fun e Y hs => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
        (Value.noSubjA_of_m402A rfl)
        (Env.frz_sub_of_iff_m367B subset_rfl (fun p => by rw [ha]))
        (Env.chain_sub_of_iff_m354A (fun a => by rw [hf.hidden]) (fun p => by rw [ha])))
    /- round m367B: `outer_mb_syn` across the same leaf write -/
    (hmbf := fun _ => by
      simpa only [Env.consAnonList_nil] using
        (show Env.OuterMbSyn_m353I Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerMbSyn).leaf_m367B hget
        (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc)) hwAll
        (fun e Y hs => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
        (fun _ _ _ _ _ _ he => by cases he)
        (Env.frz_sub_of_iff_m367B subset_rfl (fun p => by rw [ha]))
        (Env.chain_sub_of_iff_m354A (fun a => by rw [hf.hidden]) (fun p => by rw [ha])))
    (hpin2V := fun _ =>
      (show Env.CurHiddenPinned2V Γ Ω by
        simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V).writeBlocker hew
        (fun _ => trivial) (fun _ _ _ _ _ _ he => by cases he)
        (fun a => by rw [hf.hidden]) (fun p => by rw [ha])),
    hto, hf.hidden, ha⟩
  obtain ⟨u, hu, hus⟩ := EnvRead.split hrd
  obtain rfl := EnvRead.det hu hew.read_written
  obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hus
  cases e with
  | bot =>
      simp only [Value.childAt, Option.some.injEq] at hd
      subst hd
      refine EnvWrite.keptFrom_insertBot hr₀ hew (Env.update_sameBinder hget out)
        (EnvRead.append hr₀ hdS) ?_
      have hn := Env.not_visiblePath_below_folded hget hrK (.field k) (P ++ S)
      change ¬ Ω.VisiblePath ⟨i, (Q ++ .field k :: P) ++ S⟩
      simpa only [List.append_assoc, List.cons_append] using hn
  | var | deref | loan | cycle | field _ | ifThenElse => simp [Value.childAt] at hd

/-- **Outer WRAP keeps the FKS-free part of `sim_inv`** (R10.4; its full-`sim_inv` twin
    `Env.SimInvariant.wrapAtDepthF_outer` had no caller and was deleted in round m172A, the WRAP of
    the pass going through `Env.SimInvariant.wrapAtDepthF_outerRt`). -/
theorem Env.SimInvariantCore.wrapAtDepthF_outer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {c : Value} {τ_b A : BC.Ty} {f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].StructAlong P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hbot : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.bot A) ∧
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC)
    (hlive : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.PathLive ((Env.hctx Γ Ω).killOpt ζ) (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
          (PathElems.toBCBB P))
    (hcA : BC.Compat D A (.bot τ_b))
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c)
    (hcomp : CompatType D c τ_b) (hτb : BC.Ty.WellFormed D Δ.toBC τ_b)
    (hP37 : vs[k].ForgetFreeAlong P → ∀ a ∈ c.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariantCore D Δ Γ (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).hidden = Ω.hidden ∧
      (Ω.update i out).anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.wrapAtDepthF_outer hinv hk hget hQ hrK hwK hwfK hP hrc hwP hbot hlive hcA hcwf hforg hcomp hτb hP37
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

/-- Mutable borrows keep their walk shape across a change of the current lifetime. -/
theorem Value.walkShape_mutBorrow_view (ℓ : LoanId) (α₀ : Lifetime) (α β : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) :
    (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).WalkShape (.mutBorrow ℓ α₀ β τ_p_0 τ_p w) where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := rfl

/-- The walk of NORM's leaf: the borrow node is crossed (it has no hard initial lifetime), its
    content is kept. -/
theorem Value.walkTree_norm (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) :
    Nonempty {t : Value.WalkTree (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) // t.WrapGood []} := by
  refine ⟨⟨.node (Value.walkShape_mutBorrow_view ℓ α₀ α none τ_p_0 τ_p w)
    (fun e c c' _ hc hc' =>
      have h : c = c' :=
        Option.some.inj (hc.symm.trans ((Value.childAt_mutBorrow_view e).symm.trans hc'))
      h ▸ .same c), fun P' x hcr hx => ?_⟩⟩
  cases hcr with
  | node => exact .inr rfl
  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
      have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
      subst hdc
      have e3 : c₁ = c₁' :=
        Option.some.inj (hc₁.symm.trans ((Value.childAt_mutBorrow_view e₁).symm.trans hc₁'))
      subst e3
      exact .inl ((Value.WalkTree.wrapGood_same (P := P₁ ++ [.bot]) P₁ x hcr₁ hdx).resolve_right
        (by simp))

/-- **NORM in any frame, retarget data** (`reports/bc3-hcs-design-v17.md` §3.0, R6.3, R10.4): as
    `Env.RetargetFacts.wrapAtDepthF_outer`; the walk of the NORM crosses the loan spine and the
    borrow node; those with a hard initial lifetime (reserved loans) have it frozen or hidden
    (the step's premise). -/
theorem Env.RetargetFacts.normStepAtDepthF {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.NormStepAtDepthF D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ := h.reorg hwf hinv.borrowDepAcyclic hinv.closedCycles
    (Env.VariantsValid.of_hidden_ro hwf.allLive hinv.hiddenWf.2.2.1)
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
    f', act, hget, -, hrK, hwK, -, hP, -, hrc, hwP, hP37, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq (by simp [Value.IsContentContainer])])
  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine
    (let ⟨⟨t₀, ht₀⟩⟩ := Value.walkTree_norm ℓ α₀ α τ_p_0 τ_p w; ⟨⟨t₀, ht₀.spineGood⟩⟩)
    P hP hrc hwP
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
    by_cases hcur : i < Ω.curFrame.bindings.length
    · exact hinv.outerRevealedCovered.of_outFrames_hctx
        (fun p hp => by rwa [Env.outFrames_update_of_lt Ω i out hcur] at hp)
        (fun a => by rw [hh]) hb.hctx_eq
    refine Env.OuterRevealedCovered.walk hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK
      hctK hKc hwe t (fun P' y hcr hy hff a ha' => ?_) (fun a => by rw [hh]) hb.hctx_eq
    rcases ht P' y hcr hy with h0 | ⟨S, hS⟩
    · rw [h0] at ha'
      exact absurd ha' (Finset.notMem_empty a)
    · exact hP37 (Nat.le_of_not_lt hcur) P' S y hS hy hff a ha'
  exact ⟨hr, Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin'
    (Write.resKept_normAtDepth hk hrK hwK hrc hwP) horc
    (fun _ => Value.AnchStep_m155I.fold_m158I hrK hwK), hto, ha⟩

/-- **NORM keeps `sim_inv` in any frame** (`reports/bc3-hcs-design-v17.md` §3.0, R6.3):
    `Env.RetargetFacts.normStepAtDepthF` with the full FKS wrapper. Round m172A (G1 of
    `reports/bc3-wC-m171.md`): stated on the step's data (the `Env.NormStepAtDepthF` built from
    them), with the GUARD `hg` in an outer frame (`Env.NormGuard_m171C`: every crossed position
    and the normed node pass their gates), so the outer-class rows are proved and no row is read.
    Before round m172A it read the row `crossGate_m142D` at the gate-failing positions, false at
    m171C's crate KFFON (the crossed `X1` loses its full form). -/
theorem Env.NormStepAtDepthF.simInvariant_outer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {x : String} {root out : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w f' : Value} {act : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].LoanSpineAlong act P) (hact : act = true → BC.LftDead (Env.hctx Γ Ω) α)
    (hrc : Read vs[k] P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hwP : Write vs[k] P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) f')
    (hP37 : Ω.curFrame.bindings.length ≤ i → ∀ P' S x, P = P' ++ S → Read vs[k] P' x →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ x.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (hcwf : (.mutBorrow ℓ α₀ α τ_p_0 τ_p w : Value).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hg : Ω.curFrame.bindings.length ≤ i →
      Env.NormGuard_m171C D Δ Γ Ω root Q T n αs τs vs ηs k f' P) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).hidden = Ω.hidden ∧
      (Ω.update i out).anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.normStepAtDepthF hinv.toCore
    ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w, f', act,
      hget, hQ, hrK, hwK, hwfK, hP, hact, hrc, hwP, hP37, hcwf, hre, rfl⟩
  /- the write path `Q ++ .field k :: P` (`reports/bc3-w1-r3.md` task 2′): the borrows off it
     and below the normalised borrow are kept; the residue is at the crossed positions and at
     the normalised borrow itself -/
  /- round m144A: the folded value is unanchored (`hidden_wf`) -/
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hrK.anchorsHidden
    (Value.FoldedSpineAlong.bot_not_mem_tuD hQ) (hhw.2.2.2 _ _ hmem)
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  /- the new field is well formed (as in `Env.NormStepAtDepthF.reorg`), the re-check is in `Γ^Ω`:
     the data of `Env.RetargetFacts.passCrossed_m144A` -/
  have hD : D.WellFormed := by
    have h' : Env.WellFormedAndLive D Δ Γ (Env.consAnonList [] Ω) := hinv.core.wellFormedAndLive
    exact h'.declsWf
  have hkill : (Env.hctx Γ Ω).killOpt none = Env.hctx Γ Ω :=
    BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hsubf : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet
      vs[k] f' :=
    Subtype.write_spine hD P hP (fun h _ => by
        rw [Value.toBC, Value.toBC]
        exact BC.SubtypeTF.mutBorrow_none_le_dead (hact h) hcwf.2.2.2.2)
      hwff hrc hwP hrf.loanSet_subset fun _ _ =>
        .mutBorrow rfl rfl (BC.LftLe.deadLe (.emptyDead rfl)) (.reflOld rfl) (.refl rfl)
  have hnwf : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) := by
    obtain ⟨-, h2⟩ := hcwf
    exact ⟨BC.LftLe.deadLe (.emptyDead rfl), h2⟩
  have hwff' : f'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD hsubf) hnwf
  have hTd : ∃ T_d, D.HasTypeDecl T T_d ∧
      k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by
    have hwfK'' := hwfK
    obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -⟩ := hwfK''
    simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
    exact ⟨T_d, hT, hlen ▸ hk⟩
  have hre' : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := fun T_d hT hk' => by
    have h' := hre T_d hT hk'
    rwa [hkill] at h'
  have hcross := fun hi : Ω.curFrame.bindings.length ≤ i =>
    hf.passCrossed_m144A hinv hget hk hrK hwK hrc hwP (hwff'.weak hD).toBCWF hre' hTd
      (Env.crossGateRows_of_crossAllGood_m172A (hg hi).1) fun _ _ _ _ _ _ _ _ => (hg hi).2
  have hwAll : Write root (Q ++ .field k :: P) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hr₀ : EnvRead Ω ⟨i, Q ++ .field k :: P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base hl (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc))
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
      (Ω.update i out) := .base hl hwAll rfl
  /- the normed borrow itself (round 57): its rows at a dead source view are P2-K's kill-step
     (`fksViewKillProt`; killing a dead view changes nothing); the rest is the residue's third
     part -/
  have hnode : Ω.curFrame.bindings.length ≤ i →
      Env.PassRowsAt D Δ Γ Ω (Ω.update i out) i (· = Q ++ .field k :: P) := fun hi => by
    have hT := (hcross hi).2 ℓ α₀ α τ_p_0 τ_p w rfl rfl
    refine ⟨hT.1, ?_,
      Env.PassRowsKS_m193C.of_node_m200B hew.read_written fun _ _ _ _ _ _ h => by cases h⟩
    by_cases hd : ∃ a, α = some a ∧ BC.LftDead (Env.hctx Γ Ω) (some a)
    swap
    · exact hT.2 fun a ha hda => hd ⟨a, ha, hda⟩
    obtain ⟨a, rfl, hda⟩ := hd
    rintro ⟨p, q⟩ ℓ' α₀' τ_p_0' τ_p' w' hp hc - hr' - - hhid - - -
    simp only at hp hc
    subst p q
    have he := EnvRead.det hew.read_written hr'
    simp only [Value.mutBorrow.injEq] at he
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl⟩ := he
    have hfk : Env.FksViewKillProt D Δ Γ Ω := by
      simpa [Env.consAnonList] using hinv.fksViewKillProt
    have hnv : ¬ Ω.VisiblePath ⟨i, Q ++ .field k :: P⟩ :=
      Env.not_visiblePath_below_folded hget hrK (.field k) P
    have hlive : a ∉ (Env.hctx Γ Ω).live := BC.LftDead.not_live hda
    have hah : a ∉ Ω.hidden := fun h => hlive ((Env.hctx_live_mem_iff Γ Ω a).2 (.inr h))
    have haΓ : a ∉ Γ.live := fun h => hlive ((Env.hctx_live_mem_iff Γ Ω a).2 (.inl h))
    have haf : a ∉ Γ.frozen := fun h => haΓ (Γ.frozenLive h)
    have hhid' : α₀ ∈ Ω.hidden.toFinset := by rwa [hf.hidden] at hhid
    have hks := hfk _ _ _ a _ _ _ hr₀ hnv hi hhid'
      (fun h => hah (List.mem_toFinset.mp h)) haf
    rw [BC.LftCtx.kill_eq_of_dead hda] at hks
    rwa [Env.hctx_congr (Γ := Γ) (Ω₁ := Ω.update i out) (Ω₂ := Ω) (fun x => by rw [hf.hidden])
      (fun p => by rw [ha])]
  refine ⟨hr, hf.simInvariantKept hinv (Env.update_rest hget out)
    (fun q => Env.PassCrossedAt (Q ++ .field k :: P) q ∨
      (false = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S))
    (Env.update_keptFrom_pass hget hwAll
      (fun q => false = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S)
      fun e S _ _ _ _ _ _ _ hrd => ?_)
    (fun hi => Env.PassRowsAt.union Env.passCrossed_split_m144A (hcross hi).1 (hnode hi))
    (hllf := fun _ => by
      simpa [Env.consAnonList] using Env.LoansLandedOuter.update_same_m98I
        (by simpa [Env.consAnonList] using hinv.loansLandedOuter) hget hwAll
        (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc))
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        (fun _ hl => absurd hl (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) _))
        (fun _ h => by simp [Value.SoftNode] at h)
        (fun a => by rw [hf.hidden]) (fun p => by rw [ha]))
    /- round m203A (plan K4): the promise clause across NORM (same shape, the view lowered to
       `∅`), no row `Env.SimKitOpen.subtypeRetarget` -/
    (hplf := fun _ => by
      simpa [Env.consAnonList] using Env.PromiseLandedOuter.update_same_m203A
        (by simpa [Env.consAnonList] using hinv.promiseLandedOuter) hget hwAll
        (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc))
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        (fun _ _ _ _ _ _ he => by
          cases he
          exact ⟨α, rfl, .inr rfl⟩)
        (fun _ hl => absurd hl (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) _))
        (fun _ h => by simp [Value.SoftNode] at h)
        (fun a => by rw [hf.hidden]) (fun p => by rw [ha]))
    /- round m203A (plan K3): F‴ₕ across NORM (the borrow loses its current lifetime, same
       children), no row `Env.SimKitOpen.fksVA` -/
    (hfvf := fun _ => hinv.fksField_m203A hk hget hQ hrK hwK
      (Value.LoanSpineAlong.foldedSpine P hP) hrc hwP hf.hidden ha
      (Value.MbFoldBack_m119D.mutBorrowNone_m203A.toK_m126D _)
      (fun hi P₁ e T' ℓ' α₀' a' τ_p_0' τ_p' w₁ w₁' hPeq hr₁ hr₂ hne ha' hanp hex => by
        obtain ⟨T_d, hT, hk'⟩ := hTd
        have hgood := (hg hi).1 P₁ (e :: T') hPeq (List.cons_ne_nil e T')
        have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ Ω := by
          simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot
        have hr₀' : EnvRead Ω ⟨i, Q ++ .field k :: P₁⟩ (.mutBorrow ℓ' α₀' (some a') τ_p_0' τ_p' w₁) :=
          .base hl (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hr₁))
        have hfold := hsrc _ ℓ' α₀' a' τ_p_0' τ_p' w₁ hr₀'
          (Env.not_visiblePath_below_folded hget hrK (.field k) P₁) hne
          (.inr ⟨List.mem_toFinset.mpr ha', hanp, hex⟩)
        exact (hgood vs[k] ℓ' α₀' (some a') τ_p_0' τ_p' w₁ w₁' (List.getElem?_eq_getElem hk) hr₁ hr₂
          ((Env.hctx Γ Ω).killOpt (some a')) (BC.Ctx.Le.kill_self _ _) hfold T_d hT hk').hasType
          hD (BC.Ctx.Le.kill_self _ _) (hwff'.weak hD).toBCWF (hre' T_d hT hk') hr₂))
    /- round m248B (R3 of `reports/bc3-wI-m238.md`): `outer_unexposed` across NORM
       (`Env.MembersUnexposed_m210C.mbNone_m248B`) -/
    (houf := fun _ => by
      simpa only [Env.consAnonList_nil] using
        (show Env.MembersUnexposed_m210C D Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerUnexposed).mbNone_m248B hget
          (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc)) hwAll
          (fun p => by rw [ha]))
    /- round m354A: `outer_nf_syn` across NORM (a same-shape rewrite,
       `Env.OuterNFSyn_m349I.update_same_m354A`) -/
    (hnff := fun _ => by
      simpa [Env.consAnonList] using Env.OuterNFSyn_m349I.update_same_m354A
        (by simpa [Env.consAnonList] using hinv.outerNFSyn) hget hwAll (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc))
        Value.walkHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD
        (fun _ hl => absurd hl (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) _))
        (fun _ h => by simp [Value.SoftNode] at h) (fun _ h => absurd h (Value.noRbNe_of_m402A rfl _))
        (Env.frz_sub_of_iff_m367B subset_rfl (fun p => by rw [ha]))
        (Env.chain_sub_of_iff_m354A (fun a => by rw [hf.hidden]) (fun p => by rw [ha])))
    /- round m367B: `outer_mb_syn` across NORM (a same-shape rewrite keeping the initial lifetime,
       `Env.OuterMbSyn_m353I.update_same_m367B`) -/
    (hmbf := fun _ => by
      simpa [Env.consAnonList] using Env.OuterMbSyn_m353I.update_same_m367B
        (by simpa [Env.consAnonList] using hinv.outerMbSyn) hget hwAll
        (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc))
        Value.walkHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD
        (fun _ _ _ _ _ _ he => by
          simp only [Value.mutBorrow.injEq] at he
          obtain ⟨-, rfl, rfl, -⟩ := he
          exact ⟨_, _, _, _, _, rfl, fun _ h => by cases h⟩)
        (Env.frz_sub_of_iff_m367B subset_rfl (fun p => by rw [ha]))
        (Env.chain_sub_of_iff_m354A (fun a => by rw [hf.hidden]) (fun p => by rw [ha])))
    (hpin2V := fun _ => by
      have hp2V₀ : Env.CurHiddenPinned2V Γ Ω := by
        simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
      refine hp2V₀.transport ?_ (fun a ha' => by rwa [hf.hidden] at ha')
        (Env.prot_congr rfl hf.hidden.symm ha.symm).subset
      rintro ⟨j, P'⟩ ℓ' α₀' a' τ0' τ' w' ⟨hl', hrd'⟩ hcur' ⟨x', r', hb', hal'⟩ -
      have hv₀ : _ = r' := Option.some.inj (hl'.symm.trans (by simp [Env.lookup, hb']))
      subst hv₀
      rw [Env.chain_congr hf.hidden ha] at hal'
      have hcur₀ : ¬ Ω.OutsideCurFrame ⟨j, P'⟩ := fun ho => hcur' (by
        unfold Env.OutsideCurFrame at ho ⊢; rwa [Env.curFrame_bindings_length_update])
      have hbl : ∀ H, (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).PinBlocks H →
          (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).PinBlocks H := fun _ h => h
      by_cases hji : j = i
      · rcases hji with rfl
        have hlt : j < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
        rw [Env.bindings_update Ω j out hget, List.getElem?_set_self hlt] at hb'
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        have hwr := Write.reverse_tuD hwAll (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc))
        have hrx := hwAll.readback
        obtain ⟨m', hrm', hk'⟩ := Write.read_same_tuD hwr hrx Value.walkHeadEq_mutBorrow_tuD.1 hrd'
        have hm' : ∃ w₀, Read root P' (.mutBorrow ℓ' α₀' (some a') τ0' τ' w₀) := by
          rcases hk' with ⟨-, hmx, -⟩ | hmm | ⟨Z, -, hZ, hwZ⟩
          · cases hmx
          · rw [hmm] at hrm'; exact ⟨w', hrm'⟩
          · obtain ⟨w₀, hw₀⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
            rw [hw₀] at hrm'; exact ⟨w₀, hrm'⟩
        obtain ⟨w₀, hm'⟩ := hm'
        refine ⟨⟨j, P'⟩, ℓ', α₀', τ0', τ', w₀, .base hl hm', hcur₀, x, root, hget, ?_⟩
        intro P₁ e P₂ u hP hru hblk
        obtain ⟨u', hru', hku'⟩ := Write.read_same_tuD hwAll
          (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc))
          Value.walkHeadEq_mutBorrow_tuD.1 hru
        apply hal' P₁ e P₂ u' hP hru'
        rcases hku' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, _, hneZ, hwZ⟩
        · exact hbl _ hblk
        · exact hblk
        · cases hwZ with
          | base h₁ => exact absurd h₁ hneZ
          | bot _ _ hu' _ | deadMutBorrow _ _ hu' _ | deadShrBorrow _ _ hu' _
          | pinnedMutBorrow _ _ hu' _ | cyclicMutBorrow _ _ hu' _
          | cyclicResLoan _ _ hu' _ | virtualMutLoan _ _ hu' _ =>
              subst hu'; trivial
          | resLoan hv _ hu' _ =>
              have hres : ∀ {b : Bool} {ℓ₁ a₁ α₁ t₁ c₁ c₂ v₁ b₁ β₁ t₂ ts₁ H},
                  (Value.resLoan b ℓ₁ a₁ α₁ t₁ c₁ v₁ b₁ β₁ t₂ ts₁).PinBlocks H →
                  (Value.resLoan b ℓ₁ a₁ α₁ t₁ c₂ v₁ b₁ β₁ t₂ ts₁).PinBlocks H := by
                intro b _ _ _ _ _ _ _ _ _ _ _ _ h
                cases b with
                | false => trivial
                | true => exact h
              subst hv hu'
              exact hres hblk
          | fieldAdt hv _ _ hu' _ =>
              subst hv hu'; exact hblk
          | var hv _ hu' _ | derefBox hv _ hu' _ | derefMutBorrow hv _ hu' _ | fakeMutLoan hv _ hu' _
          | shrLoan hv _ hu' _ | activatedResBorrow hv _ hu' _ | activatedResLoan hv _ hu' _
          | fieldTuple hv _ _ hu' _ | fieldVariants hv _ _ hu' _ | ifThenElse hv _ hu' _ =>
              subst hv hu'; exact hblk
      · rw [Env.bindings_update Ω i out hget, List.getElem?_set_ne (Ne.symm hji)] at hb'
        exact ⟨⟨j, P'⟩, ℓ', α₀', τ0', τ', w', .base (by simp [Env.lookup, hb']) hrd', hcur₀,
          x', _, hb', hal'⟩), hto,
    hf.hidden, ha⟩
  refine EnvWrite.keptFrom_belowSameShape hr₀ hew
    (Value.SameShape.mutBorrowView ℓ α₀ α none τ_p_0 τ_p w) (Env.update_sameBinder hget out) hrd ?_
  have hn := Env.not_visiblePath_below_folded hget hrK (.field k) (P ++ e :: S)
  change ¬ Ω.VisiblePath ⟨i, (Q ++ .field k :: P) ++ e :: S⟩
  simpa only [List.append_assoc, List.cons_append] using hn

/-- **NORM keeps the FKS-free part of `sim_inv` in any frame** (R10.4, core part of
    `Env.NormStepAtDepthF.simInvariant_outer`). -/
theorem Env.NormStepAtDepthF.simInvariantCore_outer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.NormStepAtDepthF D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.normStepAtDepthF hinv h
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

end BorrowCheck.LLBCA

end
