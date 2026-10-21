module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.MetadataChoice
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FreshBelowGhost
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportLocal
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndGhostWellFormed

@[expose] public section

/-!
# Ending the ghost of a pointer call (B18, WP5-end)

After `Eval-CallPtr-Body-Return`, the post-call reorganization ends the ghost `γ` in
`Γ₀ = Γ.freshBelowGhost γ`, where `γ` is not frozen. The environment satisfies the simulation
invariant read in the body context `freeze_ptr(Γ₀)` (RC-11b), not in `Γ₀`.

The lifetime-ending pipeline only reads its starting invariant through the reorganization
invariant `Env.ReorgInvariant` (whose well-formedness is read in `kill(Γ₀, {γ})`), the closedness
of the cycles and `ghosts_frozen(kill(Γ₀, {γ}))`. `reorganization_endLifetimes_frameTransport_ofReorg`
is the pipeline started from these facts, and `Env.ReorgInvariant.ofFreezePtr` builds the
reorganization invariant from the invariant in `freeze_ptr(Γ₀)`: everything but the
well-formedness is read off directly; the well-formedness in `kill(Γ₀, {γ})` is the RC-11b
transport `Env.WellFormed.endGhost_ofFreezePtr`.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime)

open scoped Classical

/-- The reading context `kill(Γ₀, {γ})` after a pointer call has the ghosts of `Γ`, which are
    ghosts of the body context `freeze_ptr(Γ₀)`; the ghost `γ` it drops is dead. -/
theorem LftCtx.endGhost_shrink {Γ : LftCtx} {γ : Lifetime} :
    GhostsShrink (Γ.freshBelowGhost γ).freezePtr ((Γ.freshBelowGhost γ).killSet {γ}) :=
  ⟨Finset.inter_subset_left, fun _ hg hn hl => hn (Finset.mem_inter.mpr ⟨hg, hl⟩)⟩

/-- **RC-11b, argument (iv) (RC-22)**: the protections of the body context `Γ₁ = freeze_ptr(Γ₀)`
    of a pointer call move to the caller `kill(Γ₀, {γ})`. A leaf protected against a set `G₀`
    of ghosts of `Γ₁` keeps its protection against the enclosing ghosts `G₀ ∖ {γ}` when there is
    one: the enclosing ghosts are frozen in `Γ₀` (`hgf`), so their anchors in `Γ₁` are anchors
    of `Γ₀` (`freeze_ptr` anchors the caller's live lifetimes for `γ` only), frozen in `Γ`, and
    the orderings of `Γ = kill(Γ₀, {γ})` hold in `Γ₁`. -/
theorem LftCtx.endGhost_protT {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live)
    (hgf : Γ.GhostsFrozen) :
    ProtT (Γ.freshBelowGhost γ).freezePtr ((Γ.freshBelowGhost γ).killSet {γ})
      (Γ.freshBelowGhost γ).freezePtr.ghosts ((Γ.freshBelowGhost γ).killSet {γ}).ghosts := by
  have hk : (Γ.freshBelowGhost γ).toLftCtx.killSet {γ} = Γ.toLftCtx :=
    LftCtx.killSet_freshBelowGhost hγ
  have hΓ : BC.Ctx.Le (Γ.freshBelowGhost γ).freezePtr.toLftCtx
      ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx :=
    (BC.Ctx.Le.freeze_back _).trans (BC.Ctx.Le.killSet_self _ {γ})
  refine ⟨ProtT.live_of_le hΓ, fun G₀ _ hne r hr hanc hkl => ?_⟩
  -- the enclosing ghosts kept: ghosts of `Γ`, frozen in `Γ`
  have hgc : ∀ g ∈ G₀ ∩ ((Γ.freshBelowGhost γ).killSet {γ}).ghosts,
      g ∈ G₀ ∧ g ∈ Γ.ghosts ∧ g ∈ Γ.frozen := by
    intro g hg
    obtain ⟨hg₀, hgk⟩ := Finset.mem_inter.mp hg
    obtain ⟨hg₁, hgl⟩ := Finset.mem_inter.mp hgk
    have hgl' : g ∈ Γ.live := by
      have : g ∈ ((Γ.freshBelowGhost γ).toLftCtx.killSet {γ}).live := hgl
      rwa [hk] at this
    rcases Finset.mem_union.mp hg₁ with hg₁ | hg₁
    · exact ⟨hg₀, hg₁, hgf hg₁⟩
    · rw [Finset.mem_singleton.mp hg₁] at hgl'
      exact absurd hgl' hγ
  -- their anchors in `Γ₁` are anchors of `Γ`
  have hanc₀ : ∀ g ∈ G₀ ∩ ((Γ.freshBelowGhost γ).killSet {γ}).ghosts, (g, r) ∈ Γ.anchors := by
    intro g hg
    obtain ⟨hg₀, -, hgfz⟩ := hgc g hg
    rcases Finset.mem_union.mp (hanc g hg₀) with h | h
    · exact h
    · exact absurd hgfz (Finset.mem_sdiff.mp (Finset.mem_product.mp h).1).2
  obtain ⟨g₀, hg₀⟩ := hne
  have hrf : r ∈ Γ.frozen := (Γ.anchorsFrozen _ (hanc₀ g₀ hg₀)).2
  have hfz : ((Γ.freshBelowGhost γ).killSet {γ}).frozen = Γ.frozen :=
    congrArg BC.LftCtx.frozen hk
  refine ⟨hfz ▸ hrf, fun g hg => ?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨hanc₀ g hg, ?_⟩
    change g ∈ ((Γ.freshBelowGhost γ).killSet {γ}).frozen ∧
      r ∈ ((Γ.freshBelowGhost γ).killSet {γ}).frozen
    rw [hfz]
    exact ⟨(hgc g hg).2.2, hrf⟩
  · change BC.LftLive (((Γ.freshBelowGhost γ).toLftCtx.killSet {γ}).killSet _) r
    rw [hk, BC.LftLive.killSet_iff]
    refine ⟨Γ.toLftCtx.frozenLive hrf, fun ⟨g, hg, hle⟩ => ?_⟩
    have hle₁ : BC.LftLe (Γ.freshBelowGhost γ).freezePtr.toLftCtx (some r) (some g) :=
      (BC.Ctx.Le.freeze_self _).lftLe
        (BC.LftLe.freshBelow_of_live hle (Γ.toLftCtx.frozenLive hrf))
    exact (BC.LftLive.killSet_iff.mp hkl).2 ⟨g, (hgc g hg).1, hle₁⟩

/-- **RC-11b, argument (iii)/(iv)**: the environment well-formedness in the body context
    `freeze_ptr(Γ₀)` of a pointer call gives the permissive one in `kill(Γ₀, {γ})`, where `γ`
    is dead and is no longer a ghost, in a nested call as well: the protections against the
    enclosing ghosts move by `LftCtx.endGhost_protT` (RC-22). The type-variable context
    invariant and the frozen variables are read in the caller context `Γ` (`htv`, `hvars`):
    `freeze_ptr(Γ₀)` freezes every live lifetime of `Γ₀`, so it says nothing about the frozen
    lifetimes of `Γ`. -/
theorem Env.WellFormed.endGhost_ofFreezePtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {γ : Lifetime} {Ω : Env} (hfresh : Γ.fresh γ) (hgf : Γ.GhostsFrozen)
    (hwf : Env.WellFormedAndLive D Δ (Γ.freshBelowGhost γ).freezePtr Ω)
    (htv : TyVarCtx.WellFormed D Δ Γ.toLftCtx)
    (hvars : ∀ b ∈ Ω.bindings, b.2.VarsFrozen Γ.toLftCtx) :
    Env.WellFormed D Δ ((Γ.freshBelowGhost γ).killSet {γ}) Ω true := by
  have hk : ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx = Γ.toLftCtx :=
    LftCtx.killSet_freshBelowGhost hfresh.1
  have hΓ : BC.Ctx.Le (Γ.freshBelowGhost γ).freezePtr.toLftCtx
      ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx :=
    (BC.Ctx.Le.freeze_back _).trans (BC.Ctx.Le.killSet_self _ {γ})
  have hsh := LftCtx.endGhost_shrink (Γ := Γ) (γ := γ)
  have hg : BC.Ctx.Le (Γ.freshBelowGhost γ).freezePtr.killGhosts
      ((Γ.freshBelowGhost γ).killSet {γ}).killGhosts :=
    (KillSub.of_le_dead hΓ hsh.2).le
  have hpin : EndGhostPinTransport D Δ (Γ.freshBelowGhost γ).freezePtr
      ((Γ.freshBelowGhost γ).killSet {γ}) := by
    /- PN-TODO(B18-WP5-pin): the pins move from `freeze_ptr(Γ₀)` to `kill(Γ₀, {γ})` (on hold:
       agent A's pin restatement, RC-19 revision, RC-21 forget/γ-clause on pins, RC-18 shared
       view chain). With the current `PinProt`: the opening names stay fresh (fewer
       lifetimes), the `±` derivation moves as the links do (`SubtypeMixed.pm_monoL`, RC-22:
       `-FnPtr-Neg-Kill` leaves at `G₀` move to `G₀ ∖ {γ}`), the callability survives the
       weakening (permissive mode, `PinProt.mono`); what is missing is the re-choice of the
       re-instantiation (`ReinstDead`, targets `{∅} ∪ ghosts`): an occurrence re-instantiated
       at the ghost `γ` must be re-instantiated at `∅` (or at an enclosing ghost) in
       `kill(Γ₀, {γ})`, i.e. a renaming of the dead lifetime `γ` in the `±` derivation. -/
    sorry
  exact Env.WellFormed.monoL hΓ hg hsh (LftCtx.endGhost_protT hfresh.1 hgf) hpin (hk ▸ htv)
    (fun b hb => hk ▸ hvars b hb) hwf.toWellFormed.mono_allowDead

/-- The droppability of the anonymous bindings (read at `±`, RC-16a) moved from
    `freeze_ptr(Γ₀)` to `kill(Γ₀, {γ})`, as `Env.WellFormed.endGhost_ofFreezePtr` moves the
    well-formedness. -/
theorem Env.AnonDroppable.endGhost_ofFreezePtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {γ : Lifetime} {Ω : Env} (hfresh : Γ.fresh γ) (hgf : Γ.GhostsFrozen)
    (h : Env.AnonDroppable D Δ (Γ.freshBelowGhost γ).freezePtr Ω) :
    Env.AnonDroppable D Δ ((Γ.freshBelowGhost γ).killSet {γ}) Ω := by
  have hΓ : BC.Ctx.Le (Γ.freshBelowGhost γ).freezePtr.toLftCtx
      ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx :=
    (BC.Ctx.Le.freeze_back _).trans (BC.Ctx.Le.killSet_self _ {γ})
  have hsh := LftCtx.endGhost_shrink (Γ := Γ) (γ := γ)
  intro _ _ hmem hb
  exact (h hmem hb).pm_monoL hΓ (KillSub.of_le_dead hΓ hsh.2).le hsh
    (LftCtx.endGhost_protT hfresh.1 hgf)

/-- The reorganization invariant of the ending of `γ` in `Γ₀ = Γ.freshBelowGhost γ`, from the
    simulation invariant read in `freeze_ptr(Γ₀)`. -/
theorem Env.ReorgInvariant.ofFreezePtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {γ : Lifetime} {Ω : Env} {Ω_r : BC.Env} (hfresh : Γ.fresh γ) (hgf : Γ.GhostsFrozen)
    (hinv : Env.SimInvariant D Δ (Γ.freshBelowGhost γ).freezePtr [] Ω)
    (hof : Env.OuterFramesFrozen Γ Ω)
    (hendable : Env.EndableOrNoHard D Δ Γ Ω)
    (hend : BC.Env.EndLifetimes D Γ.toLftCtx Ω.toBC Ω_r)
    (htv : TyVarCtx.WellFormed D Δ Γ.toLftCtx)
    (hvars : ∀ b ∈ Ω.bindings, b.2.VarsFrozen Γ.toLftCtx) :
    Env.ReorgInvariant D Δ (Γ.freshBelowGhost γ) {γ} Ω_r Ω := by
  have hk : ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx = Γ.toLftCtx :=
    LftCtx.killSet_freshBelowGhost hfresh.1
  have hwf := hinv.core.wellFormedAndLive
  rw [Env.consAnonList_nil] at hwf
  have hclosed : Env.ClosedCycles Ω := by
    simpa only [Env.consAnonList_nil] using hinv.closedCycles
  have hsame : Env.CyclicPairsSameFrame Ω := by
    constructor
    · intro π_l π_b vis ℓ Α_l Α_b α β τ_f τ_p_0 τ_p τ_c_0 τ_c ts v hloan hborrow
      obtain ⟨π_b₀, _, _, _, _, _, _, hborrow₀, hprefix⟩ := hclosed.1 hloan
      have hpath : π_b₀ = π_b := hwf.toWellFormed.cmbUnique hborrow hborrow₀
      have hpos : π_b.pos = π_l.pos := hpath ▸ hprefix.1
      rw [hpos]
    · intro π_l π_b vis ℓ Α_l Α_b β_l₀ β_l β_b₀ β_b f_l f_b₀ f_b p ts_l ts_b c hloan hborrow
      obtain ⟨π_l₀, _, _, _, _, _, hloan₀, hprefix⟩ := hclosed.2 hborrow
      have hpath : π_l₀ = π_l := hwf.loanUnique hloan hloan₀ rfl rfl
      have hpos : π_l.pos = π_b.pos := hpath ▸ hprefix.1
      rw [hpos]
  refine
    { group := BC.LftCtx.endableLifetimeCtx_freshBelow hfresh.1
      endable := ?_
      allValid := fun p hp => Value.AllValidLifetimes.monoLive
        (Γ := (Γ.freshBelowGhost γ).freezePtr.toLftCtx) (Γ' := (Γ.freshBelowGhost γ).toLftCtx)
        (fun _ h => h) (hwf.allLive p hp)
      outerFrozen := fun p hp => Value.AllValidLifetimes.monoLive
        (Γ := Γ.toLftCtx.frozenOnly) (Γ' := (Γ.freshBelowGhost γ).toLftCtx.frozenOnly)
        (fun _ h => h) (hof p hp)
      bcEnd := ⟨Ω.toBC, rfl, ?_⟩
      wellFormed := Env.WellFormed.endGhost_ofFreezePtr hfresh hgf hwf htv hvars
      anonDroppable := Env.AnonDroppable.endGhost_ofFreezePtr hfresh hgf hinv.core.anonDroppable
      cyclicPairsSameFrame := hsame
      cyclicResPairsUnderVar := hwf.toWellFormed.cyclicResPairsUnderVar_of_closed hclosed
      borrowDepAcyclic := hinv.borrowDepAcyclic }
  · change Env.EndableOrNoHard D Δ ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx Ω
    rw [hk]
    exact hendable
  · change BC.Env.EndLifetimes D ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx Ω.toBC Ω_r
    rw [hk]
    exact hend

open Call in
/-- `reorganization_endLifetimes_frameTransport_of` started from the reorganization invariant,
    the closedness of the cycles and `ghosts_frozen(kill(Γ, Α))`, which is all the pipeline
    reads of the simulation invariant. -/
theorem reorganization_endLifetimes_frameTransport_ofReorg
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LLBCA.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hi : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hclosed : Ω.ClosedCycles)
    (hgfk : (Γ.killSet Alpha).GhostsFrozen)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω'.outFrames := by
  obtain ⟨Ω_f, hsteps, hif, hnone, hclosedf, hvf, hframe⟩ :=
    cleanup_run_caller_framed hf hi hclosed hvars
  obtain ⟨Ω_m, hmetadata₀, hwm, hdm, hcm, htom⟩ := hif.finish hnone hclosedf
  obtain ⟨Ω', hmetadata, hcur, hmetaFrame⟩ := select_metadata_outer hmetadata₀
    (ending_outer_erasedValid hif.group hif.outerFrozen)
  have hto' : Ω'.toBC = Ω_r := by
    simpa only [Env.toBC, hcur] using htom
  obtain ⟨hw', hd', hc'⟩ := hif.finish_chosen hnone hclosedf hmetadata
  have hv' := envEnding_preserves_var_frozen
    (fun _ ha => hi.group.frozen_live (hf ha)) hmetadata hvf
  have hf' := hif.outerFrozen.endLifetimes hif.group hnone hmetadata
  obtain ⟨hdrop, hout, hbc, hvout⟩ :=
    dropDeadHidden_framed hw' hd' hc'
      (hmetadata.borrowDepAcyclic hif.borrowDepAcyclic) hf' hgfk hv'
  have hrun : Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' :=
    Reorg.single (.endLifetimes hi.group hi.endableDying rfl hsteps hnone hclosedf hmetadata)
  refine ⟨Ω'.dropDeadHidden, hrun.trans hdrop, hout, hbc.trans hto', hvout,
    (FrameTransport.of_hiddenEq (hframe.trans hmetaFrame)).trans ?_⟩
  rw [dropDeadHidden_outFrames Ω']
  exact FrameTransport.dropDeadHidden Ω'.outFrames

/-- The outer frames stay frozen along a frame transport of the outer frames. -/
theorem Env.OuterFramesFrozen.of_outFrames_transport {Ω Ω' : Env}
    (h : Call.FrameTransport Ω.outFrames Ω'.outFrames) {Ξ : BC.LftCtx}
    (hf : Env.OuterFramesFrozen Ξ Ω) : Env.OuterFramesFrozen Ξ Ω' := by
  have key : ∀ {xs ys : List (Binder × Value)},
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
          ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
          q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ) xs ys →
      (∀ p ∈ xs, Value.FrozenLifetimes Ξ p.2) → ∀ q ∈ ys, Value.FrozenLifetimes Ξ q.2 := by
    intro xs ys hr
    induction hr with
    | nil => exact fun _ q hq => absurd hq List.not_mem_nil
    | cons hpq _ ih =>
        intro hx q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hpq.2.2 _ (hx _ List.mem_cons_self)
        · exact ih (fun p hp => hx p (List.mem_cons_of_mem _ hp)) q hq
  exact key h.bindings hf

end BorrowCheck.LLBCA

end
