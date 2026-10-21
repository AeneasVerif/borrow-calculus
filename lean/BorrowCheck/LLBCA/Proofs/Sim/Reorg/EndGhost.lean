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

/-- **RC-11b, argument (iii), for a link** (B18, WP5-end, non-nested call): a link read at
    `±Γ₁` in the body context `Γ₁ = freeze_ptr(Γ₀)` of a pointer call outside any other one
    (`Γ.ghosts = ∅`) is a link read at `±` in `kill(Γ₀, {γ})`, where `γ` is dead and no ghost is
    left: its `-FnPtr-Neg-Kill` leaves, BC in `kill(Γ₁, {γ})`, become `-FnPtr-Neg-Local` ones
    (`SubtypeMixed.transport_polL`). -/
theorem SubtypeMixed.endGhost_pm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {γ : Lifetime}
    {Α : BC.LftSet} {τ τ' : BC.Value} (hγ : γ ∉ Γ.live) (hng : Γ.ghosts = ∅)
    (h : SubtypeMixed D Δ (Γ.freshBelowGhost γ).freezePtr (Γ.freshBelowGhost γ).freezePtr.ghosts
      (.pm (Γ.freshBelowGhost γ).freezePtr) Α τ τ') :
    SubtypeMixed D Δ ((Γ.freshBelowGhost γ).killSet {γ}) ((Γ.freshBelowGhost γ).killSet {γ}).ghosts
      (.pm ((Γ.freshBelowGhost γ).killSet {γ})) Α τ τ' := by
  have hk : ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx = Γ.toLftCtx :=
    LftCtx.killSet_freshBelowGhost hγ
  have hgh : (Γ.freshBelowGhost γ).ghosts = {γ} := by
    simp [LftCtx.freshBelowGhost, hng]
  have hg₂ : ((Γ.freshBelowGhost γ).killSet {γ}).ghosts = ∅ := by
    change (Γ.freshBelowGhost γ).ghosts ∩ ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx.live = ∅
    rw [hgh, hk]
    exact Finset.singleton_inter_of_notMem hγ
  have hΓ : BC.Ctx.Le (Γ.freshBelowGhost γ).freezePtr.toLftCtx
      ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx :=
    (BC.Ctx.Le.freeze_back _).trans (BC.Ctx.Le.killSet_self _ {γ})
  have hK : BC.Ctx.Le ((Γ.freshBelowGhost γ).freezePtr.toLftCtx.killSet
      (Γ.freshBelowGhost γ).freezePtr.ghosts)
      (((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx.killSet ∅) := by
    rw [killSet_empty_bc]
    change BC.Ctx.Le ((Γ.freshBelowGhost γ).toLftCtx.freeze.killSet (Γ.freshBelowGhost γ).ghosts)
      ((Γ.freshBelowGhost γ).toLftCtx.killSet {γ})
    rw [hgh]
    exact (BC.Ctx.Le.freeze_back _).killSet {γ}
  have hlt : ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx.lifetimes ⊆
      (Γ.freshBelowGhost γ).freezePtr.toLftCtx.lifetimes := by
    intro x hx
    rw [BC.LftCtx.mem_lifetimes_iff_live] at hx ⊢
    by_contra hn
    exact (hΓ.2 x hn).not_live hx
  rw [hg₂]
  exact h.transport_polL hΓ hK rfl (AlphaRetargetIn.refl _ _) ⟨_, rfl, hlt, rfl⟩

/-- **RC-11b, argument (iii)/(iv)**: the environment well-formedness in the body context
    `freeze_ptr(Γ₀)` of a pointer call gives the permissive one in `kill(Γ₀, {γ})`, where `γ`
    is dead and is no longer a ghost. The type-variable context invariant and the frozen
    variables are read in the caller context `Γ` (`htv`, `hvars`): `freeze_ptr(Γ₀)` freezes
    every live lifetime of `Γ₀`, so it says nothing about the frozen lifetimes of `Γ`. -/
theorem Env.WellFormed.endGhost_ofFreezePtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {γ : Lifetime} {Ω : Env} (hfresh : Γ.fresh γ) (hgf : Γ.GhostsFrozen)
    (hwf : Env.WellFormedAndLive D Δ (Γ.freshBelowGhost γ).freezePtr Ω)
    (htv : TyVarCtx.WellFormed D Δ Γ.toLftCtx)
    (hvars : ∀ b ∈ Ω.bindings, b.2.VarsFrozen Γ.toLftCtx) :
    Env.WellFormed D Δ ((Γ.freshBelowGhost γ).killSet {γ}) Ω true := by
  by_cases hng : Γ.ghosts = ∅
  · -- RC-11b argument (iii): no enclosing pointer call, `kill(Γ₀, {γ})` has no ghost
    have hk : ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx = Γ.toLftCtx :=
      LftCtx.killSet_freshBelowGhost hfresh.1
    have hgh : (Γ.freshBelowGhost γ).ghosts = {γ} := by
      simp [LftCtx.freshBelowGhost, hng]
    have hg₂ : ((Γ.freshBelowGhost γ).killSet {γ}).ghosts = ∅ := by
      change (Γ.freshBelowGhost γ).ghosts ∩ ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx.live = ∅
      rw [hgh, hk]
      exact Finset.singleton_inter_of_notMem hfresh.1
    have hΓ : BC.Ctx.Le (Γ.freshBelowGhost γ).freezePtr.toLftCtx
        ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx :=
      (BC.Ctx.Le.freeze_back _).trans (BC.Ctx.Le.killSet_self _ {γ})
    have hg : BC.Ctx.Le (Γ.freshBelowGhost γ).freezePtr.killGhosts
        ((Γ.freshBelowGhost γ).killSet {γ}).killGhosts :=
      ((BC.Ctx.Le.freeze_back (Γ.freshBelowGhost γ).toLftCtx).killSet
        (Γ.freshBelowGhost γ).ghosts).trans (LftCtx.killGhosts_le_killSet _ {γ})
    have hlt : ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx.lifetimes ⊆
        (Γ.freshBelowGhost γ).freezePtr.toLftCtx.lifetimes := by
      intro x hx
      rw [BC.LftCtx.mem_lifetimes_iff_live] at hx ⊢
      by_contra hn
      exact (hΓ.2 x hn).not_live hx
    have hgd : ∀ g ∈ (Γ.freshBelowGhost γ).freezePtr.ghosts,
        ¬ BC.LftLive ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx g := by
      intro g hgm hl
      change g ∈ (Γ.freshBelowGhost γ).ghosts at hgm
      rw [hgh, Finset.mem_singleton] at hgm
      subst hgm
      rw [hk] at hl
      exact hfresh.1 hl
    have hpin : EndGhostPinTransport D Δ (Γ.freshBelowGhost γ).freezePtr
        ((Γ.freshBelowGhost γ).killSet {γ}) := by
      /- PN-TODO(B18-WP5-pin): the pins move from `freeze_ptr(Γ₀)` to `kill(Γ₀, {γ})` (on hold:
         agent A's pin restatement, RC-19 revision, RC-21 forget/γ-clause on pins, RC-18 shared
         view chain). With the current `PinProt`: the opening names stay fresh (fewer
         lifetimes), the `±` derivation moves by `SharedSubtypeMixed.transport_polL`
         (`-FnPtr-Neg-Kill` leaves read locally, `kill(Γ₁, {γ}) ≤ X′`), the callability survives
         the weakening (permissive mode, `PinProt.mono`); what is missing is the re-choice of the
         re-instantiation (`ReinstDead`, targets `{∅} ∪ ghosts`): an occurrence re-instantiated
         at the ghost `γ` must be re-instantiated at `∅` in `kill(Γ₀, {γ})` (no ghost), i.e. a
         renaming of the dead lifetime `γ` (dead in `X′`) to `∅` in the `±` derivation. -/
      sorry
    exact Env.WellFormed.monoL hΓ hg hg₂ hlt hgd hpin (hk ▸ htv)
      (fun b hb => hk ▸ hvars b hb) hwf.toWellFormed.mono_allowDead
  · /- PN-TODO(B18-WP5-end-nested): RC-11b argument (iv), nested pointer call
       (`Γ.ghosts ≠ ∅`). A `-FnPtr-Neg-Kill` leaf at `G = Γ.ghosts ∪ {γ}` that needs an
       enclosing ghost dead and is anchored only at a lifetime frozen by the call is not
       protected in `kill(Γ₀, {γ})` (whose ghosts are `Γ.ghosts`, so `kill(·, Γ.ghosts)` is not
       the reading context and the leaf cannot become a `-FnPtr-Neg-Local` one). The reference
       records this as a simulation obligation (RC-11b argument (iv), `doc/Proofs/llbca.typ`,
       *Function calls*); it is not discharged by the current invariant. -/
    sorry

/-- The droppability of the anonymous bindings (read at `±`, RC-16a) moved from
    `freeze_ptr(Γ₀)` to `kill(Γ₀, {γ})`, as `Env.WellFormed.endGhost_ofFreezePtr` moves the
    well-formedness. -/
theorem Env.AnonDroppable.endGhost_ofFreezePtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {γ : Lifetime} {Ω : Env} (hfresh : Γ.fresh γ)
    (h : Env.AnonDroppable D Δ (Γ.freshBelowGhost γ).freezePtr Ω) :
    Env.AnonDroppable D Δ ((Γ.freshBelowGhost γ).killSet {γ}) Ω := by
  by_cases hng : Γ.ghosts = ∅
  · -- RC-11b argument (iii), as in `Env.WellFormed.endGhost_ofFreezePtr`
    have hk : ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx = Γ.toLftCtx :=
      LftCtx.killSet_freshBelowGhost hfresh.1
    have hgh : (Γ.freshBelowGhost γ).ghosts = {γ} := by
      simp [LftCtx.freshBelowGhost, hng]
    have hg₂ : ((Γ.freshBelowGhost γ).killSet {γ}).ghosts = ∅ := by
      change (Γ.freshBelowGhost γ).ghosts ∩ ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx.live = ∅
      rw [hgh, hk]
      exact Finset.singleton_inter_of_notMem hfresh.1
    have hΓ : BC.Ctx.Le (Γ.freshBelowGhost γ).freezePtr.toLftCtx
        ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx :=
      (BC.Ctx.Le.freeze_back _).trans (BC.Ctx.Le.killSet_self _ {γ})
    have hg : BC.Ctx.Le (Γ.freshBelowGhost γ).freezePtr.killGhosts
        ((Γ.freshBelowGhost γ).killSet {γ}).killGhosts :=
      ((BC.Ctx.Le.freeze_back (Γ.freshBelowGhost γ).toLftCtx).killSet
        (Γ.freshBelowGhost γ).ghosts).trans (LftCtx.killGhosts_le_killSet _ {γ})
    have hlt : ((Γ.freshBelowGhost γ).killSet {γ}).toLftCtx.lifetimes ⊆
        (Γ.freshBelowGhost γ).freezePtr.toLftCtx.lifetimes := by
      intro x hx
      rw [BC.LftCtx.mem_lifetimes_iff_live] at hx ⊢
      by_contra hn
      exact (hΓ.2 x hn).not_live hx
    exact fun hmem hb => (h hmem hb).pm_monoL hΓ hg hg₂ hlt
  · /- PN-TODO(RC-16a-endGhost-nested): the `±` forgettability (RC-16a) of the anonymous
       bindings, in a nested pointer call (`Γ.ghosts ≠ ∅`): its premises are links read at
       `±freeze_ptr(Γ₀)`, so this is PN-TODO(B18-WP5-end-nested) above (RC-11b argument (iv))
       for the premises of `ForgettablePol` instead of the links of `wf_value`; it closes with
       it (`ForgettablePol.map`). Before RC-16a the `∘` reading moved by `Forgettable.mono`. -/
    sorry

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
      anonDroppable := Env.AnonDroppable.endGhost_ofFreezePtr hfresh hinv.core.anonDroppable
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
