module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkCovCarry463
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Unhctx462
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Run
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterProt
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynEnd360
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndPhaseChains
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDEndPhase

/-!
# The walk's cover at the post-phase walk's start (round m463B)

`reports/bc3-wB-m463.md`, FIX-POS (m459I cp. 4, `reports/bc3-wI-m459.md`; R5b) and the pinning
invariant. A subject of the walk's cover at the walk's start `Ω'.dropDeadHidden` (after the End run,
the metadata End and the closing drop) is split by its POSITION `p` (no name is read, so shadowed
names do not matter):

* the entry root at `p` is endable in the phase context `kill(Γ, Α)^Ω`: then its BC view is endable
  in `kill(Γ, Α)` (`BC.endableUnhctx_of_hiddenWfEnd_m462I`, the context gap is empty), its End
  image — the BC view of the root at `p` at the walk's start (`Env.endableEntryPos_m459I`) — is
  endable in `end(Γ, Α)`, and the root itself is a visible dead-good node
  (`Env.covAt_of_rootEndable_m459I`);
* otherwise `p` is a relevant position of DF′ (`ReorgEnd.RelPos_m391A`), the trigger of the B8
  hypothesis `ReorgEnd.PinIfHard_m447A` holds, and the pinning invariant at the walk's start
  (`ReorgEnd.pinStart_m451A`) makes the subject forgettable (`Env.PinInv_m447A.covFM_m456A`)
  unless it lies in the destination region (`Env.ECDrop_m451A`), whose cover is the hypothesis
  `hdest` (item 3).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck

variable {D : BC.DeclCtx}

/-! ### FIX-POS (m459I's scratch `M459IShadowScratch.lean`, ported) -/

/-- **Two binding lists with the same binders align their BC images position by position.** -/
theorem bindingsToBC_align_m459I : ∀ (l l' : List (BC.Binder × Value)),
    l'.map Prod.fst = l.map Prod.fst → ∀ {p : Nat} {x : String} {v v' : Value},
    l[p]? = some (.named x, v) → l'[p]? = some (.named x, v') →
    ∃ j : Nat, (bindingsToBC l)[j]? = some (x, v.toBC) ∧ (bindingsToBC l')[j]? = some (x, v'.toBC)
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], hm, _, _, _, _, _, _ => by simp at hm
  | (b, v₀) :: l, (b', v₀') :: l', hm, p, x, v, v', h, h' => by
      simp only [List.map_cons, List.cons.injEq] at hm
      obtain ⟨hb, hm⟩ := hm
      subst hb
      cases p with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h h'
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨-, rfl⟩ := h'
          exact ⟨0, by simp [bindingsToBC], by simp [bindingsToBC]⟩
      | succ p =>
          simp only [List.getElem?_cons_succ] at h h'
          obtain ⟨j, hj, hj'⟩ := bindingsToBC_align_m459I l l' hm h h'
          cases b' with
          | anon => exact ⟨j, by simpa [bindingsToBC] using hj, by simpa [bindingsToBC] using hj'⟩
          | named y =>
              exact ⟨j + 1, by simpa [bindingsToBC] using hj, by simpa [bindingsToBC] using hj'⟩

/-- **(m459I, FIX-POS) The End image of a BC-endable entry root, position by position.** At a state
    `Ω₁` whose BC image is the End's `Ω'_r` and whose current frame has the entry's binders, the
    binding at the position `p` of an entry root whose BC view is endable in `kill(Γ, Α)` has its
    BC view endable in `end(Γ, Α)` — whatever the other bindings named like it. -/
theorem Env.endableEntryPos_m459I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ : Env} {Ω'_r : BC.Env} (hD : D.WellFormed)
    (hend : BC.Env.EndLifetimes D (Γ.kill Alpha) Ω.toBC Ω'_r) (hto : Ω₁.toBC = Ω'_r)
    (hsk : Ω₁.curFrame.bindings.map Prod.fst = Ω.curFrame.bindings.map Prod.fst)
    {p : Nat} {x : String} {v r : Value}
    (h0 : Ω.curFrame.bindings[p]? = some (.named x, v))
    (hE : v.toBC.Endable D Δ.toBC (Γ.kill Alpha)) (hwv : v.toBC.WellFormed D Δ.toBC)
    (h1 : Ω₁.curFrame.bindings[p]? = some (.named x, r)) :
    r.toBC.Endable D Δ.toBC (Γ.endLifetimes Alpha) := by
  obtain ⟨j, hj, hj'⟩ := bindingsToBC_align_m459I _ _ hsk h0 h1
  have hj₀ : Ω.toBC.bindings[j]? = some (x, v.toBC) := hj
  have hj₁ : Ω'_r.bindings[j]? = some (x, r.toBC) := by rw [← hto]; exact hj'
  obtain ⟨hlen, hpt⟩ := List.forall₂_iff_get.mp hend
  have hi₀ : j < Ω.toBC.bindings.length := (List.getElem?_eq_some_iff.mp hj₀).1
  have hi₁ : j < Ω'_r.bindings.length := (List.getElem?_eq_some_iff.mp hj₁).1
  obtain ⟨-, hEj⟩ := hpt j hi₀ hi₁
  simp only [List.get_eq_getElem] at hEj
  rw [(List.getElem?_eq_some_iff.mp hj₀).2, (List.getElem?_eq_some_iff.mp hj₁).2] at hEj
  exact BC.Ty.Endable.endLifetimes hD hEj hE hwv

/-- **(m459I) The cover of every subject of a root whose BC view is endable in `end(Γ, Α)`**: the
    root itself (the empty prefix, visible) is dead-good in `end(Γ, Α)^Ω` (as
    `Env.DeadGoodW_m403I.root_m409B`, position-based). -/
theorem Env.covAt_of_rootEndable_m459I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (hwfL : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω)
    (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω) {p : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[p]? = some (.named x, root))
    (hendr : root.toBC.Endable D Δ.toBC (Γ.endLifetimes Alpha))
    (P : PathElems) (α : Lifetime) (τ_p : BC.Ty) (w : Value) :
    Env.CovAt_m437A D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) root P α τ_p w := by
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hw := ((hwfL.bindingsWf _ hmem).weak hD).toBCWF
  have hdisj := hhw.2.2.1 x root hmem
  have hX : ∀ y ∈ Ω.hidden, y ∉ root.toBC.lifetimes := by
    intro y hy hyl
    have hm : y ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy, hyl⟩
    rw [hdisj] at hm
    simp at hm
  have hdg : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω) root.toBC :=
    BC.Ty.Endable.deadGood_m256A hD
      (BC.Ty.Endable.hctx_of_not_mem hD hendr hX hw.toL hw.closed) hw
  exact .inr ⟨[], P, root, by simp, trivial, .base rfl rfl, hdg⟩

/-- **The trigger cover at an endable root** (round m537A, P5a): G_vis and R_vis at the root itself
    (an endable type is dead-good and res-good, `BC.Ty.Endable.resGood_m504B`). -/
theorem Env.trigCovAt_of_rootEndable_m537 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hwfL : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω)
    (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω) {p : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[p]? = some (.named x, root))
    (hendr : root.toBC.Endable D Δ.toBC (Γ.endLifetimes Alpha)) (P : PathElems) :
    Env.TrigCovAt_m466B D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) root P := by
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hw := ((hwfL.bindingsWf _ hmem).weak hD).toBCWF
  have hdisj := hhw.2.2.1 x root hmem
  have hX : ∀ y ∈ Ω.hidden, y ∉ root.toBC.lifetimes := by
    intro y hy hyl
    have hm : y ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy, hyl⟩
    rw [hdisj] at hm
    simp at hm
  have hE := BC.Ty.Endable.hctx_of_not_mem hD hendr hX hw.toL hw.closed
  exact ⟨⟨[], P, root, by simp, trivial, .base rfl rfl, BC.Ty.Endable.deadGood_m256A hD hE hw⟩,
    ⟨[], P, root, by simp, trivial, .base rfl rfl, BC.Ty.Endable.resGood_m504B hD hE hw⟩⟩

/-- Environments with the same frame shape and binder list have the same current-frame binders. -/
theorem Env.curFrame_binders_m463B {Ω Ω' : Env} (hfr : Ω.frames = Ω'.frames)
    (hbd : Ω.bindings.map Prod.fst = Ω'.bindings.map Prod.fst) :
    Ω'.curFrame.bindings.map Prod.fst = Ω.curFrame.bindings.map Prod.fst := by
  obtain ⟨t, ht⟩ := Ω.curFrame_bindings_prefix
  obtain ⟨t', ht'⟩ := Ω'.curFrame_bindings_prefix
  have hlen := Env.curFrame_bindings_length_of_frames hfr
  have h1 : (Ω.bindings.map Prod.fst).take Ω.curFrame.bindings.length =
      Ω.curFrame.bindings.map Prod.fst := by
    rw [← ht, List.map_append, List.take_append_of_le_length (by simp)]
    simp
  have h2 : (Ω'.bindings.map Prod.fst).take Ω'.curFrame.bindings.length =
      Ω'.curFrame.bindings.map Prod.fst := by
    rw [← ht', List.map_append, List.take_append_of_le_length (by simp)]
    simp
  rw [← h1, ← h2, hbd, hlen]

/-! ### The cover at the walk's start -/

/-- **The walk's cover at the post-phase walk's start** (round m463B: FIX-POS and the pinning
    invariant): a subject at the walk's start `Ω'.dropDeadHidden`, at the position `p`, is covered
    by its endable root (the entry root at `p` endable in `kill(Γ, Α)^Ω`, then in `kill(Γ, Α)`:
    `BC.endableUnhctx_of_hiddenWfEnd_m462I`), or — the entry root not endable — is a pinnable subject
    of a relevant position of the pinning invariant (`ReorgEnd.PinIfHard_m447A`, carried to the
    walk's start by `ReorgEnd.pinStart_m451A`) and is forgettable (`Env.PinInv_m447A.covFM_m456A`)
    unless it lies in the destination region, whose cover is `hdest`. The alignments: the walk's
    context is the phase context, the hidden lifetimes are the entry's, the entry's protected
    lifetimes stay protected (`Env.protKill_exit_m194I`), the entry's chains are kept
    (`Env.ChainSubTuD`), the binders are kept (`hfr`, `hbd`). -/
theorem ReorgEnd.walkStartCov_m463B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_f Ω' : Env} {Ω_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hend : BC.Env.EndLifetimes D (Γ.kill Alpha) Ω.toBC Ω_r)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hif : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω') (hto : Ω'.toBC = Ω_r)
    (hstart : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden)
    (hfr : Ω.frames = Ω'.dropDeadHidden.frames)
    (hbd : Ω.bindings.map Prod.fst = Ω'.dropDeadHidden.bindings.map Prod.fst)
    (hPin : ReorgEnd.PinIfHard_m447A D Δ Γ Alpha Ω)
    (hdest : ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value),
      Env.CovSubj_m437A (Γ.endLifetimes Alpha)
        (fun x => ∀ v, (BC.Binder.named x, v) ∈ Ω.curFrame.bindings → v.Endable D Δ (Γ.kill Alpha))
        Ω'.dropDeadHidden π x root ℓ α₀ α τ_p_0 τ_p w →
      ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω π.pos →
      Env.ECDrop_m451A Ω' (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) π →
      Env.CovAt_m437A D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω'.dropDeadHidden) root π.projs α τ_p w) :
    Env.WalkCov_m437A D Δ (Γ.endLifetimes Alpha)
      (fun x => ∀ v, (BC.Binder.named x, v) ∈ Ω.curFrame.bindings → v.Endable D Δ (Γ.kill Alpha))
      Ω'.dropDeadHidden := by
  classical
  intro π x root ℓ α₀ α τ_p_0 τ_p w hs
  have hs₀ := hs
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfΩ.declsWf
  have hwfs : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := by
    simpa [Env.consAnonList] using hstart.core.wellFormedAndLive
  have hhws : Env.HiddenWf (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := hstart.hiddenWf
  obtain ⟨hcur, -, hget, -, -, -, -, -, -, -, -, -⟩ := hs
  have hps : π.pos < Ω'.dropDeadHidden.curFrame.bindings.length := Nat.lt_of_not_le hcur
  have hpΩ : π.pos < Ω.curFrame.bindings.length := by
    rw [Env.curFrame_bindings_length_of_frames hfr]
    exact hps
  /- the entry binding at the subject's position -/
  obtain ⟨v, hgetΩ⟩ : ∃ v, Ω.bindings[π.pos]? = some (.named x, v) := by
    have h₁ : (Ω'.dropDeadHidden.bindings.map Prod.fst)[π.pos]? = some (.named x) := by
      rw [List.getElem?_map, hget]
      rfl
    rw [← hbd, List.getElem?_map] at h₁
    obtain ⟨⟨b, v⟩, hbv, hb⟩ := Option.map_eq_some_iff.mp h₁
    simp only at hb
    subst hb
    exact ⟨v, hbv⟩
  have h0 : Ω.curFrame.bindings[π.pos]? = some (.named x, v) := by
    rw [Env.curFrame_bindings_getElem? hpΩ]
    exact hgetΩ
  have h1 : Ω'.dropDeadHidden.curFrame.bindings[π.pos]? = some (.named x, root) := by
    rw [Env.curFrame_bindings_getElem? hps]
    exact hget
  have hmemΩ : (BC.Binder.named x, v) ∈ Ω.bindings := List.mem_of_getElem? hgetΩ
  by_cases hv : v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω)
  · /- FIX-POS: the root at the subject's position is endable -/
    have hhw0 : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
    have hhw : Env.HiddenWfEnd Γ Alpha Ω :=
      hhw0.toEnd Alpha (hinv.anchorsContained_end hhw0.not_live Alpha)
    have hwfv := (hinv.wellFormed_killSet hgroup).bindingsWf _ hmemΩ
    have hfree : ∀ a ∈ Ω.hidden, a ∉ v.toBC.lifetimes := fun a ha hm => by
      have hin : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hm⟩
      rw [hhw.2.2.1 x v hmemΩ] at hin
      simp at hin
    have h' : v.Endable D Δ ((Env.hctx (Γ.kill Alpha) Ω).kill ∅) := by
      rw [BC.LftCtx.killSet_empty]; exact hv
    have hbc := Value.Endable.toBC hwfv h'
    rw [BC.LftCtx.killSet_empty] at hbc
    have hwv : v.toBC.WellFormed D Δ.toBC := (hwfv.weak hD).toBCWF
    have hE := BC.endableUnhctx_of_hiddenWfEnd_m462I (Δ := Δ) hD hhw _ hfree hwv hbc
    have hendr := Env.endableEntryPos_m459I hD hend
      ((Env.toBC_dropDeadHidden Ω').trans hto) (Env.curFrame_binders_m463B hfr hbd) h0 hE hwv h1
    exact Env.covAt_of_rootEndable_m459I hwfs hhws hget hendr _ _ _ _
  · /- a relevant position: the pinning invariant -/
    have hR : ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω π.pos := ⟨hpΩ, x, v, h0, hv⟩
    by_cases hEC : Env.ECDrop_m451A Ω' (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) π
    · exact hdest π x root ℓ α₀ α τ_p_0 τ_p w hs₀ hR hEC
    · have hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω
          (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
        Env.endHardShrBorrows_shr (fun _ hα => BC.LftDead.dead rfl hα) Ω
      obtain ⟨g, hg₀, hJ⟩ := hPin.run hinv hgroup ⟨π.pos, x, v, h0, hv⟩ hbatch hchecked
      have hJs := ReorgEnd.pinStart_m451A hbatch hchecked hif hmetadata hJ
      have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
        (ShrEnvEnd.reorgEnd hbatch).trans hchecked.toReorgEnd
      have hΞ : Env.hctx (Γ.endLifetimes Alpha) Ω'.dropDeadHidden = Env.hctx (Γ.kill Alpha) Ω := by
        rw [Env.hctx_dropDeadHidden]
        exact hmetadata.hctx_eq.trans (ReorgEnd.hctx_eq htr)
      have hhid : ∀ a, a ∈ Ω'.dropDeadHidden.hidden → a ∈ Ω.hidden := fun a ha => by
        rw [Env.hidden_dropDeadHidden, hmetadata.hidden_eq] at ha
        exact (ReorgEnd.hidden_iff htr a).mp ha
      have hcs : Env.ChainSubTuD Ω Ω'.dropDeadHidden := fun a =>
        ((hbatch.chainSub_m360A a).trans ((hchecked.chainSub_m360A a).trans
          ((hmetadata.chainSub_tuD 0 a).trans (Env.chainSub_dropDeadHidden_tuD Ω' 0 a))))
      exact .inl (Env.PinInv_m447A.covFM_m456A hD hJs hΞ hhws.2.2.2
        (fun p hp => ⟨_, _, hΞ ▸ hwfs.bindingsWf p hp⟩)
        (fun a ha hnp => hg₀ a (hhid a ha) fun hp =>
          hnp (Env.protKill_exit_m194I hbatch hchecked hmetadata (List.Perm.refl _) hp))
        (fun α₀ η h => h.imp_right fun hm => hcs α₀ hm) hs₀ hR hEC)

end BorrowCheck.LLBCA

end
