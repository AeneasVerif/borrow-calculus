module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.KSaGiveBack226
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersWalk252
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkCarry191
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkAL

/-!
# The kill-step half of the End kit at the walk exit (round m294A, END-KS)

Round END-KS of `reports/bc3-wI-m281.md` (§3, plan round 4): the kill-step half of the End kit
(`Env.SimKitKS`: F-OUT2, P2-K-W, P2-K-H) at the exit of the post-phase walk, from `sim_inv` at the
End's entry, without the row `Env.SimKitOpen.bridge`.

* **Phase 1, P2-K-H** (`ReorgEnd.outerProtKillFormsH_exit_m294A`): Route K at the outer protected
  class `ReorgEnd.KSClassAF_m107B` (entry `ReorgEnd.ksClassAF_entry_m287A` from the stored P2-K-W
  and P2-K-H, run `ReorgEnd.startClassFormsRestS_run_m231B`, moving rest
  `Env.ClassKillFormsMovingRest.af_m231B`), then the exit-class step: a P2-K-H subject at the end
  of the run is an entry subject of the class (hidden lifetimes, anchors and the current frame are
  kept by the run, `kill(Γ, Α)` has `Γ`'s frozen lifetimes and fewer live ones, a hidden view is
  not frozen). With it, `ReorgEnd.simKitKS_walkStart_m226B` is reached:
  `ReorgEnd.simKitKS_walkStart_m294A`.
* **The post-phase walk** (`Env.SimKitKS.postWalk_m294A`): every subject of the three clauses is a
  member (`Env.memLfts_m210C` tracks its initial lifetime, or its live, non-frozen view), so one
  carry serves the three (`Env.SimKitKS.stepM_m294A` from `Env.KSSource_m294A`, "every outer,
  non-visible member of the target comes from the source with its typings in every killed
  context, its fold exemption and its frame"). Each walk step rewrites a fold anchor; off it the
  step is a write whose BC view does not change (`Env.ksSource_of_write_m294A`); below it the
  borrow is the source's (`EnvWrite.anchorBack_m183A`, `EnvWrite.fieldInsert_back_m163B`) unless
  the step's path crosses it:
  - W, ARL-LIFT: a crossed member is impossible — the member fact (`outer_unexposed`, carried
    along the walk, `Env.MembersUnexposed_m210C.postWalkStep_m252B`) makes a member on a folded
    spine of an outer binding buried, `Env.CrossedUnburied` (a conjunct of both steps) makes a
    crossed borrow unburied, and the step's path is a folded spine
    (`Value.RaiseWrap.foldedSpine_m294A`, the loan spine of ARL-LIFT);
  - gated DEAD-RIGHT-F: the gate (`Env.DrStepGated_m20w3`, widened in this round to the members,
    `Env.DrMemberSel_m294A`) gives the crossing fact (`Env.PostWalkStepDRG.anchorM_m294A`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

section EndKS294

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b Ω_f : Env}
  {Ω'_r : BC.Env}

/-- Proof-only: **Route K's class for `Env.OuterProtKillFormsH_m281I`** — outer, hidden protected
    non-frozen-reached view `a ≠ α₀` (independent of `α₀` and `InsideFoldedHidingChain`). -/
def ReorgEnd.KSClassPH (Γ : BC.LftCtx) (Ω₀ : Env) :
    Env → Path → Lifetime → Option Lifetime → Prop :=
  fun _ π α₀ α =>
    Ω₀.OutsideCurFrame π ∧
    ∃ a, α = some a ∧ a ∈ Ω₀.hidden.toFinset ∧ a ∈ Env.prot Γ Ω₀ ∧ a ∉ Env.frz Γ Ω₀ ∧ a ≠ α₀

private theorem ReorgEnd.KSClassPH.gbSliceN {Γs : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ s t : Env} {π_w : Path} {nv : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hhw : Ω₀.hidden.toFinset ∩ Γs.lifetimes = ∅)
    (hR : ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s)
    (hlen : t.curFrame.bindings.length = s.curFrame.bindings.length)
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s)
    (hr : Read nv S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hc : Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClassPH Γs Ω₀)
      (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)) t (π_w ++ S) α₀ α) :
    Env.GBSliceM44 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s t π_w nv S := by
  obtain ⟨⟨hout, a, rfl, hah, -, hnfz, -⟩, ht, -⟩ := hc
  have houtt : t.OutsideCurFrame π_w := by
    unfold Env.OutsideCurFrame at hout ⊢
    simp only [Path.append_pos] at hout
    rw [hlen, hR.2.2]
    exact hout
  refine ⟨hs, ht, houtt, ℓ, α₀, some a, τ_p_0, τ_p, w, hr, .inr ⟨a, rfl, fun hm => ?_⟩⟩
  rcases Env.phaseFrozen_m221I hm with h | h
  · have hx : a ∈ Ω₀.hidden.toFinset ∩ Γs.lifetimes :=
      Finset.mem_inter.mpr ⟨hah, BC.LftCtx.live_sub_lifetimes _ a (Γs.frozenLive h)⟩
    rw [hhw] at hx
    exact Finset.notMem_empty a hx
  · exact hnfz h

private theorem ReorgEnd.KSClassPH.transfer {Γs : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ s t : Env} {ρ_s ρ_t : Path}
    (hhw : Ω₀.hidden.toFinset ∩ Γs.lifetimes = ∅)
    (hR : ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s)
    (hOF : Env.OuterFramesFrozen (Env.hctx Γs Ω₀) s)
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s)
    (hpos : ρ_s.pos = ρ_t.pos)
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hr : EnvRead s ρ_s (.mutBorrow ℓ β₀ β σ_0 σ w))
    (hC : Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClassPH Γs Ω₀)
      (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)) t ρ_t β₀ β)
    (hn : ¬ (((¬ s.VisiblePath ρ_s ∨ False) ∧
      Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClassPH Γs Ω₀)
        (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)) s ρ_s β₀ β) ∨
      Env.FoldSealAtM18 D s ρ_s)) :
    HasType D Δ ((Env.hctx (Γs.kill Alpha) Ω₀).killOpt β) ∅ w σ := by
  by_cases hfr : Env.FormedAtM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ρ_s
  · exact hs.formedKill_m21 hfr hr
  · exfalso
    obtain ⟨⟨hout, a, rfl, hah, hap, hnfz, hne⟩, -, -⟩ := hC
    have hout₀ : Ω₀.OutsideCurFrame ρ_s := by
      unfold Env.OutsideCurFrame at hout ⊢
      rwa [hpos]
    have hcs : ReorgEnd.KSClassPH Γs Ω₀ s ρ_s β₀ (some a) :=
      ⟨hout₀, a, rfl, hah, hap, hnfz, hne⟩
    have hnv : ¬ s.VisiblePath ρ_s := by
      rintro ⟨x, root, hget, hva⟩
      obtain ⟨b, root', hb, hrd⟩ := EnvRead.iff_bindings.mp hr
      rw [hget] at hb; cases hb
      have houts : s.OutsideCurFrame ρ_s := by
        unfold Env.OutsideCurFrame at hout₀ ⊢
        rw [hR.2.2]; exact hout₀
      have hmem : (BC.Binder.named x, root) ∈ s.outFrames.bindings :=
        Env.mem_outFrames_bindings_iff.mpr ⟨ρ_s.pos, houts, hget⟩
      have ha : a ∈ root.toBC.lifetimes :=
        Read.toBC_lifetimes_subset hrd hva (by simp [Value.toBC, BC.Ty.lifetimes])
      have hfz := hOF x root hmem (Finset.mem_union_left _ ha)
      rw [Env.hctx_frozen] at hfz
      rcases Finset.mem_union.mp hfz with h | h
      · have hx : a ∈ Ω₀.hidden.toFinset ∩ Γs.lifetimes :=
          Finset.mem_inter.mpr ⟨hah, BC.LftCtx.live_sub_lifetimes _ a (Γs.frozenLive h)⟩
        rw [hhw] at hx
        exact Finset.notMem_empty a hx
      · exact hnfz h
    exact hn (.inl ⟨.inl hnv, hcs, hs, hfr⟩)

private theorem ReorgEnd.KSClassPH.movingRest {Γs : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ : Env} (hG : Env.GiveBackFormsM44 D Δ) (hhw : Ω₀.hidden.toFinset ∩ Γs.lifetimes = ∅) :
    Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (fun _ => False)
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClassPH Γs Ω₀)
        (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)))
      (fun s => (ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s ∧
          Env.OuterFramesFrozen (Env.hctx Γs Ω₀) s) ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ∧
        Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s) := by
  refine { mutBorrowKill := ?_, virtualMutLoan := ?_, mutBorrowCyclic := ?_,
           pinnedMutBorrowKill := ?_, pinnedMutBorrowCyclic := ?_, cyclicMutBorrow := ?_,
           resBorrowActivate := ?_, resBorrowCyclic := ?_, cyclicResBorrow := ?_,
           cyclicResBorrowMutReturn := ?_ }
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f Α_l _ _ hR _ _ _ _ _ _ hw₁
      _ hw₂ S_t ℓ' β₀ β σ_0 σ w' hnP hr _ hc _
    exact absurd (.inr (ReorgEnd.KSClassPH.gbSliceN hhw hR.1.1
      (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc)) hnP
  · intro s t π_l α₀ α α' v v_f τ_f τs Α_l _ _ hR _ _ _ _ _ hw S_t ℓ' β₀ β σ_0 σ w' hnP hr _ hc _
    exact absurd (ReorgEnd.KSClassPH.gbSliceN hhw hR.1.1 hw.curFrame_bindings_length
      hR.2.2 hr hc) hnP
  · intro s t π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c _ _ hR _ hrb _ _ _
      _ _ S ℓ' β₀ β σ_0 σ w hrS hC hn
    exact ReorgEnd.KSClassPH.transfer (ρ_s := π_b ++ .deref :: S) (ρ_t := π_b ++ .cycle :: S)
      hhw hR.1.1 hR.1.2 hR.2.2 rfl
      (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩)) hC hn
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l _ _ hR _ _ _ _
      _ _ hw₁ _ hw₂ S_t ℓ' β₀ β' σ_0 σ w' hnP hr _ hc _
    exact absurd (.inr (ReorgEnd.KSClassPH.gbSliceN hhw hR.1.1
      (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc)) hnP
  · intro s t π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c _ _ hR _ hrb _ _
      _ _ _ S ℓ' β₀ β' σ_0 σ w hrS hC hn
    exact ReorgEnd.KSClassPH.transfer (ρ_s := π_b ++ .deref :: S) (ρ_t := π_b ++ .cycle :: S)
      hhw hR.1.1 hR.1.2 hR.2.2 rfl
      (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩)) hC hn
  · intro s Ω₁ t π_b π_l vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f Α_l hwf hΞ hR _ hrb
      hrl hdisj hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w' _ hr _ hc _
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Call.Env.hidden_two_writes_m218I hrb hw₁ ((hw₁.read_disjoint hdisj).mpr hrl) hw₂ (by
        cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq])
    exact Call.Env.GBSliceM44.cyclicMutBorrow_m218I hG hwf hΞ hrb hrl hdisj hw₁ hseq hw₂ hhid
      (ReorgEnd.KSClassPH.gbSliceN hhw hR.1.1
        (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc) hr
  · intro s Ω₁ t π_l π_b res_l res_b vis ℓ α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b
      τ_s_l τ_s_b v_c v_p Α_b nl _ hΞ hR _ hrl hrb hα₀ hdisj hseq _ hnlw heq hnlH hnlh hw₁ hw₂
      S_t ℓ' β₀' β' σ_0 σ w' _ hr _ hc _
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Call.Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
        cases res_b with
        | false | true => simp [Value.hidden, hseq.hidden_eq, hnlh])
    exact Call.Env.GBSliceM44.resBorrowActivate_m218I hG hΞ hrl hrb hα₀ hdisj hseq heq hnlw hnlH hw₁
      hw₂ hhid (ReorgEnd.KSClassPH.gbSliceN hhw hR.1.1
        (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc) hr
  · intro s t π_l nv _ _ hR _ _ _ oldL v_c hro hch S_t S ℓ' β₀ β σ_0 σ w hrS hQ hC hn
    obtain ⟨Q, Pi_b, old, nb, v'_c, rfl, -⟩ := hQ
    exact ReorgEnd.KSClassPH.transfer (ρ_s := π_l ++ .loan :: S) (ρ_t := π_l ++ (Q ++ S))
      hhw hR.1.1 hR.1.2 hR.2.2 rfl
      (hro.append (Read.cons_iff.mpr ⟨v_c, hch, hrS⟩)) hC hn
  · intro s Ω₁ t π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p Α_b _ _ hR _ hrl hrb
      hdisj hseq hw₁ hw₂ S_t ℓ' β₀' β' σ_0 σ w' _ hr _ hc _
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Call.Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
        simp [Value.hidden, hseq.hidden_eq])
    exact Call.Env.GBSliceM44.cyclicResBorrow_m218I hG hrl hrb hdisj hseq hw₁ hw₂ hhid
      (ReorgEnd.KSClassPH.gbSliceN hhw hR.1.1
        (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc) hr
  · intro s t π_l vis ℓ Α_c β₀ β_l τ_f τs v_c v_p v_f Α_l _ _ hR _ _ _ _ hw S_t ℓ' β₀' β σ_0 σ w'
      hnP hr _ hc _
    exact absurd (ReorgEnd.KSClassPH.gbSliceN hhw hR.1.1 hw.curFrame_bindings_length
      hR.2.2 hr hc) hnP

/-- Route K's run for `ReorgEnd.KSClassPH` from the End entry to `Ω_f`. -/
theorem ReorgEnd.ksClassPH_run
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) :
    Env.ClassKillForms D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.KSClassPH Γ Ω) Ω_f := by
  classical
  have hgroup : BC.NoOutliveFrozen Γ Alpha := hinvf.group
  have hSl : Env.SlotFormsM10 D Δ := Env.slotForms_m44
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.reorgEnd hbatch).trans hsteps.toReorgEnd
  have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := fun c hc =>
    hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq htr).symm ▸ hc)
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hH : Env.OuterProtKillFormsH_m281I D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtKillFormsH
  have hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x Ω_f →
      Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x := fun h₀ hx =>
    ReorgEnd.Checked.stateFactsM44 hinv hbatch h₀ hx hinvf
  refine ReorgEnd.startClassFormsRestS_run_m231B hinv hgroup hup_live hbatch hsteps hF
    (fun _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨_, _, hc, _⟩ => by cases hc)
    (fun π ℓ α₀ α τ0 τp w hr hnv ⟨hout, a, ha, hah, hap, hnfz, hne⟩ => ?_)
    hSl (ReorgEnd.KSClassPH.movingRest hSl.2.2 hhw.2.1)
  subst ha
  exact (hH π ℓ α₀ a τ0 τp w hr hout (hnv.resolve_right id) hah hap hnfz hne).mono
    (hle.kill (some a))

/-- **P2-K-H at the end of the checked End run, from `sim_inv` at the entry** (round m294A):
    Route K at `ReorgEnd.KSClassPH` carries the kill-step at every hidden protected non-frozen-reached
    view `a ≠ α₀` outside the current frame from entry to `Ω_f`. No row. -/
theorem ReorgEnd.outerProtKillFormsH_exit_m294A
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) :
    Env.OuterProtKillFormsH_m281I D Δ (Γ.kill Alpha) Ω_f := by
  classical
  have hgroup : BC.NoOutliveFrozen Γ Alpha := hinvf.group
  have hK := ReorgEnd.ksClassPH_run hinv hbatch hsteps hinvf
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.reorgEnd hbatch).trans hsteps.toReorgEnd
  have hhid : ∀ x, x ∈ Ω_f.hidden ↔ x ∈ Ω.hidden := ReorgEnd.hidden_iff htr
  have hanc : ∀ p, p ∈ Ω_f.anchors ↔ p ∈ Ω.anchors := ReorgEnd.anchors_iff htr
  have hlen : Ω_f.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    rw [hsteps.curFrameLen_m45, hbatch.curFrameLen_m45]
  have hfrz : Env.frz (Γ.kill Alpha) Ω_f = Env.frz Γ Ω := by
    unfold Env.frz
    rw [hgroup.killSet_frozen]
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p h => (hanc p).mp h)
      (Env.reach_mono_of_anchors subset_rfl fun p h => (hanc p).mpr h)
  intro π ℓ α₀ a τ_p_0 τ_p w hr h2 h3 h4 h5 h6 h8
  rw [ReorgEnd.hctx_eq htr]
  exact hK π ℓ α₀ (some a) τ_p_0 τ_p w hr (.inl h3)
    ⟨by unfold Env.OutsideCurFrame at h2 ⊢; rwa [hlen] at h2,
     a, rfl,
     List.mem_toFinset.mpr ((hhid a).mp (List.mem_toFinset.mp h4)),
     Env.prot_mono_of_anchors (Finset.filter_subset _ _) (fun p h => (hanc p).mp h) h5,
     by rwa [hfrz] at h6, h8⟩

/-- **The kill-step half of the End kit at the start of the post-phase walk, from `sim_inv` at the
    End's entry** (round m294A): `ReorgEnd.simKitKS_walkStart_m226B` with its P2-K-H hypothesis
    discharged by `ReorgEnd.outerProtKillFormsH_exit_m294A`. No row. -/
theorem ReorgEnd.simKitKS_walkStart_m294A {Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω') :
    Env.SimKitKS D Δ (Γ.endLifetimes Alpha) [] Ω'.dropDeadHidden :=
  ReorgEnd.simKitKS_walkStart_m226B hinv hbatch hsteps hinvf
    (ReorgEnd.outerProtKillFormsH_exit_m294A hinv hbatch hsteps hinvf) hend

end EndKS294

/-! ### The walk -/

section WalkKS294

variable {Δ : TyVarCtx}

/-- Proof-only (round m294A): **where the outer, non-visible members of `Ω₁` come from**: every
    live mutable borrow of `Ω₁` outside the current frame and not visible, whose initial lifetime
    or view is a member lifetime of `(Γ, Ω)` (`Env.memLfts_m210C`), is a borrow of `Ω` (at `q₀`)
    with the same loan, lifetimes and promise, whose content's typings in every killed context of
    `Γ^Ω` carry to the new content, which does not leave a fold hiding the chain of its initial
    lifetime, outside the current frame and not visible. -/
def Env.KSSource_m294A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω₁ : Env) : Prop :=
  ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Ω₁.OutsideCurFrame q →
    ¬ Ω₁.VisiblePath q → (α₀ ∈ Env.memLfts_m210C Γ Ω ∨ a ∈ Env.memLfts_m210C Γ Ω) →
    ∃ (q₀ : Path) (w₀ : Value), EnvRead Ω q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
      (∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) ∧
      (Ω.InsideFoldedHidingChain q₀ α₀ → Ω₁.InsideFoldedHidingChain q α₀) ∧
      Ω.OutsideCurFrame q₀ ∧ ¬ Ω.VisiblePath q₀

/-- **The kill-step kit across a step whose outer members come from the source** (round m294A;
    the member twin of `Env.SimKitKS.stepV_m216A`): the hidden lifetimes and anchor pairs kept, a
    subject of F-OUT2 or P2-K-H is tracked by its initial lifetime (protected, neither frozen nor
    frozen-reached), one of P2-K-W by its view (live, `hview`: not hidden; not frozen; not
    frozen-reached, `frz ⊆ hidden`). -/
theorem Env.SimKitKS.stepM_m294A {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Env.SimKitKS D Δ Γ [] Ω) (hsrc : Env.KSSource_m294A D Δ Γ Ω Ω₁)
    (hhid : Ω₁.hidden = Ω.hidden) (hanc : Ω₁.anchors = Ω.anchors)
    (hu : Ω₁.upConstraints = Ω.upConstraints)
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅)
    (hview : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → a ∈ Γ.live ∨ a ∈ Ω₁.hidden) :
    Env.SimKitKS D Δ Γ [] Ω₁ := by
  have hctx : Env.hctx Γ Ω₁ = Env.hctx Γ Ω :=
    Env.hctx_congr (fun x => by rw [hhid]) (fun p => by rw [hanc]) hu
  have hprot : Env.prot Γ Ω₁ = Env.prot Γ Ω := Env.prot_congr_perm rfl fun p => by rw [hanc]
  have hfrz : Env.frz Γ Ω₁ = Env.frz Γ Ω := Env.frz_congr_perm_cE2 fun p => by rw [hanc]
  have hA : Env.OuterProtKillForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using h.outerProtKillForms
  have hB : Env.FksViewKillProt D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using h.fksViewKillProt
  have hH : Env.OuterProtKillFormsH_m281I D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using h.outerProtKillFormsH
  have hmemA : ∀ α₀, α₀ ∈ Env.prot Γ Ω → α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω →
      α₀ ∈ Env.memLfts_m210C Γ Ω := fun _ hp hn =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hp, hn⟩
  have hA₁ : Env.OuterProtKillForms D Δ Γ Ω₁ := by
    intro q ℓ α₀ a τ0 τp w hr h1 h2 h3 h4 h5 h6
    rw [hprot] at h5
    rw [hfrz] at h6
    obtain ⟨q₀, w₀, hr₀, key, hifhc, hout, hnv⟩ :=
      hsrc q ℓ α₀ a τ0 τp w hr h2 h3 (.inl (hmemA α₀ h5 h6))
    rw [hctx]
    exact key _ (hA q₀ ℓ α₀ a τ0 τp w₀ hr₀ (fun hc => h1 (hifhc hc)) hout hnv
      (by rwa [hhid] at h4) h5 h6)
  have hB₁ : Env.FksViewKillProt D Δ Γ Ω₁ := by
    intro q ℓ α₀ a τ0 τp w hr h1 h2 h3 h4 h5
    have ha : a ∈ Env.memLfts_m210C Γ Ω := by
      have hl : a ∈ Γ.live := (hview q ℓ α₀ a τ0 τp w hr).resolve_right
        fun hm => h4 (List.mem_toFinset.mpr hm)
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hl, fun hm => ?_⟩
      rcases Finset.mem_union.mp hm with hf | hf
      · exact h5 hf
      · exact h4 (by rw [hhid]; exact Env.frz_subset_hidden Γ Ω hf)
    obtain ⟨q₀, w₀, hr₀, key, -, hout, hnv⟩ := hsrc q ℓ α₀ a τ0 τp w hr h2 h1 (.inr ha)
    rw [hctx]
    exact key _ (hB q₀ ℓ α₀ a τ0 τp w₀ hr₀ hnv hout (by rwa [hhid] at h3) (by rwa [hhid] at h4)
      h5)
  have hH₁ : Env.OuterProtKillFormsH_m281I D Δ Γ Ω₁ := by
    intro q ℓ α₀ a τ0 τp w hr h2 h3 h4 h5 h6 h8
    rw [hprot] at h5
    rw [hfrz] at h6
    have hah : a ∈ Ω.hidden.toFinset := by rwa [hhid] at h4
    have ha_nf : a ∉ Γ.frozen ∪ Env.frz Γ Ω := by
      intro hm
      rcases Finset.mem_union.mp hm with hf | hf
      · have hx : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
          Finset.mem_inter.mpr ⟨hah, BC.LftCtx.live_sub_lifetimes _ a (Γ.frozenLive hf)⟩
        rw [hhw] at hx
        exact Finset.notMem_empty a hx
      · exact h6 hf
    obtain ⟨q₀, w₀, hr₀, key, -, hout, hnv⟩ :=
      hsrc q ℓ α₀ a τ0 τp w hr h2 h3 (.inr (hmemA a h5 ha_nf))
    rw [hctx]
    exact key _ (hH q₀ ℓ α₀ a τ0 τp w₀ hr₀ hout hnv hah h5 h6 h8)
  exact ⟨by simpa only [Env.consAnonList_nil] using hA₁,
    by simpa only [Env.consAnonList_nil] using hB₁,
    by simpa only [Env.consAnonList_nil] using hH₁⟩

/-- **The sources across a write whose BC view does not rise** (round m294A; the source twin of
    `Call.Env.CallerKillStepsV.write_le_below`): off the written path a borrow is unchanged
    (visibility and the fold exemption by `EnvWrite.visiblePath_iff` /
    `EnvWrite.insideFoldedHiding_iff`, the chains kept), a borrow above it has a lower content
    (`Write.subtype_back_le`), a borrow below it is given (`hin`). -/
theorem Env.ksSource_of_write_m294A {Γ : BC.LftCtx} {E E' : Env} {π : Path} {old new : Value}
    (hr : EnvRead E π old) (hw : EnvWrite E π new E')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Γ E) Α new.toBC old.toBC)
    (hvw : Env.VariantsWf D Δ E ∨ new.toBC = old.toBC)
    (hh : E'.hidden = E.hidden) (ha : E'.anchors = E.anchors)
    (hin : ∀ (S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead E' (π ++ S) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → E'.OutsideCurFrame (π ++ S) →
      ¬ E'.VisiblePath (π ++ S) →
      (α₀ ∈ Env.memLfts_m210C Γ E ∨ a ∈ Env.memLfts_m210C Γ E) →
      ∃ (q₀ : Path) (w₀ : Value), EnvRead E q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
        (∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w τ_p) ∧
        (E.InsideFoldedHidingChain q₀ α₀ → E'.InsideFoldedHidingChain (π ++ S) α₀) ∧
        E.OutsideCurFrame q₀ ∧ ¬ E.VisiblePath q₀) :
    Env.KSSource_m294A D Δ Γ E E' := by
  have hlen : E'.curFrame.bindings.length = E.curFrame.bindings.length :=
    Call.EnvWrite.curFrame_length_eq hw
  intro q ℓ α₀ a τ_p_0 τ_p w hx hout hnv hmem
  by_cases hbelow : ∃ S : PathElems, q = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    exact hin S ℓ α₀ a τ_p_0 τ_p w hx hout hnv hmem
  have hρ : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S) :=
    fun e S he => hbelow ⟨e :: S, he⟩
  have hout₀ : E.OutsideCurFrame q := by
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [hlen] at hout
  have hnv₀ : ¬ E.VisiblePath q := fun hv => hnv ((hw.visiblePath_iff _ hρ).mpr hv)
  have hch : ∀ η ∈ Env.chain E α₀, η ∈ Env.chain E' α₀ := fun η hη => by
    rwa [Env.chain_congr_perm (Ω := E) (Ω' := E') (fun x => by rw [hh]) (fun p => by rw [ha])
      α₀] at hη
  have hifh : E.InsideFoldedHidingChain q α₀ → E'.InsideFoldedHidingChain q α₀ :=
    Env.InsideFoldedHidingChain.transport hch fun β hi =>
      (hw.insideFoldedHiding_iff q hρ).mpr hi
  rcases EnvWrite.read_cases hw hx with ⟨-, hx₀⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
  · exact ⟨q, w, hx₀, fun _ h => h, hifh, hout₀, hnv₀⟩
  · exact absurd ⟨S, hS⟩ hbelow
  · cases S with
    | nil => exact absurd rfl hSne
    | cons e S =>
        obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
        have hread₀ : Read w₀ S old := by
          obtain ⟨πp, πP⟩ := π
          obtain ⟨bp, bP⟩ := q
          have hpos : πp = bp := congrArg Path.pos hS
          have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
          subst hpos hprojs
          obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
          obtain rfl := EnvRead.det hm hy
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
          simp only [Value.childAt, Option.some.injEq] at hce
          subst hce
          exact hcs
        have hle : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Γ E) Α w.toBC w₀.toBC := by
          rcases hvw with hvw | heq
          · exact hw₀.subtype_back_le hread₀ hsub ((hvw _ _ hy).child (e := .deref) rfl)
          · exact fun _ => .reflOld (Write.toBC_congr hw₀ hread₀ heq)
        refine ⟨q, w₀, hy, fun b h₀ => ?_, hifh, hout₀, hnv₀⟩
        unfold HasType at h₀ ⊢
        exact ((hle ∅).mono (BC.Ctx.Le.kill_self _ _)).trans h₀

variable {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value}
  {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}

/-- **The sources below a rewritten fold anchor** (round m294A): a borrow below the anchor is one
    of the source (`EnvWrite.anchorBack_m183A`), with its content unless the rewrite's path crosses
    it; a crossed member at an outer anchor is given (`hcr`). -/
theorem Env.ksSourceBelow_anchor_m294A {Γ : BC.LftCtx} {E E' : Env} {p : Nat} {Q Pf : PathElems}
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false hd τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false hd τs vs' ηs ζ φ) E')
    (hmc : Value.MbCorr (.adt T n false hd τs vs ηs ζ φ) (.adt T n false hd τs vs' ηs ζ φ) Pf)
    (hvb : Value.VisBack_m183A (.adt T n false hd τs vs ηs ζ φ) (.adt T n false hd τs vs' ηs ζ φ)
      Pf)
    (hh : E'.hidden = E.hidden) (ha : E'.anchors = E.anchors)
    (hcr : E.curFrame.bindings.length ≤ p → ∀ (S P₂ : PathElems) (ℓ : LoanId) (α₀ a : Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w₀ w : Value), Pf = S ++ .deref :: P₂ →
      Read (.adt T n false hd τs vs ηs ζ φ) S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
      Read (.adt T n false hd τs vs' ηs ζ φ) S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      (α₀ ∈ Env.memLfts_m210C Γ E ∨ a ∈ Env.memLfts_m210C Γ E) →
      ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w τ_p)
    (S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (hx : EnvRead E' ((⟨p, Q⟩ : Path) ++ S) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hout : E'.OutsideCurFrame ((⟨p, Q⟩ : Path) ++ S))
    (hmem : α₀ ∈ Env.memLfts_m210C Γ E ∨ a ∈ Env.memLfts_m210C Γ E) :
    ∃ (q₀ : Path) (w₀ : Value), EnvRead E q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
      (∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w τ_p) ∧
      (E.InsideFoldedHidingChain q₀ α₀ → E'.InsideFoldedHidingChain ((⟨p, Q⟩ : Path) ++ S) α₀) ∧
      E.OutsideCurFrame q₀ ∧ ¬ E.VisiblePath q₀ := by
  obtain ⟨S₀, w₀, hx₀, hnv₀, hout₀, hIFH, -, hcase⟩ :=
    Call.EnvWrite.anchorBack_m183A hr hw hmc hvb hx
  have hch : ∀ η ∈ Env.chain E α₀, η ∈ Env.chain E' α₀ := fun η hη => by
    rwa [Env.chain_congr_perm (Ω := E) (Ω' := E') (fun x => by rw [hh]) (fun p => by rw [ha])
      α₀] at hη
  refine ⟨_, w₀, hx₀, ?_, Env.InsideFoldedHidingChain.transport hch hIFH, hout₀ hout, hnv₀⟩
  rcases hcase with rfl | ⟨P₂, hP, hr₁, hr₂⟩
  · exact fun _ h => h
  · have hi : E.curFrame.bindings.length ≤ p := by
      have h' := hout
      unfold Env.OutsideCurFrame at h'
      rw [Call.EnvWrite.curFrame_length_eq hw] at h'
      exact h'
    exact hcr hi S P₂ ℓ α₀ a τ_p_0 τ_p w₀ w hP hr₁ hr₂ hmem

/-- **The sources below a folded value whose field has a node inserted at depth** (round m294A;
    ARL-LIFT): a borrow below the anchor is one of the source (`EnvWrite.fieldInsert_back_m163B`),
    with its content unless the inserted node's path crosses it; a crossed member at an outer
    anchor is given (`hcr`). -/
theorem Env.ksSourceBelow_insert_m294A {Γ : BC.LftCtx} {E E' : Env} {p k : Nat}
    {Q P R : PathElems} {c nd f' : Value} (hk : k < vs.length)
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false hd τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false hd τs (vs.set k f') ηs ζ φ) E')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P nd f') (hnd : Read nd R c)
    (hb : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read nd S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ T', S = R ++ T' ∧ Read c T' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ∀ T', ¬ nd.VisibleAlongUpToFolded (R ++ T'))
    (hh : E'.hidden = E.hidden) (ha : E'.anchors = E.anchors)
    (hcr : E.curFrame.bindings.length ≤ p → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ a : Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w₀ w : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) → Write w₀ P₂ nd w →
      (α₀ ∈ Env.memLfts_m210C Γ E ∨ a ∈ Env.memLfts_m210C Γ E) →
      ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w τ_p)
    (S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (hx : EnvRead E' ((⟨p, Q⟩ : Path) ++ S) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hout : E'.OutsideCurFrame ((⟨p, Q⟩ : Path) ++ S))
    (hnvis : ¬ E'.VisiblePath ((⟨p, Q⟩ : Path) ++ S))
    (hmem : α₀ ∈ Env.memLfts_m210C Γ E ∨ a ∈ Env.memLfts_m210C Γ E) :
    ∃ (q₀ : Path) (w₀ : Value), EnvRead E q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
      (∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w τ_p) ∧
      (E.InsideFoldedHidingChain q₀ α₀ → E'.InsideFoldedHidingChain ((⟨p, Q⟩ : Path) ++ S) α₀) ∧
      E.OutsideCurFrame q₀ ∧ ¬ E.VisiblePath q₀ := by
  obtain ⟨S', w₀, hx₀, hnv₀, hout₀, hIFH, -, hcase, -⟩ :=
    Call.EnvWrite.fieldInsert_back_m163B hk hr hw hrc hwP hnd hb hnv hx hnvis
  have hch : ∀ η ∈ Env.chain E α₀, η ∈ Env.chain E' α₀ := fun η hη => by
    rwa [Env.chain_congr_perm (Ω := E) (Ω' := E') (fun x => by rw [hh]) (fun p => by rw [ha])
      α₀] at hη
  refine ⟨_, w₀, hx₀, ?_, Env.InsideFoldedHidingChain.transport hch hIFH, hout₀ hout, hnv₀⟩
  rcases hcase with rfl | ⟨P₁, P₂, hP, hr₁, hw₁⟩
  · exact fun _ h => h
  · have hi : E.curFrame.bindings.length ≤ p := by
      have h' := hout
      unfold Env.OutsideCurFrame at h'
      rw [Call.EnvWrite.curFrame_length_eq hw] at h'
      exact h'
    exact hcr hi P₁ P₂ ℓ α₀ a τ_p_0 τ_p w₀ w hP hr₁ hw₁ hmem

/-- **A walk raise's path is a folded spine of the anchor** (round m294A): a loan spine in a field
    (`Value.LoanSpineAlong.foldedSpine`), then, at a chain step, the inner raise's path below the
    inner fold. -/
theorem Value.RaiseWrap.foldedSpine_m294A {Γ : BC.LftCtx} {Α : BC.LftSet} {K K' c : Value}
    {P : PathElems} {lf : Value.WrapLeaf} (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    K.FoldedSpineAlong P := by
  induction h with
  | leafBot hk _ _ _ _ hP =>
      exact ⟨_, List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine _ hP⟩
  | leafVml hk _ _ _ _ hP =>
      exact ⟨_, List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine _ hP⟩
  | leafRes hk _ _ _ _ hP =>
      exact ⟨_, List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine _ hP⟩
  | leafArl hk _ _ _ _ hP =>
      exact ⟨_, List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine _ hP⟩
  | step hk _ _ _ _ hR hrK _ _ _ _ _ ih =>
      exact ⟨_, List.getElem?_eq_getElem hk, (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr
        ⟨Value.LoanSpineAlong.foldedSpine _ hR, ih⟩⟩

/-- **No member is crossed by a W or ARL-LIFT step at an outer binding** (round m294A; the member
    form of `Env.CrossedUnburied.noMemberU_m243A`): a crossed borrow on a folded spine of an outer
    binding is unburied (`Env.CrossedUnburied`), a member there is not exposed (the member fact). -/
theorem Env.MembersUnexposed_m210C.notCrossed_m294A {Γ : BC.LftCtx} {E : Env} {p : Nat}
    {x : String} {root : Value} {Pleaf : PathElems} (hmu : Env.MembersUnexposed_m210C D Γ E)
    (hget : E.bindings[p]? = some (.named x, root)) (hi : E.curFrame.bindings.length ≤ p)
    (hu : Env.CrossedUnburied D E p root Pleaf) {P₁ P₂ : PathElems} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} (hP : Pleaf = P₁ ++ .deref :: P₂)
    (hr : Read root P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hsp : root.FoldedSpineAlong P₁)
    (hmem : α₀ ∈ Env.memLfts_m210C Γ E ∨ a ∈ Env.memLfts_m210C Γ E) : False := by
  obtain ⟨h1, h2⟩ := hu P₁ P₂ ℓ α₀ (some a) τ_p_0 τ_p w hP hr hi
  exact Env.membersUnexposed_iff_m210C.mp hmu ⟨p, P₁⟩ x root ℓ α₀ (some a) τ_p_0 τ_p w hi hget hr
    (hmem.imp id fun ha => ⟨a, rfl, ha⟩) ⟨hsp, h1, h2⟩

/-- **The sources across a W step of the post-phase walk** (round m294A): the anchor rewrite, its
    crossed members impossible (`Env.MembersUnexposed_m210C.notCrossed_m294A`; the raise's path is
    a folded spine, `Value.RaiseWrap.foldedSpine_m294A`). -/
theorem Env.PostWalkStepW.ksSource_m294A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hmu : Env.MembersUnexposed_m210C D Γ Ω)
    (hs : Env.PostWalkStepW D Δ Γ Tr Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.KSSource_m294A D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, hQ, hrK, hrw,
    -, -, -, -, hcu, -, -, hwK, rfl, -⟩ := hs
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ) (Ω.update i out) :=
    .base hl hwK rfl
  refine Env.ksSource_of_write_m294A hrE hwE
    (fun _ => by rw [Value.toBC_fold_content _ vs]; exact BC.Subtype.refl' _)
    (.inr (by rw [Value.toBC_fold_content _ vs])) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w hx hout _ hmem =>
      Env.ksSourceBelow_anchor_m294A hrE hwE hrw.mbCorr hrw.visBack_m183A hh ha
        (fun hi S₁ P₂ ℓ₁ α₁ a₁ τ₁ τ₂ w₁ w₂ hP hr₁ _ hmem₁ => False.elim ?_) S ℓ α₀ a τ_p_0 τ_p w hx
        hout hmem
  have hsp : root.FoldedSpineAlong (Q ++ S₁) := by
    have hK := hrw.foldedSpine_m294A
    rw [hP] at hK
    exact (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr
      ⟨hQ, Value.FoldedSpineAlong.of_append_m21 hK⟩
  exact hmu.notCrossed_m294A hget hi hcu (P₁ := Q ++ S₁) (P₂ := P₂)
    (by rw [hP, List.append_assoc]) (hrK.append hr₁) hsp hmem₁

/-- **The sources across a gated DEAD-RIGHT-F step** (round m294A): the anchor rewrite
    (`Env.PostWalkStepDRG.anchorM_m294A`), a crossed member at an outer anchor retyped by the
    gate's crossing fact (its selection `Env.DrMemberSel_m294A`) in every killed context. -/
theorem Env.PostWalkStepDRG.ksSource_m294A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hs : Env.PostWalkStepDRG D Δ Γ Tr Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.KSSource_m294A D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, Pf, T, n, hd, τs, vs, vs', ηs, ζ, φ, hget, hrK, hwK, hmc, hvb, -,
    hcr, rfl⟩ := hs.anchorM_m294A
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false hd τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false hd τs vs' ηs ζ φ) (Ω.update i out) :=
    .base hl hwK rfl
  exact Env.ksSource_of_write_m294A hrE hwE
    (fun _ => by rw [Value.toBC_fold_content _ vs]; exact BC.Subtype.refl' _)
    (.inr (by rw [Value.toBC_fold_content _ vs])) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w hx hout _ hmem =>
      Env.ksSourceBelow_anchor_m294A hrE hwE hmc hvb hh ha
        (fun hi S₁ P₂ ℓ₁ α₁ a₁ τ₁ τ₂ w₁ w₂ hP hr₁ hr₂ hmem₁ b h₀ =>
          hcr S₁ P₂ ℓ₁ α₁ (some a₁) τ₁ τ₂ w₁ w₂ hP hr₁ hr₂
            (.inr ⟨hi, .inl (hmem₁.imp id fun ha₁ => ⟨a₁, rfl, ha₁⟩)⟩) _ (BC.Ctx.Le.kill_self _ _) h₀)
        S ℓ α₀ a τ_p_0 τ_p w hx hout hmem

/-- **The sources across an ARL-LIFT step** (round m294A): the insertion below the anchor, its
    crossed members impossible (`Env.MembersUnexposed_m210C.notCrossed_m294A`; the path is a loan
    spine of the field). -/
theorem Env.PostWalkStepAL_m140D.ksSource_m294A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hmu : Env.MembersUnexposed_m210C D Γ Ω)
    (hs : Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.KSSource_m294A D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, Ls, α', β', τ_p', τ_c',
    X, f', -, hget, hQ, hrK, hwK, -, -, hsp, hrN, hwP, -, -, -, -, hcu, -, -, rfl, -⟩ := hs
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hwK rfl
  refine Env.ksSource_of_write_m294A hrE hwE
    (fun _ => by rw [Value.toBC_fold_content _ vs]; exact BC.Subtype.refl' _)
    (.inr (by rw [Value.toBC_fold_content _ vs])) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w hx hout hnvis hmem =>
      Env.ksSourceBelow_insert_m294A hk hrE hwE hrN hwP
        (Value.arlLift_read_m163B Ls α' β' τ_p' τ_c' X N)
        (fun _ _ _ _ _ _ _ hS => Value.arlLift_mutBorrow_m163B hS)
        (Value.arlLift_not_visibleUpToFolded_m163B Ls α' β' τ_p' τ_c' X N) hh ha
        (fun hi P₁ P₂ ℓ₁ α₁ a₁ τ₁ τ₂ w₁ w₂ hP hr₁ _ hmem₁ => False.elim ?_) S ℓ α₀ a τ_p_0 τ_p w
        hx hout hnvis hmem
  have hrf : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P₁)
      (.mutBorrow ℓ₁ α₁ (some a₁) τ₁ τ₂ w₁) :=
    Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hr₁⟩
  have hfs : root.FoldedSpineAlong (Q ++ .field k :: P₁) := by
    have hP' := Value.LoanSpineAlong.foldedSpine P hsp
    rw [hP] at hP'
    exact (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr
      ⟨hQ, ⟨_, List.getElem?_eq_getElem hk, Value.FoldedSpineAlong.of_append_m21 hP'⟩⟩
  exact hmu.notCrossed_m294A hget hi hcu (P₁ := Q ++ .field k :: P₁) (P₂ := P₂)
    (by rw [hP]; simp) (hrK.append hrf) hfs hmem₁

/-- **The sources across an AWc step** (round m332A; round m423B: AWc): a current-frame update
    keeping the root's BC view (`Env.ksSource_of_write_m294A` at the root), no outer borrow below
    it. -/
theorem Env.PostWalkStepAWc_m419I.ksSource_m332A {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.KSSource_m294A D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, hget, hi, hto, rfl⟩ := hs.rootData
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  refine Env.ksSource_of_write_m294A (π := ⟨i, []⟩) (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) rfl) (fun _ => by rw [hto]; exact BC.Subtype.refl' _) (.inr hto) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w _ hout _ _ => absurd hout ?_
  unfold Env.OutsideCurFrame
  rw [Env.curFrame_bindings_length_update]
  exact Nat.not_le.mpr hi

/-- **The sources across a RAISE-DR step** (round m391A): as AW, a current-frame update keeping
    the root's BC view (`Env.ksSource_of_write_m294A` at the root), no outer borrow below it. -/
theorem Env.PostWalkStepRD_m385I.ksSource_m391A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hs : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.KSSource_m294A D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, hget, hi, hto, rfl⟩ := hs.rootData
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  refine Env.ksSource_of_write_m294A (π := ⟨i, []⟩) (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) rfl) (fun _ => by rw [hto]; exact BC.Subtype.refl' _) (.inr hto) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w _ hout _ _ => absurd hout ?_
  unfold Env.OutsideCurFrame
  rw [Env.curFrame_bindings_length_update]
  exact Nat.not_le.mpr hi

/-- **The sources across an FF-NORM step** (round m605B): as RAISE-DR, a current-frame update keeping
    the root's BC view (`Env.ksSource_of_write_m294A` at the root), no outer borrow below it. -/
theorem Env.PostWalkStepFF_m605B.ksSource_m605B {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.PostWalkStepFF_m605B D Δ Γ Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.KSSource_m294A D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, hget, hi, hto, rfl⟩ := hs.rootData
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  refine Env.ksSource_of_write_m294A (π := ⟨i, []⟩) (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) rfl) (fun _ => by rw [hto]; exact BC.Subtype.refl' _) (.inr hto) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w _ hout _ _ => absurd hout ?_
  unfold Env.OutsideCurFrame
  rw [Env.curFrame_bindings_length_update]
  exact Nat.not_le.mpr hi

/-- **The sources across an RC-W step** (round m620A): as FF-NORM, a current-frame update keeping
    the root's BC view (`Env.ksSource_of_write_m294A` at the root), no outer borrow below it. -/
theorem Env.PostWalkStepRC_m620A.ksSource_m620A {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.KSSource_m294A D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, hget, hi, hto, rfl⟩ := hs.rootData
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  refine Env.ksSource_of_write_m294A (π := ⟨i, []⟩) (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) rfl) (fun _ => by rw [hto]; exact BC.Subtype.refl' _) (.inr hto) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w _ hout _ _ => absurd hout ?_
  unfold Env.OutsideCurFrame
  rw [Env.curFrame_bindings_length_update]
  exact Nat.not_le.mpr hi

/-- **The sources across a step of the post-phase walk** (round m294A): W, gated DEAD-RIGHT-F,
    ARL-LIFT, AW (round m332A), the hidden lifetimes and anchor pairs kept (`Env.PostWalkStep.carry`). -/
theorem Env.PostWalkStep.ksSource_m294A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hmu : Env.MembersUnexposed_m210C D Γ Ω) (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω') :
    Env.KSSource_m294A D Δ Γ Ω Ω' := by
  obtain ⟨-, -, -, -, hh, ha, -⟩ := hs.carry hinv hfks
  rcases hs with hW | hDR | hAL | hAW | hRD | hFF | hRC
  · exact hW.ksSource_m294A hmu hh ha
  · exact hDR.ksSource_m294A hh ha
  · exact hAL.ksSource_m294A hmu hh ha
  · exact hAW.ksSource_m332A hh ha
  · exact hRD.ksSource_m391A hh ha
  · exact hFF.ksSource_m605B hh ha
  · exact hRC.ksSource_m620A hh ha

/-- **The kill-step half of the End kit across a step of the post-phase walk** (round m294A). -/
theorem Env.SimKitKS.postWalkStep_m294A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hmu : Env.MembersUnexposed_m210C D Γ Ω) (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω')
    (h : Env.SimKitKS D Δ Γ [] Ω) : Env.SimKitKS D Δ Γ [] Ω' := by
  obtain ⟨-, hinv₁, -, -, hh, ha, -⟩ := hs.carry hinv hfks
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    rcases hs with hW | hDR | hAL | hAW | hRD | hFF | hRC
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := hW
      rfl
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hDR.anchorM_m294A
      rfl
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := hAL
      rfl
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hAW.rootData; rfl
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hRD.rootData; rfl
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hFF.rootData; rfl
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hRC.rootData; rfl
  have hwf : Env.WellFormedAndLive D Δ Γ Ω' := by
    simpa only [Env.consAnonList_nil] using hinv₁.core.wellFormedAndLive
  exact h.stepM_m294A (hs.ksSource_m294A hinv hfks hmu) hh ha hu hinv.hiddenWf.2.1
    (fun q ℓ α₀ a τ_p_0 τ_p w hr => hwf.view_live_m210C q ℓ α₀ a τ_p_0 τ_p w hr)

/-- **The kill-step half of the End kit along the post-phase walk** (round m294A), with the member
    fact carried alongside (`Env.MembersUnexposed_m210C.postWalkStep_m252B`). No row. -/
theorem Env.SimKitKS.postWalk_m294A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω_w : Env} (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω Ω_w)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hmu : Env.MembersUnexposed_m210C D Γ Ω) (h : Env.SimKitKS D Δ Γ [] Ω) :
    Env.SimKitKS D Δ Γ [] Ω_w := by
  have key : Env.SimKitKS D Δ Γ [] Ω_w ∧ Env.MembersUnexposed_m210C D Γ Ω_w := by
    induction hwalk with
    | refl => exact ⟨h, hmu⟩
    | tail hpre hstep ih =>
        obtain ⟨-, hinv₁, hfks₁, -⟩ := Env.postWalk_carry hpre hinv hfks
        obtain ⟨-, -, -, -, -, ha₁, -⟩ := hstep.carry hinv₁ hfks₁
        exact ⟨ih.1.postWalkStep_m294A hinv₁ hfks₁ ih.2 hstep,
          ih.2.postWalkStep_m252B hstep ha₁⟩
  exact key.1

/-- **The kill-step half of the End kit at the exit of the post-phase walk, from `sim_inv` at the
    End's entry, with no row** (round m294A, END-KS): the walk start
    (`ReorgEnd.simKitKS_walkStart_m294A`) carried along the walk (`Env.SimKitKS.postWalk_m294A`,
    the member fact at the walk start `hmu` — B8 has it from
    `Env.MembersUnexposed_m210C.endExit_m237A`). -/
theorem Env.SimKitKS.walkExit_m294A {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Tr : Nat → Lifetime → Prop} {Ω Ω_b Ω_f Ω' Ω_w : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hstart : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden ∧
      Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden)
    (hmu : Env.MembersUnexposed_m210C D (Γ.endLifetimes Alpha) Ω'.dropDeadHidden)
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha) Tr)
      Ω'.dropDeadHidden Ω_w) :
    Env.SimKitKS D Δ (Γ.endLifetimes Alpha) [] Ω_w :=
  Env.SimKitKS.postWalk_m294A hwalk hstart.1 hstart.2 hmu
    (ReorgEnd.simKitKS_walkStart_m294A hinv hbatch hsteps hinvf hend)

end WalkKS294


end BorrowCheck.LLBCA

end
