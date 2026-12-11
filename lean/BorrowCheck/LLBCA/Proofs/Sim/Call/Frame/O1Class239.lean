module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterFormsTouch
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterProt

/-!
# O1 along the End run as a class carry at the gate G₁ᵗ (round m239B, W1 of `reports/bc3-wI-m234.md`)

Port of m234I's kernel-checked scratch `Tests/M234IO1ClassScratch.lean` (tree `int`), adjusted to
base372 (the gate closures are `Env.ClassBackM231`, ungated; the give-back slice carries the view as
an `Option`). O1 ("initial lifetime not hidden at the phase start, tracked against the phase
context `Ξ = kill(Γ, Α)^Ω₀`") is carried along the checked End run exactly as P2-K's G₂
(`Env.ClassKillFormsMovingRest.g2_m223A`, `ReorgEnd.p2kFormsRest_run_m21`), with NO
`Env.MovingLanded`. Consequences: the MB-Keep branch M1 of `Env.CallerContainerBelow.of_write_core`
(`Call/Frame/EndCarry.lean`) is a theorem (`ReorgEnd.o1_mbKeep_m234I`), and (O) at the unhidden
views holds at the run's exit (`ReorgEnd.outerCurKillStepsU_exit_m234I`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open BorrowCheck.BC (LftCtx LftLive LftDead)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- O1's gate, tracked against the phase context `Ξ = kill(Γ, Α)^Ω₀`. -/
def Env.G1Gate_m234I (Γs : BC.LftCtx) (Alpha : Finset Lifetime) (Ω₀ : Env) (α₀ a : Lifetime) : Prop :=
  α₀ ∉ Ω₀.hidden.toFinset ∧
    (α₀ ∉ (Env.hctx (Γs.kill Alpha) Ω₀).frozen ∨ a ∉ (Env.hctx (Γs.kill Alpha) Ω₀).frozen)

abbrev Env.G1C_m234I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γs : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω₀ : Env) : Env → Path → Lifetime → Option Lifetime → Prop :=
  Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)
    (Env.OuterGateClass (Env.G1Gate_m234I Γs Alpha Ω₀))
    (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀))

theorem Env.G1C_m234I.gbSlice {Γs : BC.LftCtx} {Alpha : Finset Lifetime} {Ω₀ s t : Env}
    {π_w : Path} {nv : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s)
    (hr : Read nv S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hc : Env.G1C_m234I D Δ Γs Alpha Ω₀ t (π_w ++ S) α₀ α) :
    Env.GBSliceM44 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s t π_w nv S := by
  obtain ⟨⟨hout, a, rfl, hg⟩, ht, -⟩ := hc
  exact ⟨hs, ht, hout, ℓ, α₀, some a, τ_p_0, τ_p, w, hr, hg.2.imp_right fun h => ⟨a, rfl, h⟩⟩

/-- The frozen sets of the phase start's context and of the phase context agree. -/
theorem Env.hctx_kill_frozen_m234I {Γs : BC.LftCtx} {Alpha : Finset Lifetime} {Ω₀ : Env}
    (hgroup : BC.NoOutliveFrozen Γs Alpha) :
    (Env.hctx (Γs.kill Alpha) Ω₀).frozen = (Env.hctx Γs Ω₀).frozen := by
  simp only [Env.hctx, Env.frz, hgroup.killSet_frozen]

theorem Env.G1_visible_false_m234I {Γs : BC.LftCtx} {Alpha : Finset Lifetime} {Ω₀ s : Env}
    (hgroup : BC.NoOutliveFrozen Γs Alpha)
    (hOF : Env.OuterFramesFrozen (Env.hctx Γs Ω₀) s) {ρ : Path} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead s ρ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hout : s.OutsideCurFrame ρ) (hvis : s.VisiblePath ρ) (hg : Env.G1Gate_m234I Γs Alpha Ω₀ α₀ a) :
    False := by
  obtain ⟨x, root, hget, hva⟩ := hvis
  obtain ⟨b, root', hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  rw [hget] at hb
  cases hb
  have hmem : (BC.Binder.named x, root) ∈ s.outFrames.bindings :=
    Env.mem_outFrames_bindings_iff.mpr ⟨ρ.pos, hout, hget⟩
  have ha : a ∈ root.toBC.lifetimes :=
    Read.toBC_lifetimes_subset hrd hva (by
      simp [Value.toBC, BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
  have ha₀ : α₀ ∈ root.initLfts := hrd.initLfts_subset hva (by simp [Value.initLfts])
  have hf := hOF x root hmem (Finset.mem_union_left _ ha)
  have hf₀ := hOF x root hmem (Finset.mem_union_right _ ha₀)
  rw [← Env.hctx_kill_frozen_m234I (Alpha := Alpha) hgroup] at hf hf₀
  rcases hg.2 with h | h
  · exact h hf₀
  · exact h hf

theorem Env.G1_transfer_m234I {Γs : BC.LftCtx} {Alpha : Finset Lifetime} {Ω₀ s t : Env}
    (hgroup : BC.NoOutliveFrozen Γs Alpha)
    {ρ_s ρ_t : Path} (hOF : Env.OuterFramesFrozen (Env.hctx Γs Ω₀) s)
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s)
    (hpos : ρ_s.pos = ρ_t.pos)
    (hlen : t.curFrame.bindings.length = s.curFrame.bindings.length)
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hr : EnvRead s ρ_s (.mutBorrow ℓ β₀ β σ_0 σ w))
    (hC : Env.G1C_m234I D Δ Γs Alpha Ω₀ t ρ_t β₀ β)
    (hn : ¬ (((¬ s.VisiblePath ρ_s ∨ False) ∧ Env.G1C_m234I D Δ Γs Alpha Ω₀ s ρ_s β₀ β) ∨
      Env.FoldSealAtM18 D s ρ_s)) :
    HasType D Δ ((Env.hctx (Γs.kill Alpha) Ω₀).killOpt β) ∅ w σ := by
  by_cases hfr : Env.FormedAtM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ρ_s
  · exact hs.formedKill_m21 hfr hr
  · exfalso
    obtain ⟨⟨hout, a, rfl, hg⟩, -, -⟩ := hC
    have houts : s.OutsideCurFrame ρ_s := by
      unfold Env.OutsideCurFrame at hout ⊢
      omega
    have hCs : Env.G1C_m234I D Δ Γs Alpha Ω₀ s ρ_s β₀ (some a) :=
      ⟨⟨houts, a, rfl, hg⟩, hs, hfr⟩
    have hvis : s.VisiblePath ρ_s := by
      by_contra h
      exact hn (.inl ⟨.inl h, hCs⟩)
    exact Env.G1_visible_false_m234I hgroup hOF hr houts hvis hg

/-- **O1's moving rest at the class G₁ᵗ**: the ten fields, as `g2_m223A`. -/
theorem Env.ClassKillFormsMovingRest.g1_m234I {Γs : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ : Env} (hgroup : BC.NoOutliveFrozen Γs Alpha) (hG : Env.GiveBackFormsM44 D Δ) :
    Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (fun _ => False)
      (Env.G1C_m234I D Δ Γs Alpha Ω₀) (Env.G2R_m223A D Δ Γs Alpha Ω₀) := by
  refine { mutBorrowKill := ?_, virtualMutLoan := ?_, mutBorrowCyclic := ?_,
           pinnedMutBorrowKill := ?_, pinnedMutBorrowCyclic := ?_, cyclicMutBorrow := ?_,
           resBorrowActivate := ?_, resBorrowCyclic := ?_, cyclicResBorrow := ?_,
           cyclicResBorrowMutReturn := ?_ }
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f Α_l _ _ hR _ _ _ _ _ _ _
      _ _ S_t ℓ' β₀ β σ_0 σ w' hnP hr _ hc _
    exact absurd (.inr (Env.G1C_m234I.gbSlice hR.2.2 hr hc)) hnP
  · intro s t π_l α₀ α α' v v_f τ_f τs Α_l _ _ hR _ _ _ _ _ _ S_t ℓ' β₀ β σ_0 σ w' hnP hr _ hc _
    exact absurd (Env.G1C_m234I.gbSlice hR.2.2 hr hc) hnP
  · intro s t π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c _ _ hR _ hrb _ _ _ _
      hw S ℓ' β₀ β σ_0 σ w hrS hC hn
    exact Env.G1_transfer_m234I hgroup (ρ_s := π_b ++ (PathElem.deref :: S))
      (ρ_t := π_b ++ (PathElem.cycle :: S)) hR.1.2 hR.2.2 rfl
      hw.curFrame_bindings_length (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩)) hC hn
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l _ _ hR _ _ _ _
      _ _ _ _ _ S_t ℓ' β₀ β' σ_0 σ w' hnP hr _ hc _
    exact absurd (.inr (Env.G1C_m234I.gbSlice hR.2.2 hr hc)) hnP
  · intro s t π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c _ _ hR _ hrb _ _
      _ _ hw S ℓ' β₀ β' σ_0 σ w hrS hC hn
    exact Env.G1_transfer_m234I hgroup (ρ_s := π_b ++ (PathElem.deref :: S))
      (ρ_t := π_b ++ (PathElem.cycle :: S)) hR.1.2 hR.2.2 rfl
      hw.curFrame_bindings_length (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩)) hC hn
  · intro s Ω₁ t π_b π_l vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f Α_l hwf hΞ hR _ hrb
      hrl hdisj hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w' _ hr _ hc _
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Env.hidden_two_writes_m218I hrb hw₁ ((hw₁.read_disjoint hdisj).mpr hrl) hw₂ (by
        cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq])
    exact Env.GBSliceM44.cyclicMutBorrow_m218I hG hwf hΞ hrb hrl hdisj hw₁ hseq
      hw₂ hhid (Env.G1C_m234I.gbSlice hR.2.2 hr hc) hr
  · intro s Ω₁ t π_l π_b res_l res_b vis ℓ α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b
      τ_s_l τ_s_b v_c v_p Α_b nl _ hΞ hR _ hrl hrb hα₀ hdisj hseq _ hnlw heq hnlH hnlh hw₁ hw₂
      S_t ℓ' β₀' β' σ_0 σ w' _ hr _ hc _
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
        cases res_b with
        | false | true => simp [Value.hidden, hseq.hidden_eq, hnlh])
    exact Env.GBSliceM44.resBorrowActivate_m218I hG hΞ hrl hrb hα₀ hdisj hseq heq hnlw
      hnlH hw₁ hw₂ hhid (Env.G1C_m234I.gbSlice hR.2.2 hr hc) hr
  · intro s t π_l nv _ _ hR _ _ hw oldL v_c hro hch S_t S ℓ' β₀ β σ_0 σ w hrS _ hC hn
    exact Env.G1_transfer_m234I hgroup (ρ_s := π_l ++ (PathElem.loan :: S))
      (ρ_t := π_l ++ S_t) hR.1.2 hR.2.2 rfl
      hw.curFrame_bindings_length (hro.append (Read.cons_iff.mpr ⟨v_c, hch, hrS⟩)) hC hn
  · intro s Ω₁ t π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p Α_b _ _ hR _ hrl hrb
      hdisj hseq hw₁ hw₂ S_t ℓ' β₀' β' σ_0 σ w' _ hr _ hc _
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
        simp [Value.hidden, hseq.hidden_eq])
    exact Env.GBSliceM44.cyclicResBorrow_m218I hG hrl hrb hdisj hseq hw₁ hw₂
      hhid (Env.G1C_m234I.gbSlice hR.2.2 hr hc) hr
  · intro s t π_l vis ℓ Α_c β₀ β_l τ_f τs v_c v_p v_f Α_l _ _ hR _ _ _ _ _ S_t ℓ' β₀' β σ_0 σ w'
      hnP hr _ hc _
    exact absurd (Env.G1C_m234I.gbSlice hR.2.2 hr hc) hnP

/-- O1 at the phase entry, as class kill-forms at G₁ᵗ. -/
theorem Env.g1_classEntry_m234I {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (h : Env.FrozenKillStepsV2 D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) :
    Env.ClassKillForms D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Env.OuterGateClass (Env.G1Gate_m234I Γ Alpha Ω)) Ω := by
  classical
  rintro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv ⟨hout, a, rfl, g₁, g₂⟩
  refine h.outerViewEntry hhw hgroup π_b ℓ α₀ a τ_p_0 τ_p w hr (hnv.resolve_right id) hout
    (fun hm => g₁ (List.mem_toFinset.mpr hm)) ?_
  rcases g₂ with g | g
  · exact .inr fun hf => g (Env.frozen_subset_hctx _ Ω hf)
  · exact .inl fun hf => g (Env.frozen_subset_hctx _ Ω hf)

/-- **O1 at the gate G₁ᵗ along the End run** — no `Env.MovingLanded`, no row. -/
theorem ReorgEnd.o1Forms_run_m234I {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b s : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)
    (hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x s →
      Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x)
    (hSl : Env.SlotFormsM10 D Δ) :
    Env.ClassKillForms D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Env.OuterGateClass (Env.G1Gate_m234I Γ Alpha Ω)) s := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hfks2 : Env.FrozenKillStepsV2 D Δ Γ Ω := by
    have h := hinv.frozenKillSteps2.real.1
    simpa only [Env.consAnonList_nil] using h
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have hb := (Env.g1_classEntry_m234I (Alpha := Alpha) hfks2 hhw hgroup).shrEnvEnd hbatch
    hwf.toWellFormed.variantsWf hsb
    fun hw => Env.ClassBackM231.of_ungated (Env.OuterGateClass.of_envWrite hw)
  have hmv := Env.ClassKillFormsMoving.of_rest_m21 (K := Γ.kill Alpha) hSl
    (fun _ h => ⟨h.1.1.1, h.1.1.2.1, h.2.1⟩) (fun _ h => h.2.2)
    (fun hx _ _ _ _ _ _ _ hfr hr => Env.StateFactsM21.formedKill_m21 hx hfr hr)
    (fun hw => Env.ClassBackM231.of_ungated (Env.OuterGateClass.of_envWrite hw))
    (Env.ClassKillFormsMovingRest.g1_m234I (Γs := Γ) (Alpha := Alpha) (Ω₀ := Ω) hgroup hSl.2.2)
  exact Env.ClassKillFormsH.trace_m21
    (fun h => Env.ClassBackM231.of_ungated (Env.OuterGateClass.of_step h))
    (fun _ _ _ _ _ _ _ _ _ _ _ hc => Env.OuterGateClass.keep hc) hmv hsteps
    (fun h => ⟨ReorgEnd.ksReach_run_m45 hinv hgroup hbatch h,
      ReorgEnd.Checked.outerFramesFrozen_m223A hinv hgroup hbatch h⟩) hF hb


/-- **M1 of the MB-Keep step without `Env.MovingLanded`**: the kept borrow of an MB-Keep at an
    outer position whose initial lifetime is not hidden at the phase start is typed at its
    promise in the phase context (its view is dead there, hence not frozen: the borrow is in
    G₁ᵗ). Replaces the branch `hM1` of `Env.CallerContainerBelow.of_write_core`
    (`Call/Frame/EndCarry.lean:725`), whose second conjunct `Env.MovingLanded` goes. -/
theorem ReorgEnd.o1_mbKeep_m234I {Γs : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₀ Ω_b Ω_f : Env} {Ω'_r : BC.Env}
    (hinv₀ : Env.SimInvariant D Δ Γs [] Ω₀) (hgroup : BC.NoOutliveFrozen Γs Alpha)
    (hbatch : ShrEnvEnd (Env.hctx (Γs.kill Alpha) Ω₀) Ω₀ Ω_b)
    (hpre : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω_b Ω)
    (hpost : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γs Alpha Ω'_r Ω_f)
    {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p v_c)) (hnv : ¬ Ω.VisiblePath π)
    (hout : Ω.OutsideCurFrame π) (hh : α₀ ∉ Ω₀.hidden)
    (hd : BC.LftDead (Env.hctx (Γs.kill Alpha) Ω) (some a))
    (hSl : Env.SlotFormsM10 D Δ) :
    HasType D Δ (Env.hctx (Γs.kill Alpha) Ω) ∅ v_c τ_p := by
  have htr : ReorgEnd D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω₀ Ω :=
    (ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hbatch).trans hpre.toReorgEnd
  have hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) x Ω →
      Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) x := fun h₀ hx =>
    ReorgEnd.Checked.stateFactsM44 hinv₀ hbatch h₀ (hx.trans hpost) hinvf
  have hK : Env.hctx (Γs.kill Alpha) Ω = Env.hctx (Γs.kill Alpha) Ω₀ :=
    ReorgEnd.hctx_eq (D := D) (Δ := Δ) htr
  have hanf : a ∉ (Env.hctx (Γs.kill Alpha) Ω₀).frozen := fun h =>
    hd.not_live (hK ▸ (Env.hctx (Γs.kill Alpha) Ω₀).frozenLive h)
  have h := ReorgEnd.o1Forms_run_m234I hinv₀ hgroup hbatch hpre hF hSl
    π ℓ α₀ (some a) τ_p_0 τ_p v_c hr (.inl hnv)
    ⟨hout, a, rfl, fun hm => hh (List.mem_toFinset.mp hm), .inr hanf⟩
  rw [← hK, BC.LftCtx.kill_eq_of_dead hd] at h
  exact h

/-- **O1 at the gate G₁ᵗ at the end of the checked run**, in the killed context of the last
    state (the twin of `ReorgEnd.fksViewKillProt_exit_m226B`). -/
theorem ReorgEnd.o1Exit_m234I {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b Ω_f : Env}
    {Ω'_r : BC.Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) (hSl : Env.SlotFormsM10 D Δ) :
    ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω_f π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω_f.VisiblePath π_b →
      Ω_f.OutsideCurFrame π_b → α₀ ∉ Ω_f.hidden →
      (α₀ ∉ (Env.hctx (Γ.kill Alpha) Ω_f).frozen ∨ a ∉ (Env.hctx (Γ.kill Alpha) Ω_f).frozen) →
      HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω_f).killOpt (some a)) ∅ w τ_p := by
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hbatch).trans hsteps.toReorgEnd
  have hK : Env.hctx (Γ.kill Alpha) Ω_f = Env.hctx (Γ.kill Alpha) Ω :=
    ReorgEnd.hctx_eq (D := D) (Δ := Δ) htr
  have hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x Ω_f →
      Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x := fun h₀ hx =>
    ReorgEnd.Checked.stateFactsM44 hinv hbatch h₀ hx hinvf
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hh htrk
  rw [hK] at htrk ⊢
  exact ReorgEnd.o1Forms_run_m234I hinv hgroup hbatch hsteps hF hSl π_b ℓ α₀ (some a) τ_p_0 τ_p w
    hr (.inl hnv) ⟨hout, a, rfl,
      fun hm => hh ((ReorgEnd.hidden_iff htr α₀).mpr (List.mem_toFinset.mp hm)), htrk⟩


/-- **(O) at the unhidden views** (`Env.OuterCurKillSteps` / `Env.FksV2O_m140D` restricted to a
    view that is not hidden): the class the walk gate selects (`Env.OClass`). -/
def Env.OuterCurKillStepsU_m234I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    Ω.OutsideCurFrame π_b ∧ α₀ ∉ Ω.hidden.toFinset ∧ α ∉ Ω.hidden.toFinset ∧
    (α ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some α)) ∅ w τ_p

/-- (O) is its unhidden-view part and its hidden-view part. -/
theorem Env.outerCurKillSteps_iff_m234I {Γ : BC.LftCtx} {Ω : Env} :
    Env.OuterCurKillSteps D Δ Γ Ω ↔ Env.OuterCurKillStepsU_m234I D Δ Γ Ω ∧
      ∀ (π_b : Path) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        EnvRead Ω π_b (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
        Ω.OutsideCurFrame π_b ∧ α₀ ∉ Ω.hidden.toFinset ∧ α ∈ Ω.hidden.toFinset ∧
        (α ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
        HasType D Δ ((Env.hctx Γ Ω).killOpt (some α)) ∅ w τ_p := by
  classical
  constructor
  · intro h
    exact ⟨fun π_b ℓ α₀ α τ_p_0 τ_p w ⟨h1, h2, h3, h4, _, h6⟩ =>
        h π_b ℓ α₀ α τ_p_0 τ_p w ⟨h1, h2, h3, h4, h6⟩,
      fun π_b ℓ α₀ α τ_p_0 τ_p w ⟨h1, h2, h3, h4, _, h6⟩ =>
        h π_b ℓ α₀ α τ_p_0 τ_p w ⟨h1, h2, h3, h4, h6⟩⟩
  · rintro ⟨hU, hH⟩ π_b ℓ α₀ α τ_p_0 τ_p w ⟨h1, h2, h3, h4, h6⟩
    by_cases hα : α ∈ Ω.hidden.toFinset
    · exact hH π_b ℓ α₀ α τ_p_0 τ_p w ⟨h1, h2, h3, h4, hα, h6⟩
    · exact hU π_b ℓ α₀ α τ_p_0 τ_p w ⟨h1, h2, h3, h4, hα, h6⟩

/-- **(O) at the unhidden views at the end of the checked run** — a theorem (no
    `Env.OuterViewMovingKept`): an unhidden view that is not frozen in `kill(Γ, Α)` is not frozen
    in the phase context either. -/
theorem ReorgEnd.outerCurKillStepsU_exit_m234I {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b Ω_f : Env} {Ω'_r : BC.Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) (hSl : Env.SlotFormsM10 D Δ) :
    Env.OuterCurKillStepsU_m234I D Δ (Γ.kill Alpha) Ω_f := by
  classical
  rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hout, hα₀, hα, hfz⟩
  refine ReorgEnd.o1Exit_m234I hinv hgroup hbatch hsteps hinvf hSl π_b ℓ α₀ α τ_p_0 τ_p w hr hnv
    hout (fun h => hα₀ (List.mem_toFinset.mpr h)) ?_
  have key : ∀ x : Lifetime, x ∉ Ω_f.hidden.toFinset → x ∉ (Γ.kill Alpha).frozen →
      x ∉ (Env.hctx (Γ.kill Alpha) Ω_f).frozen := by
    intro x hxh hxf hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact hxf hm
    · exact hxh (Env.frz_subset_hidden _ _ hm)
  rcases hfz with h | h
  · exact .inr (key α hα h)
  · exact .inl (key α₀ hα₀ h)


end BorrowCheck.LLBCA.Call

end
