module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.DestDG463
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.TrigCovCarry466
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynCurRun537

/-!
# The trigger cover at the post-phase walk's start (round m466B)

`reports/bc3-wB-m466.md`. m463B's walk-start cover (`ReorgEnd.walkStartCov_m463B`) for the wider
class of the trigger cover (`Env.TrigSubj_m466B`: no ARL class, no visibility condition, any view):
a subject at the walk's start is covered by its endable root (FIX-POS), by its forgettability (the
pinning invariant at a relevant position, `Env.PinInv_m447A.trigFM_m466B`), or, in the destination
region, by the destination's visible dead-good node (`ReorgEnd.destCovG_m466B`). None of the three
arguments reads the ARL class or the view's hiddenness.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck

variable {D : BC.DeclCtx}

/-- **F_M at a subject of the trigger cover from the pinning invariant** (round m466B; m456A's
    `Env.PinInv_m447A.covFM_m456A` for the class `Env.TrigSubj_m466B`). -/
theorem Env.PinInv_m447A.trigFM_m466B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {s : Env} {Ξ : BC.LftCtx} {R : Nat → Prop} {EC : Path → Prop}
    {g : Lifetime → Prop} {H : Lifetime → Lifetime → Prop} (hD : D.WellFormed)
    (hJ : Env.PinInv_m447A D Δ Ξ R EC g H s) (hΞ : Env.hctx Γ s = Ξ)
    (hah : ∀ b v, (b, v) ∈ s.bindings → v.AnchorsHidden)
    (hwf : ∀ p ∈ s.bindings, ∃ (Α : BC.LftSet) (ad : Bool), p.2.WellFormed D Δ Ξ Α ad)
    (hg : ∀ a, a ∈ s.hidden → a ∉ Env.prot Γ s → g a)
    (hH : ∀ α₀ η, H α₀ η → η = α₀ ∨ η ∈ s.chain α₀) {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hs : Env.TrigSubj_m466B Γ s π x root ℓ α₀ α τ_p_0 τ_p w) (hR : R π.pos) (hEC : ¬ EC π) :
    ∃ (Α : BC.LftSet) (ins : Bool),
      BC.Forgettable D Δ.toBC (Env.hctx Γ s) Α ins (.mutBorrow (some α) τ_p w.toBC) := by
  obtain ⟨-, hget, hrr, hpa, hal, hα₀, hα₀p⟩ := hs
  have hl : s.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hpin : ∀ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y : Value),
      π.projs = P₁ ++ e :: P₂ → EnvRead s ⟨π.pos, P₁⟩ y → ¬ y.PinBlocks (H α₀) :=
    fun P₁ e P₂ y hP hy hb => hal P₁ e P₂ y hP ((EnvRead.root_iff_m380A hl).mp hy)
      (hb.mono fun η h => hH α₀ η h)
  have hsubj : Env.PinSubj_m447A g H s π :=
    ⟨ℓ, α₀, some α, τ_p_0, τ_p, w, .base hl hrr, hg α₀ hα₀ hα₀p, hpa.var_not_mem, hpin⟩
  rcases hJ π hR hsubj with hc | hc
  · obtain ⟨Α, ins, hf⟩ := hc.self_m456A hD hah hwf (.base hl hrr) hpa.var_not_mem hpin
    refine ⟨Α, ins, ?_⟩
    rw [hΞ]
    simpa [Value.toBC, BC.LftVar.ofOpt] using hf
  · exact absurd hc hEC

/-- **No subject of the trigger cover outside the entry cover** at a state with the EC-only pinning
    invariant (round m537A, R-COV P4: the twin of `Env.PinInv_m447A.trigFM_m466B` without the
    forgettable-cover disjunct). -/
theorem Env.PinInvEC_m537.trig_m537 {Γ : BC.LftCtx} {s : Env} {R : Nat → Prop}
    {EC : Path → Prop} {g : Lifetime → Prop} {H : Lifetime → Lifetime → Prop}
    (hJ : Env.PinInvEC_m537 R EC g H s)
    (hg : ∀ a, a ∈ s.hidden → a ∉ Env.prot Γ s → g a)
    (hH : ∀ α₀ η, H α₀ η → η = α₀ ∨ η ∈ s.chain α₀) {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hs : Env.TrigSubj_m466B Γ s π x root ℓ α₀ α τ_p_0 τ_p w) (hR : R π.pos) : EC π := by
  obtain ⟨-, hget, hrr, hpa, hal, hα₀, hα₀p⟩ := hs
  have hl : s.lookup π.pos = some root := by simp [Env.lookup, hget]
  exact hJ π hR ⟨ℓ, α₀, some α, τ_p_0, τ_p, w, .base hl hrr, hg α₀ hα₀ hα₀p, hpa.var_not_mem,
    fun P₁ e P₂ y hP hy hb => hal P₁ e P₂ y hP ((EnvRead.root_iff_m380A hl).mp hy)
      (hb.mono fun η h => hH α₀ η h)⟩

/-- **G_vis (and R_vis) at EVERY trigger-class subject at the post-phase walk's start** (round m628A,
    m626I's `walkStartGVisAll`, kernel-checked in `Tests/M626IGCovScratch.lean`): the proof of round
    m620A's `ReorgEnd.walkStartTrigAll_m620A`, whose `(R) ∨` disjunct was never used — FIX-POS by
    `Env.trigCovAt_of_rootEndable_m537`, the destination region by `ReorgEnd.destCovG_m466B`, the
    non-EC relevant branch empty by R-COV (`Env.PinInvEC_m537.trig_m537`). -/
theorem ReorgEnd.walkStartGVisAll_m628A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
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
    (hnone : Ω_f.noLifetimeFor (Γ.kill Alpha))
    (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value) (hs : Env.TrigSubj_m466B (Γ.endLifetimes Alpha) Ω'.dropDeadHidden π x root ℓ α₀ α
      τ_p_0 τ_p w) :
    Env.TrigCovAt_m466B D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω'.dropDeadHidden) root π.projs := by
  classical
  have hs₀ := hs
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfΩ.declsWf
  have hwfs : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := by
    simpa [Env.consAnonList] using hstart.core.wellFormedAndLive
  have hhws : Env.HiddenWf (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := hstart.hiddenWf
  obtain ⟨hcur, hget, -, -, -, -, -⟩ := hs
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
    have hup0 : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
    have hbatch' : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
      Env.endHardShrBorrows_shr (fun _ hα => BC.LftDead.dead rfl hα) Ω
    have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := fun c hc =>
      hif.upWf.2 c ((ReorgEnd.upConstraints_eq ((ShrEnvEnd.reorgEnd hbatch').trans
        hchecked.toReorgEnd)).symm ▸ hc)
    have hhw : Env.HiddenWfEnd Γ Alpha Ω :=
      hhw0.toEnd Alpha (hinv.anchorsContained_end hhw0.not_live hup0 Alpha hup_live)
    have hwfv := (hinv.wellFormed_killSet hgroup hup_live).bindingsWf _ hmemΩ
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
    have hE := BC.endableUnhctx_of_hiddenWfEnd_m462I (Δ := Δ) hD hhw hup0.2.2 _ hfree hwv hbc
    have hendr := Env.endableEntryPos_m459I hD hend
      ((Env.toBC_dropDeadHidden Ω').trans hto) (Env.curFrame_binders_m463B hfr hbd) h0 hE hwv h1
    exact Env.trigCovAt_of_rootEndable_m537 hwfs hhws hget hendr _
  · /- a relevant position: the pinning invariant -/
    have hR : ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω π.pos := ⟨hpΩ, x, v, h0, hv⟩
    by_cases hEC : Env.ECDrop_m451A Ω' (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) π
    · exact ReorgEnd.destCovG_m466B (Ω_r := Ω_r) hinv hgroup hchecked hif hnone hmetadata
        hstart π x root hget hR hEC
    · /- round m537A (R-COV P3–P4): the V1 clauses at the relevant roots, carried along the End
         run (`Env.endRunPlainR_m537`), leave no pinnable subject outside the entry cover at the
         run's exit (`Env.SynPlainR_m537.pinInvEC_m537`), nor after the metadata End and the
         closing drop (`ReorgEnd.pinStartEC_m537`): this branch is empty -/
      have hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω
          (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
        Env.endHardShrBorrows_shr (fun _ hα => BC.LftDead.dead rfl hα) Ω
      obtain ⟨-, g, hg₀, -, hNF0, hMB0, -⟩ := hPin ⟨π.pos, x, v, h0, hv⟩
      have hJf : Env.PinInvEC_m537 (ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω)
          (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) g
          (fun α₀ η => η = α₀ ∨ η ∈ Ω.chain α₀) Ω_f :=
        (Env.endRunPlainR_m537 (fun _ S h => h.append_m388A S) Env.subjNodeMb_m402A hinv
          hchecked hnone hNF0 hMB0).pinInvEC_m537 fun _ _ h => h
      have hJs := ReorgEnd.pinStartEC_m537 hmetadata hJf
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
      exact absurd (hJs.trig_m537
        (fun a ha hnp => hg₀ a (hhid a ha) fun hp =>
          hnp (Env.protKill_exit_m194I hbatch hchecked hmetadata (List.Perm.refl _) hp))
        (fun α₀ η h => h.imp_right fun hm => hcs α₀ hm) hs₀ hR) hEC

/-- **The UNRESTRICTED trigger cover at the post-phase walk's start** (round m620A; round m628A: the
    corollary of `ReorgEnd.walkStartGVisAll_m628A`). -/
theorem ReorgEnd.walkStartTrigAll_m620A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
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
    (hnone : Ω_f.noLifetimeFor (Γ.kill Alpha)) :
    Env.TrigCovAll_m620A D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
  fun π x root ℓ α₀ α τ_p_0 τ_p w hs =>
    .inr (ReorgEnd.walkStartGVisAll_m628A hinv hgroup hend hchecked hif hmetadata hto hstart hfr hbd
      hPin hnone π x root ℓ α₀ α τ_p_0 τ_p w hs)

/-- **The unrestricted trigger cover for view-pinnable subjects at the post-phase walk's start**
    (the view twin of `ReorgEnd.walkStartGVisAll_m628A` / `walkStartTrigAll_m620A`). -/
theorem ReorgEnd.walkStartTrigAllV_m625A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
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
    (hnone : Ω_f.noLifetimeFor (Γ.kill Alpha)) :
    Env.TrigCovAllV_m625A D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := by
  classical
  intro π x root ℓ α₀ a τ_p_0 τ_p w hs
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfΩ.declsWf
  have hwfs : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := by
    simpa [Env.consAnonList] using hstart.core.wellFormedAndLive
  have hhws : Env.HiddenWf (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := hstart.hiddenWf
  obtain ⟨hcur, hget, hrr, hpa, hpin, hah, hap⟩ := hs
  have hps : π.pos < Ω'.dropDeadHidden.curFrame.bindings.length := Nat.lt_of_not_le hcur
  have hpΩ : π.pos < Ω.curFrame.bindings.length := by
    rw [Env.curFrame_bindings_length_of_frames hfr]
    exact hps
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
  · have hhw0 : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
    have hup0 : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
    have hbatch' : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
      Env.endHardShrBorrows_shr (fun _ hα => BC.LftDead.dead rfl hα) Ω
    have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := fun c hc =>
      hif.upWf.2 c ((ReorgEnd.upConstraints_eq ((ShrEnvEnd.reorgEnd hbatch').trans
        hchecked.toReorgEnd)).symm ▸ hc)
    have hhw : Env.HiddenWfEnd Γ Alpha Ω :=
      hhw0.toEnd Alpha (hinv.anchorsContained_end hhw0.not_live hup0 Alpha hup_live)
    have hwfv := (hinv.wellFormed_killSet hgroup hup_live).bindingsWf _ hmemΩ
    have hfree : ∀ y ∈ Ω.hidden, y ∉ v.toBC.lifetimes := fun y hy hm => by
      have hin : y ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy, hm⟩
      rw [hhw.2.2.1 x v hmemΩ] at hin
      simp at hin
    have h' : v.Endable D Δ ((Env.hctx (Γ.kill Alpha) Ω).kill ∅) := by
      rw [BC.LftCtx.killSet_empty]; exact hv
    have hbc := Value.Endable.toBC hwfv h'
    rw [BC.LftCtx.killSet_empty] at hbc
    have hwv : v.toBC.WellFormed D Δ.toBC := (hwfv.weak hD).toBCWF
    have hE := BC.endableUnhctx_of_hiddenWfEnd_m462I (Δ := Δ) hD hhw hup0.2.2 _ hfree hwv hbc
    have hendr := Env.endableEntryPos_m459I hD hend
      ((Env.toBC_dropDeadHidden Ω').trans hto) (Env.curFrame_binders_m463B hfr hbd) h0 hE hwv h1
    exact Env.trigCovAt_of_rootEndable_m537 hwfs hhws hget hendr _
  · have hR : ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω π.pos := ⟨hpΩ, x, v, h0, hv⟩
    by_cases hEC : Env.ECDrop_m451A Ω' (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) π
    · exact ReorgEnd.destCovG_m466B (Ω_r := Ω_r) hinv hgroup hchecked hif hnone hmetadata
        hstart π x root hget hR hEC
    · have hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω
          (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
        Env.endHardShrBorrows_shr (fun _ hα => BC.LftDead.dead rfl hα) Ω
      obtain ⟨-, g, hg₀, -, hNF0, -, hMBV0⟩ := hPin ⟨π.pos, x, v, h0, hv⟩
      have hJf : Env.PinInvECV_m625A (ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω)
          (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) g
          (fun a η => η = a ∨ η ∈ Ω.chain a) Ω_f :=
        (Env.endRunPlainR_m537 (fun _ S h => h.append_m388A S) Env.subjNodeMbView_m625A hinv
          hchecked hnone hNF0 hMBV0).pinInvECV_m625A fun _ _ h => h
      have hJs := ReorgEnd.pinStartECV_m625A hmetadata hJf
      have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
        (ShrEnvEnd.reorgEnd hbatch).trans hchecked.toReorgEnd
      have hhid : ∀ y, y ∈ Ω'.dropDeadHidden.hidden → y ∈ Ω.hidden := fun y hy => by
        rw [Env.hidden_dropDeadHidden, hmetadata.hidden_eq] at hy
        exact (ReorgEnd.hidden_iff htr y).mp hy
      have hcs : Env.ChainSubTuD Ω Ω'.dropDeadHidden := fun y =>
        ((hbatch.chainSub_m360A y).trans ((hchecked.chainSub_m360A y).trans
          ((hmetadata.chainSub_tuD 0 y).trans (Env.chainSub_dropDeadHidden_tuD Ω' 0 y))))
      have hl : Ω'.dropDeadHidden.lookup π.pos = some root := by rw [Env.lookup, hget]; rfl
      refine absurd (hJs π hR ⟨ℓ, α₀, a, τ_p_0, τ_p, w, .base hl hrr,
        hg₀ a (hhid a hah) (fun hp =>
          hap (Env.protKill_exit_m194I hbatch hchecked hmetadata (List.Perm.refl _) hp)),
        (Value.PinAlong.foldedSpine _ hpa).var_bot_not_mem.1, fun P₁ e P₂ y hP hy hb => ?_⟩) hEC
      exact hpin P₁ e P₂ y hP ((EnvRead.root_iff_m380A hl).mp hy)
        (hb.mono fun η hη => hη.imp_right fun hm => hcs a hm)

/-- **ESTABLISHMENT of the walk's cover at the post-phase walk's start** (round m628A, P5c-H; m626I's
    `walkStartCovG`): the widened G_vis-only cover `Env.WalkCov_m437A` for ANY `E` (the class keeps
    `¬ E x`, which the start never reads) — G_vis of `ReorgEnd.walkStartGVisAll_m628A` at the
    subject's trigger-class facts. Replaces round m463B's `ReorgEnd.walkStartCov_m463B` (F_M at the
    relevant roots, `ReorgEnd.destCov_m463B`). -/
theorem ReorgEnd.walkStartCovG_m628A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_f Ω' : Env} {Ω_r : BC.Env} (E : String → Prop)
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
    (hnone : Ω_f.noLifetimeFor (Γ.kill Alpha)) :
    Env.WalkCov_m437A D Δ (Γ.endLifetimes Alpha) E Ω'.dropDeadHidden :=
  fun π x root ℓ α₀ α τ_p_0 τ_p w hs =>
    (ReorgEnd.walkStartGVisAll_m628A hinv hgroup hend hchecked hif hmetadata hto hstart hfr hbd
      hPin hnone π x root ℓ α₀ α τ_p_0 τ_p w
      ⟨hs.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.1⟩).1

/-- **The trigger cover at the post-phase walk's start** (round m466B; m463B's
    `ReorgEnd.walkStartCov_m463B` for the class `Env.TrigSubj_m466B`, the destination region by
    `ReorgEnd.destCovG_m466B`; round m620A: the IFR instance of `ReorgEnd.walkStartTrigAll_m620A`). -/
theorem ReorgEnd.walkStartTrig_m466B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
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
    (hnone : Ω_f.noLifetimeFor (Γ.kill Alpha)) :
    Env.TrigCov_m466B D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
  (ReorgEnd.walkStartTrigAll_m620A hinv hgroup hend hchecked hif hmetadata hto hstart hfr hbd hPin
    hnone).toTrigCov

end BorrowCheck.LLBCA

end
