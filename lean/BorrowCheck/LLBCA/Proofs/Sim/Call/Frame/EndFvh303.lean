module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndKS294
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkFvh303
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.EstBelow

/-!
# F‴ₕ at the start of the post-phase walk (round m309A, END-FVH-T / END-FVH-WIRE)

Rounds 2–3 of the plan of `reports/bc3-wI-m303.md` (design m303I, attacked in
`reports/bc3-wC-m305.md`, verdict ADOPT): `fks_view_hid` (`Env.FksViewHidUnprot_m112D`, F‴ₕ) at the
start of the post-phase walk of an End, from `sim_inv` at the End's entry, so that B8 carries it
along the walk (`Env.FksViewHidUnprot_m112D.postWalk_m303I`, round m307A) to the exit pass and the
row `Env.SimKitOpen.fksVA` is no longer read.

* **Phase 1** (the checked run `Ω →(ShrEnvEnd) Ω_b →(Checked) Ω_f` in `Ξ = kill(Γ, Α)^Ω`):
  `ReorgEnd.fksVH_runExit_m303I` — every F‴ₕ subject of `Ω_f` in `kill(Γ, Α)` lies in a
  forgettable context (`Env.killStep_or_typedContainer`, a state lemma, already at the VIEW:
  `Env.killStepView_of_state_m303I`) or below a typed container (`ReorgEnd.TckView_m303I`). The
  typed-container case: outside the current frame with `α₀` protected at the entry (protection
  lost in this End) by Route K at the outer protected class (`ReorgEnd.fksVH_exitOut_m303I`, no
  residue); otherwise by TC-K at `Ω_f` at the view (`ReorgEnd.tckV_m303I`, whose residual case is
  the second conjunct of the restated residue `ReorgEnd.tckResidual_open_TODO`,
  `Env.EstClausesV_m303I`): `ReorgEnd.tckView_exit_m309A`.
* **Phases 2–3** (the closing End and the closing drop): `Env.FksViewHidUnprot_m112D.endExit_m303I`
  (the F‴ₕ branches of `Env.KS3_m209C.endLifetimes` / `.dropDeadHidden`).
* Composed: `ReorgEnd.fksVH_walkStart_m303I`.
* **What the restatement adds** (m305C point 1, kernel-checked in m305C's scratch and ported here):
  `ReorgEnd.tckCls_hidden_unprot_m303I`, `ReorgEnd.tckView_shape_m305C`,
  `Env.EstClauses.view_of_dead_m303I`, `Env.EstClauses.view_trivial_m305C`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

section EndFvh309

/-! ### Phase 1: the end of the checked run -/

/-- **The view form from the state, up to typed containers** (round m303I, ported m309A; the view
    twin of `Env.FrozenKillStepsKeepBelow.of_state_at`'s first branch): a non-visible borrow whose
    initial lifetime is not frozen lies in a forgettable context, which gives its kill-step at its
    view, or below a typed container (`htc`). -/
theorem Env.killStepView_of_state_m303I {Δ : TyVarCtx} {K : BC.LftCtx} {E : Env} {ad : Bool}
    (hD : D.WellFormed) (hwfb : ∀ p ∈ E.bindings, p.2.WellFormed D Δ K ∅ ad)
    (hlive : ∀ η ∈ E.hidden, η ∈ K.live) (hanon : Env.AnonDroppable D Δ K E)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead E π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hnv : ¬ E.VisiblePath π)
    (hfr : α₀ ∉ K.frozen ∨ ∃ a, α = some a ∧ a ∉ K.frozen)
    (htc : E.BelowTypedContainer π ℓ α₀ α τ_p_0 τ_p w → HasType D Δ (K.killOpt α) ∅ w τ_p) :
    HasType D Δ (K.killOpt α) ∅ w τ_p := by
  rcases Env.killStep_or_typedContainer hD hwfb hlive hanon hr hnv hfr with hk |
    ⟨π_y, y, e, c, R, h₁, h₂, h₀, h₃, h₄, h₅, h₆⟩
  · exact hk
  · exact htc ⟨π_y, y, e, c, R, h₁, h₂, h₀, h₃, h₄, h₅, h₆⟩

/-- **The typed-container obligation of END-FVH at a state `u` of the checked run** (round m303I,
    ported m309A): a non-visible borrow of `u` below a typed container, `α₀` hidden at the entry
    and unprotected in `kill(Γ, Α)`, view `a ≠ α₀`, off the folds of `u` hiding its chain, has its
    kill-step at its view in the phase context. At `u = Ω_f`: `ReorgEnd.tckView_exit_m309A`. -/
def ReorgEnd.TckView_m303I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω u : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead u π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ u.VisiblePath π →
    u.BelowTypedContainer π ℓ α₀ (some a) τ_p_0 τ_p w →
    α₀ ∈ Ω.hidden → α₀ ∉ Env.prot (Γ.kill Alpha) Ω → a ≠ α₀ →
    ¬ u.InsideFoldedHidingChain π α₀ →
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some a)) ∅ w τ_p

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b Ω_f : Env}
  {Ω'_r : BC.Env}

/-- **The outer part, protection lost in this End, by Route K at the outer protected class**
    (round m303I, ported m309A with `hSl := Env.slotForms_m44` and the entry
    `ReorgEnd.ksClassAF_entry_m287A hinv`, so no hypothesis beyond the run; the F‴ₕ twin of
    `ReorgEnd.outerProtKillFormsH_exit_m294A`): an F‴ₕ subject of `Ω_f` in `kill(Γ, Α)` outside the
    current frame whose `α₀` was protected at the entry is a member of
    `ReorgEnd.KSClassAF_m107B Γ Ω` at `Ω_f` — `α₀ ∉ frz Γ Ω` because
    `frz Γ Ω ⊆ prot (Γ.kill Α) Ω` (`Env.frz_subset_protKill_m194I`), and its view is not frozen (a
    frozen view is live in the phase context, so below the hidden unprotected `α₀` it would be
    hidden, `Env.lftLe_unprot_m99B`, against `hidden_wf`). No residue. -/
theorem ReorgEnd.fksVH_exitOut_m303I
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω_f π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hnv : ¬ Ω_f.VisiblePath π)
    (hh : α₀ ∈ Ω_f.hidden.toFinset) (hnp : α₀ ∉ Env.prot (Γ.kill Alpha) Ω_f)
    (hex : ¬ Ω_f.InsideFoldedHidingChain π α₀) (hout : Ω_f.OutsideCurFrame π)
    (hP : α₀ ∈ Env.prot Γ Ω) :
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω_f).killOpt (some a)) ∅ w τ_p := by
  classical
  have hgroup : BC.NoOutliveFrozen Γ Alpha := hinvf.group
  have hSl : Env.SlotFormsM10 D Δ := Env.slotForms_m44
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x Ω_f →
      Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x := fun h₀ hx =>
    ReorgEnd.Checked.stateFactsM44 hinv hbatch h₀ hx hinvf
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.reorgEnd hbatch).trans hsteps.toReorgEnd
  have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := fun c hc =>
    hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq htr).symm ▸ hc)
  have hK : Env.ClassKillForms D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.KSClassAF_m107B Γ Ω)
      Ω_f :=
    ReorgEnd.startClassFormsRestS_run_m231B hinv hgroup hup_live hbatch hsteps hF
      (ReorgEnd.KSClassAF_m107B.back_m231B Γ Ω)
      (ReorgEnd.KSClassAF_m107B.keep_m231B hgroup)
      (ReorgEnd.ksClassAF_entry_m287A hinv hup_live) hSl
      (Env.ClassKillFormsMovingRest.af_m231B hSl.2.2)
  have hhid : ∀ x, x ∈ Ω_f.hidden ↔ x ∈ Ω.hidden := ReorgEnd.hidden_iff htr
  have hanc : ∀ p, p ∈ Ω_f.anchors ↔ p ∈ Ω.anchors := ReorgEnd.anchors_iff htr
  have hprot : Env.prot (Γ.kill Alpha) Ω_f = Env.prot (Γ.kill Alpha) Ω :=
    Env.prot_congr_perm rfl hanc
  have hlen : Ω_f.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    rw [hsteps.curFrameLen_m45, hbatch.curFrameLen_m45]
  have hhΩ : α₀ ∈ Ω.hidden := (hhid α₀).mp (List.mem_toFinset.mp hh)
  have hnotlive : ∀ x ∈ Ω_f.hidden, x ∉ (Γ.kill Alpha).live := fun x hx hl =>
    hhw.not_live x ((hhid x).mp hx) (Finset.filter_subset _ _ hl)
  -- the view is not frozen
  have hnf : a ∉ Γ.frozen := by
    intro hf
    have hle := hinvf.wellFormed.viewLe_m107B hr
    have hlive : BC.LftLive (Env.hctx (Γ.kill Alpha) Ω_f) a :=
      (Env.hctx_live_mem_iff _ _ a).2
        (.inl ((Γ.kill Alpha).frozenLive (by rw [hgroup.killSet_frozen]; exact hf)))
    have hnd : ¬ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω_f) (some a) := fun hd => by
      cases hd with
      | dead he hn =>
          obtain rfl := Option.some.inj he
          exact hn hlive
      | emptyDead he => cases he
    obtain ⟨a', ha', hm, -⟩ := Env.lftLe_unprot_m99B hnotlive hle rfl
      (List.mem_toFinset.mp hh) hnp hnd
    obtain rfl : a = a' := Option.some.inj ha'
    have hl : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ((hhid a).mp hm),
        Finset.mem_union_right _ hf⟩
    rw [hhw.2.1] at hl
    exact Finset.notMem_empty a hl
  have hfz : α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω := by
    intro hm
    rcases Finset.mem_union.mp hm with hf | hf
    · have hl : α₀ ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hhΩ, Finset.mem_union_right _ hf⟩
      rw [hhw.2.1] at hl
      exact Finset.notMem_empty α₀ hl
    · exact hnp (by rw [hprot]; exact Env.frz_subset_protKill_m194I hgroup hf)
  have hex' : ¬ (∃ η ∈ insert α₀ (Env.chain Ω α₀), Ω_f.InsideFoldedHiding π η) :=
    fun ⟨η, hη, hi⟩ => hex ((Env.ifhChain_iff_m231B Ω_f π α₀).mpr ⟨η, by
      rwa [← Env.chain_congr_perm (fun x => (hhid x).symm) (fun p => (hanc p).symm) α₀], hi⟩)
  have hle : BC.LftLe (Env.hctx (Γ.kill Alpha) Ω_f) (some a) (some α₀) :=
    hinvf.wellFormed.viewLe_m107B hr
  have hnfz_a : a ∉ Env.frz Γ Ω := by
    intro hfa
    have ha_prot : a ∈ Env.prot (Γ.kill Alpha) Ω_f := by
      rw [hprot]; exact Env.frz_subset_protKill_m194I hgroup hfa
    have hah : a ∈ Ω_f.hidden :=
      (hhid a).mpr (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω hfa))
    have hnd : ¬ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω_f) (some a) :=
      Env.hctx_not_dead_of_hidden hah
    have hhwK : Ω_f.hidden.toFinset ∩ (Γ.kill Alpha).lifetimes = ∅ :=
      Finset.eq_empty_of_forall_notMem fun z hz => by
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
        have hm : z ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ((hhid z).mp (List.mem_toFinset.mp h1)),
            killSet_lifetimes_subset Γ Alpha h2⟩
        rw [hhw.2.1] at hm
        exact Finset.notMem_empty z hm
    obtain ⟨-, z', hz', hpr'⟩ := Env.hctx_lftLe_inv hhwK hle hnd a rfl (.inr ha_prot)
    cases hz'
    rcases hpr' with hnh' | hp'
    · exact hnh' (List.mem_toFinset.mp hh)
    · exact hnp hp'
  have hview : (some a = none ∧ α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω) ∨
      (some a = some α₀ ∧ α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω) ∨
      (∃ a', some a = some a' ∧ a' ≠ α₀ ∧ a' ∉ Γ.frozen ∧ a' ∉ Env.frz Γ Ω ∧
        (a' ∈ Ω.hidden.toFinset → a' ∈ Env.prot Γ Ω ∨
          ¬ ∃ η ∈ insert a' (Env.chain Ω a'), Ω_f.InsideFoldedHiding π η)) := by
    by_cases ha : a = α₀
    · subst ha; exact .inr (.inl ⟨rfl, hfz⟩)
    · refine .inr (.inr ⟨a, rfl, ha, hnf, hnfz_a, fun hah => .inr fun ⟨η, hη, hi⟩ => ?_⟩)
      have hahf : a ∈ Ω_f.hidden := (hhid a).mpr (List.mem_toFinset.mp hah)
      have hnd : ¬ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω_f) (some a) :=
        Env.hctx_not_dead_of_hidden hahf
      obtain ⟨a', ha', -, -, hch⟩ :=
        Env.lftLe_unprot_chain hnotlive hle rfl (List.mem_toFinset.mp hh) hnp hnd
      obtain rfl : a = a' := Option.some.inj ha'
      have ha_chf : a ∈ Env.chain Ω_f α₀ := hch.resolve_left ha
      have ha_ch : a ∈ Env.chain Ω α₀ := by
        rwa [Env.chain_congr_perm hhid hanc α₀] at ha_chf
      have hη_ch : η ∈ insert α₀ (Env.chain Ω α₀) := by
        rcases Finset.mem_insert.mp hη with rfl | hη'
        · exact Finset.mem_insert_of_mem ha_ch
        · exact Finset.mem_insert_of_mem
            (Env.mem_chain.mpr ((Env.mem_chain.mp hη').trans (Env.mem_chain.mp ha_ch)))
      exact hex' ⟨η, hη_ch, hi⟩
  have hk := hK π ℓ α₀ (some a) τ_p_0 τ_p w hr (.inl hnv)
    ⟨by unfold Env.OutsideCurFrame at hout ⊢; rwa [hlen] at hout,
     List.mem_toFinset.mpr hhΩ, hP, hex', hview⟩
  rw [ReorgEnd.hctx_eq htr]
  exact hk

/-- **The typed-container obligation at the end of the checked run** (round m309A): every F‴ₕ
    subject of `Ω_f` below a typed container has its kill-step at its view. Outside the current
    frame with `α₀` protected at the entry: Route K (`ReorgEnd.fksVH_exitOut_m303I`, no residue).
    Otherwise TC-K at `Ω_f` at the view (`ReorgEnd.tckV_m303I` with the residual
    `ReorgEnd.tckResidual_of_trace`): the subject is in TC-K's class — first disjunct when `α₀` was
    protected at the entry (`α₀ ∈ prot Γ Ω \ prot (kill(Γ, Α)) Ω_f`), second when it was not
    (`α₀ ∈ Ω.hidden \ prot Γ Ω`, the exemption read on `Ω_f` with the chain of `Ω`, which is
    `Ω_f`'s) — and `α₀` is hidden at the phase start, so the second conjunct of
    `Env.EstClausesV_m303I` is the view form. Through the residue `ReorgEnd.tckResidual_open_TODO`
    (TRUE-argued conjunct, m305C) for the subjects reaching it. -/
theorem ReorgEnd.tckView_exit_m309A
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hG19 : ReorgEnd.G19RunIfHard_m384A D Δ Γ Alpha Ω) {S : Set Nat}
    (hsrc : Env.SourceAt D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden)) S Ω_b)
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) → pos ∈ S)
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω) :
    ReorgEnd.TckView_m303I D Δ Γ Alpha Ω Ω_f := by
  classical
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hbtc hhΩ hnpΩ hne hex
  have hgroup : BC.NoOutliveFrozen Γ Alpha := hinvf.group
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.reorgEnd hbatch).trans hsteps.toReorgEnd
  have hhid : ∀ x, x ∈ Ω_f.hidden ↔ x ∈ Ω.hidden := ReorgEnd.hidden_iff htr
  have hanc : ∀ p, p ∈ Ω_f.anchors ↔ p ∈ Ω.anchors := ReorgEnd.anchors_iff htr
  have hprot : Env.prot (Γ.kill Alpha) Ω_f = Env.prot (Γ.kill Alpha) Ω :=
    Env.prot_congr_perm rfl hanc
  have hhf : α₀ ∈ Ω_f.hidden.toFinset := List.mem_toFinset.mpr ((hhid α₀).mpr hhΩ)
  have hnpf : α₀ ∉ Env.prot (Γ.kill Alpha) Ω_f := by rwa [hprot]
  by_cases hop : Ω_f.OutsideCurFrame π ∧ α₀ ∈ Env.prot Γ Ω
  · have h := ReorgEnd.fksVH_exitOut_m303I hinv hbatch hsteps hinvf hr hnv hhf hnpf hex hop.1 hop.2
    rwa [ReorgEnd.hctx_eq htr] at h
  -- TC-K at `Ω_f`: the facts of the run's end
  have hΞf : Env.hctx (Γ.kill Alpha) Ω = Env.hctx (Γ.kill Alpha) Ω_f :=
    (ReorgEnd.hctx_eq htr).symm
  have hwfu : Env.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_f true := by
    rw [hΞf]
    exact hinvf.wellFormed.hctx_self' (Env.HiddenWfEnd.not_live_killSet hinvf.hiddenWf Alpha)
  have hcl : Env.hctx (Env.hctx (Γ.kill Alpha) Ω) Ω_f = Env.hctx (Γ.kill Alpha) Ω := by
    rw [hΞf]
    exact Env.hctx_idem _ _
  have hanon : Env.AnonDroppable D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_f := hΞf ▸ hinvf.anonDroppable
  have hadu : ∀ p ∈ Ω_f.bindings, p.2.AnchorsDead (Env.hctx (Γ.kill Alpha) Ω) := fun p hp =>
    hΞf ▸ hinvf.hiddenWf.2.2.2.1 p.1 p.2 hp
  have hup : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := fun c hc =>
    hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq htr).symm ▸ hc)
  have hKΞ : (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) = Env.hctx (Γ.kill Alpha) Ω :=
    Env.hctx_killSet_filter hhw.not_live hgroup hup hup_live
  have hsrcf : Env.SourceAt D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden)) S
      Ω_f := by
    intro pos x v hSp hm
    exact Env.SourceAt.checked hKΞ hsteps hsrc hSp hm
  -- the subject is in TC-K's class
  have hcase : (α₀ ∈ Ω_f.hidden.toFinset \
        (Ω_f.hidden.toFinset \ (Env.prot Γ Ω \ Env.prot (Γ.kill Alpha) Ω_f)) ∧
      (¬ Ω_f.InsideFoldedHidingChain π α₀)) ∨
    ((α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
        (Ω_f.OutsideCurFrame π ∧ α₀ ∉ (Γ.kill Alpha).frozen ∪ Ω.hidden.toFinset)) ∧
      (¬ (∃ η ∈ insert α₀ (Env.chain Ω α₀), Ω_f.InsideFoldedHiding π η) ∨
        (some a ≠ none ∧ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a) ∧
          BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀))) := by
    by_cases hP : α₀ ∈ Env.prot Γ Ω
    · refine .inl ⟨Finset.mem_sdiff.mpr ⟨hhf, fun hm => (Finset.mem_sdiff.mp hm).2
        (Finset.mem_sdiff.mpr ⟨hP, hnpf⟩)⟩, hex⟩
    · refine .inr ⟨.inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hhΩ, hP⟩),
        .inl fun ⟨η, hη, hi⟩ => hex ((Env.ifhChain_iff_m231B Ω_f π α₀).mpr ⟨η, ?_, hi⟩)⟩
      rwa [← Env.chain_congr_perm (fun x => (hhid x).symm) (fun p => (hanc p).symm) α₀]
  exact (ReorgEnd.tckV_m303I hinv hgroup hup_live hinvf
    (ReorgEnd.tckResidual_of_trace hinv hbatch hsteps hinvf Env.slotForms_m44 hG19 S hS hSE) Ω_f
    Ω.hidden _ hsteps .refl
    hwfu hcl hhid (fun _ => Iff.rfl) hanon hinvf.allValid hadu hsrcf π ℓ α₀ (some a) τ_p_0 τ_p w
    hr hnv hbtc hcase).2 hhΩ

/-- Proof-only: **Route K's class for outer disjunct 2 of `FksViewHidUnprot_m112D`** —
    outer, hidden unprotected view `a ≠ α₀`, off folds of `s` hiding `{a} ∪ chain_Ω(a)`. -/
def ReorgEnd.KSClassFU (Γ : BC.LftCtx) (Ω₀ : Env) :
    Env → Path → Lifetime → Option Lifetime → Prop :=
  fun s π α₀ α =>
    Ω₀.OutsideCurFrame π ∧
    ∃ a, α = some a ∧ a ∈ Ω₀.hidden.toFinset \ Env.prot Γ Ω₀ ∧ a ≠ α₀ ∧
      ¬ ∃ η ∈ insert a (Env.chain Ω₀ a), s.InsideFoldedHiding π η

private theorem ReorgEnd.KSClassFU.back (Γ : BC.LftCtx) (Ω₀ x y : Env) :
    Env.ClassBackM231 (ReorgEnd.KSClassFU Γ Ω₀) x y :=
  fun _ _ _ hg ⟨hout, a, ha, hs, hne, hex⟩ =>
    ⟨hout, a, ha, hs, hne, fun ⟨η, hη, hi⟩ => hex ⟨η, hη, hg η hi⟩⟩

private theorem ReorgEnd.KSClassFU.gbSliceN {Γs : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ s t : Env} {π_w : Path} {nv : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hhw : Ω₀.hidden.toFinset ∩ Γs.lifetimes = ∅)
    (hR : ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s)
    (hlen : t.curFrame.bindings.length = s.curFrame.bindings.length)
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s)
    (hr : Read nv S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hc : Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClassFU Γs Ω₀)
      (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)) t (π_w ++ S) α₀ α) :
    Env.GBSliceM44 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s t π_w nv S := by
  obtain ⟨⟨hout, a, rfl, hsd, -, -⟩, ht, -⟩ := hc
  obtain ⟨hah, hnp⟩ := Finset.mem_sdiff.mp hsd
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
  · exact hnp (Env.frz_subset_prot Γs Ω₀ h)

private theorem ReorgEnd.KSClassFU.transfer {Γs : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ s t : Env} {ρ_s ρ_t : Path}
    (hhw : Ω₀.hidden.toFinset ∩ Γs.lifetimes = ∅)
    (hR : ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s)
    (hOF : Env.OuterFramesFrozen (Env.hctx Γs Ω₀) s)
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s)
    (hpos : ρ_s.pos = ρ_t.pos)
    (hfold : ∀ η, s.InsideFoldedHiding ρ_s η → t.InsideFoldedHiding ρ_t η)
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hr : EnvRead s ρ_s (.mutBorrow ℓ β₀ β σ_0 σ w))
    (hC : Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClassFU Γs Ω₀)
      (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)) t ρ_t β₀ β)
    (hn : ¬ (((¬ s.VisiblePath ρ_s ∨ False) ∧
      Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClassFU Γs Ω₀)
        (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)) s ρ_s β₀ β) ∨
      Env.FoldSealAtM18 D s ρ_s)) :
    HasType D Δ ((Env.hctx (Γs.kill Alpha) Ω₀).killOpt β) ∅ w σ := by
  by_cases hfr : Env.FormedAtM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ρ_s
  · exact hs.formedKill_m21 hfr hr
  · exfalso
    obtain ⟨⟨hout, a, rfl, hsd, hne, hex⟩, -, -⟩ := hC
    obtain ⟨hah, hnp⟩ := Finset.mem_sdiff.mp hsd
    have hout₀ : Ω₀.OutsideCurFrame ρ_s := by
      unfold Env.OutsideCurFrame at hout ⊢
      rwa [hpos]
    have hcs : ReorgEnd.KSClassFU Γs Ω₀ s ρ_s β₀ (some a) :=
      ⟨hout₀, a, rfl, hsd, hne, fun ⟨η, hη, hi⟩ => hex ⟨η, hη, hfold η hi⟩⟩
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
      · exact hnp (Env.frz_subset_prot Γs Ω₀ h)
    exact hn (.inl ⟨.inl hnv, hcs, hs, hfr⟩)

private theorem ReorgEnd.KSClassFU.movingRest {Γs : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ : Env} (hG : Env.GiveBackFormsM44 D Δ) (hhw : Ω₀.hidden.toFinset ∩ Γs.lifetimes = ∅) :
    Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (fun _ => False)
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClassFU Γs Ω₀)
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
    exact absurd (.inr (ReorgEnd.KSClassFU.gbSliceN hhw hR.1.1
      (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc)) hnP
  · intro s t π_l α₀ α α' v v_f τ_f τs Α_l _ _ hR _ _ _ _ _ hw S_t ℓ' β₀ β σ_0 σ w' hnP hr _ hc _
    exact absurd (ReorgEnd.KSClassFU.gbSliceN hhw hR.1.1 hw.curFrame_bindings_length
      hR.2.2 hr hc) hnP
  · intro s t π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c _ _ hR _ hrb hrl _ _
      hwc hw S ℓ' β₀ β σ_0 σ w hrS hC hn
    refine ReorgEnd.KSClassFU.transfer (ρ_s := π_b ++ .deref :: S) (ρ_t := π_b ++ .cycle :: S)
      hhw hR.1.1 hR.1.2 hR.2.2 rfl ?_
      (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩)) hC hn
    exact EnvWrite.ifhMove_m231B (Q := [PathElem.cycle]) hrb rfl
      (fun _ _ _ _ _ _ _ _ h => by cases h) hw (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
      (EnvRead.loan_in_content_m6 hrb rfl hrl) hwc (fun e => by cases e with | _ => rfl)
      (fun _ _ _ _ _ _ _ _ h => by cases h) S
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l _ _ hR _ _ _ _
      _ _ hw₁ _ hw₂ S_t ℓ' β₀ β' σ_0 σ w' hnP hr _ hc _
    exact absurd (.inr (ReorgEnd.KSClassFU.gbSliceN hhw hR.1.1
      (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc)) hnP
  · intro s t π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c _ _ hR _ hrb hrl _
      _ hwc hw S ℓ' β₀ β' σ_0 σ w hrS hC hn
    refine ReorgEnd.KSClassFU.transfer (ρ_s := π_b ++ .deref :: S) (ρ_t := π_b ++ .cycle :: S)
      hhw hR.1.1 hR.1.2 hR.2.2 rfl ?_
      (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩)) hC hn
    exact EnvWrite.ifhMove_m231B (Q := [PathElem.cycle]) hrb rfl
      (fun _ _ _ _ _ _ _ _ h => by cases h) hw (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
      (EnvRead.loan_in_content_m6 hrb rfl hrl) hwc (fun e => by cases e with | _ => rfl)
      (fun _ _ _ _ _ _ _ _ h => by cases h) S
  · intro s Ω₁ t π_b π_l vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f Α_l hwf hΞ hR _ hrb
      hrl hdisj hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w' _ hr _ hc _
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Call.Env.hidden_two_writes_m218I hrb hw₁ ((hw₁.read_disjoint hdisj).mpr hrl) hw₂ (by
        cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq])
    exact Call.Env.GBSliceM44.cyclicMutBorrow_m218I hG hwf hΞ hrb hrl hdisj hw₁ hseq hw₂ hhid
      (ReorgEnd.KSClassFU.gbSliceN hhw hR.1.1
        (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc) hr
  · intro s Ω₁ t π_l π_b res_l res_b vis ℓ α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b
      τ_s_l τ_s_b v_c v_p Α_b nl _ hΞ hR _ hrl hrb hα₀ hdisj hseq _ hnlw heq hnlH hnlh hw₁ hw₂
      S_t ℓ' β₀' β' σ_0 σ w' _ hr _ hc _
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Call.Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
        cases res_b with
        | false | true => simp [Value.hidden, hseq.hidden_eq, hnlh])
    exact Call.Env.GBSliceM44.resBorrowActivate_m218I hG hΞ hrl hrb hα₀ hdisj hseq heq hnlw hnlH hw₁
      hw₂ hhid (ReorgEnd.KSClassFU.gbSliceN hhw hR.1.1
        (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc) hr
  · intro s t π_l nv _ _ hR _ _ hw oldL v_c hro hch S_t S ℓ' β₀ β σ_0 σ w hrS hQ hC hn
    obtain ⟨Q, Pi_b, old, nb, v'_c, rfl, hrp, hleaf, hollnf, hwi, hQ'⟩ := hQ
    refine ReorgEnd.KSClassFU.transfer (ρ_s := π_l ++ .loan :: S) (ρ_t := π_l ++ (Q ++ S))
      hhw hR.1.1 hR.1.2 hR.2.2 rfl ?_
      (hro.append (Read.cons_iff.mpr ⟨v_c, hch, hrS⟩)) hC hn
    exact EnvWrite.ifhMove_m231B hro hch
      (fun _ _ _ _ _ _ _ _ h => by subst h; simp [Value.childAt] at hch) hw hQ' hrp hwi
      hleaf hollnf S
  · intro s Ω₁ t π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p Α_b _ _ hR _ hrl hrb
      hdisj hseq hw₁ hw₂ S_t ℓ' β₀' β' σ_0 σ w' _ hr _ hc _
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Call.Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
        simp [Value.hidden, hseq.hidden_eq])
    exact Call.Env.GBSliceM44.cyclicResBorrow_m218I hG hrl hrb hdisj hseq hw₁ hw₂ hhid
      (ReorgEnd.KSClassFU.gbSliceN hhw hR.1.1
        (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc) hr
  · intro s t π_l vis ℓ Α_c β₀ β_l τ_f τs v_c v_p v_f Α_l _ _ hR _ _ _ _ hw S_t ℓ' β₀' β σ_0 σ w'
      hnP hr _ hc _
    exact absurd (ReorgEnd.KSClassFU.gbSliceN hhw hR.1.1 hw.curFrame_bindings_length
      hR.2.2 hr hc) hnP

private theorem ReorgEnd.ksClassFU_run
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) :
    Env.ClassKillForms D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.KSClassFU Γ Ω) Ω_f := by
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
  have hU : Env.FksViewHidUnprot_m112D D Δ Γ Ω := hinv.fksViewHidUnprot_nil_m114D
  have hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x Ω_f →
      Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x := fun h₀ hx =>
    ReorgEnd.Checked.stateFactsM44 hinv hbatch h₀ hx hinvf
  refine ReorgEnd.startClassFormsRestS_run_m231B hinv hgroup hup_live hbatch hsteps hF
    (ReorgEnd.KSClassFU.back Γ Ω)
    (fun _ _ _ _ _ _ _ ⟨_, _, hc, _⟩ => by cases hc)
    (fun π ℓ α₀ α τ0 τp w hr hnv ⟨_, a, ha, hsd, hne, hex⟩ => ?_)
    hSl (ReorgEnd.KSClassFU.movingRest hSl.2.2 hhw.2.1)
  subst ha
  obtain ⟨hah, hnp⟩ := Finset.mem_sdiff.mp hsd
  exact (hU π ℓ α₀ a τ0 τp w hr (hnv.resolve_right id) hne
    (.inr ⟨hah, hnp, fun hc => hex ((Env.ifhChain_iff_m231B Ω π a).mp hc)⟩)).mono
    (hle.kill (some a))

/-- The typed-container obligation of END-FVH disjunct 2 (`a` hidden and unprotected in
    `kill(Γ, Α)`, off folds hiding `{a} ∪ chain(a)`, no assumption on `α₀`). -/
def ReorgEnd.TckViewA_m303I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω u : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead u π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ u.VisiblePath π →
    u.BelowTypedContainer π ℓ α₀ (some a) τ_p_0 τ_p w →
    a ∈ Ω.hidden → a ∉ Env.prot (Γ.kill Alpha) Ω → a ≠ α₀ →
    ¬ u.InsideFoldedHidingChain π a →
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some a)) ∅ w τ_p

/-- Disjunct 2 of END-FVH below typed containers at `Ω_f`:
    outer frame via `KSClassPH` (`a ∈ prot Γ Ω`) or `KSClassFU` (`a ∉ prot Γ Ω`);
    current frame anonymous via `killForm_anon_m369I`; named in `S` via scoped evidence
    (`killStep_of_rootEvidenceScoped_m371A` + `witness_exempt_m369I` at `α₀ := a`);
    named outside `S` via `(hG19 ...).2`. -/
theorem ReorgEnd.tckViewA_exit_m309A
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hG19 : ReorgEnd.G19RunIfHard_m384A D Δ Γ Alpha Ω) {S : Set Nat}
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) → pos ∈ S)
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω) :
    ReorgEnd.TckViewA_m303I D Δ Γ Alpha Ω Ω_f := by
  classical
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv _ haΩ hanpΩ hne haex
  have hgroup : BC.NoOutliveFrozen Γ Alpha := hinvf.group
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hup : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.reorgEnd hbatch).trans hsteps.toReorgEnd
  have hhid : ∀ x, x ∈ Ω_f.hidden ↔ x ∈ Ω.hidden := ReorgEnd.hidden_iff htr
  have hanc : ∀ p, p ∈ Ω_f.anchors ↔ p ∈ Ω.anchors := ReorgEnd.anchors_iff htr
  have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := fun c hc =>
    hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq htr).symm ▸ hc)
  have hlen : Ω_f.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    rw [hsteps.curFrameLen_m45, hbatch.curFrameLen_m45]
  by_cases hout : Ω_f.OutsideCurFrame π
  · have houtΩ : Ω.OutsideCurFrame π := by
      unfold Env.OutsideCurFrame at hout ⊢; rwa [hlen] at hout
    by_cases hap : a ∈ Env.prot Γ Ω
    · have hnfz : a ∉ Env.frz Γ Ω := fun hf =>
        hanpΩ (Env.frz_subset_protKill_m194I hgroup hf)
      exact ReorgEnd.ksClassPH_run hinv hbatch hsteps hinvf π ℓ α₀ (some a) τ_p_0 τ_p w hr
        (.inl hnv) ⟨houtΩ, a, rfl, List.mem_toFinset.mpr haΩ, hap, hnfz, hne⟩
    · refine ReorgEnd.ksClassFU_run hinv hbatch hsteps hinvf π ℓ α₀ (some a) τ_p_0 τ_p w hr
        (.inl hnv) ⟨houtΩ, a, rfl, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr haΩ, hap⟩, hne,
          fun ⟨η, hη, hi⟩ => haex ((Env.ifhChain_iff_m231B Ω_f π a).mpr ⟨η, ?_, hi⟩)⟩
      rwa [← Env.chain_congr_perm (fun x => (hhid x).symm) (fun p => (hanc p).symm) a]
  · have hlt : π.pos < Ω_f.curFrame.bindings.length := Nat.lt_of_not_le hout
    have hΞf : Env.hctx (Γ.kill Alpha) Ω = Env.hctx (Γ.kill Alpha) Ω_f :=
      (ReorgEnd.hctx_eq htr).symm
    have hwfu : Env.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_f true := by
      rw [hΞf]
      exact hinvf.wellFormed.hctx_self' (Env.HiddenWfEnd.not_live_killSet hinvf.hiddenWf Alpha)
    have hcl : Env.hctx (Env.hctx (Γ.kill Alpha) Ω) Ω_f = Env.hctx (Γ.kill Alpha) Ω := by
      rw [hΞf]; exact Env.hctx_idem _ _
    have hanon : Env.AnonDroppable D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_f :=
      hΞf ▸ hinvf.anonDroppable
    have hadu : ∀ p ∈ Ω_f.bindings, p.2.AnchorsDead (Env.hctx (Γ.kill Alpha) Ω) := fun p hp =>
      hΞf ▸ hinvf.hiddenWf.2.2.2.1 p.1 p.2 hp
    obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
    cases b with
    | anon =>
        have h := Env.killForm_anon_m369I hwfu (by rw [hcl]; exact hanon) hb hrd
        rwa [hcl] at h
    | named x =>
        by_cases hS' : π.pos ∈ S
        · have hKΞ : (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) =
              Env.hctx (Γ.kill Alpha) Ω :=
            Env.hctx_killSet_filter hhw.not_live hgroup hup hup_live
          have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
            Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
              (fun z hz hl => hhw.not_live z hz (Finset.mem_filter.mp hl).1)
              (fun c hc _ => hup_live c hc)
          have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
              BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
            intro ρ ℓ α₀ τ₀ α τ hr'
            obtain ⟨Α, hv⟩ := hwfΩ.toWellFormed.readValue_hctx hr'
            exact hle.lftLe hv.1
          have hsrcf : Env.SourceAt D Δ (Env.hctx Γ Ω) Γ (Alpha.filter (· ∉ Ω.hidden)) S Ω_f :=
            Env.SourceAt.checked hKΞ hsteps
              (Env.SourceAt.shrEnvEnd_m371A hKΞ hsb hbatch
                (hinv.sourceAtScoped_m371A hgroup hup_live hSE)
                hwfΩ.toWellFormed.variantsWf)
          have hgetC : Ω_f.curFrame.bindings[π.pos]? = some (.named x, root) := by
            rw [Env.curFrame_bindings_getElem? hlt]; exact hb
          have ha_nfr : a ∉ (Env.hctx (Γ.kill Alpha) Ω).frozen := by
            intro hfz
            rcases Env.hctx_frozen_sub_prot hfz with h | h
            · exact hhw.not_live a haΩ (Finset.filter_subset _ _ ((Γ.kill Alpha).frozenLive h))
            · exact hanpΩ h
          rcases Env.killStep_of_rootEvidenceScoped_m371A hKΞ hwfu hcl hadu hb (hsrcf hS' hgetC)
              hrd (.inr ⟨a, rfl, ha_nfr⟩) with hk | ⟨b', hnd, hge, hsc⟩
          · exact hk
          · exfalso
            have hhwK : Ω.hidden.toFinset ∩ (Γ.kill Alpha).lifetimes = ∅ :=
              Finset.eq_empty_of_forall_notMem fun z hz => by
                obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
                have hm : z ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
                  Finset.mem_inter.mpr ⟨h1, killSet_lifetimes_subset Γ Alpha h2⟩
                rw [hhw.2.1] at hm
                exact Finset.notMem_empty z hm
            have hexw := ReorgEnd.witness_exempt_m369I hhwK hhid (BC.LftLe.reflOld rfl) hnd hge
              (fun z hz hzu => (hsc z hz).resolve_left fun hl => hhw.not_live z ((hhid z).mp hzu) hl)
              haΩ hanpΩ
            obtain ⟨η, hη, hi⟩ := hexw
            refine haex ((Env.ifhChain_iff_m231B Ω_f π a).mpr ⟨η, ?_, hi⟩)
            rwa [← Env.chain_congr_perm (fun z => (hhid z).symm) (fun p => (hanc p).symm) a]
        · have hsh := Env.ShapeBack.of_reorgEnd htr
          obtain ⟨r₀, hb₀⟩ := hsh.1 _ (.named x) root hb
          have hlt₀ : π.pos < Ω.curFrame.bindings.length := by omega
          have hcur₀ : Ω.curFrame.bindings[π.pos]? = some (.named x, r₀) := by
            rw [Env.curFrame_bindings_getElem? hlt₀]; exact hb₀
          have hne_r₀ : ¬ r₀.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) :=
            fun he => hS' (hS hcur₀ he)
          exact (hG19 ⟨π.pos, x, r₀, hcur₀, hne_r₀⟩).2 hinv hbatch hsteps hinvf hr hnv hlt
            haΩ hanpΩ hne haex ⟨x, r₀, hcur₀, hne_r₀⟩

/-- **END-FVH phase 1: F‴ₕ in `kill(Γ, Α)` at the end of the checked run** (round m303I, ported
    m309A; every frame, every subject: unprotected at the entry, or protection lost in this End),
    from the state of `Ω_f` (`Env.killStepView_of_state_m303I`) and the typed-container
    obligations `htcV` (`ReorgEnd.tckView_exit_m309A`) and `htcVA`
    (`ReorgEnd.tckViewA_exit_m309A`). -/
theorem ReorgEnd.fksVH_runExit_m303I
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (htcV : ReorgEnd.TckView_m303I D Δ Γ Alpha Ω Ω_f)
    (htcVA : ReorgEnd.TckViewA_m303I D Δ Γ Alpha Ω Ω_f) :
    Env.FksViewHidUnprot_m112D D Δ (Γ.kill Alpha) Ω_f := by
  classical
  have hD : D.WellFormed := hinvf.wellFormed.declsWf
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.reorgEnd hbatch).trans hsteps.toReorgEnd
  have hΞf : Env.hctx (Γ.kill Alpha) Ω_f = Env.hctx (Γ.kill Alpha) Ω :=
    id (ReorgEnd.hctx_eq htr)
  have hhid : ∀ x, x ∈ Ω_f.hidden ↔ x ∈ Ω.hidden := ReorgEnd.hidden_iff htr
  have hprot : Env.prot (Γ.kill Alpha) Ω_f = Env.prot (Γ.kill Alpha) Ω :=
    Env.prot_congr_perm rfl (ReorgEnd.anchors_iff htr)
  have hwfb : ∀ p ∈ Ω_f.bindings, p.2.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ true :=
    fun p hp => hΞf ▸ hinvf.wellFormed.bindingsWf p hp
  have hlive : ∀ η ∈ Ω_f.hidden, η ∈ (Env.hctx (Γ.kill Alpha) Ω).live := fun η hη =>
    (Env.hctx_live_mem_iff _ _ η).2 (.inr ((hhid η).mp hη))
  have hanon : Env.AnonDroppable D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_f := hΞf ▸ hinvf.anonDroppable
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hne hnp
  rw [hΞf]
  rcases hnp with ⟨hh, hnp, hex⟩ | ⟨hh, hnp, hex⟩
  · have hhΩ : α₀ ∈ Ω.hidden := (hhid α₀).mp (List.mem_toFinset.mp hh)
    have hnpΩ : α₀ ∉ Env.prot (Γ.kill Alpha) Ω := by rwa [hprot] at hnp
    have hfr : α₀ ∉ (Env.hctx (Γ.kill Alpha) Ω).frozen := by
      intro hf
      rcases Env.hctx_frozen_sub_prot hf with h | h
      · exact hhw.not_live α₀ hhΩ ((Finset.filter_subset _ _) ((Γ.kill Alpha).frozenLive h))
      · exact hnpΩ h
    exact Env.killStepView_of_state_m303I hD hwfb hlive hanon hr hnv (.inl hfr)
      fun hb => htcV π ℓ α₀ a τ_p_0 τ_p w hr hnv hb hhΩ hnpΩ hne hex
  · have hhΩ : a ∈ Ω.hidden := (hhid a).mp (List.mem_toFinset.mp hh)
    have hnpΩ : a ∉ Env.prot (Γ.kill Alpha) Ω := by rwa [hprot] at hnp
    have hfr : a ∉ (Env.hctx (Γ.kill Alpha) Ω).frozen := by
      intro hf
      rcases Env.hctx_frozen_sub_prot hf with h | h
      · exact hhw.not_live a hhΩ ((Finset.filter_subset _ _) ((Γ.kill Alpha).frozenLive h))
      · exact hnpΩ h
    exact Env.killStepView_of_state_m303I hD hwfb hlive hanon hr hnv (.inr ⟨a, rfl, hfr⟩)
      fun hb => htcVA π ℓ α₀ a τ_p_0 τ_p w hr hnv hb hhΩ hnpΩ hne hex

/-! ### Phases 2–3: the closing End and the closing drop -/

/-- **F‴ₕ across the closing End and the closing drop** (round m309A; the F‴ₕ branches of
    `Env.KS3_m209C.endLifetimes` and `Env.KS3_m209C.dropDeadHidden`, alone). No row, no residue. -/
theorem Env.FksViewHidUnprot_m112D.endExit_m303I {Ω' : Env}
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hF : Env.FksViewHidUnprot_m112D D Δ (Γ.kill Alpha) Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω') :
    Env.FksViewHidUnprot_m112D D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := by
  /- phase 2: the closing End -/
  have hF' : Env.FksViewHidUnprot_m112D D Δ (Γ.endLifetimes Alpha) Ω' := by
    have hhid : Ω'.hidden = Ω_f.hidden := Env.EndLifetimes.hidden_eq hend
    have hPge : Env.prot (Γ.kill Alpha) Ω_f ⊆ Env.prot (Γ.kill Alpha) Ω' := hend.prot_subset
    have hnv : ∀ π, ¬ Ω'.VisiblePath π → ¬ Ω_f.VisiblePath π := fun π h h' =>
      h ((hend.visiblePath_iff π).mpr h')
    have hfold : ∀ π x, ¬ Ω'.InsideFoldedHidingChain π x →
        ¬ Ω_f.InsideFoldedHidingChain π x := by
      intro π x h hc
      refine h ?_
      obtain ⟨η, hη, hi⟩ := hc.exists_hiding
      exact (hend.insideFoldedHiding hi).toChain (hη.imp id (hend.chain_subset_m209C x η))
    intro π ℓ α₀ a τ0 τp w' hr h1 hne hnp
    obtain ⟨σ0, σp, w, hsrc, key⟩ := hinvf.killForm_endLifetimes_m209C hend hr
    exact key a (hF π ℓ α₀ a σ0 σp w hsrc (hnv π h1) hne
      (hnp.imp
        (fun ⟨h2, h3, h5⟩ => ⟨by rwa [hhid] at h2, fun hc => h3 (hPge hc), hfold π α₀ h5⟩)
        (fun ⟨h2, h3, h5⟩ => ⟨by rwa [hhid] at h2, fun hc => h3 (hPge hc), hfold π a h5⟩)))
  /- phase 3: the closing drop of the hidden dead shared loans -/
  have hanc : ∀ q, q ∈ Ω'.dropDeadHidden.anchors ↔ q ∈ Ω'.anchors := by
    intro q
    simp only [Env.anchors, Env.folds_dropDeadHidden]
  have hP : ∀ G : BC.LftCtx, Env.prot G Ω'.dropDeadHidden = Env.prot G Ω' := fun G =>
    Env.prot_congr_perm rfl hanc
  rintro ⟨p, Q⟩ ℓ α₀ a τ0 τp c hr h1 hne hnp
  obtain ⟨Q', c', hr', hcc, hnv, -, hfold⟩ := Env.read_mutBorrow_dropDeadHidden_m209C hr
  simp only [Env.hidden_dropDeadHidden, hP] at hnp
  simp only [Env.hctx_dropDeadHidden]
  have hk := hF' ⟨p, Q'⟩ ℓ α₀ a τ0 τp c' hr' (hnv h1) hne
    (hnp.imp
      (fun ⟨h2, h3, h5⟩ => ⟨h2, h3, hfold α₀ h5⟩)
      (fun ⟨h2, h3, h5⟩ => ⟨h2, h3, hfold a h5⟩))
  unfold HasType at hk ⊢
  rwa [hcc]

/-- **F‴ₕ at the start of the post-phase walk, from `sim_inv` at the End's entry** (round m309A,
    END-FVH-WIRE): phase 1 (`ReorgEnd.fksVH_runExit_m303I` with `ReorgEnd.tckView_exit_m309A` and
    `ReorgEnd.tckViewA_exit_m309A`), phases 2–3 (`Env.FksViewHidUnprot_m112D.endExit_m303I`). -/
theorem ReorgEnd.fksVH_walkStart_m303I {Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hG19 : ReorgEnd.G19RunIfHard_m384A D Δ Γ Alpha Ω)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω') {S : Set Nat}
    (hsrc : Env.SourceAt D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden)) S Ω_b)
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) → pos ∈ S)
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω) :
    Env.FksViewHidUnprot_m112D D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
  Env.FksViewHidUnprot_m112D.endExit_m303I hinvf
    (ReorgEnd.fksVH_runExit_m303I hinv hbatch hsteps hinvf
      (ReorgEnd.tckView_exit_m309A hinv hbatch hsteps hinvf hG19 hsrc hS hSE)
      (ReorgEnd.tckViewA_exit_m309A hinv hbatch hsteps hinvf hG19 hS hSE)) hend

/-! ### What the restatement of the residue adds (m303I cp. 4, m305C point 1) -/

/-- The class `hcls` of the residue `ReorgEnd.tckResidual_open_TODO` (and of
    `ReorgEnd.TckResidual`), verbatim (round m305C, ported m309A). -/
def ReorgEnd.TckCls_m305C (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω u : Env)
    (X : List Lifetime) (π : Path) (α₀ : Lifetime) (α : Option Lifetime) : Prop :=
  (α₀ ∈ u.hidden.toFinset \
        (u.hidden.toFinset \ (Env.prot Γ Ω \ Env.prot (Γ.kill Alpha) u)) ∧
      (¬ u.InsideFoldedHidingChain π α₀)) ∨
    ((α₀ ∈ X.toFinset \ Env.prot Γ Ω ∨
        (u.OutsideCurFrame π ∧ α₀ ∉ (Γ.kill Alpha).frozen ∪ X.toFinset)) ∧
      (¬ (∃ η ∈ insert α₀ (Env.chain Ω α₀), u.InsideFoldedHiding π η) ∨
        (α ≠ none ∧ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α ∧
          BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀)))

/-- **Every hidden subject of the residue is unprotected in `kill(Γ, Α)`** (round m303I, ported
    m309A): so the gate `α₀ ∈ Ω.hidden` of the view conjunct is the F‴ₕ gate there — the leaving
    disjunct by definition, the unprotected one because `kill(Γ, Α)` has fewer live lifetimes, the
    outer one is not hidden. -/
theorem ReorgEnd.tckCls_hidden_unprot_m303I {Ω u : Env} {X : List Lifetime}
    (htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u)
    (hX : ∀ a, a ∈ X ↔ a ∈ Ω.hidden) {π : Path} {α₀ : Lifetime} {α : Option Lifetime}
    (hcls : ReorgEnd.TckCls_m305C Γ Alpha Ω u X π α₀ α)
    (hh : α₀ ∈ Ω.hidden) : α₀ ∉ Env.prot (Γ.kill Alpha) Ω := by
  classical
  have hprotu : Env.prot (Γ.kill Alpha) u = Env.prot (Γ.kill Alpha) Ω :=
    Env.prot_congr_perm rfl (ReorgEnd.anchors_iff htr)
  rcases hcls with ⟨hc, -⟩ | ⟨hc | ⟨-, hc⟩, -⟩
  · obtain ⟨hh', hn⟩ := Finset.mem_sdiff.mp hc
    intro hp
    refine hn (Finset.mem_sdiff.mpr ⟨hh', fun h' => (Finset.mem_sdiff.mp h').2 ?_⟩)
    rw [hprotu]
    exact hp
  · exact fun hp => (Finset.mem_sdiff.mp hc).2 (Env.prot_mono Ω (Finset.filter_subset _ _) hp)
  · exact fun _ => hc (Finset.mem_union_right _ (List.mem_toFinset.mpr ((hX α₀).mpr hh)))

/-- The anchor-chain steps of the phase start are steps of every run state (anchors and hidden
    lifetimes kept along the run; round m305C, ported m309A). -/
theorem ReorgEnd.chainSteps_back_m305C {Ξ : BC.LftCtx} {Ω u : Env}
    (htr : ReorgEnd D Δ Ξ Ω u) {x y : Lifetime}
    (h : Relation.TransGen (Env.ChainStep Ω) x y) : Relation.TransGen (Env.ChainStep u) x y := by
  induction h with
  | single hs =>
      exact .single ⟨(ReorgEnd.anchors_iff htr _).mpr hs.1, (ReorgEnd.hidden_iff htr _).mpr hs.2⟩
  | tail _ hs ih =>
      exact ih.tail ⟨(ReorgEnd.anchors_iff htr _).mpr hs.1, (ReorgEnd.hidden_iff htr _).mpr hs.2⟩

/-- **Where a live view of a hidden subject of the residue lies** (round m305C point 2, ported
    m309A): at a well-formed state `u` of the checked End run (`Ξ = kill(Γ, Α)^Ω`, `hctx Ξ u = Ξ`), a
    mutable borrow of the residue's class with a HIDDEN initial lifetime and a LIVE view `a` has:
    `a` hidden, unprotected in `kill(Γ, Α)`, NOT frozen in `Ξ` (nor in `Γ`), and `a = α₀` or
    `a ∈ chain_Ω(α₀)`; and the subject lies outside every fold of `u` hiding `α₀` or a lifetime
    of `chain_Ω(α₀)`. In particular no frozen view (VF2's false form is not in the class). -/
theorem ReorgEnd.tckView_shape_m305C {Ω u : Env} {X : List Lifetime}
    (hhw : Env.HiddenWf Γ Ω)
    (htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u)
    (hwfu : Env.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) u true)
    (hcl : Env.hctx (Env.hctx (Γ.kill Alpha) Ω) u = Env.hctx (Γ.kill Alpha) Ω)
    (hX : ∀ a, a ∈ X ↔ a ∈ Ω.hidden) {π : Path} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead u π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hcls : ReorgEnd.TckCls_m305C Γ Alpha Ω u X π α₀ (some a))
    (hh : α₀ ∈ Ω.hidden)
    (hlive : ¬ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a)) :
    a ∈ Ω.hidden ∧ a ∉ Env.prot (Γ.kill Alpha) Ω ∧
      a ∉ (Env.hctx (Γ.kill Alpha) Ω).frozen ∧ a ∉ Γ.frozen ∧
      (a = α₀ ∨ a ∈ Env.chain Ω α₀) ∧
      ¬ (∃ η ∈ insert α₀ (Env.chain Ω α₀), u.InsideFoldedHiding π η) := by
  classical
  set K := Γ.kill Alpha
  have hle : BC.LftLe (Env.hctx K Ω) (some a) (some α₀) := by
    have h := hwfu.viewLe_m107B hr
    rw [hcl] at h
    exact h
  have hnp : α₀ ∉ Env.prot K Ω := ReorgEnd.tckCls_hidden_unprot_m303I htr hX hcls hh
  have hnlK : ∀ x ∈ Ω.hidden, x ∉ K.live := hhw.not_live_killSet Alpha
  obtain ⟨a', ha', hm, hmp⟩ := Env.lftLe_unprot_m99B hnlK hle rfl hh hnp hlive
  obtain rfl : a = a' := Option.some.inj ha'
  have hhwK : Ω.hidden.toFinset ∩ K.lifetimes = ∅ :=
    Finset.eq_empty_of_forall_notMem fun z hz => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
      have hm' : z ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
        Finset.mem_inter.mpr ⟨h1, killSet_lifetimes_subset Γ Alpha h2⟩
      rw [hhw.2.1] at hm'
      exact Finset.notMem_empty z hm'
  refine ⟨hm, hmp, fun hf => ?_, fun hf => hhw.not_live a hm (Γ.frozenLive hf),
    Env.hctx_lftLe_hidden_chain hhwK hle hm hh hnp, ?_⟩
  · rw [Env.hctx_frozen] at hf
    rcases Finset.mem_union.mp hf with hf | hf
    · exact hnlK a hm (K.frozenLive hf)
    · exact hmp (Env.frz_subset_prot K Ω hf)
  · -- the exemption: the first disjunct reads it on `u`'s chain, which contains `Ω`'s
    rintro ⟨η, hη, π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hproj, hrd, hmem⟩
    rcases hcls with ⟨-, hnc⟩ | ⟨-, hnc | ⟨-, hd, -⟩⟩
    · apply hnc
      refine ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hproj, hrd, ?_⟩
      rcases Finset.mem_insert.mp hη with rfl | hc
      · exact .inl hmem
      · refine .inr ⟨η, hmem, ?_⟩
        obtain ⟨hηh, hηc⟩ := Finset.mem_filter.mp hc
        refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
          ((ReorgEnd.hidden_iff htr η).mpr (List.mem_toFinset.mp hηh)), ?_⟩
        exact ReorgEnd.chainSteps_back_m305C htr hηc
    · exact hnc ⟨η, hη, π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hproj, hrd, hmem⟩
    · exact hlive hd

/-- **The view conjunct at a dead view** (round m303I, ported m309A): at the view `∅` or a dead
    view (with `α₀` live, which a hidden `α₀` is in the phase context), it is `Env.EstClauses`'
    live form. -/
theorem Env.EstClauses.view_of_dead_m303I {Ξ : BC.LftCtx} {u : Env} {π : Path}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Ty} {w : Value}
    (h : Env.EstClauses D Δ Ξ u π α₀ α τ_p w) (hd : BC.LftDead Ξ α) (hl : BC.LftLive Ξ α₀) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  rw [BC.LftCtx.kill_eq_of_dead hd]
  cases α with
  | none => exact h.1 (.inl rfl)
  | some a => exact h.1 (.inr ⟨hd, hl⟩)

/-- **What the view conjunct adds** (round m305C point 1, ported m309A; with
    `ReorgEnd.tckView_shape_m305C`): at a view `∅`, a dead view, or the view `α₀` itself, the
    conjunct is a clause of `Env.EstClauses`. So the restated residue asks beyond `EstClauses`
    only the kill-step at a strict anchor-chain view `a ∈ chain_Ω(α₀) \ {α₀}` that is live,
    hidden, unprotected in `kill(Γ, Α)` and not frozen, of a subject outside every fold hiding
    `{α₀} ∪ chain_Ω(α₀)`. -/
theorem Env.EstClauses.view_trivial_m305C {Ξ : BC.LftCtx} {u : Env} {π : Path}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Ty} {w : Value}
    (h : Env.EstClauses D Δ Ξ u π α₀ α τ_p w) (hl : BC.LftLive Ξ α₀)
    (hc : BC.LftDead Ξ α ∨ α = some α₀) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  rcases hc with hd | rfl
  · exact h.view_of_dead_m303I hd hl
  · exact h.2 (by simp)

end EndFvh309

end BorrowCheck.LLBCA

end
