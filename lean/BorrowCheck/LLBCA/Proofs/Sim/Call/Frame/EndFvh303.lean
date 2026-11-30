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
    (hfr : α₀ ∉ K.frozen)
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
  have hK : Env.ClassKillForms D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.KSClassAF_m107B Γ Ω)
      Ω_f :=
    ReorgEnd.startClassFormsRestS_run_m231B hinv hgroup hbatch hsteps hF
      (ReorgEnd.KSClassAF_m107B.back_m231B Γ Ω)
      (fun x y ρ a α hd g h => ⟨ReorgEnd.KSClassA.back_m231B Γ Ω x y ρ a none g h.1, by
        cases α with
        | none => exact .inl rfl
        | some a => exact .inr (.inr ⟨a, rfl, ReorgEnd.dead_not_frozen_m107B hgroup hd⟩)⟩)
      (ReorgEnd.ksClassAF_entry_m287A hinv) hSl (Env.ClassKillFormsMovingRest.af_m231B hSl.2.2)
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.reorgEnd hbatch).trans hsteps.toReorgEnd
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
  have hk := hK π ℓ α₀ (some a) τ_p_0 τ_p w hr (.inl hnv)
    ⟨⟨by unfold Env.OutsideCurFrame at hout ⊢; rwa [hlen] at hout,
      List.mem_toFinset.mpr hhΩ, hP, hfz, fun ⟨η, hη, hi⟩ => hex
        ((Env.ifhChain_iff_m231B Ω_f π α₀).mpr ⟨η, by
          rwa [← Env.chain_congr_perm (fun x => (hhid x).symm) (fun p => (hanc p).symm) α₀],
          hi⟩)⟩,
      .inr (.inr ⟨a, rfl, hnf⟩)⟩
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
  have hKΞ : (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) = Env.hctx (Γ.kill Alpha) Ω :=
    Env.hctx_killSet_filter hhw.not_live hgroup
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
  exact (ReorgEnd.tckV_m303I hinv hgroup hinvf
    (ReorgEnd.tckResidual_of_trace hinv hbatch hsteps hinvf Env.slotForms_m44 hG19 S hS hSE) Ω_f
    Ω.hidden _ hsteps .refl
    hwfu hcl hhid (fun _ => Iff.rfl) hanon hinvf.allValid hadu hsrcf π ℓ α₀ (some a) τ_p_0 τ_p w
    hr hnv hbtc hcase).2 hhΩ

/-- **END-FVH phase 1: F‴ₕ in `kill(Γ, Α)` at the end of the checked run** (round m303I, ported
    m309A; every frame, every subject: unprotected at the entry, or protection lost in this End),
    from the state of `Ω_f` (`Env.killStepView_of_state_m303I`) and the typed-container
    obligation `htcV` (`ReorgEnd.tckView_exit_m309A`). (`α₀ ∉ Ξ.frozen`:
    `Env.hctx_frozen_sub_prot`, a hidden lifetime is not live, and `α₀` is unprotected in `K`.) -/
theorem ReorgEnd.fksVH_runExit_m303I
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (htcV : ReorgEnd.TckView_m303I D Δ Γ Alpha Ω Ω_f) :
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
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hnp hne hex
  have hhΩ : α₀ ∈ Ω.hidden := (hhid α₀).mp (List.mem_toFinset.mp hh)
  have hnpΩ : α₀ ∉ Env.prot (Γ.kill Alpha) Ω := by rwa [hprot] at hnp
  rw [hΞf]
  have hwfb : ∀ p ∈ Ω_f.bindings, p.2.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ true :=
    fun p hp => hΞf ▸ hinvf.wellFormed.bindingsWf p hp
  have hlive : ∀ η ∈ Ω_f.hidden, η ∈ (Env.hctx (Γ.kill Alpha) Ω).live := fun η hη =>
    (Env.hctx_live_mem_iff _ _ η).2 (.inr ((hhid η).mp hη))
  have hanon : Env.AnonDroppable D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_f := hΞf ▸ hinvf.anonDroppable
  have hfr : α₀ ∉ (Env.hctx (Γ.kill Alpha) Ω).frozen := by
    intro hf
    rcases Env.hctx_frozen_sub_prot hf with h | h
    · exact hhw.not_live α₀ hhΩ
        ((Finset.filter_subset _ _) ((Γ.kill Alpha).frozenLive h))
    · exact hnpΩ h
  exact Env.killStepView_of_state_m303I hD hwfb hlive hanon hr hnv hfr
    fun hb => htcV π ℓ α₀ a τ_p_0 τ_p w hr hnv hb hhΩ hnpΩ hne hex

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
    have hfold : ∀ π α₀, ¬ Ω'.InsideFoldedHidingChain π α₀ →
        ¬ Ω_f.InsideFoldedHidingChain π α₀ := by
      intro π α₀ h hc
      refine h ?_
      obtain ⟨η, hη, hi⟩ := hc.exists_hiding
      exact (hend.insideFoldedHiding hi).toChain (hη.imp id (hend.chain_subset_m209C α₀ η))
    intro π ℓ α₀ a τ0 τp w' hr h1 h2 h3 h4 h5
    obtain ⟨σ0, σp, w, hsrc, key⟩ := hinvf.killForm_endLifetimes_m209C hend hr
    exact key a (hF π ℓ α₀ a σ0 σp w hsrc (hnv π h1) (by rwa [hhid] at h2)
      (fun hc => h3 (hPge hc)) h4 (hfold π α₀ h5))
  /- phase 3: the closing drop of the hidden dead shared loans -/
  have hanc : ∀ q, q ∈ Ω'.dropDeadHidden.anchors ↔ q ∈ Ω'.anchors := by
    intro q
    simp only [Env.anchors, Env.folds_dropDeadHidden]
  have hP : ∀ G : BC.LftCtx, Env.prot G Ω'.dropDeadHidden = Env.prot G Ω' := fun G =>
    Env.prot_congr_perm rfl hanc
  rintro ⟨p, Q⟩ ℓ α₀ a τ0 τp c hr h1 h2 h3 h4 h5
  obtain ⟨Q', c', hr', hcc, hnv, -, hfold⟩ := Env.read_mutBorrow_dropDeadHidden_m209C hr
  simp only [Env.hidden_dropDeadHidden, hP] at h2 h3
  simp only [Env.hctx_dropDeadHidden]
  have hk := hF' ⟨p, Q'⟩ ℓ α₀ a τ0 τp c' hr' (hnv h1) h2 h3 h4 (hfold α₀ h5)
  unfold HasType at hk ⊢
  rwa [hcc]

/-- **F‴ₕ at the start of the post-phase walk, from `sim_inv` at the End's entry** (round m309A,
    END-FVH-WIRE): phase 1 (`ReorgEnd.fksVH_runExit_m303I` with `ReorgEnd.tckView_exit_m309A`),
    phases 2–3 (`Env.FksViewHidUnprot_m112D.endExit_m303I`). B8 carries it along the walk
    (`Env.FksViewHidUnprot_m112D.postWalkStep_m303I`) to the exit pass, which no longer reads the
    row `Env.SimKitOpen.fksVA` (deleted). Through the residue `ReorgEnd.tckResidual_open_TODO`
    (its view conjunct, TRUE-argued, m305C) at the typed-container subjects that reach it; round
    m384A: through the G19 forms `hG19` (`ReorgEnd.G19RunIfHard_m384A`, the residue moved to the
    call, `Call.callPtr_g19RunForms_TODO`). -/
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
      (ReorgEnd.tckView_exit_m309A hinv hbatch hsteps hinvf hG19 hsrc hS hSE)) hend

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
    Env.hctx_lftLe_hidden_chain hhwK hle hm, ?_⟩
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
