module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PmbAnchorsHiddenReorgEnd
public import BorrowCheck.LLBCA.Proofs.WfCtxP3
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish

/-!
# `Env.PmbAnchorsHidden` through the lifetime-ending judgement

Proof-only (`reports/bc3-hcs-design-v17.md` R27.7 §2.4 item 4, "an End only kills anchors"). The
closing `Env.EndLifetimes` of Reorg-EndLifetimes keeps the pinned mutable borrows (initial lifetime
included) and ends their contents: a dead anchor becomes `∅` (`Value.EndLifetimes.anchorsHidden_of_dead`),
so a content whose anchors were dead has its anchored folds below a `⊥` afterwards.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Reads in the result of the lifetime-ending judgement come from reads in its source. -/
theorem Value.EndLifetimes.pmb_read_right {Ξ : BC.LftCtx} :
    ∀ {P : PathElems} {v v' r' : Value}, v.EndLifetimes D Ξ v' → Read v' P r' →
      ∃ r, Read v P r ∧ r.EndLifetimes D Ξ r'
  | [], _, _, _, hend, hr => by
      obtain rfl := Read.det hr (Read.base rfl rfl)
      exact ⟨_, Read.base rfl rfl, hend⟩
  | e :: P, _, _, _, hend, hr => by
      obtain ⟨c', hc', hrc'⟩ := Read.cons_iff.mp hr
      obtain ⟨c, hc, hcc⟩ := hend.childAt_right hc'
      obtain ⟨r, hrc, hrr⟩ := Value.EndLifetimes.pmb_read_right hcc hrc'
      exact ⟨r, Read.cons_iff.mpr ⟨c, hc, hrc⟩, hrr⟩

/-- The lifetime-ending judgement produces a pinned mutable borrow only from one with the same
    initial lifetime, ending its content. -/
theorem Value.EndLifetimes.pmb_pinnedMutBorrow_right {Ξ : BC.LftCtx} {v : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Value} {u' : Value}
    (h : v.EndLifetimes D Ξ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u')) :
    ∃ (σ_p_0 σ_p σ_c : BC.Value) (u : Value),
      v = .pinnedMutBorrow ℓ α₀ β σ_p_0 σ_p σ_c u ∧ u.EndLifetimes D Ξ u' := by
  cases h with
  | pinnedMutBorrow hv hv' _ _ _ hc =>
      subst hv
      injection hv' with h₁ h₂ h₃ _ _ _ h₇
      subst h₁ h₂ h₃ h₇
      exact ⟨_, _, _, _, rfl, hc⟩
  | _ => simp_all

/-- **The lifetime-ending judgement keeps the value-level form**, into any context with fewer live
    lifetimes. -/
theorem Value.PmbAnchorsHidden.endLifetimes {Ξ K' : BC.LftCtx} {v v' : Value}
    (hend : v.EndLifetimes D Ξ v') (h : Value.PmbAnchorsHidden Ξ v) (hl : K'.live ⊆ Ξ.live) :
    Value.PmbAnchorsHidden K' v' := by
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c u' hr hα
  obtain ⟨r, hr₀, hrr⟩ := hend.pmb_read_right hr
  obtain ⟨σ_p_0, σ_p, σ_c, u, rfl, hu⟩ := hrr.pmb_pinnedMutBorrow_right
  have hα' : ¬ BC.LftDead Ξ (some α₀) := fun hd =>
    hα (.mem fun hm => BC.LftDead.some_iff.mp hd (hl hm))
  exact (hu.anchorsHidden_of_dead (h Q ℓ α₀ β σ_p_0 σ_p σ_c u hr₀ hα')).anchorsDead

/-- **The closing lifetime-ending judgement of Reorg-EndLifetimes keeps `Env.PmbAnchorsHidden`**:
    it keeps the hidden lifetimes, hence `Γ^Ω`'s live lifetimes. -/
theorem Env.PmbAnchorsHidden.endLifetimes {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PmbAnchorsHidden Γ Ω) (hend : Env.EndLifetimes D Γ Ω Ω') :
    Env.PmbAnchorsHidden Γ Ω' := by
  have hl : (Env.hctx Γ Ω').live ⊆ (Env.hctx Γ Ω).live := by
    rw [Env.hctx_live, Env.hctx_live, hend.hidden_eq]
  refine Env.pmbAnchorsHidden_iff.mpr fun b v' hm => ?_
  obtain ⟨⟨b₀, v⟩, hm₀, -, hv⟩ := forall₂_exists_left_of_mem hend.2 hm
  exact (Env.pmbAnchorsHidden_iff.mp h b₀ v hm₀).endLifetimes hv hl

/-- **A `ReorgEnd` trace keeps `Env.PmbAnchorsHidden`** in the killed context, given
    `hidden_wf_end` at the source of every step of the trace actually taken: the trace is a
    `ReflTransGen` of `DirectReorgEnd` steps paired with `hidden_wf_end` at their source (as the
    End-phase callers obtain it step by step, `Env.HiddenWfEnd.directReorgEnd_selfref_hctx`).
    `Env.PmbAnchorsHidden.reorgEndStep` applies at each step, whose context `kill(Γ, Α)^Ω₀` has
    the live lifetimes of the state's `kill(Γ, Α)^u` (`ReorgEnd.hctx_eq`). -/
theorem Env.PmbAnchorsHidden.reorgEnd {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : Finset Lifetime}
    {Ω₀ Ω Ω' : Env}
    (hre : Relation.ReflTransGen (fun a b => DirectReorgEnd D Δ (Env.hctx (Γ.killSet Α) Ω₀) a b ∧
      Env.HiddenWfEnd Γ Α a) Ω Ω')
    (hctx₀ : Env.hctx (Γ.killSet Α) Ω = Env.hctx (Γ.killSet Α) Ω₀)
    (h : Env.PmbAnchorsHidden (Γ.killSet Α) Ω) : Env.PmbAnchorsHidden (Γ.killSet Α) Ω' := by
  induction hre with
  | refl => exact h
  | @tail u u' hu hlast ih =>
      have hu' : ReorgEnd D Δ (Env.hctx (Γ.killSet Α) Ω₀) Ω u :=
        Relation.ReflTransGen.mono (fun _ _ (hs : _ ∧ _) => hs.1) _ _ hu
      have hcu : Env.hctx (Γ.killSet Α) u = Env.hctx (Γ.killSet Α) Ω₀ :=
        (ReorgEnd.hctx_eq hu').trans hctx₀
      exact Env.PmbAnchorsHidden.reorgEndStep (fun x => by rw [hcu]) hlast.2 hlast.1 ih

/-- **A `ReorgEnd` trace whose steps keep the contained fold anchors keeps
    `Env.PmbAnchorsHidden`** (the steps drawn from a relation `R`, as in
    `Env.HiddenWfEnd.reorgEnd_selfref_hctx`): `hidden_wf_end` at the entry gives it at every state. -/
theorem Env.PmbAnchorsHidden.reorgEnd_contained {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : Finset Lifetime} {Ω Ω' : Env} {R : Env → Env → Prop}
    (hR : ∀ {Ω₁ Ω₂ : Env}, R Ω₁ Ω₂ → DirectReorgEnd D Δ (Env.hctx (Γ.killSet Α) Ω) Ω₁ Ω₂ ∧
      ∀ K : BC.LftCtx, (∀ x, x ∈ K.live ↔ x ∈ (Env.hctx (Γ.killSet Α) Ω).live) →
        Env.ContainedStep K Ω₁ Ω₂)
    (hstep : Relation.ReflTransGen R Ω Ω') (hwf : Env.HiddenWfEnd Γ Α Ω)
    (h : Env.PmbAnchorsHidden (Γ.killSet Α) Ω) : Env.PmbAnchorsHidden (Γ.killSet Α) Ω' := by
  induction hstep with
  | refl => exact h
  | @tail u u' hu hlast ih =>
      obtain ⟨hmem, hwfu⟩ := Env.HiddenWfEnd.reorgEnd_selfref_hctx hR hu hwf
      have hK : ∀ x, x ∈ (Env.hctx (Γ.killSet Α) Ω).live ↔
          x ∈ (Env.hctx (Γ.killSet Α) u).live := fun x => by
        simp only [Env.hctx_live, Finset.mem_union, List.mem_toFinset, hmem]
      exact Env.PmbAnchorsHidden.reorgEndStep hK hwfu (hR hlast).1 ih

open Classical in
/-- **Reorg-EndLifetimes keeps `Env.PmbAnchorsHidden`**, given its `ReorgEnd` phase as the trace
    actually taken, each step paired with `hidden_wf_end` at its source (`hre`): the killed context
    has fewer live lifetimes (`Env.PmbAnchorsHidden.mono`), every step of the phase keeps the
    conjunct (`Env.PmbAnchorsHidden.reorgEnd`), and so does the closing judgement
    (`Env.PmbAnchorsHidden.endLifetimes`). -/
theorem Env.PmbAnchorsHidden.reorgEndLifetimes {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : Finset Lifetime} {Ω Ω_e Ω' : Env} (h : Env.PmbAnchorsHidden Γ Ω)
    (hre : Relation.ReflTransGen (fun a b => DirectReorgEnd D Δ (Env.hctx (Γ.killSet Α) Ω) a b ∧
      Env.HiddenWfEnd Γ Α a) Ω Ω_e)
    (hend : Env.EndLifetimes D (Γ.killSet Α) Ω_e Ω') :
    Env.PmbAnchorsHidden (Γ.killSet Α) Ω' := by
  have hk : Env.PmbAnchorsHidden (Γ.killSet Α) Ω := h.mono fun x hx => by
    rw [Env.hctx_live] at hx ⊢
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ (Finset.mem_filter.mp hx).1
    · exact Finset.mem_union_right _ hx
  exact (hk.reorgEnd hre rfl).endLifetimes hend

open Classical in
/-- `Env.PmbAnchorsHidden.reorgEndLifetimes` for a phase whose steps are drawn from a relation `R`
    of `ReorgEnd` steps keeping the contained fold anchors (`Env.PmbAnchorsHidden.reorgEnd_contained`):
    only `hidden_wf_end` at the entry is needed. -/
theorem Env.PmbAnchorsHidden.reorgEndLifetimes_contained {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : Finset Lifetime} {Ω Ω_e Ω' : Env} {R : Env → Env → Prop} (h : Env.PmbAnchorsHidden Γ Ω)
    (hR : ∀ {Ω₁ Ω₂ : Env}, R Ω₁ Ω₂ → DirectReorgEnd D Δ (Env.hctx (Γ.killSet Α) Ω) Ω₁ Ω₂ ∧
      ∀ K : BC.LftCtx, (∀ x, x ∈ K.live ↔ x ∈ (Env.hctx (Γ.killSet Α) Ω).live) →
        Env.ContainedStep K Ω₁ Ω₂)
    (hstep : Relation.ReflTransGen R Ω Ω_e) (hwf : Env.HiddenWfEnd Γ Α Ω)
    (hend : Env.EndLifetimes D (Γ.killSet Α) Ω_e Ω') :
    Env.PmbAnchorsHidden (Γ.killSet Α) Ω' := by
  have hk : Env.PmbAnchorsHidden (Γ.killSet Α) Ω := h.mono fun x hx => by
    rw [Env.hctx_live] at hx ⊢
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ (Finset.mem_filter.mp hx).1
    · exact Finset.mem_union_right _ hx
  exact (hk.reorgEnd_contained hR hstep hwf).endLifetimes hend

end BorrowCheck.LLBCA

end
