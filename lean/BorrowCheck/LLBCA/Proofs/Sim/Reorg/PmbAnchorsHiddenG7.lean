module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PmbAnchorsHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PmbExactOrigins
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.KillStepAnchored
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RetargetDefs

/-!
# `Env.PmbAnchorsHidden` through subtyping, and the G-7 residue

Proof-only (`reports/bc3-hcs-design-v17.md` R27.9 §3 row 7; `reports/bc3-refute-r272.md` F6,
`reports/bc3-refute-r273.md` L8). Subtyping keeps the value-level form of `Env.PmbAnchorsHidden`
(`Value.PmbAnchorsHidden.subtype`, from `Subtype.pmbExactOrigins`), and the form excludes the open
case `Value.PinnedAnchoredAt` of `RetargetedBindings.ForgetContextPinnedAnchored`
(`Env.PmbAnchorsHidden.not_pinnedAnchoredAt_of_retarget`). This file is below `Reorg/Subtype.lean`
in the import order, so that the open G-7 obligation of `RetargetedBindings.forgetContextKillSteps'` can use it.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **Subtyping keeps the value-level form**: every pinned mutable borrow of the target has the
    initial lifetime and content of one of the source (`Subtype.pmbExactOrigins`). -/
theorem Value.PmbAnchorsHiddenG.subtype {G : Lifetime → Prop} {K : BC.LftCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} (hs : Subtype D Δ Γ Α Λ v v')
    (h : Value.PmbAnchorsHiddenG G K v) : Value.PmbAnchorsHiddenG G K v' := by
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hr hα
  obtain ⟨Q₀, β₀, β', σ_p, σ_c, w, hr₀, rfl, rfl⟩ := hs.pmbExactOrigins.read hr
  exact h Q₀ ℓ β₀ β' τ_p_0 σ_p σ_c w hr₀ hα

/-- `Value.PmbAnchorsHiddenG.subtype` at the guard of `Value.PmbAnchorsHidden`. -/
theorem Value.PmbAnchorsHidden.subtype {K : BC.LftCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} (hs : Subtype D Δ Γ Α Λ v v')
    (h : Value.PmbAnchorsHidden K v) : Value.PmbAnchorsHidden K v' :=
  Value.PmbAnchorsHiddenG.subtype hs h

/-- Every element of the right list of a `Forall₂` is related to an element of the left one. -/
theorem forall₂_exists_left_of_mem {α β : Type} {R : α → β → Prop} {l : List α}
    {l' : List β} (h : List.Forall₂ R l l') : ∀ {y}, y ∈ l' → ∃ x ∈ l, R x y := by
  induction h with
  | nil => intro y hy; cases hy
  | cons hxy _ ih =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨_, List.mem_cons_self .., hxy⟩
      · obtain ⟨x, hx, hr⟩ := ih hy
        exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

/-- **Bindings retargeted pointwise keep `Env.PmbAnchorsHidden`**, when the retargeting keeps
    `Γ^Ω` (`RetargetedBindings.hctx_eq`). -/
theorem Env.PmbAnchorsHidden.of_retarget {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PmbAnchorsHidden Γ Ω) (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω)
    (hfa : List.Forall₂ (BindingRetargets D Δ Γ Ω) Ω.bindings Ω'.bindings) :
    Env.PmbAnchorsHidden Γ Ω' := by
  refine Env.PmbAnchorsHidden.of_bindings (Γ := Γ) (Ω := Ω) (by rw [hW]) ?_
  intro b v' hm
  obtain ⟨⟨b₀, v⟩, hm₀, hret⟩ := forall₂_exists_left_of_mem hfa hm
  exact (Env.pmbAnchorsHidden_iff.mp h b₀ v hm₀).subtype hret.2.2.1

/-- **The pinned anchored residue is excluded**: with the value-level form and valid lifetimes
    (the initial lifetime of a pinned mutable borrow is live), no anchored fold with a live anchor
    lies below a pinned mutable borrow without a bottom between them. -/
theorem Value.PmbAnchorsHidden.not_pinnedAnchoredAt {K : BC.LftCtx} {v : Value}
    (h : Value.PmbAnchorsHidden K v) (hval : v.AllValidLifetimes K) {Q : PathElems} {y : Value} :
    ¬ Value.PinnedAnchoredAt K v Q y := by
  rintro ⟨T, n, cons, αs, τs, υs, ηs, z, φ, rfl, hz, Q₀, Q₁, ℓ, α₀, β, τ_p_0, τ_p, τ_c, u, -,
    hbot, hpmb, hu⟩
  have hα : ¬ BC.LftDead K (some α₀) := fun hd =>
    BC.LftDead.some_iff.mp hd (Value.AllValidLifetimes.read hval hpmb).1
  exact h.not_live_anchor hpmb hα hbot hu hz

/-- **G-7: no target binding of a retargeting has a pinned anchored residue**
    (`reports/bc3-refute-r272.md` F6): the retargeting keeps `Env.PmbAnchorsHidden`
    (`Env.PmbAnchorsHidden.of_retarget`), and its targets have valid lifetimes
    (`BindingRetargets`). -/
theorem Env.PmbAnchorsHidden.not_pinnedAnchoredAt_of_retarget {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.PmbAnchorsHidden Γ Ω) (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω)
    (hfa : List.Forall₂ (BindingRetargets D Δ Γ Ω) Ω.bindings Ω'.bindings) {pos : Nat}
    {b : Binder} {v' : Value} (hget : Ω'.bindings[pos]? = some (b, v')) {Q : PathElems}
    {y : Value} : ¬ Value.PinnedAnchoredAt (Env.hctx Γ Ω) v' Q y := by
  have hm : (b, v') ∈ Ω'.bindings := List.mem_of_getElem? hget
  have hv : Value.PmbAnchorsHidden (Env.hctx Γ Ω) v' := by
    have := Env.pmbAnchorsHidden_iff.mp (h.of_retarget hW hfa) b v' hm
    rwa [hW] at this
  obtain ⟨⟨b₀, v⟩, -, hret⟩ := forall₂_exists_left_of_mem hfa hm
  exact hv.not_pinnedAnchoredAt hret.2.2.2.1

end BorrowCheck.LLBCA

end
