module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyContext

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem live_of_upClosed {Γ Ξ : BC.LftCtx}
    (hsub : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ α)
    (hclosed : BC.LftCtx.UpClosed Γ Ξ) {a b : Option Lifetime}
    (h : BC.LftLe Γ a b) :
    BC.LftLiveNonempty Ξ a → BC.LftLiveNonempty Ξ b := by
  induction h with
  | refl he => exact fun ha => he ▸ ha
  | @assum α β hc => exact fun ha => hclosed α β ha hc
  | trans h₁ h₂ ih₁ ih₂ => exact fun ha => ih₂ (ih₁ ha)
  | @deadLe α β hd =>
      intro ha
      cases hd with
      | empty => exact ha.elim
      | @mem a hn => exact (hn (hsub a ha)).elim

/-- Legal source ending commutes with liveness in the lifted body context.
Caller edges may connect signature images, but cannot lead to a local seed. -/
theorem liftContext_kill_live_iff {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value} {Ω : Env}
    {Alpha : Finset Lifetime}
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hfresh : SubstFresh σ f_d Γ αs τs Ω)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hgroup : BC.EndableLifetimeCtx Ξ Alpha) (α : Lifetime) :
    BC.LftLive ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft)) α ↔
      BC.LftLive (liftContext Γ (Ξ.killSet Alpha) σ.applyLft) α := by
  classical
  have hsigLive : ∀ β ∈ f_d.lifetimes, BC.LftLive Ξ β :=
    fun β hb => Ξ.frozenLive (hsig β hb)
  have hsigSurv : ∀ β ∈ f_d.lifetimes, BC.LftLive (Ξ.killSet Alpha) β :=
    fun β hb => hgroup.frozen_live (hsig β hb)
  have hreflect := liftContext_source_live_iff hσ hfresh hsigSurv
  have hmorphism := liftContext_source_morphism hσ hfresh hsigLive
  have hsub : ∀ β, BC.LftLive (liftContext Γ (Ξ.killSet Alpha) σ.applyLft) β →
      BC.LftLive (liftContext Γ Ξ σ.applyLft) β := by
    intro β hb
    rcases (liftContext_live _ _ _ β).mp hb with hb | ⟨γ, hγ, rfl⟩
    · exact (liftContext_live _ _ _ β).mpr (Or.inl hb)
    · exact (liftContext_live _ _ _ _).mpr
        (Or.inr ⟨γ, (Finset.mem_filter.mp hγ).1, rfl⟩)
  have hclosed : BC.LftCtx.UpClosed (liftContext Γ Ξ σ.applyLft)
      (liftContext Γ (Ξ.killSet Alpha) σ.applyLft) := by
    intro β γ hb hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact (liftContext_live _ _ _ γ).mpr (Or.inl (Γ.liveValid ⟨β, γ⟩ hc).2)
    · change (⟨β, γ⟩ : BC.LftConstraint) ∈
        Ξ.constraints.image (BC.LftConstraint.substLifetimes σ.applyLft) at hc
      obtain ⟨c, hc, he⟩ := Finset.mem_image.mp hc
      have hβ : σ.applyLft c.shorter = β := congrArg BC.LftConstraint.shorter he
      have hγ : σ.applyLft c.longer = γ := congrArg BC.LftConstraint.longer he
      have hs := (hreflect c.shorter).mp (hβ.symm ▸ hb)
      have ho := (BC.Ctx.Le.killSet_self Ξ Alpha).lftLe (BC.LftLe.assum hc)
      have ht := ho.live hs
      exact hγ ▸ (hreflect c.longer).mpr ht
  have hseed : ∀ β ∈ Alpha,
      ¬ BC.LftLive (liftContext Γ (Ξ.killSet Alpha) σ.applyLft) (σ.applyLft β) := by
    intro β hb hl
    exact (Finset.mem_filter.mp ((hreflect β).mp hl)).2 ⟨β, hb, .refl rfl⟩
  constructor
  · intro ha
    obtain ⟨ha, hn⟩ := Finset.mem_filter.mp ha
    rcases (liftContext_live _ _ _ α).mp ha with ha | ⟨β, hβ, rfl⟩
    · exact (liftContext_live _ _ _ α).mpr (Or.inl ha)
    · apply (liftContext_live _ _ _ _).mpr
      refine Or.inr ⟨β, Finset.mem_filter.mpr ⟨hβ, ?_⟩, rfl⟩
      intro ⟨γ, hγ, hle⟩
      exact hn ⟨σ.applyLft γ, Finset.mem_image.mpr ⟨γ, hγ, rfl⟩, hmorphism.le hle⟩
  · intro ha
    refine Finset.mem_filter.mpr ⟨hsub α ha, ?_⟩
    intro ⟨β, hb, hle⟩
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
    exact hseed γ hγ (live_of_upClosed hsub hclosed hle ha)

theorem liftContext_endable {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value} {Ω : Env}
    {Alpha : Finset Lifetime}
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hfresh : SubstFresh σ f_d Γ αs τs Ω)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hgroup : BC.EndableLifetimeCtx Ξ Alpha) :
    BC.EndableLifetimeCtx (liftContext Γ Ξ σ.applyLft) (Alpha.image σ.applyLft) := by
  intro ⟨α, ha, hd⟩
  apply hd.not_live
  apply (liftContext_kill_live_iff hσ hfresh hsig hgroup α).mpr
  rcases Finset.mem_union.mp ha with ha | ha
  · exact (liftContext_live _ _ _ α).mpr (Or.inl ha)
  · obtain ⟨β, hb, rfl⟩ := Finset.mem_image.mp ha
    exact (liftContext_live _ _ _ _).mpr (Or.inr ⟨β, hgroup.frozen_live hb, rfl⟩)

private theorem mem_killSet_constraints {Ξ : BC.LftCtx} {Alpha : Finset Lifetime}
    {c : BC.LftConstraint} :
    c ∈ (Ξ.killSet Alpha).constraints ↔ c ∈ Ξ.constraints ∧
      BC.LftLive (Ξ.killSet Alpha) c.shorter ∧ BC.LftLive (Ξ.killSet Alpha) c.longer := by
  classical
  constructor
  · intro hc
    obtain ⟨hc, hn⟩ := Finset.mem_filter.mp hc
    refine ⟨hc, Finset.mem_filter.mpr ⟨(Ξ.liveValid c hc).1, ?_⟩,
      Finset.mem_filter.mpr ⟨(Ξ.liveValid c hc).2, ?_⟩⟩
    · intro ⟨α, hα, hle⟩
      exact hn ⟨α, hα, Or.inl hle⟩
    · intro ⟨α, hα, hle⟩
      exact hn ⟨α, hα, Or.inr hle⟩
  · intro ⟨hc, hs, hl⟩
    refine Finset.mem_filter.mpr ⟨hc, ?_⟩
    intro ⟨α, hα, hle⟩
    rcases hle with hle | hle
    · exact (Finset.mem_filter.mp hs).2 ⟨α, hα, hle⟩
    · exact (Finset.mem_filter.mp hl).2 ⟨α, hα, hle⟩

/-- Ending preserves the exact finite representation, including caller edges
and all mapped stored source edges, not only semantic context equivalence. -/
theorem liftContext_killSet {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value} {Ω : Env}
    {Alpha : Finset Lifetime}
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hfresh : SubstFresh σ f_d Γ αs τs Ω)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hgroup : BC.EndableLifetimeCtx Ξ Alpha) :
    (liftContext Γ Ξ σ.applyLft).toLftCtx.killSet (Alpha.image σ.applyLft) =
      (liftContext Γ (Ξ.killSet Alpha) σ.applyLft).toLftCtx := by
  have hlive := liftContext_kill_live_iff hσ hfresh hsig hgroup
  have hreflect := liftContext_source_live_iff hσ hfresh
    (fun β hb => hgroup.frozen_live (hsig β hb))
  apply BC.LftCtx.ext
  · ext α
    exact hlive α
  · rw [(liftContext_endable hσ hfresh hsig hgroup).killSet_frozen]
    change Γ.live ∪ Ξ.frozen.image σ.applyLft =
      Γ.live ∪ (Ξ.killSet Alpha).frozen.image σ.applyLft
    rw [hgroup.killSet_frozen]
  · ext c
    rw [mem_killSet_constraints]
    change _ ↔ c ∈ Γ.constraints ∪
      (Ξ.killSet Alpha).constraints.image (BC.LftConstraint.substLifetimes σ.applyLft)
    constructor
    · intro ⟨hc, hs, hl⟩
      rcases Finset.mem_union.mp hc with hc | hc
      · exact Finset.mem_union_left _ hc
      · change c ∈ Ξ.constraints.image (BC.LftConstraint.substLifetimes σ.applyLft) at hc
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨d, mem_killSet_constraints.mpr ⟨hd, ?_, ?_⟩, rfl⟩
        · exact (hreflect d.shorter).mp ((hlive _).mp hs)
        · exact (hreflect d.longer).mp ((hlive _).mp hl)
    · intro hc
      rcases Finset.mem_union.mp hc with hc | hc
      · refine ⟨Finset.mem_union_left _ hc, ?_, ?_⟩
        · exact (hlive _).mpr ((liftContext_live _ _ _ _).mpr
            (Or.inl (Γ.liveValid c hc).1))
        · exact (hlive _).mpr ((liftContext_live _ _ _ _).mpr
            (Or.inl (Γ.liveValid c hc).2))
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨hd, hs, hl⟩ := mem_killSet_constraints.mp hd
        refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d, hd, rfl⟩), ?_, ?_⟩
        · exact (hlive _).mpr ((hreflect d.shorter).mpr hs)
        · exact (hlive _).mpr ((hreflect d.longer).mpr hl)

/-- The LLBCα form of `liftContext_killSet`: the ended lifetimes are not caller-live,
so ending them keeps the (live) ghosts of the lifted context. -/
theorem liftContext_killSet_ghosts {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value} {Ω : Env}
    {Alpha : Finset Lifetime}
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hfresh : SubstFresh σ f_d Γ αs τs Ω)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hgroup : BC.EndableLifetimeCtx Ξ Alpha) :
    (liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft) =
      liftContext Γ (Ξ.killSet Alpha) σ.applyLft := by
  refine LftCtx.ext' (liftContext_killSet hσ hfresh hsig hgroup) ?_ ?_
  rotate_left
  · change ((Γ.anchors.filter fun p => p.1 ∈ Γ.frozen ∧ p.2 ∈ Γ.frozen).filter fun p =>
        p.1 ∈ ((liftContext Γ Ξ σ.applyLft).toLftCtx.killSet (Alpha.image σ.applyLft)).frozen ∧
        p.2 ∈ ((liftContext Γ Ξ σ.applyLft).toLftCtx.killSet (Alpha.image σ.applyLft)).frozen) =
      Γ.anchors.filter fun p => p.1 ∈ Γ.frozen ∧ p.2 ∈ Γ.frozen
    refine Finset.filter_true_of_mem fun p hp => ?_
    have hfz := (Finset.mem_filter.mp hp).2
    have hkeep : ∀ x ∈ Γ.frozen,
        x ∈ ((liftContext Γ Ξ σ.applyLft).toLftCtx.killSet (Alpha.image σ.applyLft)).frozen :=
      fun x hx => LftCtx.mem_killSet_frozen (Finset.mem_union_left _ (Γ.frozenLive hx))
        ((liftContext_kill_live_iff hσ hfresh hsig hgroup x).mpr
          ((liftContext_live _ _ _ _).mpr (Or.inl (Γ.frozenLive hx))))
    exact ⟨hkeep _ hfz.1, hkeep _ hfz.2⟩
  change (Γ.ghosts ∩ Γ.live) ∩ ((liftContext Γ Ξ σ.applyLft).toLftCtx.killSet
      (Alpha.image σ.applyLft)).live = Γ.ghosts ∩ Γ.live
  refine Finset.inter_eq_left.mpr fun x hx => ?_
  exact (liftContext_kill_live_iff hσ hfresh hsig hgroup x).mpr
    ((liftContext_live _ _ _ _).mpr (Or.inl (Finset.mem_inter.mp hx).2))

end BorrowCheck.LLBCA.Call

end
