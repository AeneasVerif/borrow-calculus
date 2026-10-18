module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Context
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.EndableArguments

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The callee context over the frozen caller, retaining every stored edge.
Its ghosts are the caller's live ghosts (PROVISIONAL ghost choice, to be settled in
WP8): callee lifetimes are never caller-live, so ending or renaming them keeps these
ghosts; the initial callee context is equivalent to `freeze(Γ)` (the caller's ghosts
are live, `Γ.ghostsLive`, so `Γ.ghosts ∩ Γ.live = Γ.ghosts`). -/
def liftContext (Γ : LLBCA.LftCtx) (Ξ : BC.LftCtx) (σ : Lifetime → Lifetime) : LLBCA.LftCtx :=
  let Ξσ := BC.LftCtx.substLifetimes σ Ξ
  { live := Γ.live ∪ Ξσ.live
    frozen := Γ.live ∪ Ξσ.frozen
    constraints := Γ.constraints ∪ Ξσ.constraints
    frozenLive := by
      intro α hα
      rcases Finset.mem_union.mp hα with hα | hα
      · exact Finset.mem_union_left _ hα
      · exact Finset.mem_union_right _ (Ξσ.frozenLive hα)
    liveValid := by
      intro c hc
      rcases Finset.mem_union.mp hc with hc | hc
      · exact ⟨Finset.mem_union_left _ (Γ.liveValid c hc).1,
          Finset.mem_union_left _ (Γ.liveValid c hc).2⟩
      · exact ⟨Finset.mem_union_right _ (Ξσ.liveValid c hc).1,
          Finset.mem_union_right _ (Ξσ.liveValid c hc).2⟩
    ghosts := Γ.ghosts ∩ Γ.live
    ghostsLive := fun _ hg => Finset.mem_union_left _ (Finset.mem_inter.mp hg).2 }

theorem liftContext_ghosts_frozen (Γ : LLBCA.LftCtx) (Ξ : BC.LftCtx)
    (σ : Lifetime → Lifetime) :
    (liftContext Γ Ξ σ).ghosts ⊆ (liftContext Γ Ξ σ).frozen :=
  fun _ hg => Finset.mem_union_left _ (Finset.mem_inter.mp hg).2

theorem liftContext_live (Γ : LLBCA.LftCtx) (Ξ : BC.LftCtx) (σ : Lifetime → Lifetime) (α : Lifetime) :
    BC.LftLive (liftContext Γ Ξ σ) α ↔
      BC.LftLive Γ α ∨ ∃ β, BC.LftLive Ξ β ∧ σ β = α := by
  simp [BC.LftLive, liftContext, BC.LftCtx.substLifetimes]

theorem liftContext_caller_frozen (Γ : LLBCA.LftCtx) (Ξ : BC.LftCtx) (σ : Lifetime → Lifetime) :
    Γ.live ⊆ (liftContext Γ Ξ σ).frozen :=
  fun _ hα => Finset.mem_union_left _ hα

theorem liftContext_caller_constraint {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx} {σ : Lifetime → Lifetime}
    {c : BC.LftConstraint} (hc : c ∈ Γ.constraints) :
    BC.LftLe (liftContext Γ Ξ σ) (some c.shorter) (some c.longer) :=
  .assum (Finset.mem_union_left _ hc)

theorem liftContext_source_constraint {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx} {σ : Lifetime → Lifetime}
    {c : BC.LftConstraint} (hc : c ∈ Ξ.constraints) :
    BC.LftLe (liftContext Γ Ξ σ) (some (σ c.shorter)) (some (σ c.longer)) :=
  .assum (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩))

theorem liftContext_source_live_iff {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value} {Ω : Env}
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hfresh : SubstFresh σ f_d Γ αs τs Ω)
    (hsig : ∀ α ∈ f_d.lifetimes, BC.LftLive Ξ α) (α : Lifetime) :
    BC.LftLive (liftContext Γ Ξ σ.applyLft) (σ.applyLft α) ↔ BC.LftLive Ξ α := by
  rw [liftContext_live]
  constructor
  · intro hl
    by_contra hn
    have ha : α ∉ f_d.lifetimes := fun ha => hn (hsig α ha)
    rcases hl with hc | ⟨β, hβ, he⟩
    · exact (hfresh.2 α ha).1 hc
    · by_cases hb : β ∈ f_d.lifetimes
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hm := List.mem_of_getElem? (hσ i f_d.lifetimes[i] (List.getElem?_eq_getElem hi))
        exact (hfresh.2 α ha).2.1 (he ▸ hm)
      · have hab := hfresh.1 α β ha hb he.symm
        exact hn (hab.symm ▸ hβ)
  · intro hl
    exact Or.inr ⟨α, hl, rfl⟩

/-- Deadness reflects through the total substitution even with duplicate actual
signature lifetimes; only off-signature names use injectivity. -/
theorem liftContext_source_morphism {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value} {Ω : Env}
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hfresh : SubstFresh σ f_d Γ αs τs Ω)
    (hsig : ∀ α ∈ f_d.lifetimes, BC.LftLive Ξ α) :
    FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ Ξ σ.applyLft) := by
  have hd : ∀ {α : Option Lifetime}, BC.LftDead Ξ α →
      BC.LftDead (liftContext Γ Ξ σ.applyLft) (α.map σ.applyLft) := by
    intro α ha
    cases ha with
    | empty => exact .empty
    | @mem α hn =>
        exact .mem (fun hl => hn ((liftContext_source_live_iff hσ hfresh hsig α).mp hl))
  refine ⟨rfl, ?_, hd⟩
  intro α β hl
  induction hl with
  | refl he => exact .refl (congrArg (Option.map σ.applyLft) he)
  | assum hc => exact liftContext_source_constraint hc
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe ha => exact .deadLe (hd ha)

theorem liftContext_initial_equiv {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx} {σ : Lifetime → Lifetime}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ α))
    (hconstraints : ∀ c ∈ Ξ.constraints,
      BC.LftLe Γ (some (σ c.shorter)) (some (σ c.longer)))
    (hghosts : Γ.ghosts ⊆ Γ.live) :
    Γ.freeze.Le (liftContext Γ Ξ σ) ∧ (liftContext Γ Ξ σ).Le Γ.freeze := by
  have hg : Γ.ghosts = Γ.ghosts ∩ Γ.live := (Finset.inter_eq_left.mpr hghosts).symm
  have hback : ∀ α, BC.LftLive (liftContext Γ Ξ σ) α → BC.LftLive Γ α := by
    intro α ha
    rcases (liftContext_live Γ Ξ σ α).mp ha with ha | ⟨β, hβ, rfl⟩
    · exact ha
    · exact hlive β hβ
  have hfreeze : BC.Ctx.Le Γ Γ.freeze :=
    ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩
  have hto : BC.Ctx.Le Γ.freeze (liftContext Γ Ξ σ) :=
    ⟨fun _ hc => liftContext_caller_constraint hc,
      fun α hn => .mem (fun hl => hn (hback α hl))⟩
  have hfrom : BC.Ctx.Le (liftContext Γ Ξ σ) Γ.freeze := by
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases Finset.mem_union.mp hc with hc | hc
      · exact .assum hc
      · change c ∈ Ξ.constraints.image (BC.LftConstraint.substLifetimes σ) at hc
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
        exact hfreeze.lftLe (hconstraints d hd)
    · intro α hn
      exact .mem (fun hl => hn ((liftContext_live Γ Ξ σ α).mpr (Or.inl hl)))
  constructor
  · refine ⟨⟨fun α hα => (liftContext_live Γ Ξ σ α).mpr (Or.inl hα), ?_,
      fun _ _ h => hto.lftLe h⟩, hg⟩
    intro α hα
    rcases Finset.mem_union.mp hα with hα | hα
    · exact liftContext_caller_frozen Γ Ξ σ hα
    · exact liftContext_caller_frozen Γ Ξ σ (Γ.frozenLive hα)
  · refine ⟨⟨hback, ?_, fun _ _ h => hfrom.lftLe h⟩, hg.symm⟩
    intro α hα
    rcases Finset.mem_union.mp hα with hα | hα
    · exact Finset.mem_union_left _ hα
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
      exact Finset.mem_union_left _ (hlive β (Ξ.frozenLive hβ))

/-- The initial lifted context can be entered by the existing equivalence rule;
the caller's entailed signature edges need not be stored verbatim. -/
theorem callee_liftContext_equiv {D : BC.DeclCtx} {f_d : BC.FunDecl}
    {Γ : LLBCA.LftCtx} {αs : List Lifetime} {σ : BC.Subst} (hwf : f_d.WellFormed D)
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hαs : ∀ α ∈ αs, BC.LftLive Γ α)
    (hcontext : FrozenForget.LftMorphism (Option.map σ.applyLft)
      (f_d.lftCtx hwf.validLftCtx) Γ.freeze) (hghosts : Γ.ghosts ⊆ Γ.live) :
    Γ.freeze.Le (liftContext Γ (f_d.lftCtx hwf.validLftCtx) σ.applyLft) ∧
      (liftContext Γ (f_d.lftCtx hwf.validLftCtx) σ.applyLft).Le Γ.freeze := by
  refine liftContext_initial_equiv ?_ ?_ hghosts
  · intro α ha
    have hm : α ∈ f_d.lifetimes := List.mem_toFinset.mp ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    exact hαs _ (List.mem_of_getElem? (hσ i _ (List.getElem?_eq_getElem hi)))
  · intro c hc
    have hback : BC.Ctx.Le Γ.freeze Γ :=
      ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩
    exact hback.lftLe (hcontext.le (.assum hc))

/-- Global ordering preservation also preserves deadness, so context ordering
cannot introduce fresh live names. -/
theorem lftCtx_le_live_iff {Ξ Ξ' : BC.LftCtx} (h : Ξ.Le Ξ') (α : Lifetime) :
    BC.LftLive Ξ α ↔ BC.LftLive Ξ' α := by
  refine ⟨h.1 α, ?_⟩
  intro ha
  by_contra hn
  have ho := h.2.2 (some α) none (BC.LftLe.deadLe (BC.LftDead.mem hn))
  exact (BC.LftDead.leDead .empty ho).not_live ha

theorem liftContext_le {Γ : LLBCA.LftCtx} {Ξ Ξ' : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value} {Ω : Env}
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hfresh : SubstFresh σ f_d Γ αs τs Ω)
    (hsig : ∀ α ∈ f_d.lifetimes, BC.LftLive Ξ' α) (h : Ξ.Le Ξ') :
    (liftContext Γ Ξ σ.applyLft).Le (liftContext Γ Ξ' σ.applyLft) := by
  have hm := liftContext_source_morphism hσ hfresh hsig
  have hv : ∀ α, BC.LftLive (liftContext Γ Ξ σ.applyLft) α ↔
      BC.LftLive (liftContext Γ Ξ' σ.applyLft) α := by
    intro α
    simp only [liftContext_live, lftCtx_le_live_iff h]
  have hc : BC.Ctx.Le (liftContext Γ Ξ σ.applyLft) (liftContext Γ Ξ' σ.applyLft) := by
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases Finset.mem_union.mp hc with hc | hc
      · exact liftContext_caller_constraint hc
      · change c ∈ Ξ.constraints.image (BC.LftConstraint.substLifetimes σ.applyLft) at hc
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
        exact hm.le (h.2.2 _ _ (.assum hd))
    · intro α hn
      exact .mem (fun ha => hn ((hv α).mpr ha))
  refine ⟨⟨fun α ha => (hv α).mp ha, ?_, fun _ _ hl => hc.lftLe hl⟩, rfl⟩
  intro α ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact Finset.mem_union_left _ ha
  · obtain ⟨β, hb, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨β, h.2.1 β hb, rfl⟩)

theorem liftContext_addLive (Γ : LLBCA.LftCtx) (Ξ : BC.LftCtx) (σ : Lifetime → Lifetime) (α : Lifetime) :
    liftContext Γ (Ξ.addLive α) σ = (liftContext Γ Ξ σ).addLive (σ α) := by
  refine LftCtx.ext' ?_ rfl
  apply BC.LftCtx.ext
  · simp [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.addLive, LftCtx.addLive]
  · rfl
  · rfl

theorem type_argument_endable_lift {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx} {σ : Lifetime → Lifetime} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hD : D.WellFormed) (hgroup : BC.EndableLifetimeCtx (liftContext Γ Ξ σ) Alpha)
    (hw : τ.WellFormed D Δ) (hl : τ.AllValidLifetimes Γ) (he : τ.Endable D Δ Γ) :
    τ.Endable D Δ ((liftContext Γ Ξ σ).killSet Alpha) :=
  type_argument_endable hD (fun _ hc => liftContext_caller_constraint hc)
    (liftContext_caller_frozen Γ Ξ σ) hgroup hw hl he

end BorrowCheck.LLBCA.Call

end
