module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Context
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.EndableArguments

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The callee context over the frozen caller, retaining every stored edge. Its anchors are
those of `freeze(Γ)` (RC-11): the caller's anchors frozen in the caller.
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
    ghostsLive := fun _ hg => Finset.mem_union_left _ (Finset.mem_inter.mp hg).2
    anchors := Γ.anchors.filter (fun p => p.1 ∈ Γ.frozen ∧ p.2 ∈ Γ.frozen)
    anchorsFrozen := fun _ h =>
      ⟨Finset.mem_union_left _ (Γ.frozenLive (Finset.mem_filter.mp h).2.1),
        Finset.mem_union_left _ (Γ.frozenLive (Finset.mem_filter.mp h).2.2)⟩ }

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
      fun _ _ h => hto.lftLe h⟩, hg, rfl⟩
    intro α hα
    rcases Finset.mem_union.mp hα with hα | hα
    · exact liftContext_caller_frozen Γ Ξ σ hα
    · exact liftContext_caller_frozen Γ Ξ σ (Γ.frozenLive hα)
  · refine ⟨⟨hback, ?_, fun _ _ h => hfrom.lftLe h⟩, hg.symm, rfl⟩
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
  refine ⟨⟨fun α ha => (hv α).mp ha, ?_, fun _ _ hl => hc.lftLe hl⟩, rfl, rfl⟩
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

/-- A lifetime whose image is frozen in the lifted context is frozen in the callee: the
    images of the callee's non-signature lifetimes avoid the caller and the lifetime arguments,
    and `σ` is injective off the signature. -/
theorem liftContext_frozen_reflect {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value} {Ω_r : Env}
    (hσ : ∀ (i : Nat) β, f_d.lifetimes[i]? = some β → αs[i]? = some (σ.applyLft β))
    (hfresh : SubstFresh σ f_d Γ αs τs Ω_r)
    (hsig : ∀ β ∈ f_d.lifetimes, β ∈ Ξ.frozen) {z : Lifetime}
    (hz : σ.applyLft z ∈ (liftContext Γ Ξ σ.applyLft).frozen) : z ∈ Ξ.frozen := by
  by_cases hzs : z ∈ f_d.lifetimes
  · exact hsig z hzs
  · have hnz := hfresh.2 z hzs
    simp only [liftContext, BC.LftCtx.substLifetimes, Finset.mem_union, Finset.mem_image] at hz
    rcases hz with hc | ⟨w, hw, he⟩
    · exact absurd hc hnz.1
    · by_cases hws : w ∈ f_d.lifetimes
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hws
        have hm := List.mem_of_getElem? (hσ i f_d.lifetimes[i] (List.getElem?_eq_getElem hi))
        exact absurd (he ▸ hm) hnz.2.1
      · exact (hfresh.1 z w hzs hws he.symm) ▸ hw

/-- Orderings of the callee from a live lifetime hold, renamed, in the lifted context. -/
theorem liftContext_le_of_source {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx}
    {σ : Lifetime → Lifetime} {a b : Option Lifetime} (h : BC.LftLe Ξ a b) :
    ∀ x, a = some x → BC.LftLive Ξ x →
      ∃ y, b = some y ∧ BC.LftLe (liftContext Γ Ξ σ) (some (σ x)) (some (σ y)) := by
  induction h with
  | refl heq =>
      intro x hx _
      exact ⟨x, heq ▸ hx, .refl rfl⟩
  | assum hc =>
      intro x hx _
      cases hx
      exact ⟨_, rfl, liftContext_source_constraint hc⟩
  | trans h₁ _ ih₁ ih₂ =>
      intro x hx hl
      obtain ⟨y, rfl, hy⟩ := ih₁ x hx hl
      obtain ⟨y', hy', hyl⟩ := h₁.live_right x hx hl
      cases hy'
      obtain ⟨z, rfl, hz⟩ := ih₂ y rfl hyl
      exact ⟨z, rfl, .trans hy hz⟩
  | deadLe hd =>
      intro x hx hl
      subst hx
      cases hd with
      | mem hn => exact absurd hl hn

/-- **Lifting a callee context widening creates no ordering between frozen lifetimes.** Let
    `M` be a context whose stored constraints are caller constraints or images of constraints of
    a callee context `Ξ_f`, with every lifetime frozen in the lifted `Ξ` live. If `Ξ_f` derives no
    new ordering between lifetimes frozen in `Ξ`, then `M` derives no new ordering between
    lifetimes frozen in the lifted `Ξ`. In the lifted context every caller-live lifetime is
    frozen; a new ordering would cross the lifted callee constraints between images of frozen
    callee lifetimes, i.e. come from a new ordering between frozen lifetimes of the callee. -/
theorem liftContext_frozenOrder {Γ : LLBCA.LftCtx} {Ξ Ξ_f : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value} {Ω_r : Env}
    (hσ : ∀ (i : Nat) β, f_d.lifetimes[i]? = some β → αs[i]? = some (σ.applyLft β))
    (hfresh : SubstFresh σ f_d Γ αs τs Ω_r)
    (hsig : ∀ β ∈ f_d.lifetimes, β ∈ Ξ.frozen)
    (hfrozen : ∀ γ ∈ Ξ.frozen, ∀ γ' ∈ Ξ.frozen,
      BC.LftLe Ξ_f (some γ) (some γ') → BC.LftLe Ξ (some γ) (some γ'))
    {M : BC.LftCtx} (hMlive : (liftContext Γ Ξ σ.applyLft).frozen ⊆ M.live)
    (hM : ∀ c ∈ M.constraints, c ∈ Γ.constraints ∨
      ∃ c' ∈ Ξ_f.constraints, c = ⟨σ.applyLft c'.shorter, σ.applyLft c'.longer⟩) :
    ∀ γ ∈ (liftContext Γ Ξ σ.applyLft).frozen, ∀ γ' ∈ (liftContext Γ Ξ σ.applyLft).frozen,
      BC.LftLe M (some γ) (some γ') →
        BC.LftLe (liftContext Γ Ξ σ.applyLft) (some γ) (some γ') := by
  intro γ hγ γ' hγ' hle
  -- `Inv x`: either `x` is frozen and above `γ`, or `x` is the image of a callee lifetime `z`
  -- off the signature, above (in `Ξ_f`) a frozen `p` whose image is above `γ`.
  let L := liftContext Γ Ξ σ.applyLft
  let Inv : Lifetime → Prop := fun x =>
    (x ∈ L.frozen ∧ BC.LftLe L (some γ) (some x)) ∨
    (x ∉ L.frozen ∧ ∃ p ∈ Ξ.frozen, ∃ z, z ∉ f_d.lifetimes ∧ σ.applyLft z = x ∧
      BC.LftLe L (some γ) (some (σ.applyLft p)) ∧ BC.LftLe Ξ_f (some p) (some z))
  have hsigL : ∀ z ∈ f_d.lifetimes, σ.applyLft z ∈ L.frozen := fun z hz =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hsig z hz, rfl⟩)
  -- One lifted callee edge `σ c`, `c ∈ Ξ_f`, preserves `Inv`.
  have hcallee : ∀ c ∈ Ξ_f.constraints, Inv (σ.applyLft c.shorter) →
      Inv (σ.applyLft c.longer) := by
    intro c hc hinv
    obtain ⟨p, hp, hpγ, hps⟩ : ∃ p ∈ Ξ.frozen, BC.LftLe L (some γ) (some (σ.applyLft p)) ∧
        BC.LftLe Ξ_f (some p) (some c.shorter) := by
      rcases hinv with ⟨hfr, hle⟩ | ⟨_, p, hp, z, hzs, hz, hpγ, hpz⟩
      · exact ⟨c.shorter, liftContext_frozen_reflect hσ hfresh hsig hfr, hle, .refl rfl⟩
      · have hzc : z = c.shorter := by
          by_cases hcs : c.shorter ∈ f_d.lifetimes
          · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hcs
            have hm := List.mem_of_getElem?
              (hσ i f_d.lifetimes[i] (List.getElem?_eq_getElem hi))
            rw [he, ← hz] at hm
            exact absurd hm (hfresh.2 z hzs).2.1
          · exact hfresh.1 z c.shorter hzs hcs hz
        exact ⟨p, hp, hpγ, hzc ▸ hpz⟩
    have hpl : BC.LftLe Ξ_f (some p) (some c.longer) := .trans hps (.assum hc)
    by_cases hv : σ.applyLft c.longer ∈ L.frozen
    · have hcf := liftContext_frozen_reflect hσ hfresh hsig hv
      obtain ⟨y, hy, hσle⟩ := liftContext_le_of_source (Γ := Γ) (σ := σ.applyLft)
        (hfrozen p hp c.longer hcf hpl) p rfl (Ξ.frozenLive hp)
      cases hy
      exact Or.inl ⟨hv, .trans hpγ hσle⟩
    · exact Or.inr ⟨hv, p, hp, c.longer, fun hs => hv (hsigL _ hs), rfl, hpγ, hpl⟩
  -- One stored edge of `M` preserves `Inv`.
  have hstep : ∀ u v, (⟨u, v⟩ : BC.LftConstraint) ∈ M.constraints → Inv u → Inv v := by
    intro u v huv hinv
    rcases hM _ huv with hc | ⟨c, hc, he⟩
    · have hv : v ∈ Γ.live := (Γ.liveValid _ hc).2
      rcases hinv with ⟨_, hle⟩ | ⟨_, _, _, z, hzs, hz, _, _⟩
      · exact Or.inl ⟨Finset.mem_union_left _ hv,
          .trans hle (liftContext_caller_constraint (Ξ := Ξ) (σ := σ.applyLft) hc)⟩
      · exact absurd (hz ▸ (Γ.liveValid _ hc).1) (hfresh.2 z hzs).1
    · simp only [BC.LftConstraint.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hcallee c hc hinv
  -- `Inv` propagates along every derivable ordering of `M` from a live lifetime.
  have hprop : ∀ {a b : Option Lifetime}, BC.LftLe M a b →
      ∀ x, a = some x → x ∈ M.live → Inv x → ∃ y, b = some y ∧ Inv y := by
    intro a b h
    induction h with
    | refl heq =>
        intro x hx _ hinv
        exact ⟨x, heq ▸ hx, hinv⟩
    | assum hc =>
        intro x hx _ hinv
        cases hx
        exact ⟨_, rfl, hstep _ _ hc hinv⟩
    | trans h₁ _ ih₁ ih₂ =>
        intro x hx hl hinv
        obtain ⟨y, rfl, hy⟩ := ih₁ x hx hl hinv
        obtain ⟨y', hy', hyl⟩ := h₁.live_right x hx hl
        cases hy'
        exact ih₂ y rfl hyl hy
    | deadLe hd =>
        intro x hx hl _
        subst hx
        cases hd with
        | mem hn => exact absurd hl hn
  obtain ⟨y, hy, hinv⟩ := hprop hle γ rfl (hMlive hγ) (Or.inl ⟨hγ, .refl rfl⟩)
  cases hy
  rcases hinv with ⟨_, hle'⟩ | ⟨hn, _⟩
  · exact hle'
  · exact absurd hγ' hn

end BorrowCheck.LLBCA.Call

end
