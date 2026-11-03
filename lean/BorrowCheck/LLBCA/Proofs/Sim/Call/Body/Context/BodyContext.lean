module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Context
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.EndableArguments
public import BorrowCheck.LLBCA.Proofs.Sim.Core.OfBC

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The callee context over the frozen caller, retaining every stored edge. -/
def liftContext (Γ Ξ : BC.LftCtx) (σ : Lifetime → Lifetime) : BC.LftCtx :=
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
          Finset.mem_union_right _ (Ξσ.liveValid c hc).2⟩ }

theorem liftContext_live (Γ Ξ : BC.LftCtx) (σ : Lifetime → Lifetime) (α : Lifetime) :
    BC.LftLive (liftContext Γ Ξ σ) α ↔
      BC.LftLive Γ α ∨ ∃ β, BC.LftLive Ξ β ∧ σ β = α := by
  simp [BC.LftLive, liftContext, BC.LftCtx.substLifetimes]

theorem liftContext_caller_frozen (Γ Ξ : BC.LftCtx) (σ : Lifetime → Lifetime) :
    Γ.live ⊆ (liftContext Γ Ξ σ).frozen :=
  fun _ hα => Finset.mem_union_left _ hα

theorem liftContext_caller_constraint {Γ Ξ : BC.LftCtx} {σ : Lifetime → Lifetime}
    {c : BC.LftConstraint} (hc : c ∈ Γ.constraints) :
    BC.LftLe (liftContext Γ Ξ σ) (some c.shorter) (some c.longer) :=
  .assum (Finset.mem_union_left _ hc)

theorem liftContext_source_constraint {Γ Ξ : BC.LftCtx} {σ : Lifetime → Lifetime}
    {c : BC.LftConstraint} (hc : c ∈ Ξ.constraints) :
    BC.LftLe (liftContext Γ Ξ σ) (some (σ c.shorter)) (some (σ c.longer)) :=
  .assum (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩))

theorem liftContext_source_live_iff {Γ : LftCtx} {Ξ : BC.LftCtx} {f_d : BC.FunDecl}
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
theorem liftContext_source_morphism {Γ : LftCtx} {Ξ : BC.LftCtx} {f_d : BC.FunDecl}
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

theorem liftContext_initial_equiv {Γ Ξ : BC.LftCtx} {σ : Lifetime → Lifetime}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ α))
    (hconstraints : ∀ c ∈ Ξ.constraints,
      BC.LftLe Γ (some (σ c.shorter)) (some (σ c.longer))) :
    Γ.freeze.Le (liftContext Γ Ξ σ) ∧ (liftContext Γ Ξ σ).Le Γ.freeze := by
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
  · refine ⟨fun α hα => (liftContext_live Γ Ξ σ α).mpr (Or.inl hα), ?_,
      fun _ _ h => hto.lftLe h⟩
    intro α hα
    rcases Finset.mem_union.mp hα with hα | hα
    · exact liftContext_caller_frozen Γ Ξ σ hα
    · exact liftContext_caller_frozen Γ Ξ σ (Γ.frozenLive hα)
  · refine ⟨hback, ?_, fun _ _ h => hfrom.lftLe h⟩
    intro α hα
    rcases Finset.mem_union.mp hα with hα | hα
    · exact Finset.mem_union_left _ hα
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
      exact Finset.mem_union_left _ (hlive β (Ξ.frozenLive hβ))

/-- The initial lifted context can be entered by the existing equivalence rule;
the caller's entailed signature edges need not be stored verbatim. -/
theorem callee_liftContext_equiv {D : BC.DeclCtx} {f_d : BC.FunDecl}
    {Γ : BC.LftCtx} {αs : List Lifetime} {σ : BC.Subst} (hwf : f_d.WellFormed D)
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hαs : ∀ α ∈ αs, BC.LftLive Γ α)
    (hcontext : FrozenForget.LftMorphism (Option.map σ.applyLft)
      (f_d.lftCtx hwf.validLftCtx) Γ.freeze) :
    Γ.freeze.Le (liftContext Γ (f_d.lftCtx hwf.validLftCtx) σ.applyLft) ∧
      (liftContext Γ (f_d.lftCtx hwf.validLftCtx) σ.applyLft).Le Γ.freeze := by
  apply liftContext_initial_equiv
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

theorem liftContext_le {Γ : LftCtx} {Ξ Ξ' : BC.LftCtx} {f_d : BC.FunDecl}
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
  refine ⟨fun α ha => (hv α).mp ha, ?_, fun _ _ hl => hc.lftLe hl⟩
  intro α ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact Finset.mem_union_left _ ha
  · obtain ⟨β, hb, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨β, h.2.1 β hb, rfl⟩)

theorem liftContext_addLive (Γ Ξ : BC.LftCtx) (σ : Lifetime → Lifetime) (α : Lifetime) :
    liftContext Γ (Ξ.addLive α) σ = (liftContext Γ Ξ σ).addLive (σ α) := by
  apply BC.LftCtx.ext
  · simp [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.addLive]
  · rfl
  · rfl

theorem type_argument_endable_lift {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ : BC.LftCtx} {σ : Lifetime → Lifetime} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hD : D.WellFormed) (hgroup : BC.NoOutliveFrozen (liftContext Γ Ξ σ) Alpha)
    (hw : τ.WellFormed D Δ) (hl : τ.AllValidLifetimes Γ) (he : τ.Endable D Δ Γ) :
    τ.Endable D Δ ((liftContext Γ Ξ σ).killSet Alpha) :=
  type_argument_endable hD (fun _ hc => liftContext_caller_constraint hc)
    (liftContext_caller_frozen Γ Ξ σ) hgroup hw hl he

/-- The callee context over `freeze(Γ)`: the caller's visible live lifetimes are
    frozen, its hidden lifetimes stay live, hidden and unfrozen (as in `freeze(Γ)`),
    and the callee's instantiated context `σ(Ξ)` is added. Its BC view is
    `liftContext (toBC Γ) Ξ σ` (`LftCtx.lift_toBC`). -/
noncomputable def _root_.BorrowCheck.LLBCA.LftCtx.lift (Γ : LftCtx) (Ξ : BC.LftCtx)
    (σ : Lifetime → Lifetime) : LftCtx where
  live := Γ.live ∪ (BC.LftCtx.substLifetimes σ Ξ).live
  frozen := Γ.freeze.frozen ∪ (BC.LftCtx.substLifetimes σ Ξ).frozen
  constraints := Γ.constraints ∪ (BC.LftCtx.substLifetimes σ Ξ).constraints
  frozenLive := by
    intro α hα
    rcases Finset.mem_union.mp hα with hα | hα
    · exact Finset.mem_union_left _ (Γ.freeze.frozenLive hα)
    · exact Finset.mem_union_right _ ((BC.LftCtx.substLifetimes σ Ξ).frozenLive hα)
  liveValid := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact ⟨Finset.mem_union_left _ (Γ.liveValid c hc).1,
        Finset.mem_union_left _ (Γ.liveValid c hc).2⟩
    · exact ⟨Finset.mem_union_right _ ((BC.LftCtx.substLifetimes σ Ξ).liveValid c hc).1,
        Finset.mem_union_right _ ((BC.LftCtx.substLifetimes σ Ξ).liveValid c hc).2⟩
  hidden := Γ.hidden

/-- A live lifetime of `Γ` that is not hidden is live in `toBC(Γ)`. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.mem_toBC_live {Γ : LftCtx} {α : Lifetime}
    (hα : α ∈ Γ.live) (hαh : α ∉ Γ.hidden) : α ∈ Γ.toBC.live := by
  simp only [LftCtx.toBC, bcLftCtxRecord]
  split
  · exact Finset.mem_sdiff.mpr ⟨hα, hαh⟩
  · exact hα

/-- The live lifetimes of `toBC(Γ)` are live in `Γ`. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.toBC_live_subset (Γ : LftCtx) :
    Γ.toBC.live ⊆ Γ.live := by
  intro α hα
  simp only [LftCtx.toBC, bcLftCtxRecord] at hα
  split at hα
  · exact (Finset.mem_sdiff.mp hα).1
  · exact hα

/-- The visible live lifetimes of the caller are frozen in the callee context. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.lift_caller_frozen {Γ : LftCtx}
    (Ξ : BC.LftCtx) (σ : Lifetime → Lifetime) {α : Lifetime} (hα : α ∈ Γ.live)
    (hαh : α ∉ Γ.hidden) : α ∈ (Γ.lift Ξ σ).frozen :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (LftCtx.mem_toBC_live hα hαh))

/-- Every live lifetime of the caller is frozen or hidden in the callee context. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.lift_caller_hiddenFrozen {Γ : LftCtx}
    (Ξ : BC.LftCtx) (σ : Lifetime → Lifetime) {α : Lifetime} (hα : α ∈ Γ.live) :
    α ∈ (Γ.lift Ξ σ).hiddenFrozen.frozen := by
  by_cases hαh : α ∈ Γ.hidden
  · exact Finset.mem_union_right _ hαh
  · exact Finset.mem_union_left _ (LftCtx.lift_caller_frozen Ξ σ hα hαh)

/-- The callee context and `liftContext Γ Ξ σ` have the same live lifetimes and
    constraints (they differ in the frozen lifetimes only). -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.lift_ctxLe (Γ : LftCtx) (Ξ : BC.LftCtx)
    (σ : Lifetime → Lifetime) : BC.Ctx.Le (liftContext Γ Ξ σ) (Γ.lift Ξ σ).toLftCtx :=
  ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩

/-- A morphism into `liftContext Γ Ξ σ` is a morphism into the callee context. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.lift_morphism {Γ : LftCtx} {Ξ Ξ₀ : BC.LftCtx}
    {σ : Lifetime → Lifetime} {f : Option Lifetime → Option Lifetime}
    (h : FrozenForget.LftMorphism f Ξ₀ (liftContext Γ Ξ σ)) :
    FrozenForget.LftMorphism f Ξ₀ (Γ.lift Ξ σ).toLftCtx := by
  refine ⟨h.empty, fun hl => (LftCtx.lift_ctxLe Γ Ξ σ).lftLe (h.le hl), fun hd => ?_⟩
  have hd' := h.dead hd
  generalize f _ = a at hd' ⊢
  cases hd' with
  | empty => exact .empty
  | mem hn => exact .mem hn

/-- The caller's constraints hold in the callee context. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.lift_caller_constraint {Γ : LftCtx} {Ξ : BC.LftCtx}
    {σ : Lifetime → Lifetime} {c : BC.LftConstraint} (hc : c ∈ Γ.constraints) :
    c ∈ (Γ.lift Ξ σ).constraints :=
  Finset.mem_union_left _ hc

/-- The first point of `hidden_wf` holds in the callee context when it holds in the
    caller and the instantiation avoids the caller's hidden lifetimes. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.lift_hiddenCtxWf {Γ : LftCtx} (hΓ : Γ.HiddenCtxWf)
    {σ : Lifetime → Lifetime} (hσ : ∀ α, σ α ∉ Γ.hidden) (Ξ : BC.LftCtx) :
    (Γ.lift Ξ σ).HiddenCtxWf := by
  refine ⟨fun _ hx => Finset.mem_union_left _ (hΓ.1 hx), ?_, ?_⟩
  · rw [← Finset.subset_empty]
    intro x hx
    obtain ⟨hxh, hxf⟩ := Finset.mem_inter.mp hx
    change x ∈ Γ.hidden at hxh
    rcases Finset.mem_union.mp hxf with hxf | hxf
    · rcases Finset.mem_union.mp hxf with hxf | hxf
      · exact absurd hxf (hΓ.hidden_not_toBC_live x hxh)
      · have hm : x ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hxh, hxf⟩
        rw [hΓ.2.1] at hm
        exact hm
    · change x ∈ Ξ.frozen.image σ at hxf
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hxf
      exact absurd hxh (hσ y)
  · intro a b hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact hΓ.2.2 a b hc
    · obtain ⟨c, -, he⟩ := Finset.mem_image.mp hc
      simp only [BC.LftConstraint.substLifetimes, BC.LftConstraint.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hσ _, hσ _⟩

/-- The BC view of the callee context is the BC callee context over `toBC(Γ)`. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.lift_toBC {Γ : LftCtx} (hΓ : Γ.HiddenCtxWf)
    {σ : Lifetime → Lifetime} (hσ : ∀ α, σ α ∉ Γ.hidden) (Ξ : BC.LftCtx) :
    (Γ.lift Ξ σ).toBC = liftContext Γ.toBC Ξ σ := by
  have h := LftCtx.lift_hiddenCtxWf hΓ hσ Ξ
  apply bcLftCtx_ext
  · rw [h.toBC_live]
    ext x
    change x ∈ (Γ.live ∪ Ξ.live.image σ) \ Γ.hidden ↔ x ∈ Γ.toBC.live ∪ Ξ.live.image σ
    rw [hΓ.toBC_live]
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact Or.inl ⟨h, hn⟩
      · exact Or.inr h
    · rintro (⟨h, hn⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨Or.inl h, hn⟩
      · exact ⟨Or.inr ⟨y, hy, rfl⟩, hσ y⟩
  · rw [h.toBC_frozen]
    ext x
    change x ∈ (Γ.toBC.live ∪ Γ.frozen) ∪ Ξ.frozen.image σ ↔ x ∈ Γ.toBC.live ∪ Ξ.frozen.image σ
    have hfr : Γ.frozen ⊆ Γ.toBC.live := by
      rw [hΓ.toBC_live]
      exact hΓ.record.1
    simp only [Finset.mem_union]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inl (hfr h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  · rw [h.toBC_constraints]
    change Γ.constraints ∪ _ = Γ.toBC.constraints ∪ _
    rw [hΓ.toBC_constraints]

/-- The freshness of an instantiation for `Γ` gives its freshness for the visible part
    `toBC(Γ)` of `Γ`. -/
theorem _root_.BorrowCheck.LLBCA.SubstFresh.toBC {σ : BC.Subst} {f_d : BC.FunDecl}
    {Γ : LftCtx} {αs : List Lifetime} {τs : List BC.Value} {Ω : Env}
    (h : SubstFresh σ f_d Γ αs τs Ω) : SubstFresh σ f_d (LftCtx.ofBC Γ.toBC) αs τs Ω := by
  refine ⟨h.1, fun β hβ => ⟨fun hl => (h.2 β hβ).1 ?_, (h.2 β hβ).2⟩⟩
  change σ.applyLft β ∈ Γ.toBC.live at hl
  simp only [LftCtx.toBC, bcLftCtxRecord] at hl
  split at hl
  · exact (Finset.mem_sdiff.mp hl).1
  · exact hl

/-- `freeze(Γ)` satisfies the first point of `hidden_wf` when `Γ` does. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.HiddenCtxWf.freeze {Γ : LftCtx} (hΓ : Γ.HiddenCtxWf) :
    Γ.freeze.HiddenCtxWf := by
  refine ⟨hΓ.1, ?_, hΓ.2.2⟩
  rw [← Finset.subset_empty]
  intro x hx
  obtain ⟨hxh, hxf⟩ := Finset.mem_inter.mp hx
  change x ∈ Γ.toBC.live ∪ Γ.frozen at hxf
  rcases Finset.mem_union.mp hxf with hxf | hxf
  · exact absurd hxf (hΓ.hidden_not_toBC_live x hxh)
  · have hm : x ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hxh, hxf⟩
    rw [hΓ.2.1] at hm
    exact hm

/-- The BC view of `freeze(Γ)` is BC's freeze of the BC view of `Γ`. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.freeze_toBC {Γ : LftCtx} (hΓ : Γ.HiddenCtxWf) :
    Γ.freeze.toBC = BC.LftCtx.freeze Γ.toBC := by
  have hf := hΓ.freeze
  apply bcLftCtx_ext
  · rw [hf.toBC_live]
    change Γ.live \ Γ.hidden = Γ.toBC.live
    rw [hΓ.toBC_live]
  · rw [hf.toBC_frozen]
    change Γ.toBC.live ∪ Γ.frozen = Γ.toBC.live ∪ Γ.toBC.frozen
    rw [hΓ.toBC_frozen]
  · rw [hf.toBC_constraints]
    change Γ.constraints = Γ.toBC.constraints
    rw [hΓ.toBC_constraints]

/-- An unsealed caller resumes in its own context after a call that returns with the
    caller's hidden lifetimes: `Γ ◁ Γ' = Γ`. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.retake_eq_self_of_hidden {Γ Γ' : LftCtx}
    (hΓ : Γ.HiddenCtxWf) (hH : Γ'.hidden = Γ.hidden) (hseal : Γ.sealed = false) :
    Γ.retake Γ' = Γ := by
  have hl : (Γ.live \ Γ.hidden) ∪ Γ.hidden = Γ.live := Finset.sdiff_union_of_subset hΓ.1
  obtain ⟨Γb, H, sl⟩ := Γ
  simp only at hseal hH hl
  subst hseal
  have hrec : Γb.frozen ⊆ Γb.live ∧
      ∀ c ∈ Γb.constraints, c.shorter ∈ Γb.live ∧ c.longer ∈ Γb.live :=
    ⟨Γb.frozenLive, Γb.liveValid⟩
  simp only [LftCtx.retake, hH, hl, bcLftCtxRecord, dif_pos hrec]

/-- `freeze(Γ)` and the initial callee context are equivalent when the instantiated
    signature context holds in `toBC(Γ)`. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.freeze_lift_equiv {Γ : LftCtx} (hΓ : Γ.HiddenCtxWf)
    {Ξ : BC.LftCtx} {σ : Lifetime → Lifetime} (hσ : ∀ α, σ α ∉ Γ.hidden)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ.toBC (σ α))
    (hconstraints : ∀ c ∈ Ξ.constraints,
      BC.LftLe Γ.toBC (some (σ c.shorter)) (some (σ c.longer))) :
    Γ.freeze.Le (Γ.lift Ξ σ) ∧ (Γ.lift Ξ σ).Le Γ.freeze := by
  have hf := hΓ.freeze
  have hl := LftCtx.lift_hiddenCtxWf hΓ hσ Ξ
  obtain ⟨h₁, h₂⟩ := liftContext_initial_equiv (Γ := Γ.toBC) hlive hconstraints
  rw [← LftCtx.freeze_toBC hΓ, ← LftCtx.lift_toBC hΓ hσ Ξ] at h₁ h₂
  exact ⟨LftCtx.le_of_toBC_le hf hl rfl h₁, LftCtx.le_of_toBC_le hl hf rfl h₂⟩

/-! ### Contexts differing only in their frozen lifetimes

The callee context `Γ.lift Ξ σ` and `liftContext Γ Ξ σ` have the same live lifetimes and
constraints; they differ in the frozen caller lifetimes only (the hidden ones). The BC
judgements of lifetime ending, endability, subtyping and forgettability do not read the
frozen lifetimes. -/

/-- Two BC lifetime contexts with the same live lifetimes and constraints. Proof-only. -/
def SameLive (Γ Γ' : BC.LftCtx) : Prop :=
  Γ.live = Γ'.live ∧ Γ.constraints = Γ'.constraints

theorem SameLive.symm {Γ Γ' : BC.LftCtx} (h : SameLive Γ Γ') : SameLive Γ' Γ :=
  ⟨h.1.symm, h.2.symm⟩

theorem SameLive.live {Γ Γ' : BC.LftCtx} (h : SameLive Γ Γ') {x : Lifetime} :
    BC.LftLive Γ x ↔ BC.LftLive Γ' x := by
  unfold BC.LftLive
  rw [h.1]

theorem SameLive.ctxLe {Γ Γ' : BC.LftCtx} (h : SameLive Γ Γ') : BC.Ctx.Le Γ Γ' :=
  ⟨fun _ hc => .assum (h.2 ▸ hc), fun _ hn => .mem (fun hl => hn (h.live.mpr hl))⟩

theorem SameLive.lftLe {Γ Γ' : BC.LftCtx} (h : SameLive Γ Γ') {a b : Option Lifetime} :
    BC.LftLe Γ a b ↔ BC.LftLe Γ' a b :=
  ⟨fun hl => h.ctxLe.lftLe hl, fun hl => h.symm.ctxLe.lftLe hl⟩

theorem SameLive.lftDead {Γ Γ' : BC.LftCtx} (h : SameLive Γ Γ') {a : Option Lifetime}
    (hd : BC.LftDead Γ a) : BC.LftDead Γ' a := by
  cases hd with
  | empty => exact .empty
  | mem hn => exact .mem (fun hl => hn (h.live.mpr hl))

theorem SameLive.killSet {Γ Γ' : BC.LftCtx} (h : SameLive Γ Γ') (Alpha : Finset Lifetime) :
    SameLive (Γ.killSet Alpha) (Γ'.killSet Alpha) := by
  refine ⟨?_, ?_⟩
  · ext β
    simp only [BC.LftCtx.killSet, Finset.mem_filter, h.1, h.lftLe]
  · ext c
    simp only [BC.LftCtx.killSet, Finset.mem_filter, h.2, h.lftLe]

theorem SameLive.endable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    (h : SameLive Γ Γ') {τ : BC.Value} (he : τ.Endable D Δ Γ) : τ.Endable D Δ Γ' := by
  induction he with
  | lit hv => exact .lit hv
  | var hv => exact .var hv
  | tuple hv _ ih => exact .tuple hv ih
  | mutBorrow hv hs _ ih =>
      exact .mutBorrow hv (fun hd => (hs (h.symm.lftDead hd)).mono h.ctxLe) ih
  | shrBorrow hv => exact .shrBorrow hv
  | mutLoan hv _ ih => exact .mutLoan hv ih
  | shrLoan hv _ ih => exact .shrLoan hv ih
  | resBorrow hv _ hs ih =>
      exact .resBorrow hv ih (fun hd => (hs (h.symm.lftDead hd)).mono h.ctxLe)
  | resLoan hv _ _ hs ihc ihf =>
      exact .resLoan hv ihc ihf (fun hd => (hs (h.symm.lftDead hd)).mono h.ctxLe)
  | box hv _ ih => exact .box hv ih
  | bot hv => exact .bot hv
  | fnPtr hv => exact .fnPtr hv
  | adtPending hv hT hp hf =>
      obtain ⟨i, hi, hd⟩ := hp
      exact .adtPending hv hT ⟨i, hi, h.lftDead hd⟩ (hf.mono h.ctxLe)
  | adt hv hT hp _ ih =>
      refine .adt hv hT (fun ⟨i, hi, hd⟩ => hp ⟨i, hi, h.symm.lftDead hd⟩) ih
  | cons hv _ ih => exact .cons hv ih
  | symbolic hv => exact .symbolic hv
  | ifThenElse hv _ _ ih₀ ih₁ => exact .ifThenElse hv ih₀ ih₁

theorem SameLive.envEndable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    (h : SameLive Γ Γ') {Ω : BC.Env} (he : BC.Endable D Δ Γ Ω) : BC.Endable D Δ Γ' Ω :=
  fun p hp => h.endable (he p hp)

theorem SameLive.envEndLifetimes {D : BC.DeclCtx} {Γ Γ' : BC.LftCtx}
    (h : SameLive Γ Γ') {Ω Ω' : BC.Env} (he : BC.Env.EndLifetimes D Γ Ω Ω') :
    BC.Env.EndLifetimes D Γ' Ω Ω' :=
  he.imp fun p p' hp => ⟨hp.1, BC.Value.EndLifetimes.congr_agree p.2 hp.2
    (fun x _ => by rw [h.1])⟩

theorem SameLive.noOutliveFrozen {Γ Γ' : BC.LftCtx} (h : SameLive Γ Γ')
    (hf : Γ'.frozen ⊆ Γ.frozen) {Alpha : Finset Lifetime}
    (hg : BC.NoOutliveFrozen Γ Alpha) : BC.NoOutliveFrozen Γ' Alpha := by
  rintro ⟨α, hα, hd⟩
  exact hg ⟨α, hf hα, (h.killSet Alpha).symm.lftDead hd⟩

theorem SameLive.envSubtype {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    (h : SameLive Γ Γ') {Ω Ω' : BC.Env} (hs : BC.EnvSubtype D Δ Γ Ω Ω') :
    BC.EnvSubtype D Δ Γ' Ω Ω' :=
  hs.imp fun _ _ hp => ⟨hp.1, hp.2.mono h.ctxLe⟩

theorem SameLive.allValid {Γ Γ' : BC.LftCtx} (h : SameLive Γ Γ') {τ : BC.Value}
    (hv : τ.AllValidLifetimes Γ) : τ.AllValidLifetimes Γ' :=
  BC.Value.AllValidLifetimes.monoLive (fun _ hl => h.live.mp hl) hv

/-- The callee context has the live lifetimes and constraints of `liftContext Γ Ξ σ`. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.lift_sameLive (Γ : LftCtx) (Ξ : BC.LftCtx)
    (σ : Lifetime → Lifetime) : SameLive (liftContext Γ Ξ σ) (Γ.lift Ξ σ).toLftCtx :=
  ⟨rfl, rfl⟩

/-- The frozen lifetimes of the callee context are frozen in `liftContext Γ Ξ σ`. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.lift_frozen_sub (Γ : LftCtx) (Ξ : BC.LftCtx)
    (σ : Lifetime → Lifetime) : (Γ.lift Ξ σ).frozen ⊆ (liftContext Γ Ξ σ).frozen := by
  intro α hα
  rcases Finset.mem_union.mp hα with hα | hα
  · exact Finset.mem_union_left _ (Γ.freeze.frozenLive hα)
  · exact Finset.mem_union_right _ hα

/-! ### The callee context under the context operations of reorganizations -/

/-- The caller satisfies the first point of `hidden_wf` when the callee context does
    and the caller's hidden lifetimes are live. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.HiddenCtxWf.of_lift {Γ : LftCtx} {Ξ : BC.LftCtx}
    {σ : Lifetime → Lifetime} (h : (Γ.lift Ξ σ).HiddenCtxWf) (hΓh : Γ.hidden ⊆ Γ.live) :
    Γ.HiddenCtxWf := by
  refine ⟨hΓh, ?_, fun a b hc => h.2.2 a b (LftCtx.lift_caller_constraint hc)⟩
  rw [← Finset.subset_empty]
  intro x hx
  obtain ⟨hxh, hxf⟩ := Finset.mem_inter.mp hx
  have hm : x ∈ (Γ.lift Ξ σ).hidden ∩ (Γ.lift Ξ σ).frozen :=
    Finset.mem_inter.mpr ⟨hxh, Finset.mem_union_left _ (Finset.mem_union_right _ hxf)⟩
  rw [h.2.1] at hm
  exact hm

theorem _root_.BorrowCheck.LLBCA.LftCtx.lift_addLive (Γ : LftCtx) (Ξ : BC.LftCtx)
    (σ : Lifetime → Lifetime) (α : Lifetime) :
    Γ.lift (Ξ.addLive α) σ = (Γ.lift Ξ σ).addLive (σ α) := by
  have hb : (Γ.lift (Ξ.addLive α) σ).toLftCtx = ((Γ.lift Ξ σ).addLive (σ α)).toLftCtx := by
    apply BC.LftCtx.ext
    · change Γ.live ∪ (insert α Ξ.live).image σ = insert (σ α) (Γ.live ∪ Ξ.live.image σ)
      rw [Finset.image_insert, Finset.union_insert]
    · rfl
    · rfl
  change LftCtx.mk (Γ.lift (Ξ.addLive α) σ).toLftCtx Γ.hidden false =
    LftCtx.mk ((Γ.lift Ξ σ).addLive (σ α)).toLftCtx Γ.hidden false
  rw [hb]

theorem _root_.BorrowCheck.LLBCA.LftCtx.lift_addConstraint (Γ : LftCtx) (Ξ : BC.LftCtx)
    (σ : Lifetime → Lifetime) (α β : Lifetime) (hα : α ∈ Ξ.live) (hβ : β ∈ Ξ.live)
    (hα' : BC.LftLive (Γ.lift Ξ σ).toBC (σ α)) (hβ' : BC.LftLive (Γ.lift Ξ σ).toBC (σ β)) :
    Γ.lift (Ξ.addConstraint ⟨α, β⟩ hα hβ) σ =
      (Γ.lift Ξ σ).addConstraint ⟨σ α, σ β⟩ hα' hβ' := by
  have hb : (Γ.lift (Ξ.addConstraint ⟨α, β⟩ hα hβ) σ).toLftCtx =
      ((Γ.lift Ξ σ).addConstraint ⟨σ α, σ β⟩ hα' hβ').toLftCtx := by
    apply BC.LftCtx.ext
    · rfl
    · rfl
    · simp [LftCtx.lift, LftCtx.addConstraint, BC.LftCtx.substLifetimes,
        BC.LftCtx.addConstraint, BC.LftConstraint.substLifetimes]
  change LftCtx.mk (Γ.lift (Ξ.addConstraint ⟨α, β⟩ hα hβ) σ).toLftCtx Γ.hidden false =
    LftCtx.mk ((Γ.lift Ξ σ).addConstraint ⟨σ α, σ β⟩ hα' hβ').toLftCtx Γ.hidden false
  rw [hb]

/-- Inclusion of callee contexts follows from the inclusion of the corresponding
    `liftContext`s and of the frozen sets of the source contexts. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.lift_le {Γ : LftCtx} {Ξ Ξ' : BC.LftCtx}
    {σ : Lifetime → Lifetime} (h : (liftContext Γ Ξ σ).Le (liftContext Γ Ξ' σ))
    (hf : Ξ.frozen ⊆ Ξ'.frozen) : (Γ.lift Ξ σ).Le (Γ.lift Ξ' σ) := by
  refine ⟨⟨h.1, fun α hα => ?_, fun a b hab => ?_⟩, rfl⟩
  · rcases Finset.mem_union.mp hα with hα | hα
    · exact Finset.mem_union_left _ hα
    · exact Finset.mem_union_right _ (Finset.image_subset_image hf hα)
  · exact (LftCtx.lift_sameLive Γ Ξ' σ).ctxLe.lftLe
      (h.2.2 a b ((LftCtx.lift_sameLive Γ Ξ σ).symm.ctxLe.lftLe hab))

/-- Ending callee lifetimes in the callee context, from the corresponding equation for
    `liftContext`. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.lift_killSet {Γ : LftCtx} {Ξ Ξ' : BC.LftCtx}
    {σ : Lifetime → Lifetime} {B : Finset Lifetime} (hσ : ∀ α, σ α ∉ Γ.hidden)
    (hL : (liftContext Γ Ξ σ).killSet B = liftContext Γ Ξ' σ)
    (hkeep : Γ.hidden ⊆ ((Γ.lift Ξ σ).toLftCtx.killSet B).live) :
    (Γ.lift Ξ σ).killSet B = Γ.lift Ξ' σ := by
  have hS := (LftCtx.lift_sameLive Γ Ξ σ).killSet B
  have hP : ∀ x, (¬ ∃ α ∈ B, BC.LftLe (Γ.lift Ξ σ).toLftCtx (some x) (some α)) ↔
      (¬ ∃ α ∈ B, BC.LftLe (liftContext Γ Ξ σ) (some x) (some α)) := by
    intro x
    simp only [(LftCtx.lift_sameLive Γ Ξ σ).lftLe]
  have hLf : ∀ x, (x ∈ (liftContext Γ Ξ σ).frozen ∧
      ¬ ∃ α ∈ B, BC.LftLe (liftContext Γ Ξ σ) (some x) (some α)) ↔
      x ∈ Γ.live ∨ x ∈ Ξ'.frozen.image σ := by
    intro x
    have h := Finset.ext_iff.mp (congrArg BC.LftCtx.frozen hL) x
    simp only [BC.LftCtx.killSet, Finset.mem_filter] at h
    exact h.trans Finset.mem_union
  have hvis : ∀ x, x ∈ Γ.live → x ∈ Ξ.frozen.image σ ∪ Ξ'.frozen.image σ →
      x ∈ Γ.freeze.frozen := by
    intro x hx hm
    have hxh : x ∉ Γ.hidden := by
      rcases Finset.mem_union.mp hm with hm | hm
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hm
        exact hσ y
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hm
        exact hσ y
    exact Finset.mem_union_left _ (LftCtx.mem_toBC_live hx hxh)
  have hb : ((Γ.lift Ξ σ).toLftCtx.killSet B) = (Γ.lift Ξ' σ).toLftCtx := by
    apply BC.LftCtx.ext
    · rw [← hS.1, hL]
      rfl
    · ext x
      show x ∈ ((Γ.lift Ξ σ).toLftCtx.killSet B).frozen ↔ x ∈ (Γ.lift Ξ' σ).frozen
      simp only [BC.LftCtx.killSet, Finset.mem_filter]
      change _ ↔ x ∈ Γ.freeze.frozen ∪ Ξ'.frozen.image σ
      rw [hP x, Finset.mem_union]
      constructor
      · rintro ⟨hx, hp⟩
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Or.inl hx
        · rcases (hLf x).mp ⟨Finset.mem_union_right _ hx, hp⟩ with hl | hl
          · exact Or.inl (hvis x hl (Finset.mem_union_left _ hx))
          · exact Or.inr hl
      · rintro (hx | hx)
        · have hl : x ∈ Γ.live := Γ.freeze.frozenLive hx
          exact ⟨Finset.mem_union_left _ hx, ((hLf x).mpr (Or.inl hl)).2⟩
        · obtain ⟨hm, hp⟩ := (hLf x).mpr (Or.inr hx)
          refine ⟨?_, hp⟩
          rcases Finset.mem_union.mp hm with hm | hm
          · exact Finset.mem_union_left _ (hvis x hm (Finset.mem_union_right _ hx))
          · exact Finset.mem_union_right _ hm
    · rw [← hS.2, hL]
      rfl
  have hh : Γ.hidden ∩ ((Γ.lift Ξ σ).toLftCtx.killSet B).live = Γ.hidden :=
    Finset.inter_eq_left.mpr hkeep
  change LftCtx.mk ((Γ.lift Ξ σ).toLftCtx.killSet B)
      (Γ.hidden ∩ ((Γ.lift Ξ σ).toLftCtx.killSet B).live) false =
    LftCtx.mk (Γ.lift Ξ' σ).toLftCtx Γ.hidden false
  rw [hh, hb]

end BorrowCheck.LLBCA.Call

end
