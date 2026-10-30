/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.ConeWeakening — one-way transport of the simulation
  invariant along a weakening of the lifetime context which kills nothing, keeps the hidden
  lifetimes and gives them no new upper bound (Lean-only simulation structure).

  The mutual-weakening transport `Env.SimInvariant.mono` does not apply when the target context
  entails new orderings between lifetimes which are not hidden (a loop context, an added
  constraint). The one-way transport takes `hidden_constraints_valid` and `shc_closed` at the
  target as hypotheses; the latter is obtained by saturating the target
  (`LftCtx.exists_hiddenSaturated`, `ShcClosed.of_saturated`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Saturate

@[expose] public section

namespace BorrowCheck.LLBCA

theorem ConeOn.trans {E : Finset Lifetime} {Γ₁ Γ₂ Γ₃ : BC.LftCtx} (h₁₂ : ConeOn E Γ₁ Γ₂)
    (h₂₃ : ConeOn E Γ₂ Γ₃) : ConeOn E Γ₁ Γ₃ :=
  fun γ hγ δ hδ => h₁₂ γ hγ δ (h₂₃ γ hγ δ hδ)

/-- A weakening with the same hidden lifetimes whose hidden constraints are hidden constraints
    of the source gives the hidden lifetimes no new upper bound: a derivation from a hidden
    lifetime only crosses hidden constraints (`LftCtx.hiddenConstraints`; a hidden lifetime is
    live). -/
theorem LftCtx.coneOn_of_hconstraints {Γ Γ' : LftCtx} (hh : Γ'.hidden = Γ.hidden)
    (hhc : Γ'.hconstraints ⊆ Γ.hconstraints) : ConeOn Γ.hidden Γ Γ' := by
  have key : ∀ {x y : Option Lifetime}, BC.LftLe Γ' x y → ∀ a, x = some a → a ∈ Γ.hidden →
      BC.LftLe Γ x y ∧ ∃ b, y = some b ∧ b ∈ Γ.hidden := by
    intro x y hxy
    induction hxy with
    | refl heq =>
        intro a hx ha
        exact ⟨.refl heq, a, heq ▸ hx, ha⟩
    | assum hc =>
        intro a hx ha
        cases hx
        rename_i a b
        have hb : b ∈ Γ'.hidden := Γ'.hiddenConstraints _ hc (by rw [hh]; exact ha)
        have hc' : (⟨a, b⟩ : BC.LftConstraint) ∈ Γ.hconstraints :=
          hhc (Finset.mem_filter.mpr ⟨hc, hb⟩)
        exact ⟨.assum (Finset.mem_filter.mp hc').1, b, rfl, by rw [← hh]; exact hb⟩
    | trans _ _ ih₁ ih₂ =>
        intro a hx ha
        obtain ⟨h₁, b, hb, hbh⟩ := ih₁ a hx ha
        obtain ⟨h₂, c, hc, hch⟩ := ih₂ b hb hbh
        exact ⟨.trans h₁ h₂, c, hc, hch⟩
    | deadLe hd =>
        intro a hx ha
        subst hx
        cases hd with
        | mem hn => exact absurd (Γ'.hiddenLive (by rw [hh]; exact ha)) hn
  intro γ hγ δ hδ
  exact (key hδ γ rfl hγ).1

/-- Under the cone condition on the hidden lifetimes, a crossing reaches in `Γ'` the mode it
    reaches in `Γ`, or `shared-exists` of a lifetime which is not hidden where `Γ` reaches
    `shared-strict`, or `shared-exists(ρ)` where `Γ` reaches `shared-exists(γ)` and
    `Γ' ⊢ ρ ≤ γ`. -/
theorem ConeOn.crossWeaken {Γ Γ' : LftCtx} (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hcone : ConeOn Γ.hidden Γ Γ') : LftCtx.CrossWeaken True Γ Γ' := by
  intro ρ γ
  simp only [BC.ExtSubtypeMode.cross]
  by_cases h₁ : BC.LftLe Γ ρ γ
  case pos =>
    left
    rw [if_pos h₁, if_pos (hΓΓ'.lftLe h₁)]
  case neg =>
    rw [if_neg h₁]
    by_cases h₂ : BC.LftLe Γ γ ρ
    case pos =>
      rw [if_pos h₂]
      by_cases h₁' : BC.LftLe Γ' ρ γ
      case pos =>
        right
        right
        rw [if_pos h₁']
        exact ⟨trivial, rfl, rfl, h₁'⟩
      case neg =>
        left
        rw [if_neg h₁', if_pos (hΓΓ'.lftLe h₂)]
    case neg =>
      rw [if_neg h₂]
      cases ρ with
      | none => exact absurd (BC.LftLe.deadLe BC.LftDead.empty) h₁
      | some ρ₀ =>
          by_cases h₁' : BC.LftLe Γ' (some ρ₀) γ
          case pos =>
            right
            left
            rw [if_pos h₁']
            have hnh : ρ₀ ∉ Γ.hidden := fun hh => h₁ (hcone ρ₀ hh γ h₁')
            exact ⟨rfl, ρ₀, ρ₀, rfl, rfl, hnh, .refl rfl, h₁'⟩
          case neg =>
            rw [if_neg h₁']
            cases γ with
            | none => exact absurd (BC.LftLe.deadLe BC.LftDead.empty) h₂
            | some g =>
                by_cases h₂' : BC.LftLe Γ' (some g) (some ρ₀)
                case pos =>
                  right
                  left
                  rw [if_pos h₂']
                  have hnh : g ∉ Γ.hidden := fun hh => h₂ (hcone g hh _ h₂')
                  exact ⟨rfl, ρ₀, g, rfl, rfl, hnh, h₂', .refl rfl⟩
                case neg =>
                  left
                  rw [if_neg h₂']

/-- Lean-only: `Γ` extended by the orderings `λ ≤ η` entailed by `Γ'`, from a live lifetime `λ`
    which is not hidden to a hidden lifetime `η` (a hidden extension of `Γ`). Proof-only. -/
noncomputable def LftCtx.addHiddenFacts (Γ : LftCtx) (Γ' : BC.LftCtx) : LftCtx := by
  classical
  exact
    { live := Γ.live
      frozen := Γ.frozen
      constraints := Γ.constraints ∪ (((Γ.live \ Γ.hidden) ×ˢ Γ.hidden).filter
          (fun p => BC.LftLe Γ' (some p.1) (some p.2))).image
          (fun p => (⟨p.1, p.2⟩ : BC.LftConstraint))
      frozenLive := Γ.frozenLive
      liveValid := by
        intro c hc
        rcases Finset.mem_union.mp hc with hc | hc
        case inl => exact Γ.liveValid c hc
        case inr =>
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨hp, -⟩ := Finset.mem_filter.mp hp
          obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
          exact ⟨(Finset.mem_sdiff.mp h₁).1, Γ.hiddenLive h₂⟩
      hidden := Γ.hidden
      hiddenLive := Γ.hiddenLive
      hiddenFrozen := Γ.hiddenFrozen
      hiddenConstraints := by
        intro c hc hs
        rcases Finset.mem_union.mp hc with hc | hc
        case inl => exact Γ.hiddenConstraints c hc hs
        case inr =>
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨hp, -⟩ := Finset.mem_filter.mp hp
          obtain ⟨h₁, -⟩ := Finset.mem_product.mp hp
          exact absurd hs (Finset.mem_sdiff.mp h₁).2 }

theorem LftCtx.addHiddenFacts_constraints (Γ : LftCtx) (Γ' : BC.LftCtx) (c : BC.LftConstraint) :
    c ∈ (Γ.addHiddenFacts Γ').constraints ↔ c ∈ Γ.constraints ∨
      (c.shorter ∈ Γ.live ∧ c.shorter ∉ Γ.hidden ∧ c.longer ∈ Γ.hidden ∧
        BC.LftLe Γ' (some c.shorter) (some c.longer)) := by
  classical
  simp only [LftCtx.addHiddenFacts]
  constructor
  · intro hc
    rcases Finset.mem_union.mp hc with hc | hc
    case inl => exact Or.inl hc
    case inr =>
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hp, hle⟩ := Finset.mem_filter.mp hp
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
      exact Or.inr ⟨(Finset.mem_sdiff.mp h₁).1, (Finset.mem_sdiff.mp h₁).2, h₂, hle⟩
  · rintro (hc | ⟨hl, hnh, hh, hle⟩)
    · exact Finset.mem_union_left _ hc
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(c.shorter, c.longer), ?_, rfl⟩)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hl, hnh⟩, hh⟩, hle⟩

theorem LftCtx.addHiddenFacts_hiddenExt (Γ : LftCtx) (Γ' : BC.LftCtx) :
    Γ.HiddenExt (Γ.addHiddenFacts Γ') := by
  refine ⟨rfl, rfl, rfl, fun c hc => (Γ.addHiddenFacts_constraints Γ' c).mpr (Or.inl hc), ?_⟩
  intro c hc hn
  rcases (Γ.addHiddenFacts_constraints Γ' c).mp hc with hc | ⟨-, hnh, hh, -⟩
  case inl => exact absurd hc hn
  case inr => exact ⟨hnh, hh⟩

/-- The added orderings are entailed by `Γ'`. -/
theorem LftCtx.addHiddenFacts_ctxLe {Γ : LftCtx} {Γ' : BC.LftCtx} (hle : BC.Ctx.Le Γ Γ') :
    BC.Ctx.Le (Γ.addHiddenFacts Γ') Γ' := by
  refine ⟨?_, fun x hx => hle.2 x hx⟩
  intro c hc
  rcases (Γ.addHiddenFacts_constraints Γ' c).mp hc with hc | ⟨-, -, -, hle'⟩
  case inl => exact hle.1 c hc
  case inr => exact hle'

/-- A saturation hypothesis at `Γ'` gives the one at `Γ.addHiddenFacts Γ'`, for a value whose
    hidden lifetimes are hidden: the hidden constraints it records are orderings `λ ≤ η` from a
    lifetime `λ` which is not hidden to a hidden `η`. -/
theorem Value.PlainSatBelow.addHiddenFacts {Γ : LftCtx} {Γ' : LftCtx} {ρ : Lifetime} {v : Value}
    (hle : BC.Ctx.Le (Γ.addHiddenFacts Γ'.toLftCtx) Γ') (hvH : ∀ x ∈ v.hiddenOf, x ∈ Γ.hidden)
    (hρ : ρ ∉ Γ.hidden) (h : Value.PlainSatBelow Γ' ρ v) :
    Value.PlainSatBelow (Γ.addHiddenFacts Γ'.toLftCtx) ρ v := by
  intro lam η P hlam hadt hP hE
  have h' := h lam η P (hle.lftLe hlam) hadt (ShcPath.mono hle hP) hE
  have hnh : lam ∉ Γ.hidden := LftCtx.not_hidden_of_le (Γ := Γ.addHiddenFacts Γ'.toLftCtx) hlam hρ
  obtain ⟨T, n, cons, αs?, τs, vs, ηs, hr, hη⟩ := hadt
  have hηH : η ∈ Γ.hidden := by
    apply hvH
    apply Multiset.mem_of_le hr.hiddenOf_le
    apply Multiset.mem_add.mpr
    left
    show η ∈ (Value.adt T n cons αs? τs vs ηs).hiddenAdt
    simp only [Value.hiddenAdt, Finset.mem_union, List.mem_toFinset]
    right
    exact hη
  by_cases hl : lam ∈ Γ.live
  case pos =>
    exact .assum ((Γ.addHiddenFacts_constraints Γ'.toLftCtx ⟨lam, η⟩).mpr
      (Or.inr ⟨hl, hnh, hηH, h'⟩))
  case neg => exact .deadLe (.mem hl)

/-- Lean-only: the bounded shared views up to saturation (in `shared-exists(α₀)`, `α₀` below the
    bounds, of a value whose hidden lifetimes are hidden) are kept by a one-way weakening which
    kills nothing and gives the hidden lifetimes no new upper bound. For an extension `Γ'` of
    `Γ₁` by new hidden facts, the view is taken at `Γ` extended by the orderings `λ ≤ η` (`λ` not
    hidden, `η` hidden) of `Γ'` (`LftCtx.addHiddenFacts`), a hidden extension of `Γ` at which the
    saturation hypotheses of `Γ'` hold; it is then carried to `Γ'` by
    `SharedSubtypeVTB.mono_gen` under the cone condition (`ConeOn.crossWeaken`). -/
theorem SharedSubtypeVTB.UpToSat.mono_cone {U : List (Option Lifetime)} {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ Γ₁ : LftCtx} {α₀ : Lifetime} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (h : SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some α₀)) v τ)
    (hle : BC.Ctx.Le Γ Γ₁) (hcone : ConeOn Γ.hidden Γ Γ₁) (hh : Γ₁.hidden = Γ.hidden)
    (hαU : ∀ u ∈ U, BC.LftLe Γ (some α₀) u) (hvH : ∀ x ∈ v.hiddenOf, x ∈ Γ.hidden) :
    SharedSubtypeVTB.UpToSat U D Δ Γ₁ (.sharedExists (some α₀)) v τ := by
  intro hw Γ' hle' hnew hsat hsatU
  rw [hh] at hsat hsatU
  have hext := Γ.addHiddenFacts_hiddenExt Γ'.toLftCtx
  have hle₂ : BC.Ctx.Le (Γ.addHiddenFacts Γ'.toLftCtx) Γ' :=
    LftCtx.addHiddenFacts_ctxLe (hle.trans hle')
  have hcone₂ : ConeOn Γ.hidden (Γ.addHiddenFacts Γ'.toLftCtx) Γ' := by
    intro γ hγ δ hδ
    rcases hnew (some γ) δ hδ with h₁ | ⟨⟨x, hx, hxh⟩, -⟩
    case inl => exact hext.ctxLe.lftLe (hcone γ hγ δ h₁)
    case inr =>
      cases hx
      exact absurd (hh ▸ hγ) hxh
  have hsat₂ : Value.SatBelow (Γ.addHiddenFacts Γ'.toLftCtx) Γ.hidden
      (.sharedExists (some α₀)) v := by
    intro a ρ hm hρ hρa
    exact (hsat a ρ hm hρ (hle₂.lftLe hρa)).addHiddenFacts hle₂ hvH hρ
  have hsatU₂ : Value.SatBelowBound (Γ.addHiddenFacts Γ'.toLftCtx) Γ.hidden U v := by
    intro ρ hρ hρU
    exact (hsatU ρ hρ (fun u hu => hle₂.lftLe (hρU u hu))).addHiddenFacts hle₂ hvH hρ
  have hview := h hw _ hext.ctxLe hext.newHiddenFacts hsat₂ hsatU₂
  refine hview.mono_gen hD (BC.ExtSubtypeMode.isShared_sharedExists _) hle₂
    (ConeOn.crossWeaken hle₂ hcone₂) ?_ hw hsat.toSatBelowMode hsatU.toSatBelowModes
  intro _ ρ hm u hu
  cases hm
  exact hext.ctxLe.lftLe (hαU u hu)

/-- **One-way transport of the full invariant** along a weakening which kills nothing, keeps
    the hidden lifetimes and gives them no new upper bound, given `hidden_constraints_valid`
    and `shc_closed` at the target (the counterpart of `Env.SimInvariant.mono` without the
    reverse weakening). -/
theorem Env.SimInvariant.mono_cone {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {held : List Value} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hcone : ConeOn Γ.hidden Γ Γ')
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) (hhidden : Γ'.hidden = Γ.hidden)
    (hDeadBack : ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    (htyVarsFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ')
    (htyVarsForget : ∀ {name : String},
      TyVarForget Δ name →
      ∃ τ, Δ.types name = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty Γ'.frozenOnly ∅ false τ)
    (hhcv : HiddenConstraintsValid Γ' (Env.consAnonList held Ω))
    (hshc : ShcClosed Γ' (Env.consAnonList held Ω))
    (h : Env.SimInvariant D Δ Γ held Ω) : Env.SimInvariant D Δ Γ' held Ω := by
  have hD := h.core.wellFormedAndLive.declsWf
  have hwfΓ := h.core.wellFormedAndLive
  have hH : (Env.consAnonList held Ω).hiddenOf.toFinset ⊆ Γ.hidden := h.hiddenWf.2.1.2.2
  have hanon : Env.AnonDroppable D Δ Γ' Ω := by
    intro b v hmem hb
    have hmem' : (b, v) ∈ (Env.consAnonList held Ω).bindings := by
      simp [Env.bindings_consAnonList, hmem]
    have hvH : ∀ x ∈ v.hiddenOf, x ∈ Γ.hidden := fun x hx =>
      hH (Multiset.mem_toFinset.mpr (Env.mem_hiddenOf_bindings.mpr ⟨(b, v), hmem', hx⟩))
    exact Forgettable.mono_cone hD (h.core.anonDroppable hmem hb) (Γ' := .ext Γ')
      ⟨rfl, rfl, rfl, hΓΓ', hcone⟩ (LftSet.Retarget.refl' _) hvH hvH
      ⟨_, _, _, hwfΓ.bindingsWf _ hmem'⟩
  refine ⟨⟨hwfΓ.mono_cone hΓΓ' hcone hfrozen hhidden.symm.subset hDeadBack hlive htyVarsFrozen
      htyVarsForget hH (fun hαU hvH hs => hs.mono_cone hD hΓΓ' hcone hhidden hαU hvH),
    hanon, Env.OuterFramesFrozen.mono hfrozen hhidden.symm.subset h.core.outerFrozen⟩,
    h.closedCycles, h.borrowDepAcyclic, h.hiddenWf.mono hhidden, hhcv,
    h.cyclicSetsCovered.mono hΓΓ' hhidden hDeadBack hlive, hshc⟩

end BorrowCheck.LLBCA

end
