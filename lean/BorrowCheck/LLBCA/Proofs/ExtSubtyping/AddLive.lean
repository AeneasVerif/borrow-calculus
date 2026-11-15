/-
  BorrowCheck.LLBCA.Proofs.ExtSubtyping.AddLive — the kill-step `τ₀ ≤ τ_c ≤_ext τ_p` of
  forgettability survives adding a fresh live lifetime `α` to the lifetime context.

  The derivations are collapsed along `α ↦ d` (`d` fresh), which renames `α` in the layout
  annotations of the endpoints only; the renamed right endpoint is absorbed by
  `LLBCA.ExtSubtype.layoutEx` and the renamed left one by plain layout subtyping. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.LayoutEx
public import BorrowCheck.BC.Proofs.HR.LayoutRename

@[expose] public section

open scoped Classical

namespace BorrowCheck.BC

variable {μ : LLBCA.ExtMode}

/-- The renaming `α ↦ d` of a fresh `α` onto a fresh `d` maps `Ξ` into `Ξ ∪ {α}`. -/
theorem LftMorph.addLive_rename {Ξ : LftCtx} {α d : Lifetime} (hα : Ξ.fresh α)
    (hd : d ∉ Ξ.live) (hdα : d ≠ α) :
    LftMorph (Option.map fun z => if z = α then d else z) Ξ (Ξ.addLive α) := by
  refine ⟨fun k hk => ?_, fun x hx => ?_, rfl, ⟨{α, d}, fun x hx => ?_⟩⟩
  · have hs := (hα.2.2 k hk).1
    have hl := (hα.2.2 k hk).2
    simp only [Option.map_some, hs, hl, if_false]
    exact .assum hk
  · simp only [Option.map_some]
    refine .mem fun hm => ?_
    simp only [LftCtx.addLive, Finset.mem_insert] at hm
    by_cases hxα : x = α
    · rw [if_pos hxα] at hm
      rcases hm with hm | hm
      · exact hdα hm
      · exact hd hm
    · rw [if_neg hxα] at hm
      rcases hm with hm | hm
      · exact hxα hm
      · exact hx hm
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    refine ⟨by simp only [Option.map_some, if_neg hx.1], fun a ha => ?_⟩
    rcases a with _ | a
    · cases ha
    · simp only [Option.map_some, Option.some.injEq] at ha
      by_cases haα : a = α
      · rw [if_pos haα] at ha
        exact absurd ha.symm hx.2
      · rw [if_neg haα] at ha
        rw [ha]

/-- **Adding a fresh live lifetime to a kill-step, up to a layout variant of the renamed left
    endpoint.** A plain step `τ₀ ≤ τ_c` followed by an extended step `τ_c ≤_ext τ_p` hiding `H`
    (live and unconstrained in `Ξ`) give, in `Ξ ∪ {α}` for a fresh `α` not mentioned by `τ_p`
    outside the layout annotations, the same two steps from any well-formed layout variant
    `τ'₀` of `τ₀[α ↦ d]` (`d` fresh), through some other intermediate type. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.addLive_killStep_layout
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ : LftCtx} {α d : Lifetime} {H : Finset Lifetime} {τ₀ τ'₀ τ_c τ_p : Value}
    (hα : Ξ.fresh α) (hH : ∀ x ∈ H, Ξ.Unconstrained x)
    (hdΞ : d ∉ Ξ.lifetimes) (hdH : d ∉ H) (hdα : d ≠ α)
    (hw₀ : τ₀.WellFormedV D Δ) (hw'₀ : τ'₀.WellFormedV D Δ)
    (hlay₀ : Value.LayoutEquivalent D τ'₀
      (τ₀.substLifetimes fun z => if z = α then d else z))
    (hwp : τ_p.WellFormedV D Δ) (hαp : α ∉ τ_p.lifetimes)
    (hsub : Subtype D Δ Ξ ∅ τ₀ τ_c)
    (hext : LLBCA.ExtSubtype μ D Δ ⟨Ξ, H, ∅, ∅⟩ ∅ .regular τ_c τ_p) :
    ∃ τ'_c, Subtype D Δ (Ξ.addLive α) ∅ τ'₀ τ'_c ∧
      LLBCA.ExtSubtype μ D Δ ⟨Ξ.addLive α, H, ∅, ∅⟩ ∅ .regular τ'_c τ_p := by
  have hdl : d ∉ Ξ.live := fun h => hdΞ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  set σ : Lifetime → Lifetime := fun z => if z = α then d else z with hσ
  have hσn : ∀ z, z ≠ α → σ z = z := fun z hz => if_neg hz
  have hHα : ∀ x ∈ H, x ≠ α := fun x hx he => hα.1 (he ▸ (hH x hx).1)
  have hm : LftMorph (Option.map σ) Ξ (Ξ.addLive α) := LftMorph.addLive_rename hα hdl hdα
  have hM : ExtMorph σ ⟨Ξ, H, ∅, ∅⟩ ⟨Ξ.addLive α, H, ∅, ∅⟩ := by
    refine ⟨hm, fun x hx => ?_, fun x hx => ?_, fun x hx => absurd hx (Finset.notMem_empty _),
      fun x hx => ?_, fun x hx => absurd hx (Finset.notMem_empty _), fun x hx y hy hxy => ?_,
      fun x hx _ => ?_, fun x hx => ?_⟩
    · exact absurd hx (Finset.notMem_empty _)
    · change σ x ∈ H at hx
      by_cases hxα : x = α
      · rw [show σ x = d from if_pos hxα] at hx
        exact absurd hx hdH
      · rw [hσn x hxα] at hx
        exact Or.inl hx
    · change x ∈ H at hx
      change σ x ∈ H
      rw [hσn x (hHα x hx)]
      exact hx
    · simp only [ExtLftCtx.exists, Finset.union_empty] at hx hy
      rwa [hσn x (hHα x hx), hσn y (hHα y hy)] at hxy
    · simp only [ExtLftCtx.exists, Finset.union_empty] at hx
      change (Ξ.addLive α).Unconstrained (σ x)
      rw [hσn x (hHα x hx)]
      exact ⟨Finset.mem_insert_of_mem (hH x hx).1, (hH x hx).2⟩
    · simp only [ExtLftCtx.exists, Finset.union_empty] at hx
      exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (hH x hx).1))
  have hwc : τ_c.WellFormedV D Δ := hext.wellFormedV_bwd hD hwp
  -- the renamed endpoints are layout variants of the original ones
  have hlay : ∀ τ : Value, τ.WellFormedV D Δ → α ∉ τ.lifetimes →
      Value.LayoutEquivalent D τ (τ.substLifetimes σ) := by
    intro τ hw hτ
    rw [Value.substLifetimes_eq_mapOpt]
    exact Value.layoutEquivalent_mapOptLifetimes hD rfl τ hw.toL hw.closed
      fun x hx => by
        simp only [Option.map_some]
        rw [hσn x fun he => hτ (he ▸ hx)]
  have hwσ : ∀ τ : Value, τ.WellFormedV D Δ → (τ.substLifetimes σ).WellFormedV D Δ := by
    intro τ hw
    rw [Value.substLifetimes_eq_mapOpt]
    refine ⟨Value.LC_mapOptLifetimes _ τ hw.closed, ?_⟩
    exact (Value.WellFormedL.mapOptLifetimes_iff hD τ _ hw.closed).mpr hw.toL
  have hext' := hext.collapses hM (Α' := ∅) (ExtMorph.alphaRel_empty _ _)
  have hpσ := hlay τ_p hwp hαp
  have hwpσ := hwσ τ_p hwp
  have htidy : ExtLftCtx.Tidy ⟨Ξ.addLive α, H, ∅, ∅⟩ := by
    refine ⟨fun x hx => ?_, fun x _ hx => absurd hx (Finset.notMem_empty _),
      fun x _ hx => absurd hx (Finset.notMem_empty _)⟩
    simp only [ExtLftCtx.exists, Finset.union_empty] at hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem (hH x hx).1)))
  obtain ⟨τ', hτ', -, hext''⟩ := (hext'.layoutEx hD).1 hpσ.symm htidy hwpσ hwp
  have hwcσ := hwσ τ_c hwc
  have hw' : τ'.WellFormedV D Δ := hext''.wellFormedV_bwd hD hwp
  refine ⟨τ', ?_, hext''⟩
  have hsub' := hsub.collapse hm
  rw [Finset.image_empty] at hsub'
  have h₀ := (hlay₀.subtypeRecCS hD .regular Δ (Ξ.addLive α) ∅ hw'₀.closed
    (hwσ τ₀ hw₀).closed hw'₀.toL (hwσ τ₀ hw₀).toL).1
  have h₁ := (hτ'.subtypeRecCS hD .regular Δ (Ξ.addLive α) ∅ hwcσ.closed hw'.closed
    hwcσ.toL hw'.toL).1
  exact Subtype.trans (Subtype.trans h₀ hsub') h₁

/-- **Adding a fresh live lifetime to a kill-step.** A plain step `τ₀ ≤ τ_c` followed by an
    extended step `τ_c ≤_ext τ_p` hiding `H` (live and unconstrained in `Ξ`) give, in
    `Ξ ∪ {α}` for a fresh `α` mentioned by neither `τ₀` nor `τ_p` outside the layout
    annotations, the same two steps through some other intermediate type. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.addLive_killStep
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ : LftCtx} {α : Lifetime} {H : Finset Lifetime} {τ₀ τ_c τ_p : Value}
    (hα : Ξ.fresh α) (hH : ∀ x ∈ H, Ξ.Unconstrained x)
    (hw₀ : τ₀.WellFormedV D Δ) (hα₀ : α ∉ τ₀.lifetimes)
    (hwp : τ_p.WellFormedV D Δ) (hαp : α ∉ τ_p.lifetimes)
    (hsub : Subtype D Δ Ξ ∅ τ₀ τ_c)
    (hext : LLBCA.ExtSubtype μ D Δ ⟨Ξ, H, ∅, ∅⟩ ∅ .regular τ_c τ_p) :
    ∃ τ'_c, Subtype D Δ (Ξ.addLive α) ∅ τ₀ τ'_c ∧
      LLBCA.ExtSubtype μ D Δ ⟨Ξ.addLive α, H, ∅, ∅⟩ ∅ .regular τ'_c τ_p := by
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset (Ξ.lifetimes ∪ H ∪ {α})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hd
  obtain ⟨⟨hdΞ, hdH⟩, hdα⟩ := hd
  have hlay : Value.LayoutEquivalent D τ₀ (τ₀.substLifetimes fun z => if z = α then d else z) := by
    rw [Value.substLifetimes_eq_mapOpt]
    exact Value.layoutEquivalent_mapOptLifetimes hD rfl τ₀ hw₀.toL hw₀.closed
      fun x hx => by
        have hxα : x ≠ α := fun he => hα₀ (he ▸ hx)
        simp only [Option.map_some, if_neg hxα]
  exact LLBCA.ExtSubtype.addLive_killStep_layout hD hα hH hdΞ hdH hdα hw₀ hw₀ hlay hwp hαp hsub
    hext

end BorrowCheck.BC

end
