/-
  BorrowCheck.LLBCA.Proofs.ExtSubtyping.HideGrow — the kill-step `τ₀ ≤ τ_c ≤_ext τ_p` of
  forgettability survives growing the hide set by lifetimes `X` that the endpoints `τ₀`,
  `τ_p` mention only in layout annotations.

  As `LLBCA.ExtSubtype.addLive_killStep`: the derivations are collapsed along `X ↦ d` (`d` fresh
  and dead), which moves `X` out of the intermediate type; the renamed right endpoint is
  absorbed by `LLBCA.ExtSubtype.layoutEx` and the renamed left one by plain layout subtyping.
  Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.AddLive

@[expose] public section

open scoped Classical

namespace BorrowCheck.BC

variable {μ : LLBCA.ExtMode}

/-- **Growing the hide set of a kill-step.** A plain step `τ₀ ≤ τ_c` followed by an extended
    step `τ_c ≤_ext τ_p` hiding `H` (live and unconstrained in `Ξ`) give the same two steps
    hiding `H ∪ X`, through some other intermediate type, when `X` is live, disjoint from
    `H`, the longer end of no constraint of `Ξ`, and mentioned by neither `τ₀` nor `τ_p`
    outside the layout annotations. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.hideGrow_killStep
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ : LftCtx} {H X : Finset Lifetime} {τ₀ τ_c τ_p : Value}
    (hH : ∀ x ∈ H, Ξ.Unconstrained x)
    (hXl : ∀ x ∈ X, x ∈ Ξ.live) (hXc : ∀ c ∈ Ξ.constraints, c.longer ∉ X)
    (hXH : ∀ x ∈ X, x ∉ H)
    (hw₀ : τ₀.WellFormedV D Δ) (hX₀ : ∀ x ∈ X, x ∉ τ₀.lifetimes)
    (hwp : τ_p.WellFormedV D Δ) (hXp : ∀ x ∈ X, x ∉ τ_p.lifetimes)
    (hsub : Subtype D Δ Ξ ∅ τ₀ τ_c)
    (hext : LLBCA.ExtSubtype μ D Δ ⟨Ξ, H, ∅, ∅⟩ ∅ .regular τ_c τ_p) :
    ∃ τ'_c, Subtype D Δ Ξ ∅ τ₀ τ'_c ∧
      LLBCA.ExtSubtype μ D Δ ⟨Ξ, H ∪ X, ∅, ∅⟩ ∅ .regular τ'_c τ_p := by
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset (Ξ.lifetimes ∪ H ∪ X)
  simp only [Finset.mem_union, not_or] at hd
  obtain ⟨⟨hdΞ, hdH⟩, hdX⟩ := hd
  set σ : Lifetime → Lifetime := fun z => if z ∈ X then d else z with hσ
  have hσX : ∀ z ∈ X, σ z = d := fun z hz => if_pos hz
  have hσn : ∀ z, z ∉ X → σ z = z := fun z hz => if_neg hz
  have hdl : ¬ LftLive Ξ d :=
    fun hl => hdΞ (Finset.mem_union_left _ (Finset.mem_union_left _ hl))
  have hσH : ∀ x ∈ H, σ x = x := fun x hx => hσn x fun hX => hXH x hX hx
  have hm : LftMorph (Option.map σ) Ξ Ξ := by
    refine ⟨fun k hk => ?_, fun x hx => ?_, rfl, ⟨insert d X, fun x hx => ?_⟩⟩
    · simp only [Option.map_some]
      rw [hσn _ (hXc k hk)]
      by_cases hs : k.shorter ∈ X
      · rw [hσX _ hs]; exact .deadLe (.mem hdl)
      · rw [hσn _ hs]; exact .assum hk
    · simp only [Option.map_some]
      by_cases hxX : x ∈ X
      · rw [hσX _ hxX]; exact .mem hdl
      · rw [hσn _ hxX]; exact .mem hx
    · simp only [Finset.mem_insert, not_or] at hx
      refine ⟨by simp only [Option.map_some, hσn _ hx.2], fun a ha => ?_⟩
      rcases a with _ | a
      · cases ha
      · simp only [Option.map_some, Option.some.injEq] at ha
        by_cases haX : a ∈ X
        · rw [hσX _ haX] at ha; exact absurd ha.symm hx.1
        · rw [hσn _ haX] at ha; rw [ha]
  have hM : ExtMorph σ ⟨Ξ, H, ∅, ∅⟩ ⟨Ξ, H ∪ X, ∅, ∅⟩ := by
    refine ⟨hm, fun x hx => absurd hx (Finset.notMem_empty _), fun x hx => ?_,
      fun x hx => absurd hx (Finset.notMem_empty _), fun x hx => ?_,
      fun x hx => absurd hx (Finset.notMem_empty _), fun x hx y hy hxy => ?_,
      fun x hx _ => ?_, fun x hx => ?_⟩
    · change σ x ∈ H ∪ X at hx
      by_cases hxX : x ∈ X
      · rw [hσX _ hxX] at hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact absurd hx hdH
        · exact absurd hx hdX
      · rw [hσn _ hxX] at hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Or.inl hx
        · exact absurd hx hxX
    · change x ∈ H at hx
      change σ x ∈ H ∪ X
      rw [hσH x hx]
      exact Finset.mem_union_left _ hx
    · simp only [ExtLftCtx.exists, Finset.union_empty] at hx hy
      rwa [hσH x hx, hσH y hy] at hxy
    · simp only [ExtLftCtx.exists, Finset.union_empty] at hx
      change Ξ.Unconstrained (σ x)
      rw [hσH x hx]
      exact hH x hx
    · simp only [ExtLftCtx.exists, Finset.union_empty] at hx
      exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (hH x hx).1))
  have hwc : τ_c.WellFormedV D Δ := hext.wellFormedV_bwd hD hwp
  have hlay : ∀ τ : Value, τ.WellFormedV D Δ → (∀ x ∈ X, x ∉ τ.lifetimes) →
      Value.LayoutEquivalent D τ (τ.substLifetimes σ) := by
    intro τ hw hτ
    rw [Value.substLifetimes_eq_mapOpt]
    exact Value.layoutEquivalent_mapOptLifetimes hD rfl τ hw.toL hw.closed
      fun x hx => by
        simp only [Option.map_some]
        rw [hσn x fun hX => hτ x hX hx]
  have hwσ : ∀ τ : Value, τ.WellFormedV D Δ → (τ.substLifetimes σ).WellFormedV D Δ := by
    intro τ hw
    rw [Value.substLifetimes_eq_mapOpt]
    refine ⟨Value.LC_mapOptLifetimes _ τ hw.closed, ?_⟩
    exact (Value.WellFormedL.mapOptLifetimes_iff hD τ _ hw.closed).mpr hw.toL
  have hext' := hext.collapses hM (Α' := ∅) (ExtMorph.alphaRel_empty _ _)
  have hpσ := hlay τ_p hwp hXp
  have hwpσ := hwσ τ_p hwp
  have htidy : ExtLftCtx.Tidy ⟨Ξ, H ∪ X, ∅, ∅⟩ := by
    refine ⟨fun x hx => ?_, fun x _ hx => absurd hx (Finset.notMem_empty _),
      fun x _ hx => absurd hx (Finset.notMem_empty _)⟩
    simp only [ExtLftCtx.exists, Finset.union_empty] at hx
    have hl : x ∈ Ξ.live := by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (hH x hx).1
      · exact hXl x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hl))
  obtain ⟨τ', hτ', -, hext''⟩ := (hext'.layoutEx hD).1 hpσ.symm htidy hwpσ hwp
  have hwcσ := hwσ τ_c hwc
  have hw' : τ'.WellFormedV D Δ := hext''.wellFormedV_bwd hD hwp
  refine ⟨τ', ?_, hext''⟩
  have hsub' := hsub.collapse hm
  rw [Finset.image_empty] at hsub'
  have h₀ := ((hlay τ₀ hw₀ hX₀).subtypeRecCS hD .regular Δ Ξ ∅ hw₀.closed
    (hwσ τ₀ hw₀).closed hw₀.toL (hwσ τ₀ hw₀).toL).1
  have h₁ := (hτ'.subtypeRecCS hD .regular Δ Ξ ∅ hwcσ.closed hw'.closed
    hwcσ.toL hw'.toL).1
  exact Subtype.trans (Subtype.trans h₀ hsub') h₁

end BorrowCheck.BC

end
