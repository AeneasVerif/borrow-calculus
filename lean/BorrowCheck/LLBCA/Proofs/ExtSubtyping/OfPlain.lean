/-
  BorrowCheck.LLBCA.Proofs.ExtSubtyping.OfPlain — a plain forgettability derivation in a
  context `Ξ` whose live lifetimes are not forbidden is an extended one.

  The case ExtForgettable-Var of the type instantiation of extended subtyping: the type
  `σ(a)` of a forgettable type variable is forgettable in the caller's context `Ξ`, and must
  be extended-forgettable in a callee context `Γ` (`Γ` entails the constraints of `Ξ`, and
  the live lifetimes of `Ξ` are not forbidden in `Γ`). The borrow lifetime `α^?` is first
  made live (`LftMorph.addLive_rename`), the derivation is embedded in `ext(Ξ ∪ {α})`
  (`Forgettable.toExt`), and collapsed into `Γ` along the map that fixes the live
  lifetimes and sends the other lifetimes of `Γ` to a fresh dead one. Both maps change the
  type only in its layout annotations, absorbed by `LLBCA.ExtForgettable.layoutEx`.
  Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.AddLive

@[expose] public section

open scoped Classical

namespace BorrowCheck.BC

variable {μ : LLBCA.ExtMode}

/-- **A plain forgettability is an extended one** in a context `Γ` entailing the
    constraints of `Ξ` and forbidding none of its live lifetimes, for a type whose
    lifetimes (outside the layout annotations) are live in `Ξ`. -/
theorem _root_.BorrowCheck.LLBCA.ExtForgettable.ofPlain
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Ξ : LftCtx} {Γ : ExtLftCtx}
    {α : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (hf : Forgettable D Δ Ξ ∅ false τ) (hw : τ.WellFormedV D Δ)
    (hlive : τ.lifetimes ⊆ Ξ.live)
    (hcons : ∀ c ∈ Ξ.constraints, LftLe Γ.ctx (some c.shorter) (some c.longer))
    (hnf : ∀ x ∈ Ξ.live, x ∉ Γ.forbidden) (hα : Γ.NotForbidden α) (ht : Γ.Tidy) :
    LLBCA.ExtForgettable μ D Δ Γ α Α inside τ := by
  have hf₁ : Forgettable D Δ Ξ ∅ inside τ :=
    hf.mono_inside fun h => absurd h Bool.false_ne_true
  -- make the borrow lifetime live
  obtain ⟨Ξ₁, f, hf₂, hfix, hsub₁, hlive₁, hcons₁, hα₁⟩ : ∃ (Ξ₁ : LftCtx)
      (f : Lifetime → Lifetime),
      Forgettable D Δ Ξ₁ ∅ inside (τ.substLifetimes f) ∧ (∀ x ∈ Ξ.live, f x = x) ∧
      Ξ.live ⊆ Ξ₁.live ∧ (∀ x ∈ Ξ₁.live, x ∈ Ξ.live ∨ α = some x) ∧
      Ξ₁.constraints = Ξ.constraints ∧ (∀ a, α = some a → a ∈ Ξ₁.live) := by
    by_cases hy : ∃ a, α = some a ∧ a ∉ Ξ.live
    · obtain ⟨a, rfl, ha⟩ := hy
      obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset (Ξ.live ∪ {a})
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hd
      have hfr : Ξ.fresh a := ⟨ha, fun h => ha (Ξ.frozenLive h),
        fun c hc => ⟨fun he => ha (he ▸ (Ξ.liveValid c hc).1),
          fun he => ha (he ▸ (Ξ.liveValid c hc).2)⟩⟩
      have hc := hf₁.collapse (LftMorph.addLive_rename hfr hd.1 hd.2)
      rw [Finset.image_empty] at hc
      refine ⟨Ξ.addLive a, _, hc, fun x hx => by rw [if_neg (fun he : x = a => ha (he ▸ hx))],
        fun x hx => Finset.mem_insert_of_mem hx, fun x hx => ?_, rfl, fun b hb => ?_⟩
      · rcases Finset.mem_insert.mp hx with hx | hx
        · exact Or.inr (by rw [hx])
        · exact Or.inl hx
      · cases hb
        exact Finset.mem_insert_self _ _
    · refine ⟨Ξ, id, by rwa [Value.substLifetimes_id], fun _ _ => rfl, fun _ hx => hx,
        fun x hx => Or.inl hx, rfl, fun a ha => ?_⟩
      by_contra hn
      exact hy ⟨a, ha, hn⟩
  have hext := hf₂.toExt (μ := μ) α
  -- collapse into `Γ`
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (Γ.ctx.live ∪ Γ.forbidden ∪ Ξ₁.live)
  simp only [Finset.mem_union, not_or] at he
  obtain ⟨⟨heL, heF⟩, he₁⟩ := he
  let g : Lifetime → Lifetime := fun z =>
    if z ∈ Ξ₁.live then z else if z ∈ Γ.ctx.live ∨ z ∈ Γ.forbidden then e else z
  have hg₁ : ∀ z ∈ Ξ₁.live, g z = z := fun z hz => if_pos hz
  have hgF : ∀ z, g z ∉ Γ.forbidden := by
    intro z hz
    by_cases h₁ : z ∈ Ξ₁.live
    · rw [hg₁ z h₁] at hz
      rcases hlive₁ z h₁ with h | h
      · exact hnf z h hz
      · exact hα z h hz
    · by_cases h₂ : z ∈ Γ.ctx.live ∨ z ∈ Γ.forbidden
      · have hgz : g z = e := by simp only [g, if_neg h₁, if_pos h₂]
        rw [hgz] at hz
        exact heF hz
      · have hgz : g z = z := by simp only [g, if_neg h₁, if_neg h₂]
        rw [hgz] at hz
        exact h₂ (Or.inr hz)
  have hm : LftMorph (Option.map g) Ξ₁ Γ.ctx := by
    refine ⟨fun k hk => ?_, fun x hx => ?_, rfl, ⟨Γ.ctx.live ∪ Γ.forbidden ∪ Ξ₁.live ∪ {e},
      fun x hx => ?_⟩⟩
    · rw [hcons₁] at hk
      simp only [Option.map_some, hg₁ _ (hsub₁ (Ξ.liveValid k hk).1),
        hg₁ _ (hsub₁ (Ξ.liveValid k hk).2)]
      exact hcons k hk
    · have hx' : x ∉ Ξ₁.live := hx
      simp only [Option.map_some]
      refine .mem fun hl => ?_
      by_cases h₂ : x ∈ Γ.ctx.live ∨ x ∈ Γ.forbidden
      · have hgx : g x = e := by simp only [g, if_neg hx', if_pos h₂]
        rw [hgx] at hl
        exact heL hl
      · have hgx : g x = x := by simp only [g, if_neg hx', if_neg h₂]
        rw [hgx] at hl
        exact h₂ (Or.inl hl)
    · simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
      obtain ⟨⟨⟨hxL, hxF⟩, hx₁⟩, hxe⟩ := hx
      have hgx : g x = x := by
        simp only [g, if_neg hx₁, if_neg (show ¬ (x ∈ Γ.ctx.live ∨ x ∈ Γ.forbidden) from
          fun h => h.elim hxL hxF)]
      refine ⟨by rw [Option.map_some, hgx], fun a ha => ?_⟩
      rcases a with _ | b
      · exact absurd ha (by simp)
      · simp only [Option.map_some, Option.some.injEq] at ha
        by_cases hb₁ : b ∈ Ξ₁.live
        · rw [hg₁ b hb₁] at ha
          rw [ha]
        · by_cases hb₂ : b ∈ Γ.ctx.live ∨ b ∈ Γ.forbidden
          · have hgb : g b = e := by simp only [g, if_neg hb₁, if_pos hb₂]
            rw [hgb] at ha
            exact absurd ha.symm hxe
          · have hgb : g b = b := by simp only [g, if_neg hb₁, if_neg hb₂]
            rw [hgb] at ha
            rw [ha]
  have hM : ExtMorph g (ExtLftCtx.ext Ξ₁) Γ := by
    refine ⟨hm, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
      fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · exact absurd (Finset.mem_union_right _ hx) (hgF x)
    · exact absurd (Finset.mem_union_left _ (Finset.mem_union_left _ hx)) (hgF x)
    · exact absurd (Finset.mem_union_left _ (Finset.mem_union_right _ hx)) (hgF x)
    · exact absurd hx (Finset.notMem_empty _)
    · exact absurd hx (Finset.notMem_empty _)
    · simp [ExtLftCtx.ext, ExtLftCtx.exists] at hx
    · simp [ExtLftCtx.ext, ExtLftCtx.exists] at hx
    · simp [ExtLftCtx.ext, ExtLftCtx.exists] at hx
  have hsrc : (ExtLftCtx.ext Ξ₁).NotForbidden α := fun a _ hm' => by
    simp [ExtLftCtx.ext, ExtLftCtx.forbidden, ExtLftCtx.exists] at hm'
  have hc := hext.collapses hsrc hM (Α' := Α) (ExtMorph.alphaRel_empty _ _)
  have hαg : α.map g = α := by
    rcases α with _ | a
    · rfl
    · rw [Option.map_some, hg₁ a (hα₁ a rfl)]
  rw [hαg, Value.substLifetimes_comp] at hc
  have hfixτ : ∀ x ∈ τ.lifetimes, (g ∘ f) x = x := by
    intro x hx
    simp only [Function.comp_apply, hfix x (hlive hx), hg₁ x (hsub₁ (hlive hx))]
  have hlay : Value.LayoutEquivalent D τ (τ.substLifetimes (g ∘ f)) := by
    rw [Value.substLifetimes_eq_mapOpt]
    exact Value.layoutEquivalent_mapOptLifetimes hD rfl τ hw.toL hw.closed
      fun x hx => by simp only [Option.map_some, hfixτ x hx]
  have hwσ : (τ.substLifetimes (g ∘ f)).WellFormedV D Δ := by
    rw [Value.substLifetimes_eq_mapOpt]
    exact ⟨Value.LC_mapOptLifetimes _ τ hw.closed,
      (Value.WellFormedL.mapOptLifetimes_iff hD τ _ hw.closed).mpr hw.toL⟩
  exact hc.layoutEx hD hlay.symm ht hwσ hw

end BorrowCheck.BC

end
