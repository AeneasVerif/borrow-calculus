module

public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.BC.Proofs.HR.LayoutMapAgree
public import BorrowCheck.BC.Proofs.ReplaceDeadLifetimes
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping

@[expose] public section

open scoped Classical

/-!
# Weakening except on `Z`, with `Z` avoiding the lifetimes outside the layout annotations

`subtypeBlock_leExcept` (`WeakenExcept.lean`) asks `Z` to avoid every lifetime of the compared
types, layout annotations included (`Value.allLifetimes`). For closed well-formed types it is enough
that `Z` avoids `lifetimes_nl` (`Value.lifetimes`): the layout annotations are only compared by
`Compat`, which ignores lifetimes. Erasing the lifetimes of `Z` (`Value.mapOptLifetimes` sending
them to `∅`) gives layout-equivalent types (`Value.layoutEquivalent_mapOptLifetimes_agree`), which
are subtypes of each other in every context (`Value.LayoutEquivalent.subtypeRecCS`), and which avoid
`Z` everywhere, so `subtypeBlock_leExcept` applies to them. Proof-only
(`reports/bc3-hcs-design-v17.md` R27.27 §3, R-IMG-HID).
-/

namespace BorrowCheck.BC

/-- The map erasing the lifetimes of `Z` (sending them to `∅`). -/
noncomputable def eraseLfts (Z : Finset Lifetime) : Option Lifetime → Option Lifetime :=
  fun o => o.bind fun x => if x ∈ Z then none else some x

theorem eraseLfts_none (Z : Finset Lifetime) : eraseLfts Z none = none := rfl

theorem eraseLfts_some_of_not_mem {Z : Finset Lifetime} {x : Lifetime} (hx : x ∉ Z) :
    eraseLfts Z (some x) = some x := by
  simp [eraseLfts, hx]

theorem eraseLfts_ne_some {Z : Finset Lifetime} {z : Lifetime} (hz : z ∈ Z) (o : Option Lifetime) :
    eraseLfts Z o ≠ some z := by
  rcases o with _ | x
  · simp [eraseLfts]
  · by_cases hx : x ∈ Z
    · simp [eraseLfts, hx]
    · simp only [eraseLfts, Option.bind_some, if_neg hx, ne_eq, Option.some.injEq]
      exact fun h => hx (h ▸ hz)

/-- Erasing the lifetimes of `Z` removes them from every position. -/
theorem Value.not_mem_allLifetimes_eraseLfts {Z : Finset Lifetime} {z : Lifetime} (hz : z ∈ Z)
    (τ : Value) : z ∉ (τ.mapOptLifetimes (eraseLfts Z)).allLifetimes := by
  intro hm
  rcases allLifetimes_mapOpt_preimage τ hm with h | ⟨y, -, hy⟩
  · exact eraseLfts_ne_some hz none h
  · exact eraseLfts_ne_some hz (some y) hy

/-- A closed well-formed type is layout-equivalent to its erasure of `Z` when `Z` avoids its
    lifetimes outside the layout annotations. -/
theorem Value.layoutEquivalent_eraseLfts {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Z : Finset Lifetime} {τ : Value} (hw : τ.WellFormedL D Δ) (hc : τ.Closed)
    (hz : ∀ z ∈ Z, z ∉ τ.lifetimes) :
    Value.LayoutEquivalent D τ (τ.mapOptLifetimes (eraseLfts Z)) := by
  have h := Value.layoutEquivalent_mapOptLifetimes_agree hD τ (fun a => a) (eraseLfts Z) LftCtx.empty
    hw hc (fun x hx => (eraseLfts_some_of_not_mem fun hm => hz x hm hx).symm) (.inl rfl)
  rwa [Value.mapOptLifetimes_id] at h

/-- **`subtypeBlock_leExcept` (regular subtyping) with `Z` avoiding only `lifetimes_nl`** of the
    compared types (`Value.lifetimes`, layout annotations ignored), for closed well-formed types.
    The `allLifetimes` form is the corollary `subtypeBlock_leExcept` with no well-formedness
    premise. -/
theorem subtype_leExcept_lifetimes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Z : Finset Lifetime} {Α : LftSet} {v₀ v₁ : Value}
    (hw₀ : v₀.WellFormedL D Δ) (hc₀ : v₀.Closed) (hw₁ : v₁.WellFormedL D Δ) (hc₁ : v₁.Closed)
    (h : Subtype D Δ Γ Α v₀ v₁) (hΓ : Ctx.LeExcept Z Γ Γ') (hΓZ : ∀ z ∈ Z, z ∉ Γ.live)
    (hz₀ : ∀ z ∈ Z, z ∉ v₀.lifetimes) (hz₁ : ∀ z ∈ Z, z ∉ v₁.lifetimes)
    (hzA : ∀ z ∈ Z, z ∉ Α.lifetimes) :
    Subtype D Δ Γ' Α v₀ v₁ := by
  have he₀ := Value.layoutEquivalent_eraseLfts hD hw₀ hc₀ hz₀
  have he₁ := Value.layoutEquivalent_eraseLfts hD hw₁ hc₁ hz₁
  have hc₀' : (v₀.mapOptLifetimes (eraseLfts Z)).ClosedIn [] := Value.LC_mapOptLifetimes _ v₀ hc₀
  have hc₁' : (v₁.mapOptLifetimes (eraseLfts Z)).ClosedIn [] := Value.LC_mapOptLifetimes _ v₁ hc₁
  have hw₀' := (Value.WellFormedL.mapOptLifetimes_iff hD v₀ (eraseLfts Z) hc₀).mpr hw₀
  have hw₁' := (Value.WellFormedL.mapOptLifetimes_iff hD v₁ (eraseLfts Z) hc₁).mpr hw₁
  have hs₀ := fun Θ => he₀.subtypeRecCS hD .regular Δ Θ Α hc₀ hc₀' hw₀ hw₀'
  have hs₁ := fun Θ => he₁.subtypeRecCS hD .regular Δ Θ Α hc₁ hc₁' hw₁ hw₁'
  have hu : Subtype D Δ Γ Α (v₀.mapOptLifetimes (eraseLfts Z)) (v₁.mapOptLifetimes (eraseLfts Z)) :=
    .transRule (hs₀ Γ).2 (.transRule h (hs₁ Γ).1)
  have hu' := subtypeBlock_leExcept.2.1 hu Γ' Z hΓ hΓZ
    (fun z hz => Value.not_mem_allLifetimes_eraseLfts hz v₀)
    (fun z hz => Value.not_mem_allLifetimes_eraseLfts hz v₁) hzA
  exact .transRule (hs₀ Γ').1 (.transRule hu' (hs₁ Γ').2)

end BorrowCheck.BC

end
