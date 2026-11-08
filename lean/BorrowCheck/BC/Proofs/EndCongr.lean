/-
  BorrowCheck.BC.Proofs.EndCongr — lifetime ending only depends on the liveness
  of the lifetimes of the ended type: it can be moved to any context agreeing
  with the original one on these lifetimes (in particular to a context extended
  with fresh live lifetimes). The fresh lifetimes opening a function pointer are
  re-chosen with `Value.EndLifetimes.fnPtr_at`. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.EndRename

@[expose] public section

namespace BorrowCheck.BC

/-- The free lifetimes of opened constraints are those of the constraints and
    the opening lifetimes. -/
theorem LftVarConstraint.mem_openFree {βs : List Lifetime} {C : List LftVarConstraint}
    {c : LftOptConstraint} (hc : c ∈ LftVarConstraint.openFree (βs.map some) C) {x : Lifetime}
    (hx : c.shorter = some x ∨ c.longer = some x) :
    x ∈ LftVarConstraint.lifetimes C ∨ x ∈ βs := by
  simp only [LftVarConstraint.openFree, LftVarConstraint.openBody, LftVarConstraint.openLft,
    List.map_map, List.mem_map, Function.comp_apply] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  simp only [LftVarConstraint.toFree] at hx
  have hfree : ∀ a : Option LftVar, LftVar.toFree? a = some x → x ∈ LftVar.freeLifetimes a := by
    intro a ha
    simp [LftVar.freeLifetimes, ha]
  rcases hx with hx | hx
  · rcases LftVar.mem_freeLifetimes_openLft (hfree _ hx) with h | h
    · exact Or.inl (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl h⟩)
    · exact Or.inr h
  · rcases LftVar.mem_freeLifetimes_openLft (hfree _ hx) with h | h
    · exact Or.inl (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr h⟩)
    · exact Or.inr h

/-- Two contexts agree on the liveness of the lifetimes of `S`. -/
def LftCtx.AgreeOn (Γ Γ₂ : LftCtx) (S : Finset Lifetime) : Prop :=
  ∀ x ∈ S, x ∈ Γ.live ↔ x ∈ Γ₂.live

theorem LftCtx.AgreeOn.mono {Γ Γ₂ : LftCtx} {S S' : Finset Lifetime} (h : Γ.AgreeOn Γ₂ S)
    (hS : S' ⊆ S) : Γ.AgreeOn Γ₂ S' := fun x hx => h x (hS hx)

theorem LftCtx.AgreeOn.addLives {Γ Γ₂ : LftCtx} {S : Finset Lifetime} (h : Γ.AgreeOn Γ₂ S)
    (βs : List Lifetime) : (Γ.addLives βs).AgreeOn (Γ₂.addLives βs) (S ∪ βs.toFinset) := by
  intro x hx
  rw [LftCtx.addLives_live, LftCtx.addLives_live]
  simp only [Finset.mem_union, List.mem_toFinset] at hx ⊢
  by_cases hβ : x ∈ βs
  · simp [hβ]
  · rcases hx with hx | hx
    · simp only [hβ, or_false]; exact h x hx
    · exact absurd hx hβ

theorem LftCtx.AgreeOn.lftDead {Γ Γ₂ : LftCtx} {S : Finset Lifetime} (h : Γ.AgreeOn Γ₂ S)
    {α : Option Lifetime} (hα : ∀ x, α = some x → x ∈ S) (hd : LftDead Γ α) : LftDead Γ₂ α := by
  cases hd with
  | empty hdeq =>
      subst hdeq
      exact (.empty rfl)
  | @mem x hdeq hx =>
      subst hdeq
      exact .mem rfl fun h₂ => hx ((h x (hα x rfl)).mpr h₂)

theorem LftCtx.AgreeOn.liveNonempty {Γ Γ₂ : LftCtx} {S : Finset Lifetime} (h : Γ.AgreeOn Γ₂ S)
    {α : Option Lifetime} (hα : ∀ x, α = some x → x ∈ S) (hl : LftLiveNonempty Γ α) :
    LftLiveNonempty Γ₂ α := by
  rcases α with _ | x
  · exact hl
  · exact (h x (hα x rfl)).mp hl

theorem LftCtx.AgreeOn.endLft {Γ Γ₂ : LftCtx} {S : Finset Lifetime} (h : Γ.AgreeOn Γ₂ S)
    {α : Option Lifetime} (hα : ∀ x, α = some x → x ∈ S) : Γ.endLft α = Γ₂.endLft α := by
  have hsymm : Γ₂.AgreeOn Γ S := fun x hx => (h x hx).symm
  by_cases hd : LftDead Γ α
  · rw [LftCtx.endLft, if_pos hd, LftCtx.endLft, if_pos (h.lftDead hα hd)]
  · rw [LftCtx.endLft, if_neg hd, LftCtx.endLft, if_neg (fun hd₂ => hd (hsymm.lftDead hα hd₂))]

/-- Ending the opened constraints of a function pointer only depends on the
    liveness of their lifetimes. -/
theorem LftCtx.AgreeOn.endConstraints_openFree {Γ Γ₂ : LftCtx} {βs : List Lifetime}
    {C : List LftVarConstraint}
    (h : Γ.AgreeOn Γ₂ (LftVarConstraint.lifetimes C ∪ βs.toFinset)) :
    endConstraints Γ (LftVarConstraint.openFree (βs.map some) C) =
      endConstraints Γ₂ (LftVarConstraint.openFree (βs.map some) C) := by
  simp only [endConstraints]
  refine List.map_congr_left fun c hc => ?_
  have hmem : ∀ x, (c.shorter = some x ∨ c.longer = some x) →
      x ∈ LftVarConstraint.lifetimes C ∪ βs.toFinset := fun x hx => by
    rcases LftVarConstraint.mem_openFree hc hx with h' | h'
    · exact Finset.mem_union_left _ h'
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h')
  rw [h.endLft (fun x hx => hmem x (Or.inl hx)), h.endLft (fun x hx => hmem x (Or.inr hx))]

end BorrowCheck.BC

end
