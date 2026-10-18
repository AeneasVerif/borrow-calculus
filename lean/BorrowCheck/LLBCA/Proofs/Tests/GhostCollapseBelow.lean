module

public import BorrowCheck.LLBCA.Proofs.Ghost.GhostFresh

@[expose] public section

/-! WP3 of the ghost-lifetime route: the requirement `CollapseCtx.below` (the ghost `γ`
of a pointer call lies below every lifetime live in the typing context `Γ₀♭`) is
necessary for the collapse to keep the orderings of the machine context
(`CollapseCtx.lftLe`), hence for the forget clause of the collapse instances.

Machine context `Θ` with two live lifetimes `γ ≠ ρ` and no constraint, ghost set `{γ}`:
`ρ` is live in `Θ♭`, `γ` is live in `Θ` and dead in `Θ♭`, but `γ` is not below `ρ`. Then
`Θ ⊢ ∅ ≤ ρ` while its collapse `Θ ⊢ γ ≤ ρ` fails (so, informally, a type argument `S<∅, ρ>`
of an ADT declaring the constraint `'a ≤ 'b` is forgettable in `Θ` through
`AdtLftForgettable`, while its collapse `S<γ, ρ>` is not; not mechanized here). This happens if the pre-call reorganization creates
`ρ` (`Reorg-FreshLifetime`) after placing `γ` below the live lifetimes: rule R1 must keep
`γ` below every lifetime live in `Γ₀♭` (e.g. as an explicit premise, or by making the
ghost the last pre-call step, `Γ₀ = Γ_r.freshBelow γ`, `CollapseCtx.freshBelow`). -/

namespace BorrowCheck.BC

/-- Without constraints, an ordering whose lower end is live is an equality. -/
theorem ghost.lftLe_eq_of_noConstraint {Γ : LftCtx} (hc : Γ.constraints = ∅)
    {a b : Option Lifetime} (h : LftLe Γ a b) (ha : LftLiveNonempty Γ a) : a = b := by
  induction h with
  | refl he => exact he
  | assum hc' => rw [hc] at hc'; exact absurd hc' (Finset.notMem_empty _)
  | trans _ _ ih₁ ih₂ =>
      have h₁ := ih₁ ha
      subst h₁
      exact ih₂ ha
  | deadLe hd =>
      rcases hd with ⟨hn⟩ | _
      · exact absurd ha hn
      · exact ha.elim

/-- **The collapse does not keep the orderings without `CollapseCtx.below`.** -/
theorem ghost.collapse_needs_below {Γ : LftCtx} {γ ρ : Lifetime} (hc : Γ.constraints = ∅)
    (hγ : γ ∈ Γ.live) (hρ : ρ ∈ Γ.live) (hne : γ ≠ ρ) :
    -- every requirement of `CollapseCtx` but `below` holds
    Ctx.Le Γ (Γ.killSet {γ}) ∧ LftLive Γ γ ∧ LftDead (Γ.killSet {γ}) (some γ) ∧
    -- `ρ` is live in the typing context, `γ` is not below it
    LftLive (Γ.killSet {γ}) ρ ∧ ¬ LftLe Γ (some γ) (some ρ) ∧
    -- `∅ ≤ ρ` holds, its collapse does not
    LftLe Γ none (some ρ) ∧
    ¬ LftLe Γ (collapseLft (Γ.killSet {γ}) γ none) (collapseLft (Γ.killSet {γ}) γ (some ρ)) := by
  have hnot : ¬ LftLe Γ (some γ) (some ρ) := fun h =>
    hne (Option.some.inj (ghost.lftLe_eq_of_noConstraint hc h hγ))
  have hρΦ : LftLive (Γ.killSet {γ}) ρ := by
    refine LftLive.killSet_iff.mpr ⟨hρ, ?_⟩
    rintro ⟨g, hg, hle⟩
    rw [Finset.mem_singleton] at hg
    subst hg
    exact hne (Option.some.inj (ghost.lftLe_eq_of_noConstraint hc hle hρ)).symm
  refine ⟨Ctx.Le.killSet_self Γ _, hγ, LftDead.killSet_mem Γ (Finset.mem_singleton_self γ),
    hρΦ, hnot, .deadLe .empty, ?_⟩
  have hρnd : ¬ LftDead (Γ.killSet {γ}) (some ρ) := by
    rintro ⟨hn⟩
    exact hn hρΦ
  rw [collapseLft_none, collapseLft_of_not_dead hρnd]
  exact hnot

end BorrowCheck.BC

#print axioms BorrowCheck.BC.ghost.collapse_needs_below
