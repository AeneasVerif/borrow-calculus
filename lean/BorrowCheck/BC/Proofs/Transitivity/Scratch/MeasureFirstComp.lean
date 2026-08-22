import BorrowCheck.BC.Proofs.Transitivity

/-!
# ⚠ Probe 1 — is `Descends`' FIRST component read by anything?

`Descends m m' := m.1 ≤ m'.1 ∧ m.2.1 ≤ m'.2.1 ∧ m.2.2 ≤ m'.2.2 ∧ (…)`
(`SubtypeTMeasure.lean:1101`).

`SubtypeTMeasure.lean:1002` claims the bridge into the recursion,
`MLt.of_card_le_of_descends_normalised`, **discards** that first component.
This file tests the claim by re-proving the bridge from a hypothesis that has
**no** first-component constraint at all.
-/

namespace BorrowCheck.BC
namespace MeasureFirstComp

/-- `Descends` with its first conjunct deleted. -/
def Descends₀ (m m' : Nat × Nat × Nat) : Prop :=
  m.2.1 ≤ m'.2.1 ∧ m.2.2 ≤ m'.2.2 ∧ (m.2.1 < m'.2.1 ∨ m.2.2 < m'.2.2)

theorem descends_to₀ {m m' : Nat × Nat × Nat} (h : Descends m m') :
    Descends₀ m m' := ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- ⚠⚠ **The bridge holds with NO relation between the two first components.**
    `x` and `y` are unconstrained here; in the shipped lemma they are related by
    `Descends`' first conjunct, which is therefore dead weight for this
    consumer. -/
theorem of_card_le_of_descends₀_normalised
    {c₁ n₁ x dd dm y nd nm z gd gm : Nat} (hc1 : c₁ ≤ n₁)
    (hd : Descends₀ (x, dd, dm) (y, nd, nm))
    (hn : MLe (y, nd, nm) (z, gd, gm)) :
    MLt (c₁, dd, dm) (n₁, gd, gm) := by
  simp only [Descends₀] at hd
  simp only [MLe] at hn
  simp only [MLt]
  omega

/-- …and it really is the shipped statement: the shipped lemma factors through
    the weakened one. -/
theorem shipped_factors
    {c₁ n₁ x dd dm y nd nm z gd gm : Nat} (hc1 : c₁ ≤ n₁)
    (hd : Descends (x, dd, dm) (y, nd, nm))
    (hn : MLe (y, nd, nm) (z, gd, gm)) :
    MLt (c₁, dd, dm) (n₁, gd, gm) :=
  of_card_le_of_descends₀_normalised hc1 (descends_to₀ hd) hn

/-- ⚠ **Satisfiability control.**  The weakened hypothesis is not vacuous, and
    it is satisfiable with the first components in the FORBIDDEN direction
    (`x > y`) — which is exactly the shape the reversed-polarity promise descent
    would produce. -/
theorem weakened_satisfiable_with_first_comp_rising :
    Descends₀ (99, 1, 0) (0, 2, 0) ∧ ¬ Descends (99, 1, 0) (0, 2, 0) := by
  constructor
  · simp only [Descends₀]; omega
  · simp only [Descends]; omega

/-- …and the bridge still fires on that shape. -/
theorem bridge_fires_with_first_comp_rising
    {c₁ n₁ : Nat} (hc1 : c₁ ≤ n₁) (z gd gm : Nat)
    (hn : MLe (0, 2, 0) (z, gd, gm)) :
    MLt (c₁, 1, 0) (n₁, gd, gm) :=
  of_card_le_of_descends₀_normalised (x := 99) (y := 0) hc1
    (by simp only [Descends₀]; omega) hn

end MeasureFirstComp
end BorrowCheck.BC
