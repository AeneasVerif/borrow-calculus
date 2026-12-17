module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.Basic

@[expose] public section

namespace BorrowCheck.BL

/-- Worlds, ordered by "is a future of"; in each, some atoms are dead, for good. -/
class Worlds (W : Type*) (A : outParam (Type*)) extends Preorder W where
  dead : W → A → Bool
  dead_mono {w v : W} {a : A} : w ≤ v → dead w a → dead v a

/-- `kill w a` is the least future of `w` in which `a` is dead. -/
class Kill (W : Type*) (A : outParam (Type*)) [Worlds W A] where
  kill : W → A → W
  kill_le_iff {w v : W} {a : A} : kill w a ≤ v ↔ w ≤ v ∧ Worlds.dead v a

namespace Kill
variable {W A : Type*} [Worlds W A] [Kill W A] {w : W} {a : A}

theorem le_kill : w ≤ kill w a := (kill_le_iff.1 le_rfl).1

theorem dead_kill : Worlds.dead (kill w a) a := (kill_le_iff.1 le_rfl).2

end Kill

/-- The worlds of a fixed preorder: finite down-closed sets of dead atoms. -/
structure Down (A : Type*) [Preorder A] where
  dead : Finset A
  closed : ∀ ⦃x⦄, x ∈ dead → ∀ ⦃y⦄, y ≤ x → y ∈ dead

namespace Down
variable {A : Type*} [Preorder A]

theorem ext' {w v : Down A} (h : w.dead = v.dead) : w = v := by
  cases w; cases v; cases h; rfl

instance : PartialOrder (Down A) := PartialOrder.lift dead fun _ _ => ext'

theorem le_def {w v : Down A} : w ≤ v ↔ w.dead ⊆ v.dead := Iff.rfl

variable [DecidableEq A]

instance : Worlds (Down A) A where
  dead w a := decide (a ∈ w.dead)
  dead_mono h ha := decide_eq_true (h (of_decide_eq_true ha))

@[simp] theorem dead_iff {w : Down A} {a : A} :
    Worlds.dead w a = true ↔ a ∈ w.dead := decide_eq_true_iff

variable [Fintype A] [DecidableRel (α := A) (· ≤ ·)]

instance : Kill (Down A) A where
  kill w a := ⟨w.dead ∪ Finset.univ.filter (· ≤ a), fun _ hx _ hy => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.imp (fun h => w.closed h hy) (le_trans hy)⟩
  kill_le_iff {w v a} := by
    simp only [le_def, dead_iff, Finset.union_subset_iff]
    refine ⟨fun ⟨h, h'⟩ => ⟨h, h' (by simp)⟩, fun ⟨h, ha⟩ => ⟨h, fun x hx => v.closed ha ?_⟩⟩
    simpa using hx

instance : DecidableLE (Down A) := fun w v => inferInstanceAs (Decidable (w.dead ⊆ v.dead))

instance : Fintype (Down A) :=
  Fintype.ofEquiv {s : Finset A // ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ≤ x → y ∈ s}
    ⟨fun s => ⟨s.1, s.2⟩, fun w => ⟨w.dead, w.closed⟩, fun _ => rfl, fun _ => rfl⟩

end Down

end BorrowCheck.BL
