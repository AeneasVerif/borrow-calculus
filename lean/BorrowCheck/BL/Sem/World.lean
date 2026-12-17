module

public import BorrowCheck.BL.Logic.World
public import BorrowCheck.BL.Spec.Props

@[expose] public section

/-! The real worlds are a frame of the specification: a future has more constraints and more dead atoms. -/

namespace BorrowCheck.BL

namespace World

variable (w : World)

theorem mem_kill_singleton {a b : Atom} : b ∈ (w.kill {a}).dead ↔ b ∈ w.dead ∨ w.le b a := by
  constructor
  · rintro ⟨c, hc | hc, hbc⟩
    · exact .inl (w.dead_down hbc hc)
    · exact .inr (by rwa [Set.mem_singleton_iff.mp hc] at hbc)
  · rintro (h | h)
    · exact ⟨b, .inl h, w.le_refl b⟩
    · exact ⟨a, .inr rfl, h⟩

end World

open Classical in
noncomputable instance instWorldsWorldAtom : Worlds World CAtom where
  dead w s := decide (s.atom ∈ w.dead)
  dead_mono h ha := decide_eq_true (h.2 (of_decide_eq_true ha))

@[simp] theorem World.dead_iff {w : World} {s : CAtom} : Worlds.dead w s = true ↔ s.atom ∈ w.dead := by
  simp [Worlds.dead]

noncomputable instance : Kill World CAtom where
  kill w s := w.kill {s.atom}
  kill_le_iff {w v a} := by
    rw [World.dead_iff]
    constructor
    · exact fun h => ⟨(w.le_kill _).trans h, h.2 ((w.mem_kill_singleton).mpr (.inr (w.le_refl a.atom)))⟩
    · rintro ⟨h, ha⟩
      refine ⟨h.1, fun b hb => ?_⟩
      rcases (w.mem_kill_singleton).mp hb with hb | hb
      · exact h.2 hb
      · exact v.dead_down (h.1 _ _ hb) ha

end BorrowCheck.BL
