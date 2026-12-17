module

public import BorrowCheck.BL.Logic.World

@[expose] public section

/-! L1: time as the registry sees it — the interface `IWorld` and its instance at `World`. -/

namespace BorrowCheck.BL.Islands

/-- Time, as far as the registry sees it. -/
class IWorld (W : Type) where
  le : W → W → Prop
  dead : W → Atom → Prop
  kill : W → List Atom → W
  constrain : W → Atom → Atom → W
  le_refl : ∀ w, le w w
  le_trans : ∀ {u v w}, le u v → le v w → le u w
  dead_mono : ∀ {w v a}, le w v → dead w a → dead v a
  le_kill : ∀ w A, le w (kill w A)
  le_constrain : ∀ {w a b}, ¬ dead w b → le w (constrain w a b)
  constrain_dead : ∀ {w a b x}, ¬ dead w b → (dead (constrain w a b) x ↔ dead w x)

noncomputable instance : IWorld World where
  le w v := w ≤ v
  dead w a := a ∈ w.dead
  kill w A := w.kill {x | x ∈ A}
  constrain w a b := w.constrain a b
  le_refl _ := le_rfl
  le_trans := _root_.le_trans
  dead_mono h ha := h.2 ha
  le_kill w _ := w.le_kill _
  le_constrain h := World.le_constrain _ _ h
  constrain_dead h := by rw [World.constrain_dead _ h]

/-- The atoms that die between `w` and `v`. -/
def Newly {W : Type} [IWorld W] (w v : W) (a : Atom) : Prop := IWorld.dead v a ∧ ¬ IWorld.dead w a

end BorrowCheck.BL.Islands
