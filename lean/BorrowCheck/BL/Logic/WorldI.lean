module

public import BorrowCheck.BL.Logic.World

@[expose] public section

/-! L1: time as the registry sees it — the interface `IWorld` and its instance at `World`. -/

namespace BorrowCheck.BL.Islands

/-- Time, as far as the registry sees it. -/
class IWorld (W : Type) where
  le : W → W → Prop
  dead : W → Atom → Prop
  /-- Currently sealed (killable hidden) atoms. Default: `fun _ _ => False`. -/
  sealed : W → Atom → Prop := fun _ _ => False
  kill : W → List Atom → W
  constrain : W → Atom → Atom → W
  le_refl : ∀ w, le w w
  le_trans : ∀ {u v w}, le u v → le v w → le u w
  dead_mono : ∀ {w v a}, le w v → dead w a → dead v a
  le_kill : ∀ w A, le w (kill w A)
  le_constrain : ∀ {w a b}, ¬ dead w b → le w (constrain w a b)
  constrain_dead : ∀ {w a b x}, ¬ dead w b → (dead (constrain w a b) x ↔ dead w x)
  constrain_sealed : ∀ {w a b x}, ¬ dead w b → ¬ sealed w b → (sealed (constrain w a b) x ↔ sealed w x) :=
    by intros; exact Iff.rfl

noncomputable instance : IWorld World where
  le w v := w ≤ v
  dead w a := a ∈ w.dead
  sealed w a := a ∈ w.hid
  kill w A := w.kill {x | x ∈ A}
  constrain w a b := w.constrain a b
  le_refl _ := le_rfl
  le_trans := _root_.le_trans
  dead_mono h ha := h.2 ha
  le_kill w _ := w.le_kill _
  le_constrain h := World.le_constrain _ _ h
  constrain_dead h := by rw [World.constrain_dead _ h]
  constrain_sealed _ h := by rw [World.constrain_hid _ h]

/-- The atoms that die between `w` and `v`. -/
def Newly {W : Type} [IWorld W] (w v : W) (a : Atom) : Prop := IWorld.dead v a ∧ ¬ IWorld.dead w a

theorem IWorld.kill_singleton_le_of_dead {w v : World} {x : Atom} (hle : w ≤ v) (hdx : x ∈ v.dead) :
    IWorld.kill w [x] ≤ v :=
  World.kill_le_of_dead hle fun _ h => by
    have : _ = x := List.mem_singleton.1 h
    exact this ▸ hdx

theorem IWorld.kill_mono_world {w v : World} {A : List Atom} (hle : w ≤ v) :
    IWorld.kill w A ≤ IWorld.kill v A :=
  World.kill_mono hle

end BorrowCheck.BL.Islands
