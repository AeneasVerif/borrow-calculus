module

public import Iris.Instances.IProp
public import Iris.Instances.UPred.Instance
public import Iris.Instances.IProp.Instance
public import Iris.ProofMode
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic
public import BorrowCheck.BL.Algebra.Graded

@[expose] public section

/-! Time. A world says which lifetime atoms are dead and which die no later than which.
    The world is owned once, by whoever runs the program; what holds from now on is a fact one may keep.
    A slot joins a borrower and a lender; each of its ends is held exactly once. -/

namespace BorrowCheck.BL

open Iris Iris.BI

abbrev Atom := Nat

/-- A slot sits on one atom, for good. Slots are numbered in the order they are made. -/
structure Slot where
  atom : Atom
  id : Nat
deriving DecidableEq

/-- An atom as the node of a code (`Share CAtom K B`, `Interp CAtom`): a slot; `Atom` is the atom of time. -/
abbrev CAtom := Slot

abbrev catom : CAtom → Atom := Slot.atom

structure World where
  le : Atom → Atom → Prop
  dead : Set Atom
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  dead_down : ∀ {a b}, le b a → a ∈ dead → b ∈ dead
  /-- Downward-closed set of currently sealed (killable hidden) atoms. -/
  hid : Set Atom := ∅
  hid_down : ∀ {a b}, le b a → a ∈ hid → b ∈ hid := by intro _ _ _ h; exact False.elim h

namespace World

variable (w : World)

def kill (A : Set Atom) : World where
  le := w.le
  dead := {b | ∃ a, (a ∈ w.dead ∨ a ∈ A) ∧ w.le b a}
  le_refl := w.le_refl
  le_trans := w.le_trans
  dead_down := fun h ⟨c, hc, hac⟩ => ⟨c, hc, w.le_trans h hac⟩
  hid := w.hid
  hid_down := w.hid_down

/-- Add the constraint `a ≼ b`. -/
def constrain (a b : Atom) : World where
  le x y := w.le x y ∨ (w.le x a ∧ w.le b y)
  dead := {x | x ∈ w.dead ∨ (w.le x a ∧ b ∈ w.dead)}
  le_refl x := .inl (w.le_refl x)
  le_trans := by
    rintro x y z (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
    · exact .inl (w.le_trans h k)
    · exact .inr ⟨w.le_trans h k, k'⟩
    · exact .inr ⟨h, w.le_trans h' k⟩
    · exact .inr ⟨h, k'⟩
  dead_down := by
    rintro x y (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
    · exact .inl (w.dead_down h k)
    · exact .inr ⟨w.le_trans h k, k'⟩
    · exact .inr ⟨h, w.dead_down h' k⟩
    · exact .inr ⟨h, k'⟩
  hid := {x | x ∈ w.hid ∨ (w.le x a ∧ b ∈ w.hid)}
  hid_down := by
    rintro x y (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
    · exact .inl (w.hid_down h k)
    · exact .inr ⟨w.le_trans h k, k'⟩
    · exact .inr ⟨h, w.hid_down h' k⟩
    · exact .inr ⟨h, k'⟩

theorem constrain_dead {a b : Atom} (hb : b ∉ w.dead) : (w.constrain a b).dead = w.dead := by
  ext x; exact ⟨fun h => h.elim id fun h => absurd h.2 hb, .inl⟩

theorem constrain_hid {a b : Atom} (hb : b ∉ w.hid) : (w.constrain a b).hid = w.hid := by
  ext x; exact ⟨fun h => h.elim id fun h => absurd h.2 hb, .inl⟩

theorem constrain_le_of_hid {a b x y : Atom} (hb : b ∉ w.hid) (hy : y ∈ w.hid) :
    (w.constrain a b).le x y ↔ w.le x y :=
  ⟨fun h => h.elim id fun ⟨_, hby⟩ => absurd (w.hid_down hby hy) hb, .inl⟩

theorem constrain_le (a b : Atom) : (w.constrain a b).le a b :=
  .inr ⟨w.le_refl a, w.le_refl b⟩

/-- Replace `w.hid` with the downward closure of `S` under `w.le`.
    World-equivalent (`w ≤ w.setHid S ∧ w.setHid S ≤ w`), so all `Stable` props transfer for free. -/
def setHid (S : Set Atom) : World where
  le := w.le
  dead := w.dead
  le_refl := w.le_refl
  le_trans := w.le_trans
  dead_down := w.dead_down
  hid := {x | ∃ a ∈ S, w.le x a}
  hid_down := fun h ⟨c, hc, hac⟩ => ⟨c, hc, w.le_trans h hac⟩

theorem mem_setHid {S : Set Atom} {x : Atom} : x ∈ (w.setHid S).hid ↔ ∃ a ∈ S, w.le x a := Iff.rfl

theorem setHid_dead {S : Set Atom} : (w.setHid S).dead = w.dead := rfl

theorem setHid_le_rel {S : Set Atom} : (w.setHid S).le = w.le := rfl

end World

instance : Preorder World where
  le w v := (∀ a b, w.le a b → v.le a b) ∧ w.dead ⊆ v.dead
  le_refl _ := ⟨fun _ _ h => h, fun _ h => h⟩
  le_trans _ _ _ h h' := ⟨fun a b k => h'.1 a b (h.1 a b k), h.2.trans h'.2⟩

namespace World

variable (w : World)

theorem le_kill (A : Set Atom) : w ≤ w.kill A :=
  ⟨fun _ _ h => h, fun b hb => ⟨b, .inl hb, w.le_refl b⟩⟩

theorem kill_le_of_dead {w v : World} {A : Set Atom} (hle : w ≤ v) (hA : ∀ x ∈ A, x ∈ v.dead) :
    w.kill A ≤ v :=
  ⟨hle.1, fun _ ⟨a, ha, hba⟩ => v.dead_down (hle.1 _ _ hba) (ha.elim (fun h => hle.2 h) (hA a))⟩

theorem kill_singleton_le_of_dead {w v : World} {x : Atom} (hle : w ≤ v) (hdx : x ∈ v.dead) :
    w.kill {x} ≤ v :=
  kill_le_of_dead hle fun _ h => h ▸ hdx

theorem kill_mono {w v : World} {A : Set Atom} (hle : w ≤ v) : w.kill A ≤ v.kill A :=
  ⟨hle.1, fun _ ⟨a, ha, hba⟩ => ⟨a, ha.imp (fun h => hle.2 h) id, hle.1 _ _ hba⟩⟩

theorem le_constrain (a : Atom) {b : Atom} (hb : b ∉ w.dead) : w ≤ w.constrain a b :=
  ⟨fun _ _ => .inl, by rw [w.constrain_dead hb]⟩

theorem le_setHid (S : Set Atom) : w ≤ w.setHid S := ⟨fun _ _ h => h, Set.Subset.rfl⟩

theorem setHid_le (S : Set Atom) : w.setHid S ≤ w := ⟨fun _ _ h => h, Set.Subset.rfl⟩

/-- `a` is new: alive and unrelated to every other atom. -/
def Fresh (a : Atom) : Prop := a ∉ w.dead ∧ ∀ b, w.le a b ∨ w.le b a → b = a

variable {w}

/-- `v` extends `w` by fresh atoms only: same deaths, and every new pair starts at an atom that was fresh in `w`. -/
def Ext (w v : World) : Prop :=
  w ≤ v ∧ v.dead = w.dead ∧ ∀ x y, v.le x y → w.le x y ∨ w.Fresh x

/-- `d` below each atom of `bs`. -/
def below (w : World) (d : Atom) (bs : List Atom) : World := bs.foldl (fun v b => v.constrain d b) w

/-- Nothing lies below `d` but `d`. -/
def Bottom (w : World) (d : Atom) : Prop := ∀ x, w.le x d → x = d

variable {v u : World} {d b : Atom} {bs : List Atom} {A I : Set Atom}

theorem Fresh.bottom (h : w.Fresh d) : w.Bottom d := fun x hx => h.2 x (.inr hx)

theorem Bottom.constrain (h : w.Bottom d) : (w.constrain d b).Bottom d := by
  rintro x (hx | ⟨hx, -⟩) <;> exact h x hx

theorem below_cons : w.below d (b :: bs) = (w.constrain d b).below d bs := rfl

theorem le_below {x y : Atom} (h : w.le x y) : (w.below d bs).le x y := by
  induction bs generalizing w with
  | nil => exact h
  | cons b bs ih => exact ih (.inl h)

theorem below_le (hb : b ∈ bs) : (w.below d bs).le d b := by
  induction bs generalizing w with
  | nil => exact absurd hb List.not_mem_nil
  | cons b' bs ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact le_below (w := w.constrain d _) (w.constrain_le d _)
    · exact ih hb

theorem below_dead (hb : ∀ b ∈ bs, b ∉ w.dead) : (w.below d bs).dead = w.dead := by
  induction bs generalizing w with
  | nil => rfl
  | cons b bs ih =>
    have h₀ := w.constrain_dead (a := d) (hb b List.mem_cons_self)
    rw [below_cons, ih (fun b' h => h₀ ▸ hb b' (List.mem_cons_of_mem _ h)), h₀]

theorem below_hid (hb : ∀ b ∈ bs, b ∉ w.hid) : (w.below d bs).hid = w.hid := by
  induction bs generalizing w with
  | nil => rfl
  | cons b bs ih =>
    have h₀ := w.constrain_hid (a := d) (hb b List.mem_cons_self)
    rw [below_cons, ih (fun b' h => h₀ ▸ hb b' (List.mem_cons_of_mem _ h)), h₀]

theorem below_le_iff_of_bottom (h : w.Bottom d) {x y : Atom} :
    (w.below d bs).le x y ↔ w.le x y ∨ (x = d ∧ ∃ b ∈ bs, w.le b y) := by
  induction bs generalizing w with
  | nil => simp [below]
  | cons b bs ih =>
    rw [below_cons, ih h.constrain]
    constructor
    · rintro ((hxy | ⟨hxd, hby⟩) | ⟨rfl, b', hb', hb'y | ⟨hb'd, hby⟩⟩)
      · exact .inl hxy
      · exact .inr ⟨h x hxd, b, List.mem_cons_self, hby⟩
      · exact .inr ⟨rfl, b', List.mem_cons_of_mem _ hb', hb'y⟩
      · exact .inr ⟨rfl, b, List.mem_cons_self, hby⟩
    · rintro (hxy | ⟨rfl, b', hb', hb'y⟩)
      · exact .inl (.inl hxy)
      · rcases List.mem_cons.mp hb' with rfl | hb'
        · exact .inl (.inr ⟨w.le_refl _, hb'y⟩)
        · exact .inr ⟨rfl, b', hb', .inl hb'y⟩

/-- The order of `w.below d bs`: that of `w` off `d`; above `d`, `d` and what lies above some `b ∈ bs`. -/
theorem below_le_iff (h : w.Fresh d) {x y : Atom} :
    (w.below d bs).le x y ↔ (x ≠ d ∧ w.le x y) ∨ (x = d ∧ (y = d ∨ ∃ b ∈ bs, w.le b y)) := by
  rw [below_le_iff_of_bottom h.bottom]
  by_cases hx : x = d
  · subst hx
    exact ⟨fun h' => .inr ⟨rfl, h'.elim (fun h' => .inl (h.2 y (.inl h'))) fun h' => .inr h'.2⟩,
      fun h' => h'.elim (fun h' => absurd rfl h'.1) fun h' =>
        h'.2.elim (fun e => .inl (e ▸ w.le_refl x)) fun h' => .inr ⟨rfl, h'⟩⟩
  · simp [hx]

theorem ext_below (hd : w.Fresh d) (hb : ∀ b ∈ bs, b ∉ w.dead) : w.Ext (w.below d bs) :=
  ⟨⟨fun _ _ => le_below, (below_dead hb).symm ▸ subset_rfl⟩, below_dead hb, fun _ _ hxy =>
    ((below_le_iff_of_bottom hd.bottom).mp hxy).imp id fun ⟨e, _⟩ => e ▸ hd⟩

end World

end BorrowCheck.BL
