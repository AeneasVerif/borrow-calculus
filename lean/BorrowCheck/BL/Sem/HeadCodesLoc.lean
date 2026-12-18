module

public import BorrowCheck.BL.Logic.IslandsHop
public import BorrowCheck.BL.Sem.HeadRealLoc
public import BorrowCheck.BL.Sem.CodeLoc

@[expose] public noncomputable section

/-! L4: the located codes satisfy the laws of the chase (`Logic/IslandsHop.HeadCodes`), from the laws of the bare codes
    (`Sem/HeadRealLoc`). An end at the head of a located code is located at the code's own place. -/

namespace BorrowCheck.BL.RawI

open Islands2 (Codes)

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B]

/-- The ends at the reader's head of a located code: those of the share, at the same place. -/
def AtHeadL (w : World) (c : LCode Loc K B) : Islands2.End (LCode Loc K B) → Prop
  | .claim y p => p.2 = c.2 ∧ IslandsReal.AtHead w c.1 (.claim y p.1)
  | .show y d => d.2 = c.2 ∧ IslandsReal.AtHead w c.1 (.show y d.1)
  | _ => False

instance : Islands2.HeadCodes World (LCode Loc K B) where
  atHead := AtHeadL

omit [LocGeom Loc] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B] in
/-- An end at the reader's head is the head end of the share, at the same place. -/
theorem headL_of_atHead {w : World} {σ : Share CAtom K B} {e : Islands2.End (IslandsReal.Code K B)}
    (h : IslandsReal.AtHead w σ e) (ℓ : Loc) :
    (∀ y T, e = .claim y T → HeadL σ ℓ (.claim y (T, ℓ))) ∧ (∀ y d, e = .show y d → HeadL σ ℓ (.show y (d, ℓ))) := by
  induction h with
  | pin _ ih => exact ⟨fun y T he => .pin (ih.1 y T he), fun y d he => .pin (ih.2 y d he)⟩
  | owner _ _ ih => exact ⟨fun y T he => .owner (ih.1 y T he), fun y d he => .owner (ih.2 y d he)⟩
  | claim => exact ⟨fun y T he => (by cases he; exact .claim), fun _ _ he => (by cases he)⟩
  | «show» => exact ⟨fun _ _ he => (by cases he), fun y d he => (by cases he; exact .show .refl)⟩

instance : Islands2.SeatHeadCodes World (LCode Loc K B) where
  atHead_seat := fun {w c e} he => by
    cases e with
    | claim y p =>
      obtain ⟨hl, ha⟩ := he
      have h := (headL_of_atHead ha c.2).1 y p.1 rfl
      rw [show ((p.1, c.2) : LCode Loc K B) = p from Prod.ext rfl hl.symm] at h
      exact ⟨h, fun _ hc => h.not_cell hc.2⟩
    | «show» y d =>
      obtain ⟨hl, ha⟩ := he
      have h := (headL_of_atHead ha c.2).2 y d.1 rfl
      rw [show ((d.1, c.2) : LCode Loc K B) = d from Prod.ext rfl hl.symm] at h
      exact ⟨h, fun _ hc => h.not_cell hc.2⟩
    | key => exact he.elim
    | busy => exact he.elim

end BorrowCheck.BL.RawI
