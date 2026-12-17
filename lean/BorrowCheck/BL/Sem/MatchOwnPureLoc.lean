module

public import BorrowCheck.BL.Sem.LookRunPureLoc

@[expose] public noncomputable section

/-! L4, located: the owner's `match` at the level of codes (C23 then O3 and the write-back), pure. `PathAts dl lv`
    is the bound's side of the look along `ss` (crossed loans in `dl`, key / owner atoms in `lv`); `LookDomW` is the
    look's run with the witness's premises only. Case (A): the normalised witness is a lender over pins, the run
    starts from its content; case (B): the run starts from the witness itself. Both end with `SatH` against the
    bound written at the cell. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris
open Worlds (dead dead_mono)

section Bound

variable {A K B : Type} [Leaf K B]

/-- The bound's side of the look along `ss`: each crossed loan's atom in `dl`, each key / owner atom in `lv`. -/
inductive PathAts (dl lv : A → Prop) : Share A K B → List SStepG → Prop
  | nil {U : Share A K B} : PathAts dl lv U []
  | tup {Us : List (Share A K B)} {i : Nat} {u : Share A K B} {P : List SStepG} :
      Us[i]? = some u → PathAts dl lv u P → PathAts dl lv (.tuple Us) (.tup i :: P)
  | con {b : B} {n : Nat} {us : List (Share A K B)} {j : Nat} {u : Share A K B} {P : List SStepG} :
      us[j]? = some u → PathAts dl lv u P → PathAts dl lv (.variant b [(n, us)]) (.con n j :: P)
  | box {b : B} {u : Share A K B} {P : List SStepG} : PathAts dl lv u P → PathAts dl lv (.ptr b u) (.box :: P)
  | ref {b : B} {u : Share A K B} {P : List SStepG} : PathAts dl lv u P → PathAts dl lv (.ptr b u) (.ref :: P)
  | loan {m : A} {u : Share A K B} {P : List SStepG} :
      dl m → PathAts dl lv u P → PathAts dl lv (.life .none m u) (.loan :: P)
  | shr {m : A} {u : Share A K B} {P : List SStepG} :
      PathAts dl lv u P → PathAts dl lv (.life .show m u) (.shr :: P)
  | key {a : A} {C P' : Share A K B} {L : Layout B} {P : List SStepG} :
      lv a → PathAts dl lv C P → PathAts dl lv (.life (.edit C P') a (.none L)) (.key :: P)
  | own {a m : A} {C P' F : Share A K B} {P : List SStepG} :
      lv a → PathAts dl lv C P → PathAts dl lv (.life (.edit C P') a (.life .none m F)) (.own :: P)

end Bound

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]

section Run

variable {w : World} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
  {E : Share CAtom K B × Loc → Prop}

/-- Pins over a code. -/
def pinsOver (ys : List Nat) (σ : Share CAtom K B) : Share CAtom K B := ys.foldr .pin σ

theorem LookInv.of_pinsOver {ys : List Nat} {σ U : Share CAtom K B} {ℓ : Loc}
    (h : LookInv L D w (pinsOver ys σ, ℓ) U) : LookInv L D w (σ, ℓ) U := by
  induction ys with
  | nil => exact h
  | cons y ys ih => exact ih h.pin

/-- C23 (A), the look's start: the owner's `SatH` against a bound lender gives the look's invariant of the content of
    the witness's lender, against the lent bound. -/
theorem lookInv_start {ys : List Nat} {s a : Slot} {X U : Share CAtom K B} {ℓ : Loc}
    (h : SatH L D w (pinsOver ys (.life .show s X), ℓ) (.life .show a U)) : LookInv L D w (X, ℓ) U :=
  (LookInv.show_right_iff.1 h.lookInv).of_pinsOver.lend

end Run

end BorrowCheck.BL.ResCore
