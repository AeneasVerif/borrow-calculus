module

public import BorrowCheck.BL.Logic.IslandsDerived
public import BorrowCheck.BL.Logic.IslandsInert
public import BorrowCheck.BL.Logic.IslandsLog

@[expose] public noncomputable section

/-! L2: the reader's certificates (a class beside `IslandsG`). `FzR t d c f` is persistent: "the island `t` is locked
    until the deadline `d` — a finite set of atoms, live while none has ended —, its content is `c` with the ends `f`".
    A certificate is issued at a view of a live shown island and across a key, a show key or an ended claim found in a
    certified content; a certified island can be opened for reading while its deadline lives; two certificates of one
    island agree. `Fz t u c f`: a certificate whose deadline is covered by `u`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands2 (Codes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C]

/-- Every atom of `u` is alive now. -/
def aliveD (u : Finset Atom) : tProp GF C := now fun w => ∀ b ∈ u, b ∉ w.dead

/-- From now on, while `u` is live so is `d`. -/
def coversF (u d : Finset Atom) : tProp GF C := fact fun w => (∀ b ∈ u, b ∉ w.dead) → ∀ b ∈ d, b ∉ w.dead

section Derived

variable [Codes World C] [IslandsTok GF C] {interp : C → tProp GF C} {X₀ : Type}
  [Islands2.Seat.SeatCodes C X₀] [IslandsG GF C interp]


instance aliveD_persistent {u : Finset Atom} : Persistent (aliveD (GF := GF) (C := C) u) := by
  unfold aliveD; infer_instance

instance aliveD_affine {u : Finset Atom} : Affine (aliveD (GF := GF) (C := C) u) := by
  unfold aliveD; infer_instance

instance coversF_affine {u d : Finset Atom} : Affine (coversF (GF := GF) (C := C) u d) := by
  unfold coversF; infer_instance

instance coversF_persistent {u d : Finset Atom} : Persistent (coversF (GF := GF) (C := C) u d) := by
  unfold coversF; infer_instance

theorem coversF_refl {d : Finset Atom} : (emp : tProp GF C) ⊢ coversF d d :=
  hence_emp.trans (hence_mono (now_intro fun _ h => h))

end Derived

end BorrowCheck.BL.IslandsI
