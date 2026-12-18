module

public import BorrowCheck.BL.Logic.ModelLdBaseExact
public import BorrowCheck.BL.Logic.IslandsHop
public import BorrowCheck.BL.Logic.Islands
public import BorrowCheck.BL.Logic.RegI
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image

@[expose] public noncomputable section

/-! Seats (core2-decided §61 A), on the exact relaxed model (`InvXR` / `StepXR`): an island that has not ended holds the
    cells of its seat, directly or through ends of islands of higher level at the same seat. `Slot` is unchanged: the
    level is an external `lvl : Slot → L`, the seat of an island is the seat of its promise. The memory is abstract:
    per seat `present | inHand who | freed`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.Islands2.Seat

open St

variable {W C X L : Type} [Islands.IWorld W] [Codes W C] [DecidableEq C] [SeatCodes C X] [LinearOrder L]

open SeatCodes

/-- The island of `y` is not gone and sits at `x`. -/
def LiveAt (st : St W C) (y : Slot) (x : X) : Prop := ∃ j, st.get y = some j ∧ j.stage ≠ .gone ∧ seat j.prom = x

/-- Seated with the head ends chosen by `hd` and their seats by `ev`: a cell at `x`, or the footprint holds a head end
    and every head end it holds is at `x`, of strictly higher level, its island not gone. -/
def SeatedBy (hd : C → End C → Prop) (ev : End C → Option X) (lvl : Slot → L) (st : St W C) (s : Slot) (x : X) (c : C)
    (f : Finset (End C)) : Prop :=
  cellAt x c ∨ (∃ e ∈ f, hd c e) ∧ ∀ e ∈ f, hd c e → ev e = some x ∧ lvl s < lvl e.slot ∧ LiveAt st e.slot x

/-- The premise of a guarded step: a cell of the content at the seat, or the head end of the content (a claim / show
    key) at the seat, of strictly higher level (its island not gone, at that seat). -/
def Seated (lvl : Slot → L) (st : St W C) (s : Slot) (x : X) (c : C) (f : Finset (End C)) : Prop :=
  SeatedBy headE evSeat lvl st s x c f

/-! The steps, with the memory. `lend` / `put` (key port) carry the guard; `lendShow`
    is `lend` then `share`. A take at a claim / shown / both port gives the content to the outside; `free` needs every
    seat of the block in the outside's hand. -/

section Steps
variable [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

/-- The guard of `lend` / `put` at the island `s`, its seat `x`, the new content `c` with ends `f`. -/
def Guard (lvl : Slot → L) (st : St W C) (s : Slot) (x : X) (c : C) (f : Finset (End C)) : Prop :=
  celled c ∧ seat c = x ∧ Seated lvl st s x c f

/-! Preservation. A step that keeps every island's evidence alive (`Keeps`) transports `Seated`; `lend`, the take
    at a key, `put`, reads, `share`, `kill` and `free` preserve `InvSeat` (`free` touches only the memory). -/

def Keeps (st st' : St W C) : Prop := ∀ y x, LiveAt st y x → LiveAt st' y x

theorem Seated.keep {lvl : Slot → L} {st st' : St W C} (hk : Keeps st st') {s : Slot} {x : X} {c : C}
    {f : Finset (End C)} (h : Seated lvl st s x c f) : Seated lvl st' s x c f := by
  rcases h with h | ⟨hex, hall⟩
  · exact .inl h
  · exact .inr ⟨hex, fun e he hh => let ⟨h1, h2, h3⟩ := hall e he hh; ⟨h1, h2, hk _ _ h3⟩⟩

theorem keeps_of {st st' : St W C}
    (h : ∀ t j, st.get t = some j → j.stage ≠ .gone → ∃ j', st'.get t = some j' ∧ j'.stage ≠ .gone ∧ j'.prom = j.prom) :
    Keeps st st' := by
  rintro y x ⟨j, hj, hg, hs⟩
  obtain ⟨j', h1, h2, h3⟩ := h y j hj hg
  exact ⟨j', h1, h2, by rw [h3]; exact hs⟩

end Steps

end BorrowCheck.BL.Islands2.Seat

/-! Seats, the model theorem. The guarded relation `GStep`: every step of `StepXR` (`lend` / `put` with `Guard` and the
    cell's owner, a take at a claim / shown / both port with no hand holding the island's evidence), `lendH` (a lend of
    the cell in a taker's hand, the hand updated in the same step), `rehand`, `free`. It keeps
    `InvXR ∧ InvSeat ∧ AgreesU`, hence `seat_live` at every reachable state. Levels: any linear order; a fresh level
    between a level and finitely many higher ones in a dense one (`fresh_for`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.Islands2.Seat

open St SeatCodes

variable {W C X L : Type} [Islands.IWorld W] [Codes W C] [DecidableEq C] [SeatCodes C X] [LinearOrder L]
  [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

/-- A step that changes no island but its kind, its key flag, or stored ↔ read. -/
def Same (st st' : St W C) : Prop :=
  ∀ t, st'.get t = st.get t ∨ ∃ i i', st.get t = some i ∧ st'.get t = some i' ∧ i'.prom = i.prom ∧
    i'.code = i.code ∧ ((i'.stage = i.stage) ∨ ∃ c f, (i.stage = .stored c f ∧ i'.stage = .reading c f) ∨
      (i.stage = .reading c f ∧ i'.stage = .stored c f))

theorem same_upd {st st' : St W C} {s : Slot} {i i' : Isl C} (hi : st.get s = some i)
    (htab : st'.tab = (st.set s i').tab) (hp : i'.prom = i.prom) (hc : i'.code = i.code)
    (hst : i'.stage = i.stage ∨ ∃ c f, (i.stage = .stored c f ∧ i'.stage = .reading c f) ∨
      (i.stage = .reading c f ∧ i'.stage = .stored c f)) : Same st st' := by
  intro t
  rw [St.get_upd hi htab t]
  by_cases ht : t = s
  · subst ht; rw [ite_eq_left rfl]; exact .inr ⟨i, i', hi, rfl, hp, hc, hst⟩
  · rw [ite_eq_right ht]; exact .inl rfl

end BorrowCheck.BL.Islands2.Seat

/-! L3: the level token of the model, a discarded entry `(level, promise)` of the registry's ghost map `γL`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI

variable {GF : BundledGFunctors} {W C : Type} [RegG GF W C]

/-- The level `l` and the promise `p` of the island of `s`. -/
def LvlM (s : Slot) (l : ℚ) (p : C) : IProp GF :=
  ghost_map_elem (K := Nat) (H := NMap) (RegG.γL GF) DFrac.discard s.nat (l, p)

instance lvlM_persistent (s : Slot) (l : ℚ) (p : C) : Persistent (LvlM (GF := GF) s l p) := by
  unfold LvlM; infer_instance

theorem lvlM_agree {s : Slot} {l l' : ℚ} {p p' : C} : LvlM (GF := GF) s l p ∗ LvlM s l' p' ⊢ ⌜l = l' ∧ p = p'⌝ :=
  (ghost_map_elem_agree _ _ _ _ _ _).trans (pure_mono fun h => Prod.mk.inj h)

end BorrowCheck.BL.Islands2
