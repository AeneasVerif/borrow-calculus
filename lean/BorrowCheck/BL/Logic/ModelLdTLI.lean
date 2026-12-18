module

public import BorrowCheck.BL.Logic.ModelLdTLF
public import BorrowCheck.BL.Logic.IslandsFz

@[expose] public noncomputable section

/-! L3: the indexed laws of the lodger's registry that take no capability, at the statements of their fields:
    I-16 `fz_lvl`, `root_cert`; and `interp_ready` / `readI_fits` (no registry step). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands2 (Codes Laws IReq UpdG_mono LvlM regXSeat RegG)
open Islands2.Lodger (RegLG Liens LienLaws FzRN FzRoot)
open Islands2.Seat (SeatCodes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C] [Islands2.RegXExtra GF World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

local instance regXSeatLRI : Islands2.RegX GF World C := regXSeat

variable {interp : C → tProp GF C}

/-- I-16 `fz_lvl`. -/
theorem idxLR_fz_lvl {n : Nat} {t : Slot} {d : Finset Atom} {c : C} {f : Finset (Islands2.End C)} :
    (iprop(aliveD d ∗ liftI (FzRN (GF := GF) n t d c f)) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(∃ (l : ℚ) (p' : C), liftI (IslandsTok.LvlR t l p')) := fun w =>
  now_sep_elim (ν := fun x => ∀ b ∈ d, b ∉ x.dead) fun _ => (Islands2.Lodger.fz_lvl_lawLRS (ii interp) (w := w)).trans <| UpdG_mono <|
    (Graded.embed_mono sep_elim_right).trans <|
      ((liftI_exists (Φ := fun lp : ℚ × C => LvlM (GF := GF) t lp.1 lp.2)).1 w).trans (ex_pair (s := t) w)

/-- `root_cert`. -/
theorem idxLR_root_cert {m : Nat} {r : Slot} {q : C} {f : Finset (Islands2.End C)} :
    FzRoot (GF := GF) m r q f ⊢ FzRN (GF := GF) m r {r.atom} q f := by
  unfold FzRoot FzRN
  iintro ⟨%k, H⟩
  iexists .root, k
  iexact H

end BorrowCheck.BL.IslandsI
