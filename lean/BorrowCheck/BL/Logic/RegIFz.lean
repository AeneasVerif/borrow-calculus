module

public import BorrowCheck.BL.Logic.RegI4
public import BorrowCheck.BL.Logic.IslandsLog

@[expose] public section

/-! The reader's certificates in the registry: a certificate is a persistent fragment of the certificates' map; it is
    issued at a view of a live shown island and across a key, a show key or an ended claim of a certified content
    (`invFz_root` / `_key` / `_show` / `_claim`); two certificates of one island agree (`invFz_agree`). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le)

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  {interp : C → W → LPropI GF C}

/-- The certificate `(t, d, c, f)` has been issued. -/
def FzM (t : Slot) (d : Finset Atom) (c : C) (f : Finset (End C)) : IProp GF :=
  iprop(∃ k : Nat, ghost_map_elem (RegG.γZ GF) DFrac.discard k ((t, d, c, f) : Seat.Cert C))

/-- The final certificate `(t, c, f)` has been issued. -/
def FinM (t : Slot) (c : C) (f : Finset (End C)) : IProp GF :=
  iprop(∃ k : Nat, ghost_map_elem (RegG.γF GF) DFrac.discard k ((t, c, f) : Slot × C × Finset (End C)))

instance FinM_persistent {t : Slot} {c : C} {f : Finset (End C)} :
    Persistent (FinM (GF := GF) (W := W) t c f) := by
  unfold FinM; infer_instance

variable [Laws W C]

end BorrowCheck.BL.Islands2
