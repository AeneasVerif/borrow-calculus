module

public import BorrowCheck.BL.Logic.RegI5
public import BorrowCheck.BL.Logic.RegIFin

@[expose] public section

/-! Normalisation with an obligation on the extra invariant at each island it opens (the seats read the opened island's
    level and (s2) of its content); the payload `Q` is any graded reading of codes. `norm_law` is the instance with
    `Q c := interp c w` and no obligation. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le ler settles settlesOn fits)

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  {interp : C → W → LPropI GF C} [Laws W C]

/-- What a pull certifies: the content unfolds below the promise through final certificates held and deaths. -/
def SatCert (w : W) (q c₀ : C) : IProp GF :=
  iprop(∃ a : C × List (Slot × C × Finset (End C)) × List Atom,
    ⌜Codes.unf (W := W) (fun t c => ∃ f, (t, c, f) ∈ a.2.1) (· ∈ a.2.2) c₀ a.1 ∧ le w a.1 q ∧ ∀ m ∈ a.2.2, dead w m⌝ ∗
    [∗list] z ∈ a.2.1, FinM (GF := GF) (W := W) z.1 z.2.1 z.2.2)

theorem satCert_of_le {w : W} {q c₀ : C} (h : le w c₀ q) : ⊢ SatCert (GF := GF) w q c₀ := by
  unfold SatCert
  iexists (c₀, [], [])
  isplitl []
  · ipureintro; exact ⟨Laws.unf_refl _ _ _, h, by simp⟩
  · iapply BigSepL.bigSepL_nil.2; iempintro

end BorrowCheck.BL.Islands2
