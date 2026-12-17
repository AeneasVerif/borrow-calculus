module

public import BorrowCheck.BL.Logic.RegINormS
public import BorrowCheck.BL.Logic.RegIFin

@[expose] public section

/-! Normalisation through certified ends: an opening at a dead end with a final certificate gives exactly the
    certified content and footprint (`certA_fin`); the loop returns a normal payload `N` distinct from the pending
    payload `Q`. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le ler settles settlesOn fits)

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  {interp : C → W → LPropI GF C} [Laws W C]

omit [Laws W C] in
theorem embed_sep_at {A : IProp GF} {P : LPropI GF C} {f : Finset (End C)} :
    iprop(embed A ∗ P) f ⊢ A ∗ P f :=
  sep_elim_at fun f₁ f₂ hf _ => pure_and_sep_elim fun h => by
    subst h; rw [Finset.empty_union] at hf; subst hf; exact .rfl

omit [Laws W C] in
theorem sep_embed_at {A : IProp GF} {P : LPropI GF C} {f : Finset (End C)} :
    iprop(A ∗ P f) ⊢ iprop(embed A ∗ P) f :=
  (sep_mono_left (and_intro (pure_intro rfl) .rfl)).trans (sep_intro_at (P := embed A) (Q := P) split_empty.1 split_empty.2)

end BorrowCheck.BL.Islands2
