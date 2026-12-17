module

public import BorrowCheck.BL.Logic.ModelLdReg
public import BorrowCheck.BL.Logic.ModelLdShow

@[expose] public section

/-! I-14 on the lodger's registry: FIN-CLAIM by the step (fin-cl), `pull` and `done` by the step `take` at the claim
    and at the shown port, each kept by THEOREM N; the content handed over at the certified footprint. The extra
    invariant (the seats) moves by the hypothesis `hX`, as in `RegIFin`. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le)
open Seat (HS)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] [Liens W C]

theorem LInvV.fin_claim [Laws W C] {ls : LSt W C} (hL : LInvV ls) {t : Slot} {p : C} (he : End.claim t p ∈ ls.st.O)
    (hd : dead ls.st.w t.atom) :
    ∃ ct ft, Sat ls.Lg (dead ls.st.w) ls.st.w ct p ∧ LStep ls { ls with F := insert (t, ct, ft) ls.F } := by
  obtain ⟨j, hj, hjp, hg, hjk⟩ := hL.base.inv.part.claim_agree t p (.inl he)
  obtain ⟨ct, ft, hct⟩ := HS.of_inPlace (fun ho => hL.base.inv.part.out_alive t j hj ho hd) hg
  refine ⟨ct, ft, ?_, .finCl t p j ct ft (.inl he) hd hj hct⟩
  rw [← hjp]; exact deadSat hL.base.inv hL.base.exactAll hj hct hd hjk

theorem LInvV.inv [Laws W C] {ls : LSt W C} (hL : LInvV ls) : Inv ls.nv.st := hL.base.inv.mono fun _ _ _ => trivial

variable {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C] [RegLG GF C] [Laws W C] [LienLaws W C]
  (interp : C → W → LPropI GF C)

end Lodger

end BorrowCheck.BL.Islands2
