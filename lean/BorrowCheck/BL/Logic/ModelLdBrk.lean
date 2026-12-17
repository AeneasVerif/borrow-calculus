module

public import BorrowCheck.BL.Logic.ModelLdRdCap

@[expose] public section

/-! I-1 `fz_rootK` exact on the registry with reads: the ROOT certificate at the shown key's own code, at the current
    epoch, for any capability; by the step (issue-root) and THEOREM N. The key in hand is not opened (`show_stored`). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Seat (HS)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C] [Laws W C] [LienLaws W C]

theorem LInvV.show_hsO {ls : LSt W C} (hL : LInvV ls) {s : Slot} {c : C} (he : End.show s c ∈ ls.st.O) :
    ∃ i f, ls.st.get s = some i ∧ i.kind = .show ∧ HS i c f := by
  obtain ⟨i, c₀, f, hi, hk, hc, hst⟩ := show_stored (st := ls.nv.st) hL.base.inv he
  have hst' : i.stage = .stored c₀ f ∨ i.stage = .reading c₀ f := hst.imp id fun h => h.1
  have hc₀ : c₀ = c := hc ▸ hL.base.exactAll s i c₀ f hi hst'
  subst hc₀
  exact ⟨i, f, hi, hk, hst'⟩

variable (interp : C → W → LPropI GF C)

/-- I-1 FZ-ROOTK. -/
theorem fz_rootK_lawLR {w : W} {kx n : Nat} {S : List Slot} {s : Slot} {c : C} (hk : kx ≤ 1) :
    (tok (End.show s c) (CapE (GF := GF) (C := C) kx n S) : LPropI GF C) ⊢
      updLR interp w (tok (End.show s c) iprop(CapE (GF := GF) (C := C) kx n S ∗
        ∃ f : Finset (End C), FzRoot (GF := GF) n s c f)) :=
  updLR_tok interp fun O he => by
    iintro HR HK
    have hK : iprop(CapE (GF := GF) (C := C) kx n S) ⊢ iprop(CapE (GF := GF) (C := C) kx n S ∗ emp) := sep_emp.2
    icases hK $$ HK with HK
    iapply (regLR_ghostC interp hk fun ls Z J _ hO hL hI hF hep _ => by
      subst hep
      obtain ⟨i, f, hi, hks, hhs⟩ := hL.show_hsO (by rw [hO]; exact he)
      iintro HZ HJ -
      imod (ct_issue (GF := GF) (⟨ls.ep, s, {s.atom}, c, f, .root⟩ : Ct C)) $$ HZ with ⟨%Z', %hZ', HZ, %k, Hk⟩
      imodintro
      iexists insert ⟨ls.ep, s, {s.atom}, c, f, .root⟩ ls.I, ls.F, Z', J
      iframe HZ HJ
      isplitl []
      · ipureintro; exact ⟨theorem_N hL (.issueRoot s i c f hi hks hhs), by rw [hZ', hI], hF⟩
      · iexists f; unfold FzRoot; iexists k; iexact Hk) $$ HR HK

end Lodger

end BorrowCheck.BL.Islands2
