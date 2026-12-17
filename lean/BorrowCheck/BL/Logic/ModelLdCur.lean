module

public import BorrowCheck.BL.Logic.ModelLdIss

@[expose] public section

/-! The lodger's model, I-9's step: a ROOT of any index, its atom alive and its island not opened, is issued again at
    the current epoch; the old and the new code unfold, through the registry's log, to codes equal up to erased lenders. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.Islands2

open Seat
open Islands (IWorld)
open Islands.IWorld (dead)

namespace Lodger

/-- `same` read as its definition (`complete-proof-final.md` §1.7): both codes unfold to codes equal up to erased
    lenders. -/
class LienSameUnf (W C : Type) [IWorld W] [Codes W C] [Liens W C] : Prop where
  same_unf : ∀ {L : Slot → C → Prop} {D : Atom → Prop} {c c' : C}, Liens.same (W := W) L D c c' →
    ∃ R R', Liens.unfS (W := W) L D c R ∧ Liens.unfS (W := W) L D c' R' ∧ Liens.reqE (W := W) R R'

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] [Liens W C]

theorem LInvV.refresh [Laws W C] [LienLaws W C] [LienSameUnf W C] {ls : LSt W C} (hL : LInvV ls) {m : Nat}
    {r : Slot} {q : C} {f : Finset (End C)} (hz : (⟨m, r, {r.atom}, q, f, .root⟩ : Ct C) ∈ ls.I)
    (ha : ¬ dead ls.st.w r.atom) (hr : r ∉ ls.opn) :
    ∃ c f', LStep ls { ls with I := insert ⟨ls.ep, r, {r.atom}, c, f', .root⟩ ls.I } ∧
      ∃ Q C', Liens.unfSC ls.st.w ls.Lg (dead ls.st.w) q Q ∧ Liens.unfSC ls.st.w ls.Lg (dead ls.st.w) c C' ∧
        Liens.reqE (W := W) Q C' := by
  obtain ⟨i, hi, hk, hng, hsame⟩ := hL.base.root _ hz rfl ha
  change ls.st.get r = some i at hi
  have hop : i.stage ≠ .opened := fun ho => hr ((hL.base.cap.2 r).2 ⟨i, hi, hk, ho⟩)
  obtain ⟨c, f', hc⟩ := HS.of_inPlace hop hng
  have hce : c = i.code := hL.base.exactAll r i c f' hi hc
  refine ⟨c, f', .issueRoot r i c f' hi hk hc, ?_⟩
  obtain ⟨R, R', h1, h2, hreq⟩ := LienSameUnf.same_unf (LienLaws.same_symm hsame)
  have hR := hL.base.resC
  refine ⟨R, R', hR q R (.inr (.inr ⟨_, hz, rfl, rfl⟩)) h1, ?_, hreq⟩
  rw [hce]
  exact hR i.code R' (.inl ⟨r, i, hi, .inl rfl⟩) h2

end Lodger

end BorrowCheck.BL.Islands2
