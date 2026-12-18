module

public import BorrowCheck.BL.Logic.ModelLdThm

@[expose] public section

/-! The lodger's model, what the laws that keep the epoch read: under `LInvV`, the step that issues each certificate
    (`issue_show` / `_key` / `_claim`, `fin_fz`, `fin_in`) and the agreements of current certificates. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.Islands2

open Seat
open Islands (IWorld)
open Islands.IWorld (dead)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] [Liens W C]

theorem LInvV.cur {ls : LSt W C} (hL : LInvV ls) {z : Ct C} (hz : ls.Cur z) :
    ∃ i, ls.st.get z.t = some i ∧ HS i z.c z.f ∧ Locked ls.st z.t z.d :=
  (hL.base.z1 z hz.1 hz.2.1 hz.2.2).imp fun _ ⟨hi, hc, hl⟩ =>
    ⟨hi, hc, Seat.Locked.congr (st := ls.nv.st) (st' := ls.st) (fun _ => rfl) rfl hl⟩

theorem LInvV.inFp {ls : LSt W C} (hL : LInvV ls) {z : Ct C} (hz : ls.Cur z) {e : End C} (he : e ∈ z.f) :
    ls.nv.st.Loc e := by
  obtain ⟨i, hi, hc, -⟩ := hL.cur hz
  exact .inr ⟨z.t, i, hi, by rw [hc.fp]; exact he⟩

/-- A show end of a current certificate: its island holds exactly its code. -/
theorem LInvV.show_hs {ls : LSt W C} (hL : LInvV ls) {z : Ct C} (hz : ls.Cur z) {t : Slot} {k : C}
    (he : End.show t k ∈ z.f) : ∃ j ft, ls.st.get t = some j ∧ j.kind = .show ∧ HS j k ft := by
  obtain ⟨j, hj, hkd, hke, ho⟩ := hL.base.inv.part.show_agree t k (hL.inFp hz he)
  have hjk : j.kind = .show ∧ j.code = k := by
    unfold Isl.keyEnd at hke; split at hke <;> cases hke; exact ⟨‹_›, rfl⟩
  obtain ⟨ct, ft, hct⟩ := HS.of_inPlace ho fun hg => by
    have := (hL.base.inv.rd.shown t j hj hjk.1 hg).2; rw [this] at hkd; cases hkd
  have hct' : ct = k := (hL.base.exactAll t j ct ft hj hct).trans hjk.2
  subst hct'
  exact ⟨j, ft, hj, hjk.1, hct⟩

theorem LInvV.issue_show {ls : LSt W C} (hL : LInvV ls) {z : Ct C} (hz : ls.Cur z) {t : Slot} {k : C}
    (he : End.show t k ∈ z.f) : ∃ ft, LStep ls { ls with I := insert ⟨ls.ep, t, z.d, k, ft, .child⟩ ls.I } := by
  obtain ⟨j, ft, hj, -, hct⟩ := hL.show_hs hz he
  exact ⟨ft, .issueChild z _ t z.d j k ft hz he ⟨rfl, rfl⟩ hj hct⟩

theorem LInvV.issue_key {ls : LSt W C} (hL : LInvV ls) {z : Ct C} (hz : ls.Cur z) {t : Slot} {m : Mode} {k p : C}
    (he : End.key t m k p ∈ z.f) (hta : ¬ dead ls.st.w t.atom) :
    ∃ ft, LStep ls { ls with I := insert ⟨ls.ep, t, insert t.atom z.d, k, ft, .child⟩ ls.I } := by
  obtain ⟨j, hj, hkd, hke, ho⟩ := hL.base.inv.part.key_agree t m k p (hL.inFp hz he)
  obtain ⟨ct, ft, hct⟩ := HS.of_inPlace ho fun hg => hta ((hL.base.inv.live t j hj).1 hg (.inl hkd))
  have hjk : j.kind = .key m ∧ j.code = k := by
    unfold Isl.keyEnd at hke; split at hke <;> cases hke; exact ⟨‹_›, rfl⟩
  have hct' : ct = k := (hL.base.exactAll t j ct ft hj hct).trans hjk.2
  subst hct'
  exact ⟨ft, .issueChild z _ t _ j ct ft hz he ⟨rfl, rfl, hta⟩ hj hct⟩

/-- Across an ended claim: the child, below the promise through the log, then its final certificate. -/
theorem LInvV.issue_claim [Laws W C] {ls : LSt W C} (hL : LInvV ls) {z : Ct C} (hz : ls.Cur z) {t : Slot} {p : C}
    (he : End.claim t p ∈ z.f) (hd : dead ls.st.w t.atom) :
    ∃ ct ft, Sat ls.Lg (dead ls.st.w) ls.st.w ct p ∧
      LStep ls { ls with I := insert ⟨ls.ep, t, z.d, ct, ft, .child⟩ ls.I } ∧
      LStep { ls with I := insert ⟨ls.ep, t, z.d, ct, ft, .child⟩ ls.I }
        { ls with I := insert ⟨ls.ep, t, z.d, ct, ft, .child⟩ ls.I, F := insert (t, ct, ft) ls.F } := by
  obtain ⟨j, hj, hjp, hg, hjk⟩ := hL.base.inv.part.claim_agree t p (hL.inFp hz he)
  obtain ⟨ct, ft, hct⟩ := HS.of_inPlace (fun ho => hL.base.inv.part.out_alive t j hj ho hd) hg
  refine ⟨ct, ft, ?_, .issueChild z _ t z.d j ct ft hz he ⟨rfl, rfl, hd⟩ hj hct, ?_⟩
  · rw [← hjp]; exact deadSat hL.base.inv hL.base.exactAll hj hct hd hjk
  · exact .finFz ⟨ls.ep, t, z.d, ct, ft, .child⟩ ⟨Set.mem_insert _ _, rfl, hz.2.2⟩ hd

theorem LInvV.fin_fz {ls : LSt W C} {z : Ct C} (hz : ls.Cur z) (hd : dead ls.st.w z.t.atom) :
    LStep ls { ls with F := insert (z.t, z.c, z.f) ls.F } :=
  .finFz z hz hd

end Lodger

end BorrowCheck.BL.Islands2
