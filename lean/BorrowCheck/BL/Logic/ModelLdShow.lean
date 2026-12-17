module

public import BorrowCheck.BL.Logic.ModelLdIss

@[expose] public section

/-! The log step that I-10 `fin_show` needs and `LStep` does not have: (fin-show), the final certificate of a dead
    shown island in place. Its preservation, beside THEOREM N. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.Islands2

open Seat
open Islands (IWorld)
open Islands.IWorld (dead)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] [Liens W C]

/-- (fin-show): a dead shown island in place. -/
def FinShowPre (ls : LSt W C) (s : Slot) (c : C) (f : Finset (End C)) : Prop :=
  dead ls.st.w s.atom ∧ ∃ i, ls.st.get s = some i ∧ i.kind = .show ∧ HS i c f

variable [Laws W C] [LienLaws W C]

theorem lInv_finShow {ls : LSt W C} (hL : LInv ls) {s : Slot} {c : C} {f : Finset (End C)}
    (h : FinShowPre ls s c f) : LInv { ls with F := insert (s, c, f) ls.F } := by
  obtain ⟨hd, i, hi, hk, hc⟩ := h
  have hsub : ls.F ⊆ insert (s, c, f) ls.F := Set.subset_insert _ _
  refine ⟨hL.inv.mono (LJ.mono hsub), hL.exactAll, hL.log.issue hi hd hc, ?_, ?_, ?_, hL.z1, hL.idx, hL.issTab,
    hL.cap⟩
  · intro t₁ c₁ f₁ hm i' hi' hk'
    rcases hm with hm | hm
    · cases hm; rw [hi] at hi'; cases hi'; exact absurd hk hk'
    · exact (hL.finSat t₁ c₁ f₁ hm i' hi' hk').mono (LJ.mono hsub) (fun _ h => h) (IWorld.le_refl _)
  · intro c₁ hc₁
    refine hL.clProm c₁ ?_
    rcases hc₁ with h₁ | ⟨t', f', hm⟩ | h₃
    · exact .inl h₁
    · rcases hm with hm | hm
      · cases hm; exact .inl ⟨s, i, hi, .inr ⟨f, hc⟩⟩
      · exact .inr (.inl ⟨t', f', hm⟩)
    · exact .inr (.inr h₃)
  · intro z hz hr ha
    obtain ⟨j, hj, hkj, hg, hsm⟩ := hL.root z hz hr ha
    exact ⟨j, hj, hkj, hg, LienLaws.same_mono (LJ.mono hsub) (fun _ h => h) hsm⟩

theorem lInvV_finShow {ls : LSt W C} (hL : LInvV ls) {s : Slot} {c : C} {f : Finset (End C)}
    (h : FinShowPre ls s c f) : LInvV { ls with F := insert (s, c, f) ls.F } :=
  ⟨lInv_finShow hL.base h, hL.views⟩

/-- A show end in the outside set: its island is shown, of that code, and in place. -/
theorem LInvV.show_out {ls : LSt W C} (hL : LInvV ls) {s : Slot} {c : C} (he : End.show s c ∈ ls.st.O) :
    ∃ i f, ls.st.get s = some i ∧ i.kind = .show ∧ HS i c f := by
  obtain ⟨j, hj, hkd, hke, ho⟩ := hL.base.inv.part.show_agree s c (.inl he)
  have hjk : j.kind = .show ∧ j.code = c := by
    unfold Isl.keyEnd at hke; split at hke <;> cases hke; exact ⟨‹_›, rfl⟩
  obtain ⟨ct, ft, hct⟩ := HS.of_inPlace ho fun hg => by
    have := (hL.base.inv.rd.shown s j hj hjk.1 hg).2; rw [this] at hkd; cases hkd
  have hct' : ct = c := (hL.base.exactAll s j ct ft hj hct).trans hjk.2
  subst hct'
  exact ⟨j, ft, hj, hjk.1, hct⟩

end Lodger

end BorrowCheck.BL.Islands2
