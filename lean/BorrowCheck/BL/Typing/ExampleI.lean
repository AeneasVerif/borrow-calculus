import BorrowCheck.Examples.Sec01_03_MutableReborrows.Ex01_MutReborrow.BorrowChecks
import BorrowCheck.BL.Typing.ResultI

/-! L8: the results apply to a real crate, through its own `borrowChecks : decls.BorrowChecks`: the mutable reborrow
    of `doc/BC/00-examples.typ` started from its frame is safe, and ends by a `return`. -/

namespace BorrowCheck.Examples.Sec01_03_MutableReborrows.Ex01_MutReborrow

theorem main_safe {S_e : BorrowCheck.PL.State}
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main []).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_entry_closed decls borrowChecks (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl .nil h rfl)

/--
info: 'BorrowCheck.Examples.Sec01_03_MutableReborrows.Ex01_MutReborrow.main_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms main_safe

end BorrowCheck.Examples.Sec01_03_MutableReborrows.Ex01_MutReborrow
