module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.Transitivity
public import BorrowCheck.BC.Proofs.ForgetInversion
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.BC.Proofs.LftMorph
public import BorrowCheck.BC.Proofs.ReplaceDeadSubst
public import BorrowCheck.Tactics.SubstFree

@[expose] public section

namespace BorrowCheck.BC

theorem Subtype.selfBot_iff_forgettable {v : Ty} :
    Subtype D Δ Γ Α v (.bot v) ↔ Forgettable D Δ Γ Α false v := by
  constructor
  · intro hs
    exact .subtype hs (.bot rfl)
  · intro hf
    exact .botOld rfl rfl hf (.refl) nofun

theorem Subtype.mutBorrow_selfBot_current {α : Option Lifetime} {p c : Ty}
    (hD : D.WellFormed) (hw : (Ty.mutBorrow α p c).WellFormed D Δ)
    (hs : Subtype D Δ Γ ∅ (.mutBorrow α p c) (.bot (.mutBorrow α p c))) :
    Subtype D Δ (Γ.killOpt α) ∅ c p ∧ Forgettable D Δ Γ ∅ true c := by
  have hinv := Forgettable.mutBorrow_inv hD hw (Subtype.selfBot_iff_forgettable.mp hs)
  rw [LftSet.filterLe_empty] at hinv
  exact hinv

/-- `Subtype.mutBorrow_selfBot_current` under structural well-formedness only. -/
theorem Subtype.mutBorrow_selfBot_currentRec {α : Option Lifetime} {p c : Ty}
    (hD : D.WellFormed) (hw : (Ty.mutBorrow α p c).WellFormedL D Δ)
    (hlc : (Ty.mutBorrow α p c).Closed)
    (hs : Subtype D Δ Γ ∅ (.mutBorrow α p c) (.bot (.mutBorrow α p c))) :
    Subtype D Δ (Γ.killOpt α) ∅ c p ∧ Forgettable D Δ Γ ∅ true c := by
  exact Subtype.mutBorrow_selfBot_current hD (hw.toWF hlc) hs

theorem Subtype.mutBorrow_selfBot {α : Option Lifetime} {p c : Ty}
    (ht : Subtype D Δ Γ ∅ c p) (hf : Forgettable D Δ Γ ∅ true c) :
    Subtype D Δ Γ ∅ (.mutBorrow α p c) (.bot (.mutBorrow α p c)) :=
  .botOld rfl rfl (.mutBorrow rfl (ht.mono (Ctx.Le.kill_self Γ α)) hf.of_empty_alpha)
    (.refl) nofun

theorem Subtype.selfBot_of_subtype {a b : Ty}
    (hs : Subtype D Δ Γ Α a b) (hg : Subtype D Δ Γ Α b (.bot b)) :
    Subtype D Δ Γ Α a (.bot a) :=
  .botOld rfl rfl (.subtype (SubtypeM.trans hs hg) (.bot rfl)) (.refl) nofun

/-- The obligation `Env.Endable-ReservedLoan` puts on a dead reserved loan. -/
theorem Ty.Endable.resLoan_bot {α β : Option Lifetime} {p c f : Ty}
    (he : (Ty.resLoan α p c β f).Endable D Δ Γ) (hd : LftDead Γ α) :
    Subtype D Δ Γ ∅ (.mutBorrow α p c) (.bot (.mutBorrow α p c)) := by
  cases he with
  | resLoan heq _ _ hdead =>
    injection heq
    subst_free
    exact hdead hd
  | _ => simp only [reduceCtorEq] at *

theorem Ty.Endable.resLoan_dead {α β : Option Lifetime} {p c f : Ty}
    (hD : D.WellFormed) (hw : (Ty.resLoan α p c β f).WellFormed D Δ)
    (he : (Ty.resLoan α p c β f).Endable D Δ Γ) (hd : LftDead Γ α) :
    Subtype D Δ Γ ∅ c p ∧ Forgettable D Δ Γ ∅ true c := by
  obtain ⟨hpc, -, hp, hc, -, hα, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
  have hb : (Ty.mutBorrow α p c).WellFormed D Δ :=
    Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hp, hc, hα⟩
  obtain ⟨ht, hforget⟩ := (he.resLoan_bot hd).mutBorrow_selfBot_current hD hb
  exact ⟨by simpa only [LftCtx.kill_eq_of_dead hd] using ht, hforget⟩

/-- `Ty.Endable.resLoan_dead` under structural well-formedness only. -/
theorem Ty.Endable.resLoan_deadRec {α β : Option Lifetime} {p c f : Ty}
    (hD : D.WellFormed) (hw : (Ty.resLoan α p c β f).WellFormedL D Δ)
    (hlc : (Ty.resLoan α p c β f).Closed)
    (he : (Ty.resLoan α p c β f).Endable D Δ Γ) (hd : LftDead Γ α) :
    Subtype D Δ Γ ∅ c p ∧ Forgettable D Δ Γ ∅ true c := by
  obtain ⟨hpc, -, hp, hc, -⟩ := Ty.WellFormedL.resLoan_iff.mp hw
  have hb : (Ty.mutBorrow α p c).WellFormedL D Δ :=
    Ty.WellFormedL.mutBorrow_iff.mpr ⟨hpc, hp, hc⟩
  have hblc : (Ty.mutBorrow α p c).Closed := ⟨hlc.1, hlc.2.1, hlc.2.2.1⟩
  obtain ⟨ht, hforget⟩ := (he.resLoan_bot hd).mutBorrow_selfBot_currentRec hD hb hblc
  exact ⟨by simpa only [LftCtx.kill_eq_of_dead hd] using ht, hforget⟩

end BorrowCheck.BC

end
