module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.Transitivity
public import BorrowCheck.Tactics.SubstFree

@[expose] public section

namespace BorrowCheck.BC

theorem Subtype.selfBot_iff_forgettable {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ) :
    Subtype D Δ Γ Α v (.bot v) ↔ Forgettable D Δ Γ Α false v := by
  constructor
  · intro hs
    exact Forgettable.of_subtype hD hw hs (.bot rfl)
  · intro hf
    exact .bot rfl rfl hf (.refl rfl) hw

theorem Subtype.mutBorrow_selfBot_current {α : Option Lifetime} {p c : Value}
    (hD : D.WellFormed) (hw : (Value.mutBorrow α p c).WellFormed D Δ)
    (hs : Subtype D Δ Γ ∅ (.mutBorrow α p c) (.bot (.mutBorrow α p c))) :
    Subtype D Δ (Γ.kill α) ∅ c p ∧ Forgettable D Δ Γ ∅ true c := by
  have hf := (Subtype.selfBot_iff_forgettable hD hw).mp hs
  cases hf with
  | mutBorrow he ht hc =>
    injection he
    subst_free
    exact ⟨ht, hc⟩
  | lit he | var he | tuple he | box he | shrBorrow he | mutLoan he | shrLoan he
  | resBorrow he | resLoan he | adt he | cons he | struct he | bot he | fnPtr he => cases he
  | symbolic he => cases he
  | ifThenElse he => cases he

/-- `Subtype.mutBorrow_selfBot_current` under structural well-formedness only. -/
theorem Subtype.mutBorrow_selfBot_currentRec {α : Option Lifetime} {p c : Value}
    (hD : D.WellFormed) (hw : (Value.mutBorrow α p c).WellFormedL D Δ)
    (hlc : (Value.mutBorrow α p c).Closed)
    (hs : Subtype D Δ Γ ∅ (.mutBorrow α p c) (.bot (.mutBorrow α p c))) :
    Subtype D Δ (Γ.kill α) ∅ c p ∧ Forgettable D Δ Γ ∅ true c := by
  have hf := Forgettable.of_subtypeRecV (inside := false) hD hw hlc hs (.bot rfl)
  cases hf with
  | mutBorrow he ht hc =>
    injection he
    subst_free
    exact ⟨ht, hc⟩
  | lit he | var he | tuple he | box he | shrBorrow he | mutLoan he | shrLoan he
  | resBorrow he | resLoan he | adt he | cons he | struct he | bot he | fnPtr he => cases he
  | symbolic he => cases he
  | ifThenElse he => cases he

theorem Subtype.mutBorrow_selfBot {α : Option Lifetime} {p c : Value}
    (ht : Subtype D Δ Γ ∅ c p) (hf : Forgettable D Δ Γ ∅ true c)
    (hw : (Value.mutBorrow α p c).WellFormed D Δ) :
    Subtype D Δ Γ ∅ (.mutBorrow α p c) (.bot (.mutBorrow α p c)) :=
  .bot rfl rfl (.mutBorrow rfl (ht.mono (Ctx.Le.kill_self Γ α)) hf) (.refl rfl) hw

theorem Subtype.selfBot_of_subtype {a b : Value}
    (hD : D.WellFormed) (hw : a.WellFormed D Δ)
    (hs : Subtype D Δ Γ Α a b) (hg : Subtype D Δ Γ Α b (.bot b)) :
    Subtype D Δ Γ Α a (.bot a) :=
  .bot rfl rfl (Forgettable.of_subtype hD hw (.transRule hs hg) (.bot rfl)) (.refl rfl) hw

/-- `Subtype.selfBot_of_subtype` under structural well-formedness only. -/
theorem Subtype.selfBot_of_subtypeRec {a b : Value}
    (hD : D.WellFormed) (hw : a.WellFormedL D Δ) (hlc : a.Closed)
    (hs : Subtype D Δ Γ Α a b) (hg : Subtype D Δ Γ Α b (.bot b))
    (hwf : a.WellFormed D Δ) :
    Subtype D Δ Γ Α a (.bot a) :=
  .bot rfl rfl (Forgettable.of_subtypeRecV hD hw hlc (.transRule hs hg) (.bot rfl)) (.refl rfl)
    hwf

/-- The obligation `Endable-ReservedLoan` puts on a dead reserved loan. -/
theorem Value.Endable.resLoan_bot {α β : Option Lifetime} {p c f : Value}
    (he : (Value.resLoan α p c β f).Endable D Δ Γ) (hd : LftDead Γ α) :
    Subtype D Δ Γ ∅ (.mutBorrow α p c) (.bot (.mutBorrow α p c)) := by
  cases he with
  | resLoan heq _ _ hdead =>
    injection heq
    subst_free
    exact hdead hd
  | _ => simp only [reduceCtorEq] at *

theorem Value.Endable.resLoan_dead {α β : Option Lifetime} {p c f : Value}
    (hD : D.WellFormed) (hw : (Value.resLoan α p c β f).WellFormed D Δ)
    (he : (Value.resLoan α p c β f).Endable D Δ Γ) (hd : LftDead Γ α) :
    Subtype D Δ Γ ∅ c p ∧ Forgettable D Δ Γ ∅ true c := by
  obtain ⟨hpc, -, hp, hc, -, hα, -⟩ := Value.WellFormed.resLoan_iff.mp hw
  have hb : (Value.mutBorrow α p c).WellFormed D Δ :=
    Value.WellFormed.mutBorrow_iff.mpr ⟨hpc, hp, hc, hα⟩
  obtain ⟨ht, hforget⟩ := (he.resLoan_bot hd).mutBorrow_selfBot_current hD hb
  exact ⟨by simpa only [LftCtx.kill_eq_of_dead hd] using ht, hforget⟩

/-- `Value.Endable.resLoan_dead` under structural well-formedness only. -/
theorem Value.Endable.resLoan_deadRec {α β : Option Lifetime} {p c f : Value}
    (hD : D.WellFormed) (hw : (Value.resLoan α p c β f).WellFormedL D Δ)
    (hlc : (Value.resLoan α p c β f).Closed)
    (he : (Value.resLoan α p c β f).Endable D Δ Γ) (hd : LftDead Γ α) :
    Subtype D Δ Γ ∅ c p ∧ Forgettable D Δ Γ ∅ true c := by
  obtain ⟨hpc, -, hp, hc, -⟩ := Value.WellFormedL.resLoan_iff.mp hw
  have hb : (Value.mutBorrow α p c).WellFormedL D Δ :=
    Value.WellFormedL.mutBorrow_iff.mpr ⟨hpc, hp, hc⟩
  have hblc : (Value.mutBorrow α p c).Closed := ⟨hlc.1, hlc.2.1, hlc.2.2.1⟩
  obtain ⟨ht, hforget⟩ := (he.resLoan_bot hd).mutBorrow_selfBot_currentRec hD hb hblc
  exact ⟨by simpa only [LftCtx.kill_eq_of_dead hd] using ht, hforget⟩

end BorrowCheck.BC

end
