module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.Transitivity

@[expose] public section

namespace BorrowCheck.BC

theorem Subtype.selfBot_iff_forgettable {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ) :
    Subtype D Δ Γ Α v (.bot v) ↔ Forgettable D Δ Γ Α false v := by
  constructor
  · intro hs
    exact Forgettable.of_subtype hD hw hs (.bot rfl)
  · intro hf
    exact .bot rfl rfl hf (.refl rfl)

theorem Subtype.mutBorrow_selfBot_current {α : Option Lifetime} {p c : Value}
    (hD : D.WellFormed) (hw : (Value.mutBorrow α p c).WellFormed D Δ)
    (hs : Subtype D Δ Γ ∅ (.mutBorrow α p c) (.bot (.mutBorrow α p c))) :
    Subtype D Δ (Γ.kill α) ∅ c p ∧ Forgettable D Δ Γ ∅ true c := by
  have hf := (Subtype.selfBot_iff_forgettable hD hw).mp hs
  cases hf with
  | mutBorrow he ht hc => cases he; exact ⟨ht, hc⟩
  | lit he | var he | tuple he | box he | shrBorrow he | mutLoan he | shrLoan he
  | resBorrow he | resLoan he | adt he | cons he | struct he | bot he | fnPtr he => cases he
  | symbolic he => cases he
  | ifThenElse he => cases he

theorem Subtype.mutBorrow_selfBot {α : Option Lifetime} {p c : Value}
    (ht : Subtype D Δ Γ ∅ c p) (hf : Forgettable D Δ Γ ∅ true c) :
    Subtype D Δ Γ ∅ (.mutBorrow α p c) (.bot (.mutBorrow α p c)) :=
  .bot rfl rfl (.mutBorrow rfl (ht.mono (Ctx.Le.kill_self Γ α)) hf) (.refl rfl)

theorem Subtype.selfBot_of_subtype {a b : Value}
    (hD : D.WellFormed) (hw : a.WellFormed D Δ)
    (hs : Subtype D Δ Γ Α a b) (hg : Subtype D Δ Γ Α b (.bot b)) :
    Subtype D Δ Γ Α a (.bot a) :=
  .bot rfl rfl (Forgettable.of_subtype hD hw (.transRule hs hg) (.bot rfl)) (.refl rfl)

theorem Value.Endable.resLoan_dead {α β : Option Lifetime} {p c f : Value}
    (hD : D.WellFormed) (hw : (Value.resLoan α p c β f).WellFormed D Δ)
    (he : (Value.resLoan α p c β f).Endable D Δ Γ) (hd : LftDead Γ α) :
    Subtype D Δ Γ ∅ c p ∧ Forgettable D Δ Γ ∅ true c := by
  obtain ⟨hpc, hpf, hp, hc, hf⟩ := Value.WellFormed.resLoan_iff.mp hw
  have hb : (Value.mutBorrow α p c).WellFormed D Δ :=
    Value.WellFormed.mutBorrow_iff.mpr ⟨hpc, hp, hc⟩
  obtain ⟨ht, hforget⟩ := (he.2.2 hd).mutBorrow_selfBot_current hD hb
  exact ⟨by simpa only [LftCtx.kill_eq_of_dead hd] using ht, hforget⟩

end BorrowCheck.BC

end
