module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.BC.Proofs.EndableGate
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Reorganization

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A dead reservation of an endable *activated* (`res = true`) reserved loan gives back
    its current at the promise and the current is forgettable, both in BC, in the BC
    context `Γ` that `Value.Endable` reads. -/
theorem Value.Endable.resLoan_dead {vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {p f : BC.Value}
    {c : Value} {ts : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.resLoan true ℓ α₀ α p c vis β₀ β f ts).WellFormed D Δ Γ Α true)
    (he : (Value.resLoan true ℓ α₀ α p c vis β₀ β f ts).Endable D Δ Γ)
    (hd : BC.LftDead Γ α) :
    HasType D Δ Γ ∅ c p ∧ BC.Forgettable D Δ.toBC Γ ∅ true c.toBC := by
  have hmb : (BC.Value.mutBorrow α p c.toBC).WellFormedL D Δ.toBC :=
    BC.Value.WellFormedL.mutBorrow_iff.mpr
      ⟨hw.2.2.2.2.1.symm, hw.2.2.2.2.2.2.2.2.2.1.toL, hw.2.2.2.1.toBC⟩
  simp only [Value.Endable] at he
  have hmbc : (BC.Value.mutBorrow α p c.toBC).Closed := by lcv_close
  obtain ⟨ht, hf⟩ := ((he.2 trivial).2 hd).mutBorrow_selfBot_currentRec hD hmb hmbc
  exact ⟨by simpa only [HasType, BC.LftCtx.kill_eq_of_dead hd] using ht, hf⟩

theorem HasType.reservedEndableGate {Γ : BC.LftCtx} {α : Option Lifetime} {p : BC.Value}
    {c : Value} (ht : HasType D Δ Γ ∅ c p) (hf : BC.Forgettable D Δ.toBC Γ ∅ true c.toBC) :
    BC.Subtype D Δ.toBC Γ ∅ (.mutBorrow α p c.toBC) (.bot (.mutBorrow α p c.toBC)) :=
  ht.mutBorrow_selfBot hf

end BorrowCheck.LLBCA

end
