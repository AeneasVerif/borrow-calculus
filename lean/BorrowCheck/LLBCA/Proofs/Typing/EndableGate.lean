module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.BC.Proofs.EndableGate
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Reorganization

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Value.Endable.resLoan_dead {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {p f : BC.Value}
    {c : Value} {ts : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.resLoan res ℓ α₀ α p c vis β₀ β f ts).WellFormed D Δ Γ Α true)
    {Γv : BC.LftCtx} (hval : (Value.resLoan res ℓ α₀ α p c vis β₀ β f ts).AllValidLifetimes Γv)
    (he : (Value.resLoan res ℓ α₀ α p c vis β₀ β f ts).Endable D Δ Γ)
    (hd : BC.LftDead Γ α) :
    HasType D Δ Γ ∅ c p ∧ Forgettable D Δ Γ ∅ true c := by
  cases res with
  | false => exact (hw.2.2.2.2.2.2.2.1 rfl).2
  | true =>
      have hmb : (BC.Value.mutBorrow α p c.toBC).WellFormedRec D Δ.toBC :=
        BC.Value.WellFormedRec.mutBorrow_iff.mpr
          ⟨hw.2.2.2.2.1.symm, hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.1.toBC⟩
      simp only [Value.Endable] at he
      have hmbc : (BC.Value.mutBorrow α p c.toBC).LCv [] :=
        ⟨lftVar_LC_bind α [], hval.2.2.2.2.2.1.toLCv,
          (toBC_allLive (hw.2.2.2.1.weak hD) hval.2.2.2.2.1 rfl).toLCv⟩
      obtain ⟨ht, hf⟩ := ((he.2 trivial).2 hd).mutBorrow_selfBot_currentRec hD hmb hmbc
      exact ⟨by simpa only [HasType, BC.LftCtx.kill_eq_of_dead hd] using ht,
        Forgettable.of_toBC_inside hD hw.2.2.2.1 hval.2.2.2.2.1 rfl hf⟩

theorem HasType.reservedEndableGate {α : Option Lifetime} {p : BC.Value} {c : Value}
    {Αw : BC.LftSet} (hw : c.WellFormed D Δ Γ Αw true)
    (ht : HasType D Δ Γ ∅ c p) (hf : Forgettable D Δ Γ ∅ true c) :
    BC.Subtype D Δ.toBC Γ ∅ (.mutBorrow α p c.toBC) (.bot (.mutBorrow α p c.toBC)) :=
  ht.mutBorrow_selfBot (hf.toBC hw)

end BorrowCheck.LLBCA

end
