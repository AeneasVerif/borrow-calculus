module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.BC.Proofs.EndableGate
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Typing.HasType

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Value.Endable.resLoan_dead {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {p f : BC.Value}
    {c : Value} {ts : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.resLoan res ℓ α₀ α p c vis β₀ β f ts).WellFormed D Δ Γ Α true)
    {Γv : LftCtx} (hval : (Value.resLoan res ℓ α₀ α p c vis β₀ β f ts).AllValidLifetimes Γv)
    (he : (Value.resLoan res ℓ α₀ α p c vis β₀ β f ts).Endable D Δ Γ)
    (hd : BC.LftDead Γ α) (hdist : c.HiddenDistinct) :
    HasType D Δ Γ ∅ c p ∧ Forgettable₀ D Δ (.ext Γ) ∅ true c := by
  cases res with
  | false => exact (hw.2.2.2.2.2.2.2.1 rfl).2
  | true =>
      have hmb : (BC.Value.mutBorrow α p c.toBC).WellFormedL D Δ.toBC :=
        BC.Value.WellFormedL.mutBorrow_iff.mpr
          ⟨hw.2.2.2.2.1.symm, hw.2.2.2.2.2.2.2.2.2.1.toL, hw.2.2.2.1.toBC⟩
      simp only [Value.Endable] at he
      have hmbc : (BC.Value.mutBorrow α p c.toBC).Closed := by lcv_close
      obtain ⟨ht, hf⟩ := ((he.2 trivial).2 hd).mutBorrow_selfBot_currentRec hD hmb hmbc
      have hret : AlphaRetargetHidden Γ c.hiddenOf.toFinset
          (BC.LftSet.filterLe Γ (some α₀) Α) ∅ := by
        /- TODO(exadt-w3): every lifetime of `filter(Γ, α₀, Α)` dead. Not derivable: only the
           current lifetime `α` is dead, `α₀` may be live. The content `c` is well formed at
           `filter(Γ, α₀, Α)` (its folded fields may be typed through a live witness there),
           while the `res = false` clause of `Value.WellFormed` stores its forgettability at
           `∅`; by D-α the move `filter(Γ, α₀, Α) → ∅` is not available (decision needed,
           reports/exadt-par-w1.md). -/
        sorry
      exact ⟨HasType.of_subtype (by simpa only [BC.LftCtx.kill_eq_of_dead hd] using ht),
        Forgettable.of_toBC_inside hD hw.2.2.2.1 hret hdist rfl hf.toExt⟩

/-- The give-back gate of an endable reserved loan whose initial lifetime is dead,
    at any lifetime `α'` of the mutable borrow (plain BC subtyping, read off the
    endability of the BC image). -/
theorem Value.Endable.resLoan_dead_gate {vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {p f : BC.Value}
    {c : Value} {ts : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.resLoan true ℓ α₀ α p c vis β₀ β f ts).WellFormed D Δ Γ Α true)
    (he : (Value.resLoan true ℓ α₀ α p c vis β₀ β f ts).Endable D Δ Γ)
    (hd : BC.LftDead Γ α) (α' : Option Lifetime) :
    BC.Subtype D Δ.toBC Γ ∅ (.mutBorrow α' p c.toBC) (.bot (.mutBorrow α' p c.toBC)) := by
  have hmb : (BC.Value.mutBorrow α p c.toBC).WellFormedL D Δ.toBC :=
    BC.Value.WellFormedL.mutBorrow_iff.mpr
      ⟨hw.2.2.2.2.1.symm, hw.2.2.2.2.2.2.2.2.2.1.toL, hw.2.2.2.1.toBC⟩
  simp only [Value.Endable] at he
  have hmbc : (BC.Value.mutBorrow α p c.toBC).Closed := by lcv_close
  obtain ⟨ht, hf⟩ := ((he.2 trivial).2 hd).mutBorrow_selfBot_currentRec hD hmb hmbc
  rw [BC.LftCtx.kill_eq_of_dead hd] at ht
  exact BC.Subtype.mutBorrow_selfBot ht hf

end BorrowCheck.LLBCA

end
