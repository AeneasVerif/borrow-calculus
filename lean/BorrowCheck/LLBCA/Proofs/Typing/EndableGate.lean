module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.BC.Proofs.EndableGate
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Reorganization

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The reserved endable gate at another current lifetime**, from the gate at a dead current
    lifetime (Endable-ReservedLoan): its BC facts `kill(Γ, α) ⊢ toBC(c) ≤ p` and
    `forget(Γ, ∅, true, toBC(c))` are read off the old gate directly, with no round trip
    through LLBCα forgettability (S4, `reports/bc3-assess-s4-beta.md` §2.2). -/
theorem HasType.reservedEndableGate {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α α' : Option Lifetime} {p : BC.Value} {c : Value}
    (hD : D.WellFormed) (hmb : (BC.Value.mutBorrow α p c.toBC).WellFormedL D Δ.toBC)
    (hmbc : (BC.Value.mutBorrow α p c.toBC).Closed) (hd : BC.LftDead Γ α)
    (hgate : BC.Subtype D Δ.toBC Γ ∅ (.mutBorrow α p c.toBC) (.bot (.mutBorrow α p c.toBC))) :
    BC.Subtype D Δ.toBC Γ ∅ (.mutBorrow α' p c.toBC) (.bot (.mutBorrow α' p c.toBC)) := by
  obtain ⟨ht, hf⟩ := hgate.mutBorrow_selfBot_currentRec hD hmb hmbc
  rw [BC.LftCtx.kill_eq_of_dead hd] at ht
  exact ht.mutBorrow_selfBot hf

end BorrowCheck.LLBCA

end
