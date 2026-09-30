module

public import BorrowCheck.LLBC.Env
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace BorrowCheck.LLBC

theorem BoxId.exists_fresh (ids : Finset BoxId) : ∃ id_box, id_box ∉ ids := by
  refine ⟨⟨ids.sup BoxId.id + 1⟩, ?_⟩
  intro hmem
  have hle := Finset.le_sup (f := BoxId.id) hmem
  exact Nat.not_succ_le_self _ hle

end BorrowCheck.LLBC

end
