module

public import BorrowCheck.BC.Proofs.BotRegion

@[expose] public section

namespace BorrowCheck.BC

/-! # Forgettability descends along its recursion (proof lemma)

`reports/bc3-hcs-design-v17.md` Revision 7, R7.1 (a): a node reached from a forgettable value
along the recursion of `Forgettable` (`Value.ForgetAt`: Forgettable-Box, -Tuple, constructor
fields, the current of Forgettable-MutableBorrow, the contents of Forgettable-MutableLoan and
-SharedLoan) is forgettable, for some enclosing-shared-loan set and some `inside` flag. At a
mutable borrow the descent uses the second premise of Forgettable-MutableBorrow only, not its
subtyping premise. -/

/-- **Forgettability descends along the recursion of `Forgettable`** (R7.1 (a)). -/
theorem Forgettable.descend {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ∀ {u m : Value}, Value.ForgetAt u m → ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool},
      u.WellFormed D Δ → Forgettable D Δ Γ Α inside u →
      ∃ (Α' : LftSet) (inside' : Bool), Forgettable D Δ Γ Α' inside' m := by
  intro u m h
  induction h with
  | nil => exact fun _ hf => ⟨_, _, hf⟩
  | box _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Value.WellFormed.box_iff.mp hw) hh
  | tuple hmem _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Value.WellFormed.tuple_iff.mp hw _ hmem) (hh _ hmem)
  | cons hmem _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih ((Value.WellFormed.cons_iff.mp hw).2.2 _ hmem) (hh _ hmem)
  | mutBorrow _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1 hh.2
  | mutLoan _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Value.WellFormed.mutLoan_iff.mp hw).1 hh.2.1
  | shrLoan _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Value.WellFormed.shrLoan_iff.mp hw).1 hh.2.1

end BorrowCheck.BC

end
