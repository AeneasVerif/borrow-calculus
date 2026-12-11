module

public import BorrowCheck.LLBCA.Proofs.Path

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Read.write_self {v old : Value} {P : PathElems} (h : Read v P old) :
    Write v P old v := by
  induction h with
  | ifThenElse hv hP hr ih => exact .ifThenElse hv hP hv ih
  | base hP hv => exact .base hP hv.symm
  | var hv hP hr ih => exact .var hv hP hv ih
  | derefBox hv hP hr ih => exact .derefBox hv hP hv ih
  | derefMutBorrow hv hP hr ih => exact .derefMutBorrow hv hP hv ih
  | pinnedMutBorrow hv hP hr ih => exact .pinnedMutBorrow hv hP hv ih
  | cyclicMutBorrow hv hP hr ih => exact .cyclicMutBorrow hv hP hv ih
  | virtualMutLoan hv hP hr ih => exact .virtualMutLoan hv hP hv ih
  | fakeMutLoan hv hP hr ih => exact .fakeMutLoan hv hP hv ih
  | resLoan hv hP hr ih => exact .resLoan hv hP hv ih
  | activatedResLoan hv hP hr ih => exact .activatedResLoan hv hP hv ih
  | activatedResBorrow hv hP hr ih => exact .activatedResBorrow hv hP hv ih
  | cyclicResLoan hv hP hr ih => exact .cyclicResLoan hv hP hv ih
  | shrLoan hv hP hr ih => exact .shrLoan hv hP hv ih
  | bot hv hP hr ih => exact .bot hv hP hv ih
  | deadMutBorrow hv hP hr ih => exact .deadMutBorrow hv hP hv ih
  | deadShrBorrow hv hP hr ih => exact .deadShrBorrow hv hP hv ih
  | @fieldTuple v old vi vs i P Q hv hg hP hr ih =>
      have hset : vs.set i vi = vs := by
        obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
        rw [← he, List.set_getElem_self]
      exact .fieldTuple hv hg hP (by rw [hset]; exact hv) ih
  | @fieldAdt v old vi T n cons αs ts vs _ _ _ i P Q hv hg hP hr ih =>
      have hset : vs.set i vi = vs := by
        obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
        rw [← he, List.set_getElem_self]
      exact .fieldAdt hv hg hP (by rw [hset]; exact hv) ih
  | @fieldVariants v old vi T n ts vs V i P Q hv hg hP hr ih =>
      have hset : vs.set i vi = vs := by
        obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
        rw [← he, List.set_getElem_self]
      exact .fieldVariants hv hg hP (by rw [hset]; exact hv) ih

end BorrowCheck.LLBCA

end
