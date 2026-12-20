module

public import BorrowCheck.LLBCA.Proofs.Path

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem set_same {A : Type} {xs : List A} {i : Nat} {v : A}
    (h : xs[i]? = some v) : xs.set i v = xs := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  subst v
  exact List.set_getElem_self hi

private theorem read_write_same {v w : Value} {P : PathElems}
    (hr : Read v P w) : Write v P w v := by
  induction hr with
  | base hp hv => exact .base hp hv.symm
  | ifThenElse hv hp hr ih => exact .ifThenElse hv hp hv ih
  | var hv hp hr ih => exact .var hv hp hv ih
  | derefBox hv hp hr ih => exact .derefBox hv hp hv ih
  | derefMutBorrow hv hp hr ih => exact .derefMutBorrow hv hp hv ih
  | pinnedMutBorrow hv hp hr ih => exact .pinnedMutBorrow hv hp hv ih
  | cyclicMutBorrow hv hp hr ih => exact .cyclicMutBorrow hv hp hv ih
  | virtualMutLoan hv hp hr ih => exact .virtualMutLoan hv hp hv ih
  | fakeMutLoan hv hp hr ih => exact .fakeMutLoan hv hp hv ih
  | bot hv hp hr ih => exact .bot hv hp hv ih
  | deadMutBorrow hv hp hr ih => exact .deadMutBorrow hv hp hv ih
  | deadShrBorrow hv hp hr ih => exact .deadShrBorrow hv hp hv ih
  | shrLoan hv hp hr ih => exact .shrLoan hv hp hv ih
  | resLoan hv hp hr ih => exact .resLoan hv hp hv ih
  | activatedResLoan hv hp hr ih => exact .activatedResLoan hv hp hv ih
  | activatedResBorrow hv hp hr ih => exact .activatedResBorrow hv hp hv ih
  | cyclicResLoan hv hp hr ih => exact .cyclicResLoan hv hp hv ih
  | fieldTuple hv hg hp hr ih =>
      exact .fieldTuple hv hg hp (by simpa only [set_same hg] using hv) ih
  | fieldAdt hv hg hp hr ih =>
      exact .fieldAdt hv hg hp (by simpa only [set_same hg] using hv) ih
  | fieldVariants hv hg hp hr ih =>
      exact .fieldVariants hv hg hp (by simpa only [set_same hg] using hv) ih

private theorem update_same {Ω : Env} {i : Nat} {v : Value}
    (h : Ω.lookup i = some v) : Ω.update i v = Ω := by
  cases Ω with
  | mk es U =>
      induction es generalizing i with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame =>
              exact congrArg (fun Ω : Env => Env.mk (.frame :: Ω.elems) U)
                (ih (by simpa [Env.lookup] using h))
          | binding b w =>
              cases i with
              | zero =>
                  have he : w = v := by simpa [Env.lookup] using h
                  subst w
                  rfl
              | succ i =>
                  exact congrArg (fun Ω : Env => Env.mk (.binding b w :: Ω.elems) U)
                    (ih (by simpa [Env.lookup] using h))

/-- Writing back the value just read leaves the root unchanged. -/
theorem Write.same_of_read {v w o : Value} {P : PathElems}
    (hr : Read v P w) (hw : Write v P w o) : o = v :=
  Write.det hw (read_write_same hr)

theorem write_same {Ω Ω' : Env} {π : Path} {v : Value}
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π v Ω') : Ω' = Ω := by
  cases hr with
  | base hl hv =>
      have hwself : EnvWrite Ω π v Ω :=
        .base hl (read_write_same hv) (update_same hl).symm
      exact hw.det hwself

end BorrowCheck.LLBCA.Call

end
