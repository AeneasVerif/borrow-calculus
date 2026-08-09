import BorrowCheck.BC.EvalRvalue

namespace BorrowCheck.BC

theorem Copy.implies_isCopyable (v v' : Value) (h : Copy v v') :
    v.isCopyable := by
  have key : ∀ n, ∀ {v v' : Value},
      Copy v v' → sizeOf v < n → v.isCopyable := by
    intro n
    induction n with
    | zero =>
        intro v v' h hsize
        omega
    | succ n ih =>
        intro v v' h hsize
        cases h with
        | lit hv _ =>
            subst hv
            rfl
        | shrBorrow hv _ =>
            subst hv
            rfl
        | tuple =>
            rename_i τs τs' hlen hcopy hv hv'
            subst hv
            have listKey : ∀ (τs τs' : List Value),
                (hlen : τs.length = τs'.length) →
                (∀ i (hi : i < τs.length), Copy τs[i] τs'[i]) →
                sizeOf (Value.tuple τs) < n + 1 →
                valuesCopyable τs := by
              intro τs
              induction τs with
              | nil =>
                  intro τs' hlen hcopy hsize
                  rfl
              | cons τ τs ihTail =>
                  intro τs' hlen hcopy hsize
                  cases τs' with
                  | nil =>
                      simp at hlen
                  | cons τ' τs' =>
                      simp only [List.length_cons, Nat.succ.injEq] at hlen
                      simp only [valuesCopyable, Bool.and_eq_true]
                      constructor
                      · exact ih (hcopy 0 (by simp)) (by
                          simp only [Value.tuple.sizeOf_spec,
                            List.cons.sizeOf_spec] at hsize
                          omega)
                      · exact ihTail τs' hlen
                          (fun i hi => by
                            have hc :=
                              hcopy (Nat.succ i) (by simp; omega)
                            change Copy τs[i] τs'[i] at hc
                            exact hc)
                          (by
                            simp only [Value.tuple.sizeOf_spec] at hsize ⊢
                            simp only [List.cons.sizeOf_spec] at hsize
                            omega)
            exact listKey τs τs' hlen hcopy hsize
        | shrLoan =>
            rename_i v' α τ hv hcopy
            subst hv
            exact @ih τ v' hcopy (by
              simp only [Value.shrLoan.sizeOf_spec] at hsize
              omega)
  exact key (sizeOf v + 1) h (Nat.lt_succ_self _)

end BorrowCheck.BC
