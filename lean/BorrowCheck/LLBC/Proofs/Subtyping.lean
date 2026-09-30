module

public import BorrowCheck.LLBC.Subtyping

@[expose] public section

namespace BorrowCheck.LLBC

private theorem values_mem_loans {ℓ : LoanId} {vs : List Value} :
    ℓ ∈ Values.loans vs ↔ ∃ v ∈ vs, ℓ ∈ v.loans := by
  induction vs with
  | nil => simp [Values.loans]
  | cons v vs ih => simp [Values.loans, ih]

/-- A reserved identifier can occur in the result only if it was already in
    the source. In particular, seeding with the caller's identifiers prevents capture. -/
theorem Subtype.reserved_loan {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype Λ v v') :
    ∀ {ℓ : LoanId}, ℓ ∈ Λ → ℓ ∈ v'.loanSet → ℓ ∈ v.loanSet := by
  induction h with
  | refl he =>
      subst he
      intro ℓ hΛ hm
      exact hm
  | transRule h₁ h₂ ih₁ ih₂ =>
      intro ℓ hΛ hm
      exact ih₁ hΛ (ih₂ (Finset.mem_union_left _ hΛ) hm)
  | mutBorrow hv hv' hs ih | shrLoan hv hv' hs ih | resLoan hv hv' hs ih =>
      subst hv; subst hv'
      intro ℓ hΛ hm
      simp only [Value.loanSet, Value.loans, List.mem_toFinset, List.mem_cons] at hm ⊢
      rcases hm with rfl | hm
      · exact Or.inl rfl
      · right
        have hi := ih (Finset.mem_insert_of_mem hΛ)
          (by simpa only [Value.loanSet, List.mem_toFinset] using hm)
        simpa only [Value.loanSet, List.mem_toFinset] using hi
  | box hv hv' hs ih =>
      subst hv; subst hv'
      intro ℓ hΛ hm
      exact ih hΛ hm
  | shrLoanLeft hv hs ih =>
      subst hv
      intro ℓ hΛ hm
      have hi := ih (Finset.mem_insert_of_mem hΛ) hm
      simp only [Value.loanSet, Value.loans, List.mem_toFinset, List.mem_cons]
      right
      simpa only [Value.loanSet, List.mem_toFinset] using hi
  | shrLoanRight hv' hnew hsource hs ih =>
      subst hv'
      intro ℓ hΛ hm
      simp only [Value.loanSet, Value.loans, List.mem_toFinset, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact (hnew hΛ).elim
      · exact ih (Finset.mem_insert_of_mem hΛ)
          (by simpa only [Value.loanSet, List.mem_toFinset] using hm)
  | tuple hv hv' hlen hs ih | adt hv hv' hlen hs ih =>
      rename_i vs vs'
      subst hv; subst hv'
      intro ℓ hΛ hm
      simp only [Value.loanSet, Value.loans, List.mem_toFinset, values_mem_loans] at hm ⊢
      obtain ⟨w, hw, hloan⟩ := hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi' : i < vs.length := by omega
      have hreserve := Finset.mem_union_left
        (Value.tuple (vs'.take i)).loanSet
        (Finset.mem_union_left (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet hΛ)
      have hbefore := ih i hi' hreserve
        (by simpa only [Value.loanSet, List.mem_toFinset] using hloan)
      exact ⟨vs[i], List.getElem_mem hi',
        by simpa only [Value.loanSet, List.mem_toFinset] using hbefore⟩

end BorrowCheck.LLBC

end
