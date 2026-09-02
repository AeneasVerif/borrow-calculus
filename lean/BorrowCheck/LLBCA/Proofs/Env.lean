module

public import BorrowCheck.LLBCA.Env

@[expose] public section

namespace BorrowCheck.LLBCA

@[simp] theorem Value.loanSet_tuple (vs : List Value) :
    (Value.tuple vs).loanSet =
      (Values.loans vs).toFinset := by
  simp only [Value.loanSet, Value.loans]

theorem Values.loans_of_mem {v : Value} {vs : List Value}
    (hv : v ∈ vs) {ℓ : LoanId} (hℓ : ℓ ∈ v.loans) :
    ℓ ∈ Values.loans vs := by
  induction vs with
  | nil => simp at hv
  | cons head tail ih =>
      simp only [List.mem_cons] at hv
      simp only [Values.loans, List.mem_append]
      cases hv with
      | inl heq =>
          subst heq
          exact Or.inl hℓ
      | inr htail =>
          exact Or.inr (ih htail)

theorem Values.loans_of_getElem?_eq_some {vs : List Value} {i : Nat}
    {v : Value} (hget : vs[i]? = some v) {ℓ : LoanId}
    (hℓ : ℓ ∈ v.loans) :
    ℓ ∈ Values.loans vs := by
  obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp hget
  apply Values.loans_of_mem (v := v) (vs := vs)
  · rw [← heq]
    exact List.getElem_mem hi
  · exact hℓ

@[simp] theorem Value.loanSet_mutBorrow (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ : BC.Value) (v : Value) :
    (Value.mutBorrow ℓ α₀ α τ v).loanSet = insert ℓ v.loanSet := by
  ext k
  simp [Value.loanSet, Value.loans]

@[simp] theorem Value.loanSet_shrLoan (vis : Bool) (ℓ : LoanId) (α : Option Lifetime)
    (v : Value) :
    (Value.shrLoan vis ℓ α v).loanSet = insert ℓ v.loanSet := by
  ext k
  simp [Value.loanSet, Value.loans]

@[simp] theorem Value.loanSet_virtualMutLoan (α₀ α : Lifetime) (v : Value)
    (τ_f : BC.Value) (τs : List BC.Value) :
    (Value.virtualMutLoan α₀ α v τ_f τs).loanSet = v.loanSet := by
  simp only [Value.loanSet, Value.loans]

@[simp] theorem Value.loanSet_fakeMutLoan (α : Option Lifetime) (v : Value) :
    (Value.fakeMutLoan α v).loanSet = v.loanSet := by
  simp only [Value.loanSet, Value.loans]

@[simp] theorem Value.loanSet_box (v : Value) :
    (Value.box v).loanSet = v.loanSet := by
  simp only [Value.loanSet, Value.loans]

@[simp] theorem Value.loanSet_bot_some (v : Value) (τ : BC.Value) :
    (Value.bot (some v) τ).loanSet = v.loanSet := by
  simp only [Value.loanSet, Value.loans]


@[simp] theorem latestFuture_append (τ_f : BC.Value)
    (τs τs' : List BC.Value) :
    latestFuture τ_f (τs ++ τs') =
      latestFuture (latestFuture τ_f τs) τs' := by
  induction τs generalizing τ_f with
  | nil => rfl
  | cons τ τs ih => exact ih τ

@[simp] theorem Env.consAnonList_nil (env : Env) : Env.consAnonList [] env = env := rfl

@[simp] theorem Env.consAnonList_cons (v : Value) (vs : List Value) (env : Env) :
    Env.consAnonList (v :: vs) env = Env.consAnon v (Env.consAnonList vs env) := rfl


end BorrowCheck.LLBCA

end
