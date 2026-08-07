import BorrowCheck.LLBCA.Env

namespace BorrowCheck.LLBCA

@[simp] theorem Value.loanSet_pair (v₁ v₂ : Value) :
    (Value.pair v₁ v₂).loanSet = v₁.loanSet ∪ v₂.loanSet := by
  ext ℓ
  simp [Value.loanSet, Value.loans]

@[simp] theorem Value.loanSet_mutBorrow (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ : BC.Value) (v : Value) :
    (Value.mutBorrow ℓ α₀ α τ v).loanSet = insert ℓ v.loanSet := by
  ext k
  simp [Value.loanSet, Value.loans]

@[simp] theorem Value.loanSet_shrLoan (ℓ : LoanId) (α : Option Lifetime) (v : Value) :
    (Value.shrLoan ℓ α v).loanSet = insert ℓ v.loanSet := by
  ext k
  simp [Value.loanSet, Value.loans]

@[simp] theorem Value.loanSet_virtualMutLoan (α₀ α : Lifetime) (v : Value)
    (τ_f : BC.Value) (τs : List BC.Value) :
    (Value.virtualMutLoan α₀ α v τ_f τs).loanSet = v.loanSet := by
  rfl

@[simp] theorem Value.loanSet_fakeMutLoan (α : Option Lifetime) (v : Value) :
    (Value.fakeMutLoan α v).loanSet = v.loanSet := by
  rfl

@[simp] theorem Value.loanSet_box (v : Value) :
    (Value.box v).loanSet = v.loanSet := by
  rfl

@[simp] theorem Value.loanSet_bot_some (v : Value) (τ : BC.Value) :
    (Value.bot (some v) τ).loanSet = v.loanSet := by
  rfl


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
