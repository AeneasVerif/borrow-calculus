import BorrowCheck.LLBCA.Proofs.Subtyping
import BorrowCheck.LLBCA.Path

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLe Path)

/-- The immutable contracts relating a concrete mutable loan to its matching borrow. -/
def RelatedMutBorrow (Γ : LftCtx)
    (α₀ α : Lifetime) (τ_f : BC.Value)
    (α'₀ : Lifetime) (α' : Option Lifetime) (τ_p : BC.Value) : Prop :=
  α'₀ = α₀ ∧
  LftLe Γ α' (some α'₀) ∧
  LftLe Γ (some α₀) (some α) ∧
  BC.Subtype Γ τ_p τ_f

/-- Every concrete mutable loan stores a valid sequence of future-type views. -/
def Env.MutLoanInvariant (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {π : Path} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value},
    EnvRead Ω π (.mutLoan ℓ α₀ α τ_f τs) →
    LftLe Γ (some α₀) (some α) ∧
    subtypeSequence Γ τ_f τs

/-- Concrete mutable loans and mutable borrows are linked in both directions. -/
def Env.MutLinks (Γ : LftCtx) (Ω : Env) : Prop :=
  (∀ {π_l : Path} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π_l (.mutLoan ℓ α₀ α τ_f τs) →
      ∃ π_b α'₀ α' τ_p v_cur,
        EnvRead Ω π_b (.mutBorrow ℓ α'₀ α' τ_p v_cur) ∧
        BC.Path.Disjoint π_l π_b ∧
        RelatedMutBorrow Γ α₀ α τ_f α'₀ α' τ_p) ∧
  (∀ {π_b : Path} {ℓ : LoanId} {α'₀ : Lifetime}
      {α' : Option Lifetime} {τ_p : BC.Value} {v_cur : Value},
      EnvRead Ω π_b (.mutBorrow ℓ α'₀ α' τ_p v_cur) →
      ∃ π_l α₀ α τ_f τs,
        EnvRead Ω π_l (.mutLoan ℓ α₀ α τ_f τs) ∧
        BC.Path.Disjoint π_l π_b ∧
        RelatedMutBorrow Γ α₀ α τ_f α'₀ α' τ_p)

/-- Every VML stores a valid future sequence and hides a value below its base future type. -/
def Env.VmlInvariant (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {π : Path} {α₀ α : Option Lifetime} {v : Value}
    {τ_f : BC.Value} {τs : List BC.Value},
    EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs) →
    LftLe Γ α₀ α ∧
    subtypeSequence (Γ.kill α) τ_f τs ∧
    HasType (Γ.kill α) v τ_f ∧
    Forgettable Γ α₀ true v

end BorrowCheck.LLBCA
