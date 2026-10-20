/-
  BorrowCheck.LLBCA.Proofs.Linkage — borrow/loan linkage predicates.

  `relatedMutb` is the relation `related_mutb` between a mutable loan and its
  borrow, stated in `doc/Proofs/llbca.typ` (§ Environments) as part of the
  environment invariant. `Value.MutBorrowLinked` and `Value.SharedBorrowLinked`
  are proof-side auxiliaries (retargeting); they come from a former section of
  the reference (source contracts and the replacement check) that it no longer
  contains.
-/
module

public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.Subtyping

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Cross-value relation between a mutable loan and its matching mutable borrow. -/
def relatedMutb (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) (α_l₀ α_b₀ : Lifetime)
    (τ_f τ_p : BC.Value) : Prop :=
  α_l₀ = α_b₀ ∧ SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ_p τ_f

/-- Every mutable borrow read in `v` has a matching mutable loan in `Ω`, whose
    future type is above the promise of the borrow.

    Proof-side auxiliary: no reference rule uses it. -/
def Value.MutBorrowLinked (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx)
    (Ω : Env) (v : Value) : Prop :=
  ∀ {Q : PathElems} {ℓ : LoanId} {α_b₀ : Lifetime}
    {α_b : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value},
    Read v Q (.mutBorrow ℓ α_b₀ α_b τ_p_0 τ_p v_c) →
    ∃ (π_l : Path) (vis : Bool) (α_l₀ α_l : Lifetime)
      (τ_f : BC.Value) (τs : List BC.Value),
      EnvRead Ω π_l (.mutLoan vis ℓ α_l₀ α_l τ_f τs) ∧
      relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p

/-- Every shared borrow read in `v` has a matching shared loan in `Ω`, whose
    lifetime is below the initial lifetime of the borrow and whose value is a
    shared subtype of the initial type of the borrow.

    Proof-side auxiliary: no reference rule uses it. -/
def Value.SharedBorrowLinked (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (v : Value) : Prop :=
  ∀ {Q : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
    {τ : BC.Value},
    Read v Q (.shrBorrow ℓ α₀ τ₀ α τ) →
    ∃ (π_l : Path) (vis : Bool) (β : Option Lifetime) (v_l : Value),
      EnvRead Ω π_l (.shrLoan vis ℓ β v_l) ∧
      BC.LftLe Γ (some α₀) β ∧
      SharedSubtypeVT D Δ Γ v_l τ₀

end BorrowCheck.LLBCA

end
