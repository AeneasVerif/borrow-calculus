module

public import BorrowCheck.BL.Spec.LdFreshWalk

@[expose] public section

/-! (`ldloan`) A BC input of `Rv-SharedBorrow-Loan` whose place enters a live shared loan: `x : &α' (&α τ₀, τ₁)`
    (a shared loan inside a tuple below another shared loan), `&x.0` at `β ≤ α` reuses the inner loan. -/

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC

theorem bc_placeProj_loan_in_shr {Γ : LftCtx} {Ω : Env} {x : String} {i : Nat} {τ₀ τ₁ : Ty} {α' α : Lifetime}
    (hx : Ω.pos x = some i) (hl : Ω.lookup i = some (.shrLoan (some α') (.tuple [.shrLoan (some α) τ₀, τ₁]))) :
    Env.PlaceProj Γ Ω ⟨x, [.tupleField 0]⟩ .noDerefShr (.shrLoan (some α) τ₀) ⟨i, [.loan, .field 0]⟩ :=
  .base rfl rfl hx hl (.enterShrLoan (α := some α') rfl rfl (by decide)
    (.fieldTuple (τs := [.shrLoan (some α) τ₀, τ₁]) rfl rfl rfl (by simp) (.base rfl rfl)))

theorem bc_shrBorrowLoan_in_shr {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {x : String} {i : Nat}
    {τ₀ τ₁ : Ty} {α' α β : Lifetime} (hx : Ω.pos x = some i)
    (hl : Ω.lookup i = some (.shrLoan (some α') (.tuple [.shrLoan (some α) τ₀, τ₁]))) (hβ : LftLive Γ β)
    (hαβ : LftGe Γ (some α) (some β)) (hv : Ty.ValidLifetimes Γ τ₀) :
    EvalRv D Δ Γ Ω (.shrBorrow ⟨x, [.tupleField 0]⟩) (.shrBorrow (some β) τ₀) Ω :=
  .shrBorrowLoan (P := []) rfl (bc_placeProj_loan_in_shr hx hl) hβ hαβ (.base rfl rfl) hv rfl

end BorrowCheck.BL
