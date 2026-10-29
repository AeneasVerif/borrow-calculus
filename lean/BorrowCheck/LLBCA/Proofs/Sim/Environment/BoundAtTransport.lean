/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.BoundAtTransport — relocation of the bounds of the
  bounded shared views (Lean-only proof device).

  `Value.BoundAt Ω U v` (the value `v` lies logically below a shared loan of `Ω` whose lifetime is
  a bound of `U`) only mentions the shared loans of `Ω` and its jump targets: it is kept by every
  environment change whose shared loans and jump targets are those of the previous environment
  (`Env.SharedLoansIn`), exactly as the saturation of the hidden constraints. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenSaturated
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeUpToSatB

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The bounds are kept by an environment change keeping the shared loans and the jump targets. -/
theorem Value.BoundAt.of_sharedLoansIn {Ω Ω' : Env} {U : List (Option Lifetime)} {v : Value}
    (hin : Env.SharedLoansIn Ω Ω') (h : Value.BoundAt Ω U v) : Value.BoundAt Ω' U v := by
  obtain ⟨π_o, vis, ℓ, ρ_o, w, hl, hρo, hlog⟩ := h
  obtain ⟨π', hl'⟩ := hin.1 hl
  exact ⟨π', vis, ℓ, ρ_o, w, hl', hρo, fun Γ ρ hρ => (hlog Γ ρ hρ).of_jumpsIn hin.2⟩

/-- The content of a shared loan is below it, for every bound list containing the loan's
    lifetime. -/
theorem Value.BoundAt.loanSelf {Ω : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {ρ_l : Option Lifetime} {v : Value} (hl : EnvRead Ω π_l (.shrLoan vis ℓ ρ_l v))
    {U : List (Option Lifetime)} (hU : ρ_l ∈ U) : Value.BoundAt Ω U v :=
  ⟨π_l, vis, ℓ, ρ_l, v, hl, hU, fun _ _ _ => .read (Read.base rfl rfl) ShcPath.nil⟩

end BorrowCheck.LLBCA

end
