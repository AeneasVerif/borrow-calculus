/-
  BorrowCheck.LLBCA.Proofs.Typing.BoundAtBasic — relocation of the bounds of the bounded shared
  views (Lean-only proof device).

  `Value.BoundAt Ω U v` only mentions the shared loans of `Ω` and its jump targets (the cyclic
  mutable borrows and the cyclic reserved loans): it is kept by every environment change which
  relocates them unchanged. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedHiddenConstraints
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeBoundedDef

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The bounds are kept by an environment change relocating the shared loans and the jump
    targets unchanged. -/
theorem Value.BoundAt.relocate {Ω Ω' : Env} {U : List (Option Lifetime)} {v : Value}
    (hl : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {ρ : Option Lifetime} {v_l : Value},
      EnvRead Ω π (.shrLoan vis ℓ ρ v_l) → ∃ π', EnvRead Ω' π' (.shrLoan vis ℓ ρ v_l))
    (hj : Env.JumpsIn Ω Ω') (h : Value.BoundAt Ω U v) : Value.BoundAt Ω' U v := by
  obtain ⟨π_o, vis, ℓ, ρ_o, w, hr, hρo, hlog⟩ := h
  obtain ⟨π', hr'⟩ := hl hr
  exact ⟨π', vis, ℓ, ρ_o, w, hr', hρo, fun Γ ρ hρ => (hlog Γ ρ hρ).of_jumpsIn hj⟩

/-- The bounds are kept by an environment change relocating every read unchanged. -/
theorem Value.BoundAt.relocateAll {Ω Ω' : Env} {U : List (Option Lifetime)} {v : Value}
    (hr : ∀ {π : Path} {x : Value}, EnvRead Ω π x → ∃ π', EnvRead Ω' π' x)
    (h : Value.BoundAt Ω U v) : Value.BoundAt Ω' U v :=
  h.relocate (fun h => hr h) ⟨fun h => hr h, fun h => hr h⟩

/-- The content of a shared loan is below it, for every bound list containing the loan's
    lifetime. -/
theorem Value.BoundAt.loanSelf {Ω : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {ρ_l : Option Lifetime} {v : Value} (hl : EnvRead Ω π_l (.shrLoan vis ℓ ρ_l v))
    {U : List (Option Lifetime)} (hU : ρ_l ∈ U) : Value.BoundAt Ω U v :=
  ⟨π_l, vis, ℓ, ρ_l, v, hl, hU, fun _ _ _ => .read (Read.base rfl rfl) ShcPath.nil⟩

end BorrowCheck.LLBCA

end
