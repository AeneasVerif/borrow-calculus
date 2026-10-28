/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.ShcClosed — Transport lemmas for `shc_closed(Γ, Ω)`

  See `doc/Proofs/llbca.typ`, § Lifetime contexts. The closure of the hidden constraints only
  depends on the shared borrows of `Ω` and the contents of their loans, so it is transported
  along every environment change that reads no new shared borrow or shared loan.
-/
module

public import BorrowCheck.LLBCA.EvalRvalue

@[expose] public section

namespace BorrowCheck.LLBCA

/-- `shc_closed(Γ, ·)` is transported to an environment whose reads are all reads of `Ω`. -/
theorem ShcClosed.of_read_imp {Γ : LftCtx} {Ω Ω' : Env} (h : ShcClosed Γ Ω)
    (hr : ∀ {π : Path} {v : Value}, EnvRead Ω' π v → ∃ π', EnvRead Ω π' v) :
    ShcClosed Γ Ω' := by
  intro π_b ℓ α₀ τ₀ α τ π_l vis ρ v_l hb hh hl
  obtain ⟨π_b', hb'⟩ := hr hb
  obtain ⟨π_l', hl'⟩ := hr hl
  exact h π_b' ℓ α₀ τ₀ α τ π_l' vis ρ v_l hb' hh hl'

/-- `shc_closed(Γ, ·)` is transported to an environment whose shared borrows and shared loans
    are all read in `Ω`. -/
theorem ShcClosed.of_shared_read_imp {Γ : LftCtx} {Ω Ω' : Env} (h : ShcClosed Γ Ω)
    (hb : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
      {τ : BC.Value}, EnvRead Ω' π (.shrBorrow ℓ α₀ τ₀ α τ) →
      ∃ π', EnvRead Ω π' (.shrBorrow ℓ α₀ τ₀ α τ))
    (hl : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {ρ : Option Lifetime} {v_l : Value},
      EnvRead Ω' π (.shrLoan vis ℓ ρ v_l) → ∃ π', EnvRead Ω π' (.shrLoan vis ℓ ρ v_l)) :
    ShcClosed Γ Ω' := by
  intro π_b ℓ α₀ τ₀ α τ π_l vis ρ v_l hb' hh hl'
  obtain ⟨π_b'', hb''⟩ := hb hb'
  obtain ⟨π_l'', hl''⟩ := hl hl'
  exact h π_b'' ℓ α₀ τ₀ α τ π_l'' vis ρ v_l hb'' hh hl''

end BorrowCheck.LLBCA

end
