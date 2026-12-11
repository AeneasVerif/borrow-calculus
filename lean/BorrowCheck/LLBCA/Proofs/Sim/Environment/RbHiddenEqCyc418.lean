module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.CyclicSetsEq
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEq418

/-!
# `rb_hidden_eq` along `Env.CyclicSetsEq` (round m418B)

Proof-only (`reports/bc3-wB-m418.md`): Reorg-EnlargeCyclicSets (and ReorgEnd-EnlargeCyclicSets)
change only the sets stored in cyclic values, so they keep every reserved borrow and the hidden
lifetimes.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A value whose cyclic-set erasure is a reserved borrow is that reserved borrow. -/
theorem Value.eraseCyclicSets_eq_resBorrow_m418B {x : Value} {res : Bool} {ℓ : LoanId}
    {a₀ α : Lifetime} {τ_p : BC.Ty} {τs : List BC.Ty} {b₀ : Lifetime} {β : Option Lifetime}
    {g f : BC.Ty} (he : x.eraseCyclicSets = .resBorrow res ℓ a₀ α τ_p τs b₀ β g f) :
    x = .resBorrow res ℓ a₀ α τ_p τs b₀ β g f := by
  cases x with
  | resBorrow => simpa only [Value.eraseCyclicSets] using he
  | bot o τ =>
      cases o with
      | none => simp [Value.eraseCyclicSets] at he
      | some u => simp [Value.eraseCyclicSets] at he
  | deadMutBorrow α' τ₁ τ₂ τ₃ τ₄ o =>
      cases o with
      | none => simp [Value.eraseCyclicSets] at he
      | some u => simp [Value.eraseCyclicSets] at he
  | deadShrBorrow α' τ₁ τ₂ o =>
      cases o with
      | none => simp [Value.eraseCyclicSets] at he
      | some u => simp [Value.eraseCyclicSets] at he
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | activatedResBorrow | cyclicResBorrow
  | resLoan | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr | ifThenElse =>
      simp [Value.eraseCyclicSets] at he

/-- **`rb_hidden_eq` along `Env.CyclicSetsEq`**. -/
theorem Env.RbHiddenEq.of_cyclicSetsEq {Ω Ω' : Env} (h : Env.RbHiddenEq Ω)
    (heq : Env.CyclicSetsEq Ω Ω') : Env.RbHiddenEq Ω' := by
  refine h.mono (fun π res ℓ a₀ α τ_p τs b₀ β g f hr => .inr ?_) (fun y hy => by
    rwa [heq.hidden] at hy)
  obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hr heq.symm
  have hx' : x = .resBorrow res ℓ a₀ α τ_p τs b₀ β g f :=
    Value.eraseCyclicSets_eq_resBorrow_m418B (by rw [← hex]; rfl)
  subst hx'
  exact ⟨π, res, ℓ, α, τ_p, τs, β, g, f, hx⟩

end BorrowCheck.LLBCA

end
