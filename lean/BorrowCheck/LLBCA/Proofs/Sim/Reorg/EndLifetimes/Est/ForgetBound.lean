module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward

/-!
# Stage 8: lemma (D) and (KS-F) below a forgettable bound

Design v16 §5.3, lemma (D) (P28), as a corollary of mechanized lemmas:
- BC Forgettable-Subtype (`Forgettable.subtype`) takes a BC Forgettable of a bound `σ` of
  `toBC(v)` back to `toBC(v)`;
- `transportForgettableBackward` lowers it to LLBCα `Forgettable(v)`, given local WF, valid
  lifetimes, `HiddenLive` and `AnchorsDead`.

Then (KS-F) (`Forgettable.killStep_or_blocked`) gives every mutable borrow below `v` its kill-step
at its view, or meets a frozen `var` payload or an anchored fold on the way.

`Value.killStep_of_forgettableBound` is the step of `estBelow` and of NCD-pos's ⊥ route: a
container content typed against a stored type whose bound (a BC `⊥`'s Subtype-Bot premise, or a
forgettable bound component) is forgettable. Proof-only, body-independent.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **Lemma (D)**, for any value: a value typed against a BC-forgettable bound is LLBCα
    forgettable, under `HiddenLive` and `AnchorsDead`. -/
theorem Value.forgettable_of_bound {Δ : TyVarCtx} {Γ Γv : BC.LftCtx} {Α : BC.LftSet}
    {inside ad : Bool} {v : Value} {σ : BC.Value} (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α ad) (hval : v.AllValidLifetimes Γv)
    (hty : HasType D Δ Γ Α v σ) (hf : BC.Forgettable D Δ.toBC Γ Α inside σ)
    (hHL : v.HiddenLive Γ) (hanc : v.AnchorsDead Γ) :
    Forgettable D Δ Γ Α inside v :=
  transportForgettableBackward hD hwf hval rfl (BC.Forgettable.subtype hty hf) hHL hanc

/-- **(KS-F) below a forgettable bound**: every mutable borrow read in a value typed against a
    BC-forgettable bound has its kill-step at its view, unless the read crosses a `var` payload or
    an anchored fold. -/
theorem Value.killStep_of_forgettableBound {Δ : TyVarCtx} {Γ Γv : BC.LftCtx} {Α : BC.LftSet}
    {inside ad : Bool} {v : Value} {σ : BC.Value} (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α ad) (hval : v.AllValidLifetimes Γv)
    (hty : HasType D Δ Γ Α v σ) (hf : BC.Forgettable D Δ.toBC Γ Α inside σ)
    (hHL : v.HiddenLive Γ) (hanc : v.AnchorsDead Γ)
    {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w : Value} (hr : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (Γ.kill α) ∅ w τ_p ∨
      ∃ (Q : PathElems) (e : PathElem) (R' : PathElems) (y d : Value),
        R = Q ++ e :: R' ∧ Read v Q y ∧ y.childAt e = some d ∧
        Read d R' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∃ name, y = .var name d) ∨
          ∃ T n cons αs τs υs ηs z φ, y = .adt T n cons αs τs υs ηs (some z) φ) :=
  Forgettable.killStep_or_blocked hD
    (.inl ⟨_, _, Value.forgettable_of_bound hD hwf hval hty hf hHL hanc⟩) hwf hHL hr

end BorrowCheck.LLBCA

end
