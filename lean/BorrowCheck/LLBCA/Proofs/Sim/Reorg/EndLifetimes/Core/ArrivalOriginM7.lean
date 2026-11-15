module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit

/-!
# The arrivals of a moving step: matching a landed borrow to its source (round m7)

A moving step of the End phase (MutableBorrow-Kill, PinnedMutableBorrow-Kill, VirtualMutableLoan,
CyclicMutableBorrow, the reserved-borrow steps) writes a value obtained from the moved content
`v_c` by `subtypedValSequence`, a chain of LLBCα subtypings. `subtypedValSequence.mbOrigin_m7`
composes the positional origin of each subtyping (`Subtype.mbOrigin`, with `Subtype.pinOriginW`
for the composition) along the chain. Every mutable borrow of the result is then:
- kept: a borrow of `v_c` with the same signature and a content of the same BC image;
- re-derived from a weakly pinnable borrow of `v_c` with the same loan, initial lifetime and
  initial promise;
- below a forgettability blocker of the result;
- or inside a folded value of the result hiding a lifetime of `H`.

`Value.newSubject_origin_m7` reads this on a new subject of `Env.ClassLandedNewM7`: since the kept
subjects at a non-visible class position are discharged (`Env.ClassLandedOff.of_new_m7`), a new
subject is kept at a visible or out-of-class source position, or has one of the three other
origins. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The positional origin along a value sequence**: the mutable borrows of the last value of a
    `subtypedValSequence` have one of the four origins of `Value.MbOriginAt` in the first, given
    that its virtual mutable loans have live current lifetimes. -/
theorem subtypedValSequence.mbOrigin_m7 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} (H : Lifetime → Prop) :
    ∀ {Λ : Finset LoanId} {v : Value} {τs : List BC.Ty} {v_f : Value},
      subtypedValSequence D Δ Γ Α Λ v τs v_f → v.VmlLive Γ →
      v.MbOrigin H v_f ∧ v.PinOriginW H v_f ∧ v_f.VmlLive Γ
  | _, v, [], v_f, h, hvl => by
      have h' : v = v_f := h
      subst h'
      exact ⟨MbOrigin.refl _, PinOriginW.refl _, hvl⟩
  | _, _, _ :: _, _, h, hvl => by
      obtain ⟨v', hsub, -, -, hrest⟩ := h
      obtain ⟨hvl', hp⟩ := hsub.pinOriginW H hvl
      obtain ⟨hmo', hp', hvlf⟩ := subtypedValSequence.mbOrigin_m7 H hrest hvl'
      exact ⟨MbOrigin.trans (hsub.mbOrigin H hvl) hmo' hp, PinOriginW.trans hp hp', hvlf⟩

/-- **The origin of a new subject** (`Env.ClassLandedNewM7`): a mutable borrow of the result of a
    value sequence that keeps no source borrow satisfying `Q` (in the residue, `Q R` says the
    source member at `R` was non-visible and in the class) is kept at a position failing `Q`,
    re-derived from a weakly pinnable source borrow, below a forgettability blocker of the result,
    or inside a folded value of the result hiding a lifetime of `H`. -/
theorem Value.newSubject_origin_m7 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} (H : Lifetime → Prop) {Λ : Finset LoanId} {v_c : Value} {τs : List BC.Ty}
    {v_f : Value} (hseq : subtypedValSequence D Δ Γ Α Λ v_c τs v_f) (hvl : v_c.VmlLive Γ)
    {Q : PathElems → Prop} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w' : Value} (hr : Read v_f S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hnk : ¬ ∃ (R : PathElems) (w : Value), Read v_c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      w.toBC = w'.toBC ∧ Q R) :
    (∃ (R : PathElems) (w : Value), Read v_c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      w.toBC = w'.toBC ∧ ¬ Q R) ∨
    (∃ (R : PathElems) (α₁ : Option Lifetime) (τ_p₁ : BC.Ty) (w : Value),
      Read v_c R (.mutBorrow ℓ α₀ α₁ τ_p_0 τ_p₁ w) ∧ v_c.PinW H R) ∨
    v_f.ForgetBlockedAlong S ∨
    ∃ a, H a ∧ v_f.InsideFoldedHidingAlong S a := by
  rcases (subtypedValSequence.mbOrigin_m7 H hseq hvl).1 S ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ w' hr
      rfl with ⟨R, w, hrR, heq, -, -, -⟩ | ⟨R, α₁, τ_p₁, w, hrR, hpin, -⟩ | hF | hH
  · exact .inl ⟨R, w, hrR, heq, fun hq => hnk ⟨R, w, hrR, heq, hq⟩⟩
  · exact .inr (.inl ⟨R, α₁, τ_p₁, w, hrR, hpin⟩)
  · exact .inr (.inr (.inl hF))
  · exact .inr (.inr (.inr hH))

end BorrowCheck.LLBCA

end
