module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.NotSubject
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HeaderForms

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # F1 vacuity: no hidden-class full-form FKS subject under real L7.2 (proof layer)

`reports/bc3-hcs-design-v17.md` R27.12 §1 (`liveFull_headerful_absurd`), `reports/bc3-refute-r276.md`
F1. Proof-only.

The full-form clause of `frozen_kill_steps` (FKS v1 conjunct 1, first clause) is triggered at an
IFNH or revealable position. Such a position is pinnable for `α₀` unless it lies inside a fold
hiding `α₀` or a lifetime of `chain(α₀)` (F-7, `Env.RevealablePath.pinnable_of_not_exempt`), and
the real L7.2 (`Env.HiddenPinned2`) then protects a hidden `α₀`. So the **hidden class** has no
full-form subject at all — header-ful or not, live or dead view, good or bad header, and in
particular with a dead header view over a live LLBCα view (the weak point R27.12 §1 flags).

The **outer class** (`π_b` outside the current frame, `α₀ ∉ frozen ∪ hidden`) is **not** vacuous:
an arrival that contains a fold gives the borrows in that fold's fields a header (crate CF,
`reports/bc3-w2-p1-discharge.md` checkpoint 2). R27.12's single lemma
`liveFull_headerful_absurd` is therefore FALSE as stated and is not provided; only its hidden
class is. -/

/-- **`liveFull_headerful_absurd`, hidden class** (R27.12 §1). Under the real L7.2, a mutable
    borrow with a hidden, unprotected initial lifetime, not inside a fold hiding `α₀` or its
    anchor chain, is never at an IFNH or revealable position. Hence the full-form clause of the
    hidden class is vacuous, and needs neither a header premise nor a stored form. The real L7.2 is
    taken as a hypothesis (`Env.HiddenPinned2W.real` until the KF flip). -/
theorem Env.liveFull_headerful_absurd_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {ad : Bool} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {w : Value}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hL72 : Env.HiddenPinned2 Γ Ω)
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hsubj : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω)
    (hnhc : ¬ Ω.InsideFoldedHidingChain π_b α₀)
    (htrig : Ω.InsideFoldedNotHiding π_b α₀ ∨ (α₀ ∈ Ω.hidden.toFinset ∧ Ω.RevealablePath π_b)) :
    False := by
  have hcons : ∀ b v, (b, v) ∈ Ω.bindings → v.ConsHidesNothing := fun b v hm =>
    (hwf.bindingsWf (b, v) hm).consHidesNothing hwf.declsWf
  have hrv : Ω.RevealablePath π_b := by
    rcases htrig with h | ⟨-, h⟩
    · exact h.revealablePath
    · exact h
  exact hL72.not_subject hr (hrv.pinnable_of_not_exempt hcons hnhc) hsubj

end BorrowCheck.LLBCA

end
