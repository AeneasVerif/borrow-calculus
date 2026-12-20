module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitFF487
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndPins
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ReorgFF487
public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport

/-!
# R10.3 across the exit pass's pins (round m487A)

`reports/bc3-wA-m487.md`: the pins of the End's exit pass (`Env.PinStable`) write a pinned borrow
with the dead borrow's BC view and content (`Env.FoldedFieldsAtEmpty.pinDeadMutBorrow_m487A`),
keeping the hidden lifetimes and the anchor pairs, so R10.3 is pin-stable.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **R10.3 is pin-stable** (`Env.PinStable`, the exit pass's pins). -/
theorem Env.FoldedFieldsAtEmpty.pinStable_m487A {D : BC.DeclCtx} {Δ : TyVarCtx}
    (Γ : BC.LftCtx) : Env.PinStable Γ (Env.FoldedFieldsAtEmpty D Δ Γ []) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ hget hm _ hw h
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hm
  have hhid : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have hAn : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors :=
    hw.anchors_iff_of_folds hr (by simp [Value.folds])
  exact h.pinDeadMutBorrow_m487A hr hw
    (Env.hctx_congr (fun a => by rw [hhid]) hAn (by cases hw with | base _ _ he => rw [he]; rfl))

end BorrowCheck.LLBCA

end
