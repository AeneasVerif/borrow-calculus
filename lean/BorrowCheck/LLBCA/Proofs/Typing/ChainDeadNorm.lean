module

public import BorrowCheck.LLBCA.Proofs.Typing.HasType
public import BorrowCheck.BC.Proofs.ExtDeadNorm

@[expose] public section

/-!
# Chains from a type with dead loan-spine lifetimes replaced by `∅`

A chain (and a `chain_forget`) from a well-formed type `τ` replays from any `τ₀` related to `τ`
by `BC.Value.DeadNorm` (dead lifetimes of the loan spine replaced by `∅`), step by step, with
the same bound sets (`BC.ExtSubtype.deadNorm`, `BC.ExtForgettable.deadNorm`).

Proof-only.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- The steps of a chain replay from a normalized start. -/
private theorem steps_deadNorm (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {Γ : BC.ExtLftCtx}
    (hle : BC.Ctx.Le Γ₀ Γ.ctx) {Α : BC.LftSet} {m : BC.ExtSubtypeMode} :
    ∀ (n : Nat) (τs : Fin (n + 1) → BC.Value) (Xs : Fin n → Finset Lifetime) (τ₀ : BC.Value),
      (∀ i, BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ Xs i)) Α m (τs i.castSucc)
        (τs i.succ)) →
      (τs 0).WellFormed D Δ.toBC → BC.Value.DeadNorm Γ₀ τ₀ (τs 0) →
      ∃ σs : Fin (n + 1) → BC.Value, σs 0 = τ₀ ∧
        BC.Value.DeadNorm Γ₀ (σs (Fin.last n)) (τs (Fin.last n)) ∧
        ∀ i, BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ Xs i)) Α m (σs i.castSucc)
          (σs i.succ)
  | 0, _, _, τ₀, _, _, hn => ⟨fun _ => τ₀, rfl, hn, fun i => i.elim0⟩
  | n + 1, τs, Xs, τ₀, hsteps, hw, hn => by
    obtain ⟨τ₁, hn₁, hs₀⟩ := (hsteps 0).deadNorm hD hle hw hn
    obtain ⟨σs, h0, hlast, hσ⟩ := steps_deadNorm hD hle n (Fin.tail τs) (Fin.tail Xs) τ₁
      (fun i => hsteps i.succ) ((hsteps 0).wf_fwd hD hw) hn₁
    refine ⟨Fin.cons τ₀ σs, rfl, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact hlast
    · intro i
      induction i using Fin.cases with
      | zero =>
        have e : (0 : Fin (n + 1)).castSucc = 0 := rfl
        rw [e, Fin.cons_zero, Fin.cons_succ, h0]
        exact hs₀
      | succ i =>
        have e : i.succ.castSucc = i.castSucc.succ := rfl
        rw [e, Fin.cons_succ, Fin.cons_succ]
        exact hσ i

/-- **A chain from a normalized start** (`BC.ExtSubtype.deadNorm`, step by step). -/
theorem Chain.deadNorm (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {Γ : BC.ExtLftCtx}
    {Y : LftMultiset} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' τ₀ : BC.Value}
    (h : Chain D Δ Γ Y Α m τ τ') (hle : BC.Ctx.Le Γ₀ Γ.ctx) (hw : τ.WellFormed D Δ.toBC)
    (hn : BC.Value.DeadNorm Γ₀ τ₀ τ) :
    ∃ τ₀', BC.Value.DeadNorm Γ₀ τ₀' τ' ∧ Chain D Δ Γ Y Α m τ₀ τ₀' := by
  obtain ⟨n, τs, Xs, h0, hl, hX, hsteps⟩ := h
  subst h0 hl
  obtain ⟨σs, h0, hlast, hσ⟩ := steps_deadNorm hD hle n τs Xs τ₀ hsteps hw hn
  exact ⟨_, hlast, n, σs, Xs, h0, rfl, hX, hσ⟩

/-- **`chain_forget` of a normalized type**, at a normalized `μ^?`
    (`Chain.deadNorm`, `BC.ExtForgettable.deadNorm`). -/
theorem chainForget.deadNorm (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {Γ : BC.ExtLftCtx}
    {μ μ₀ : Option Lifetime} {Α : BC.LftSet} {U : Multiset Lifetime} {inside : Bool}
    {τ τ₀ : BC.Value} (h : chainForget D Δ Γ μ Α U inside τ) (hle : BC.Ctx.Le Γ₀ Γ.ctx)
    (hw : τ.WellFormed D Δ.toBC) (hn : BC.Value.DeadNorm Γ₀ τ₀ τ)
    (hμ : BC.LftDeadNorm Γ₀ μ₀ μ) :
    chainForget D Δ Γ μ₀ Α U inside τ₀ := by
  obtain ⟨Y₁, X, τ', hY, hc, hch, hf⟩ := h
  obtain ⟨τ₀', hn', hch'⟩ := hch.deadNorm hD hle hw hn
  exact ⟨Y₁, X, τ₀', hY, hc, hch', hf.deadNorm hD hle hn' hμ⟩

end BorrowCheck.LLBCA

end
