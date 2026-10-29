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

open Classical in
/-- **`chain_forget` of a reserved borrow gives that of the mutable borrow it activates into**,
    when its reservation lifetime is not forbidden or dead and its borrow lifetime is not
    forbidden: a dead forbidden reservation lifetime is first replaced by `∅`
    (`chainForget.deadNorm`), then ExtSubtype-ReservedBorrow-Right
    (`mut_borrow β^? τ_f τ_p ≤ res_borrow α^? τ_p β^? τ_f`, binding nothing) is prepended. -/
theorem chainForget.mutBorrow_of_resBorrow_deadNorm (hD : D.WellFormed) {Γ₀ : BC.LftCtx}
    {Γ : BC.ExtLftCtx} (hle : BC.Ctx.Le Γ₀ Γ.ctx) {μ : Option Lifetime} {Α : BC.LftSet}
    {U : Multiset Lifetime} {inside : Bool} {α β : Option Lifetime} {τ_p τ_f : BC.Value}
    (hw : (BC.Value.resBorrow α τ_p β τ_f).WellFormed D Δ.toBC)
    (hα : Γ.NotForbidden α ∨ BC.LftDead Γ₀ α) (hβ : Γ.NotForbidden β)
    (h : chainForget D Δ Γ μ Α U inside (.resBorrow α τ_p β τ_f)) :
    chainForget D Δ Γ μ Α U inside (.mutBorrow β τ_f τ_p) := by
  let α₀ : Option Lifetime := if Γ.NotForbidden α then α else none
  have hα₀ : BC.LftDeadNorm Γ₀ α₀ α := by
    by_cases hnf : Γ.NotForbidden α
    case pos => exact Or.inl (if_pos hnf)
    case neg => exact Or.inr ⟨if_neg hnf, hα.resolve_left hnf⟩
  have hnf₀ : Γ.NotForbidden α₀ := by
    by_cases hnf : Γ.NotForbidden α
    case pos =>
      simp only [α₀, if_pos hnf]
      exact hnf
    case neg =>
      simp only [α₀, if_neg hnf]
      intro a ha
      cases ha
  obtain ⟨Y₁, X, τ', hY, hc, hch, hf⟩ := h.deadNorm hD hle hw
    (.resBorrow rfl rfl hα₀ (.rfl' β)) (.rfl' μ)
  exact ⟨Y₁, X, τ', hY, hc, Chain.cons (.resBorrowRight rfl rfl ⟨hnf₀, hβ⟩) hch, hf⟩

end BorrowCheck.LLBCA

end
