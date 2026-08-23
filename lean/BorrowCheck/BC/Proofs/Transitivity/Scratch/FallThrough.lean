import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

/-!
# Fall-through feasibility isolation (`composeFuelC`)

This file isolates the LAST STEP of removing the `composeFuel` fall-through
`sorry`: making the cascade actually **consume** the coverage disjunction.

It is deliberately downstream of `SubtypeTCompose` so it can be built without
touching that file, and it takes the coverage disjunction as an **explicit
hypothesis** (`CoverageProvider`) so it is fully independent of the agents
proving the coverage fact.

Key structural facts demonstrated here:

* The eighteen guard evaluations are hoisted into `let` bindings and the cascade
  matches on the **small local variables** with equation binders
  (`match hₙ : gₙ with`).  This keeps the `match hₙ :` motive off the giant
  scrutinees, avoiding the catastrophic elaboration blow-up that adding `hₙ :`
  to the eighteen nested matches in place causes (>42 min, killed).
* The recursive call is a single shared `recC` binding reused by every guard and
  passed to `cov`, so the `isSome` facts and the `= none` facts are about the
  *same* term — the fall-through contradiction goes through.
* `termination_by`/`decreasing_by` still close (`fuelLt hlt h₁ h₂ h₃`).
-/

namespace BorrowCheck.BC

/-- The coverage disjunction, taken as an explicit hypothesis: for any well-formed
    reachable/fresh state with its normalisation `w` and recursive call `rec`, one
    of the eighteen guards fires.  This is exactly the conclusion of
    `BorrowCheck.BC.Assembly.globalCoverageA` (minus its residual hypotheses),
    quantified over all states so it can be threaded through the recursion. -/
def CoverageProvider (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {p : Variance} {a b : Value}
    (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    (composeBox hwa hwb c hr hf w rec).isSome = true ∨
    (composeTuple hwa hwb c hr hf w rec).isSome = true ∨
    (composeAdt hwa hwb c hr hf w rec).isSome = true ∨
    (composeField hD hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoan hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoan hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutBorrow hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrBorrow hD hwa c w).isSome = true ∨
    (composeMutLoanSame hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanDeadLeft hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoanDeadLeft hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRightContra hwa hwb c hr hf w rec).isSome = true ∨
    (composeForgetGate hD hwa c w rec).isSome = true ∨
    (composeForgetGateContra hD hwb c w rec).isSome = true ∨
    (composeForgetGateInv hD hwa hwb c w rec).isSome = true ∨
    (composeLoanCancel hwa hwb c hr hf w rec).isSome = true

/-- `composeFuel` with the coverage disjunction supplied as a hypothesis, and the
    fall-through discharged by contradiction rather than `sorry`. -/
noncomputable def composeFuelC (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value}
    (cov : CoverageProvider D Δ) (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (h₁ : c.comp₁ ≤ n₁) (h₂ : c.decl ≤ n₂)
    (h₃ : c.mass ≤ n₃) :
    SubtypeVT D Δ Γ p a b :=
  match GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) with
  | .inl g => g.1.denote
  | .inr w =>
      let recC : ComposeRec D Δ (c.comp₁, c.decl, c.mass) :=
        fun c' hr' hf' hwa' hwb' hlt =>
          composeFuelC c'.comp₁ c'.decl c'.mass cov hD hwa' hwb' c' hr' hf'
            (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      let g1 := composeBox hwa hwb c hr hf w recC
      let g2 := composeTuple hwa hwb c hr hf w recC
      let g3 := composeAdt hwa hwb c hr hf w recC
      let g4 := composeField hD hwa hwb c hr hf w recC
      let g5 := composeMutLoan hwa hwb c hr hf w recC
      let g6 := composeShrLoan hwa hwb c hr hf w recC
      let g7 := composeMutBorrow hwa hwb c hr hf w recC
      let g8 := composeShrBorrow hD hwa c w
      let g9 := composeMutLoanSame hwa hwb c hr hf w recC
      let g10 := composeShrLoanRight hwa hwb c hr hf w recC
      let g11 := composeMutLoanDeadLeft hwa hwb c hr hf w recC
      let g12 := composeShrLoanDeadLeft hwa hwb c hr hf w recC
      let g13 := composeMutLoanRight hwa hwb c hr hf w recC
      let g14 := composeMutLoanRightContra hwa hwb c hr hf w recC
      let g15 := composeForgetGate hD hwa c w recC
      let g16 := composeForgetGateContra hD hwb c w recC
      let g17 := composeForgetGateInv hD hwa hwb c w recC
      let g18 := composeLoanCancel hwa hwb c hr hf w recC
      match h1 : g1 with
      | some r => r
      | none =>
      match h2 : g2 with
      | some r => r
      | none =>
      match h3 : g3 with
      | some r => r
      | none =>
      match h4 : g4 with
      | some r => r
      | none =>
      match h5 : g5 with
      | some r => r
      | none =>
      match h6 : g6 with
      | some r => r
      | none =>
      match h7 : g7 with
      | some r => r
      | none =>
      match h8 : g8 with
      | some r => r
      | none =>
      match h9 : g9 with
      | some r => r
      | none =>
      match h10 : g10 with
      | some r => r
      | none =>
      match h11 : g11 with
      | some r => r
      | none =>
      match h12 : g12 with
      | some r => r
      | none =>
      match h13 : g13 with
      | some r => r
      | none =>
      match h14 : g14 with
      | some r => r
      | none =>
      match h15 : g15 with
      | some r => r
      | none =>
      match h16 : g16 with
      | some r => r
      | none =>
      match h17 : g17 with
      | some r => r
      | none =>
      match h18 : g18 with
      | some r => r
      | none =>
      have hcov :
        g1.isSome = true ∨
        g2.isSome = true ∨
        g3.isSome = true ∨
        g4.isSome = true ∨
        g5.isSome = true ∨
        g6.isSome = true ∨
        g7.isSome = true ∨
        g8.isSome = true ∨
        g9.isSome = true ∨
        g10.isSome = true ∨
        g11.isSome = true ∨
        g12.isSome = true ∨
        g13.isSome = true ∨
        g14.isSome = true ∨
        g15.isSome = true ∨
        g16.isSome = true ∨
        g17.isSome = true ∨
        g18.isSome = true :=  -- coverage disjunction
        cov hD hwa hwb c hr hf w recC
      absurd hcov (by
        simp only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18, Option.isSome_none, Bool.false_eq_true,
          or_self, not_false_eq_true])
termination_by (n₁, n₂, n₃)
decreasing_by
  all_goals exact fuelLt hlt h₁ h₂ h₃

end BorrowCheck.BC
