/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FuelPlus — laneH1.

  ⭐⭐⭐ THE DECISIVE EXPERIMENT for ledger row 6: a downstream copy of
  `SubtypeTCompose.composeFuel` with the 20th arm
  `Block1MutBorrowBlkArm.composeMutBorrowBlk` spliced in before the fall-through
  `sorry`, to test whether the arm DECREASES the well-founded measure as a cascade
  arm (the question the standalone arm's `sorry`-freeness does not answer).

  In `Scratch/` because the arm + its view `GenChain.asMutBorrowBlk?` + provider
  `Block1CoveredPlus.hrpOf` live downstream of `SubtypeTCompose`; this copy isolates
  the termination question from the import cycle.  19 `decreasing_by` goals
  (18 shipped arms + the new one).  A green elaboration with only the single
  deliberate fall-through `sorry` proves the 20th arm's cascade termination.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1CoveredPlus
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1MutBorrowBlkArm

set_option maxHeartbeats 4000000

namespace BorrowCheck.BC

noncomputable def composeFuelPlus (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (h₁ : c.comp₁ ≤ n₁) (h₂ : c.decl ≤ n₂)
    (h₃ : c.mass ≤ n₃) :
    SubtypeVT D Δ Γ p a b :=
  match GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) with
  | .inl g => g.1.denote
  | .inr w =>
      match composeBox hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeTuple hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeAdt hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeField hD hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeMutLoan hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeShrLoan hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeMutBorrow hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeShrBorrow hD hwa c w with
      | some r => r
      | none =>
      match composeMutLoanSame hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeShrLoanRight hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeMutLoanDeadLeft hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeShrLoanDeadLeft hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeMutLoanRight hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeMutLoanRightContra hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeForgetGate hD hwa c w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeForgetGateContra hD hwb c w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeForgetGateInv hD hwa hwb c w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeMutLoanRightInv hD hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeLoanCancel hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match Block1MutBorrowBlkArm.composeMutBorrowBlk hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuelPlus c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
          (Block1CoveredPlus.hrpOf c w) with
      | some r => r
      | none => sorry
termination_by (n₁, n₂, n₃)
decreasing_by
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃

end BorrowCheck.BC
