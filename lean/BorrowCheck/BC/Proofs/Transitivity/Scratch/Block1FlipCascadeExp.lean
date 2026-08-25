/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipCascadeExp — laneH1.
  ⚠ UNREGISTERED EXPERIMENT (do NOT add to `Scratch.lean`).

  ⭐⭐⭐ **THE GREEN-CASCADE TERMINATION EXPERIMENT for the 21st arm.**

  This copies the 20-way `composeFuelCPlus` and inserts a **21st** `let g20`
  (`Block1FlipArm.composeMutBorrowBlkFlip`, the flip-aware block arm) with its `match`.
  The `sorry`s are DELIBERATE and confined to the pieces that are NOT termination:
  * `hrp` for the flip arm (the reachability provider — laneH1's remaining open item);
  * the fall-through cover (the 21-way coverage disjunction — not yet assembled).

  ⭐ **What is being measured: does `decreasing_by all_goals exact fuelLt hlt h₁ h₂ h₃`
  still close with the 21st arm present?**  If it does, the flip arm supplies its own `MLt`
  through the shared `recC` exactly as the other twenty, so the arm adds **no new
  termination content** — confirming `MLt.of_flip` **by elaboration, not inheritance**.
  A termination FAILURE would surface as a `decreasing_by`/`termination` error, NOT a
  `sorry` warning.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1EndgamePlus
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipArm
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipBridge

set_option maxHeartbeats 4000000

namespace BorrowCheck.BC

noncomputable def composeFuelCPlusFlipExp (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value}
    (cov : CoverageProviderNPlus D Δ) (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (h₁ : c.comp₁ ≤ n₁) (h₂ : c.decl ≤ n₂)
    (h₃ : c.mass ≤ n₃) :
    SubtypeVT D Δ Γ p a b :=
  match hnorm : GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) with
  | .inl g => g.1.denote
  | .inr w =>
      let recC : ComposeRec D Δ (c.comp₁, c.decl, c.mass) :=
        fun c' hr' hf' hwa' hwb' hlt =>
          composeFuelCPlusFlipExp c'.comp₁ c'.decl c'.mass cov hD hwa' hwb' c' hr' hf'
            (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      let g7 := composeMutBorrow hwa hwb c hr hf w recC
      let g19 := Block1MutBorrowBlkArm.composeMutBorrowBlk hwa hwb c hr hf w recC
        (Block1CoveredPlus.hrpOf c w)
      -- ⭐⭐ THE 21st ARM — now with the REAL reachability provider (`hrp` discharged).
      let g20 := Block1FlipArm.composeMutBorrowBlkFlip hwa hwb c hr hf w recC
        (Block1FlipBridge.hrpFlipOf c w)
      match h7 : g7 with
      | some r => r
      | none =>
      match h19 : g19 with
      | some r => r
      | none =>
      match h20 : g20 with
      | some r => r
      | none => by sorry
termination_by (n₁, n₂, n₃)
decreasing_by
  all_goals exact fuelLt hlt h₁ h₂ h₃

end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.composeFuelCPlusFlipExp
end Audit
