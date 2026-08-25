/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1CoveredPlusG — laneThird.

  ⭐⭐⭐ **The WIDENED coverage predicate `coveredPlusG` and its `sorry`-free
  transitivity payoff `Subtype.transOfForallCoveredPlusG`.**

  `Block1CoveredPlus.coveredPlus` (`= s.Covered ∨ blockArm.isSome`) admits only
  the 20th arm.  The `Block1Split3` legs need three more BUILT-BUT-UNWIRED arms:

    * `composeMutBorrowBlkFlip`      (21st — serves the `AllElemBlkFlip` leg),
    * `composeMutBorrowGateInv`      (one-sided gate/congruence, order A),
    * `composeMutBorrowGateInvMirror`(one-sided gate/congruence, order B — the
                                      order that serves `Block1Split3.Third`).

  This module is **strictly additive**: it does NOT touch `coveredPlus`,
  `CoverageProviderNPlus`, `composeFuelCPlus`, or `Subtype.transOfForallCoveredPlus`
  (all left byte-identical, so the existing 20-way fallback route is preserved).
  It re-derives the cascade at **twenty-three** arms (`composeFuelCPlusG`) and
  proves `Subtype.transOfForallCoveredPlusG : (∀ s, coveredPlusG s) → Subtype.trans`
  `sorry`-free.

  ⚠ **Termination is unchanged.**  The three new arms consume the SAME `recC`
  recursor as the existing nineteen recursive arms, so no new `decreasing_by`
  obligation is created; `all_goals exact fuelLt hlt h₁ h₂ h₃` still discharges the
  single self-call inside `recC`.

  ⭐ `coveredPlus s → coveredPlusG s` (`coveredPlusG_of_coveredPlus`), so every
  fact already delivered against `coveredPlus` transports to `coveredPlusG` for
  free — the other three blocks keep serving as before.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1EndgamePlus
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipArm
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipBridge
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MutBorrowGateArm

set_option maxHeartbeats 4000000

namespace BorrowCheck.BC

/-! ## §1 — the widened per-state cover and the widened global provider -/

/-- ⭐⭐ **`coveredPlusG`** — `coveredPlus` plus the flip block arm and the two
    one-sided gate/congruence invariant arms. -/
def Block1CoveredPlus.coveredPlusG {D : DeclCtx} {Δ : TyVarCtx}
    (s : AdmittedState D Δ) : Prop :=
  s.Covered ∨
    (@Block1MutBorrowBlkArm.composeMutBorrowBlk D Δ s.Γ s.p s.a s.b s.hwa s.hwb
      s.c s.hr s.hf s.w s.recur (Block1CoveredPlus.hrpOf s.c s.w)).isSome = true ∨
    (@Block1FlipArm.composeMutBorrowBlkFlip D Δ s.Γ s.p s.a s.b s.hwa s.hwb
      s.c s.hr s.hf s.w s.recur (Block1FlipBridge.hrpFlipOf s.c s.w)).isSome = true ∨
    (@MutBorrowGateArm.composeMutBorrowGateInv D Δ s.Γ s.p s.a s.b s.hD s.hwa s.hwb
      s.c s.hr s.hf s.w s.recur).isSome = true ∨
    (@MutBorrowGateArm.composeMutBorrowGateInvMirror D Δ s.Γ s.p s.a s.b s.hD s.hwa s.hwb
      s.c s.hr s.hf s.w s.recur).isSome = true

/-- ✅ `coveredPlus` injects into `coveredPlusG`. -/
theorem Block1CoveredPlus.coveredPlusG_of_coveredPlus {D : DeclCtx} {Δ : TyVarCtx}
    (s : AdmittedState D Δ) (h : Block1CoveredPlus.coveredPlus s) :
    Block1CoveredPlus.coveredPlusG s := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- ✅ `Covered` injects into `coveredPlusG`. -/
theorem Block1CoveredPlus.coveredPlusG_of_covered {D : DeclCtx} {Δ : TyVarCtx}
    (s : AdmittedState D Δ) (h : s.Covered) : Block1CoveredPlus.coveredPlusG s :=
  Or.inl h

/-- The 23-way global coverage predicate — `CoverageProviderNPlus` plus the flip
    block arm and the two gate/congruence arms. -/
def CoverageProviderNPlusG (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {p : Variance} {a b : Value}
    (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c)
    (_hw : GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) = .inr w)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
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
    (composeMutLoanRightInv hD hwa hwb c hr hf w rec).isSome = true ∨
    (composeLoanCancel hwa hwb c hr hf w rec).isSome = true ∨
    (Block1MutBorrowBlkArm.composeMutBorrowBlk hwa hwb c hr hf w rec
      (Block1CoveredPlus.hrpOf c w)).isSome = true ∨
    (Block1FlipArm.composeMutBorrowBlkFlip hwa hwb c hr hf w rec
      (Block1FlipBridge.hrpFlipOf c w)).isSome = true ∨
    (MutBorrowGateArm.composeMutBorrowGateInv hD hwa hwb c hr hf w rec).isSome = true ∨
    (MutBorrowGateArm.composeMutBorrowGateInvMirror hD hwa hwb c hr hf w rec).isSome = true

/-! ## §2 — the twenty-three-way `sorry`-free cascade -/

noncomputable def composeFuelCPlusG (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value}
    (cov : CoverageProviderNPlusG D Δ) (hD : D.WellFormed)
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
          composeFuelCPlusG c'.comp₁ c'.decl c'.mass cov hD hwa' hwb' c' hr' hf'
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
      let g18' := composeMutLoanRightInv hD hwa hwb c hr hf w recC
      let g18 := composeLoanCancel hwa hwb c hr hf w recC
      let g19 := Block1MutBorrowBlkArm.composeMutBorrowBlk hwa hwb c hr hf w recC
        (Block1CoveredPlus.hrpOf c w)
      let g20 := Block1FlipArm.composeMutBorrowBlkFlip hwa hwb c hr hf w recC
        (Block1FlipBridge.hrpFlipOf c w)
      let g21 := MutBorrowGateArm.composeMutBorrowGateInv hD hwa hwb c hr hf w recC
      let g22 := MutBorrowGateArm.composeMutBorrowGateInvMirror hD hwa hwb c hr hf w recC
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
      match h18' : g18' with
      | some r => r
      | none =>
      match h18 : g18 with
      | some r => r
      | none =>
      match h19 : g19 with
      | some r => r
      | none =>
      match h20 : g20 with
      | some r => r
      | none =>
      match h21 : g21 with
      | some r => r
      | none =>
      match h22 : g22 with
      | some r => r
      | none =>
      have hcov :
        g1.isSome = true ∨ g2.isSome = true ∨ g3.isSome = true ∨ g4.isSome = true ∨
        g5.isSome = true ∨ g6.isSome = true ∨ g7.isSome = true ∨ g8.isSome = true ∨
        g9.isSome = true ∨ g10.isSome = true ∨ g11.isSome = true ∨ g12.isSome = true ∨
        g13.isSome = true ∨ g14.isSome = true ∨ g15.isSome = true ∨ g16.isSome = true ∨
        g17.isSome = true ∨ g18'.isSome = true ∨ g18.isSome = true ∨ g19.isSome = true ∨
        g20.isSome = true ∨ g21.isSome = true ∨ g22.isSome = true :=
        cov hD hwa hwb c hr hf w hnorm recC
      absurd hcov (by
        simp only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18',h18,h19,
          h20,h21,h22, Option.isSome_none, Bool.false_eq_true, or_self, not_false_eq_true])
termination_by (n₁, n₂, n₃)
decreasing_by
  all_goals exact fuelLt hlt h₁ h₂ h₃

/-! ## §3 — the transitivity payoff (23-way) -/

abbrev ComposeFuelCovPlusG : Type :=
  ∀ (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value}, CoverageProviderNPlusG D Δ →
    D.WellFormed → a.WellFormed D Δ → b.WellFormed D Δ →
    (c : GenChain D Δ Γ p a b) → c.Reachable → c.Fresh →
    c.comp₁ ≤ n₁ → c.decl ≤ n₂ → c.mass ≤ n₃ →
    SubtypeVT D Δ Γ p a b

/-- ✅ **The 23-way cascade inhabits it** — `composeFuelCPlusG` is `sorry`-free. -/
noncomputable def composeFuelCovPlusG : ComposeFuelCovPlusG :=
  fun n₁ n₂ n₃ {_D _Δ _Γ _p _a _b} cov hD hwa hwb c hr hf h₁ h₂ h₃ =>
    composeFuelCPlusG n₁ n₂ n₃ cov hD hwa hwb c hr hf h₁ h₂ h₃

/-- A global 23-way coverage provider. -/
abbrev GlobalCoverageProviderPlusG : Prop :=
  ∀ (D : DeclCtx) (Δ : TyVarCtx), CoverageProviderNPlusG D Δ

/-- ✅ The global 23-way provider yields the shipped `ComposeChain`. -/
noncomputable def composeChainCPlusG (cov : GlobalCoverageProviderPlusG) : ComposeChain :=
  fun {D Δ _Γ _p _a _b} hD hwa hwb c hr hfr =>
    composeFuelCovPlusG c.comp₁ c.decl c.mass (cov D Δ) hD hwa hwb c hr hfr
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

/-- ⭐⭐⭐ **TRANSITIVITY FROM A 23-WAY COVERAGE PROVIDER, `sorry`-free.** -/
theorem Subtype.transOfComposeCPlusG (cov : GlobalCoverageProviderPlusG)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Subtype.trans_of_compose (composeChainCPlusG cov) hD hwa h₀ h₁

/-- ⭐⭐ **A global `coveredPlusG` cover IS a 23-way provider.** -/
theorem coverageProviderNPlusG_of_forall_coveredPlusG {D : DeclCtx} {Δ : TyVarCtx}
    (H : ∀ s : AdmittedState D Δ, Block1CoveredPlus.coveredPlusG s) :
    CoverageProviderNPlusG D Δ := by
  intro Γ p a b hD hwa hwb c hr hf w hw rec
  have h := H { Γ := Γ, p := p, a := a, b := b, hD := hD, hwa := hwa, hwb := hwb,
                c := c, hr := hr, hf := hf, w := w, hw := hw, recur := rec }
  simp only [Block1CoveredPlus.coveredPlusG, AdmittedState.Covered, or_assoc] at h ⊢
  exact h

/-- ⭐⭐⭐ **TRANSITIVITY FROM A GLOBAL `coveredPlusG` COVER, `sorry`-free.**  The
    fallback route widened to the four block-1 arms. -/
theorem Subtype.transOfForallCoveredPlusG
    (Hcov : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1CoveredPlus.coveredPlusG s)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Subtype.transOfComposeCPlusG
    (fun D Δ => coverageProviderNPlusG_of_forall_coveredPlusG (fun s => Hcov s)) hD hwa h₀ h₁

end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1CoveredPlus.coveredPlusG
#print axioms BorrowCheck.BC.Block1CoveredPlus.coveredPlusG_of_coveredPlus
#print axioms BorrowCheck.BC.composeFuelCPlusG
#print axioms BorrowCheck.BC.coverageProviderNPlusG_of_forall_coveredPlusG
#print axioms BorrowCheck.BC.Subtype.transOfForallCoveredPlusG
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
