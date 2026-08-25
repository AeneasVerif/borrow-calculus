/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1CoveredPlusGB — laneThird.

  ⭐⭐⭐ **The `.both`-widened cover `coveredPlusGB` (25 arms) and its `sorry`-free
  transitivity payoff `Subtype.transOfForallCoveredPlusGB`.**

  `coveredPlusG` (23 arms, `Block1CoveredPlusG`) does not serve the `.both`-headed
  loan residue (ADDENDUM T6: a `.both` mutLoan head with a non-uniform tail escapes
  `GapHeadStructural` and is blind to the `base`-keyed loan views).  This module
  adds `BothBlkArm.composeBothLoanInv` / `composeBothLoanInvFlip` as disjuncts 24/25.

  ⭐ **`hboth` ELIMINATED (T30).**  Those arms formerly took `hrp*` reachability
  providers as hypotheses (ADDENDUM T8), threaded through the cascade/cover/payoff as a
  single **`BothReachProvider`** bundle.  All four `covHalf*`/`conHalf*` `Reachable`
  constructors now ship in live core, so the arms discharge their half-chain reachability
  **internally** from each arm's own `hr : c.Reachable` — the bundle is gone from every
  signature here, and `hboth` is off the top-level obligation list.

  ⭐ **Strictly additive.**  Leaves `coveredPlusG`, `CoverageProviderNPlusG`,
  `composeFuelCPlusG`, `Subtype.transOfForallCoveredPlusG` byte-identical, so the
  23-arm route is preserved.  `coveredPlusG s → coveredPlusGB s` transports
  every already-delivered fact for free.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1CoveredPlusG
import BorrowCheck.BC.Proofs.Transitivity.Scratch.BothBlkArm

set_option maxHeartbeats 4000000

namespace BorrowCheck.BC

/-! ## §0 — `hboth`/`BothReachProvider` ELIMINATED (T30)

  ⭐ The two `.both` loan arms (`BothBlkArm.composeBothLoanInv{,Flip}`) now discharge
  their half-chain child reachability **internally**, from each arm's own `hr : c.Reachable`
  via the `covHalf*`/`conHalf*` `Reachable` constructors (all four now shipped in live core).
  So the whole route no longer threads a `BothReachProvider` bundle, and `hboth` is gone
  from every signature below and from the top-level obligation list. -/

/-! ## §1 — the 25-way per-state cover and global provider -/

/-- ⭐⭐ **`coveredPlusGB`** — `coveredPlusG` plus the two `.both` loan arms. -/
def Block1CoveredPlus.coveredPlusGB {D : DeclCtx} {Δ : TyVarCtx}
    (s : AdmittedState D Δ) : Prop :=
  Block1CoveredPlus.coveredPlusG s ∨
    (@BothBlkArm.composeBothLoanInv D Δ s.Γ s.p s.a s.b s.hwa s.hwb s.c s.hr s.hf s.w
      s.recur).isSome = true ∨
    (@BothBlkArm.composeBothLoanInvFlip D Δ s.Γ s.p s.a s.b s.hwa s.hwb s.c s.hr s.hf s.w
      s.recur).isSome = true

/-- ✅ `coveredPlusG` injects into `coveredPlusGB`. -/
theorem Block1CoveredPlus.coveredPlusGB_of_coveredPlusG {D : DeclCtx} {Δ : TyVarCtx}
    (s : AdmittedState D Δ)
    (h : Block1CoveredPlus.coveredPlusG s) : Block1CoveredPlus.coveredPlusGB s :=
  Or.inl h

/-- ✅ `Covered` injects into `coveredPlusGB` (transports the gate case for free). -/
theorem Block1CoveredPlus.coveredPlusGB_of_covered {D : DeclCtx} {Δ : TyVarCtx}
    (s : AdmittedState D Δ) (h : s.Covered) :
    Block1CoveredPlus.coveredPlusGB s :=
  Or.inl (Or.inl h)

/-- The 25-way global coverage predicate. -/
def CoverageProviderNPlusGB (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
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
    (MutBorrowGateArm.composeMutBorrowGateInvMirror hD hwa hwb c hr hf w rec).isSome = true ∨
    (BothBlkArm.composeBothLoanInv hwa hwb c hr hf w rec).isSome = true ∨
    (BothBlkArm.composeBothLoanInvFlip hwa hwb c hr hf w rec).isSome = true

/-! ## §2 — the twenty-five-way `sorry`-free cascade -/

noncomputable def composeFuelCPlusGB (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value}
    (cov : CoverageProviderNPlusGB D Δ) (hD : D.WellFormed)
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
          composeFuelCPlusGB c'.comp₁ c'.decl c'.mass cov hD hwa' hwb' c' hr' hf'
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
      let g23 := BothBlkArm.composeBothLoanInv hwa hwb c hr hf w recC
      let g24 := BothBlkArm.composeBothLoanInvFlip hwa hwb c hr hf w recC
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
      match h23 : g23 with
      | some r => r
      | none =>
      match h24 : g24 with
      | some r => r
      | none =>
      have hcov :
        g1.isSome = true ∨ g2.isSome = true ∨ g3.isSome = true ∨ g4.isSome = true ∨
        g5.isSome = true ∨ g6.isSome = true ∨ g7.isSome = true ∨ g8.isSome = true ∨
        g9.isSome = true ∨ g10.isSome = true ∨ g11.isSome = true ∨ g12.isSome = true ∨
        g13.isSome = true ∨ g14.isSome = true ∨ g15.isSome = true ∨ g16.isSome = true ∨
        g17.isSome = true ∨ g18'.isSome = true ∨ g18.isSome = true ∨ g19.isSome = true ∨
        g20.isSome = true ∨ g21.isSome = true ∨ g22.isSome = true ∨ g23.isSome = true ∨
        g24.isSome = true :=
        cov hD hwa hwb c hr hf w hnorm recC
      absurd hcov (by
        simp only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18',h18,h19,
          h20,h21,h22,h23,h24, Option.isSome_none, Bool.false_eq_true, or_self,
          not_false_eq_true])
termination_by (n₁, n₂, n₃)
decreasing_by
  all_goals exact fuelLt hlt h₁ h₂ h₃

/-! ## §3 — the transitivity payoff (25-way) -/

/-- A global 25-way coverage provider. -/
abbrev GlobalCoverageProviderPlusGB : Prop :=
  ∀ (D : DeclCtx) (Δ : TyVarCtx), CoverageProviderNPlusGB D Δ

/-- ✅ The global 25-way provider yields the shipped `ComposeChain`. -/
noncomputable def composeChainCPlusGB
    (cov : GlobalCoverageProviderPlusGB) : ComposeChain :=
  fun {D Δ _Γ _p _a _b} hD hwa hwb c hr hfr =>
    composeFuelCPlusGB c.comp₁ c.decl c.mass (cov D Δ) hD hwa hwb c hr hfr
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

/-- ⭐⭐⭐ **TRANSITIVITY FROM A 25-WAY COVERAGE PROVIDER, `sorry`-free.** -/
theorem Subtype.transOfComposeCPlusGB
    (cov : GlobalCoverageProviderPlusGB)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Subtype.trans_of_compose (composeChainCPlusGB cov) hD hwa h₀ h₁

/-- ⭐⭐ **A global `coveredPlusGB` cover IS a 25-way provider.** -/
theorem coverageProviderNPlusGB_of_forall_coveredPlusGB {D : DeclCtx} {Δ : TyVarCtx}
    (H : ∀ s : AdmittedState D Δ, Block1CoveredPlus.coveredPlusGB s) :
    CoverageProviderNPlusGB D Δ := by
  intro Γ p a b hD hwa hwb c hr hf w hw rec
  have h := H { Γ := Γ, p := p, a := a, b := b, hD := hD, hwa := hwa, hwb := hwb,
                c := c, hr := hr, hf := hf, w := w, hw := hw, recur := rec }
  simp only [Block1CoveredPlus.coveredPlusGB, Block1CoveredPlus.coveredPlusG,
    AdmittedState.Covered, or_assoc] at h ⊢
  exact h

/-- ⭐⭐⭐ **TRANSITIVITY FROM A GLOBAL `coveredPlusGB` COVER, `sorry`-free.**  The
    fallback route widened to the two `.both` loan arms — now unconditional (the
    `.both` reachability is discharged internally from each arm's own `hr`). -/
theorem Subtype.transOfForallCoveredPlusGB
    (Hcov : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1CoveredPlus.coveredPlusGB s)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Subtype.transOfComposeCPlusGB
    (fun D Δ => coverageProviderNPlusGB_of_forall_coveredPlusGB (D := D) (Δ := Δ) (fun s => Hcov s))
    hD hwa h₀ h₁

end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1CoveredPlus.coveredPlusGB
#print axioms BorrowCheck.BC.Block1CoveredPlus.coveredPlusGB_of_covered
#print axioms BorrowCheck.BC.composeFuelCPlusGB
#print axioms BorrowCheck.BC.coverageProviderNPlusGB_of_forall_coveredPlusGB
#print axioms BorrowCheck.BC.Subtype.transOfForallCoveredPlusGB
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
