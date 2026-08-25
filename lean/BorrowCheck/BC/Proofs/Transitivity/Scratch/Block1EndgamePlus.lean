/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1EndgamePlus — laneH1.

  ⭐⭐⭐ **THE CONSTRUCTIVE DESTRUCTION OF LEDGER ROW 6.**

  Row 6 recorded the 20th arm as unusable because feeding it back "needs a core
  `composeFuel` edit".  That is a red herring: the endgame does NOT run through the
  upstream `composeFuel` (which carries the target `sorry`), it runs through the
  Scratch-side, already-`sorry`-free `composeFuelC` / `CoverageProviderN` /
  `Subtype.transOfComposeC` (`FallThrough.lean` §Y).  Those live DOWNSTREAM of the
  arms, so they CAN name `composeMutBorrowBlk` with no import cycle whatsoever.

  This module carries the whole cascade endgame to **twenty arms**, `sorry`-free:
  * `CoverageProviderNPlus`   — `CoverageProviderN` + the block-arm disjunct;
  * `composeFuelCPlus`        — `composeFuelC` + the 20th `let g19`, its `match`, and
                                the fall-through `absurd` extended to the 20-way cover.
                                Termination is `all_goals exact fuelLt hlt h₁ h₂ h₃`,
                                unchanged — the new arm supplies its own `MLt` via
                                `recC`, exactly as the other nineteen (empirically
                                confirmed by `Block1FuelPlus.composeFuelPlus`).

  ⇒ a global `CoverageProviderNPlus` provider yields transitivity with the same
  plumbing as `transOfComposeC`, and block 1 is then served by the arm — no
  `HevQuantN` emptiness premise on the block states, no core edit, no cycle.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1CoveredPlus
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1MutBorrowBlkArm

set_option maxHeartbeats 4000000

namespace BorrowCheck.BC

/-! ## §1 — the twenty-way coverage predicate -/

def CoverageProviderNPlus (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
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
      (Block1CoveredPlus.hrpOf c w)).isSome = true


/-! ## §2 — the twenty-way sorry-free cascade -/

noncomputable def composeFuelCPlus (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx}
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
          composeFuelCPlus c'.comp₁ c'.decl c'.mass cov hD hwa' hwb' c' hr' hf'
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
      -- ⭐ dispatch position 18; `g18` keeps its historical meaning below.
      let g18' := composeMutLoanRightInv hD hwa hwb c hr hf w recC
      let g18 := composeLoanCancel hwa hwb c hr hf w recC
      let g19 := Block1MutBorrowBlkArm.composeMutBorrowBlk hwa hwb c hr hf w recC
        (Block1CoveredPlus.hrpOf c w)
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
        g18'.isSome = true ∨
        g18.isSome = true ∨
        g19.isSome = true :=  -- coverage disjunction (twenty-way)
        cov hD hwa hwb c hr hf w hnorm recC
      absurd hcov (by
        simp only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18',h18,h19, Option.isSome_none, Bool.false_eq_true,
          or_self, not_false_eq_true])
termination_by (n₁, n₂, n₃)
decreasing_by
  all_goals exact fuelLt hlt h₁ h₂ h₃

/-! ## §3 — the transitivity payoff, mirroring `FallThrough` §Y (20-way) -/

/-- The fuel type of the 20-way route — `ComposeFuelCov` with the block-arm cover. -/
abbrev ComposeFuelCovPlus : Type :=
  ∀ (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value}, CoverageProviderNPlus D Δ →
    D.WellFormed → a.WellFormed D Δ → b.WellFormed D Δ →
    (c : GenChain D Δ Γ p a b) → c.Reachable → c.Fresh →
    c.comp₁ ≤ n₁ → c.decl ≤ n₂ → c.mass ≤ n₃ →
    SubtypeVT D Δ Γ p a b

/-- ✅ **The 20-way cascade inhabits it** — `composeFuelCPlus` is `sorry`-free. -/
noncomputable def composeFuelCovPlus : ComposeFuelCovPlus :=
  fun n₁ n₂ n₃ {_D _Δ _Γ _p _a _b} cov hD hwa hwb c hr hf h₁ h₂ h₃ =>
    composeFuelCPlus n₁ n₂ n₃ cov hD hwa hwb c hr hf h₁ h₂ h₃

/-- A global 20-way coverage provider. -/
abbrev GlobalCoverageProviderPlus : Prop :=
  ∀ (D : DeclCtx) (Δ : TyVarCtx), CoverageProviderNPlus D Δ

/-- ✅ The global 20-way provider yields the shipped `ComposeChain`. -/
noncomputable def composeChainCPlus (cov : GlobalCoverageProviderPlus) : ComposeChain :=
  fun {D Δ _Γ _p _a _b} hD hwa hwb c hr hfr =>
    composeFuelCovPlus c.comp₁ c.decl c.mass (cov D Δ) hD hwa hwb c hr hfr
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

/-- ⭐⭐⭐ **TRANSITIVITY FROM A 20-WAY COVERAGE PROVIDER, `sorry`-FREE.**  Same plumbing
    as `Subtype.transOfComposeC`, but the cover now includes the block arm — so block 1
    is served by `composeMutBorrowBlk` rather than assumed empty via `HevQuantN`.  The
    entire remaining transitivity obligation is concentrated in the hypothesis `cov`
    (`GlobalCoverageProviderPlus`), with `sorryAx` absent. -/
theorem Subtype.transOfComposeCPlus (cov : GlobalCoverageProviderPlus)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Subtype.trans_of_compose (composeChainCPlus cov) hD hwa h₀ h₁

/-! ## §4 — ⭐⭐ the bridge from `Block1Route`'s `h1` route to the provider

`Block1CoveredPlus.coveredPlus s` is `s.Covered ∨ (block arm).isSome`, i.e. the 20-way
cover on the single state `s`.  A *global* `coveredPlus` cover is exactly
`GlobalCoverageProviderPlus`, up to the record-repackaging `FallThrough` §W already uses
for the 19-way `coverageProviderN_iff_forall_covered`.  ⇒ once blocks 1–4 all deliver
`coveredPlus` (block 1 via `Block1Route.h1_coveredPlus`, blocks 2–4 via
`coveredPlus_of_covered ∘ (existing serving lemmas)`), transitivity follows with no
`HevQuantN` emptiness premise and no core edit. -/

/-- ⭐⭐ **A global `coveredPlus` cover IS a 20-way provider.** -/
theorem coverageProviderNPlus_of_forall_coveredPlus {D : DeclCtx} {Δ : TyVarCtx}
    (H : ∀ s : AdmittedState D Δ, Block1CoveredPlus.coveredPlus s) :
    CoverageProviderNPlus D Δ := by
  intro Γ p a b hD hwa hwb c hr hf w hw rec
  have h := H { Γ := Γ, p := p, a := a, b := b, hD := hD, hwa := hwa, hwb := hwb,
                c := c, hr := hr, hf := hf, w := w, hw := hw, recur := rec }
  simp only [Block1CoveredPlus.coveredPlus, AdmittedState.Covered, or_assoc] at h ⊢
  exact h

/-- ⭐⭐⭐ **TRANSITIVITY FROM A GLOBAL `coveredPlus` COVER, `sorry`-free.**  The endgame in
    the exact shape `Block1Route` feeds: a global 20-way cover (block 1 served by the arm)
    yields `Subtype.trans`. -/
theorem Subtype.transOfForallCoveredPlus
    (Hcov : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1CoveredPlus.coveredPlus s)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Subtype.transOfComposeCPlus
    (fun D Δ => coverageProviderNPlus_of_forall_coveredPlus (fun s => Hcov s)) hD hwa h₀ h₁

end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.CoverageProviderNPlus
#print axioms BorrowCheck.BC.composeFuelCPlus
#print axioms BorrowCheck.BC.composeFuelCovPlus
#print axioms BorrowCheck.BC.composeChainCPlus
#print axioms BorrowCheck.BC.Subtype.transOfComposeCPlus
#print axioms BorrowCheck.BC.coverageProviderNPlus_of_forall_coveredPlus
#print axioms BorrowCheck.BC.Subtype.transOfForallCoveredPlus
end Audit
