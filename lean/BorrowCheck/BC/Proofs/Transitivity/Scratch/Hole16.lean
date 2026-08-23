import BorrowCheck.BC.Proofs.Transitivity.Scratch.Assembly
import BorrowCheck.BC.Proofs.Transitivity.Scratch.FrontWalk
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleGuards
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ContraScanGate

/-!
  # `HOLE 16` — `Assembly.GatedGuardResidual`, settled polarity by polarity

  Residual F of `Scratch/Assembly.lean`: the five gated compose arms must cover
  the marker `w.1.gatedAtClaimedEnd ∨ (asMutLoanRight? w.1).isSome`.  The marker
  changed twice today (D21 invariant `headIsGated ∧ lastIsGated`; D22
  contravariant `headIsGated ∨ (asMutLoanRightFirstScan? c).isSome`), and the two
  changes have **opposite** consequences for this guard-level residual:

  | polarity        | which arm claims the gate                         | verdict |
  |-----------------|---------------------------------------------------|---------|
  | `covariant`     | `composeForgetGate` (END walk), `composeMutLoanRight` (END scan) | TRUE modulo `Coverage.ForgetBackTotalOn allBase` (open, D9) |
  | `contravariant` | `composeForgetGateContra`, `composeMutLoanRightContra` — **HEAD-only** | **FALSE**: the D22 `asMutLoanRightFirstScan?` disjunct admits a `mutLoanRight` gate at depth ≥ 2, which no head-only arm reads |
  | `invariant`     | `composeForgetGateInv` (both ends)                | **VACUOUSLY TRUE** — hypothesis unsatisfiable |

  * `covariant` — the covariant arms are *walks/scans* to the chain's end
    (`forgetGateBackWalk?`, `mutLoanRightForgetWalk?`), so `lastIsGated` /
    `asMutLoanRight?` are served.  Reduces to the single open obligation
    `Coverage.ForgetBackTotalOn (fun c => c.AllUses GenKinds.allBase)` (D9), and
    the `composeMutLoanRight` arm additionally meets the documented `And.rec`
    reduction wall (`CascadeDecline.lean`).

  * `contravariant` — the contravariant arms are *head-only*
    (`mutLoanRightForgetFrontWalk?`, `forgetGateFrontWalk?` read the FIRST
    element only).  D22 widened the marker with a *scanning* disjunct
    `asMutLoanRightFirstScan?` that finds a `mutLoanRight` gate behind a
    comparison — but no gated arm was widened to match.  So the marker fires
    while every arm declines.  `ContraScanGate`'s `witness`
    (`cons cmp (single gate)`) is the counterexample, at the guard level.

  * `invariant` — `HoleGateInv.inv_not_headIsGated` makes `headIsGated`
    unsatisfiable, and `asMutLoanRight?` is `none` at invariant, so both
    disjuncts of the hypothesis are false.  Proved UNCONDITIONALLY here.
-/

namespace BorrowCheck.BC
namespace Hole16

open Assembly

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! ## §1 — `invariant`: the hypothesis is unsatisfiable, so the residual is
    VACUOUSLY TRUE (unconditional). -/

/-- `GenChain.asMutLoanRight?` is `none` on every invariant chain: it is built
    entirely out of `Gen.asMutLoanRightLast?`, which `HoleGateInv` proves `none`
    at invariant. -/
theorem inv_asMutLoanRight_none :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b), p = .invariant →
      c.asMutLoanRight? = none
  | _, _, .single g, hp => by
      simp only [GenChain.asMutLoanRight?,
        HoleGateInv.inv_asMutLoanRightLast_none g hp]
  | _, _, .cons g t, hp => by
      simp only [GenChain.asMutLoanRight?, inv_asMutLoanRight_none t hp,
        HoleGateInv.inv_asMutLoanRightLast_none g hp]

/-- ✅✅ **`GatedGuardResidual` at `p = .invariant` — TRUE, VACUOUSLY, and
    UNCONDITIONALLY.**  Both disjuncts of the hypothesis are false at invariant:
    `gatedAtClaimedEnd` is `headIsGated ∧ lastIsGated` (D21), whose first
    conjunct contradicts `HoleGateInv.inv_not_headIsGated`; and
    `(asMutLoanRight? w.1).isSome` contradicts `inv_asMutLoanRight_none`.  No
    `Coverage.ForgetBackTotalOn` hypothesis, and no gate arm, is needed. -/
theorem gatedGuardResidual_inv (hD : D.WellFormed) :
    GatedGuardResidual D Δ Γ .invariant hD := by
  intro a b hwa hwb c hr hf w rec hgate
  exfalso
  rcases hgate with hg | hg
  · have hhead : w.1.headIsGated := by
      have : w.1.gatedAtClaimedEnd = (w.1.headIsGated ∧ w.1.lastIsGated) := rfl
      exact (this ▸ hg).1
    exact HoleGateInv.inv_not_headIsGated w.1 rfl hhead
  · rw [inv_asMutLoanRight_none w.1 rfl] at hg
    exact absurd hg (by simp)

/-! ## §2 — `contravariant`: the residual is now SERVED (D22-contra landing).

⚠⚠ **OVERTURNED (§434 Option A / §425).**  This section formerly argued the
contravariant residual is FALSE, because the D22 marker admits a `mutLoanRight`
gate at depth ≥ 2 through `asMutLoanRightFirstScan?` while
`composeMutLoanRightContra` read only the HEAD via `asMutLoanRightFirst?` /
`mutLoanRightForgetFrontWalk?`.  Option A **repoints that arm at the SCANNING
pair** (`asMutLoanRightFirstScan?` + `mutLoanRightForgetFrontScanWalk?`), so on
`ContraScanGate`'s witness `cons cmp (single gate)` — a `mutLoan` comparison in
front of a contravariant `mutLoanRight` gate — the arm now **FIRES**
(`contra_arms_status_on_witness`, 2nd conjunct).  The other four gated arms still
decline (three by polarity, `composeForgetGateContra` because its head is a
comparison).

⚠ The arm now firing is **modulo `hT`** in general (the walk half's universal
totality is `Coverage.ForgetBackTotalOn allBase`, D9), at PARITY with covariant —
but on this concrete witness both guards reduce to `some` by `rfl`, so the firing
here is unconditional. -/

variable {b σ₁ σ₂ : Value} {α₁ α₂ : Option Lifetime}

/-- **Arm status on the §402 witness, after the D22-contra landing.**
    `composeMutLoanRight`, `composeForgetGate`, `composeForgetGateInv` are `none`
    at `contravariant` by polarity; `composeForgetGateContra` declines because the
    witness's HEAD is a `mutLoan` comparison (`forgetGateFrontWalk?` is a
    HEAD-read); and **`composeMutLoanRightContra` FIRES**, because the scanning
    pair reaches the `mutLoanRight` gate at the tail. -/
theorem contra_arms_status_on_witness
    (hle : LftLe Γ α₂ α₁) (hin : SubtypeT D Δ Γ σ₂ σ₁)
    (hsub : SubtypeT D Δ (Γ.kill α₂) b σ₂) (hfrg : ForgettableT D Δ Γ true b)
    (hD : D.WellFormed)
    (hwa : (Value.mutLoan α₁ σ₁).WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .contravariant (.mutLoan α₁ σ₁) b)
    (hr : c.Reachable) (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hw : w.1 = ContraScan.witness hle hin hsub hfrg) :
    (composeMutLoanRight hwa hwb c hr hf w rec).isSome = false ∧
    (composeMutLoanRightContra hwa hwb c hr hf w rec).isSome = true ∧
    (composeForgetGate hD hwa c w rec).isSome = false ∧
    (composeForgetGateContra hD hwb c w rec).isSome = false ∧
    (composeForgetGateInv hD hwa hwb c w rec).isSome = false := by
  refine ⟨rfl, ?_, rfl, ?_, rfl⟩
  · exact GlobalCoverage.composeMutLoanRightContra_isSome_of_view_of_walk hwa hwb
      c hr hf w rec (by rw [hw]; rfl) (by rw [hw]; rfl)
  · have hf2 : GenChain.forgetGateFrontWalk? hD
        ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 hwb = none := by rw [hw]; rfl
    simp only [composeForgetGateContra, hf2]
    rfl

/-- The residual's hypothesis holds on the witness — via the D22 scan disjunct,
    even though `headIsGated` fails (the head is a comparison). -/
theorem contra_hypothesis_holds_on_witness
    (hle : LftLe Γ α₂ α₁) (hin : SubtypeT D Δ Γ σ₂ σ₁)
    (hsub : SubtypeT D Δ (Γ.kill α₂) b σ₂) (hfrg : ForgettableT D Δ Γ true b)
    (c : GenChain D Δ Γ .contravariant (.mutLoan α₁ σ₁) b) (w : Normalised c)
    (hw : w.1 = ContraScan.witness hle hin hsub hfrg) :
    w.1.gatedAtClaimedEnd ∨ (GenChain.asMutLoanRight? w.1).isSome = true := by
  refine Or.inl ?_
  rw [hw]
  exact Or.inr (ContraScanGate.scan_fires hle hin hsub hfrg)

/-- ✅✅ **`GatedGuardResidual` at `contravariant` is now SUPPLIABLE on the §402
    witness (OVERTURNED, D22-contra landing §434 Option A / §425).**  Formerly
    this was `..._unsuppliable`, deriving `False` from a proof of the residual by
    showing all five gated arms decline on the witness.  Option A repoints arm 14
    at the scanning pair, so `composeMutLoanRightContra` now **fires** on that
    very witness — the §402 counterexample is SERVED.  Concretely, the arm-14
    disjunct of the residual's five-way disjunction holds on the witness.

    ⚠ This does not close the *universal* contravariant residual outright (the
    walk half's totality is `hT = Coverage.ForgetBackTotalOn allBase`, D9, still
    open) — it establishes PARITY with the covariant side, whose residual depends
    on the same `hT`. -/
theorem gatedGuardResidual_contra_witness_served
    (hle : LftLe Γ α₂ α₁) (hin : SubtypeT D Δ Γ σ₂ σ₁)
    (hsub : SubtypeT D Δ (Γ.kill α₂) b σ₂) (hfrg : ForgettableT D Δ Γ true b)
    (hD : D.WellFormed)
    (hwa : (Value.mutLoan α₁ σ₁).WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .contravariant (.mutLoan α₁ σ₁) b)
    (hr : c.Reachable) (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hw : w.1 = ContraScan.witness hle hin hsub hfrg) :
    (composeMutLoanRightContra hwa hwb c hr hf w rec).isSome = true :=
  (contra_arms_status_on_witness hle hin hsub hfrg hD hwa hwb c hr hf w rec hw).2.1

/-! ## §3 — `covariant`: TRUE, but only modulo the open obligation
    `Coverage.ForgetBackTotalOn allBase` (D9).

The covariant arms are END walks/scans, so the marker `lastIsGated` and the
`asMutLoanRight?` disjunct are both *located* by an arm — unlike contravariant,
there is no scan gap.  What remains is the `forgetBack` transport, i.e. exactly
`Coverage.ForgetBackTotalOn (fun c => c.AllUses GenKinds.allBase)`, which D9
records as a genuine open hole (no proof anywhere in the tree).

Below: the unconditional **marker decomposition** (`lastIsGated` splits into the
two covariant-live views), and the forget-gate route closed *modulo* `hT` by
citing `composeForgetGate_isSome_of_walk`.  ⚠ The `mutLoanRight` route reduces to
`GenChain.mutLoanRightForgetOr?_isSome hT` + `asMutLoanRight?`, but the guard
`composeMutLoanRight` additionally meets the documented `And.rec` reduction wall
(`CascadeDecline.lean`), so the *full* covariant residual is not assembled here. -/

/-- The two FRONT views are `none` on a covariant element (mirror of
    `HoleGateInv`'s invariant facts). -/
theorem cov_asForgetGateFirst_none {a b : Value} (g : Gen D Δ Γ p a b)
    (hp : p = .covariant) : g.asForgetGateFirst? = none := by
  cases g with
  | base h => subst hp; cases h with | covariant h₀ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

theorem cov_asMutLoanRightFirst_none {a b : Value} (g : Gen D Δ Γ p a b)
    (hp : p = .covariant) : g.asMutLoanRightFirst? = none := by
  cases g with
  | base h => subst hp; cases h with | covariant h₀ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

/-- A gated covariant element is read by one of the two END views. -/
theorem cov_isGated_cases {a b : Value} (g : Gen D Δ Γ p a b)
    (hp : p = .covariant) (hg : Gen.IsGated g) :
    g.asMutLoanRightLast?.isSome = true ∨ g.asForgetGate?.isSome = true := by
  rcases hg with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · rw [cov_asForgetGateFirst_none g hp] at h; exact absurd h (by simp)
  · rw [cov_asMutLoanRightFirst_none g hp] at h; exact absurd h (by simp)

/-- ✅ **The covariant marker decomposition** (unconditional).  `lastIsGated`
    routes to the two END predicates the covariant arms actually consume:
    `EndsInGate` (the LAST element applies a forget gate) or `HoldsMutLoanRight`
    (some element applies `Subtype-MutableLoan-Right`). -/
theorem cov_lastIsGated_cases :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b),
      c.lastIsGated → GenChain.EndsInGate c ∨ GenChain.HoldsMutLoanRight c
  | _, _, .single g, hg => by
      rcases cov_isGated_cases g rfl hg with h | h
      · exact Or.inr h
      · exact Or.inl h
  | _, _, .cons g t, hg => by
      rcases cov_lastIsGated_cases t hg with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-- ✅ **The covariant forget-gate route, closed modulo `hT`.**  When the chain's
    last element applies a forget-back gate, `composeForgetGate` fires — this is
    `composeForgetGate_isSome_of_walk`, whose only hypothesis is
    `Coverage.ForgetBackTotalOn allBase`. -/
theorem cov_composeForgetGate_of_endsInGate {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ)
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c' => c'.AllUses GenKinds.allBase))
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : GenChain.EndsInGate w.1) :
    (composeForgetGate hD hwa c w rec).isSome = true :=
  composeForgetGate_isSome_of_walk hD hwa hT c w rec h

section Audit
#print axioms Hole16.inv_asMutLoanRight_none
#print axioms Hole16.gatedGuardResidual_inv
#print axioms Hole16.contra_arms_status_on_witness
#print axioms Hole16.contra_hypothesis_holds_on_witness
#print axioms Hole16.gatedGuardResidual_contra_witness_served
#print axioms Hole16.cov_lastIsGated_cases
#print axioms Hole16.cov_composeForgetGate_of_endsInGate
end Audit

end Hole16
end BorrowCheck.BC
