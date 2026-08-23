import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleCompare

/-! # §1 — `GateResidual` at INVARIANT is TRUE — VACUOUSLY

⚠⚠ **The verdict, and how it differs from contravariant.**  `bc-contrascan`
proved `GateResidual` at `contravariant` is **FALSE** (`ContraScanGate.lean`): a
contravariant `mutLoanRight` gate is a real gated element, so
`t.gatedAtClaimedEnd` is satisfiable while no `ViewFires` disjunct fires.

At **invariant** the hypothesis itself is **unsatisfiable**.  `gatedAtClaimedEnd`
at invariant is `headIsGated ∧ lastIsGated` (the D21 restriction), and
`headIsGated`/`lastIsGated` read `Gen.IsGated` of an element.  **No invariant
element is gated**: all four gate views (`asMutLoanRightLast?`, `asForgetGate?`,
`asForgetGateFirst?`, `asMutLoanRightFirst?`) return `none` on an invariant
element — each is `none` on `subst`/`declSub`/`flip`/`both`, and on `base h`
delegates to a `SubtypeVT` descender whose **`invariant _ _ => none`** arm
declines (`MutLoanRight.lean:54,565`, `ForgetBack.lean:217,1696`).  So
`t.gatedAtClaimedEnd` is false and the residual is vacuously true.

This matches the standing note (`HoleGated.lean:196`) that the invariant marker
is "dormant only because invariant `IsGated` is currently unsatisfiable" — now
proved, and consumed to discharge residual B at invariant. -/

namespace BorrowCheck.BC
namespace HoleGateInv

open GlobalCoverage HoleCompare

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! ## §2 — no invariant element fires any gate view -/

theorem inv_asMutLoanRightLast_none {a b : Value} (g : Gen D Δ Γ p a b)
    (hp : p = .invariant) : g.asMutLoanRightLast? = none := by
  cases g with
  | base h => subst hp; cases h with | invariant h₀ h₁ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

theorem inv_asForgetGate_none {a b : Value} (g : Gen D Δ Γ p a b)
    (hp : p = .invariant) : g.asForgetGate? = none := by
  cases g with
  | base h => subst hp; cases h with | invariant h₀ h₁ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

theorem inv_asForgetGateFirst_none {a b : Value} (g : Gen D Δ Γ p a b)
    (hp : p = .invariant) : g.asForgetGateFirst? = none := by
  cases g with
  | base h => subst hp; cases h with | invariant h₀ h₁ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

theorem inv_asMutLoanRightFirst_none {a b : Value} (g : Gen D Δ Γ p a b)
    (hp : p = .invariant) : g.asMutLoanRightFirst? = none := by
  cases g with
  | base h => subst hp; cases h with | invariant h₀ h₁ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

theorem inv_not_isGated {a b : Value} (g : Gen D Δ Γ p a b)
    (hp : p = .invariant) : ¬ Gen.IsGated g := by
  intro hg
  rcases hg with h | h | h | h
  · rw [inv_asMutLoanRightLast_none g hp] at h; exact absurd h (by simp)
  · rw [inv_asForgetGate_none g hp] at h; exact absurd h (by simp)
  · rw [inv_asForgetGateFirst_none g hp] at h; exact absurd h (by simp)
  · rw [inv_asMutLoanRightFirst_none g hp] at h; exact absurd h (by simp)

/-! ## §3 — the chain-level consequence and the residual -/

/-- No invariant chain is gated at its head. -/
theorem inv_not_headIsGated {a b : Value} (t : GenChain D Δ Γ p a b)
    (hp : p = .invariant) : ¬ t.headIsGated := by
  cases t with
  | single h => exact inv_not_isGated h hp
  | cons h _ => exact inv_not_isGated h hp

/-- ✅✅ **Residual B (`GateResidual`) at `p = .invariant` — TRUE, vacuously.**

    This is `Assembly.GateResidual D Δ Γ .invariant hD ctor` (the `p` the
    assembly instantiates at the invariant branch).  `t.gatedAtClaimedEnd` at
    invariant is `t.headIsGated ∧ t.lastIsGated`; its first conjunct contradicts
    `inv_not_headIsGated`, so the hypothesis never holds and the conclusion is
    free. -/
theorem gateResidual_inv (hD : D.WellFormed) (ctor : Nat) :
    ∀ {a m b : Value} (g : Gen D Δ Γ .invariant a m)
      (t : GenChain D Δ Γ .invariant m b) (hnr : (GenChain.cons g t).NoRefl),
      (Variance.invariant) ≠ .covariant → t.gatedAtClaimedEnd →
      (GenChain.cons g t).ViewFires hnr hD ctor := by
  intro a m b g t hnr _ hgate
  exact absurd hgate.1 (inv_not_headIsGated t rfl)

/-! ## §4 — suppliability against the real consumer `HoleCompare.hole12` -/

/-- ✅✅ **SUPPLIABILITY — `gateResidual_inv` fills `hole12`'s gate slot at
    invariant.**  `hole12`'s `Hgated` argument is
    `p ≠ .covariant → t.gatedAtClaimedEnd → (cons g t).ViewFires`; at `p =
    .invariant` this is exactly `gateResidual_inv hD ctor g t hnr`.  The other two
    residual slots (`Hfield`, `Hpair`) are supplied unchanged; here they are
    hypotheses, since they are the other agents' obligations.  So residual B at
    invariant is dischargeable with **no `GateResidual` hypothesis at all**. -/
theorem gateResidual_inv_supplies_hole12 {a m b : Value}
    (g : Gen D Δ Γ .invariant a m) (t : GenChain D Δ Γ .invariant m b)
    (hD : D.WellFormed) (ctor : Nat) (hnr : (GenChain.cons g t).NoRefl)
    (hc : Gen.IsCmp g hnr.1) (hIH : t.ViewFires hnr.2 hD ctor)
    (Hfield : (t.asAdtField? hD ctor).isSome = true →
      (GenChain.cons g t).ViewFires hnr hD ctor)
    (Hpair : t.headIsElim → GenChain.headMoves g t) :
    (GenChain.cons g t).ViewFires hnr hD ctor :=
  hole12 g t hD ctor hnr hc hIH Hfield
    (fun hp hgate => gateResidual_inv hD ctor g t hnr hp hgate) Hpair

section Audit
#print axioms inv_not_isGated
#print axioms inv_not_headIsGated
#print axioms gateResidual_inv
#print axioms gateResidual_inv_supplies_hole12
end Audit

end HoleGateInv
end BorrowCheck.BC
