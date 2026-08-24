import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockRepair
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block2Seam

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockContraFix — `laneIntegrate`.

  ⭐ PART 2: the defect laneGB found in its own repair.  `GateBlockRepair`'s
  `GenChain.GateBlockCov` at **contravariant** is `c.reverse.AnyGate`, and this is
  **identically false** — `GenChain.reverse` wraps every element in the `Gen.flip`
  constructor, on which `Gen.asForgetGate?` is `none`.  Same defect class as §GB.1,
  one level down.

  Two things landed here:
  1. §1 — the defect **proved as a theorem** at every contravariant chain
     (`not_gateBlockCov_of_contravariant`), so no future lane can mistake the
     branch for a working one.  ⭐ Why it is acceptable to leave the frozen
     `GateBlockCov` as is: contravariant-gated states fall into block 4′ and are
     served there by **arm 16** (`Block4Serve`'s `hcontra`), so the cover stays
     sound; the branch is vacuous-but-harmless.
  2. §2 — the **corrected primitive** for a future re-base: `GenChain.AnyGateFront`,
     reading `Gen.asForgetGateFirst?` — which is what `composeForgetGateContra`
     *actually* reads (`forgetGateFrontWalk?` = `asForgetGateFirst?` at the head,
     `SubtypeTCompose.lean:1749`).  ⭐ It is NON-vacuous at contravariant
     (`anyGateFront_contraGate`), unlike `reverse.AnyGate`.

  ⛔ This module does NOT modify the frozen `GateBlockCov` or the cover; it is
  additive.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC

open InvGatedServe BotReach

/-! ## §1 — THE DEFECT, PROVED: `GateBlockCov` is identically false at contravariant

`GenChain.reverse` is built from `reverseAux`, which conses `g.flip` for every
element `g`.  `Gen.asForgetGate?` matches `| flip _ => none`, so `AnyGate` on any
reversed chain is false — at every polarity, `single` or `cons`. -/

/-- Every element of a `reverseAux` output is a `Gen.flip`, so its `AnyGate` is the
    accumulator's. -/
theorem GenChain.not_anyGate_reverseAux {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {d : Value} : {m b : Value} → (t : GenChain D Δ Γ p m b) →
    (acc : GenChain D Δ Γ p.reverse m d) → ¬ acc.AnyGate →
    ¬ (GenChain.reverseAux t acc).AnyGate
  | _, _, .single g, acc, hacc => by
      simp only [GenChain.reverseAux, GenChain.AnyGate, Gen.asForgetGate?,
        Option.isSome_none, Bool.false_eq_true, false_or]
      exact hacc
  | _, _, .cons g t, acc, hacc =>
      GenChain.not_anyGate_reverseAux t (.cons g.flip acc) (by
        simp only [GenChain.AnyGate, Gen.asForgetGate?, Option.isSome_none,
          Bool.false_eq_true, false_or]
        exact hacc)

/-- ⭐ **No reversed chain is in the (raw) gate block** — at every polarity. -/
theorem GenChain.not_anyGate_of_reverse {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    ¬ c.reverse.AnyGate
  | _, _, .single g => by
      simp only [GenChain.reverse, GenChain.AnyGate, Gen.asForgetGate?,
        Option.isSome_none, Bool.false_eq_true, not_false_eq_true]
  | _, _, .cons g t => by
      simp only [GenChain.reverse]
      exact GenChain.not_anyGate_reverseAux t (.single g.flip) (by
        simp only [GenChain.AnyGate, Gen.asForgetGate?, Option.isSome_none,
          Bool.false_eq_true, not_false_eq_true])

/-- ⛔⛔ **THE DEFECT, AS A THEOREM**: `GateBlockCov` is identically false at every
    contravariant chain.  ⇒ `GateBlockCov` does **not** capture contravariant
    gates — it is covariant/invariant-only, the same shape §GB.1 diagnosed for the
    old predicate.  Acceptable because contravariant gates are served in block 4′
    by arm 16 (`Block4Serve`); recorded so no lane builds a serving lemma against
    this branch. -/
theorem GenChain.not_gateBlockCov_of_contravariant {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (c : GenChain D Δ Γ .contravariant a b) :
    ¬ c.GateBlockCov :=
  GenChain.not_anyGate_of_reverse c

/-! ## §2 — THE CORRECTED PRIMITIVE: `AnyGateFront`, reading `asForgetGateFirst?`

`composeForgetGateContra` (the contravariant gate arm) reads
`GenChain.forgetGateFrontWalk?`, which at the head is `Gen.asForgetGateFirst?`
(`SubtypeTCompose.lean:1749`, `FrontWalk.lean:179`).  So the faithful contravariant
gate predicate is "some element is an `asForgetGateFirst?` gate", NOT
`reverse.AnyGate`.  This is the primitive a future re-base of the cover's
contravariant branch should use. -/

/-- ⭐ **The corrected contravariant gate predicate** — position-free, reading the
    front-gate view `Gen.asForgetGateFirst?` (the mirror of `AnyGate`'s
    `asForgetGate?`). -/
def GenChain.AnyGateFront {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.asForgetGateFirst?.isSome = true
  | _, _, .cons g t => g.asForgetGateFirst?.isSome = true ∨ GenChain.AnyGateFront t

/-- A contravariant `Subtype-SharedBorrow-Dead-Right` front gate. -/
def contraGateVt (Z : Value) :
    SubtypeVT E Δ Γ .contravariant (.shrBorrow none Z) (.shrBorrow none Z) :=
  SubtypeVT.contravariant
    (SubtypeT.shrBorrowDeadRight (v₀ := .shrBorrow none Z)
      (v₁ := .shrBorrow none Z) rfl LftDead.empty (ForgettableT.shrBorrow rfl)
      (Compat.refl rfl))

/-- ⭐⭐ **`AnyGateFront` IS NON-VACUOUS at contravariant** — unlike
    `reverse.AnyGate`.  A single contravariant front gate is captured. -/
theorem anyGateFront_contraGate (Z : Value) :
    (GenChain.single (Gen.base (contraGateVt (Δ := Δ) (Γ := Γ) Z))).AnyGateFront := by
  rfl

/-- ⭐ …and the SAME chain is NOT in `GateBlockCov` (the vacuity of §1 made
    concrete): the corrected predicate strictly sees more at contravariant. -/
theorem contraGate_not_gateBlockCov (Z : Value) :
    ¬ (GenChain.single (Gen.base (contraGateVt (Δ := Δ) (Γ := Γ) Z))).GateBlockCov :=
  GenChain.not_gateBlockCov_of_contravariant _

end BorrowCheck.BC

/-! ## §3 — GENERATED AUDIT — scope BY FILE PATH; wrapping control. -/

section Audit
#print axioms BorrowCheck.BC.GenChain.not_anyGate_reverseAux
#print axioms BorrowCheck.BC.GenChain.not_anyGate_of_reverse
#print axioms BorrowCheck.BC.GenChain.not_gateBlockCov_of_contravariant
#print axioms BorrowCheck.BC.GenChain.AnyGateFront
#print axioms BorrowCheck.BC.contraGateVt
#print axioms BorrowCheck.BC.anyGateFront_contraGate
#print axioms BorrowCheck.BC.contraGate_not_gateBlockCov
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
