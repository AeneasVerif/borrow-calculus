/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ContraScanGate —
  **A PROVED NEGATIVE: `GateResidual` at `contravariant` is FALSE as `ViewFires`
  currently stands, and exactly WHY.**

  Task `contrascan-measure`, follow-up: take Residual B (`GateResidual`) at
  `p = .contravariant`.  The supervisor's hypothesis was that the scanning reader
  `GenChain.asMutLoanRightFirstScan?` unlocks it.  Investigated at source:

  * `hole12`'s fifteenth-disjunct case (`HoleCompare.lean:534`) shows the marker
    lift `gatedAtClaimedEnd_cons` is used only at `p ≠ .contravariant`; at
    `contravariant` it delegates to `Hgated` PRECISELY because the marker reads
    the FRONT, which a prepended comparison now occupies.
  * `GenChain.ViewFires` (`GlobalCoverage.lean:772`) has fifteen disjuncts.  Its
    thirteenth is the SHIPPED `asMutLoanRight?`, which reads `asMutLoanRightLast?`
    — the **covariant** back gate — and DECLINES on a contravariant front gate.
    Its fifteenth is the marker `gatedAtClaimedEnd`, which at `contravariant` is
    `headIsGated` and reads the chain's FIRST element.
  * The scanning reader `asMutLoanRightFirstScan?` FIRES here (it finds the gate
    at depth 2), but it is **not** one of the fifteen `ViewFires` disjuncts.

  The witness below is exactly the shape `hole12` hands to `Hgated`: a mutLoan
  comparison in front of a contravariant mutLoanRight gate.  Every one of the
  fifteen `ViewFires` disjuncts is refuted on it, while the residual's hypothesis
  `t.gatedAtClaimedEnd` holds — so `GateResidual … .contravariant …` is FALSE.

  ⚠ This is a **proved gap**, per the standing rule "a proved gap is a result".
  The fix is a `ViewFires`/marker change (wire the scanning reader in), NOT a
  proof — see the report.

  ⚠ Note: this file imports `GlobalCoverage` (not `Assembly`); in this clone
  `Assembly.lean` does not build because the clone is behind live on the D21
  change to `gatedAtClaimedEnd`'s **invariant** arm (`headIsGated ∧ lastIsGated`).
  That change does not touch the `contravariant` arm this file reasons about.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ContraScan
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

namespace BorrowCheck.BC
namespace ContraScanGate

open ContraScan

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
variable {b σ₁ σ₂ : Value} {α₁ α₂ : Option Lifetime}
    (hle : LftLe Γ α₂ α₁) (hin : SubtypeT D Δ Γ σ₂ σ₁)
    (hsub : SubtypeT D Δ (Γ.kill α₂) b σ₂) (hfrg : ForgettableT D Δ Γ true b)

/-! ## §1 — the shipped 13th disjunct declines; the scan view fires -/

/-- The SHIPPED `asMutLoanRight?` (ViewFires' 13th disjunct) DECLINES on the
    witness: it reads `asMutLoanRightLast?`, the covariant back gate. -/
theorem shipped_asMutLoanRight_declines :
    (witness hle hin hsub hfrg).asMutLoanRight?.isSome = false := rfl

/-- The SCANNING reader FIRES on the witness — it finds the gate at depth 2.
    (Same fact as `ContraScan.fire_decline_pair`; restated on the chain here.
    The view now lives in `MutLoanRight.lean`, promoted for the marker.) -/
theorem scan_fires :
    (GenChain.asMutLoanRightFirstScan?
      (witness hle hin hsub hfrg)).isSome = true := rfl

/-! ## §2 — every other view disjunct declines by `rfl`

⭐⭐ **Two of the rows below are NOT `rfl` any more (`laneUses`, channel-4 hardening).**
`witness` is `.cons (cmpElem …) (.single (gateElem …))` — the one chain shape whose
`asMutLoanSame?` / `asShrLoanRight?` fall through to `GenChain.endReadArm?` /
`GenChain.shrEndReadArm?`.  ⛔ Until the laneLoan §L1 landing those arms answered `none`
outright at `contravariant`, so `d_asMutLoanSame` / `d_asShrLoanRight` depended on the *last*
element alone.  §L1 gave them real contravariant cases, and those two `rfl`s silently acquired a
dependence on the **front** element — with no lemma named anywhere, hence invisible to every
name-directed search.  ⭐ Both halves are now pinned at element level and cited by name. -/

/-- `cmpElem` is a `Subtype-MutableLoan` comparison, not a `-Same` introduction. -/
theorem cmpElem_asMutLoanSameLast :
    (cmpElem (Γ := Γ) hle hin).asMutLoanSameLast? = none := rfl

/-- `gateElem` is the `Subtype-MutableLoan-Right` gate, not a `-Same` introduction. -/
theorem gateElem_asMutLoanSameLast :
    (gateElem (Γ := Γ) hsub hfrg).asMutLoanSameLast? = none := rfl

/-- Shared mirror of `cmpElem_asMutLoanSameLast`. -/
theorem cmpElem_asShrLoanRightLast :
    (cmpElem (Γ := Γ) hle hin).asShrLoanRightLast? = none := rfl

/-- Shared mirror of `gateElem_asMutLoanSameLast`. -/
theorem gateElem_asShrLoanRightLast :
    (gateElem (Γ := Γ) hsub hfrg).asShrLoanRightLast? = none := rfl

/-- ⭐ The ninth guard declines, **with both halves of the reason named**. -/
theorem witness_asMutLoanSame_eq_none :
    (witness hle hin hsub hfrg).asMutLoanSame? = none :=
  GenChain.asMutLoanSame?_cons_single_eq_none _ _
    (gateElem_asMutLoanSameLast (Γ := Γ) hsub hfrg)
    (GenChain.endReadArm?_eq_none_of_head _ _ (cmpElem_asMutLoanSameLast (Γ := Γ) hle hin))

/-- ⭐ The tenth guard declines, **with both halves of the reason named**. -/
theorem witness_asShrLoanRight_eq_none :
    (witness hle hin hsub hfrg).asShrLoanRight? = none :=
  GenChain.asShrLoanRight?_cons_single_eq_none _ _
    (gateElem_asShrLoanRightLast (Γ := Γ) hsub hfrg)
    (GenChain.shrEndReadArm?_eq_none_of_head _ _ (cmpElem_asShrLoanRightLast (Γ := Γ) hle hin))

variable (hnr : (witness hle hin hsub hfrg).NoRefl) (hD : D.WellFormed) (ctor : Nat)

theorem d_asMutLoan     : (witness hle hin hsub hfrg).asMutLoan?.isSome = false := rfl
theorem d_asShrLoan     : (witness hle hin hsub hfrg).asShrLoan?.isSome = false := rfl
theorem d_asMutBorrow   : (witness hle hin hsub hfrg).asMutBorrow?.isSome = false := rfl
theorem d_asShrBorrow   : (witness hle hin hsub hfrg).asShrBorrow?.isSome = false := rfl
theorem d_asMutLoanSame : (witness hle hin hsub hfrg).asMutLoanSame?.isSome = false := by
  rw [witness_asMutLoanSame_eq_none]; rfl
theorem d_asShrLoanRight: (witness hle hin hsub hfrg).asShrLoanRight?.isSome = false := by
  rw [witness_asShrLoanRight_eq_none]; rfl
theorem d_asMutLoanDL   : (witness hle hin hsub hfrg).asMutLoanDeadLeft?.isSome = false := rfl
theorem d_asShrLoanDL   : (witness hle hin hsub hfrg).asShrLoanDeadLeft?.isSome = false := rfl
theorem d_asAdtHeader   : (witness hle hin hsub hfrg).asAdtHeader?.isSome = false := rfl
theorem d_asBox   : ((witness hle hin hsub hfrg).asBox? hnr).isSome = false := rfl
theorem d_asTuple : ((witness hle hin hsub hfrg).asTuple? hnr).isSome = false := rfl
theorem d_asField : ((witness hle hin hsub hfrg).asAdtField? hD ctor).isSome = false := rfl

/-! ## §3 — `asLoanCancel?` declines too (the one non-`rfl` disjunct)

`asLoanCancel?` on `cons g (single h)` tries `g.pairStep? h` (no `dite`, `none`
by `rfl` here) then `g.pairContract? h`, a `dite` on
`Classical.propDecidable (D.WellFormed ∧ …)` — opaque to `rfl`.  But BOTH `dite`
branches are `none`: the gate rule is `mutLoanRight`, and `SubtypeT.pairContract?`
(`Step/Loans.lean:3004`) fires only for `shrBorrowDeadRight` / `mutBorrowDeadRight`
heads.  So `asLoanCancel?` declines regardless of well-formedness. -/

/-- The (comparison, gate) pair does not contract. -/
theorem cmp_gate_pairContract_none :
    (cmpElem hle hin).pairContract? (gateElem hsub hfrg) = none := by
  unfold cmpElem gateElem Gen.pairContract?
  split <;> rfl

/-- Hence the witness declines `asLoanCancel?`. -/
theorem witness_asLoanCancel_none :
    (witness hle hin hsub hfrg).asLoanCancel? = none := by
  show (GenChain.cons (cmpElem hle hin)
    (GenChain.single (gateElem hsub hfrg))).asLoanCancel? = none
  unfold GenChain.asLoanCancel?
  rw [show (cmpElem hle hin).pairStep? (gateElem hsub hfrg) = none from rfl,
      cmp_gate_pairContract_none]

/-! ## §4 — the residual's hypothesis holds; the witness is NoRefl -/

/-- The tail `single gateElem` is gated at its (contravariant) claimed end —
    this is `GateResidual`'s hypothesis, and it is TRUE.  ⚠ D22: the marker is
    now `headIsGated ∨ scanFires`, so this goes via `Or.inl` into `headIsGated`. -/
theorem tail_gated :
    (GenChain.single (gateElem hsub hfrg)).gatedAtClaimedEnd :=
  Or.inl (Or.inr (Or.inr (Or.inr rfl)))

/-- The witness is `NoRefl` unconditionally (mutLoan / mutLoanRight are not
    reflexivity elements). -/
theorem witness_noRefl : (witness hle hin hsub hfrg).NoRefl := ⟨rfl, rfl⟩

/-- ✅✅ **D22 CLOSES THE GAP: `ViewFires` now fires on the witness.**  With the
    scan-aware contravariant marker, `ViewFires`' fifteenth disjunct
    `gatedAtClaimedEnd = headIsGated ∨ (asMutLoanRightFirstScan? c).isSome` holds
    via its right side (`scan_fires`) even though every one of the fourteen view
    disjuncts declines (§1–§3) and `headIsGated` fails (the head is a
    comparison).  This is the exact witness that `gateResidual_contra_false`
    refuted BEFORE the marker change; the change overturns it, as intended. -/
theorem witness_viewFires :
    (witness hle hin hsub hfrg).ViewFires
      (witness_noRefl hle hin hsub hfrg) hD ctor := by
  unfold GenChain.ViewFires
  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr (scan_fires hle hin hsub hfrg)

/-! ## §5 — the verdict -/

include hle hin hsub hfrg in
/-- ✅✅ **`GateResidual` at `contravariant` now HOLDS on the witness (D22).**
    The mutLoan-comparison-in-front-of-a-mutLoanRight-gate shape — the exact
    input `hole12` hands to `Hgated` — is discharged: from `t.gatedAtClaimedEnd`
    the composite `cons g t` fires `ViewFires` via the scan-aware marker
    (`witness_viewFires`).  Before D22 this same instance was a **counterexample**
    (`git`: `gateResidual_contra_false`); the marker change converts it into a
    positive, which is the whole point of the edit. -/
theorem gateResidual_contra_holds_on_witness (hD : D.WellFormed) (ctor : Nat) :
    (Variance.contravariant) ≠ .covariant →
    (GenChain.single (gateElem hsub hfrg)).gatedAtClaimedEnd →
    (GenChain.cons (cmpElem hle hin)
      (GenChain.single (gateElem hsub hfrg))).ViewFires
        (witness_noRefl hle hin hsub hfrg) hD ctor :=
  fun _ _ => witness_viewFires hle hin hsub hfrg hD ctor

/-! ## §6 — axiom audit -/

#print axioms ContraScanGate.shipped_asMutLoanRight_declines
#print axioms ContraScanGate.scan_fires
#print axioms ContraScanGate.witness_asLoanCancel_none
#print axioms ContraScanGate.tail_gated
#print axioms ContraScanGate.witness_noRefl
#print axioms ContraScanGate.witness_viewFires
#print axioms ContraScanGate.gateResidual_contra_holds_on_witness

end ContraScanGate
end BorrowCheck.BC
