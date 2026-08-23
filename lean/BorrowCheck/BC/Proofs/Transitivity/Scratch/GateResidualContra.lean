/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.GateResidualContra —
  **The general `GateResidual … .contravariant`, mutLoanRight case PROVED.**

  `GateResidual` at contravariant splits three ways on the gate at `t`'s head
  (which `t.gatedAtClaimedEnd = t.headIsGated` names), cleanly separated by
  whether the SCAN fires on the tail (`asMutLoanRightFirstScan? t`):

  * **mutLoanRight** (`scan? t = some`) — ✅ PROVED here (`gateResidual_mutLoanRight`):
    the tail leads to a `mutLoanRight` gate, so `m` is a `mutLoan`, the comparison
    head `g` inverts to `asMutLoanB?`, and `cons g t` fires the scan-aware marker.
    This is the case the whole scan machinery was built for — it covers R11
    (`EleventhViewsDecline`) and the §402 witness (`ContraScanGate`).
  * **dead-borrow forget gate** (`scan? t = none`, head a `mut/shrBorrowDeadRight`)
    — the (comparison, gate) pair contracts via the borrow-mirror
    `SubtypeT.pairContract?`, so `asLoanCancel?` fires; **needs `hwa`** (the WF the
    `dite` guard requires — verified in `ContraScanForget`).  ⏳ remaining.
  * **`Bot` forget gate** — cannot arise: no non-`refl` comparison has right-end
    `.bot`.  ⏳ remaining (vacuous, but needs the forget-gate rule inversion to
    reach the contradiction).

  The two remaining sub-cases need forget-gate rule inversion (case `t`'s head
  down to its `SubtypeT` rule) plus, for borrow, casing `g` to its `mutBorrow`
  rule and threading `a.WellFormed` into `pairContract?`'s `dite`.  See report.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleWalk

namespace BorrowCheck.BC
namespace GateResidualContra

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- **Endpoint inversion (mutLoan).**  A contravariant comparison whose RIGHT end
    is a `mutLoan` must be a `mutLoan` comparison. -/
theorem asMutLoanB_of_isCmp_mid {a m : Value}
    (g : Gen D Δ Γ .contravariant a m) (hnr : g.isRefl? = none)
    (hc : Gen.IsCmp g hnr) {α : Option Lifetime} {τ : Value} (hm : m = .mutLoan α τ) :
    g.asMutLoanB?.isSome = true := by
  subst hm
  unfold Gen.IsCmp at hc
  rcases hc with h | h | h | h | h | h | h
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd w.2.2.2.1.down (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd w.2.2.2.1.down (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    rcases w.hb with hb | ⟨n, υs, hb⟩ <;> exact absurd hb (by simp)
  · exact h
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd w.2.2.2.2.2.1.down (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd w.2.2.2.2.2.2.2.1.down (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd w.2.2.2.2.2.1.down (by simp)


/-- **The scan fires on `cons g t`** when the head is a mutLoan comparison and
    the scan already fires on the tail. -/
theorem scanFires_cons {a m b : Value}
    (g : Gen D Δ Γ .contravariant a m) (t : GenChain D Δ Γ .contravariant m b)
    (hgb : g.asMutLoanB?.isSome = true)
    (hst : (GenChain.asMutLoanRightFirstScan? t).isSome = true) :
    (GenChain.asMutLoanRightFirstScan? (GenChain.cons g t)).isSome = true := by
  cases hgf : g.asMutLoanRightFirst? with
  | some w =>
      simp only [GenChain.asMutLoanRightFirstScan?, hgf, Option.isSome_some]
  | none =>
      obtain ⟨wg, hwg⟩ := Option.isSome_iff_exists.mp hgb
      obtain ⟨wt, hwt⟩ := Option.isSome_iff_exists.mp hst
      simp only [GenChain.asMutLoanRightFirstScan?, hgf, hwg, hwt,
        Gen.mutLoanRightFirstShift?, Option.isSome_some]


/-- ✅ **The mutLoanRight case.**  When the scan already fires on the tail (its
    head, or something past its head, is a `mutLoanRight` gate), a comparison
    head is absorbed and `cons g t` fires `ViewFires` via the scan-aware marker. -/
theorem gateResidual_mutLoanRight {a m b : Value} (hD : D.WellFormed) (ctor : Nat)
    (g : Gen D Δ Γ .contravariant a m) (t : GenChain D Δ Γ .contravariant m b)
    (hnr : (GenChain.cons g t).NoRefl) (hc : Gen.IsCmp g hnr.1)
    (wt : _) (hwt : GenChain.asMutLoanRightFirstScan? t = some wt) :
    (GenChain.cons g t).ViewFires hnr hD ctor := by
  have hgb : g.asMutLoanB?.isSome = true :=
    asMutLoanB_of_isCmp_mid g hnr.1 hc wt.2.2.2.1.down
  have hst : (GenChain.asMutLoanRightFirstScan? t).isSome = true := by rw [hwt]; rfl
  have hscan : (GenChain.asMutLoanRightFirstScan? (GenChain.cons g t)).isSome = true :=
    scanFires_cons g t hgb hst
  unfold GenChain.ViewFires
  refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| ?_
  show (GenChain.cons g t).gatedAtClaimedEnd
  unfold GenChain.gatedAtClaimedEnd
  exact Or.inr hscan

end GateResidualContra
end BorrowCheck.BC

#print axioms BorrowCheck.BC.GateResidualContra.asMutLoanB_of_isCmp_mid
#print axioms BorrowCheck.BC.GateResidualContra.scanFires_cons
#print axioms BorrowCheck.BC.GateResidualContra.gateResidual_mutLoanRight
