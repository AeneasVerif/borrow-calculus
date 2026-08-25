/-
  Scratch.OneSidedGateInv — laneQuant.

  ⭐⭐ **The recognition VIEW for the one-sided-gate invariant element** — block 1's
  missing third disjunct, Scratch-side (no core edit), bankable ahead of the arm.

  `ViewedOfNoBlock` is KNOWN-FALSE (ADDENDUM 10): the reachable element
  `base(invariant (mutBorrowDeadRight)(mutBorrow-congruence))` is `¬ HasElemViewQ`,
  `NoBlock`, and passes every certificate.  The design (ADDENDUM 11–13) is a new
  composition-side arm serving it — an instance of the arm-17/18 invariant-gate
  template with a `mutBorrow` structural half.

  This module supplies the **recognition** half of that arm playbook, exactly as
  `Block1FlipView.isBlkFlip` did for laneH1's §A: it recognises a `.base`/`.both`
  invariant element whose split has a forget-gate on ONE covariant half and a
  (viewable) `mutBorrow` congruence on the other — the shape arm 17 declines on
  (it needs a gate on BOTH halves) and no shipped view reads.

  ⚠⚠ **SCOPE FINDING recorded here (ADDENDUM 14): the "free single-element" arm is
  VACUOUS.**  `GenChain.dropRefls` returns `.inl` on a `.single g`
  (`Step/Normalise.lean:672`), so a single-element chain collapses under
  `normaliseFull`/`normaliseFullFlip` to `.inl` and is served by `composeFuel`'s
  `g.denote` branch BEFORE the arm cascade — hence is **never** an `AdmittedState`
  (which requires `hw : … = .inr w`).  Verified by `rfl` on the witness
  (`single_mixed_normaliseFull_inl`).  ⇒ every admitted-state instance of this
  residue is a MULTI-element `.inr` chain whose congruence half is multi-element and
  requires recursion; the arm is therefore a RECURSIVE arm-18-family instance
  (needing a new core `Reachable.covHalfMutBorrow`-style constructor), NOT the free
  arm-17-corner.  The recognition view below is still purely Scratch-side.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MixedBorrowReach
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

namespace BorrowCheck.BC
namespace OneSidedGateInv

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-- ⭐ **The one-sided invariant gate/congruence recognition.**  The invariant split
    has a forget-gate on ONE covariant half and a viewable `mutBorrow` congruence on
    the OTHER.  Mirrors `Gen.IsInvGated`'s split-first shape (`GlobalCoverage.lean:1228`),
    but with exactly one gate rather than two. -/
def _root_.BorrowCheck.BC.Gen.IsOneSidedBorrowGateInv {a b : Value}
    (g : Gen D Δ Γ p a b) : Prop :=
  ∃ hp : p = .invariant,
    ((InvSplit.Gen.halvesS g hp).1.asForgetGate?.isSome = true ∧
      (InvSplit.Gen.halvesS g hp).2.asMutBorrowB?.isSome = true) ∨
    ((InvSplit.Gen.halvesS g hp).2.asForgetGate?.isSome = true ∧
      (InvSplit.Gen.halvesS g hp).1.asMutBorrowB?.isSome = true)

/-- ✅ **The recognition fires on the KNOWN-FALSE witness.**  half-1 (the
    `mutBorrowDeadRight`) reads as a forget-gate; half-2 (the `mutBorrow`
    congruence) reads as a viewable `mutBorrow` — the `Or.inl` disjunct. -/
theorem isOneSidedBorrowGateInv_mixed (P : Value) :
    Gen.IsOneSidedBorrowGateInv (Gen.base (MixedBorrowReach.mixedVT (Δ := Δ) (Γ := Γ) P)) :=
  ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- ⭐ **…and the recognised element is exactly the `¬ HasElemViewQ` one** — so this
    view captures a residue no shipped view captures.  (`MixedBorrowReach`.) -/
theorem isOneSidedBorrowGateInv_not_hasElemViewQ (P : Value)
    (hnr : (Gen.base (MixedBorrowReach.mixedVT (Δ := Δ) (Γ := Γ) P)).isRefl? = none) :
    Gen.IsOneSidedBorrowGateInv (Gen.base (MixedBorrowReach.mixedVT (Δ := Δ) (Γ := Γ) P)) ∧
      ¬ Gen.HasElemViewQ (Gen.base (MixedBorrowReach.mixedVT (Δ := Δ) (Γ := Γ) P)) hnr :=
  ⟨isOneSidedBorrowGateInv_mixed P, MixedBorrowReach.mixed_head_not_hasElemViewQ P hnr⟩

/-- ⚠⚠ **SCOPE FINDING (ADDENDUM 14): a single-element chain of the residue element
    normalises to `.inl`** (`dropRefls .single => .inl`, `Step/Normalise.lean:672`) —
    so `composeFuel` serves it via `g.denote` before the cascade, and it is NEVER an
    `AdmittedState`.  The free single-element arm is therefore vacuous; the arm's real
    obligation is the multi-element `.inr` case, which is recursive. -/
theorem single_mixed_normaliseFull_inl (P : Value) (m : Nat)
    (hn : (GenChain.single (Gen.base (MixedBorrowReach.mixedVT (Δ := Δ) (Γ := Γ) P))).decl < m + 1) :
    ∃ w, GenChain.normaliseFull (m + 1)
        (GenChain.single (Gen.base (MixedBorrowReach.mixedVT (Δ := Δ) (Γ := Γ) P))) hn
      = PSum.inl w :=
  ⟨_, rfl⟩

end OneSidedGateInv
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.OneSidedGateInv.isOneSidedBorrowGateInv_mixed
#print axioms BorrowCheck.BC.OneSidedGateInv.isOneSidedBorrowGateInv_not_hasElemViewQ
#print axioms BorrowCheck.BC.OneSidedGateInv.single_mixed_normaliseFull_inl
end Audit
