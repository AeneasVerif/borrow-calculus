/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Residue2 —
  ⭐ laneBlock1's THIRD working module (UNREGISTERED — do not add to `Scratch.lean`).

  ⭐⭐ Third pass on block-1 emptiness.  Two headline findings, both `sorry`-free:

  1. ⛔⛔ **The `subst`@`.mutBorrow` "repoint of `Gen.asMutBorrow?`" I recommended
     last pass is IMPOSSIBLE** — `Gen.asMutBorrow?`'s payload requires the promise
     child to satisfy the STRICT `Descends` (`SubtypeTMeasure.lean:1101`, comp₁
     non-increasing), whereas the block's promise child only satisfies `Descends₀`
     (`MeasureFirstComp.lean:19`, comp₁ UNCONSTRAINED).  `Gen.asMutBorrowBlk?`
     uses `Descends₀` for the promise child *deliberately*
     (`MutBorrowBlkChain.lean:55`) — the whole reason a separate reader exists.
     ⛔ And even if it typechecked, it would red the six inline channel-4
     re-derivations `rw [show Gen.asMutBorrow? _ = none from rfl]` in
     `NoDeclSub.lean:644-671`.  ⇒ the SOUND repair is widening the view PREDICATE
     (`Block1Residue.HasElemViewQWide`), not the view function.

  2. ⭐ **`base`@`.invariant` is a GENUINE residue.**  `Gen.base` is polymorphic
     in `p` (`SubtypeTGen.lean:134`), so `base (.invariant h₀ h₁)` is a valid
     invariant element; it is `Normal` (`base_handOut_none` below), `NoRefl`-able,
     `FlipFree` and declSub-free, so it survives every normalisation pass and can
     sit in `s.w.1`.  ⚠ This corrects `QuantHevResidue`'s R4 remark that "`Gen.both`
     is the only constructor that builds an `.invariant` element": that is true of
     the *conclusion-fixed* constructors only; `base`/`subst`/`declSub` are
     `{p}`-polymorphic and are invariant when instantiated at `.invariant`.
     There is no `viewFires15_base_invariant` in the tree, so this case is OPEN.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Residue

namespace BorrowCheck.BC
namespace Block1Residue2

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §E — every `base` element is `Normal` (so `base`@`.invariant` survives
    normalisation and is a real block-1 residue) -/

/-- ⭐ **A `base` element never hands out.**  `Gen.handOut?`'s `base` case is the
    catch-all `| _ => none` (`Step/Normalise.lean:200`), so a single-`base` chain
    is `Normal`, at **every** polarity — in particular `base`@`.invariant`. -/
theorem base_handOut_none {p : Variance} {a b : Value}
    (h : SubtypeVT D Δ Γ p a b) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) h).handOut? = none := rfl

/-- ⭐ …hence a single `base` chain is `Normal`. -/
theorem single_base_normal {p : Variance} {a b : Value}
    (h : SubtypeVT D Δ Γ p a b) :
    (GenChain.single (Gen.base (D := D) (Δ := Δ) (Γ := Γ) h)).Normal :=
  base_handOut_none h

end Block1Residue2
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1Residue2.base_handOut_none
#print axioms BorrowCheck.BC.Block1Residue2.single_base_normal
-- ⭐ wrap-exercising positive control (defect 7).
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
