/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantRemeasure —
  ⭐ **laneQuant's WORKING module (UNREGISTERED — do not add to `Scratch.lean`).**

  ⭐⭐ **RE-MEASUREMENT AT `…QuantN` STRENGTH.**

  `ReachAllElemView.reachable_allElemView` and
  `ReachStranded.reachable_noStranded{Intro,Elim}` are 22-case measurement
  scaffolds over `GenChain.Reachable`, **all `sorry`'d by design**, and all
  stated assuming **`Reachable` only**.  ⛔ That is the wrong strength: `hev`,
  `hsi`, `hse` are asked of `w.1`, which additionally carries `Normal`, `NoRefl`
  and `FlipFree` (`SubtypeTReachable.lean`, `abbrev Normalised`).

  ⭐ **The hypothesis under test (`hev` side):** `Normal ∧ NoRefl` may be enough
  **elementwise**, with **no reachability at all** — in which case the 22-case
  induction does not merely shrink, it **disappears**.

  Why it is plausible, read at source and not assumed:

  * `Gen.handOut?` (`Step/Normalise.lean`, `def Gen.handOut?`) fires exactly on a
    `subst` whose declared type is `.var`, `.lit` or `.bot` (plus `flip`/`both`
    recursion); everything else hits its final `| _ => none`.
  * `Gen.HasElemView`'s fifteen views read a `subst` at `.box`, `.tuple`,
    `.mutLoan`, `.shrLoan`, `.mutBorrow`, `.shrBorrow`, …

  ⇒ `handOut?` and the view layer look like they **partition** the eleven
  `Value.HeadTag`s.  This file measures whether they actually do.

  ⛔ **Every `sorry` below is a MEASUREMENT — one surviving obligation — not work
  in progress.**  ⚠ And per the decay law in its sharpest form: **no negative
  result from the `Reachable`-only scaffolds is inherited here.**  Each case is
  re-derived at the new strength.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ViewFiresBridge
import BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantRemeasureBothShapes

namespace BorrowCheck.BC
namespace QuantRemeasure

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §1 — the instrument, at the RIGHT strength -/

/-- Discharges the cases `Gen.handOut?` itself kills: if the element hands out,
    `Normal` excludes it, so the goal is vacuous. -/
theorem elim_handOut {p : Variance} {a b : Value} {g : Gen D Δ Γ p a b}
    (hno : g.handOut? = none) (h : g.handOut?.isSome = true) : False := by
  rw [hno] at h; exact Bool.noConfusion h

/-- `Gen.IsInvGated` is unsatisfiable at `covariant` (the widening is inert). -/
theorem not_isInvGated_covariant {a b : Value} (g : Gen D Δ Γ .covariant a b) :
    ¬ Gen.IsInvGated g := by
  rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact absurd hp (by simp)

/-- ⭐ **THE RE-MEASUREMENT.**  Is every element of a `Normal`, `NoRefl` chain
    readable — with no reachability hypothesis at all? -/
theorem normal_noRefl_hasElemViewQ : {p : Variance} → {a b : Value} →
    (g : Gen D Δ Γ p a b) → (hno : g.handOut? = none) → (hnr : g.isRefl? = none) →
    Gen.HasElemViewQ g hnr := by
  intro p a b g
  induction g with
  | base h =>
      intro hno hnr
      -- ⚠ MEASUREMENT 1 (`base`): covariant/contravariant DISCHARGED (laneWire) via
      -- `Coverage.viewFires15_base_{co,contra}variant` bridged to `HasElemViewQ` by
      -- `ViewFiresBridge.hasElemViewQ_of_viewFires15`.  `invariant` is the TWIN of `both`
      -- (both split by `InvSplit.halvesS`); box/tuple delegate to the first half but the
      -- loan/borrow/adt/gate constructors need the shared halvesS DISPATCHER.  One hole below.
      cases h with
      | covariant h₀ =>
          exact ViewFiresBridge.hasElemViewQ_of_viewFires15 _ hnr
            (Coverage.viewFires15_base_covariant h₀ hnr)
      | contravariant h₀ =>
          exact ViewFiresBridge.hasElemViewQ_of_viewFires15 _ hnr
            (Coverage.viewFires15_base_contravariant h₀ hnr)
      | invariant h₀ h₁ =>
          sorry
  | subst T_d σ =>
      intro hno hnr
      cases σ <;>
        first
        | (exact (elim_handOut hno rfl).elim)
        | (exact Or.inl (Or.inl rfl))
        | (exact Or.inl (Or.inr (Or.inl rfl)))
        | (exact Or.inl (Or.inr (Or.inr (Or.inl rfl))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
        -- ⚠⚠ MEASUREMENT 5 — **exactly ONE of the eleven `Value` head tags reaches
        -- this fallback: `.mutBorrow`.**  Verified by deleting the fallback and
        -- reading the error list: the other ten close — three vacuously via
        -- `handOut?` (`.lit`, `.var`, `.bot`) and seven by a single `rfl`
        -- injection (`.tuple`, `.box`, `.mutLoan`, `.shrLoan`, `.shrBorrow`,
        -- `.adt`, `.cons`).
        | sorry
  | declSub T_d σ_c σ_p =>
      intro hno hnr
      -- ⚠ MEASUREMENT 2 (`declSub`): `handOut?` does not fire on `declSub`, and
      -- `NoRefl` only rules out `σ_c = σ_p`.  ⭐ PARTIALLY DECIDED at source:
      -- `asBox?`, `asTuple?` and `asAdtHeader?` DO carry real `.declSub` arms, so
      -- box/tuple/adt-shaped declared types are read; `asMutLoanBlk?`,
      -- `asShrLoanBlk?`, `asMutBorrow?` and `asShrBorrowBlk?` all answer
      -- `| declSub _ … => exact none`.  ⇒ the residue is a `declSub` at a
      -- LOAN/BORROW-shaped declared type — the same four-family asymmetry as
      -- MEASUREMENT 5, one level up.
      sorry
  | flip g ih =>
      intro hno hnr
      -- ⚠ MEASUREMENT 3 (`flip`): recursive; needs the views' `flip` arms.
      sorry
  | both g g' ih ih' =>
      intro hno hnr
      -- ⚠ MEASUREMENT 4 (`both`): recursive.  From `handOut? (both g g') = none`
      -- both halves hand out nothing (`handOut?_of_both_eq_none`); the halves are
      -- covariant, so `ih`/`ih'` give `HasElemView` (the `Q` widening is inert off
      -- invariant, `not_isInvGated_covariant`).  The FIRST half's 15-way view is
      -- collapsed by head dispatch:
      --   * box/tuple/mutLoan/shrLoan CONGRUENCE  → CLOSED (head ∉ gate set, so
      --     `g'`'s view collapses to the matched shape and the combiner serves);
      --   * disjuncts 14/15 (the two contravariant-only front readers) → CLOSED
      --     vacuously, `none` on the covariant first half;
      --   * adt congruence, mutBorrow/shrBorrow congruence, the five positional
      --     loan readings and the forget-gate reading → the single residual
      --     `sorry` below.  ⛔ These are OPEN: `forgetGate`'s second endpoint
      --     ranges over `{bot, mutBorrow, shrBorrow}`, so a `both(mutBorrow-cong,
      --     mutBorrowDeadRight-gate)` cross survives the head test and needs an
      --     impossibility (forbidden by the circularity doctrine) or an
      --     `IsInvGated` pairing that does not hold.  See the report.
      obtain ⟨hno0, hno1⟩ := Gen.handOut?_of_both_eq_none hno
      have hnr0 : g.isRefl? = none := Gen.isRefl?_of_both_eq_none hnr
      have hnr1 : g'.isRefl? = none := Gen.isRefl?_of_both_eq_none_right hnr
      have hv0 : g.HasElemView hnr0 :=
        (ih hno0 hnr0).resolve_right (not_isInvGated_covariant g)
      have hv1 : g'.HasElemView hnr1 :=
        (ih' hno1 hnr1).resolve_right (not_isInvGated_covariant g')
      simp only [Gen.HasElemView] at hv0
      rcases hv0 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
        first
        | exact Block1Dispatch.both_box_dispatch g g' hnr
            (Block1Dispatch.asBoxF?_isSome_of_asBoxB?_cov g hnr0 h) hv1
        | exact Block1Dispatch.both_tuple_dispatch g g' hnr
            (Block1Dispatch.asTupleF?_isSome_of_asTupleB?_cov g hnr0 h) hv1
        | exact QuantRemeasureBothShapes.both_mutLoan_dispatch g g' hnr h hv1
        | exact QuantRemeasureBothShapes.both_shrLoan_dispatch g g' hnr h hv1
        | (rw [QuantRemeasureBothShapes.asForgetGateFirst?_none_of_ne_contravariant g
              (by simp)] at h; exact absurd h (by simp))
        | (rw [QuantRemeasureBothShapes.asMutLoanRightFirst?_none_of_ne_contravariant g
              (by simp)] at h; exact absurd h (by simp))
        | sorry

end QuantRemeasure
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.QuantRemeasure.elim_handOut
#print axioms BorrowCheck.BC.QuantRemeasure.not_isInvGated_covariant
#print axioms BorrowCheck.BC.QuantRemeasure.normal_noRefl_hasElemViewQ
end Audit
