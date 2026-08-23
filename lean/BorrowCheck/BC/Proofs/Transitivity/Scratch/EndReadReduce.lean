import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.EndReadReduce —
  **the `Hendread` (`EndReadResidual`) reduction: H7 collapses to ONE view-totality.**

  Lane A's admit-and-serve added a seventh hypothesis to `globalCoverageA`:

      Hendread : EndReadResidual D Δ Γ p hD ctor      -- Scratch/Assembly.lean:426

  with `EndReadResidual … := ∀ {a b} (c) (hnr : c.NoRefl),
        c.endReadFires → c.ViewFires hnr hD ctor` (`GlobalCoverage.lean:873`).

  This module discharges the **two free polarities outright** and reduces the whole
  residual, at ARBITRARY `p`, to a single named covariant view-totality obligation
  `EndReadView` — exactly the shape `HgateAttack`/`ScanWalkTotal` used for `hT`.

  * `.contravariant` / `.invariant` — **VACUOUS**: `endReadFires` forces covariant
    (`endReadFires_forces_cov`), because the intro it requires is
    `Gen.IsMutLoanSameBase`, whose only inhabitant is `.base (.covariant …)` and
    `SubtypeVT.covariant` pins the variance index to `.covariant`
    (`SubtypeT.lean:201`).
  * `.covariant` — routed to `ViewFires`' 9th disjunct `asMutLoanSame?.isSome`
    (`GlobalCoverage.lean:845`), which is exactly what `EndReadView` supplies.

  ⚠ `EndReadView` is currently **FALSE against the shipped `GenChain.asMutLoanSame?`**
  (`Step/Loans.lean:2280`), which reads only the chain's LAST element; on the
  `endReadFires` shape `cons intro (single block)` it returns `none`
  (`BlockAdjacency.introBlockShape_reaches_fallthrough`, `:757`, proves it and that
  every compose arm declines).  Discharging `EndReadView` requires extending the
  view past a trailing block (§392 `Hole8.endRead_of_views`), a cross-lane change;
  see `reports/report-lanefg-hgate.md` §31–§34.  This reduction is independent of
  that: it stands whatever object supplies `EndReadView`.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace EndReadReduce

open BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- `Gen.IsMutLoanSameBase` forces the element's variance to `.covariant`: its only
    inhabitant is `.base (.covariant (.mutLoanSame …))`, and `SubtypeVT.covariant`
    pins the index.  Mirror of `Hole8.asMutLoanSameLast?_isSome_of_isMutLoanSameBase`'s
    case analysis. -/
theorem isMutLoanSameBase_forces_cov {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hg : Gen.IsMutLoanSameBase g) : p = .covariant := by
  cases g with
  | base h => cases h with
    | covariant _ => rfl
    | contravariant _ => exact absurd hg id
    | invariant _ _ => exact absurd hg id
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | flip _ => exact absurd hg id
  | both _ _ => exact absurd hg id

/-- **`endReadFires` forces covariant.**  Whenever the extended end-read certificate
    holds on a chain, the chain is covariant — the `cons intro (single block)`
    tail carries a `Gen.IsMutLoanSameBase` intro, and the recursive `cons` arm
    inherits it. -/
theorem endReadFires_forces_cov {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (h : c.endReadFires) : p = .covariant := by
  induction c with
  | single g => exact absurd h id
  | cons g t ih =>
      cases t with
      | single blk => exact isMutLoanSameBase_forces_cov g h.1
      | cons h2 t2 => exact ih h

/-- `endReadFires` is uninhabited at `.contravariant` — the residual is vacuous there. -/
theorem endReadFires_contra_false {a b : Value}
    (c : GenChain D Δ Γ .contravariant a b) (h : c.endReadFires) : False := by
  simpa using endReadFires_forces_cov c h

/-- `endReadFires` is uninhabited at `.invariant` — the residual is vacuous there. -/
theorem endReadFires_inv_false {a b : Value}
    (c : GenChain D Δ Γ .invariant a b) (h : c.endReadFires) : False := by
  simpa using endReadFires_forces_cov c h

/-- **The single named covariant view-totality obligation** that `EndReadResidual`
    reduces to.  The extended end-read view answers `some` on every chain that
    fires the end-read certificate.  Currently FALSE against the shipped view (needs
    the trailing-block extension); this is `EndReadResidual`'s analogue of `hT`. -/
abbrev EndReadView (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Prop :=
  ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b),
    c.endReadFires → (c.asMutLoanSame?).isSome = true

/-- ⭐⭐ **`Hendread` (H7) reduces to `EndReadView` alone, at arbitrary polarity.**
    The contravariant and invariant instances are discharged vacuously; the
    covariant instance routes `EndReadView` to `ViewFires`' 9th disjunct. -/
theorem endReadResidual_of_view {p : Variance} (hD : D.WellFormed) (ctor : Nat)
    (hev : EndReadView D Δ Γ) :
    EndReadResidual D Δ Γ p hD ctor := by
  intro a b c hnr hef
  have hp := endReadFires_forces_cov c hef
  subst hp
  have h9 : (c.asMutLoanSame?).isSome = true := hev c hef
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))))))

section Audit
#print axioms EndReadReduce.endReadFires_forces_cov
#print axioms EndReadReduce.endReadFires_contra_false
#print axioms EndReadReduce.endReadFires_inv_false
#print axioms EndReadReduce.endReadResidual_of_view
end Audit

end EndReadReduce
end BorrowCheck.BC
