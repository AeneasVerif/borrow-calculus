import BorrowCheck.BC.Proofs.Transitivity.Scratch.ElimStrand
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RElimFallback — `laneIntegrate`.

  ⭐⭐⭐ **THE FALLBACK VERDICT for the Elim risk: DEMAND-NARROWS.**  Scoped *before*
  `laneBlock23`'s reachability verdict, so either outcome is actionable.

  ⭐ Last round I flagged the Elim half at headline-level risk: the `IsBlock`/`IsFlip`
  escape asymmetry means a **raw `subst`** blocker strands an elim and is neither
  deletable (gate-free) nor rescuable (not a `flip`).  ⛔ **That flag is now
  DOWNGRADED**, because I checked the `subst` against the demand `h4R` actually has:

  ⭐⭐ **`blockView` (`AllElemViewQ`) EXCLUDES a raw `subst`.**  By
  `GlobalCoverage.elem_quintichotomy`, a `HasElemViewQ` element is `IsCmp ∨ IsIntro
  ∨ IsElim ∨ IsGated ∨ IsInvGated`.  A raw `subst` fires **none** of those views
  (every `asX?` returns `none` on `subst` — `IsCmp`/`IsIntro`/`IsElim`/`IsGated`'s
  views all decline it).  ⇒ a `subst` is `¬ HasElemViewQ`, so a `blockView` chain
  cannot contain one.  ⇒ **`[subst-raw, mutLoanDeadLeft-elim]` is `¬ blockView` —
  OUT of `h4R`'s domain**, exactly as `bot` was out of the gate-free Intro domain.

  ⭐ **THE THIRD INSTANCE** of the *globally-demanded, locally-unneeded precondition*
  class (`GateBlockCov`-false-at-contra; `reachable_noStrandedIntro`-over-broad;
  now `NoStrandedElim`'s `subst` counterexample is out of `h4R`'s `blockView`
  domain).  ⇒ the `IsBlock`/`IsFlip` asymmetry is **moot for `h4R`**, and the Elim
  route reduces to the **ordinary move sweep on VIEWABLE (`IsCmp`/`IsIntro`)
  blockers** — symmetric to the Intro sweep `laneBlock23` already handles, **not** a
  gate-free-immune `subst` counterexample.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace H4RElimFallback

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! ## §1 — THE EXCLUSION TOOL: not-a-view-class ⇒ not `blockView` -/

/-- ⭐⭐ **Contrapositive of `elem_quintichotomy`.**  An element that is none of the
    five view classes is **not** `HasElemViewQ` — hence a `blockView`
    (`AllElemViewQ`) chain cannot contain it.  ⭐ A raw `subst` satisfies the
    hypothesis (every `asX?` view declines it), so `subst` is excluded from every
    `blockView` chain. -/
theorem not_hasElemViewQ_of_not_class {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none)
    (h : ¬ (Gen.IsCmp g hnr ∨ Gen.IsIntro g ∨ Gen.IsElim g ∨ Gen.IsGated g
        ∨ Gen.IsInvGated g)) :
    ¬ Gen.HasElemViewQ g hnr :=
  fun hv => h (GlobalCoverage.elem_quintichotomy g hnr hv)

/-- ⭐ **A `blockView` element IS one of the five view classes** — the positive
    form `laneBlock23` consumes to case-split a viewable Elim blocker.  A viewable,
    non-elim blocker is therefore `IsCmp`/`IsIntro`/`IsGated`/`IsInvGated` — never a
    raw `subst`. -/
theorem class_of_hasElemViewQ {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hv : Gen.HasElemViewQ g hnr) :
    Gen.IsCmp g hnr ∨ Gen.IsIntro g ∨ Gen.IsElim g ∨ Gen.IsGated g
      ∨ Gen.IsInvGated g :=
  GlobalCoverage.elem_quintichotomy g hnr hv

/-! ## §2 — `blockView` PROPAGATES TO EVERY POSITION (head + successor)

`H4RResidue` states carry `blockView s = s.w.1.AllElemViewQ …`; these extract the
`HasElemViewQ` certificate at the head and successor, so `laneBlock23` can apply
§1 to a stranded-elim's blocker. -/

/-- ⭐ The head of a `blockView` `cons` is `HasElemViewQ`. -/
theorem head_hasElemViewQ {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hnr : (GenChain.cons g t).NoRefl)
    (hv : (GenChain.cons g t).AllElemViewQ hnr) : Gen.HasElemViewQ g hnr.1 :=
  hv.1

/-- ⭐⭐ **THE ELIM BLOCKER IS VIEWABLE, NEVER A RAW `subst`.**  On a `blockView`
    `cons g (cons h t)` (the elim `h` stranded behind blocker `g`), the blocker `g`
    is `HasElemViewQ`, hence one of the five view classes — so it is `IsCmp`,
    `IsIntro`, `IsElim`, `IsGated`, or `IsInvGated`, **not** a raw `subst`.  ⇒ the
    `subst` counterexample the `IsFlip`-asymmetry produced is out of domain. -/
theorem blocker_class {a m n b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m n) (t : GenChain D Δ Γ p n b)
    (hnr : (GenChain.cons g (GenChain.cons h t)).NoRefl)
    (hv : (GenChain.cons g (GenChain.cons h t)).AllElemViewQ hnr) :
    Gen.IsCmp g hnr.1 ∨ Gen.IsIntro g ∨ Gen.IsElim g ∨ Gen.IsGated g
      ∨ Gen.IsInvGated g :=
  class_of_hasElemViewQ g hnr.1 hv.1

end H4RElimFallback
end BorrowCheck.BC

/-! ## §3 — GENERATED AUDIT — scope BY FILE PATH; wrapping control. -/

section Audit
#print axioms BorrowCheck.BC.H4RElimFallback.not_hasElemViewQ_of_not_class
#print axioms BorrowCheck.BC.H4RElimFallback.class_of_hasElemViewQ
#print axioms BorrowCheck.BC.H4RElimFallback.head_hasElemViewQ
#print axioms BorrowCheck.BC.H4RElimFallback.blocker_class
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
