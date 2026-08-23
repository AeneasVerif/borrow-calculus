import BorrowCheck.BC.Proofs.Transitivity.Scratch.ReachStranded
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ReachStrandedTransport
import BorrowCheck.BC.Proofs.Transitivity.Scratch.RevElimHole

/-!
  Working file (hse lane): machine-checked structural facts about the
  block/non-base-vs-elim adjacency question underlying `reachable_noStrandedElim`.

  ------------------------------------------------------------------
  ⭐ **VERDICT (Rule 34 applied to the reverse+normalise route): `hse` is NOT
  refuted — the route is BLOCKED by polarity, with one precisely-reduced
  residual.**

  The only way `normalise` (`pushFlip`) manufactures a dead-left `base` elim to
  the RIGHT of a surviving non-mover is by rewriting `flip (base h)` to
  `base h.reverseVariance`; a `flip (subst …)` survives (`pushFlip? = none` on
  `subst`).  So a stranded-elim after reverse+normalise needs, in the *reversed
  source*, `base (contravariant Z)` immediately left (in the reversal image) of a
  `subst` block, with `base (covariant Z)` a dead-left elim — i.e. `Z =
  mutLoanDeadLeft` / `shrLoanDeadLeft` (`cov_mutLoanDeadLeft_isElim`), NOT
  `mutLoanSame` (`cov_mutLoanSame_not_isElim`: that reverses to a covariant
  INTRODUCTION, an `hsi` concern, never `hse`).

  ⛔ **Both reversal sites reverse only CONTRAVARIANT chains** — `mutBorrowSplice`/
  `mutBorrowSpliceEnd` reverse the promise half (at `p.reverse` of a covariant
  `ch`, i.e. contravariant), and `mutLoanRightFront` reverses a contravariant
  head-rule's tail.  The §1 intro-block witness is COVARIANT, so it is never a
  reversal source: the obvious `RevElimHole` candidate cannot fire.

  ⇒ **Residual (the elim-side mirror of §1, to NAME not build):** no reachable
  chain places a `mutLoanDeadLeft`/`shrLoanDeadLeft` dead-left elimination
  immediately left of a `subst` block.  §1's own asymmetry — an ADT structural
  block sits to the RIGHT of an INTRODUCTION (the field target is a loan ⇒ the
  premise `mutLoanSame`-INTRODUCES) — is exactly what makes this hold: the
  element left of such a block is an introduction, never a dead-left elimination.
  Plus the base–base `pairStep_isSome_of_cmpElim` calculus (HOLE 10) for genuine
  moving neighbours.
-/

namespace BorrowCheck.BC
namespace ReachStrandedElimWork

open GlobalCoverage ReachStrandedTransport

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! ## Head-only predicates read `append` through the left operand's head -/

theorem headIsElim_append {a b d : Value}
    (A : GenChain D Δ Γ p a b) (B : GenChain D Δ Γ p b d) :
    (A.append B).headIsElim ↔ A.headIsElim := by
  cases A with
  | single g => rfl
  | cons g t => rfl

theorem headMoves_append {x a b d : Value} (g : Gen D Δ Γ p x a)
    (A : GenChain D Δ Γ p a b) (B : GenChain D Δ Γ p b d) :
    GenChain.headMoves g (A.append B) ↔ GenChain.headMoves g A := by
  cases A with
  | single h => rfl
  | cons h t => rfl

/-! ## The splice leg: the inserted junction element is a `base`, never a block -/

theorem not_isBlock_base {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    ¬ Gen.IsBlock (Gen.base h) := by
  intro hb; exact hb

/-! ## A NON-`base` left neighbour never moves (the QElim failure mechanism) -/

theorem not_pairMoves_flip {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p.reverse a b) :
    ¬ Gen.PairMoves (Gen.flip g) h := by
  rintro (hs | hc)
  · simp [Gen.pairStep?, Gen.cancel?, Gen.cancelMut?, Gen.cancelShr?,
      Gen.pairRewriteStep?, Gen.asMutLoanSameLast?, Gen.asShrLoanRightLast?] at hs
  · simp [Gen.pairContract?] at hc

/-! ## A `flip` immediately left of an elimination now SATISFIES `NoStrandedElim`
    via its admit-and-serve third disjunct `endElimFires`.

    This is the exact shape `RevElimHole` reaches: `mutLoanRightFront`
    (reversal) then `normalise` (pushFlip) turn a reversed covariant introduction
    `flip (base (covariant (mutLoanSame …)))` into `base (contravariant
    (mutLoanSame …))`, a dead-left ELIMINATION
    (`RevElimHole.contra_mutLoanSame_isElim`), sitting to the right of the
    reversed block `flip (subst …)`.  A `flip` is never an elim
    (`not_isElim_flip`) and never moves (`not_pairMoves_flip`).

    ✅ **RETIRED NEGATIVE → POSITIVE (Lane B admit-and-serve, §398.1).**  Formerly
    `flip_left_of_elim_not_noStrandedElim`, which proved this chain *refuted*
    `NoStrandedElim` and thus REFUTED `hse`.  With `NoStrandedElim`'s new third
    disjunct `GenChain.endElimFires` (`GlobalCoverage.lean`), the chain now
    **satisfies** the disjunct — the head is a `flip` (`Gen.IsFlip`) and the
    tail's element is an elimination (`Gen.IsElim`), which is exactly
    `endElimFires (cons (flip g) (single hd))`.  The witness moves from *refuting*
    `hse` to *satisfying* it with a coverage certificate served by
    `EndElimResidual`/`Hendelim`. -/
theorem flip_left_of_elim_endElimFires {a m b : Value}
    (g : Gen D Δ Γ p a m) (hd : Gen D Δ Γ p.reverse a b) (hel : Gen.IsElim hd) :
    (GenChain.cons (Gen.flip g) (GenChain.single hd)).endElimFires :=
  ⟨trivial, hel⟩

/-- ⭐⭐ **THE REPAIR CONFIRMED (admit-and-serve sanity check).**  The very chain
    that *refuted* the OLD `NoStrandedElim` — `[flip g, elim]` — now **satisfies**
    the widened `NoStrandedElim` via its third disjunct `endElimFires`.  If this
    failed, the widening would not have done its job.  (This is the exact positive
    mirror of the retired `flip_left_of_elim_not_noStrandedElim`.) -/
theorem flip_left_of_elim_noStrandedElim {a m b : Value}
    (g : Gen D Δ Γ p a m) (hd : Gen D Δ Γ p.reverse a b) (hel : Gen.IsElim hd) :
    (GenChain.cons (Gen.flip g) (GenChain.single hd)).NoStrandedElim :=
  ⟨fun _ => Or.inr (Or.inr (flip_left_of_elim_endElimFires g hd hel)), trivial⟩

/-! ## Which reversed source element becomes a dead-left elim after `pushFlip`

`normalise`'s `pushFlip` rewrites `flip (base h)` to `base h.reverseVariance`
(the `flip (base …)` arm), and is `none` on `flip (subst …)`.  So a reversed
element `flip (base (contravariant Z))` becomes `base (covariant Z)`, which is a
dead-left elimination iff `Z = mutLoanDeadLeft` / `shrLoanDeadLeft` — NOT for
`Z = mutLoanSame` (that becomes a covariant INTRODUCTION, i.e. an `hsi` concern,
not `hse`).  These pin down the *only* source element that can feed an
`hse` failure through reverse+normalise. -/

/-- ✅ The canonical covariant dead-left elimination is an elim. -/
theorem cov_mutLoanDeadLeft_isElim {a b : Value} {α : Option Lifetime}
    {τ τ' : Value} (hv : a = .mutLoan α τ) (hv' : b = τ')
    (hdead : LftDead Γ α) (hin : SubtypeT D Δ Γ τ τ') :
    Gen.IsElim (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.mutLoanDeadLeft hv hv' hdead hin))) := by
  subst hv; subst hv'
  left
  simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?]

/-- ✅ A covariant `mutLoanSame` is an INTRODUCTION, not an elimination — so the
    `mutLoanSame` reverse-route lands in `hsi`, never `hse`. -/
theorem cov_mutLoanSame_not_isElim {a b : Value} {α : Option Lifetime}
    {τ τ' : Value} (hv : a = τ) (hv' : b = .mutLoan α τ')
    (hin : SubtypeT D Δ Γ τ τ') :
    ¬ Gen.IsElim (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.mutLoanSame hv hv' hin))) := by
  subst hv; subst hv'
  rintro (h | h) <;>
    simp [Gen.asMutLoanDeadLeftFirst?, Gen.asShrLoanDeadLeftFirst?,
      SubtypeVT.descMutLoanDeadLeft?, SubtypeVT.descShrLoanDeadLeft?] at h

end ReachStrandedElimWork
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ReachStrandedElimWork.headIsElim_append
#print axioms BorrowCheck.BC.ReachStrandedElimWork.headMoves_append
#print axioms BorrowCheck.BC.ReachStrandedElimWork.not_isBlock_base
#print axioms BorrowCheck.BC.ReachStrandedElimWork.not_pairMoves_flip
#print axioms BorrowCheck.BC.ReachStrandedElimWork.flip_left_of_elim_endElimFires
#print axioms BorrowCheck.BC.ReachStrandedElimWork.flip_left_of_elim_noStrandedElim
#print axioms BorrowCheck.BC.ReachStrandedElimWork.cov_mutLoanDeadLeft_isElim
#print axioms BorrowCheck.BC.ReachStrandedElimWork.cov_mutLoanSame_not_isElim
end Audit
