/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Hole6And10 —
  **HOLE 6 (`cmp_view_agree`) and HOLE 10 (`pairStep_isSome_of_cmpElim`) of
  `Scratch/GlobalCoverage.lean`.**

  Each theorem below is stated with **exactly** the signature the corresponding
  `sorry` in `GlobalCoverage.lean` carries, so its owner can replace the `sorry`
  by a reference.  ⚠ Nothing here edits `GlobalCoverage.lean`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleWalk
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleGuards
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleCompare

namespace BorrowCheck.BC
namespace Hole6And10

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
variable {p : Variance} {a b m : Value}

/-! ## HOLE 6 — `cmp_view_agree`

⚠ **REDUNDANT — HOLE 6 is already closed upstream** at
`HoleUniform.cmp_view_agree` (`Scratch/HoleUniform.lean:115`,
`[propext, Classical.choice, Quot.sound]`).  The `sorry` at
`GlobalCoverage.lean:1037` is a stale duplicate.  The one-line citation below is
kept only as an independent second proof; it is not needed.

`Gen.IsCmp g hnr` unfolds *definitionally* to the seven-way disjunction
`(g.asBoxB? hnr).isSome ∨ … ∨ g.asShrBorrowB?.isSome`, which is precisely the
`hg` hypothesis of the already-closed `HoleWalk.cmp_view_agree_mutLoan`. -/
theorem cmp_view_agree (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : g.isRefl? = none)
    (hg : Gen.IsCmp g hnr) (ht : t.asMutLoan?.isSome = true) :
    g.asMutLoanB?.isSome = true :=
  HoleWalk.cmp_view_agree_mutLoan g t hnr hg ht

/-! ## HOLE 10 — `pairStep_isSome_of_cmpElim` — ⚠⚠ FALSE AS STATED

  `Gen.IsCmp g hnr` is the seven-way disjunction over the **wide** `B?` views,
  and `Gen.asMutLoanB?` fires on `subst`, `flip` and `both` elements — not only
  on `base` loan rules.  But `Gen.pairStep?` and `Gen.pairContract?` can only
  ever be `some` on a **`base`/`base`** pair (`Gen.pairRewriteStep?` and
  `Gen.pairContract?` both answer `none` the moment `g` is `subst`/`flip`/`both`,
  and `Gen.cancel?` reads narrow last-views that also decline there).  So a
  non-`base` comparison element satisfies `Gen.IsCmp` yet cannot move against any
  elimination — refuting `pairStep_isSome_of_cmpElim` at its own hypotheses.

  ⚠ This gap is **not** about variance.  A `base` loan CMP followed by a `base`
  loan ELIM *does* move at **all three** variances, because `SubtypeVT.pairRewrite?`
  reads the contravariant pair swapped and the invariant pair combined.  The
  genuine obstruction is `base` vs. non-`base`, which the polymorphic `IsCmp`
  does not exclude.  The counterexample below is built at `contravariant`
  (hence *off-covariant*, as asked), but the identical shape refutes the
  covariant instance too.

  House style follows `Scratch/W3Adjudicate.lean`: `.lit t`, `none` lifetimes,
  `SubtypeT.refl` and `LftLe.refl` discharge every side condition. -/

section Hole10Counterexample

variable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (t : Literal.Ty)

/-- The inner covariant mutable-loan comparison `&mutᵒ (lit t) ≤ &mutᵒ (lit t)`. -/
noncomputable def ceInner : Gen D Δ Γ .covariant
    (.mutLoan none (.lit t)) (.mutLoan none (.lit t)) :=
  Gen.base (SubtypeVT.covariant
    (SubtypeT.mutLoan (α := none) (β := none) (τ := .lit t) (τ' := .lit t)
      rfl rfl (LftLe.refl rfl) (SubtypeT.refl rfl)))

/-- **The comparison element `g` — a `flip`, hence *not* a `base`.**  At
    `contravariant`, wrapping the covariant loan block in `Gen.flip`.  Its
    `asMutLoanB?` still fires (through `asMutLoanF?`), so it satisfies
    `Gen.IsCmp`, but it is not a loan *rule*. -/
noncomputable def ceCmp : Gen D Δ Γ .contravariant
    (.mutLoan none (.lit t)) (.mutLoan none (.lit t)) :=
  Gen.flip (ceInner D Δ Γ t)

/-- **The elimination element `h`.**  A `contravariant` base `mutLoanSame`, which
    is the contravariant firing arm of `SubtypeVT.descMutLoanDeadLeft?`, so
    `asMutLoanDeadLeftFirst?` fires and `Gen.IsElim` holds.  Its left endpoint is
    `m = &mutᵒ (lit t)`, matching `g`'s right endpoint. -/
noncomputable def ceElim : Gen D Δ Γ .contravariant
    (.mutLoan none (.lit t)) (.lit t) :=
  Gen.base (SubtypeVT.contravariant
    (SubtypeT.mutLoanSame (α := none) (τ := .lit t) (τ' := .lit t)
      rfl rfl (SubtypeT.refl rfl)))

/-- `g.isRefl? = none` — needed to even state `Gen.IsCmp`. -/
theorem ceCmp_isRefl_none : (ceCmp D Δ Γ t).isRefl? = none := rfl

/-- `g` satisfies `Gen.IsCmp` (via the `asMutLoanB?` disjunct). -/
theorem ceCmp_isCmp : Gen.IsCmp (ceCmp D Δ Γ t) (ceCmp_isRefl_none D Δ Γ t) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
  rfl

/-- `h` satisfies `Gen.IsElim` (via the `asMutLoanDeadLeftFirst?` disjunct). -/
theorem ceElim_isElim : Gen.IsElim (ceElim D Δ Γ t) := by
  refine Or.inl ?_
  rfl

/-- ✅ `pairStep?` declines: `g` is a `flip`, not a `base`. -/
theorem ceCmp_pairStep_none :
    ((ceCmp D Δ Γ t).pairStep? (ceElim D Δ Γ t)) = none := rfl

/-- ✅ `pairContract?` declines: `g` is a `flip`, not a `base`.  The
    `Classical.propDecidable` guard is split away; both branches return `none`
    because `g` is a `flip`. -/
theorem ceCmp_pairContract_none :
    ((ceCmp D Δ Γ t).pairContract? (ceElim D Δ Γ t)) = none := by
  unfold Gen.pairContract?
  split <;> rfl

/-- ⚠⚠ **The refutation.**  `g` and `h` satisfy every hypothesis of
    `pairStep_isSome_of_cmpElim` — `g.isRefl? = none`, `Gen.IsCmp g`,
    `Gen.IsElim h` — yet `Gen.PairMoves g h` is false. -/
theorem hole10_false :
    ¬ Gen.PairMoves (ceCmp D Δ Γ t) (ceElim D Δ Γ t) := by
  rintro (hs | hc)
  · rw [ceCmp_pairStep_none] at hs; exact absurd hs (by simp)
  · rw [ceCmp_pairContract_none] at hc; exact absurd hc (by simp)

/-- ⭐⭐ **GROUP 2 CANARY, CONFIRMED EMPIRICALLY (laneShr).**  The block-aware
    view declines this pair too, so the counterexample **survives** the
    `headMoves` widening.

    ⛔ Read off the guard's PROPOSITION, not by reducing the `dite`:
    `ceElim` is a `mutLoanSame` base, so it is invisible to `Gen.asShrBorrowF?`,
    and `Gen.pairContractBlk?_eq_none_of_noShrBorrow` applies. -/
theorem ceCmp_pairContractBlk_none :
    ((ceCmp D Δ Γ t).pairContractBlk? (ceElim D Δ Γ t)) = none :=
  -- ⭐ laneShr: the fifth argument is the symmetric LEFT-side fact the
  -- contravariant row forces.  `ceCmp` is a `Gen.flip` over a mutLoan
  -- comparison, so it reads no shared borrow either.
  -- ⭐ laneShr (mutable landing): a sixth argument, the mutable reader's decline.
  -- `ceCmp` is a `Gen.flip` over a mutLoan comparison — no borrow of either kind.
  Gen.pairContractBlk?_eq_none_of_noShrBorrow _ _
    (ceCmp_pairContract_none D Δ Γ t) rfl rfl rfl rfl

/-- ⭐⭐ **…and therefore the refutation holds in the WIDE dialect as well.**
    ⇒ `pairResidual_not_universal` still stands, and the GROUP 2 canary
    `ceCmp_pairStep_none` is untouched — the STEP disjunct never moved. -/
theorem hole10_false_blk :
    ¬ Gen.PairMovesBlk (ceCmp D Δ Γ t) (ceElim D Δ Γ t) := by
  rintro (hs | hc)
  · rw [ceCmp_pairStep_none] at hs; exact absurd hs (by simp)
  · rw [ceCmp_pairContractBlk_none] at hc; exact absurd hc (by simp)

end Hole10Counterexample

/-! ## HOLE 10 — the positive direction, isolating the true gap

  The counterexample's `h` (`ceElim`) is unchanged here; only `g` changes from a
  `flip` to a `base` loan rule.  With a `base` `g` the pair **moves**, at
  `contravariant` — the very variance the brief flagged as "open, may well be
  false".  `SubtypeVT.pairRewrite?` reads the contravariant pair with its two
  derivations swapped, so `(mutLoanSame).pairRewrite? (mutLoan)` fires and
  `Gen.pairStep?` reports `some`.  (The covariant `base` case is the shipped
  `Gen.pairStep?_isSome_of_elimRight`.)

  ⚠ So `pairStep_isSome_of_cmpElim` is TRUE precisely when `g` is a `base` loan
  rule and FALSE otherwise — the obstruction is `base` vs. `subst`/`flip`/`both`,
  **not** covariant vs. off-covariant. -/

section Hole10Positive

variable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (t : Literal.Ty)

/-- **A `base` comparison element at `contravariant`**, same endpoints as the
    `flip` counterexample's `g`, but a genuine loan rule. -/
noncomputable def ceBaseCmp : Gen D Δ Γ .contravariant
    (.mutLoan none (.lit t)) (.mutLoan none (.lit t)) :=
  Gen.base (SubtypeVT.contravariant
    (SubtypeT.mutLoan (α := none) (β := none) (τ := .lit t) (τ' := .lit t)
      rfl rfl (LftLe.refl rfl) (SubtypeT.refl rfl)))

/-- ✅ `pairStep?` fires on the `base` contravariant CMP-ELIM pair. -/
theorem ceBaseCmp_pairStep_isSome :
    ((ceBaseCmp D Δ Γ t).pairStep? (ceElim D Δ Γ t)).isSome = true := rfl

/-- ✅ `Gen.PairMoves` holds for the `base` contravariant pair — the same
    `Gen.IsCmp`/`Gen.IsElim` hypotheses as the counterexample, but with a `base`
    `g`. -/
theorem ceBaseCmp_pairMoves :
    Gen.PairMoves (ceBaseCmp D Δ Γ t) (ceElim D Δ Γ t) :=
  Or.inl (ceBaseCmp_pairStep_isSome D Δ Γ t)

end Hole10Positive

/-! ## HOLE 10's real consumer — `PairResidual` / `GenChain.headMoves`

  The assembly (`Scratch/Assembly.lean` in live) does **not** consume
  `pairStep_isSome_of_cmpElim`.  It reduces `GenChain.viewFires` to a residual

  ```
  PairResidual … := ∀ {a m b} (g : Gen … p a m) (t : GenChain … p m b),
    t.headIsElim → GenChain.headMoves g t
  ```

  and this residual is used **only** in `hole12`'s branch, where the head is a
  comparison (`hc : Gen.IsCmp g hnr.1`) and `NoStrandedElim` is already in scope.

  Recall (source `GlobalCoverage.lean:685-693`):
  `GenChain.headMoves g (.single h) = Gen.PairMoves g h` and
  `… (.cons h _) = Gen.PairMoves g h`; `GenChain.headIsElim` reads
  `Gen.IsElim` of the same head element.  And (`:718`)
  `NoStrandedElim (.cons g t)` is definitionally
  `(t.headIsElim → Gen.IsElim g ∨ GenChain.headMoves g t) ∧ NoStrandedElim t`.

  ⚠⚠ **So `NoStrandedElim` HANDS `headMoves g t` back as a disjunct.**  The whole
  need is met by knocking out the other disjunct, `Gen.IsElim g`, from
  `Gen.IsCmp g` — the contrapositive of `isElim_excl` (**HOLE 2**,
  `GlobalCoverage.lean:880`).  **No `pairStep?`, no `IsMutLoanRule`, no
  variance analysis whatsoever.**  The off-covariant covariance gap of the
  original brief is irrelevant to this consumer. -/

/-- ✅ **The discharge.**  Given the head is a comparison and the
    `NoStrandedElim` disjunction for the pair, `GenChain.headMoves g t` follows
    from comparison/elimination exclusivity alone.

    `hexcl` is exactly `fun he => (isElim_excl g hnr he).1` once **HOLE 2** is
    closed; it is taken as a hypothesis here so this lemma is itself
    `sorryAx`-free and independent of the in-flight HOLE 2. -/
theorem headMoves_of_isCmp_of_noStrandedElim
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : g.isRefl? = none) (hc : Gen.IsCmp g hnr)
    (hse : t.headIsElim → Gen.IsElim g ∨ GenChain.headMoves g t)
    (hexcl : Gen.IsElim g → ¬ Gen.IsCmp g hnr)
    (hel : t.headIsElim) :
    GenChain.headMoves g t := by
  rcases hse hel with hIsElim | hmoves
  · exact absurd hc (hexcl hIsElim)
  · exact hmoves

/-- ✅ **The discharge, taking the full `NoStrandedElim` of the head pair.**  The
    projection `hns.1` is the (now three-way) disjunction; with the comparison
    head excluding `Gen.IsElim g`, either the pair moves or the chain fires the
    admit-and-serve `endElimFires` certificate. -/
theorem headMoves_of_isCmp_of_noStranded
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : g.isRefl? = none) (hc : Gen.IsCmp g hnr)
    (hns : (GenChain.cons g t).NoStrandedElim)
    (hexcl : Gen.IsElim g → ¬ Gen.IsCmp g hnr)
    (hel : t.headIsElim) :
    GenChain.headMoves g t ∨ (GenChain.cons g t).endElimFires :=
  (hns.1 hel).resolve_left (fun he => hexcl he hc)

/-- ⚠⚠ **Why the residual must be discharged *contextually* and not proved as a
    standalone lemma.**  The `PairResidual` abbrev quantifies over **all** heads
    `g`, with no `Gen.IsCmp g` premise — and it is FALSE there, by the same
    `flip` counterexample (`hole10_false`): take `g = ceCmp` (a `flip`) and
    `t = single ceElim`.  So one cannot prove `PairResidual` directly; one
    eliminates it from the assembly with the two lemmas above. -/
theorem pairResidual_not_universal (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) :
    ¬ (∀ {a m b : Value} (g : Gen D Δ Γ .contravariant a m)
         (c : GenChain D Δ Γ .contravariant m b),
         c.headIsElim → GenChain.headMoves g c) := by
  intro h
  exact hole10_false_blk D Δ Γ t
    (h (ceCmp D Δ Γ t) (GenChain.single (ceElim D Δ Γ t)) (ceElim_isElim D Δ Γ t))

/-! ## ⚠⚠ The consumer check — the real `hole12` accepts the discharge

  Per the assembly, `hole12` (`HoleCompare.lean:470`) takes its pair argument as
  `Hpair : t.headIsElim → GenChain.headMoves g t`, and `viewFiresA` currently
  supplies it from the `PairResidual` hypothesis.  The theorem below **calls the
  real `hole12`** with that slot filled by `headMoves_of_isCmp_of_noStrandedElim`
  instead — proving the substitution typechecks against the actual consumer with
  exactly the hypotheses in scope at the call site (`hc`, `hse'.1` from
  `NoStrandedElim`, and `hexcl` from `isElim_excl`/HOLE 2).  It is `sorryAx`-free
  because `hexcl` is taken as a hypothesis rather than citing the in-flight
  HOLE 2.

  ⇒ `viewFiresA` can DROP its `Hpair : PairResidual` parameter entirely, trading
  it for a use of `isElim_excl`.  The residual C disappears. -/
theorem hole12_via_exclusivity
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hD : D.WellFormed) (ctor : Nat) (hnr : (GenChain.cons g t).NoRefl)
    (hc : Gen.IsCmp g hnr.1)
    (hIH : t.ViewFires hnr.2 hD ctor)
    (Hfield : (t.asAdtField? hD ctor).isSome = true →
      (GenChain.cons g t).ViewFires hnr hD ctor)
    (Hgated : p ≠ .covariant → t.gatedAtClaimedEnd →
      (GenChain.cons g t).ViewFires hnr hD ctor)
    (hse : t.headIsElim → Gen.IsElim g ∨ GenChain.headMoves g t)
    (hexcl : Gen.IsElim g → ¬ Gen.IsCmp g hnr.1) :
    (GenChain.cons g t).ViewFires hnr hD ctor :=
  HoleCompare.hole12 g t hD ctor hnr hc hIH Hfield Hgated
    (fun h => headMoves_of_isCmp_of_noStrandedElim g t hnr.1 hc hse hexcl h)

/-! ## Axiom audit — every theorem in this module -/

#print axioms cmp_view_agree
#print axioms ceCmp_isCmp
#print axioms ceElim_isElim
#print axioms ceCmp_pairStep_none
#print axioms ceCmp_pairContract_none
#print axioms hole10_false
#print axioms ceBaseCmp_pairStep_isSome
#print axioms ceBaseCmp_pairMoves
#print axioms headMoves_of_isCmp_of_noStrandedElim
#print axioms headMoves_of_isCmp_of_noStranded
#print axioms pairResidual_not_universal
#print axioms hole12_via_exclusivity

end Hole6And10
end BorrowCheck.BC
