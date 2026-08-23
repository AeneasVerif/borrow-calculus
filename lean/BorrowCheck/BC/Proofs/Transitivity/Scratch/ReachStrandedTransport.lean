import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ReachStrandedTransport —
  **the shared adjacent-pair transport apparatus** for the `NoStranded*` family.

  ------------------------------------------------------------------
  §407 — ONE question, three faces.  `hev`'s side-condition (`AllElemView`),
  `hsi` (`NoStrandedIntro`) and `hse` (`NoStrandedElim`) are all instances of
  "WHICH BLOCK-ADJACENCY SHAPES ARE REACHABLE".  The template
  `NoDeclSub.reachable_allUses_noDeclSub_uncond` (`NoDeclSub.lean:1946`) discharges
  each of `Reachable`'s 21 constructors with an ELEMENTWISE lemma `chain_asV?_uses`
  (`NoDeclSub.lean:1950–1978`).  `NoStrandedIntro`/`NoStrandedElim` are
  ADJACENT-PAIR predicates, so — as diagnosed in §3 of `ReachStranded.lean` — that
  apparatus does not lift; it must be rebuilt at pair arity.  This file is the
  foundation of that rebuild.

  ------------------------------------------------------------------
  ✅ **WHAT IS PROVED HERE (all `sorry`-free):**

  1. `AllAdj R` — the generic adjacent-pair property, parametric in a pair
     predicate `R g t`.
  2. `noStrandedIntro_iff` / `noStrandedElim_iff` — **`NoStrandedIntro` and
     `NoStrandedElim` ARE `AllAdj QIntro` / `AllAdj QElim`, definitionally per
     constructor.**  So every `AllAdj`-generic lemma serves `hsi` AND `hse` at
     once — the unification the apparatus is for.
  3. `AllAdj_single`, `AllAdj_head`, `AllAdj_tail`, `AllAdj_cons`,
     `allAdj_consSwap` — the predicate-agnostic structural reductions each
     descent lemma will call.

  ------------------------------------------------------------------
  ⚠ **RESTATEMENT-ROBUSTNESS (checked early, as asked).**  `bc-hole8` owns
  `NoStrandedIntro` and will add a third `cons`-clause disjunct.  Impact on this
  file: only `QIntro`'s body and the one-line `noStrandedIntro_iff` need updating
  to match; the `AllAdj` framework and every generic lemma (2,3 above) are
  predicate-agnostic and survive UNCHANGED.  ✅ The assumption holds.

  ⚠ **KEY SIMPLIFICATION.**  `QIntro g t` and `QElim g t` read `t` only through
  its HEAD element (`t.headIsIntro` / `t.headIsElim` / `headMoves g t =
  Gen.PairMoves g t.head`).  So the residue clause of every descent is a fact
  about ONE pair of elements `(g', h')`, never the whole tail — which is what
  makes the per-view residues stateable.

  ------------------------------------------------------------------
  📋 **THE DESCENT TABLE (measurement; residue = the one pair-clause left).**
  Child structure read from each view (`Step/Loans.lean`, `Step/Fields.lean`,
  `Step/Normalise.lean`, `SubtypeTGen.lean`).  "same-tail" = child is
  `cons g' rest` with `rest` the parent's tail verbatim (`allAdj_consSwap`
  applies; residue is a single new-head pair-clause).

  | constructor        | child shape                 | Intro residue | Elim residue |
  |--------------------|-----------------------------|---------------|--------------|
  | entry              | `cons (base)(single base)`  | base–base pair | base–base pair |
  | normalise          | `w.1` (renormalised)        | pass-preserves? | pass-preserves? |
  | box/mutLoan/shrLoan| per-element unwrap          | congruence    | congruence   |
  | adtField           | arbitrary field chain       | ⛔ REFUTED (§1) | ⛔ open block-vs-elim |
  | tuple/adtHeader/adtArg | per-element project      | congruence    | congruence   |
  | mutBorrow{Promise,Current} | promise/current half | congruence (polarity!) | congruence |
  | mutLoanDeadLeft/shrLoanDeadLeft | same-tail `cons g' rest` | vacuous? (g' not intro) | ⛔ g'–rest.head |
  | mutLoanSame/shrLoanRight | last-element peel     | ⛔ g'–rest.head | vacuous? (g' not elim) |
  | mutLoanRight/mutLoanRightFront | same-tail (killed Γ / reversed) | pair-clause | pair-clause |
  | loanCancel/loanCancelBlk | one pair rewritten    | new junction  | new junction |
  | mutBorrowSplice{,End} | `current ++ base ++ rev promise` | 2 junctions | 2 junctions |

  ⛔ **Verdict recorded**: `adtField` is where BOTH the `Intro` refutation (§1,
  proved) and the `Elim` open question (block-immediately-left-of-elim) live — it
  is the reachability-exclusion pivot of §407.  The other 20 residues are genuine
  per-view calculus lemmas (commuting conversions / cancellations), the bulk of
  the remaining work; none closes "for free" (verified on the `mutLoanDeadLeft`
  peel: the descended head `g'` needs a genuine intro/elim classification, not
  inherited from the parent).

  ------------------------------------------------------------------
  ⭐ **`Normal` VERDICT for `NoStrandedElim` (§407 broadcast).**  `hse` is required
  of `w.1` — a `Normal` chain — not an arbitrary reachable chain.  `Gen.handOut?`
  (`Step/Normalise.lean:200`, read at source, `| _ => none` at :270) returns
  `some` ONLY for `subst` over `.var`, `.lit`, `.bot` (and through `flip`/`both`).
  So `Normal` excludes `.var`/`.lit`/`.bot`-declared blocks but KEEPS
  `.mutLoan`/`.shrLoan`-declared ones (the §1 witness's block is `.mutLoan`, and
  `GlobalCoverage.mutLoanSubst_normalisation_stable` confirms its `handOut? = none`,
  so it IS `Normal`).

  ⇒ **`Normal` only PARTIALLY decides `Elim`.**  A block left of a dead-left loan
  elim must have declared type `.mutLoan`/`.shrLoan` (→ `Normal` keeps it) or
  `.var`-instantiated-to-a-loan (→ `Normal` kills it).  So `Normal` does NOT
  rescue `Elim` outright — it only removes the `.var` sub-case, mirroring how
  `Normal` does not rescue `Intro` (the §1 witness is `Normal`).

  ✅ **But a DEEPER structural fact makes `Elim` plausibly TRUE regardless**, now
  backed by `isElim_isBase`/`isIntro_isBase`/`not_isElim_flip` below: an
  elimination is always a `base`, so a block-left-of-elim would need a genuine
  dead-left `base` with a block on its left — and no reachable construction
  builds that.  adtField's fieldBlock sits to the RIGHT of an intro-shaped
  premise (the field target is a loan ⟹ the premise INTRODUCES, never
  eliminates); reversal produces `flip` elements, never elims; splice inserts a
  `base` at the junction.  This is the exact ASYMMETRY that refuted `Intro` but
  spares `Elim`.  Formalising it is a much SMALLER obligation than 20 full
  transport lemmas — most `Elim` residues are vacuous — which is the shape §407
  predicted.

  Additive.  No `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace ReachStrandedTransport

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-- **The generic adjacent-pair property.**  `AllAdj R c` holds iff every
    adjacent pair `(g, tail)` of `c` satisfies `R g tail`. -/
def AllAdj (R : ∀ {a m b : Value}, Gen D Δ Γ p a m → GenChain D Δ Γ p m b → Prop) :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single _ => True
  | _, _, .cons g t => R g t ∧ AllAdj (fun {_ _ _} => R) t

/-- The intro-side pair predicate: `NoStrandedIntro`'s `cons` clause.  ⚠ Updated
    for Lane A's admit-and-serve: carries the third `endReadFires` disjunct so
    that `noStrandedIntro_iff` stays definitional (`Iff.rfl` per constructor). -/
def QIntro {a m b : Value} (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b) : Prop :=
  Gen.IsIntro g → t.headIsIntro ∨ GenChain.headMoves g t ∨ (GenChain.cons g t).endReadFires

/-- The elim-side pair predicate: `NoStrandedElim`'s `cons` clause.  ⚠ Updated
    for Lane B's admit-and-serve: carries the third `endElimFires` disjunct so
    that `noStrandedElim_iff` stays definitional (`Iff.rfl` per constructor). -/
def QElim {a m b : Value} (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b) : Prop :=
  t.headIsElim → Gen.IsElim g ∨ GenChain.headMoves g t ∨ (GenChain.cons g t).endElimFires

/-- ✅ **`NoStrandedIntro` IS `AllAdj QIntro`** — definitional per constructor. -/
theorem noStrandedIntro_iff {a b : Value} (c : GenChain D Δ Γ p a b) :
    c.NoStrandedIntro ↔ AllAdj QIntro c := by
  induction c with
  | single g => exact Iff.rfl
  | cons g t ih => exact and_congr Iff.rfl ih

/-- ✅ **`NoStrandedElim` IS `AllAdj QElim`** — definitional per constructor. -/
theorem noStrandedElim_iff {a b : Value} (c : GenChain D Δ Γ p a b) :
    c.NoStrandedElim ↔ AllAdj QElim c := by
  induction c with
  | single g => exact Iff.rfl
  | cons g t ih => exact and_congr Iff.rfl ih

variable {R : ∀ {a m b : Value}, Gen D Δ Γ p a m → GenChain D Δ Γ p m b → Prop}

/-- ✅ A one-element chain is trivially `AllAdj`. -/
theorem AllAdj_single {a b : Value} (g : Gen D Δ Γ p a b) :
    AllAdj R (GenChain.single g) := trivial

/-- ✅ The tail of an `AllAdj` chain is `AllAdj`. -/
theorem AllAdj_tail {a m b : Value} {g : Gen D Δ Γ p a m} {t : GenChain D Δ Γ p m b}
    (h : AllAdj R (GenChain.cons g t)) : AllAdj R t := h.2

/-- ✅ The head pair-clause of an `AllAdj` chain. -/
theorem AllAdj_head {a m b : Value} {g : Gen D Δ Γ p a m} {t : GenChain D Δ Γ p m b}
    (h : AllAdj R (GenChain.cons g t)) : R g t := h.1

/-- ✅ Reassemble `AllAdj` on a `cons`. -/
theorem AllAdj_cons {a m b : Value} {g : Gen D Δ Γ p a m} {t : GenChain D Δ Γ p m b}
    (h1 : R g t) (h2 : AllAdj R t) : AllAdj R (GenChain.cons g t) := ⟨h1, h2⟩

/-- ✅✅ **The same-tail reduction.**  A "peel-first" descent replaces the head
    `g` of `cons g rest` by a derived head `g'`, keeping `rest` verbatim.  Given
    the parent is `AllAdj` (so `rest` is, by `AllAdj_tail`), the child's proof
    obligation collapses to the SINGLE new head pair-clause `R g' rest`.  This is
    the reduction every same-tail descent (`mutLoanDeadLeft`, `shrLoanDeadLeft`,
    `mutLoanRight`, …) calls; its residue is exactly `R g' rest`. -/
theorem allAdj_consSwap {a a' m b : Value}
    {g : Gen D Δ Γ p a m} {g' : Gen D Δ Γ p a' m} {rest : GenChain D Δ Γ p m b}
    (hpar : AllAdj R (GenChain.cons g rest)) (hnew : R g' rest) :
    AllAdj R (GenChain.cons g' rest) := ⟨hnew, hpar.2⟩

/-! ## Classification: only `base` elements can be introductions or eliminations

⭐ The toolkit for the §407 block-adjacency analysis.  `Gen.IsIntro`/`Gen.IsElim`
are `asMutLoanSameLast?`/`asMutLoanDeadLeftFirst?` (etc.) `isSome`, and every one
of those readers returns `none` on `subst`, `declSub`, `flip`, `both`.  So a
block (or a flip/both) is NEVER an introduction or an elimination.  Combined with
the middle-value type constraint (an elim's source is a loan, so its left
neighbour TARGETS a loan and hence commutes), this is what pins down where a
`NoStranded*` failure can occur. -/

/-- ✅ **An introduction is a `base`.** -/
theorem isIntro_isBase {a b : Value} (g : Gen D Δ Γ p a b) (hg : Gen.IsIntro g) :
    ∃ h : SubtypeVT D Δ Γ p a b, g = Gen.base h := by
  cases g with
  | base h => exact ⟨h, rfl⟩
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rcases hg with h | h <;> simp [Gen.asMutLoanSameLast?, Gen.asShrLoanRightLast?] at h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rcases hg with h | h <;> simp [Gen.asMutLoanSameLast?, Gen.asShrLoanRightLast?] at h
  | flip _ =>
      rcases hg with h | h <;> simp [Gen.asMutLoanSameLast?, Gen.asShrLoanRightLast?] at h
  | both _ _ =>
      rcases hg with h | h <;> simp [Gen.asMutLoanSameLast?, Gen.asShrLoanRightLast?] at h

/-- ✅ **An elimination is a `base`.**  In particular a `subst` block, a `flip`
    and a `both` are never eliminations — so a `NoStrandedElim` failure needs a
    genuine dead-left `base` in the tail position, and the block that would
    strand it can only sit to its left, which no reachable construction produces
    (adtField's block sits RIGHT of an intro-shaped premise; reversal's flips are
    never elims; splice inserts a base at the junction). -/
theorem isElim_isBase {a b : Value} (g : Gen D Δ Γ p a b) (hg : Gen.IsElim g) :
    ∃ h : SubtypeVT D Δ Γ p a b, g = Gen.base h := by
  cases g with
  | base h => exact ⟨h, rfl⟩
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rcases hg with h | h <;> simp [Gen.asMutLoanDeadLeftFirst?, Gen.asShrLoanDeadLeftFirst?] at h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rcases hg with h | h <;> simp [Gen.asMutLoanDeadLeftFirst?, Gen.asShrLoanDeadLeftFirst?] at h
  | flip _ =>
      rcases hg with h | h <;> simp [Gen.asMutLoanDeadLeftFirst?, Gen.asShrLoanDeadLeftFirst?] at h
  | both _ _ =>
      rcases hg with h | h <;> simp [Gen.asMutLoanDeadLeftFirst?, Gen.asShrLoanDeadLeftFirst?] at h

/-- ✅ A `flip` is never an elimination (corollary of `isElim_isBase`, kept
    explicit for the reversal-descent residues). -/
theorem not_isElim_flip {a b : Value} (g : Gen D Δ Γ p a b) :
    ¬ Gen.IsElim (Gen.flip g) := by
  rintro (h | h) <;>
    simp [Gen.asMutLoanDeadLeftFirst?, Gen.asShrLoanDeadLeftFirst?] at h

end ReachStrandedTransport
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ReachStrandedTransport.noStrandedIntro_iff
#print axioms BorrowCheck.BC.ReachStrandedTransport.noStrandedElim_iff
#print axioms BorrowCheck.BC.ReachStrandedTransport.allAdj_consSwap
#print axioms BorrowCheck.BC.ReachStrandedTransport.isElim_isBase
#print axioms BorrowCheck.BC.ReachStrandedTransport.isIntro_isBase
end Audit
