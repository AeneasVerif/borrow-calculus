/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LoanContraction — laneThird.

  ⭐⭐ **The loan-family step, in CHAIN-LEVEL form (no state premises inside the
  induction).**

  laneBoth hit the **premise-transfer problem**: a state-level premise about `s`
  does not transfer to the SUB-CHAINS the induction recurses on.  The fix (laneBoth
  adopted the same on the gate side): prove a **purely structural chain-level
  dichotomy** by recursion on the chain, then apply it **once at the top** where the
  state premises hold.

  ⭐ **The mechanism** (T22, the head/last-read law as contraction dynamics): an
  intro reads at the chain's RIGHT end, an elim at the LEFT end.  If a mixed loan
  chain reached NEITHER terminal — its head is not an elim, its last is not an intro
  — then somewhere an intro sits left of an elim, and by the `cancel?` rows an
  ADJACENT intro/comparison–elim/comparison pair contracts.  Stated at chain level:

    `AllLoanClassified c →`
    `c.HasContractiblePair ∨ HeadElimFires c ∨ LastIntroFires c ∨ ComparisonFires c`

  the three escape disjuncts are exactly the terminal/uniform positions the top-level
  arm-decline premises kill (elim head ⇒ arms 11/12; intro last ⇒ arms 9/10/13;
  comparison run ⇒ arm 14).

  ⭐ **This composes with laneBoth's gate-side dichotomy** under `by_cases AnyGate`
  with no gap, exactly as its `noServed_of_gateBranch_of_glue` interface expects —
  the state premises are consumed once, at the top.

  ## Residue (this file reduces the step to two element-level obligations)
  The structural skeleton below is PROVEN sorry-free; it takes as explicit
  hypotheses the two element-level facts that are laneThird's `element-classification`
  artefact:

    * `Hadj` — an ADJACENT intro/comparison then elim, or intro then comparison,
      fires `pairStep?`.  For the **mut** family this is exactly laneBoth's proven
      `Gen.pairStep?_isSome_row1/2/3` composed with per-view rule-extraction
      (view `isSome` ⇒ the `SubtypeT.mutLoan*` decomposition the rows consume).
      ⚠ For the **shr** family there is currently **no** `row*` lemma in core — a
      genuine residue: the shr intro→elim contraction needs a new row lemma.
    * `Hcmp` — a comparison HEAD over a comparison-run TAIL extends the run
      (`asMutLoan?`/`asShrLoan?` are whole-chain uniform views).

  Discharging `Hadj`/`Hcmp` closes the loan-family step; `AllLoanClassified` is the
  spine coverage fact that every gate-free non-refl loan element is elim/intro/cmp.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.LoanEndReadFacts
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GapInvLoanFamily

namespace BorrowCheck.BC
namespace Block1LoanContraction

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §1 — element classes (via the element views) -/

/-- The element is a loan-ELIM (dead-left, mut or shr). -/
def ElimElem {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) : Prop :=
  g.asMutLoanDeadLeftFirst?.isSome = true ∨ g.asShrLoanDeadLeftFirst?.isSome = true

/-- The element is a loan-INTRO (same/right mut, right shr). -/
def IntroElem {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) : Prop :=
  g.asMutLoanSameLast?.isSome = true ∨ g.asShrLoanRightLast?.isSome = true ∨
    g.asMutLoanRightLast?.isSome = true

/-- The element is a loan COMPARISON (uniform, mut or shr). -/
def CmpElem {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) : Prop :=
  g.asMutLoanB?.isSome = true ∨ g.asShrLoanB?.isSome = true

/-- Every element of the chain is elim/intro/cmp — the loan-family coverage premise. -/
def AllLoanClassified {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => ElimElem g ∨ IntroElem g ∨ CmpElem g
  | _, _, .cons g t => (ElimElem g ∨ IntroElem g ∨ CmpElem g) ∧ AllLoanClassified t

/-! # §2 — the escape predicates (chain-level views the top-level premises kill) -/

/-- The chain's HEAD fires a loan-elim chain view. -/
def HeadElimFires {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) : Prop :=
  (GenChain.asMutLoanDeadLeft? c).isSome = true ∨ (GenChain.asShrLoanDeadLeft? c).isSome = true

/-- The chain's LAST element fires a loan-intro chain view. -/
def LastIntroFires {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) : Prop :=
  (GenChain.asMutLoanSame? c).isSome = true ∨ (GenChain.asShrLoanRight? c).isSome = true ∨
    (GenChain.asMutLoanRight? c).isSome = true

/-- The chain is a uniform comparison run. -/
def ComparisonFires {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) : Prop :=
  (GenChain.asMutLoan? c).isSome = true ∨ (GenChain.asShrLoan? c).isSome = true

/-! # §3 — the two element-level obligations, as abstract hypotheses -/

/-- `Hadj` — an adjacent (intro/cmp then elim) or (intro then cmp) fires `pairStep?`.
    Mut family: laneBoth's `pairStep?_isSome_row1/2/3` + per-view rule-extraction.
    ⚠ Shr family: needs a new `row*` lemma (none in core yet). -/
def AdjContracts {p : Variance} : Prop :=
  ∀ {a m b : Value} (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b),
    (((IntroElem g ∨ CmpElem g) ∧ ElimElem h) ∨ (IntroElem g ∧ CmpElem h)) →
    (g.pairStep? h).isSome = true

/-- `Hcmp` — a comparison HEAD over a comparison-run TAIL extends the run. -/
def CmpExtends {p : Variance} : Prop :=
  ∀ {a m b : Value} (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b),
    CmpElem g → ComparisonFires t → ComparisonFires (GenChain.cons g t)

/-! # §4 — propagation lemmas (PROVEN): terminal views lift over `cons` -/

/-- ✅ An elim HEAD lifts to `HeadElimFires` over any tail. -/
theorem headElimFires_cons {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (h : ElimElem g) :
    HeadElimFires (GenChain.cons g t) := by
  rcases h with h | h
  · exact Or.inl (LoanEndReadFacts.asMutLoanDeadLeft?_cons g t h)
  · exact Or.inr (LoanEndReadFacts.asShrLoanDeadLeft?_cons g t h)

/-- ✅ A `LastIntroFires` tail lifts to `LastIntroFires` over a `cons` (last-read). -/
theorem lastIntroFires_cons {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (h : LastIntroFires t) :
    LastIntroFires (GenChain.cons g t) := by
  rcases h with h | h | h
  · exact Or.inl (GenChain.asMutLoanSame?_isSome_cons g t h)
  · exact Or.inr (Or.inl (GenChain.asShrLoanRight?_isSome_cons g t h))
  · exact Or.inr (Or.inr (GenChain.asMutLoanRight?_isSome_cons g t h))

/-! # §4.5 — single-element and head-extraction helpers (PROVEN) -/

/-- ✅ An elim single element fires `HeadElimFires`. -/
theorem headElimFires_single {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : ElimElem g) : HeadElimFires (GenChain.single g) := by
  rcases h with h | h
  · exact Or.inl (HoleWalk.asMutLoanDeadLeft?_single g h)
  · exact Or.inr (HoleWalk.asShrLoanDeadLeft?_single g h)

/-- ✅ An intro single element fires `LastIntroFires`. -/
theorem lastIntroFires_single {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : IntroElem g) : LastIntroFires (GenChain.single g) := by
  rcases h with h | h | h
  · exact Or.inl (HoleWalk.asMutLoanSame?_single g h)
  · exact Or.inr (Or.inl (HoleWalk.asShrLoanRight?_single g h))
  · exact Or.inr (Or.inr (HoleWalk.asMutLoanRight?_single g h))

/-- ✅ A comparison single element fires `ComparisonFires`. -/
theorem cmpFires_single {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : CmpElem g) : ComparisonFires (GenChain.single g) := by
  rcases h with h | h
  · exact Or.inl (HoleWalk.asMutLoan?_single g h)
  · exact Or.inr (HoleWalk.asShrLoan?_single g h)

/-- ✅ `HeadElimFires (cons h t) ⇒ h is an elim` (head-read exactness). -/
theorem headElim_head {p : Variance} {a m b : Value} (h : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (he : HeadElimFires (GenChain.cons h t)) : ElimElem h := by
  rcases he with he | he
  · exact Or.inl
      ((LoanEndReadFacts.asMutLoanDeadLeft?_isSome_iff_headMutDeadLeft (GenChain.cons h t)).mp he)
  · exact Or.inr
      ((LoanEndReadFacts.asShrLoanDeadLeft?_isSome_iff_headShrDeadLeft (GenChain.cons h t)).mp he)

/-- ✅ `ComparisonFires (cons h t) ⇒ h is a comparison` (uniform-run head). -/
theorem cmp_head {p : Variance} {a m b : Value} (h : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hc : ComparisonFires (GenChain.cons h t)) : CmpElem h := by
  rcases hc with hc | hc
  · exact Or.inl (GenChain.asMutLoan?_head h t hc)
  · exact Or.inr (GenChain.asShrLoan?_head h t hc)

/-! # §5 — the chain-level dichotomy, by structural recursion -/

/-- ⭐⭐⭐ **THE LOAN-FAMILY STEP, chain-level.**  By structural recursion on `c`,
    with no state premises: every classified loan chain either has a contractible
    pair, or reached a terminal/uniform escape.  Discharge `Hadj`/`Hcmp` and this is
    laneThird's half of `NoServedChainHasContractiblePair`. -/
theorem loanContractionDichotomy {p : Variance} (Hadj : @AdjContracts D Δ Γ p)
    (Hcmp : @CmpExtends D Δ Γ p) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → AllLoanClassified c →
      c.HasContractiblePair ∨ HeadElimFires c ∨ LastIntroFires c ∨ ComparisonFires c
  | _, _, .single g, hcl => by
      -- single: HasContractiblePair is False, so an escape must hold from g's class.
      rcases hcl with h | h | h
      · exact Or.inr (Or.inl (headElimFires_single g h))
      · exact Or.inr (Or.inr (Or.inl (lastIntroFires_single g h)))
      · exact Or.inr (Or.inr (Or.inr (cmpFires_single g h)))
  | _, _, .cons g (.single h), hcl => by
      obtain ⟨hg, hh⟩ := hcl
      rcases hg with hg | hg
      · exact Or.inr (Or.inl (headElimFires_cons g (GenChain.single h) hg))
      · -- g is intro or cmp: look at h.
        rcases hh with hh | hh | hh
        · -- h elim: (g,h) contracts (row1 if g intro, row3 if g cmp).
          exact Or.inl (by
            show (g.pairStep? h).isSome = true ∨ (g.pairContractBlk? h).isSome = true
            exact Or.inl (Hadj g h (Or.inl ⟨hg, hh⟩)))
        · -- h intro: last is intro.
          exact Or.inr (Or.inr (Or.inl
            (lastIntroFires_cons g (GenChain.single h) (lastIntroFires_single h hh))))
        · -- h cmp.
          rcases hg with hgi | hgc
          · -- g intro, h cmp: row2 contracts.
            exact Or.inl (by
              show (g.pairStep? h).isSome = true ∨ (g.pairContractBlk? h).isSome = true
              exact Or.inl (Hadj g h (Or.inr ⟨hgi, hh⟩)))
          · -- g cmp, h cmp: comparison run.
            exact Or.inr (Or.inr (Or.inr
              (Hcmp g (GenChain.single h) hgc (cmpFires_single h hh))))
  | _, _, .cons g (.cons h t), hcl => by
      obtain ⟨hg, htail⟩ := hcl
      rcases hg with hg | hg
      · exact Or.inr (Or.inl (headElimFires_cons g (GenChain.cons h t) hg))
      · -- g intro or cmp: recurse on the tail `cons h t`.
        have ih := loanContractionDichotomy Hadj Hcmp (GenChain.cons h t) htail
        rcases ih with ihc | ihe | ihi | ihm
        · -- tail has a contractible pair.
          exact Or.inl (by
            show (g.pairStep? h).isSome = true ∨ (g.pairContractBlk? h).isSome = true
              ∨ (GenChain.cons h t).HasContractiblePair
            exact Or.inr (Or.inr ihc))
        · -- tail head fires elim ⇒ h is elim ⇒ (g,h) contracts.
          have hhelim : ElimElem h := headElim_head h t ihe
          exact Or.inl (by
            show (g.pairStep? h).isSome = true ∨ (g.pairContractBlk? h).isSome = true
              ∨ (GenChain.cons h t).HasContractiblePair
            exact Or.inl (Hadj g h (Or.inl ⟨hg, hhelim⟩)))
        · -- tail's last is intro ⇒ so is this chain's.
          exact Or.inr (Or.inr (Or.inl (lastIntroFires_cons g (GenChain.cons h t) ihi)))
        · -- tail is a comparison run ⇒ h is cmp.
          have hhcmp : CmpElem h := cmp_head h t ihm
          rcases hg with hgi | hgc
          · -- g intro, h cmp: row2 contracts.
            exact Or.inl (by
              show (g.pairStep? h).isSome = true ∨ (g.pairContractBlk? h).isSome = true
                ∨ (GenChain.cons h t).HasContractiblePair
              exact Or.inl (Hadj g h (Or.inr ⟨hgi, hhcmp⟩)))
          · -- g cmp, run extends.
            exact Or.inr (Or.inr (Or.inr (Hcmp g (GenChain.cons h t) hgc ihm)))

/-! # §6 — ⭐ DISCHARGE from core: the per-family fragment coverage IS this dichotomy

  ⭐⭐ The chain-level dichotomy above is **already proven in core**, per family, keyed on
  `AllMutLoanRule`/`AllShrLoanRule`:
    * `GenChain.mutLoanFragment_covered` (`Step/Loans.lean:4930`) —
      `AllMutLoanRule → asMutLoan? ∨ asMutLoanSame? ∨ asMutLoanDeadLeft? ∨ asLoanCancel?`;
    * `GenChain.shrLoanFragment_covered` (`Step/Loans.lean:5531`) — the shr mirror.
  Their proofs use the view-keyed adjacency lemmas `pairStep?_isSome_of_elimRight/introLeft`
  (mut) and `…_of_shrElimRight/shrIntroLeft` (shr), which internally do the per-view
  rule-extraction and call `row1/2/3`/`shrRow1/2/3`.  So `AdjContracts`/`CmpExtends` are
  **discharged in core** — no abstract hypothesis is actually needed for a uniform family.

  Below: the top-level consumption — kill the three terminal/uniform escapes with the
  arm-decline premises, leaving `asLoanCancel?` firing, bridged to `asLoanCancelBlk?`
  (arm-19 serving) via `GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel?`. -/

/-- ✅ **Mut fragment SERVED:** a mut-loan fragment whose comparison/intro/elim chain views
    all decline has a firing loan-cancel scan (`asLoanCancelBlk?`). -/
theorem mutFragmentServed {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b)
    (hall : c.AllMutLoanRule)
    (h14 : (GenChain.asMutLoan? c).isSome = false)
    (h9 : (GenChain.asMutLoanSame? c).isSome = false)
    (h11 : (GenChain.asMutLoanDeadLeft? c).isSome = false) :
    (GenChain.asLoanCancelBlk? c).isSome = true := by
  rcases GenChain.mutLoanFragment_covered c hall with h | h | h | h
  · rw [h] at h14; exact Bool.noConfusion h14
  · rw [h] at h9; exact Bool.noConfusion h9
  · rw [h] at h11; exact Bool.noConfusion h11
  · exact GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel? c h

/-- ✅ **Shr fragment SERVED:** the shared-loan mirror. -/
theorem shrFragmentServed {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b)
    (hall : c.AllShrLoanRule)
    (h14 : (GenChain.asShrLoan? c).isSome = false)
    (h10 : (GenChain.asShrLoanRight? c).isSome = false)
    (h12 : (GenChain.asShrLoanDeadLeft? c).isSome = false) :
    (GenChain.asLoanCancelBlk? c).isSome = true := by
  rcases GenChain.shrLoanFragment_covered c hall with h | h | h | h
  · rw [h] at h14; exact Bool.noConfusion h14
  · rw [h] at h10; exact Bool.noConfusion h10
  · rw [h] at h12; exact Bool.noConfusion h12
  · exact GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel? c h

end Block1LoanContraction
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1LoanContraction.loanContractionDichotomy
#print axioms BorrowCheck.BC.Block1LoanContraction.mutFragmentServed
#print axioms BorrowCheck.BC.Block1LoanContraction.shrFragmentServed
end Audit
