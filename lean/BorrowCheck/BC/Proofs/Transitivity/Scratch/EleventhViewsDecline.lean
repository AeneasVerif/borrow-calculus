/-
  Scratch.EleventhViewsDecline — disjuncts 1–13 of `ViewFires`, individually.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ No shipped file edited.

  `EleventhVerdict` machine-checked disjuncts **14** (`asLoanCancelBlk?`, via
  `not_pairMoves`) and **15** (the `gatedAtClaimedEnd` marker, via
  `not_isGated_e0`).  This module closes **1–13**, each as its own fact, so that
  a reordering or restatement of `GenChain.ViewFires` cannot invalidate them
  wholesale.

  ⚠ Self-contained: `e0`/`e1` are re-inlined rather than imported, because live
  `Scratch` is red on `ModelResidue.lean` and the `EleventhVerdict` olean is not
  built.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

namespace BorrowCheck.BC
namespace EleventhViews

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

section Chain
variable {x y z : Value} {α β : Option Lifetime}
variable (hle : LftLe Γ α β) (hinL : SubtypeT D Δ Γ y z)
variable (hinR : SubtypeT D Δ (Γ.kill α) x y) (hfR : ForgettableT D Δ Γ true x)

/-- Element 0 — the contravariant `Subtype-MutableLoan` comparison. -/
noncomputable abbrev e0 : Gen D Δ Γ .contravariant (.mutLoan β z) (.mutLoan α y) :=
  Gen.base (SubtypeVT.contravariant (SubtypeT.mutLoan rfl rfl hle hinL))

/-- Element 1 — the contravariant `Subtype-MutableLoan-Right` gate, at the TAIL. -/
noncomputable abbrev e1 : Gen D Δ Γ .contravariant (.mutLoan α y) x :=
  Gen.base (SubtypeVT.contravariant (SubtypeT.mutLoanRight rfl rfl hinR hfR))

/-- The eleventh chain. -/
noncomputable abbrev ch : GenChain D Δ Γ .contravariant (.mutLoan β z) x :=
  GenChain.cons (e0 (Γ := Γ) hle hinL) (GenChain.single (e1 (Γ := Γ) hinR hfR))

/-! ## Group A — wrong comparison family (declines for a reason NOT specific to
    this chain: any chain whose elements are loan-family rules declines these). -/

/-- Disjunct 1 — `asBox?`. -/
theorem d01_asBox (hnr : (ch (Γ := Γ) hle hinL hinR hfR).NoRefl) :
    (ch (Γ := Γ) hle hinL hinR hfR).asBox? hnr = none := rfl

/-- Disjunct 2 — `asTuple?`. -/
theorem d02_asTuple (hnr : (ch (Γ := Γ) hle hinL hinR hfR).NoRefl) :
    (ch (Γ := Γ) hle hinL hinR hfR).asTuple? hnr = none := rfl

/-- Disjunct 3 — `asAdtHeader?`. -/
theorem d03_asAdtHeader :
    (ch (Γ := Γ) hle hinL hinR hfR).asAdtHeader? = none := rfl

/-- Disjunct 4 — `asAdtField?`. -/
theorem d04_asAdtField (hD : D.WellFormed) (ctor : Nat) :
    (ch (Γ := Γ) hle hinL hinR hfR).asAdtField? hD ctor = none := rfl

/-- Disjunct 6 — `asShrLoan?`. -/
theorem d06_asShrLoan :
    (ch (Γ := Γ) hle hinL hinR hfR).asShrLoan? = none := rfl

/-- Disjunct 7 — `asMutBorrow?`. -/
theorem d07_asMutBorrow :
    (ch (Γ := Γ) hle hinL hinR hfR).asMutBorrow? = none := rfl

/-- Disjunct 8 — `asShrBorrow?`. -/
theorem d08_asShrBorrow :
    (ch (Γ := Γ) hle hinL hinR hfR).asShrBorrow? = none := rfl

/-! ### ⭐⭐ Element-level decline facts (added by `laneUses`, channel-4 hardening)

`ch` is `.cons e0 (.single e1)` — the **one** chain shape whose `asMutLoanSame?` /
`asShrLoanRight?` run through `GenChain.endReadArm?` / `GenChain.shrEndReadArm?`.  ⛔ Until the
laneLoan §L1 landing those arms answered `none` outright at `contravariant`, so `d09`/`d10`
below depended on `e1` **alone** and a bare `rfl` was an honest record of that.  §L1 gave the
arms real contravariant cases, and from that moment the same two `rfl`s **also** depended on
`e0` — a dependence with **no name reference anywhere**, therefore invisible to every
name-directed search.

⭐ The four facts below pin that dependence to the *element* level, which no arm landing can
move, and let `d09`/`d10` cite it by name. -/

/-- `e0` is a `Subtype-MutableLoan` comparison, not a `-Same` introduction. -/
theorem e0_asMutLoanSameLast :
    (e0 (Γ := Γ) hle hinL).asMutLoanSameLast? = none := rfl

/-- `e1` is the `Subtype-MutableLoan-Right` gate, not a `-Same` introduction. -/
theorem e1_asMutLoanSameLast :
    (e1 (Γ := Γ) hinR hfR).asMutLoanSameLast? = none := rfl

/-- Shared mirror of `e0_asMutLoanSameLast`. -/
theorem e0_asShrLoanRightLast :
    (e0 (Γ := Γ) hle hinL).asShrLoanRightLast? = none := rfl

/-- Shared mirror of `e1_asMutLoanSameLast`. -/
theorem e1_asShrLoanRightLast :
    (e1 (Γ := Γ) hinR hfR).asShrLoanRightLast? = none := rfl

/-- Disjunct 10 — `asShrLoanRight?` (shared mirror; wrong family).

    ⭐ **De-anonymised by `laneUses`** — was `:= rfl`; see the element-level note above. -/
theorem d10_asShrLoanRight :
    (ch (Γ := Γ) hle hinL hinR hfR).asShrLoanRight? = none :=
  GenChain.asShrLoanRight?_cons_single_eq_none _ _
    (e1_asShrLoanRightLast (Γ := Γ) hinR hfR)
    (GenChain.shrEndReadArm?_eq_none_of_head _ _ (e0_asShrLoanRightLast (Γ := Γ) hle hinL))

/-- Disjunct 12 — `asShrLoanDeadLeft?` (shared mirror; wrong family). -/
theorem d12_asShrLoanDeadLeft :
    (ch (Γ := Γ) hle hinL hinR hfR).asShrLoanDeadLeft? = none := rfl

/-! ## Group B — ⚠ declines for a reason SPECIFIC to this chain

These four are the ones that would fire if the dispatch were widened, and they
are the ones to watch: each declines because of the gate, its position, or its
polarity — **not** because the chain is in the wrong family. -/

/-- ⚠ Disjunct 5 — `asMutLoan?`.  The uniform walk needs **every** element to be
    a `Subtype-MutableLoan` comparison.  `e0` **is** one; `e1` is the gate.
    **Declines because of the gate, not the family.** -/
theorem d05_asMutLoan :
    (ch (Γ := Γ) hle hinL hinR hfR).asMutLoan? = none := rfl

/-- ⚠ Disjunct 9 — `asMutLoanSame?`, an **end**-read.  At `contravariant`
    `descMutLoanSame?` reads `Subtype-MutableLoan-Dead-Left` (the swap), and the
    last element is the `mutLoanRight` gate.

    ⛔ **Reason corrected by `laneUses` after the laneLoan §L1 landing.**  The sentence above
    was the *whole* reason until §L1; it is now only **half** of it.  `asMutLoanSame?` on a
    `.cons e0 (.single e1)` chain falls through to `GenChain.endReadArm? e0 e1`, which §L1
    taught to fire at `contravariant`.  ⇒ the decline now needs `e0` to fail
    `asMutLoanSameLast?` as well, and it does (`e0` is a plain `Subtype-MutableLoan`).
    ⭐ Both halves are now cited by name instead of re-derived by `rfl`. -/
theorem d09_asMutLoanSame :
    (ch (Γ := Γ) hle hinL hinR hfR).asMutLoanSame? = none :=
  GenChain.asMutLoanSame?_cons_single_eq_none _ _
    (e1_asMutLoanSameLast (Γ := Γ) hinR hfR)
    (GenChain.endReadArm?_eq_none_of_head _ _ (e0_asMutLoanSameLast (Γ := Γ) hle hinL))

/-- ⚠ Disjunct 11 — `asMutLoanDeadLeft?`, a **first**-read.  At `contravariant`
    `descMutLoanDeadLeft?` reads `Subtype-MutableLoan-Same`, and the first
    element is a plain comparison. -/
theorem d11_asMutLoanDeadLeft :
    (ch (Γ := Γ) hle hinL hinR hfR).asMutLoanDeadLeft? = none := rfl

/-- ⚠⚠ Disjunct 13 — `asMutLoanRight?`.  **This is the view that would claim the
    chain if polarity allowed**: it reads the gate, but `descMutLoanRight?` is
    covariant-only, so it declines at `contravariant`.  **The single most
    important of the thirteen.** -/
theorem d13_asMutLoanRight :
    (ch (Γ := Γ) hle hinL hinR hfR).asMutLoanRight? = none := rfl


/-! ## Aggregation — the bridge to `EleventhVerdict`'s disjuncts 14 and 15

⚠ Deliberately **not** a full `¬ ViewFires`: that would need `not_pairMoves` and
`not_isGated_e0`, which live in the already-merged `EleventhVerdict` whose olean
is not built while `Scratch` is red.  This lemma eliminates 1–13 and hands the
remaining two to those merged results. -/

/-- ✅ **Disjuncts 1–13 are eliminated.**  If any view fires on the eleventh
    chain, it is `asLoanCancelBlk?` (14) or the marker (15) — both already refuted
    in `EleventhVerdict`. -/
theorem viewFires_narrows (hD : D.WellFormed) (ctor : Nat)
    (hnr : (ch (Γ := Γ) hle hinL hinR hfR).NoRefl)
    (h : (ch (Γ := Γ) hle hinL hinR hfR).ViewFires hnr hD ctor) :
    (ch (Γ := Γ) hle hinL hinR hfR).asLoanCancelBlk?.isSome = true ∨
      (ch (Γ := Γ) hle hinL hinR hfR).gatedAtClaimedEnd := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [d01_asBox hle hinL hinR hfR hnr] at h; exact Bool.noConfusion h
  · rw [d02_asTuple hle hinL hinR hfR hnr] at h; exact Bool.noConfusion h
  · rw [d03_asAdtHeader hle hinL hinR hfR] at h; exact Bool.noConfusion h
  · rw [d04_asAdtField hle hinL hinR hfR hD ctor] at h; exact Bool.noConfusion h
  · rw [d05_asMutLoan hle hinL hinR hfR] at h; exact Bool.noConfusion h
  · rw [d06_asShrLoan hle hinL hinR hfR] at h; exact Bool.noConfusion h
  · rw [d07_asMutBorrow hle hinL hinR hfR] at h; exact Bool.noConfusion h
  · rw [d08_asShrBorrow hle hinL hinR hfR] at h; exact Bool.noConfusion h
  · rw [d09_asMutLoanSame hle hinL hinR hfR] at h; exact Bool.noConfusion h
  · rw [d10_asShrLoanRight hle hinL hinR hfR] at h; exact Bool.noConfusion h
  · rw [d11_asMutLoanDeadLeft hle hinL hinR hfR] at h; exact Bool.noConfusion h
  · rw [d12_asShrLoanDeadLeft hle hinL hinR hfR] at h; exact Bool.noConfusion h
  · rw [d13_asMutLoanRight hle hinL hinR hfR] at h; exact Bool.noConfusion h
  · exact Or.inl h
  · exact Or.inr h


/-! ## ⛔⛔ Completing it: disjuncts 14 and 15 directly, and the full refutation

⚠⚠ **Disjunct 14 is the one step still `[I]`.**  `EleventhVerdict.not_pairMoves`
is `[MC]`, but disjunct 14 is `asLoanCancelBlk?.isSome = true`, and going from the
first to the second needs the view's **scan** unfolded.  ⛔ `rfl` does **not**
close `asLoanCancelBlk? = none`: `Gen.pairContract?` wraps its payload in a
`dite` over `Classical.propDecidable` (`Step/Loans.lean:3012`), which blocks
definitional reduction — the same reason `EleventhVerdict.pairContract?_none`
needed a `split` rather than `rfl`.  **Named, not hidden.** -/

/-- ⛔ The head is not gated — so disjunct 15, which at `contravariant` reads the
    HEAD, fails. -/
theorem not_isGated_head : ¬ Gen.IsGated (e0 (Γ := Γ) hle hinL) := by
  intro h
  rcases h with h | h | h | h <;> exact Bool.noConfusion h


/-! ## ⛔⛔ Disjunct 14, closed — and the full refutation

**[D]** `GenChain.asLoanCancelBlk?` on a two-element chain (`Step/Loans.lean:3170-3186`):

```lean
  | _, _, .cons g (.single h) =>
      match g.pairStep? h with
      | none => match g.pairContract? h with
                | none => none
                | some r => some …
      | some r => some …
```

so it is `none` exactly when **both** pair views are.  ⚠ Stated as an
**equation**, not a `match`, so `split` reaches the *function's* match and not
the statement's.

⚠ `Classical.propDecidable` is opaque to `rfl`: `Gen.pairContract?` wraps its
payload in a `dite` over it (`:3012`), so that one needs `split`, both branches.
`Gen.pairStep?` has no such guard and closes by `rfl`. -/

/-- ✅ The pair-step route declines, by `rfl`. -/
theorem pairStep?_none :
    (e0 (Γ := Γ) hle hinL).pairStep? (e1 (Γ := Γ) hinR hfR) = none := rfl

/-- ✅ The contraction route declines — `split` on the classical `dite`, both
    branches. -/
theorem pairContract?_none :
    (e0 (Γ := Γ) hle hinL).pairContract? (e1 (Γ := Γ) hinR hfR) = none := by
  simp only [Gen.pairContract?]
  split
  · rfl
  · rfl

/-- ⛔ **Disjunct 14 — `asLoanCancelBlk?` declines.**  The scan has one pair and
    both routes are closed. -/
theorem pairContractBlk?_none :
    (e0 (Γ := Γ) hle hinL).pairContractBlk? (e1 (Γ := Γ) hinR hfR) = none :=
  -- ⭐ laneShr: `e0` is a `Gen.base`; base-keyed variant, hypotheses unchanged.
  Gen.pairContractBlk?_eq_none_of_noShrBorrow_base _ _
    (pairContract?_none hle hinL hinR hfR)
    (Gen.asShrBorrowF?_eq_none_of_src_ne _
      (by intro _ _ h; exact Value.noConfusion h)) rfl

theorem d14_asLoanCancelBlk :
    (ch (Γ := Γ) hle hinL hinR hfR).asLoanCancelBlk? = none := by
  simp only [GenChain.asLoanCancelBlk?, pairStep?_none hle hinL hinR hfR,
    pairContractBlk?_none hle hinL hinR hfR]

/-- ✅✅✅ **D22 CLOSES R11 — `viewFires` now HOLDS on the eleventh chain.**

    The scan-aware contravariant marker's `asMutLoanRightFirstScan?` disjunct
    fires — the scan finds the tail's `mutLoanRight` gate past the head
    comparison — so `ViewFires`' fifteenth disjunct
    (`gatedAtClaimedEnd = headIsGated ∨ (asMutLoanRightFirstScan? c).isSome`)
    is satisfied even though all fourteen views decline (above) and
    `headIsGated` fails (the head is a comparison).

    ⚠⚠ **This OVERTURNS the former `not_viewFires` refutation of
    `GlobalCoverage.GenChain.viewFires`.**  The eleventh chain *is* the R11
    residue the scan reader was built to cover; `bc-hole11`'s refutation was
    correct against the head-only marker and is superseded by D22.  Flagged for
    reconciliation. -/
theorem viewFires_holds (hD : D.WellFormed) (ctor : Nat)
    (hnr : (ch (Γ := Γ) hle hinL hinR hfR).NoRefl) :
    (ch (Γ := Γ) hle hinL hinR hfR).ViewFires hnr hD ctor := by
  unfold GenChain.ViewFires
  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr (show (GenChain.asMutLoanRightFirstScan?
        (ch (Γ := Γ) hle hinL hinR hfR)).isSome = true from rfl)

end Chain
end EleventhViews
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.EleventhViews.d01_asBox
#print axioms BorrowCheck.BC.EleventhViews.d02_asTuple
#print axioms BorrowCheck.BC.EleventhViews.d03_asAdtHeader
#print axioms BorrowCheck.BC.EleventhViews.d04_asAdtField
#print axioms BorrowCheck.BC.EleventhViews.d05_asMutLoan
#print axioms BorrowCheck.BC.EleventhViews.d06_asShrLoan
#print axioms BorrowCheck.BC.EleventhViews.d07_asMutBorrow
#print axioms BorrowCheck.BC.EleventhViews.d08_asShrBorrow
#print axioms BorrowCheck.BC.EleventhViews.d09_asMutLoanSame
#print axioms BorrowCheck.BC.EleventhViews.d10_asShrLoanRight
#print axioms BorrowCheck.BC.EleventhViews.d11_asMutLoanDeadLeft
#print axioms BorrowCheck.BC.EleventhViews.d12_asShrLoanDeadLeft
#print axioms BorrowCheck.BC.EleventhViews.d13_asMutLoanRight
#print axioms BorrowCheck.BC.EleventhViews.viewFires_narrows
#print axioms BorrowCheck.BC.EleventhViews.not_isGated_head
#print axioms BorrowCheck.BC.EleventhViews.pairStep?_none
#print axioms BorrowCheck.BC.EleventhViews.pairContract?_none
#print axioms BorrowCheck.BC.EleventhViews.d14_asLoanCancelBlk
#print axioms BorrowCheck.BC.EleventhViews.viewFires_holds
end Audit
