/-
  Scratch.Hole11 — HOLE 11 (`gated_cons`) of `Scratch/GlobalCoverage.lean`.

  Additive.  ⛔ **STALE AS OF THE PROMOTION — this module IS now in the shipped `BC`
  closure** (`lake build BC`, via `BC/Proofs/Transitivity.lean` →
  `Scratch/Assembly.lean`).  It stays under `Scratch/` and stays registered in
  `Scratch.lean`, so it is now checked by **both** targets; but it is no longer
  "outside the construction", and a change here can redden `lake build BC`.

   No `sorry`, no `axiom`, no `native_decide`.
  ⛔ `GlobalCoverage.lean` is NOT edited by this file.

  ## What this module settles

  `GlobalCoverage.gated_cons` claims: on `cons g t` at ANY polarity, a gated
  HEAD (`Gen.IsGated g`) makes some chain view fire.  This module proves that
  claim **FALSE at `covariant`**, with a machine-checked counterexample: a
  concrete covariant chain whose head is gated (a `Subtype-MutableBorrow-Dead-
  Right` forget gate, read by `asForgetGate?`) and on which every one of the
  fifteen `ViewFires` disjuncts declines.

  The reason is the front/end map D7 encodes: at `covariant` the forget-gate arms
  read the chain's **LAST** element (`gatedAtClaimedEnd = lastIsGated`), and a
  gated *head* says nothing about the last element.  So a forget gate that is the
  HEAD of a longer chain — with a non-gated last element the pair views cannot
  cancel — is served by no arm.

  ### Why the tail is a `flip`

  A forget gate at `covariant` outputs a borrow/loan/`bot` value, and the ONLY
  *base* successor from such a value is either a comparison the gate CONTRACTS
  with (`asLoanCancel?`, disjunct 14, fires) or an intro/gate the end-reads /
  marker catch (disjuncts 9/10/15).  So a clean 2-element counterexample cannot
  use a `base` tail.  The escape is a **non-`base`** tail: a `flip` element is
  opaque to every element view and to both pair views (`Gen.pairContract?` /
  `Gen.pairStep?` answer `none` on it), so it is caught by nothing — and it is a
  perfectly legal `GenChain.cons` element, since `gated_cons` carries no
  `Normal`/`FlipFree`/`AllElemView` hypothesis.  `EleventhViewsDecline` is the
  sibling refutation of `viewFires` at `contravariant` (gate at the TAIL, head
  not gated); this is the `covariant`, gated-HEAD counterpart.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleGated

namespace BorrowCheck.BC
namespace Hole11

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §1 — the counterexample chain `[gate, flip]` at `covariant`

The head `e0` is a `Subtype-MutableBorrow-Dead-Right` forget gate at `covariant`
(`asForgetGate?` fires, `ForgetBack.lean:229`), so `Gen.IsGated e0` holds.  The
tail is a single `flip` element, opaque to every view.  Universally quantified
over every premise of the gate and over the flipped derivation. -/

section Chain
variable {w τ_p τ_c b_out : Value} {α : Option Lifetime}
variable (hdead : LftDead Γ α) (hfb : ForgettableT D Δ Γ false w)
variable (hpc : Compat D τ_p τ_c) (hc : Compat D w (.mutBorrow α τ_p τ_c))
variable (hinner : SubtypeT D Δ Γ (.mutBorrow α τ_p τ_c) b_out)

/-- Element 0 — the covariant `Subtype-MutableBorrow-Dead-Right` forget gate, at
    the HEAD. -/
noncomputable abbrev e0 : Gen D Δ Γ .covariant w (.mutBorrow α τ_p τ_c) :=
  Gen.base (SubtypeVT.covariant
    (SubtypeT.mutBorrowDeadRight (v₀ := w) (α := α) (τ_p := τ_p) (τ_c := τ_c)
      rfl hdead hfb hpc hc))

/-- Element 1 — a `flip` element, at the TAIL.  Not gated, and opaque to every
    element view and to both pair views. -/
noncomputable abbrev e1 : Gen D Δ Γ .covariant (.mutBorrow α τ_p τ_c) b_out :=
  Gen.flip (Gen.base (SubtypeVT.contravariant hinner))

/-- The covariant counterexample chain: `[gate, flip]`. -/
noncomputable abbrev ch : GenChain D Δ Γ .covariant w b_out :=
  GenChain.cons (e0 (Γ := Γ) hdead hfb hpc hc)
    (GenChain.single (e1 (Γ := Γ) hinner))

/-! # §2 — the head IS gated, the last element is NOT -/

/-- ✅ **The hypothesis of `gated_cons` is satisfied**: the head is a forget
    gate, so `asForgetGate?` fires and `Gen.IsGated (e0)` holds. -/
theorem isGated_head : Gen.IsGated (e0 (Γ := Γ) hdead hfb hpc hc) :=
  Or.inr (Or.inl rfl)

/-- ⛔ **The last element is not gated** — a `flip` element is read by none of
    the four gate views. -/
theorem not_isGated_last : ¬ Gen.IsGated (e1 (Γ := Γ) hinner) := by
  intro h
  rcases h with h | h | h | h <;> exact Bool.noConfusion h

/-! # §3 — every one of the fifteen `ViewFires` disjuncts declines -/

theorem d01_asBox (hnr : (ch (Γ := Γ) hdead hfb hpc hc hinner).NoRefl) :
    (ch (Γ := Γ) hdead hfb hpc hc hinner).asBox? hnr = none := rfl

theorem d02_asTuple (hnr : (ch (Γ := Γ) hdead hfb hpc hc hinner).NoRefl) :
    (ch (Γ := Γ) hdead hfb hpc hc hinner).asTuple? hnr = none := rfl

theorem d03_asAdtHeader :
    (ch (Γ := Γ) hdead hfb hpc hc hinner).asAdtHeader? = none := rfl

theorem d04_asAdtField (hD : D.WellFormed) (ctor : Nat) :
    (ch (Γ := Γ) hdead hfb hpc hc hinner).asAdtField? hD ctor = none := rfl

theorem d05_asMutLoan :
    (ch (Γ := Γ) hdead hfb hpc hc hinner).asMutLoan? = none := rfl

theorem d06_asShrLoan :
    (ch (Γ := Γ) hdead hfb hpc hc hinner).asShrLoan? = none := rfl

/-- ⚠ Disjunct 7 — `asMutBorrow?`.  The uniform walk needs the HEAD to be a
    `Subtype-MutableBorrow` comparison; the head is the forget gate, whose
    `asMutBorrowB?` is `none`. -/
theorem d07_asMutBorrow :
    (ch (Γ := Γ) hdead hfb hpc hc hinner).asMutBorrow? = none := rfl

theorem d08_asShrBorrow :
    (ch (Γ := Γ) hdead hfb hpc hc hinner).asShrBorrow? = none := rfl

/-- ⚠ Disjunct 9 — `asMutLoanSame?`, an end-read: the last element is the `flip`,
    not a `mutLoanSame` intro.

    ⚠ **Reason completed by `laneUses`.**  The sentence above was never the *whole* reason,
    even before the laneLoan §L1 landing: `ch` is `.cons e0 (.single e1)`, so
    `asMutLoanSame?` falls through to `GenChain.endReadArm? e0 e1`, which reads the **front**
    element `e0` — a forget gate, which is not a `mutLoanSame` introduction either.  ⭐ This
    site is at `covariant`, where the arm was always live, so §L1 did **not** change it; it is
    listed here only because it shares the shape of the six sites §L1 did re-base. -/
theorem d09_asMutLoanSame :
    (ch (Γ := Γ) hdead hfb hpc hc hinner).asMutLoanSame? = none := rfl

theorem d10_asShrLoanRight :
    (ch (Γ := Γ) hdead hfb hpc hc hinner).asShrLoanRight? = none := rfl

/-- ⚠ Disjunct 11 — `asMutLoanDeadLeft?`, a first-read: the first element is the
    gate, not a `mutLoanDeadLeft` elimination. -/
theorem d11_asMutLoanDeadLeft :
    (ch (Γ := Γ) hdead hfb hpc hc hinner).asMutLoanDeadLeft? = none := rfl

theorem d12_asShrLoanDeadLeft :
    (ch (Γ := Γ) hdead hfb hpc hc hinner).asShrLoanDeadLeft? = none := rfl

/-- ⚠ Disjunct 13 — `asMutLoanRight?`.  The head gate is a *borrow* forget gate,
    not `mutLoanRight`, and the tail is a `flip`, so the covariant `mutLoanRight`
    view reads nothing. -/
theorem d13_asMutLoanRight :
    (ch (Γ := Γ) hdead hfb hpc hc hinner).asMutLoanRight? = none := rfl

/-! ## Disjunct 14 — `asLoanCancel?`.

The pair `(gate, flip)` admits no local step: `Gen.pairStep?` is `none` by `rfl`
(neither `cancel?` nor `pairRewriteStep?` reads a `flip`), and `Gen.pairContract?`
is `none` by a `split` on its classical `dite` — the `flip` element makes BOTH
branches `none`, so the well-formedness of the chain start is irrelevant. -/

/-- ✅ The pair-step route declines, by `rfl`. -/
theorem pairStep?_none :
    (e0 (Γ := Γ) hdead hfb hpc hc).pairStep? (e1 (Γ := Γ) hinner) = none := rfl

/-- ✅ The contraction route declines — `split` on the classical `dite`; the
    `flip` tail closes both branches. -/
theorem pairContract?_none :
    (e0 (Γ := Γ) hdead hfb hpc hc).pairContract? (e1 (Γ := Γ) hinner) = none := by
  simp only [Gen.pairContract?]
  split
  · rfl
  · rfl

/-- ⛔ Disjunct 14 — `asLoanCancel?` declines: one pair, both routes closed. -/
theorem d14_asLoanCancel :
    (ch (Γ := Γ) hdead hfb hpc hc hinner).asLoanCancel? = none := by
  simp only [GenChain.asLoanCancel?, pairStep?_none hdead hfb hpc hc hinner,
    pairContract?_none hdead hfb hpc hc hinner]

/-- ✅ The block-aware contraction route also declines: the tail reads no shared
    borrow (its source is a `mutBorrow`), so `contractShrBlk?` cannot fire. -/
theorem pairContractBlk?_none :
    (e0 (Γ := Γ) hdead hfb hpc hc).pairContractBlk? (e1 (Γ := Γ) hinner) = none :=
  -- ⭐ laneShr: `e0` is a `base`, so the contravariant row's `0 < declSize`
  -- guard is false and the base-keyed variant applies unchanged.
  Gen.pairContractBlk?_eq_none_of_noShrBorrow_base _ _
    (pairContract?_none hdead hfb hpc hc hinner)
    (Gen.asShrBorrowF?_eq_none_of_src_ne _ (by intro α τ; simp))

/-- ⛔ Disjunct 14 (post block-repoint) — `asLoanCancelBlk?` declines too. -/
theorem d14_asLoanCancelBlk :
    (ch (Γ := Γ) hdead hfb hpc hc hinner).asLoanCancelBlk? = none := by
  simp only [GenChain.asLoanCancelBlk?, pairStep?_none hdead hfb hpc hc hinner,
    pairContractBlk?_none hdead hfb hpc hc hinner]

/-- ⛔⛔ Disjunct 15 — the marker.  At `covariant`,
    `gatedAtClaimedEnd (cons e0 (single e1)) = lastIsGated (single e1)
    = Gen.IsGated e1`, and `e1` is a `flip` — **not gated**. -/
theorem not_gatedAtClaimedEnd :
    ¬ (ch (Γ := Γ) hdead hfb hpc hc hinner).gatedAtClaimedEnd := by
  intro h
  exact not_isGated_last hinner h

/-! # §4 — ⛔⛔⛔ NO VIEW FIRES: `gated_cons` is FALSE at `covariant`

All fifteen disjuncts decline, so `GenChain.ViewFires` fails on `ch` even though
its head is gated.  This is a machine-checked refutation of `gated_cons` as
currently stated (hypothesis `Gen.IsGated g`, conclusion `ViewFires (cons g t)`)
at `p = .covariant`. -/

/-- ⛔⛔⛔ **`gated_cons` is FALSE at `covariant`.**  A concrete covariant chain
    with a gated (forget-gate) HEAD on which no chain view fires. -/
theorem not_viewFires (hD : D.WellFormed) (ctor : Nat)
    (hnr : (ch (Γ := Γ) hdead hfb hpc hc hinner).NoRefl) :
    ¬ (ch (Γ := Γ) hdead hfb hpc hc hinner).ViewFires hnr hD ctor := by
  intro h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [d01_asBox hdead hfb hpc hc hinner hnr] at h; exact Bool.noConfusion h
  · rw [d02_asTuple hdead hfb hpc hc hinner hnr] at h; exact Bool.noConfusion h
  · rw [d03_asAdtHeader hdead hfb hpc hc hinner] at h; exact Bool.noConfusion h
  · rw [d04_asAdtField hdead hfb hpc hc hinner hD ctor] at h
    exact Bool.noConfusion h
  · rw [d05_asMutLoan hdead hfb hpc hc hinner] at h; exact Bool.noConfusion h
  · rw [d06_asShrLoan hdead hfb hpc hc hinner] at h; exact Bool.noConfusion h
  · rw [d07_asMutBorrow hdead hfb hpc hc hinner] at h; exact Bool.noConfusion h
  · rw [d08_asShrBorrow hdead hfb hpc hc hinner] at h; exact Bool.noConfusion h
  · rw [d09_asMutLoanSame hdead hfb hpc hc hinner] at h; exact Bool.noConfusion h
  · rw [d10_asShrLoanRight hdead hfb hpc hc hinner] at h; exact Bool.noConfusion h
  · rw [d11_asMutLoanDeadLeft hdead hfb hpc hc hinner] at h
    exact Bool.noConfusion h
  · rw [d12_asShrLoanDeadLeft hdead hfb hpc hc hinner] at h
    exact Bool.noConfusion h
  · rw [d13_asMutLoanRight hdead hfb hpc hc hinner] at h
    exact Bool.noConfusion h
  · rw [d14_asLoanCancelBlk hdead hfb hpc hc hinner] at h; exact Bool.noConfusion h
  · exact not_gatedAtClaimedEnd hdead hfb hpc hc hinner h

end Chain

/-! # §4.4 — ⛔⛔ the LITERAL extension lemma is FALSE too

The caller `GenChain.viewFires`/`viewFiresA` cannot supply `gatedAtClaimedEnd`
(§5); the promising alternative is the *extension* shape
`Gen.IsGated g ∧ t.ViewFires ⇒ (cons g t).ViewFires`.  As **literally** stated —
with only those two hypotheses — that is ALSO false.  Take the same gate head but
let the `flip` tail wrap a genuine `Subtype-MutableBorrow` comparison
(`b_out = .mutBorrow …`): then `single (flip …)` fires `ViewFires` on its own
(`asMutBorrow?` reads the flipped comparison), while `cons gate (single flip)`
still fires nothing (the head gate blocks the uniform walk, the `flip` blocks the
pair contraction).

⚠ What rescues the extension shape is the hypothesis the caller *does* also hold:
`t.FlipFree`.  A `flip` element has `pushFlip? = some` (`PushFlip.lean:107`), so
`single (flip …)` is **not** `FlipFree`; adding `t.FlipFree` excludes this
witness.  So the caller-suppliable extension lemma must read
`Gen.IsGated g ∧ t.ViewFires ∧ t.FlipFree (∧ start-well-formedness) ⇒
(cons g t).ViewFires`.  See the report for the residual WF obligation. -/

section ChainFires
variable {w τ_p τ_c τ'_p τ'_c : Value} {α β : Option Lifetime}
variable (hdead : LftDead Γ α) (hfb : ForgettableT D Δ Γ false w)
variable (hpc : Compat D τ_p τ_c) (hc : Compat D w (.mutBorrow α τ_p τ_c))
variable (hge : LftGe Γ α β) (hp : SubtypeT D Δ Γ τ'_p τ_p)
variable (hcc : SubtypeT D Δ Γ τ_c τ'_c)

/-- The flipped `Subtype-MutableBorrow` comparison — a `flip` element that, on
    its own, IS read by `asMutBorrow?`. -/
noncomputable abbrev e1c :
    Gen D Δ Γ .covariant (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) :=
  Gen.flip (Gen.base (SubtypeVT.contravariant
    (SubtypeT.mutBorrow (v₀ := .mutBorrow α τ_p τ_c) (v₁ := .mutBorrow β τ'_p τ'_c)
      rfl rfl hge hp hcc)))

/-- ✅ **The flip TAIL fires `ViewFires` on its own**, via disjunct 7
    (`asMutBorrow?` reads the flipped `Subtype-MutableBorrow` comparison). -/
theorem tail_viewFires (hD : D.WellFormed) (ctor : Nat)
    (hnrTail : (GenChain.single (e1c (Γ := Γ) hge hp hcc)).NoRefl) :
    (GenChain.single (e1c (Γ := Γ) hge hp hcc)).ViewFires hnrTail hD ctor := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
  rfl

/-- ⛔⛔ **The literal extension lemma `Gen.IsGated g ∧ t.ViewFires ⇒
    (cons g t).ViewFires` is FALSE.**  All three conjuncts hold here: the head is
    gated, the tail fires `ViewFires`, and the `cons` fires nothing. -/
theorem literal_extension_refuted (hD : D.WellFormed) (ctor : Nat)
    (hnrTail : (GenChain.single (e1c (Γ := Γ) hge hp hcc)).NoRefl)
    (hnr : (GenChain.cons (e0 (Γ := Γ) hdead hfb hpc hc)
      (GenChain.single (e1c (Γ := Γ) hge hp hcc))).NoRefl) :
    Gen.IsGated (e0 (Γ := Γ) hdead hfb hpc hc) ∧
      (GenChain.single (e1c (Γ := Γ) hge hp hcc)).ViewFires hnrTail hD ctor ∧
      ¬ (GenChain.cons (e0 (Γ := Γ) hdead hfb hpc hc)
          (GenChain.single (e1c (Γ := Γ) hge hp hcc))).ViewFires hnr hD ctor :=
  ⟨isGated_head hdead hfb hpc hc,
   tail_viewFires hge hp hcc hD ctor hnrTail,
   -- `e1c` is exactly `e1` at `b_out := .mutBorrow β τ'_p τ'_c` and
   -- `hinner := the mutBorrow comparison`, so the general `not_viewFires` applies.
   not_viewFires hdead hfb hpc hc
     (SubtypeT.mutBorrow (v₀ := .mutBorrow α τ_p τ_c) (v₁ := .mutBorrow β τ'_p τ'_c)
       rfl rfl hge hp hcc) hD ctor hnr⟩

end ChainFires

/-! # §4.5 — ⚠ at INVARIANT the counterexample does NOT port: the hypothesis is
    vacuous

The task calls `gated_cons` false at `covariant` *and* `invariant`.  That is
imprecise: at `invariant` all four gate views' `invariant` arms are `none`
(`SubtypeVT.asForgetGate?`, `asForgetGateFirst?`, `descMutLoanRight?`,
`descMutLoanRightFirst?` each end `| invariant _ _ => exact none`), so
`Gen.IsGated` is **unsatisfiable** on an invariant `base`.  A gated invariant
HEAD does not exist, so there is no invariant counterexample to build; the
invariant gated case is *vacuous* rather than false, and the safe restatement is
`HoleGated.gated_cons_lastGated_inv` (both ends), which the `gatedAtClaimedEnd`
invariant arm `headIsGated ∧ lastIsGated` is designed around. -/

/-- ✅ **`Gen.IsGated` is unsatisfiable on an invariant `base`.**  All four gate
    views decline at `invariant`, so the `covariant` counterexample has no
    invariant analogue: the gated-head hypothesis cannot even be met. -/
theorem inv_base_not_isGated {a b : Value}
    (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b a) :
    ¬ Gen.IsGated (Gen.base (Γ := Γ) (SubtypeVT.invariant h₀ h₁)) := by
  intro h
  rcases h with h | h | h | h <;> exact Bool.noConfusion h

/-- ✅✅ **`Gen.IsGated` is unsatisfiable at `invariant` for EVERY element** —
    `base`, `subst`, `declSub`, `flip`, `both`.  This is the invariant arm of the
    extension lemma: the gated case is discharged by `absurd hg (inv_not_isGated
    rfl g)`.  ⚠ `p` is kept general with `hp : p = .invariant` because `cases g`
    at a fixed `.invariant` fails dependent elimination on `Gen.flip` (indexed by
    `p.reverse`).

    ⛔⛔ **DORMANT-BUG WARNING (relayed from the supervisor).**  This vacuity is
    what makes the invariant arm sound *today*.  `bc-widening` is preparing a
    **widening of invariant `Gen.IsGated`**; the moment invariant `IsGated`
    becomes satisfiable, this lemma is FALSE and the invariant arm needs a real
    proof (the `InvForwardRead` forward-reading route).  A bug is only dormant
    while its premise is unsatisfiable. -/
theorem inv_not_isGated {p : Variance} {a b : Value} (hp : p = .invariant)
    (g : Gen D Δ Γ p a b) : ¬ Gen.IsGated g := by
  intro hgt
  cases g with
  | base h =>
      cases h with
      | covariant _ => exact absurd hp (by decide)
      | contravariant _ => exact absurd hp (by decide)
      | invariant h₀ h₁ => rcases hgt with h | h | h | h <;> exact Bool.noConfusion h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rcases hgt with h | h | h | h <;> exact Bool.noConfusion h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rcases hgt with h | h | h | h <;> exact Bool.noConfusion h
  | flip _ => rcases hgt with h | h | h | h <;> exact Bool.noConfusion h
  | both _ _ => rcases hgt with h | h | h | h <;> exact Bool.noConfusion h

/-! # §5 — the TRUE, caller-suppliable restatement

The counterexample pins down what `gated_cons` must ask for.  Its correct
hypothesis is `(cons g t).gatedAtClaimedEnd` — the gate at the end the arm
actually claims, per polarity (`GenChain.gatedAtClaimedEnd`), which is exactly
disjunct 15 of `ViewFires`.  This is `HoleGated.gated_cons_lastGated_cov` /
`…_inv`, already proved.  ⚠ **But the caller `GenChain.viewFires` holds only
`Gen.IsGated g` for the HEAD**, which at `covariant`/`invariant` does NOT give
`gatedAtClaimedEnd (cons g t)` (that reads the LAST / both ends).  So the
`gatedAtClaimedEnd` restatement, while true, is NOT what the caller can supply
from the quadrichotomy alone; see the report.  The caller-suppliable content of
a gated HEAD is instead the two POSITIVE covariant results below, which need no
marker at all. -/

/-- ✅ **Caller-suppliable, covariant, `mutLoanRight` gate + `Subtype-MutableLoan`
    tail** — fires disjunct 13 (`asMutLoanRight?`) directly, from `Row3`.  This
    is the inhabitable half of §5.5's "covariant head-gated residue" (every other
    reported `gate+comparison` shape is uninhabitable, `GatedSurvivors`). -/
theorem gated_cons_cov_mutLoanRight_cmp
    {a b τ τ' τ'' : Value} {α β : Option Lifetime}
    (hv : a = τ)
    (hsub : SubtypeT D Δ (Γ.kill α) τ τ')
    (hfrg : ForgettableT D Δ Γ true τ)
    (hw' : b = .mutLoan β τ'')
    (hle : LftLe Γ α β)
    (hin : SubtypeT D Δ Γ τ' τ'')
    (hD : D.WellFormed) (ctor : Nat)
    (hnr : (GenChain.cons
      (Gen.base (Γ := Γ) (p := .covariant)
        (.covariant (.mutLoanRight hv rfl hsub hfrg)))
      (GenChain.single (Gen.base (Γ := Γ) (p := .covariant)
        (.covariant (.mutLoan rfl hw' hle hin))))).NoRefl) :
    (GenChain.cons
      (Gen.base (Γ := Γ) (p := .covariant)
        (.covariant (.mutLoanRight hv rfl hsub hfrg)))
      (GenChain.single (Gen.base (Γ := Γ) (p := .covariant)
        (.covariant (.mutLoan rfl hw' hle hin))))).ViewFires hnr hD ctor :=
  HoleGated.gated_cons_gate_cmp hv hsub hfrg hw' hle hin hD ctor hnr

/-- ✅ **Caller-suppliable, covariant, `mutLoanRight` gate + `Subtype-MutableLoan-
    Dead-Left` elimination** — the pair cancels, so disjunct 14
    (`asLoanCancel?`) fires, from `HoleGated.gated_cons_gate_elim`. -/
theorem gated_cons_cov_mutLoanRight_elim
    {a b c : Value} {τ τ' : Value} {α : Option Lifetime}
    (hv : a = τ)
    (hin : SubtypeT D Δ (Γ.kill α) τ τ')
    (hf : ForgettableT D Δ Γ true τ)
    (hd : LftDead Γ α)
    (hin' : SubtypeT D Δ Γ τ' b)
    (t : GenChain D Δ Γ .covariant b c)
    (hD : D.WellFormed) (ctor : Nat)
    (hnr : (GenChain.cons
      (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
        (SubtypeT.mutLoanRight hv rfl hin hf)))
      (GenChain.cons
        (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
          (SubtypeT.mutLoanDeadLeft (α := α) (τ := τ') (τ' := b)
            rfl rfl hd hin'))) t)).NoRefl) :
    (GenChain.cons
      (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
        (SubtypeT.mutLoanRight hv rfl hin hf)))
      (GenChain.cons
        (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
          (SubtypeT.mutLoanDeadLeft (α := α) (τ := τ') (τ' := b)
            rfl rfl hd hin'))) t)).ViewFires hnr hD ctor :=
  HoleGated.gated_cons_gate_elim hv hin hf hd hin' t hD ctor hnr

/-! # §6 — the WF-free EXTENSION cases (for the covariant restatement)

The caller-suppliable restatement is the extension lemma
`Gen.IsGated g ∧ t.ViewFires ∧ t.FlipFree (∧ start-WF) ⇒ (cons g t).ViewFires`,
proved by casing on which disjunct of `t.ViewFires` fires.  The cases where `t`
fires a **recursive** view (end-read d9/d10, `asMutLoanRight?` d13, the marker
d15) extend over ANY covariant head — gated or not, no well-formedness needed —
because those views re-prepend the head as the recursion unwinds.  This lemma
proves exactly those, and is the piece that discharges a forget-gate head
whenever the tail already fires at its claimed end.

⚠ The residual cases — `t` fires a HEAD-reading view (uniform d1–d8, first-read
d11/d12, adt d3/d4) or `asLoanCancel?` d14 — are NOT here: those read the head,
which is now the gate, so they need the `(gate, t-head)` pair to step/contract
(disjunct 13/14) or an endpoint clash (`GatedSurvivors`).  The
`mutBorrow`/`shrBorrow` uniform sub-case needs the chain-start well-formedness
`hwa` that `Assembly.globalCoverageA` already carries. -/

/-- ✅ **WF-free covariant extension for the recursive/scan tail views.**  For any
    covariant head `g`, if the tail `t` fires an end-read (d9/d10),
    `asMutLoanRight?` (d13), `asLoanCancel?` (d14), or the claimed-end marker
    (d15), then `cons g t` fires.  These views re-prepend / re-scan the head as
    the recursion unwinds, so no property of `g` and no well-formedness is
    needed. -/
theorem gated_cons_cov_tail_recursive {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (t : GenChain D Δ Γ .covariant m b)
    (hD : D.WellFormed) (ctor : Nat) (hnr : (GenChain.cons g t).NoRefl)
    (ht : t.asMutLoanSame?.isSome = true ∨ t.asShrLoanRight?.isSome = true ∨
          t.asMutLoanRight?.isSome = true ∨ t.asLoanCancelBlk?.isSome = true ∨
          t.gatedAtClaimedEnd) :
    (GenChain.cons g t).ViewFires hnr hD ctor := by
  rcases ht with h | h | h | h | h
  · exact endRead_cons g t hD ctor hnr (Or.inl h)
  · exact endRead_cons g t hD ctor hnr (Or.inr h)
  · refine HoleGated.viewFires_of_mutLoanRight hnr hD ctor ?_
    cases hx : t.asMutLoanRight? with
    | none => rw [hx] at h; exact absurd h (by simp)
    | some w => simp only [GenChain.asMutLoanRight?, hx]; rfl
  · exact HoleGated.viewFires_of_loanCancelBlk hnr hD ctor
      (GenChain.asLoanCancelBlk?_isSome_cons g t h)
  · -- at `covariant`, `(cons g t).gatedAtClaimedEnd = lastIsGated t
    -- = t.gatedAtClaimedEnd`, so the marker transfers definitionally.
    exact HoleGated.viewFires_of_gatedAtClaimedEnd hnr hD ctor h

/-! # §7 — the borrow-uniform case (needs chain-start well-formedness)

The one case that genuinely needs `a.WellFormed`: a `Subtype-MutableBorrow-Dead-
Right` forget gate at the head, followed by a `Subtype-MutableBorrow` comparison.
The pair CONTRACTS (`SubtypeT.pairContract?`, `Step/Loans.lean:3037`), but only
behind the classical `D.WellFormed ∧ a.WellFormed` guard of `Gen.pairContract?`
(`:3107`).  ⚠ In the induction `viewFiresA`, the chain-start well-formedness is
recovered for the tail by `GenChain.wellFormed_mid` (`SubtypeTGen.lean:513`):
`(g : Gen a m) (t) (hwa : a.WellFormed) ⇒ m.WellFormed`, so `hwa` survives the
recursion. -/

/-- ✅ **The `borrowDeadRight` gate + `mutBorrow` comparison pair contracts**, once
    the classical guard is met with the chain-start well-formedness `hwa`. -/
theorem pairContract_isSome_borrowGate
    {w τ_p τ_c τ'_p τ'_c : Value} {α β : Option Lifetime}
    (hdead : LftDead Γ α) (hfb : ForgettableT D Δ Γ false w)
    (hpc : Compat D τ_p τ_c) (hc : Compat D w (.mutBorrow α τ_p τ_c))
    (hge : LftGe Γ α β) (hp : SubtypeT D Δ Γ τ'_p τ_p) (hcc : SubtypeT D Δ Γ τ_c τ'_c)
    (hD : D.WellFormed) (hwa : w.WellFormed D Δ) :
    (Gen.pairContract?
      (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
        (SubtypeT.mutBorrowDeadRight (v₀ := w) (α := α) (τ_p := τ_p) (τ_c := τ_c)
          rfl hdead hfb hpc hc)))
      (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
        (SubtypeT.mutBorrow (v₀ := .mutBorrow α τ_p τ_c)
          (v₁ := .mutBorrow β τ'_p τ'_c) rfl rfl hge hp hcc)))).isSome = true := by
  simp only [Gen.pairContract?]
  rw [dif_pos ⟨hD, hwa⟩]
  rfl

/-- ✅✅ **Caller-suppliable, covariant, `mutBorrowDeadRight` gate + `Subtype-
    MutableBorrow` comparison** — the pair contracts (using `hwa`), so
    `asLoanCancel?` (disjunct 14) fires.  This is the borrow-uniform case, the
    only one of the extension lemma needing chain-start well-formedness. -/
theorem gated_cons_cov_borrowGate_borrow
    {w τ_p τ_c τ'_p τ'_c c : Value} {α β : Option Lifetime}
    (hdead : LftDead Γ α) (hfb : ForgettableT D Δ Γ false w)
    (hpc : Compat D τ_p τ_c) (hc : Compat D w (.mutBorrow α τ_p τ_c))
    (hge : LftGe Γ α β) (hp : SubtypeT D Δ Γ τ'_p τ_p) (hcc : SubtypeT D Δ Γ τ_c τ'_c)
    (t : GenChain D Δ Γ .covariant (.mutBorrow β τ'_p τ'_c) c)
    (hD : D.WellFormed) (ctor : Nat) (hwa : w.WellFormed D Δ)
    (hnr : (GenChain.cons
      (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
        (SubtypeT.mutBorrowDeadRight (v₀ := w) (α := α) (τ_p := τ_p) (τ_c := τ_c)
          rfl hdead hfb hpc hc)))
      (GenChain.cons
        (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
          (SubtypeT.mutBorrow (v₀ := .mutBorrow α τ_p τ_c)
            (v₁ := .mutBorrow β τ'_p τ'_c) rfl rfl hge hp hcc))) t)).NoRefl) :
    (GenChain.cons
      (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
        (SubtypeT.mutBorrowDeadRight (v₀ := w) (α := α) (τ_p := τ_p) (τ_c := τ_c)
          rfl hdead hfb hpc hc)))
      (GenChain.cons
        (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
          (SubtypeT.mutBorrow (v₀ := .mutBorrow α τ_p τ_c)
            (v₁ := .mutBorrow β τ'_p τ'_c) rfl rfl hge hp hcc))) t)).ViewFires
      hnr hD ctor :=
  HoleGated.viewFires_of_loanCancelBlk hnr hD ctor
    (GlobalCoverage.loanCancel_of_headMoves _ _
      (Or.inr (Gen.pairContractBlk?_isSome_of_pairContract? _ _
        (pairContract_isSome_borrowGate hdead hfb hpc hc hge hp hcc hD hwa))))

end Hole11
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Hole11.isGated_head
#print axioms BorrowCheck.BC.Hole11.not_isGated_last
#print axioms BorrowCheck.BC.Hole11.d01_asBox
#print axioms BorrowCheck.BC.Hole11.d02_asTuple
#print axioms BorrowCheck.BC.Hole11.d03_asAdtHeader
#print axioms BorrowCheck.BC.Hole11.d04_asAdtField
#print axioms BorrowCheck.BC.Hole11.d05_asMutLoan
#print axioms BorrowCheck.BC.Hole11.d06_asShrLoan
#print axioms BorrowCheck.BC.Hole11.d07_asMutBorrow
#print axioms BorrowCheck.BC.Hole11.d08_asShrBorrow
#print axioms BorrowCheck.BC.Hole11.d09_asMutLoanSame
#print axioms BorrowCheck.BC.Hole11.d10_asShrLoanRight
#print axioms BorrowCheck.BC.Hole11.d11_asMutLoanDeadLeft
#print axioms BorrowCheck.BC.Hole11.d12_asShrLoanDeadLeft
#print axioms BorrowCheck.BC.Hole11.d13_asMutLoanRight
#print axioms BorrowCheck.BC.Hole11.pairStep?_none
#print axioms BorrowCheck.BC.Hole11.pairContract?_none
#print axioms BorrowCheck.BC.Hole11.d14_asLoanCancel
#print axioms BorrowCheck.BC.Hole11.not_gatedAtClaimedEnd
#print axioms BorrowCheck.BC.Hole11.not_viewFires
#print axioms BorrowCheck.BC.Hole11.tail_viewFires
#print axioms BorrowCheck.BC.Hole11.literal_extension_refuted
#print axioms BorrowCheck.BC.Hole11.inv_base_not_isGated
#print axioms BorrowCheck.BC.Hole11.inv_not_isGated
#print axioms BorrowCheck.BC.Hole11.gated_cons_cov_mutLoanRight_cmp
#print axioms BorrowCheck.BC.Hole11.gated_cons_cov_mutLoanRight_elim
#print axioms BorrowCheck.BC.Hole11.gated_cons_cov_tail_recursive
#print axioms BorrowCheck.BC.Hole11.pairContract_isSome_borrowGate
#print axioms BorrowCheck.BC.Hole11.gated_cons_cov_borrowGate_borrow
end Audit
