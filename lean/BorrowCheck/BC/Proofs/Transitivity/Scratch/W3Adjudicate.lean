/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.W3Adjudicate —
  **a scratch adjudication, not part of the construction.**

  ⚠⚠ **Adjudicating the model's W3 = 1 candidate counterexample:**

      [Gen.base (mutLoan …), Gen.base (mutLoanRight …)] @ contravariant

  reported as *antecedent satisfied, no `composeFuel` arm fires*, and created by
  the fifteenth `HasElemView` widening (`asMutLoanRightFirst?`).

  ⚠ Every claim here is settled **by construction** or by `rfl`.  "`cases` fails"
  is not used as evidence of anything.

  ⚠⚠ **The endpoint exchange is respected throughout**: `SubtypeVT.contravariant`
  takes `SubtypeT D Δ Γ τ' τ` to `SubtypeVT D Δ Γ .contravariant τ τ'`, so for
  `Gen D Δ Γ .contravariant a m` the underlying derivation runs **`m → a`**, and
  for the tail `Gen D Δ Γ .contravariant m b` it runs **`b → m`**.  The chain's
  *derivation* order is therefore the reverse of its *element* order.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import BorrowCheck.BC.Proofs.Transitivity
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ContraPairContract
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ScanDecline
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleGuards

namespace BorrowCheck.BC
namespace W3Adjudicate

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — ITEM 1: is there a lifetime obstruction?  **NO.**

The model has no lifetimes at all, so the first question is whether the
`mutLoan`/`mutLoanRight` pair can be given *consistent* ones.  Reading the two
rules at contravariant, with `m` the shared value:

* head, `SubtypeT.mutLoan : m → a` — needs `LftLe Γ α β` and `SubtypeT Γ τ' τ₁'`;
* tail, `SubtypeT.mutLoanRight : b → m` — needs `SubtypeT (Γ.kill α) b τ'` and
  `ForgettableT Γ true b`.

⚠ **None of these forces a `LftDead`.**  `lftDead_of_forgettable_mutLoan` would
bite only if the `ForgettableT` premise were at `inside = false` **and** its
value were itself a `.mutLoan`; here it is at `inside = true` and its value is
the chain's right endpoint `b`, which is free.  Taking `α = β = none` and
`b = τ' = .lit t` discharges everything with `LftLe.refl`, `SubtypeT.refl` and
the unconditional `ForgettableT.lit`.

**So item 1 does not end the question.  The chain is inhabited — here it is.** -/

/-- The shared value `m`, and the chain's left endpoint `a`. -/
abbrev midV (t : Literal.Ty) : Value := .mutLoan none (.lit t)

/-- **Head element: `Subtype-MutableLoan`, read at contravariant.**
    ⚠ Its underlying derivation runs `m → a`, not `a → m`. -/
noncomputable def w3Head (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) :
    Gen D Δ Γ .contravariant (midV t) (midV t) :=
  Gen.base (SubtypeVT.contravariant
    (SubtypeT.mutLoan (α := none) (β := none) (τ := .lit t) (τ' := .lit t)
      rfl rfl (LftLe.refl rfl) (SubtypeT.refl rfl)))

/-- **Tail element: `Subtype-MutableLoan-Right`, read at contravariant.**
    ⚠ Its underlying derivation runs `b → m`: the loan is *introduced* going
    from `.lit t` up to `.mutLoan none (.lit t)`. -/
noncomputable def w3Tail (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) :
    Gen D Δ Γ .contravariant (midV t) (.lit t) :=
  Gen.base (SubtypeVT.contravariant
    (SubtypeT.mutLoanRight (α := none) (τ := .lit t) (τ' := .lit t)
      rfl rfl (SubtypeT.refl rfl) (ForgettableT.lit rfl)))

/-- ✅ **THE CANDIDATE CHAIN, INHABITED.**  Contravariant, length 2, all-`base`,
    `mutLoan` at the head and `mutLoanRight` at the tail — the model's W3 row,
    with lifetimes that typecheck. -/
noncomputable def w3 (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (t : Literal.Ty) :
    GenChain D Δ Γ .contravariant (midV t) (.lit t) :=
  GenChain.cons (w3Head D Δ Γ t) (GenChain.single (w3Tail D Δ Γ t))

/-! ## §2 — it survives normalisation's two cheap gates

⚠ `Gen.isRefl?` matches on the **rule** constructor `.refl`
(`Step/Normalise.lean:486-494`), not on endpoint equality — so the head's equal
endpoints do **not** make it a reflexivity redex. -/

/-- ✅ Neither element is a reflexivity redex. -/
theorem w3_noRefl (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (t : Literal.Ty) :
    (w3 D Δ Γ t).NoRefl := ⟨rfl, rfl⟩

/-- ✅ It is `Normal`. -/
theorem w3_normal (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (t : Literal.Ty) :
    (w3 D Δ Γ t).Normal := ⟨rfl, rfl⟩

/-- ✅ It is `FlipFree` — no `flip` anywhere. -/
theorem w3_flipFree (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (t : Literal.Ty) :
    (w3 D Δ Γ t).FlipFree := ⟨rfl, rfl⟩

/-! ## §4 — ⚠⚠ REACHABILITY: the contravariant route

⚠ `Reachable.entry` is `.covariant` **literally**, so a contravariant chain must
arrive by a descent.  `GenChain.asMutBorrow?`'s **promise** half is typed
`GenChain D Δ Γ p.reverse τ_p τ'_p` (`Step/Loans.lean:1502`) — so from a
**covariant** parent the promise child is **contravariant**.

⚠⚠ And `SubtypeT.mutBorrow`'s promise premise is `SubtypeT D Δ Γ τ'_p τ_p`,
**already reversed** — which is exactly the shape `SubtypeVT.contravariant`
consumes.  So the two derivations of §1 can be *carried* as the promise premises
of a covariant `Subtype-MutableBorrow` pair. -/

/-- The covariant parent whose **promise** premises are precisely §1's two
    derivations. -/
noncomputable def w3Parent (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) :
    GenChain D Δ Γ .covariant
      (.mutBorrow none (midV t) (.lit t)) (.mutBorrow none (.lit t) (.lit t)) :=
  GenChain.cons
    (Gen.base (SubtypeVT.covariant
      (SubtypeT.mutBorrow (α := none) (β := none)
        (τ_p := midV t) (τ'_p := midV t) (τ_c := .lit t) (τ'_c := .lit t)
        rfl rfl (LftLe.refl rfl)
        (SubtypeT.mutLoan (α := none) (β := none) (τ := .lit t) (τ' := .lit t)
          rfl rfl (LftLe.refl rfl) (SubtypeT.refl rfl))
        (SubtypeT.refl rfl))))
    (GenChain.single (Gen.base (SubtypeVT.covariant
      (SubtypeT.mutBorrow (α := none) (β := none)
        (τ_p := midV t) (τ'_p := .lit t) (τ_c := .lit t) (τ'_c := .lit t)
        rfl rfl (LftLe.refl rfl)
        (SubtypeT.mutLoanRight (α := none) (τ := .lit t) (τ' := .lit t)
          rfl rfl (SubtypeT.refl rfl) (ForgettableT.lit rfl))
        (SubtypeT.refl rfl)))))

/-- ✅ The parent is `Reachable` — two covariant `base`s, so `entry` applies
    directly. -/
theorem w3Parent_reachable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) : (w3Parent D Δ Γ t).Reachable := .entry _ _

/-- ⚠ The mutable-borrow view fires on the parent. -/
theorem w3Parent_asMutBorrow_isSome (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) : (w3Parent D Δ Γ t).asMutBorrow?.isSome = true := rfl

/-- ✅✅ **THE VERDICT ON REACHABILITY.**  The candidate chain **IS** `Reachable`:
    the covariant parent is reachable by `entry`, and `Reachable.mutBorrowPromise`
    hands out its promise half — which is this chain. -/
theorem w3_reachable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) : (w3 D Δ Γ t).Reachable := by
  exact GenChain.Reachable.mutBorrowPromise (w3Parent D Δ Γ t)
    (w3Parent_reachable D Δ Γ t)
    (((w3Parent D Δ Γ t).asMutBorrow?).get (w3Parent_asMutBorrow_isSome D Δ Γ t))
    (Option.get_mem _)

/-! ## §5 — `pairContract?`, via the merged structural lemma

⚠ `rfl` cannot decide `Gen.pairContract?` — it opens with `Classical.propDecidable`.
`ContraPairContract.gen_pairContract?_contra_mutLoan_mutLoanRight_none` settles it
**universally in all premises of both rules**, which covers §1's instance. -/

/-- ✅ The contraction declines this pair. -/
theorem w3_pairContract_none (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) :
    (w3Head D Δ Γ t).pairContract? (w3Tail D Δ Γ t) = none :=
  ContraPairContract.gen_pairContract?_contra_mutLoan_mutLoanRight_none
    rfl rfl (LftLe.refl rfl) (SubtypeT.refl rfl) rfl rfl
    (SubtypeT.refl rfl) (ForgettableT.lit rfl)

/-! ## §6 — `Fresh`, and the segment scan -/

/-- ✅ **`Fresh`** — `GenChain.Fresh c := c.stamps.Nodup`, decided here. -/
theorem w3_fresh (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (t : Literal.Ty) :
    (w3 D Δ Γ t).Fresh := by
  simp [GenChain.Fresh, GenChain.stamps, GenChain.nodes, Gen.nodes,
    SubtypeVT.nodes, DerivSkel.stamps, SubtypeVT.skel, SubtypeT.skel,
    DerivSkel.nodes, SubTag.isUnfold, ForgettableT.skel,
    w3, w3Head, w3Tail]

/-- ✅ **`composeLoanCancel`'s block-aware view declines.**  Via the merged
    `ScanDecline` split of the `Classical.propDecidable` guard: `pairStep?` is
    `none` by `rfl` (§3), `pairContract?` is `none` by §5, and the shared
    endpoint is a `.mutLoan`, not a `.shrBorrow`. -/
theorem w3_asLoanCancelBlk_none (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) :
    GenChain.asLoanCancelBlk? (w3 D Δ Γ t) = none :=
  ScanDecline.asLoanCancelBlk?_cons_single_eq_none _ _ rfl
    (w3_pairContract_none D Δ Γ t) (by simp) (by simp)

/-! ## §3 — the declines, probed by `rfl` (temporary block, replaced by §4) -/

section Probe
variable (D' : DeclCtx) (Δ' : TyVarCtx) (Γ' : LftCtx) (t' : Literal.Ty)
example : (GenChain.asMutLoanRightFirst? (w3 D' Δ' Γ' t')).isSome = false := rfl
example : (GenChain.asMutLoan? (w3 D' Δ' Γ' t')).isSome = false := rfl
example : (GenChain.asMutLoanRight? (w3 D' Δ' Γ' t')).isSome = false := rfl
example : (GenChain.asMutLoanSame? (w3 D' Δ' Γ' t')).isSome = false := rfl
example : (GenChain.asMutLoanDeadLeft? (w3 D' Δ' Γ' t')).isSome = false := rfl
example : (GenChain.asShrLoan? (w3 D' Δ' Γ' t')).isSome = false := rfl
example : (GenChain.asShrLoanRight? (w3 D' Δ' Γ' t')).isSome = false := rfl
example : (GenChain.asShrLoanDeadLeft? (w3 D' Δ' Γ' t')).isSome = false := rfl
example : (GenChain.asMutBorrow? (w3 D' Δ' Γ' t')).isSome = false := rfl
example : (GenChain.asAdtHeader? (w3 D' Δ' Γ' t')).isSome = false := rfl
example : (GenChain.asAdtArg? (w3 D' Δ' Γ' t')).isSome = false := rfl
example : ((w3Head D' Δ' Γ' t').pairStep? (w3Tail D' Δ' Γ' t')).isSome = false := rfl
end Probe

/-! ## §7 — ⚠⚠ THE VERDICT

**The candidate is REAL.**  Machine-checked, all of it:

| obligation | status |
|---|---|
| lifetimes consistent (item 1) | ✅ `w3` — **no obstruction**, `α = β = none` suffices |
| `Normal`, `NoRefl`, `FlipFree` | ✅ by `rfl` |
| **`Reachable`** | ✅ `w3_reachable` — covariant parent by `entry`, then `mutBorrowPromise` |
| **`Fresh`** | ✅ `w3_fresh` |
| `asMutLoanRightFirst?` (HEAD-ONLY view) | ✅ `none` by `rfl` — head is `mutLoan` |
| `asMutLoan?`, `asMutLoanRight?`, +8 more views | ✅ `none` by `rfl` |
| `pairStep?` — the reversed `(mutLoanRight, mutLoan)` lookup | ✅ `none` by `rfl` |
| `pairContract?` | ✅ `w3_pairContract_none` |
| `asLoanCancelBlk?` | ✅ `w3_asLoanCancelBlk_none` |

⚠⚠ **UPDATE (D22-contra landing, §434 Option A).**  This chain WAS a counterexample
under the head-only regime, but is **no longer**: arm 14
(`composeMutLoanRightContra`) was repointed at the SCANNING pair
(`asMutLoanRightFirstScan?` + `mutLoanRightForgetFrontScanWalk?`), which reaches
the `mutLoanRight` gate at the tail.  `arm14_composeMutLoanRightContra_fires`
proves the arm now returns `some` on `w3`.  ⇒ **`w3` is SERVED**; it no longer
demonstrates an uncovered chain. (The head-only view still declines, hence the
row above is retained.) -/



/-! ## §8 — ⚠⚠ ALL EIGHTEEN ARMS, ENUMERATED

⛔⛔ RETIRED — **"ALL EIGHTEEN ARMS" WAS NOT "ALL".**  `composeFuel` dispatches
**nineteen**-way: `composeMutLoanRightInv` sits at position 18, between
`composeForgetGateInv` and `composeLoanCancel`.  The original eighteen theorems covered
arms 1–17 and `composeLoanCancel` only, so §8 did **not** establish that `w3` reaches
the fall-through — one arm was simply unaccounted for.

⭐ **CLOSED by `laneA1`**: `arm18p_composeMutLoanRightInv_none` is stated and proved
below, between arms 17 and `composeLoanCancel`.  The enumeration is now nineteen of
nineteen and the section's claim holds as written.

⛔ **Nothing was renumbered.**  The `Arm n/18` denominators in the docstrings below,
the name `arm18_composeLoanCancel_none` and the `section Eighteen` name are historical
and are deliberately left alone; the added arm is named with a prime (`arm18p…`,
displayed as `18ʹ`), the same convention as `ForgetTotalBudget.lean` §44.1.  ⚠ Never
read a dispatch position off those denominators — read it off `composeFuel`'s `match`
cascade.

⚠ `composeFuel` dispatches on **`w.1`**, the chain `normaliseFullFlip` returns —
not on `c`.  §8.0 shows that on this chain normalisation is the **identity**, so
the witness the cascade actually receives has `w.1 = w3` and the arms below are
stated at exactly that witness.

⚠⚠ **The polarity check the brief asked for, done first:** of the three gates,
`composeForgetGate` and `composeForgetGateInv` open with `cases p` and hit a
literal `| contravariant => exact none` (`SubtypeTCompose.lean:1679, 1727`).  So
**at this chain's polarity they decline without any guard at all** — and
therefore for *every* normalised witness and *every* `rec`.  Only
`composeForgetGateContra` reaches a guard, and that guard is
`GenChain.forgetGateFrontWalk?`, which reads the chain's **first** element via
`Gen.asForgetGateFirst?` — a view that claims only `bot`,
`mutBorrowDeadRight` and `shrBorrowDeadRight`.  This chain's head is a
`Subtype-MutableLoan`. -/

/-- ✅ **§8.0 — normalisation is the identity on `w3`**, so the cascade really
    does dispatch on this chain. -/
theorem w3_normalise_identity (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) :
    ∃ w : Normalised (w3 D Δ Γ t),
      GenChain.normaliseFullFlip ((w3 D Δ Γ t).decl + 1) (w3 D Δ Γ t)
        (Nat.lt_succ_self _) = .inr w ∧ w.1 = w3 D Δ Γ t :=
  ⟨_, rfl, rfl⟩

section Eighteen
variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {t : Literal.Ty}
variable (hD : D.WellFormed)
variable (hwa : (midV t).WellFormed D Δ) (hwb : (Value.lit t).WellFormed D Δ)
variable (hr : (w3 D Δ Γ t).Reachable) (hf : (w3 D Δ Γ t).Fresh)
variable (hp : _root_.BorrowCheck.BC.Normalised (w3 D Δ Γ t))
variable (rec : ComposeRec D Δ ((w3 D Δ Γ t).comp₁, (w3 D Δ Γ t).decl,
  (w3 D Δ Γ t).mass))

/-- ✅ **Arm 1/18 — `composeBox` declines.** -/
theorem arm01_composeBox_none (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) : composeBox hwa hwb (w3 D Δ Γ t) hr hf w rec = none := by
  obtain ⟨v, hv⟩ := w; subst hw; rfl

/-- ✅ **Arm 2/18 — `composeTuple` declines.** -/
theorem arm02_composeTuple_none (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) : composeTuple hwa hwb (w3 D Δ Γ t) hr hf w rec = none := by
  obtain ⟨v, hv⟩ := w; subst hw; rfl

/-- ✅ **Arm 3/18 — `composeAdt` declines.** -/
theorem arm03_composeAdt_none (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) : composeAdt hwa hwb (w3 D Δ Γ t) hr hf w rec = none := by
  obtain ⟨v, hv⟩ := w; subst hw; rfl

/-- ✅ **Arm 4/18 — `composeField` declines.** -/
theorem arm04_composeField_none (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) : composeField hD hwa hwb (w3 D Δ Γ t) hr hf w rec = none := by
  obtain ⟨v, hv⟩ := w; subst hw; rfl

/-- ✅ **Arm 5/18 — `composeMutLoan` declines.** -/
theorem arm05_composeMutLoan_none (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) : composeMutLoan hwa hwb (w3 D Δ Γ t) hr hf w rec = none := by
  obtain ⟨v, hv⟩ := w; subst hw; rfl

/-- ✅ **Arm 6/18 — `composeShrLoan` declines.** -/
theorem arm06_composeShrLoan_none (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) : composeShrLoan hwa hwb (w3 D Δ Γ t) hr hf w rec = none := by
  obtain ⟨v, hv⟩ := w; subst hw; rfl

/-- ✅ **Arm 7/18 — `composeMutBorrow` declines.** -/
theorem arm07_composeMutBorrow_none (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) : composeMutBorrow hwa hwb (w3 D Δ Γ t) hr hf w rec = none := by
  obtain ⟨v, hv⟩ := w; subst hw; rfl

/-- ✅ **Arm 8/18 — `composeShrBorrow` declines.** -/
theorem arm08_composeShrBorrow_none (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) : composeShrBorrow hD hwa (w3 D Δ Γ t) w = none := by
  obtain ⟨v, hv⟩ := w; subst hw; rfl

/-- ✅ **Arm 9/18 — `composeMutLoanSame` declines.** -/
theorem arm09_composeMutLoanSame_none (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) : composeMutLoanSame hwa hwb (w3 D Δ Γ t) hr hf w rec = none := by
  obtain ⟨v, hv⟩ := w; subst hw; rfl

/-- ✅ **Arm 10/18 — `composeShrLoanRight` declines.** -/
theorem arm10_composeShrLoanRight_none (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) : composeShrLoanRight hwa hwb (w3 D Δ Γ t) hr hf w rec = none := by
  obtain ⟨v, hv⟩ := w; subst hw; rfl

/-- ✅ **Arm 11/18 — `composeMutLoanDeadLeft` declines.** -/
theorem arm11_composeMutLoanDeadLeft_none (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) : composeMutLoanDeadLeft hwa hwb (w3 D Δ Γ t) hr hf w rec = none := by
  obtain ⟨v, hv⟩ := w; subst hw; rfl

/-- ✅ **Arm 12/18 — `composeShrLoanDeadLeft` declines.** -/
theorem arm12_composeShrLoanDeadLeft_none (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) : composeShrLoanDeadLeft hwa hwb (w3 D Δ Γ t) hr hf w rec = none := by
  obtain ⟨v, hv⟩ := w; subst hw; rfl

/-- ✅ **Arm 13/18 — `composeMutLoanRight` declines.** -/
theorem arm13_composeMutLoanRight_none (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) : composeMutLoanRight hwa hwb (w3 D Δ Γ t) hr hf w rec = none := by
  obtain ⟨v, hv⟩ := w; subst hw; rfl

/-- ⚠⚠ **Arm 14/18 — `composeMutLoanRightContra` NOW FIRES (D22-contra landing,
    §434 Option A).**  Previously this arm declined on `w3` because it read the
    HEAD-ONLY view `asMutLoanRightFirst?` (and `w3`'s head is a `mutLoan`, not a
    `mutLoanRight`).  Option A repoints the arm at the SCANNING pair
    (`asMutLoanRightFirstScan?` + `mutLoanRightForgetFrontScanWalk?`), which
    reaches the `mutLoanRight` gate at `w3`'s **tail**.  ⇒ `w3` — the `[mutLoan,
    mutLoanRight]` depth-2 shape — is now **served**, so the old
    `arm14_..._none` is intentionally overturned (§9 verdict updated). -/
theorem arm14_composeMutLoanRightContra_fires (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) :
    (composeMutLoanRightContra hwa hwb (w3 D Δ Γ t) hr hf w rec).isSome = true :=
  GlobalCoverage.composeMutLoanRightContra_isSome_of_view_of_walk hwa hwb
    (w3 D Δ Γ t) hr hf w rec (by rw [hw]; rfl) (by rw [hw]; rfl)

/-- ✅ **Arm 15/18 — `composeForgetGate` declines.** -/
theorem arm15_composeForgetGate_none (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) : composeForgetGate hD hwa (w3 D Δ Γ t) w rec = none := by
  obtain ⟨v, hv⟩ := w; subst hw; rfl

/-- ✅ **Arm 16/18 — `composeForgetGateContra` declines.** -/
theorem arm16_composeForgetGateContra_none (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) : composeForgetGateContra hD hwb (w3 D Δ Γ t) w rec = none := by
  obtain ⟨v, hv⟩ := w; subst hw; rfl

/-- ✅ **Arm 17/18 — `composeForgetGateInv` declines.** -/
theorem arm17_composeForgetGateInv_none (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) : composeForgetGateInv hD hwa hwb (w3 D Δ Γ t) w rec = none := by
  obtain ⟨v, hv⟩ := w; subst hw; rfl

/-- ✅ **Arm 18ʹ — `composeMutLoanRightInv` declines.**  ⭐ This is `composeFuel`'s TRUE
    eighteenth arm, sitting between `composeForgetGateInv` and `composeLoanCancel`; it
    was missing from §8's enumeration, which is why the heading's "ALL EIGHTEEN ARMS"
    did not in fact establish that `w3` reaches the fall-through.

    ⛔ The name is primed rather than numbered `18` so that
    `arm18_composeLoanCancel_none` below keeps its historical name — nothing in this
    file is renumbered (`laneA1`; same convention as `ForgetTotalBudget.lean` §44.1).

    ⚠ RULE 65 — the reason it declines is read off the arm, not guessed from a view:
    `composeMutLoanRightInv` opens with `cases p` and has a literal
    `| contravariant => exact none`, and `w3 : GenChain D Δ Γ .contravariant …`.  So it
    declines by **variance alone**, for every `rec`, every budget and every normalised
    witness — no guard is consulted at all, exactly as for arms 13, 15 and 17. -/
theorem arm18p_composeMutLoanRightInv_none (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) :
    composeMutLoanRightInv hD hwa hwb (w3 D Δ Γ t) hr hf w rec = none := by
  obtain ⟨v, hv⟩ := w; subst hw; rfl

/-- ⚠ The shipped segment scan declines.  `rfl` cannot decide this — `pairContract?`
    opens with `Classical.propDecidable` — so `pairStep?` goes by `rfl` and
    `pairContract?` by §5's universal lemma. -/
theorem w3_asLoanCancel_none :
    GenChain.asLoanCancel? (w3 D Δ Γ t) = none := by
  simp only [w3, GenChain.asLoanCancel?,
    show (w3Head D Δ Γ t).pairStep? (w3Tail D Δ Γ t) = none from rfl,
    w3_pairContract_none]

/-- ✅ **Arm 18/18 — `composeLoanCancel` declines.** -/
theorem arm18_composeLoanCancel_none (w : Normalised (w3 D Δ Γ t))
    (hw : w.1 = w3 D Δ Γ t) : composeLoanCancel hwa hwb (w3 D Δ Γ t) hr hf w rec = none := by
  obtain ⟨v, hv⟩ := w; subst hw
  simp only [composeLoanCancel]
  split
  · rfl
  · rename_i _ hlc
    rw [w3_asLoanCancelBlk_none] at hlc
    exact absurd hlc (by simp)

end Eighteen

/-! ## §9 — the consequence for `ViewFires`

⚠⚠ **UPDATED (D22-contra landing).**  This section previously argued `w3` was a
second uncovered `Reachable ∧ Fresh` chain.  With arm 14 repointed to the
scanning pair (§434 Option A), **`w3` is now served** by
`composeMutLoanRightContra` (`arm14_composeMutLoanRightContra_fires`).  The §B
eleventh chain is a separate matter and unaffected by this landing. -/

section Audit
#print axioms BorrowCheck.BC.W3Adjudicate.w3
#print axioms BorrowCheck.BC.W3Adjudicate.w3_noRefl
#print axioms BorrowCheck.BC.W3Adjudicate.w3_normal
#print axioms BorrowCheck.BC.W3Adjudicate.w3_flipFree
#print axioms BorrowCheck.BC.W3Adjudicate.w3Parent
#print axioms BorrowCheck.BC.W3Adjudicate.w3Parent_reachable
#print axioms BorrowCheck.BC.W3Adjudicate.w3Parent_asMutBorrow_isSome
#print axioms BorrowCheck.BC.W3Adjudicate.w3_reachable
#print axioms BorrowCheck.BC.W3Adjudicate.w3_pairContract_none
#print axioms BorrowCheck.BC.W3Adjudicate.w3_fresh
#print axioms BorrowCheck.BC.W3Adjudicate.w3_asLoanCancelBlk_none
#print axioms BorrowCheck.BC.W3Adjudicate.w3_normalise_identity
#print axioms BorrowCheck.BC.W3Adjudicate.w3_asLoanCancel_none
#print axioms BorrowCheck.BC.W3Adjudicate.arm01_composeBox_none
#print axioms BorrowCheck.BC.W3Adjudicate.arm02_composeTuple_none
#print axioms BorrowCheck.BC.W3Adjudicate.arm03_composeAdt_none
#print axioms BorrowCheck.BC.W3Adjudicate.arm04_composeField_none
#print axioms BorrowCheck.BC.W3Adjudicate.arm05_composeMutLoan_none
#print axioms BorrowCheck.BC.W3Adjudicate.arm06_composeShrLoan_none
#print axioms BorrowCheck.BC.W3Adjudicate.arm07_composeMutBorrow_none
#print axioms BorrowCheck.BC.W3Adjudicate.arm08_composeShrBorrow_none
#print axioms BorrowCheck.BC.W3Adjudicate.arm09_composeMutLoanSame_none
#print axioms BorrowCheck.BC.W3Adjudicate.arm10_composeShrLoanRight_none
#print axioms BorrowCheck.BC.W3Adjudicate.arm11_composeMutLoanDeadLeft_none
#print axioms BorrowCheck.BC.W3Adjudicate.arm12_composeShrLoanDeadLeft_none
#print axioms BorrowCheck.BC.W3Adjudicate.arm13_composeMutLoanRight_none
#print axioms BorrowCheck.BC.W3Adjudicate.arm14_composeMutLoanRightContra_fires
#print axioms BorrowCheck.BC.W3Adjudicate.arm15_composeForgetGate_none
#print axioms BorrowCheck.BC.W3Adjudicate.arm16_composeForgetGateContra_none
#print axioms BorrowCheck.BC.W3Adjudicate.arm17_composeForgetGateInv_none
#print axioms BorrowCheck.BC.W3Adjudicate.arm18p_composeMutLoanRightInv_none
#print axioms BorrowCheck.BC.W3Adjudicate.arm18_composeLoanCancel_none
end Audit

end W3Adjudicate
end BorrowCheck.BC

