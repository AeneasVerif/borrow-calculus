import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HclassRowsBC
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

/-! # ⛔⛔ Row B's `rec`-free core is FALSE

`Block1HclassRows.CovariantNonIntroCovered` (row B) says: a covariant, gate-free
block state whose head is **not** a loan introduction is already covered.  Its
only positive premise is `Block1Empty.blockView` = `AllElemViewQ`, "every
**element** is read by some element view", and the intended bridge from there to
an arm is `GenChain.ViewFires` — *"the `rec`-free, `hwa`/`hwb`-free core of
dispatch completeness"* (`GlobalCoverage.lean:947`).

This module refutes that bridge on row B's own hypothesis set, with a concrete
two-element chain:

```text
RowBChain = [ subst@mutLoan , mutLoanDeadLeft ]
```

— the W4/W6 refuters **with the loan-intro head removed**, which is exactly what
moves it out of row A and into row B.

⭐ Why this is worth having.  laneScanW's verdict — *"element-view coverage does
not imply arm firing; the arms read specific positions, and several are gated on
chain views requiring whole-chain uniformity"* — was reached on the
contravariant row and stated as a diagnosis.  ⛔ Here it is a **machine-checked
refutation on the covariant row**: all **fifteen** `ViewFires` disjuncts decline
on a chain that satisfies `AllElemViewQ`, `Normal`, `NoRefl`, `¬ AnyGate` and
`¬ HeadIsLoanIntroP`.

⚠⚠ **What this does and does not settle — read before quoting it.**
`¬ ViewFires` is **not** literally `¬ coveredPlusGBL`: `coveredPlusGBL` is a
disjunction of `compose….isSome` obligations, and three of those arms
(`composeForgetGate*`) deliberately have **no** `rec`-free chain view.  On a
gate-free chain those three are the ones excluded by hypothesis, which is why
this is strong evidence — but the arm-level statement needs a `ComposeRec`, and
§3 explains why that is not merely expensive but **circular**.
⇒ Row B is reported **OPEN with its `rec`-free core REFUTED**, not refuted.
-/

namespace BorrowCheck.BC
namespace Block1RowBCore

open Block1HloanClose

/-! ## §1 — the chain, and row B's premises -/

/-- `[subst@mutLoan, mutLoanDeadLeft]` — the W4/W6 family with the head dropped. -/
noncomputable def RowBChain :
    GenChain ReachD ReachΔ ReachΓ .covariant ReachLoan ReachLoan :=
  .cons ReachConcreteBlock (.single ReachDeadElem)

theorem RowBChain_noRefl : RowBChain.NoRefl :=
  ⟨ReachConcreteBlock_noRefl, ReachDeadElem_isRefl⟩

theorem RowBChain_normal : RowBChain.Normal :=
  ⟨ReachConcreteBlock_handOut, ReachDeadElem_handOut⟩

theorem RowBChain_flipFree : RowBChain.FlipFree :=
  ⟨ReachConcreteBlock_noFlip, ReachDeadElem_pushFlip⟩

/-- ⭐ Both elements are read by an element view: the block by `asMutLoanB?`, the
elimination by `asMutLoanDeadLeftFirst?`.  So row B's **only** positive premise
holds. -/
theorem RowBChain_allElemViewQ : RowBChain.AllElemViewQ RowBChain_noRefl := by
  refine ⟨Or.inl ?_, Or.inl ?_⟩
  case refine_1 =>
    exact Or.inr (Or.inr (Or.inr (Or.inl
      (Gen.asMutLoanB?_isSome_of_F _
        (Gen.asMutLoanF?_isSome_of_blk _
          Block1InteriorLoanArm.ReachConcreteBlock_loanView)))))
  case refine_2 =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl (rfl : (ReachDeadElem.asMutLoanDeadLeftFirst?).isSome
        = true))))))))))

theorem RowBChain_gateFree : ¬ RowBChain.AnyGate := by
  intro h
  rcases h with hhead | hlast
  case inl =>
    rw [ReachConcreteBlock_forgetGate] at hhead
    exact Bool.noConfusion hhead
  case inr =>
    change ReachDeadElem.asForgetGate?.isSome = true at hlast
    rw [ReachDeadElem_forgetGate] at hlast
    exact Bool.noConfusion hlast

/-- ⭐ **The head is not a loan introduction** — this is what puts the chain in
row B rather than row A.  A `subst` block is neither an introduction nor a
`mutLoanRight`. -/
theorem RowBChain_not_headIntro : ¬ RowBChain.HeadIsLoanIntroP :=
  not_intro_or_mutLoanRight_of_isBlock ReachConcreteBlock
    ReachConcreteBlock_isBlock

/-! ## §2 — all fifteen chain views decline -/

theorem ReachDead_asBoxB_none :
    ReachDeadElem.asBoxB? ReachDeadElem_isRefl = none := rfl

theorem ReachDead_asTupleB_none :
    ReachDeadElem.asTupleB? ReachDeadElem_isRefl = none := rfl

theorem ReachDead_asAdtHeader_none : ReachDeadElem.asAdtHeader? = none := rfl

theorem ReachDead_asAdtField_none (ctor : Nat) :
    ReachDeadElem.asAdtField? ReachD_wf ctor = none := rfl

theorem ReachDead_asMutBorrowB_none : ReachDeadElem.asMutBorrowB? = none := rfl

theorem ReachDead_asShrBorrowB_none : ReachDeadElem.asShrBorrowB? = none := rfl

theorem ReachDead_asShrLoanDeadLeftFirst_none :
    ReachDeadElem.asShrLoanDeadLeftFirst? = none := rfl

theorem ReachDead_asForgetGateFirst_none :
    ReachDeadElem.asForgetGateFirst? = none := rfl

theorem ReachDead_asMutLoanRightFirst_none :
    ReachDeadElem.asMutLoanRightFirst? = none := rfl

theorem RowBChain_no_box (hnr : RowBChain.NoRefl) :
    RowBChain.asBox? hnr = none := by
  cases hb : ReachConcreteBlock.asBoxB? hnr.1 with
  | none => simp only [RowBChain, GenChain.asBox?, hb, ReachDead_asBoxB_none]
  | some w => simp only [RowBChain, GenChain.asBox?, hb, ReachDead_asBoxB_none]

theorem RowBChain_no_tuple (hnr : RowBChain.NoRefl) :
    RowBChain.asTuple? hnr = none := by
  cases hb : ReachConcreteBlock.asTupleB? hnr.1 with
  | none =>
      simp only [RowBChain, GenChain.asTuple?, hb, ReachDead_asTupleB_none]
  | some w =>
      simp only [RowBChain, GenChain.asTuple?, hb, ReachDead_asTupleB_none]

theorem RowBChain_no_adtHeader : RowBChain.asAdtHeader? = none := by
  cases hb : ReachConcreteBlock.asAdtHeader? with
  | none =>
      simp only [RowBChain, GenChain.asAdtHeader?, hb,
        ReachDead_asAdtHeader_none]
  | some w =>
      simp only [RowBChain, GenChain.asAdtHeader?, hb,
        ReachDead_asAdtHeader_none]

theorem RowBChain_no_adtField (ctor : Nat) :
    RowBChain.asAdtField? ReachD_wf ctor = none := by
  cases hb : ReachConcreteBlock.asAdtField? ReachD_wf ctor with
  | none =>
      simp only [RowBChain, GenChain.asAdtField?, hb,
        ReachDead_asAdtField_none]
  | some w =>
      simp only [RowBChain, GenChain.asAdtField?, hb,
        ReachDead_asAdtField_none]

theorem RowBChain_no_mutLoan : RowBChain.asMutLoan? = none :=
  ReachBlockDeadSuffix_asMutLoan_none

theorem RowBChain_no_shrLoan : RowBChain.asShrLoan? = none :=
  ReachBlockDeadSuffix_asShrLoan_none

theorem RowBChain_no_mutBorrow : RowBChain.asMutBorrow? = none := by
  cases hb : ReachConcreteBlock.asMutBorrowB? with
  | none =>
      simp only [RowBChain, GenChain.asMutBorrow?, hb,
        ReachDead_asMutBorrowB_none]
  | some w =>
      simp only [RowBChain, GenChain.asMutBorrow?, hb,
        ReachDead_asMutBorrowB_none]

theorem RowBChain_no_shrBorrow : RowBChain.asShrBorrow? = none := by
  cases hb : ReachConcreteBlock.asShrBorrowB? with
  | none =>
      simp only [RowBChain, GenChain.asShrBorrow?, hb,
        ReachDead_asShrBorrowB_none]
  | some w =>
      simp only [RowBChain, GenChain.asShrBorrow?, hb,
        ReachDead_asShrBorrowB_none]

theorem ReachDead_asMutLoanSameLast_none :
    ReachDeadElem.asMutLoanSameLast? = none := rfl

theorem ReachDead_asShrLoanRightLast_none :
    ReachDeadElem.asShrLoanRightLast? = none := rfl

theorem RowBChain_no_mutLoanSame : RowBChain.asMutLoanSame? = none :=
  GenChain.asMutLoanSame?_cons_single_eq_none _ _
    ReachDead_asMutLoanSameLast_none
    (GenChain.endReadArm?_eq_none_of_head _ _
      ReachConcreteBlock_noMutLoanSame)

theorem RowBChain_no_shrLoanRight : RowBChain.asShrLoanRight? = none :=
  GenChain.asShrLoanRight?_cons_single_eq_none _ _
    ReachDead_asShrLoanRightLast_none
    (GenChain.shrEndReadArm?_eq_none_of_head _ _
      ReachConcreteBlock_noShrLoanRight)

/-- A `subst` block is not a dead-loan elimination: the first-read views match
only on `base`. -/
theorem asMutLoanDeadLeftFirst_none_of_isBlock {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : Gen.IsBlock g) : g.asMutLoanDeadLeftFirst? = none := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | base _ => exact absurd h id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | flip _ => exact absurd h id
  | both _ _ => exact absurd h id

theorem asShrLoanDeadLeftFirst_none_of_isBlock {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : Gen.IsBlock g) : g.asShrLoanDeadLeftFirst? = none := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | base _ => exact absurd h id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | flip _ => exact absurd h id
  | both _ _ => exact absurd h id

theorem RowBChain_no_mutLoanDeadLeft : RowBChain.asMutLoanDeadLeft? = none := by
  simp only [RowBChain, GenChain.asMutLoanDeadLeft?,
    (asMutLoanDeadLeftFirst_none_of_isBlock _ ReachConcreteBlock_isBlock)]

theorem RowBChain_no_shrLoanDeadLeft : RowBChain.asShrLoanDeadLeft? = none := by
  simp only [RowBChain, GenChain.asShrLoanDeadLeft?,
    (asShrLoanDeadLeftFirst_none_of_isBlock _ ReachConcreteBlock_isBlock)]

theorem RowBChain_no_mutLoanRight : RowBChain.asMutLoanRight? = none := by
  simp only [RowBChain, GenChain.asMutLoanRight?, ReachDead_noMutLoanRight,
    ReachConcreteBlock_noMutLoanRight]

theorem RowBChain_no_loanCancelBlk : RowBChain.asLoanCancelBlk? = none := by
  simp only [RowBChain, GenChain.asLoanCancelBlk?, ReachBlockDead_pairStep_none,
    ReachBlockDead_pairContractBlk_none]

/-- The covariant marker asks for a gated **last** element, and the elimination
is not gated. -/
theorem RowBChain_not_gatedAtClaimedEnd : ¬ RowBChain.gatedAtClaimedEnd := by
  intro h
  change Gen.IsGated ReachDeadElem at h
  rcases h with h1 | h2 | h3 | h4
  case inl =>
    rw [ReachDead_noMutLoanRight] at h1
    exact Bool.noConfusion h1
  case inr.inl =>
    rw [ReachDeadElem_forgetGate] at h2
    exact Bool.noConfusion h2
  case inr.inr.inl =>
    rw [ReachDead_asForgetGateFirst_none] at h3
    exact Bool.noConfusion h3
  case inr.inr.inr =>
    rw [ReachDead_asMutLoanRightFirst_none] at h4
    exact Bool.noConfusion h4

/-- ⛔⭐ **No chain view fires.** -/
theorem RowBChain_not_viewFires (ctor : Nat) :
    ¬ RowBChain.ViewFires RowBChain_noRefl ReachD_wf ctor := by
  intro h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  case inl => rw [RowBChain_no_box RowBChain_noRefl] at h; exact Bool.noConfusion h
  case inr.inl => rw [RowBChain_no_tuple RowBChain_noRefl] at h; exact Bool.noConfusion h
  case inr.inr.inl =>
    rw [RowBChain_no_adtHeader] at h; exact Bool.noConfusion h
  case inr.inr.inr.inl =>
    rw [RowBChain_no_adtField ctor] at h; exact Bool.noConfusion h
  case inr.inr.inr.inr.inl =>
    rw [RowBChain_no_mutLoan] at h; exact Bool.noConfusion h
  case inr.inr.inr.inr.inr.inl =>
    rw [RowBChain_no_shrLoan] at h; exact Bool.noConfusion h
  case inr.inr.inr.inr.inr.inr.inl =>
    rw [RowBChain_no_mutBorrow] at h; exact Bool.noConfusion h
  case inr.inr.inr.inr.inr.inr.inr.inl =>
    rw [RowBChain_no_shrBorrow] at h; exact Bool.noConfusion h
  case inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    rw [RowBChain_no_mutLoanSame] at h; exact Bool.noConfusion h
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    rw [RowBChain_no_shrLoanRight] at h; exact Bool.noConfusion h
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    rw [RowBChain_no_mutLoanDeadLeft] at h; exact Bool.noConfusion h
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    rw [RowBChain_no_shrLoanDeadLeft] at h; exact Bool.noConfusion h
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    rw [RowBChain_no_mutLoanRight] at h; exact Bool.noConfusion h
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    rw [RowBChain_no_loanCancelBlk] at h; exact Bool.noConfusion h
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    exact RowBChain_not_gatedAtClaimedEnd h

/-! ## §3 — the verdict -/

/-- Row B's `rec`-free core, stated exactly. -/
def RowBViewCore : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed) (ctor : Nat)
    {a b : Value} (c : GenChain D Δ Γ .covariant a b) (hnr : c.NoRefl),
    c.Normal → c.AllElemViewQ hnr → ¬ c.AnyGate → ¬ c.HeadIsLoanIntroP →
    c.ViewFires hnr hD ctor

/-- ⛔⛔ **ROW B's `rec`-FREE CORE IS FALSE.**

Every premise is discharged on `RowBChain` and every one of the fifteen chain
views declines.  ⇒ The intended route from `Block1Empty.blockView` to an arm —
`AllElemViewQ` → `ViewFires` → arm — **does not exist** on the covariant row,
and no amount of scanning will produce it. -/
theorem not_RowBViewCore : ¬ RowBViewCore := by
  intro H
  exact RowBChain_not_viewFires 0
    (H ReachD_wf 0 RowBChain RowBChain_noRefl RowBChain_normal
      RowBChain_allElemViewQ RowBChain_gateFree RowBChain_not_headIntro)

/-! ## §4 — ⭐ how far the STATE-level refutation actually gets

⛔ **A correction to this lane's own standing caution.**  Addendum 4/5 of
`report-laneLoanW-prefix-scan.md` recorded state-level refutation as blocked
because `AdmittedState.hw` is *"an equation on `normaliseFullFlip` — a computed
normalisation, not a choice"*.  ⭐ **That is wrong, and the fix already ships:**
`GlobalCoverage.normaliseFullFlip_eq_self` proves normalisation is the identity
on a `Normal`/`NoRefl`/`FlipFree` chain, axiom-clean.

⚠ Its own docstring says *"currently read from source rather than
machine-checked"* and *"Existing work: none found"* — **stale on both counts**;
the theorem directly beneath it has a real proof.  This is the second time today
that an *existence* claim recorded without a check sent a lane down a wrong
path.

Below, `hw` and `hf` are discharged for `RowBChain`, so the residue is exactly
two fields, named in §5. -/

theorem RowBChain_stamps : RowBChain.stamps = [] := by
  have h : RowBChain.nodes = [] := by
    simp only [RowBChain, GenChain.nodes, ReachConcreteBlock_nodes,
      ReachDead_nodes, List.append_nil]
  simp only [GenChain.stamps, h]
  rfl

theorem RowBChain_fresh : RowBChain.Fresh := by
  simp only [GenChain.Fresh, RowBChain_stamps]
  exact List.nodup_nil

/-- ⭐ **`hw` IS CHEAP.**  `AdmittedState`'s normalisation equation, discharged
for this chain in one application. -/
theorem RowBChain_hw :
    ∃ w : Normalised RowBChain,
      GenChain.normaliseFullFlip (RowBChain.decl + 1) RowBChain
        (Nat.lt_succ_self _) = .inr w ∧ w.1 = RowBChain :=
  GlobalCoverage.normaliseFullFlip_eq_self _ ReachConcreteBlock
    (.single ReachDeadElem) _ RowBChain_normal RowBChain_noRefl
    RowBChain_flipFree

/-! ## §5 — ⛔ the exact residue, and why it is CIRCULAR rather than expensive

To turn §3 into `¬ Block1HclassRows.CovariantNonIntroCovered` one must exhibit an
`AdmittedState`.  Of its thirteen fields, eleven are discharged above or are
immediate.  **Two remain:**

1. **`hr : c.Reachable`.**  `RowBChain` runs `ReachLoan → ReachLoan`, while the
   session's reachability parent `ReachParent` runs `ReachAtom → ReachLoan`, and
   `GenChain.Reachable.normalise` requires a parent with the **same endpoints**.
   ⇒ a new endpoint-matched parent is needed.  Cost: real, but finite and of the
   same kind as `ReachRightCancelNormalised`.

2. ⛔⛔ **`recur : ComposeRec D Δ (c.comp₁, c.decl, c.mass)`.**  This is **not** a
   cost problem.  A `ComposeRec` at that measure *is* transitivity below that
   measure — the very statement the development is proving.  So any
   state-level refutation is conditional on a `ComposeRec` whose existence is the
   goal, and a conditional refutation is worthless in exactly the direction that
   matters: if no such `recur` exists, no such `AdmittedState` exists either, and
   the row is vacuously true there.

⇒ ⭐⭐ **State-level obligations in this development are not merely expensive to
refute — they are STRUCTURALLY unrefutable by this route.**  That is why the
`rec`-free core is the right target, and why `GenChain.ViewFires` was designed
`rec`-free in the first place.  §3 refutes the strongest `rec`-free statement of
row B available. -/

/-- ⛔ The honest summary: row B's premises hold on a chain no chain view reads. -/
theorem rowB_premises_without_any_chain_view (ctor : Nat) :
    RowBChain.Normal ∧ RowBChain.AllElemViewQ RowBChain_noRefl ∧
      ¬ RowBChain.AnyGate ∧ ¬ RowBChain.HeadIsLoanIntroP ∧
      RowBChain.Fresh ∧
      ¬ RowBChain.ViewFires RowBChain_noRefl ReachD_wf ctor :=
  ⟨RowBChain_normal, RowBChain_allElemViewQ, RowBChain_gateFree,
   RowBChain_not_headIntro, RowBChain_fresh, RowBChain_not_viewFires ctor⟩

end Block1RowBCore
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1RowBCore.RowBChain_allElemViewQ
#print axioms BorrowCheck.BC.Block1RowBCore.RowBChain_gateFree
#print axioms BorrowCheck.BC.Block1RowBCore.RowBChain_not_headIntro
#print axioms BorrowCheck.BC.Block1RowBCore.RowBChain_not_viewFires
#print axioms BorrowCheck.BC.Block1RowBCore.not_RowBViewCore
#print axioms BorrowCheck.BC.Block1RowBCore.RowBChain_fresh
#print axioms BorrowCheck.BC.Block1RowBCore.RowBChain_hw
#print axioms BorrowCheck.BC.Block1RowBCore.rowB_premises_without_any_chain_view
#print axioms BorrowCheck.BC.GlobalCoverage.normaliseFullFlip_eq_self
end Audit
