import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1RowBFromGlobal
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HloanW6Refute
import BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantRemeasureStranded

/-! # ⭐⭐ Row B's `Intro` clause — settling the prefixed-witness question

`Block1RowBFromGlobal` §2c proved, by an **iff**, that
`Block1RowBFromGlobal.CovariantNonIntroNoStrandedIntro` reduces to
`NoStrandedIntro` of the **tail** — a chain-scoped statement its head-scoped
hypothesis does not constrain.  It left one question open: can a witness be
built by **prefixing** a known refuter with a non-introduction element?

## ⭐ STEP 1 ANSWERED FROM THE EXISTING 37 CONSTRUCTORS — no new one is needed

⛔ My earlier note *"`Reachable.entry` builds exactly two-element chains, so a
prefixed witness needs a different constructor"* was **right about `entry` and
wrong about the conclusion**.  `GenChain.Reachable.normalise`
(`SubtypeTReachable.lean:82`) takes a reachable parent and **any** `Normalised`
chain over it — same endpoints, `MLe`-below — and imposes **no length bound**.
⭐ This lane's own three-element witnesses (`Block1HloanClose.ReachCancelChain`,
`.ReachRightCancelChain`) were built exactly that way.

⇒ **no `SubtypeTReachable.lean` edit, no new constructor, no impact list** — the
`Reachable` arity stays at **37** and the five exhaustive inductions and 76
referencing files are untouched.

⭐ The measure is what makes it free: `ReachParent` carries a `subst` block, so
its `decl` is positive, and an **all-`base`** chain has `decl = 0`.  `MLe`'s
second component then drops **strictly**, so the third (`mass`) is unconstrained
and no size bookkeeping is needed at all.
-/

namespace BorrowCheck.BC
namespace Block1RowBStrand

open Block1HloanClose

/-! ## §1 — the two new elements -/

/-- A **tuple congruence** on `ReachAtom`, all three components reflexivity.
⭐ Not an introduction, not a block, not a gate, and — because `Gen.isRefl?`
matches only a literal `SubtypeT.refl` — **not a reflexivity element** either. -/
def StrandHeadDeriv : SubtypeT ReachD ReachΔ ReachΓ ReachAtom ReachAtom :=
  .tuple (τs := [ReachLeaf, ReachLeaf, ReachLeaf])
    (τs' := [ReachLeaf, ReachLeaf, ReachLeaf]) rfl rfl rfl
    -- ⭐ No case split is needed, and that matters: the goal's two sides are the
    -- SAME term, so one `refl` serves every index.  ⚠ A `rcases` on
    -- `i = 0 ∨ i = 1 ∨ i = 2` would fail here — `Or.casesOn` cannot eliminate
    -- into the `Type`-valued `SubtypeT` (the trap `ReachAtomForget` documents).
    (fun _ _ => SubtypeT.refl rfl)

noncomputable def StrandHead :
    Gen ReachD ReachΔ ReachΓ .covariant ReachAtom ReachAtom :=
  .base (.covariant StrandHeadDeriv)

/-- The loan introduction, as a plain `base` (not the ADT-field one). -/
noncomputable def StrandIntro :
    Gen ReachD ReachΔ ReachΓ .covariant ReachAtom ReachLoan :=
  .base (.covariant ReachIntroDeriv)

/-- `Subtype-MutableLoan-Right` from `ReachLoan` to `ReachLoan`: the inner
comparison is the dead-loan elimination, and the forgettability premise is the
loan's own. -/
def StrandRightDeriv : SubtypeT ReachD ReachΔ ReachΓ ReachLoan ReachLoan :=
  .mutLoanRight (α := none) (τ := ReachLoan) (τ' := ReachAtom) rfl rfl
    (.mutLoanDeadLeft (α := none) (τ := ReachAtom) rfl rfl
      .empty (.refl rfl))
    (.mutLoan rfl ReachAtomForget (Or.inl rfl))

noncomputable def StrandRight :
    Gen ReachD ReachΔ ReachΓ .covariant ReachLoan ReachLoan :=
  .base (.covariant StrandRightDeriv)

/-- ⭐ **The witness**: `[tuple-congruence, mutLoanSame-intro, mutLoanRight]`.
The head is **not** a loan introduction, so it is inside row B's domain; the
**tail** is `StrandedIntroRefuted.wChainGF`'s shape, so the stranding survives. -/
noncomputable def StrandChain :
    GenChain ReachD ReachΔ ReachΓ .covariant ReachAtom ReachLoan :=
  .cons StrandHead (.cons StrandIntro (.single StrandRight))

/-! ## §2 — the element facts (all `base`, so all cheap) -/

theorem StrandHead_handOut : StrandHead.handOut? = none := rfl
theorem StrandHead_isRefl : StrandHead.isRefl? = none := rfl
theorem StrandHead_pushFlip : StrandHead.pushFlip? = none := rfl
theorem StrandIntro_handOut : StrandIntro.handOut? = none := rfl
theorem StrandIntro_isRefl : StrandIntro.isRefl? = none := rfl
theorem StrandIntro_pushFlip : StrandIntro.pushFlip? = none := rfl
theorem StrandRight_handOut : StrandRight.handOut? = none := rfl
theorem StrandRight_isRefl : StrandRight.isRefl? = none := rfl
theorem StrandRight_pushFlip : StrandRight.pushFlip? = none := rfl

theorem StrandChain_normal : StrandChain.Normal :=
  ⟨StrandHead_handOut, StrandIntro_handOut, StrandRight_handOut⟩

theorem StrandChain_noRefl : StrandChain.NoRefl :=
  ⟨StrandHead_isRefl, StrandIntro_isRefl, StrandRight_isRefl⟩

theorem StrandChain_flipFree : StrandChain.FlipFree :=
  ⟨StrandHead_pushFlip, StrandIntro_pushFlip, StrandRight_pushFlip⟩

theorem StrandHead_nodes : StrandHead.nodes = [] := by
  simp [StrandHead, Gen.nodes, SubtypeVT.nodes, SubtypeVT.skel, StrandHeadDeriv,
    SubtypeT.skel, DerivSkel.nodes, SubTag.isUnfold, listUpTo]

theorem StrandIntro_nodes : StrandIntro.nodes = [] := by
  simp [StrandIntro, Gen.nodes, SubtypeVT.nodes, SubtypeVT.skel, ReachIntroDeriv,
    SubtypeT.skel, DerivSkel.nodes, SubTag.isUnfold]

theorem StrandRight_nodes : StrandRight.nodes = [] := by
  simp [StrandRight, Gen.nodes, SubtypeVT.nodes, SubtypeVT.skel, StrandRightDeriv,
    ReachAtomForget, SubtypeT.skel, ForgettableT.skel, DerivSkel.nodes,
    SubTag.isUnfold, listUpTo]

theorem StrandChain_nodes : StrandChain.nodes = [] := by
  simp [StrandChain, GenChain.nodes, StrandHead_nodes, StrandIntro_nodes,
    StrandRight_nodes]

theorem StrandHead_npromo : StrandHead.npromoAt = 0 := by
  simp [StrandHead, Gen.npromoAt, SubtypeVT.npromo, SubtypeT.npromo,
    StrandHeadDeriv, sumUpTo]

theorem StrandIntro_npromo : StrandIntro.npromoAt = 0 := by
  simp [StrandIntro, Gen.npromoAt, SubtypeVT.npromo, SubtypeT.npromo,
    ReachIntroDeriv]

theorem StrandRight_npromo : StrandRight.npromoAt = 0 := by
  simp [StrandRight, Gen.npromoAt, SubtypeVT.npromo, SubtypeT.npromo,
    StrandRightDeriv, ReachAtomForget, ForgettableT.npromo, sumUpTo]

theorem StrandChain_declSize : StrandChain.decl = 0 := rfl

/-! ## §3 — reachability, by `ReachCancelChain`'s own route -/

theorem StrandHead_declSize : StrandHead.declSize = 0 := rfl
theorem StrandIntro_declSize : StrandIntro.declSize = 0 := rfl
theorem StrandRight_declSize : StrandRight.declSize = 0 := rfl

/-- ⭐ `MLe` is **free** here: the chain is all-`base`, so its `decl` is `0`,
while `ReachParent` carries a `subst` block and has `decl = ReachBlockDeclSize`.
The second component drops strictly, so `mass` is never compared. -/
theorem StrandChain_mle_parent :
    MLe StrandChain.measure ReachParent.measure := by
  rw [ReachParent_measure_eq_simple]
  simp only [MLe, StrandChain, ReachSimpleParent, GenChain.measure,
    GenChain.npromoAt, GenChain.decl, GenChain.mass]
  rw [ReachBornBlock_decl, StrandHead_npromo, StrandIntro_npromo,
    StrandRight_npromo, StrandHead_declSize, StrandIntro_declSize,
    StrandRight_declSize]
  have hpos : 0 < ReachBlockDeclSize := by
    simp only [ReachBlockDeclSize, Value.mutLoan.sizeOf_spec]
    omega
  exact ⟨by omega, Or.inl (by omega)⟩

theorem StrandChain_roots_covered :
    ∀ s ∈ StrandChain.roots, Roots.Covers ReachParent.roots s := by
  intro s hs
  apply Roots.Covers.of_npromo_zero
  have hle := Roots.npromo_le_of_mem hs
  rw [GenChain.npromo_roots, StrandChain_nodes] at hle
  simp only [List.length_nil] at hle
  omega

theorem StrandChain_nodes_subperm :
    StrandChain.nodes.Subperm ReachParent.nodes := by
  rw [StrandChain_nodes]; simp

/-- All three elements are `base`, so every constructor-set invariant holds. -/
theorem StrandChain_allUses (S : GenKinds) (_ : ReachParent.AllUses S) :
    StrandChain.AllUses S := ⟨trivial, trivial, trivial⟩

noncomputable def StrandNormalised : Normalised ReachParent :=
  ⟨StrandChain, StrandChain_mle_parent, StrandChain_normal, StrandChain_noRefl,
    StrandChain_roots_covered, StrandChain_nodes_subperm, StrandChain_flipFree,
    StrandChain_allUses⟩

/-- ⭐⭐ **The witness is `Reachable`** — by `GenChain.Reachable.normalise`, one of
the existing **37** constructors.  ⛔ **No new constructor, no
`SubtypeTReachable.lean` edit, no impact list.** -/
theorem StrandChain_reachable : StrandChain.Reachable :=
  GenChain.Reachable.normalise ReachParent ReachParent_reachable StrandNormalised

/-! ## §4 — ⭐⭐⭐ the two facts that make it a refuter -/

/-- ✅ **The head is NOT a loan introduction** — so the chain is squarely inside
row B's domain, unlike `StrandedIntroRefuted.wChain` / `.wChainGF`. -/
theorem StrandChain_not_headIntro : ¬ StrandChain.HeadIsLoanIntroP := by
  rintro ((h | h) | h) <;>
    simp only [StrandHead, Gen.asMutLoanSameLast?,
      Gen.asShrLoanRightLast?, Gen.asMutLoanRightLast?,
      SubtypeVT.descMutLoanSame?, SubtypeVT.descShrLoanRight?,
      SubtypeVT.descMutLoanRight?, StrandHeadDeriv, Option.map_none,
      Option.isSome_none, Bool.false_eq_true] at h

theorem StrandIntro_isIntro : Gen.IsIntro StrandIntro :=
  Or.inl (by
    simp [StrandIntro, Gen.asMutLoanSameLast?, SubtypeVT.descMutLoanSame?,
      ReachIntroDeriv])

theorem not_StrandHeadMoves :
    ¬ GenChain.headMoves StrandIntro (GenChain.single StrandRight) := by
  have hstep : StrandIntro.pairStep? StrandRight = none := rfl
  have hcontr : StrandIntro.pairContractBlk? StrandRight = none := by
    apply Gen.pairContractBlk?_eq_none_of_noShrBorrow_base
    · simp only [Gen.pairContract?]; split <;> rfl
    · rfl
    · rfl
  simp only [GenChain.headMoves, Gen.PairMovesBlk, hstep, hcontr,
    Option.isSome_none, Bool.false_eq_true, or_self, not_false_eq_true]

/-- ⛔⛔ **THE STRANDING SURVIVES THE PREFIX.**  The introduction sits at depth 1,
where row B's head-scoped hypothesis cannot reach it. -/
theorem StrandChain_not_noStrandedIntro : ¬ StrandChain.NoStrandedIntro := by
  intro hns
  obtain ⟨-, htail⟩ := hns
  obtain ⟨himp, -⟩ := htail
  rcases himp StrandIntro_isIntro with h | h | h
  case inl =>
    rcases h with h | h <;>
      simp only [StrandRight, Gen.asMutLoanSameLast?, Gen.asShrLoanRightLast?,
        SubtypeVT.descMutLoanSame?, SubtypeVT.descShrLoanRight?,
        StrandRightDeriv, Option.map_none, Option.isSome_none,
        Bool.false_eq_true] at h
  case inr.inl => exact absurd h not_StrandHeadMoves
  case inr.inr => exact h.2

/-! ## §5 — ⛔⛔ THE VERDICT -/

/-- The **chain-level** form of row B's `Intro` clause: every covariant,
reachable, normal, reflexivity-free chain with a non-introduction head has no
stranded introduction. -/
def CovariantNonIntroNoStrandedIntroChain : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b),
    c.Reachable → c.Normal → c.NoRefl → ¬ c.HeadIsLoanIntroP →
    c.NoStrandedIntro

/-- ⛔⛔ **IT IS FALSE.**  `StrandChain = [tuple-congruence, mutLoanSame-intro,
mutLoanRight]` is `Reachable`, `Normal`, `NoRefl`, has a **non-introduction
head** — so row B's own hypothesis does **not** exclude it — and still strands its
introduction, at depth 1.

⭐ This is the machine-checked confirmation of `Block1RowBFromGlobal`'s §2c
`iff`: the head-scoped hypothesis reaches depth 0 only, and the counterexample
lives one step further in. -/
theorem not_covariantNonIntroNoStrandedIntroChain :
    ¬ CovariantNonIntroNoStrandedIntroChain := by
  intro H
  exact StrandChain_not_noStrandedIntro
    (H StrandChain StrandChain_reachable StrandChain_normal StrandChain_noRefl
      StrandChain_not_headIntro)

/-- ⭐ The four facts in one statement, for citation. -/
theorem StrandChain_refutes :
    StrandChain.Reachable ∧ StrandChain.Normal ∧ StrandChain.NoRefl ∧
      ¬ StrandChain.HeadIsLoanIntroP ∧ ¬ StrandChain.NoStrandedIntro :=
  ⟨StrandChain_reachable, StrandChain_normal, StrandChain_noRefl,
    StrandChain_not_headIntro, StrandChain_not_noStrandedIntro⟩

/-! ## §6 — ⛔⛔ DOES `Fresh` EXCLUDE THE WITNESS?  **NO.**  DOES `hw`?  **NO.**

The supervisor's ruling narrowed the restatement to `AdmittedState`'s three extra
fields — `Fresh`, `hw`, `recur` — with `recur` **excluded as circular**.  Both
survivors are settled here, and both settle the wrong way. -/

/-- ⛔ **`StrandChain` IS `Fresh`.**  `GenChain.Fresh` is `c.stamps.Nodup`
(`SubtypeTNodes.lean:1434`) and `stamps = DerivSkel.stamps c.nodes`; the chain is
all-`base` with empty `nodes`, so its stamp list is `[]`, which is `Nodup`
vacuously.

⇒ **`Fresh` does not exclude the witness**, and restating row B's `Intro` clause
against `Fresh` would not save it. -/
theorem StrandChain_fresh : StrandChain.Fresh := by
  simp only [GenChain.Fresh, GenChain.stamps, StrandChain_nodes,
    DerivSkel.stamps]
  exact List.nodup_nil

/-- ⛔⛔ **…and `hw` does not exclude it either.**  `AdmittedState.hw` demands the
normalisation witness be normalisation's **own output**; `StrandChain` is
`Normal`, `NoRefl` and `FlipFree`, so `GlobalCoverage.normaliseFullFlip_eq_self`
returns it **verbatim**.

⇒ every field of an `AdmittedState` over `StrandChain` is dischargeable **except
`recur`**. -/
theorem StrandChain_normalisation :
    ∃ w : Normalised StrandChain,
      GenChain.normaliseFullFlip (StrandChain.decl + 1) StrandChain
        (Nat.lt_succ_self _) = .inr w ∧ w.1 = StrandChain :=
  GlobalCoverage.normaliseFullFlip_eq_self _ StrandHead
    (GenChain.cons StrandIntro (GenChain.single StrandRight))
    (Nat.lt_succ_self _) StrandChain_normal StrandChain_noRefl
    StrandChain_flipFree

/-- ⭐⭐ **THE VERDICT IN ONE STATEMENT.**  Everything an `AdmittedState` over
`StrandChain` needs, except the recursion — together with the two facts that make
it a refuter of row B's `Intro` clause. -/
theorem StrandChain_admits_all_but_recur :
    StrandChain.Reachable ∧ StrandChain.Fresh ∧
      (∃ w : Normalised StrandChain,
        GenChain.normaliseFullFlip (StrandChain.decl + 1) StrandChain
          (Nat.lt_succ_self _) = .inr w ∧ w.1 = StrandChain) ∧
      ¬ StrandChain.HeadIsLoanIntroP ∧ ¬ StrandChain.NoStrandedIntro :=
  ⟨StrandChain_reachable, StrandChain_fresh, StrandChain_normalisation,
    StrandChain_not_headIntro, StrandChain_not_noStrandedIntro⟩

/-! ## §7 — ⛔⛔⛔ THE CROSS-CUTTING CONSEQUENCE: `HsiCell` AT COVARIANT IS **REFUTED**

`QuantRemeasureStranded.noStrandedIntro_of_cell` discharges `globalCoverageA`'s
`hsi` from `HsiCell` on **every `Normal`, `NoRefl`, `FlipFree` chain — with no
`Reachable` hypothesis at all** (its own docstring flags that absence).

⭐ `StrandChain` is `Normal`, `NoRefl` **and** `FlipFree`, and strands its
introduction.  ⇒ the covariant instance of `HsiCell` is **false**. -/

/-- ⛔⛔⛔ **`QuantRemeasureStranded.HsiCell` at `.covariant` is REFUTED.**

⚠ **The covariant instance only.**  `HsiCell` is indexed by `p`, and per-polarity
instances are different propositions — the distinction that has been the whole
answer three times tonight.  I assert **nothing** about `.contravariant` or
`.invariant`. -/
theorem not_HsiCell_covariant :
    ¬ QuantRemeasureStranded.HsiCell ReachD ReachΔ ReachΓ .covariant := by
  intro H
  exact StrandChain_not_noStrandedIntro
    (QuantRemeasureStranded.noStrandedIntro_of_cell H StrandChain
      StrandChain_normal StrandChain_noRefl StrandChain_flipFree)

/-! ## §8 — ⚠ IS THERE AN **INVARIANT** ANALOGUE OF `StrandChain`?  **UNDETERMINED**,
and I retract the obstruction I first thought I had.

⛔⛔ **A verdict I nearly shipped and did not.**  `Gen.IsIntro g` is
`g.asMutLoanSameLast?.isSome ∨ g.asShrLoanRightLast?.isSome`.  I read
`SubtypeVT.descMutLoanSame?`'s **first** arm, saw `| covariant h₀ =>`, and
concluded that loan introductions are a covariant phenomenon — which would have
made `ReachStrandedTransport.QIntro` vacuous off covariant and
`QuantRemeasureStranded.HsiCell @ .invariant` **provably true**, exactly the
reassurance laneScanW wanted.

⛔ **It is false.**  Both `SubtypeVT.descMutLoanSame?` (`Step/Loans.lean:2164`)
and `.descShrLoanRight?` (`:2232`) carry **all three** polarity arms — covariant,
contravariant **and invariant** — each with its own `| _ => exact none`
fall-through *inside* the arm.  Measured, not read:

```lean
example (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b a) :
    (Gen.base (SubtypeVT.invariant h₀ h₁)).asMutLoanSameLast? = none := rfl  -- ⛔ FAILS
    (Gen.base (SubtypeVT.invariant h₀ h₁)).asShrLoanRightLast? = none := rfl -- ⛔ FAILS
```

⇒ ⛔ **`Gen.IsIntro` CAN fire at invariant**, so there is **no principled
obstruction**, and an invariant analogue of `StrandChain` is **not excluded**.

⭐ **The methodological point, which is the durable part**: I generalised from the
**first arm of one of two readers**.  The correct check was the one I then ran —
ask Lean whether the composite reduces, for **both** disjuncts, at the polarity
in question.  ⚠ This is the same species as *"a `#check` that stops at the name
never sees the hypotheses"*, one level down: **a read that stops at the first arm
never sees the other polarities.**

## ⚠ The answer to laneScanW's question, stated at the strength I can support

* ⛔ **NOT** *"`HsiCell @ .invariant` is safe"* — I cannot support that, and the
  argument I first had for it is retracted above.
* ⚠ **UNDETERMINED**: no invariant analogue of `StrandChain` was built, and none
  is excluded.  Building one needs an **invariant** witness — a `SubtypeVT.invariant`
  pair with a stranded introduction — which is a fresh construction (this lane's
  entire witness apparatus, `Block1HloanClose.Reach*`, is covariant), not a
  re-instantiation of `StrandChain`.
* ⭐ **The configuration laneScanW flagged is therefore still live**: `HsiCell`'s
  domain is larger than the bridge's at **every** polarity, and at covariant that
  gap is exactly what my witness exploited.  ⛔ **It should not adopt
  `HsiCell @ .invariant` on the strength of anything in this addendum.**

## §9 — ⚠ gate-freeness, established rather than assumed -/

/-- laneScanW explicitly declined to assert this, having no access to the module.
Establishing it here: **`StrandChain` is gate-free.** -/
theorem StrandChain_gateFree : ¬ StrandChain.AnyGate := by
  have h1 : StrandHead.asForgetGate? = none := rfl
  have h2 : StrandIntro.asForgetGate? = none := rfl
  have h3 : StrandRight.asForgetGate? = none := rfl
  rintro (h | h | h)
  case inl => rw [h1] at h; exact Bool.noConfusion h
  case inr.inl => rw [h2] at h; exact Bool.noConfusion h
  case inr.inr =>
    simp only [GenChain.AnyGate, h3, Option.isSome_none] at h
    exact Bool.noConfusion h

/-! ## §10 — ⛔⛔ THE `GateBlockR` RESTRICTION IS **THE COMPLEMENT** OF ROW B'S DOMAIN

The supervisor's candidate restriction was laneScanW's: `StrandedOnGated`
restricts to **`s.GateBlockR`**, and at covariant `GenChain.GateBlockCov` is
**defeq** to `AnyGate` (`GateBlockRepair.lean:60`, `| covariant => exact
c.AnyGate`) — measured here, not taken across lanes. -/

/-- ⭐ `StrandChain` fails `GateBlockCov`, by the covariant defeq. -/
theorem StrandChain_not_gateBlockCov : ¬ StrandChain.GateBlockCov :=
  StrandChain_gateFree

/-! ### ⛔⛔ …AND THAT IS EXACTLY WHY IT CANNOT BE ROW B'S RESTRICTION

`Block1HclassRows.gateFreeHeadLoanIntroClass_of_rows` — the **sole** consumer of
`Block1HclassRows.CovariantNonIntroCovered` — introduces `hgR : ¬ s.GateBlockR`
and passes it **unchanged** into row B:

```text
intro D Δ s hbv hgR
…  exact Or.inl (HB s hbv hgR hp hh)
```

⇒ ⛔⛔ **Row B is demanded precisely at states where `GateBlockR` FAILS.**
`StrandedOnGated` is restricted to states where it **HOLDS**.  The two domains are
**complementary**, so the restriction that saved `Hgate` is not available to row B
— it is the exact complement of row B's own hypothesis.

⭐ And it explains the asymmetry rather than leaving it to luck: `Hgate` and row B
partition the state space on `GateBlockR`, and `StrandChain` — being **gate-free**
— lands on **row B's side** of that partition.  `Hgate` survived not because its
demand is weaker but because the refuter is not in its half.

⇒ ⭐⭐ **A NEW PREDICATE IS GENUINELY REQUIRED**, and this is now a proof rather
than a failure to find one: every structural predicate row B's assembly carries
(`Reachable`, `Fresh`, `Normal`, `NoRefl`, `FlipFree`, covariant,
`¬ HeadIsLoanIntroP`, **and `¬ GateBlockR`**) is satisfied by `StrandChain`, and
the one restriction available elsewhere in the development is the **negation** of
one it already has. -/

/-- ⭐⭐ **The full domain check, in one statement.**  `StrandChain` satisfies
**every** hypothesis row B's consumer supplies — including `¬ GateBlockR`, the
restriction that carries laneScanW's `Hgate` route. -/
theorem StrandChain_in_rowB_domain :
    StrandChain.Reachable ∧ StrandChain.Fresh ∧ StrandChain.Normal ∧
      StrandChain.NoRefl ∧ StrandChain.FlipFree ∧
      ¬ StrandChain.GateBlockCov ∧ ¬ StrandChain.HeadIsLoanIntroP ∧
      ¬ StrandChain.NoStrandedIntro :=
  ⟨StrandChain_reachable, StrandChain_fresh, StrandChain_normal,
    StrandChain_noRefl, StrandChain_flipFree, StrandChain_not_gateBlockCov,
    StrandChain_not_headIntro, StrandChain_not_noStrandedIntro⟩

/-! ## §11 — ⭐⭐ IS `StrandChain` COVERED?  THE ARM WHOSE VIEW **FIRES**

⚠ Arms named by **name and neighbour**, never by index (`-w3` has 21 arms, the
other trees 18 — an index-keyed answer is not portable).

`StrandChain`'s **last** element is `StrandRight`, a
`Subtype-MutableLoan-Right` base.  `Gen.asMutLoanRightLast?_isSome_mutLoanRight`
(`MutLoanRight.lean`) fires on it, and `GenChain.asMutLoanRight?` lifts an
end-read through `cons` — so the chain view of the arm
**`composeMutLoanRight`** (neighbour: `composeMutLoanRightContra`) **fires**. -/

theorem StrandRight_asMutLoanRightLast :
    StrandRight.asMutLoanRightLast?.isSome = true :=
  Gen.asMutLoanRightLast?_isSome_mutLoanRight rfl rfl _ _

/-- ⭐⭐ **The `composeMutLoanRight` arm's chain view FIRES on `StrandChain`.** -/
theorem StrandChain_asMutLoanRight :
    (GenChain.asMutLoanRight? StrandChain).isSome = true :=
  GenChain.asMutLoanRight?_isSome_cons _ _
    (GenChain.asMutLoanRight?_isSome_cons _ _
      (GenChain.asMutLoanRight?_isSome_single _ StrandRight_asMutLoanRightLast))

/-- ⭐ …and hence `LoanEndReadFacts.GenChain.lastMutRight` holds on it. -/
theorem StrandChain_lastMutRight :
    LoanEndReadFacts.GenChain.lastMutRight StrandChain :=
  StrandRight_asMutLoanRightLast

/-! ### ⇒ ⭐⭐ THE CASCADE IS **NOT BLIND** ON `StrandChain`

`AndRecWall.composeMutLoanRight_isSome_of_view_of_walk` fires the arm from the
chain view **plus** `GenChain.mutLoanRightForgetOr?`.  The view is now
established; the remaining condition is exactly this lane's leaf
`Block1RowBFromGlobal.CovariantMutLoanRightForget` — **not a new obligation.**

⇒ ⛔ **`StrandChain` is NOT a witness that all arms decline.**  The dispatch-gap
claim gains no support from it, and I do **not** offer it as one.  The arm that
reads the chain's last element is looking straight at it. -/

/-! ### ⚠ WHAT THIS DOES AND DOES NOT SETTLE

✅ **Settled**: row B's `Intro` clause is **false at chain level**, and the
`¬ HeadIsLoanIntroP` hypothesis cannot rescue it — the exact prediction of
`Block1RowBFromGlobal`'s depth analysis, now with a witness.

⛔ **Not settled**: `Block1RowBFromGlobal.CovariantNonIntroNoStrandedIntro` is
quantified over `AdmittedState`, which additionally demands `Fresh`, the `hw`
equation on `normaliseFullFlip`, and a `recur : ComposeRec` — and a `ComposeRec`
at that measure *is* transitivity below that measure (Addendum 7).  So the
state-level statement is **not refuted here**, and I do not claim it.

⭐ **But the consequence for the assembly is the same either way**, and it is the
useful part: row B **cannot be closed by supplying its `Intro` clause from row
B's premises**, because at chain level there is nothing to supply.  Any producer
must come from `AdmittedState`'s *extra* fields — `Fresh`, `hw`, or `recur` —
none of which row B's other four leaves touch. -/

end Block1RowBStrand
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1RowBStrand.StrandChain_reachable
#print axioms BorrowCheck.BC.Block1RowBStrand.StrandChain_not_headIntro
#print axioms BorrowCheck.BC.Block1RowBStrand.StrandChain_not_noStrandedIntro
#print axioms BorrowCheck.BC.Block1RowBStrand.StrandChain_refutes
#print axioms BorrowCheck.BC.Block1RowBStrand.StrandChain_gateFree
#print axioms BorrowCheck.BC.Block1RowBStrand.StrandChain_not_gateBlockCov
#print axioms BorrowCheck.BC.Block1RowBStrand.StrandChain_in_rowB_domain
#print axioms BorrowCheck.BC.Block1RowBStrand.StrandChain_asMutLoanRight
#print axioms BorrowCheck.BC.Block1RowBStrand.StrandChain_lastMutRight
#print axioms BorrowCheck.BC.Block1RowBStrand.not_HsiCell_covariant
#print axioms BorrowCheck.BC.Block1RowBStrand.StrandChain_fresh
#print axioms BorrowCheck.BC.Block1RowBStrand.StrandChain_normalisation
#print axioms BorrowCheck.BC.Block1RowBStrand.StrandChain_admits_all_but_recur
#print axioms BorrowCheck.BC.Block1RowBStrand.not_covariantNonIntroNoStrandedIntroChain
end Audit
