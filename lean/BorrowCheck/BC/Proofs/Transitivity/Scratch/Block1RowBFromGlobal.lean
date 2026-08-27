import BorrowCheck.BC.Proofs.Transitivity.Scratch.Assembly
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HclassRows
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1CoveredPlusGBL
import BorrowCheck.BC.Proofs.Transitivity.Scratch.StrandedIntroRefuted
import BorrowCheck.BC.Proofs.Transitivity.Scratch.WallDispatch
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockServe
import BorrowCheck.BC.Proofs.Transitivity.Scratch.AndRecWall
import BorrowCheck.BC.Proofs.Transitivity.Scratch.LoanEndReadFacts
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HloanW4Refute

/-! # ⭐⭐ `Hclass` row B from the SHIPPED coverage-to-firing bridge

`Block1HclassRows.CovariantNonIntroCovered` (row B) had **no producer in any
tree**.  This module supplies one, and it needs no new mathematics: the missing
step — *element-view coverage ⟹ some arm fires* — has been on disk and
axiom-clean all along as **`Assembly.globalCoverageA`**
(`Scratch/Assembly.lean:683`), whose conclusion is `AdmittedState.Covered`
**unfolded** (`FallThrough.lean:570`) and therefore does not match a
conclusion-shaped search.

⭐ Three of row B's four hypotheses land on `globalCoverageA` verbatim:

| row B gives | `globalCoverageA` wants |
|---|---|
| `Block1Empty.blockView s` = `s.w.1.AllElemViewQ s.w.2.2.2.1` | `hev`, **literally the same term** |
| `s.p = .covariant` | fixes the polarity ⇒ §1 kills `Hinvgate` |
| `¬ s.w.1.HeadIsLoanIntroP` | ⭐ **load-bearing** — see §4 |
| `¬ s.GateBlockR` | not consumed |

⭐ **TWO of `globalCoverageA`'s five residuals are discharged by polarity alone**
— `Hinvgate` (§1, `p ≠ .invariant`) and `Hgated` (`p ≠ .contravariant`) — leaving
**three**: `AdtResidual`, `GatedGuardResidual`, `EndElimResidual`.

⇒ **row B is not an independent obligation.**  It is a consequence of residuals
the assembly already names, plus one stranded-view obligation.

⛔⛔ **AND THE FIRST DRAFT OF THIS MODULE WAS WRONG.**  It discarded
`¬ HeadIsLoanIntroP` and proved the *stronger* "every covariant block state is
covered".  That version rests on a hypothesis which is **refuted at chain
level**: `StrandedIntroRefuted.wChainGF` is a `Reachable`, gate-free, covariant
chain on which `NoStrandedIntro` **fails** (`wChainGF_not_noStrandedIntro`,
axiom-clean).  §4 machine-checks that `wChainGF.HeadIsLoanIntroP` holds — i.e.
**row B's own hypothesis is exactly what dodges the known counterexample.**
Recorded because the near-miss is the finding: a residue must be stated with the
row's hypotheses in it, not with the ones that happen to be convenient.

## ⛔ Two stale claims this module must not inherit

1. `Assembly.lean:463`'s docstring says the five residuals are *"jointly
   unsatisfiable"* and that there is *"no arm to route `ceChain2` to"*.  ⛔ Both
   were **retired by `laneInv`, L1** — `InvGatedDispatch.lean:92` records the
   obituary, and `globalCoverageA_residuals_jointly_unsatisfiable` exists in this
   tree **only inside comments**.  Verified by search before relying on it.
2. Independently of (1), the refuting witness `ceChain2`
   (`InvGatedServe.lean:312`) is at **`.invariant`**, so it cannot bear on a
   theorem restricted to `.covariant` in any case.
-/

namespace BorrowCheck.BC
namespace Block1RowBFromGlobal

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! ## §1 — ⭐ the invariant-gate residual is FREE off `invariant` -/

/-- Every disjunct of `Gen.IsInvGated` opens with `∃ hp : p = .invariant`, so the
predicate is identically false at the other two polarities. -/
theorem not_isInvGated_of_ne_invariant {a b : Value} (g : Gen D Δ Γ p a b)
    (hp : p ≠ .invariant) : ¬ g.IsInvGated := by
  intro h
  rcases h with ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩
  case inl => exact hp hq
  case inr.inl => exact hp hq
  case inr.inr.inl => exact hp hq
  case inr.inr.inr => exact hp hq

/-- …and therefore no element of a non-invariant chain is invariant-gated. -/
theorem not_holdsInvGated_of_ne_invariant (hp : p ≠ .invariant) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → ¬ c.HoldsInvGated
  | _, _, .single g, h => not_isInvGated_of_ne_invariant g hp h
  | _, _, .cons g t, h => by
      rcases h with h | h
      case inl => exact not_isInvGated_of_ne_invariant g hp h
      case inr => exact not_holdsInvGated_of_ne_invariant hp t h

/-- ⭐ **`Hinvgate` costs nothing off `invariant`.**  The one refuted residual is
free at exactly the polarity row B lives at. -/
theorem invGatedResidual_of_ne_invariant (hD : D.WellFormed)
    (hp : p ≠ .invariant) : Assembly.InvGatedResidual D Δ Γ p hD := by
  intro a b hwa hwb c hr hf w rec hig
  exact absurd hig (not_holdsInvGated_of_ne_invariant hp w.1)

/-- ⭐ **`Hgated` costs nothing off `contravariant` either.**
`Assembly.GateResidual` (`Assembly.lean:94`) carries `p = .contravariant` as a
*hypothesis*, so at covariant it is vacuous — a second residual discharged for
free, by reading the statement rather than the name. -/
theorem gateResidual_of_ne_contravariant (hD : D.WellFormed) (ctor : Nat)
    (hp : p ≠ .contravariant) : Assembly.GateResidual D Δ Γ p hD ctor := by
  intro a m b g t hnr hwa hpf hcmp hq _
  exact absurd hq hp

/-! ## §2 — the residuals row B still owes, named exactly

⚠ **Module-qualified throughout**: there are **two** `AdtResidual` abbrevs in the
tree — `Assembly.AdtResidual` (`Assembly.lean:393`, the one `globalCoverageA`
binds, and the one below) and `AdtResidualE.AdtResidual`
(`Scratch/AdtResidualE.lean:98`).  A bare name is ambiguous. -/

/-- ⭐ **`Hunf` — the unfolded-endpoint field obligation**, verbatim the
hypothesis of `WallDispatch.hadt_of_hunf` (`WallDispatch.lean:494`). -/
def CovariantHunf : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed)
    {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    (GenChain.asAdtHeader? w.1).isSome = true →
    (composeHeader hwa hwb c hr hf w rec).isSome = true →
    (¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
        (∃ T αs τs, b = Value.adt T αs τs))) →
    (composeField hD hwa hwb c hr hf w rec).isSome = true

/-- ⭐⭐ **`Assembly.AdtResidual`@covariant is NOT new work.**  It reduces to
`Hunf` through two shipped, axiom-clean producers:
`WallDispatch.hadt_of_hunf` on top of `HadtAttack.adtResidual_of_header`, whose
`asAdtField?` disjunct carries no extra obligation
(`HoleField.genChain_asAdtField?_imp_asAdtHeader?` turns a field view into a
header view).  ⇒ this is laneScanW's `Hunf`, one `exact` away. -/
theorem adtResidual_covariant_of_hunf (H : CovariantHunf) {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed) :
    Assembly.AdtResidual D Δ Γ .covariant hD :=
  WallDispatch.hadt_of_hunf hD (fun hwa hwb c hr hf w rec => H hD hwa hwb c hr hf w rec)

/-- The **three** residuals `globalCoverageA` still needs once `Hinvgate` (§1)
and `Hgated` (above) are discharged by polarity — with the `Adt` slot already
re-pointed at `Hunf`. -/
def CovariantGlobalResiduals : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed) (ctor : Nat),
    Assembly.AdtResidual D Δ Γ .covariant hD ∧
      Assembly.GatedGuardResidual D Δ Γ .covariant hD ∧
      EndElimResidual D Δ Γ .covariant hD ctor

/-- ⭐ …and the same set with the `Adt` slot replaced by `Hunf`, which is what a
producer should actually be asked for. -/
def CovariantResidualsViaHunf : Prop :=
  CovariantHunf ∧
    (∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed) (ctor : Nat),
      Assembly.GatedGuardResidual D Δ Γ .covariant hD ∧
        EndElimResidual D Δ Γ .covariant hD ctor)

theorem covariantGlobalResiduals_of_hunf (H : CovariantResidualsViaHunf) :
    CovariantGlobalResiduals := by
  intro D Δ Γ hD ctor
  exact ⟨adtResidual_covariant_of_hunf H.1 hD, (H.2 hD ctor).1, (H.2 hD ctor).2⟩

/-- The two stranded-view hypotheses, **on exactly the states row B quantifies
over** — the `¬ HeadIsLoanIntroP` conjunct is not decoration, see §4.

⚠ `Scratch/ReachStranded.lean` states `reachable_noStrandedIntro` /
`reachable_noStrandedElim` but answers **every** case with `sorry`, so they are
**not** available; they are carried here as an explicit obligation instead. -/
def CovariantNonIntroNoStranded : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    s.p = .covariant → ¬ s.w.1.HeadIsLoanIntroP →
    s.w.1.NoStrandedIntro ∧ s.w.1.NoStrandedElim

/-! ## §2b — ⭐⭐ THE TRANSITIVE POLARITY CHECK, APPLIED TO `GatedGuardResidual`

A top-level scan for a polarity equation finds none in
`Assembly.GatedGuardResidual` — but the equation lives **one level down**.  Its
hypothesis is `w.1.gatedAtClaimedEnd ∨ (GenChain.asMutLoanRight? w.1).isSome`,
and `GenChain.gatedAtClaimedEnd` **is** polarity-split
(`GlobalCoverage.lean:910`): at `.covariant` it is `c.lastIsGated`, i.e.
`Gen.IsGated` on the **last** element.

`Gen.IsGated` (`GlobalCoverage.lean:879`) is a **four**-way disjunction — two
back-reads and two front-reads.  ⭐ Both front-reads are identically `none` at
covariant, so the marker collapses to **two** readers.  ⚠ This does **not** make
the residual free; it halves it. -/

theorem asForgetGateFirst_eq_none_of_covariant {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p = .covariant) :
    g.asForgetGateFirst? = none := by
  cases g with
  | base h => subst hp; cases h with | covariant h₀ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

theorem asMutLoanRightFirst_eq_none_of_covariant {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p = .covariant) :
    g.asMutLoanRightFirst? = none := by
  cases g with
  | base h => subst hp; cases h with | covariant h₀ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

/-- ⭐⭐ **`Gen.IsGated` is TWO-way at covariant, not four.**  The two front-reads
(`asForgetGateFirst?`, `asMutLoanRightFirst?`) are `none` there, and the two
survivors are exactly the two arms `GatedGuardResidual` can still fire at
covariant: `asMutLoanRightLast?` → `composeMutLoanRight`, `asForgetGate?` →
`composeForgetGate` (a **tail** view, `ForgetBack.lean:1613`).

⚠ **The covariant argument does NOT mirror the contravariant one** — there the
*front* pair survives and the back pair dies.  Do not port either shape. -/
theorem isGated_covariant_iff {a b : Value} (g : Gen D Δ Γ p a b)
    (hp : p = .covariant) :
    Gen.IsGated g ↔
      (g.asMutLoanRightLast?.isSome = true ∨ g.asForgetGate?.isSome = true) := by
  constructor
  case mp =>
    intro h
    rcases h with h | h | h | h
    case inl => exact Or.inl h
    case inr.inl => exact Or.inr h
    case inr.inr.inl =>
      rw [asForgetGateFirst_eq_none_of_covariant g hp] at h
      exact absurd h (by simp)
    case inr.inr.inr =>
      rw [asMutLoanRightFirst_eq_none_of_covariant g hp] at h
      exact absurd h (by simp)
  case mpr =>
    intro h
    rcases h with h | h
    case inl => exact Or.inl h
    case inr => exact Or.inr (Or.inl h)

/-- ⭐ **A gated last element at covariant feeds one of exactly two readers.**
By `isGated_covariant_iff` the last element is either a `mutLoanRight`
introduction — which the **chain-level** `GenChain.asMutLoanRight?` then reads,
since it is an end-read that re-prepends the front — or a forget gate, which is
`GenChain.EndsInGate` verbatim (`FrontWalk.lean:338`). -/
theorem lastIsGated_covariant_disposition :
    {a b : Value} → (c : GenChain D Δ Γ .covariant a b) → c.lastIsGated →
    (GenChain.asMutLoanRight? c).isSome = true ∨ c.EndsInGate
  | _, _, .single g, h => by
      rcases (isGated_covariant_iff g rfl).mp h with h1 | h2
      case inl => exact Or.inl (GenChain.asMutLoanRight?_isSome_single g h1)
      case inr => exact Or.inr h2
  | _, _, .cons g t, h => by
      rcases lastIsGated_covariant_disposition t h with h1 | h2
      case inl => exact Or.inl (GenChain.asMutLoanRight?_isSome_cons g t h1)
      case inr => exact Or.inr h2

/-- ⭐ Obligation **A** of the 2 × 2: the `mutLoanRight` arm serves its own
chain-level reader. -/
def CovariantMutLoanRightArm : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    (GenChain.asMutLoanRight? w.1).isSome = true →
    (composeMutLoanRight hwa hwb c hr hf w rec).isSome = true

/-- ⛔⛔ **A LEAF I STATED AND THEN REFUTED — kept visible, deliberately.**

Addendum 16 offered `∀ w, ArmMatrix.Shaped w.1` as obligation B, because
`GateBlockServe.composeForgetGate_isSome_of_endsInGate_of_shaped` wants it.
⛔ **It is FALSE.**  `ArmMatrix.Shaped` demands `(forgetShape? a).isSome` at every
suffix source, and `forgetShape?` (`ForgetBack.lean:335`) answers `some` on
**exactly** `.bot`, `.lit` and `.shrBorrow` — `| _ => none` for everything else.
Any chain of length ≥ 2 whose source is a tuple, an ADT, a loan or a mutable
borrow fails it.  Refuted below on a chain this lane already ships. -/
def CovariantShaped : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    {c : GenChain D Δ Γ .covariant a b} (w : Normalised c),
    ArmMatrix.Shaped w.1

/-- ⛔⛔ **`CovariantShaped` is FALSE** — `Block1HloanClose.ReachCancelChain`
(`[mutLoanSame, subst@mutLoan, mutLoanDeadLeft]`, source `ReachAtom`, a tuple) is
`Normalised` and is not `Shaped`. -/
theorem not_covariantShaped : ¬ CovariantShaped := by
  intro H
  have h := H (c := Block1HloanClose.ReachParent)
    Block1HloanClose.ReachCancelNormalised
  exact absurd h.1 (by
    simp [Block1HloanClose.ReachCancelChain, Block1HloanClose.ReachAtom,
      forgetShape?])

/-- ⭐⭐ **Leaf A reduces further — to a FORGETTABILITY obligation.**
`AndRecWall.composeMutLoanRight_isSome_of_view_of_walk` fires arm 13 from the
chain view **plus** `GenChain.mutLoanRightForgetOr?`, so the arm's only gap is
producing a `ForgettableT D Δ Γ true a` at the chain's left endpoint.

⭐ That connects row B to the **forget-back** machinery
(`GenChain.mutLoanRightForget?` ∪ `…Walk?`, `FrontWalk.lean:320`) rather than to
the compose cascade.

⚠ **Correction to my own earlier wording**: this is the same *machinery* as
`-w4`'s `GateScanW.CovLastMutRightResidue`, **not the same proposition**.  Theirs
says a covariant residue chain does **not** end in a `mutLoanRight`
introduction; mine says that **when `asMutLoanRight?` fires** the forget-back
dispatch is total.  Related, disjointly stated — the distinction matters, given
how often a bare name has been the whole error tonight. -/
def CovariantMutLoanRightForget : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    (GenChain.asMutLoanRight? w.1).isSome = true →
    (GenChain.mutLoanRightForgetOr? ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1).isSome
      = true

theorem covariantMutLoanRightArm_of_forget (H : CovariantMutLoanRightForget) :
    CovariantMutLoanRightArm := by
  intro D Δ Γ a b hwa hwb c hr hf w rec hv
  exact AndRecWall.composeMutLoanRight_isSome_of_view_of_walk hwa hwb c hr hf w
    rec (H c w rec hv) hv

/-! ### ⭐⭐ Leaf A splits, and only ONE half is covered by existing work

`GenChain.asMutLoanRight?` fires by **two** routes (`MutLoanRight.lean:216`): the
chain's **last** element is the introduction, **or** — row 3 — the **head** is the
introduction and the tail is a structural mutable-loan run
(`Block1LoanSrcDisposition.cons_asMutLoanRight?_isSome_of_head`, which this lane
proved fires).

⚠⚠ **`LoanEndReadFacts` states plainly (`:36`) that `isSome → lastMutRight` is
FALSE** — only the forward direction holds.  ⇒ splitting on `lastMutRight` is
*not* a case distinction that either half can be assumed away. -/

/-- ⛔⛔ **REFUTED — kept only as the carrier of its own verdict.**

`Block1RowBFromGlobal.CovariantMutLoanRightForgetLast` (leaf A restricted to
chains whose **last** element is the introduction) is **FALSE**.  Refuted in
`-w5` by `RowBLeafVerdict.covariantMutLoanRightForgetLastLeaf_false`
(`-w5/lean/…/Scratch/RowBLeafVerdict.lean:175`, with
`chainW2_lastMutRight` at `:153`) — ⚠ verified as **declarations**, not comments,
before citing, and **not re-proved here**.

⭐ **The diagnosis is the transferable part**: `…Last` is false *precisely because
it omits the totality hypothesis its own producer carries*.  `-w4`'s
`GateScanW.mutLoanRightForgetWalk?_isSome_of_lastMutRight` also demands
`FrontStepsTotal`; the decline holds for **every** `gc`, so `FrontStepsTotal`
fails on the witness.  ⇒ that theorem is **real, correct, and inapplicable** — a
fourth answer beyond *exists* / *absent* / *real-but-insufficient*.

⛔ **Therefore the `lastMutRight` split is RETIRED as a decomposition of leaf A.**
It was drawn along the reader's case distinction rather than along the
obligation's domain, and one half is now dead.  Nothing load-bearing in live
depends on it: `rowB_of_leaves` reaches leaf A through
`covariantMutLoanRightArm_of_forget`, never through the split. -/
def CovariantMutLoanRightForgetLast : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    LoanEndReadFacts.GenChain.lastMutRight w.1 →
    (GenChain.mutLoanRightForgetOr? ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1).isSome
      = true

/-- ⚠ Leaf A on the complement — the row-3 shape.  **Not refuted**
(`RowBLeafVerdict.chainW2_not_in_rest_domain` records that the witness says
nothing about it) — but it omits **the same hypothesis** whose omission killed its
sibling.  ⇒ disposition: **unrefuted, a prediction to test, not a result.** -/
def CovariantMutLoanRightForgetRest : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    (GenChain.asMutLoanRight? w.1).isSome = true →
    ¬ LoanEndReadFacts.GenChain.lastMutRight w.1 →
    (GenChain.mutLoanRightForgetOr? ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1).isSome
      = true

/-- ⛔ The recombination, **retired**: its first hypothesis is refuted, so it can
never be discharged.  Retained so the dead route is visible in the file rather
than only in a report. -/
theorem covariantMutLoanRightForget_of_split
    (HL : CovariantMutLoanRightForgetLast)
    (HR : CovariantMutLoanRightForgetRest) : CovariantMutLoanRightForget := by
  intro D Δ Γ a b c w rec hv
  by_cases hl : LoanEndReadFacts.GenChain.lastMutRight w.1
  case pos => exact HL c w rec hl
  case neg => exact HR c w rec hv hl

/-! ### ⭐ CORRECTION TO MY OWN PREDICTION — the run-reading view ALREADY EXISTS

Addendum 19 predicted that `…Rest` needs a **run-reading view**, on the grounds
that the shipped walk's base case `asMutLoanRightLast?` is a last-element read.
⭐ **The mismatch was real; the remedy was not missing.**
`GenChain.HoldsMutLoanRight` (`FrontWalk.lean:344`) is a **disjunction over the
whole chain** — `HoldsMutLoanRight t ∨ g.asMutLoanRightLast?.isSome` — so it fires
on the row-3 **head** as well, and `GenChain.mutLoanRightForgetOr?_isSome`
(`FrontWalk.lean:263`) is already stated against it.

⇒ ⚠ **What `…Rest` lacks is the totality side-condition, not a reader.**  Sixth
instance of the head-read/run-read tell, and the **first** where the run-reading
view was already on disk.  I record my prediction as **half right** rather than
quietly dropping it. -/

/-- ⭐ Obligation **B**, stated as an **arm** obligation rather than a structural
one — symmetric with leaf A, and not refuted.

`GateBlockServe.composeForgetGate_isSome_of_endsInGate_of_shaped` remains **one
sufficient route** to it, usable exactly where `ArmMatrix.Shaped` happens to
hold; it is not the only one (`FrontWalk.lean:228,524` also conclude
`composeForgetGate … isSome`). -/
def CovariantForgetGateArm : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    w.1.EndsInGate → (composeForgetGate hD hwa c w rec).isSome = true

/-- ✅ The `Shaped` route, kept as a *sufficient condition* for the leaf. -/
theorem covariantForgetGateArm_of_shaped
    (HS : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
      {c : GenChain D Δ Γ .covariant a b} (w : Normalised c),
      w.1.EndsInGate → ArmMatrix.Shaped w.1) :
    CovariantForgetGateArm := by
  intro D Δ Γ a b hD hwa c w rec he
  exact GateBlockServe.composeForgetGate_isSome_of_endsInGate_of_shaped hD hwa c w
    rec he (HS w he)

/-- ⭐⭐⭐ **`Assembly.GatedGuardResidual`@covariant from exactly TWO inputs.**

The five-way conclusion collapses to two arms at covariant, and the hypothesis
collapses to two readers (`isGated_covariant_iff`) — and the `mutLoanRight`
reader of the *last element* folds into the *chain-level* one, so the two readers
meet the two arms one-to-one.

⚠ `Hole16.lean:71`'s producer is at `.invariant` and its shape is **not** used
here: at invariant the marker demands **both** ends, and the two live readers are
the *front* pair, not this back pair. -/
theorem gatedGuardResidual_covariant_of_two
    (HA : CovariantMutLoanRightArm) (HS : CovariantForgetGateArm)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed) :
    Assembly.GatedGuardResidual D Δ Γ .covariant hD := by
  intro a b hwa hwb c hr hf w rec hyp
  have hmr : (GenChain.asMutLoanRight? w.1).isSome = true ∨ w.1.EndsInGate := by
    rcases hyp with hg | hg
    case inl => exact lastIsGated_covariant_disposition w.1 hg
    case inr => exact Or.inl hg
  rcases hmr with h | h
  case inl => exact Or.inl (HA hwa hwb c hr hf w rec h)
  case inr => exact Or.inr (Or.inr (Or.inl (HS hD hwa c w rec h)))

/-! ### ⭐⭐ Leaf B reduces to PER-ELEMENT forget-back steps — the same shape as leaf A

Stated from the obligation, not from a producer: by
`GateBlockServe.composeForgetGate_covariant_isSome_iff`, `CovariantForgetGateArm`
**is** the totality of `GenChain.forgetGateBackOr?` on `EndsInGate` chains.  And
`GenChain.forgetGateBack?` (`ForgetBack.lean:1618`) is transparent:

```text
| .single g => g.asForgetGate?                       -- fires iff the element IS the gate
| .cons g t => match forgetGateBack? t with
               | none   => none
               | some v => forgetBack (single g) v.2 gc   -- ONE per-element step
```

⇒ ⭐⭐ **leaf B, like leaf A, bottoms out in per-element forget-back steps on the
elements in FRONT of the gate.**  Two independently-derived leaves, one shape. -/

/-- One element's **backward** forgettability step is total, **at every
reading**.

⭐⭐ **Quantified over `ins` deliberately.**  `forgetBack` is `{ins}`-polymorphic
(`ForgetBack.lean:1601`), `GenChain.forgetGateBack?` calls it at `ins = false`,
and `GenChain.mutLoanRightForgetWalk?`'s step calls at `ins = true`.  A condition
stated at one reading **does not typecheck at the other call site**, and
`inside_true` runs the wrong way.  ⚠ laneFR2 reports this as the **third**
distinct site of the same `inside` obstruction.  ⇒ state it at every reading; it
costs nothing here and it is what lets the two walks share one condition. -/
def Gen.ForgetBackStepTotal {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (gc : FrozenGC D Δ) {a m : Value} (g : Gen D Δ Γ .covariant a m) : Prop :=
  ∀ {ins : Bool} (hfm : ForgettableT D Δ Γ ins m),
    (forgetBack (GenChain.single g) hfm gc).isSome = true

/-- …for every element in **front** of the chain's last one. -/
def GenChain.FrontBackStepsTotal {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (gc : FrozenGC D Δ) :
    {a b : Value} → GenChain D Δ Γ .covariant a b → Prop
  | _, _, .single _ => True
  | _, _, .cons g t => Gen.ForgetBackStepTotal gc g ∧
      GenChain.FrontBackStepsTotal gc t

/-- ⭐⭐ **The gate walk is total on `EndsInGate` chains, given only the
per-element steps in front of the gate.**  No `ArmMatrix.Shaped`, no
`forgetShape?`, no structural demand on the endpoints. -/
theorem forgetGateBack?_isSome_of_endsInGate {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} (hD : D.WellFormed) (gc : FrozenGC D Δ) :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b)
      (hwa : a.WellFormed D Δ), c.EndsInGate →
      GenChain.FrontBackStepsTotal gc c →
      (GenChain.forgetGateBack? hD gc c hwa).isSome = true
  | _, _, .single g, hwa, he, _ => he
  | _, _, .cons g t, hwa, he, hst => by
      have hrec := forgetGateBack?_isSome_of_endsInGate hD gc t
        ((Subtype.wellFormed_compat hD g.denote.out_cov.toProp).1.mp hwa) he hst.2
      cases hv : GenChain.forgetGateBack? hD gc t
          ((Subtype.wellFormed_compat hD g.denote.out_cov.toProp).1.mp hwa) with
      | none => rw [hv] at hrec; exact absurd hrec (by simp)
      | some v =>
          have hstep := hst.1 v.2
          cases hb : forgetBack (GenChain.single g) v.2 gc with
          | none => rw [hb] at hstep; exact absurd hstep (by simp)
          | some hfa =>
              simp only [GenChain.forgetGateBack?, hv, hb, Option.isSome_some]

/-- ⭐ **A sufficient route to leaf B** — kept explicitly as *sufficient*, not as
the statement of the leaf.

⚠⚠ **AND I DO NOT CLAIM `FrontBackStepsTotal` IS TRUE.**  `forgetBack` consumes
the **frozen** `gc`, and `FrozenGC.splice?` is known to decline on `Gen.subst`
mutable-borrow elements (both halves carry identical `nodes`, so the spliced chain
is never `Fresh`).  ⇒ a chain whose front holds such a block is a live candidate
for **refuting** this condition.  Offering it as a leaf would repeat exactly the
`CovariantShaped` mistake; it is offered as one route among possible others. -/
theorem covariantForgetGateArm_of_frontSteps
    (H : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
      (gc : FrozenGC D Δ) (c : GenChain D Δ Γ .covariant a b),
      GenChain.FrontBackStepsTotal gc c) :
    CovariantForgetGateArm := by
  intro D Δ Γ a b hD hwa c w rec he
  refine (GateBlockServe.composeForgetGate_covariant_isSome_iff hD hwa c w
    rec).mpr ?_
  exact GenChain.forgetGateBackOr?_isSome_of_orig hD _ w.1 hwa
    (forgetGateBack?_isSome_of_endsInGate hD _ w.1 hwa he (H _ w.1))

/-! ## §2c — ⭐⭐ WHAT `¬ HeadIsLoanIntroP` ACTUALLY BUYS, AND WHAT IT DOES NOT

Stated from the obligation.  `GenChain.NoStrandedIntro` (`GlobalCoverage.lean:849`)
is a **conjunction over every suffix**:

```text
| .single _ => True
| .cons g t => (Gen.IsIntro g → t.headIsIntro ∨ headMoves g t ∨ endReadFires (cons g t))
               ∧ t.NoStrandedIntro
```

and `GenChain.HeadIsLoanIntroP` is a **head-only** predicate.  So the hypothesis
falsifies the antecedent of the **first** conjunct and of no other. -/

/-- ⭐ **The hypothesis buys exactly one clause.**  With a non-introduction head
the head conjunct is vacuous, so `NoStrandedIntro` on the whole chain **is**
`NoStrandedIntro` on the tail — no more, no less. -/
theorem noStrandedIntro_cons_iff_of_not_isIntro {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b) (hg : ¬ Gen.IsIntro g) :
    (GenChain.cons g t).NoStrandedIntro ↔ t.NoStrandedIntro := by
  constructor
  case mp => intro h; exact h.2
  case mpr => intro h; exact ⟨fun hi => absurd hi hg, h⟩

/-- …and the same, phrased against the leaf's own hypothesis. -/
theorem noStrandedIntro_iff_tail_of_not_headIntro {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hh : ¬ (GenChain.cons g t).HeadIsLoanIntroP) :
    (GenChain.cons g t).NoStrandedIntro ↔ t.NoStrandedIntro :=
  noStrandedIntro_cons_iff_of_not_isIntro g t (fun hi => hh (Or.inl hi))

/-! ### ⛔⭐ THE VERDICT ON THE `Intro` CLAUSE — a DEPTH mismatch

⇒ ⛔ **`¬ HeadIsLoanIntroP` is head-scoped; `NoStrandedIntro` is chain-scoped.**
The hypothesis discharges the conjunct at depth 0 and says **nothing** about
depths 1…n, where the chain may contain any number of introductions.  ⭐ By the
`iff` above this is exact, not a proof-search failure: the leaf's `Intro` clause
is *equivalent to* `NoStrandedIntro` of the tail, which the hypothesis does not
constrain at all.

⚠ **Consequence for anyone attacking it**: a hypothesis of the **same depth as
the conclusion** is required — e.g. "no suffix of the chain has a stranded
introduction", which is `NoStrandedIntro` itself.  ⛔ So the `Intro` clause
**cannot** be closed from `¬ HeadIsLoanIntroP` plus the other row-B premises; it
needs a genuinely new chain-level fact.

⚠ **Stated exactly**: this is **not** a refutation of the leaf.  It says the
hypothesis is insufficient, not that the conclusion is false — the missing input
is `NoStrandedIntro` on tails of *reachable* chains, and the known refuters
(`StrandedIntroRefuted.wChain`, `.wChainGF`) are both **length 2 with an
introduction head**, so both are excluded by the leaf's own hypothesis and
neither refutes it.  ⛔ A refuting witness would have to **prefix** one of them
with a non-introduction element and re-establish `Reachable`, which I did **not**
build: `Reachable.entry` constructs exactly two-element chains, so a prefixed
witness needs a different constructor.

⭐ **This is the same species as the leaf-A split retirement, one level further
in**: there the split was drawn along the reader's case distinction rather than
the obligation's domain; here the *hypothesis* is scoped to the head while the
*obligation* is scoped to the chain.  **Scope mismatch between hypothesis and
conclusion is worth checking first, before any proof attempt.** -/

/-! ### ⭐ THE `Elim` CLAUSE — the hypothesis does not touch it AT ALL

`GenChain.NoStrandedElim`'s head conjunct is antecedent-guarded by
**`t.headIsElim`** (`GlobalCoverage.lean:858`), not by anything about the head's
being an introduction.  ⇒ ⛔ unlike the `Intro` clause, `¬ HeadIsLoanIntroP` does
not even discharge the **depth-0** conjunct here: it is simply unused.

⭐ **So the `Elim` half is not new debt.**  It is the hypothesis-free statement
already tracked in this tree as `ReachStranded.reachable_noStrandedElim`, which
carries the `OPEN-MEASUREMENT` marker this lane landed (Addendum 13) — **not
refuted**, blocked on per-view pair-transport lemmas. -/

/-- The leaf's `Intro` half, alone. -/
def CovariantNonIntroNoStrandedIntro : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    s.p = .covariant → ¬ s.w.1.HeadIsLoanIntroP → s.w.1.NoStrandedIntro

/-- The leaf's `Elim` half, alone — ⭐ stated **without** the hypothesis, because
the hypothesis is unused; this is exactly `reachable_noStrandedElim`'s content on
the states row B quantifies over. -/
def CovariantNoStrandedElim : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    s.p = .covariant → s.w.1.NoStrandedElim

/-- ⭐ The leaf is exactly the conjunction of its two halves, and the `Elim` half
needs none of the hypothesis. -/
theorem covariantNonIntroNoStranded_of_halves
    (HI : CovariantNonIntroNoStrandedIntro) (HE : CovariantNoStrandedElim) :
    CovariantNonIntroNoStranded :=
  fun s hp hh => ⟨HI s hp hh, HE s hp⟩

/-! ## §3 — ⭐⭐⭐ THE PRODUCER -/

/-- ⭐⭐⭐ **Every covariant block state is `Covered`** — from the shipped
coverage-to-firing bridge plus the four named residuals and the two stranded-view
obligations.  `Hinvgate` is discharged outright by §1. -/
theorem covered_of_blockView_covariant
    (HR : CovariantGlobalResiduals) (HS : CovariantNonIntroNoStranded)
    (s : AdmittedState D Δ) (hbv : Block1Empty.blockView s)
    (hp : s.p = .covariant) (hh : ¬ s.w.1.HeadIsLoanIntroP) : s.Covered := by
  obtain ⟨hsi, hse⟩ := HS s hp hh
  rcases s with ⟨Γ, q, a, b, hD, hwa, hwb, c, hr, hf, w, hw, rec⟩
  dsimp at hp
  subst q
  obtain ⟨Hadt, Hgate, Hendelim⟩ := HR (Γ := Γ) hD 0
  exact Assembly.globalCoverageA hD 0
    (gateResidual_of_ne_contravariant hD 0 (by simp)) Hadt Hgate
    (invGatedResidual_of_ne_invariant hD (by simp)) Hendelim
    hwa hwb c hr hf w rec hbv hsi hse

/-- ⭐⭐⭐ **ROW B HAS A PRODUCER.**  `¬ s.GateBlockR` is the only hypothesis row
B carries that is not consumed. -/
theorem covariantNonIntroCovered_of_residuals
    (HR : CovariantGlobalResiduals) (HS : CovariantNonIntroNoStranded) :
    Block1HclassRows.CovariantNonIntroCovered := by
  intro D Δ s hbv _hgR hp hh
  exact Block1CoveredPlus.coveredPlusGBL_of_covered s
    (covered_of_blockView_covariant HR HS s hbv hp hh)

/-! ## §4 — ⛔⭐ WHY `¬ HeadIsLoanIntroP` IS LOAD-BEARING

`StrandedIntroRefuted.wChainGF = [mutLoanSame-intro, mutLoanRight]` is
`Reachable` (`wChainGF_reachable`, by `entry`), gate-free (`wChainGF_gateFree`),
**covariant**, and **fails `NoStrandedIntro`** (`wChainGF_not_noStrandedIntro`) —
all three shipped and axiom-clean.  So the head-unrestricted form of §2's
obligation is false on a chain squarely inside the covariant gate-free domain.

⭐ It is excluded from row B's domain by one thing only, and here it is: -/

/-- ⛔ The refuting chain's head **is** a loan introduction — so it is outside
row B, and `CovariantNonIntroNoStranded` is *not* refuted by it. -/
theorem wChainGF_headIsLoanIntroP {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    (StrandedIntroRefuted.wChainGF (D := D) (Δ := Δ) (Γ := Γ)).HeadIsLoanIntroP :=
  Or.inl (Or.inl (by
    simp [Gen.asMutLoanSameLast?,
      SubtypeVT.descMutLoanSame?, StrandedIntroRefuted.hIntro]))

/-- ⛔ The *other* shipped refuter of `reachable_noStrandedIntro`
(`StrandedIntroRefuted.wChain = [mutLoanSame-intro, bot]`) also has a
loan-introduction head — so **both** known witnesses are outside row B. -/
theorem wChain_headIsLoanIntroP {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    (StrandedIntroRefuted.wChain (D := D) (Δ := Δ) (Γ := Γ)).HeadIsLoanIntroP :=
  Or.inl (Or.inl (by
    simp [Gen.asMutLoanSameLast?, SubtypeVT.descMutLoanSame?,
      StrandedIntroRefuted.hIntro]))

/-- ⭐ The near-miss, in one statement: a reachable gate-free covariant chain
that breaks `NoStrandedIntro` **and** has a loan-introduction head. -/
theorem strandedIntro_witness_is_headIntro {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} :
    (StrandedIntroRefuted.wChainGF (D := D) (Δ := Δ) (Γ := Γ)).Reachable ∧
      ¬ (StrandedIntroRefuted.wChainGF (D := D) (Δ := Δ) (Γ := Γ)).AnyGate ∧
      ¬ (StrandedIntroRefuted.wChainGF (D := D) (Δ := Δ) (Γ := Γ)).NoStrandedIntro ∧
      (StrandedIntroRefuted.wChainGF (D := D) (Δ := Δ) (Γ := Γ)).HeadIsLoanIntroP :=
  ⟨StrandedIntroRefuted.wChainGF_reachable,
    StrandedIntroRefuted.wChainGF_gateFree,
    StrandedIntroRefuted.wChainGF_not_noStrandedIntro,
    wChainGF_headIsLoanIntroP⟩

/-! ## §5 — ⭐⭐ THE LEAF SCOREBOARD, AS A THEOREM

⚠ **Slot arithmetic must be machine-checked, not asserted.**  A count in a report
compiles no matter what; this theorem does not.  If a leaf is dropped, renamed or
silently absorbed, `rowB_of_leaves` stops type-checking.

**Row B rests on exactly FIVE leaf propositions**, and every earlier step is
landed and axiom-clean.  One of the five (`CovariantHunf`) is laneScanW's; the
other four are laneLoanW's column. -/
theorem rowB_of_leaves
    (L1 : CovariantHunf)                 -- ⇒ Assembly.AdtResidual @cov (laneScanW's `Hunf`)
    (L2 : CovariantMutLoanRightArm)      -- ⇒ half of Assembly.GatedGuardResidual @cov
    (L3 : CovariantForgetGateArm)        -- ⇒ the other half (arm 15 on EndsInGate)
    (L4 : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed)
            (ctor : Nat), EndElimResidual D Δ Γ .covariant hD ctor)
    (L5 : CovariantNonIntroNoStranded) :
    Block1HclassRows.CovariantNonIntroCovered :=
  covariantNonIntroCovered_of_residuals
    (fun hD ctor =>
      ⟨adtResidual_covariant_of_hunf L1 hD,
        gatedGuardResidual_covariant_of_two L2 L3 hD,
        L4 hD ctor⟩)
    L5

end Block1RowBFromGlobal
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.not_holdsInvGated_of_ne_invariant
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.invGatedResidual_of_ne_invariant
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.gateResidual_of_ne_contravariant
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.adtResidual_covariant_of_hunf
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.covariantGlobalResiduals_of_hunf
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.isGated_covariant_iff
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.lastIsGated_covariant_disposition
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.gatedGuardResidual_covariant_of_two
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.covariantMutLoanRightArm_of_forget
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.covariantMutLoanRightForget_of_split
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.forgetGateBack?_isSome_of_endsInGate
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.covariantForgetGateArm_of_frontSteps
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.not_covariantShaped
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.noStrandedIntro_cons_iff_of_not_isIntro
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.noStrandedIntro_iff_tail_of_not_headIntro
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.covariantNonIntroNoStranded_of_halves
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.rowB_of_leaves
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.covered_of_blockView_covariant
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.covariantNonIntroCovered_of_residuals
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.strandedIntro_witness_is_headIntro
#print axioms BorrowCheck.BC.Block1RowBFromGlobal.wChain_headIsLoanIntroP
end Audit
