/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.BlockComparison —
  **was a scratch experiment; now load-bearing.**

  ⛔ **STALE AS OF THE PROMOTION — this module IS now in the shipped `BC`
  closure** (`lake build BC`, via `BC/Proofs/Transitivity.lean` →
  `Scratch/Assembly.lean`).  It stays under `Scratch/` and stays registered in
  `Scratch.lean`, so it is now checked by **both** targets; but it is no longer
  "outside the construction", and a change here can redden `lake build BC`.

  Item (d) of `reports/report-d-investigation.md`.

  `Scratch/ChainCombination.lean` proves `composeFuel`'s chain-level coverage
  under `GenChain.AllCovBase`, which `Scratch/CovBaseResidue.lean` §6 shows is
  exactly "`p = covariant` and the chain holds no `Gen.subst` block" — and §7 of
  that module exhibits a reachable chain that *does* hold one.  So the coverage
  argument has to be re-run on chains with blocks in them.

  This module does that for the **comparison** fragment, and only for it.  The
  split it establishes is:

  * §1–§5 ✅ the comparison rows widen to blocks, uniformly and without a
    `Normal` hypothesis, because a block's family is read off its *declared
    type's head* and `Value.substDecl` preserves that head;
  * §5 ⚠ one family does not: `Fam.mutBorrow`, whose chain guard cannot read a
    block.  ⚠⚠ That exclusion is **permanent, not a to-do**: the promise child
    of a mutable-borrow block sits at `p.reverse`, `Gen.npromoAt` is
    polarity-indexed, and `SubtypeVT.npromoAt_add_reverse` says the two
    polarities charge *complementary* halves of each premise — so `Descends`'s
    first component is not merely unproved but false in general
    (`Scratch/Coverage.lean:1536–1566`, `Step/Loans.lean:1745`).  This is why
    `Gen.asMutBorrowBlkF?` hands the promise child **bare**;
  * §8 ⚠⚠ the **special** rows do not widen at all, and that is a theorem, not
    an open question: the rows the two walks consume conclude that a *pair
    redex* fires, and `Gen.pairStep?` / `Gen.pairContract?` answer `none` on
    every pair containing a block.

  Nothing here is imported by `BorrowCheck.BC`.  It contains **no `sorry`** and
  **no `axiom`**.

  ⚠ Every declaration below is **new**.  No existing declaration is modified.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ChainCombination
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetCoverage

namespace BorrowCheck.BC
namespace Coverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the family of a declared type, read off its head

A `Gen.subst` block has endpoints `σ.substDecl T_d αs τs` and
`σ.substDecl T_d αs' τs'` — **the same σ on both sides**.  So both endpoints
have the same head, and the head is σ's head unless σ is a type variable.  That
is what lets a block be classified at all.

`.adt` and `.cons` both answer `Fam.adt`, exactly as `SubtypeT.fam?` sends all
four ADT rules there; §5 shows that is forced, because `Subtype-Cons-Adt` has a
`.cons` left endpoint and an `.adt` right one. -/

/-- **The comparison family a declared type presents.**  `none` on the three
    shapes that present no comparison: a type variable (whose head is whatever
    the argument list supplies), a literal, and `⊥`. -/
def _root_.BorrowCheck.BC.Value.blockFam? : Value → Option Fam
  | .box _ => some .box
  | .tuple _ => some .tuple
  | .mutLoan _ _ => some .mutLoan
  | .shrLoan _ _ => some .shrLoan
  | .mutBorrow _ _ _ => some .mutBorrow
  | .shrBorrow _ _ => some .shrBorrow
  | .adt _ _ _ => some .adt
  | .cons _ _ _ _ _ => some .adt
  | .var _ => none
  | .lit _ => none
  | .bot _ => none

/-- ✅ **`Value.substDecl` preserves the family of every shape that has one.**

    This is §185's head-preservation table, stated as the single fact the
    classification needs rather than as a pair-by-pair non-adjacency.  The only
    non-head-preserving shape is `.var`, and `blockFam?` already answers `none`
    there — so **no `Normal` hypothesis is required at this layer**, which is a
    strict improvement on the shape §173.3 predicted. -/
theorem Value.blockFam?_substDecl {σ : Value} {F : Fam} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (h : σ.blockFam? = some F) :
    (σ.substDecl T_d αs τs).blockFam? = some F := by
  cases σ with
  | box _ => rw [Value.substDecl]; exact h
  | tuple _ => rw [Value.substDecl]; exact h
  | mutLoan _ _ => rw [Value.substDecl]; exact h
  | shrLoan _ _ => rw [Value.substDecl]; exact h
  | mutBorrow _ _ _ => rw [Value.substDecl]; exact h
  | shrBorrow _ _ => rw [Value.substDecl]; exact h
  | adt _ _ _ => rw [Value.substDecl]; exact h
  | cons _ _ _ _ _ => rw [Value.substDecl]; exact h
  | var _ => exact absurd h (by simp [Value.blockFam?])
  | lit _ => exact absurd h (by simp [Value.blockFam?])
  | bot _ => exact absurd h (by simp [Value.blockFam?])

/-! ## §2 — `famB?`: the family of a chain element, blocks included

⚠ This is a **new** function, deliberately placed *alongside* `Gen.fam?` rather
than widening it in place: `Gen.fam?` is read by nine declarations in
`ChainCombination` and widening it would disturb all of them. -/

/-- **The family of a chain element, blocks included.**  Agrees with `Gen.fam?`
    on `base` by construction, and reads a block off its declared type. -/
def _root_.BorrowCheck.BC.Gen.famB? {p : Variance} {a b : Value} :
    Gen D Δ Γ p a b → Option Fam
  | .base h => h.fam?
  | .subst _ σ _ _ _ _ _ _ _ _ _ _ _ => σ.blockFam?
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => none
  | .flip _ => none
  | .both _ _ => none

/-- `famB?` extends `fam?`: it answers `some` at least as often. -/
theorem Gen.famB?_of_fam? {p : Variance} {a b : Value} {g : Gen D Δ Γ p a b}
    {F : Fam} (h : g.fam? = some F) : g.famB? = some F := by
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h (by simp [Gen.fam?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h (by simp [Gen.fam?])
  | flip _ => exact absurd h (by simp [Gen.fam?])
  | both _ _ => exact absurd h (by simp [Gen.fam?])

/-! ## §3 — the endpoint reading

The whole adjacency argument of §5 rests on two lemmas, one per endpoint: an
element that has a family **pins both of its endpoints' heads to that family**.
For a `base` that is the ten comparison rules' endpoint equations read off; for
a block it is §1.

⚠ This replaces `fam_agree`'s eight `LeftShape` lemmas and its nineteen-arm
`cases` by a pair of statements that do not mention adjacency at all.  §185.3
item 3 predicted that lifting `fam_agree` to `Gen` "needs a new arm"; it in fact
needs a **different argument**, and the different one is shorter. -/

/-- ✅ **An element's family is its left endpoint's family.** -/
theorem Gen.blockFam?_left {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    {F : Fam} (h : g.famB? = some F) : a.blockFam? = some F := by
  cases g with
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ => exact Value.blockFam?_substDecl h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h (by simp [Gen.famB?])
  | flip _ => exact absurd h (by simp [Gen.famB?])
  | both _ _ => exact absurd h (by simp [Gen.famB?])
  | base h₀ =>
      cases h₀ with
      | contravariant _ =>
          exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?])
      | invariant _ _ =>
          exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?])
      | covariant g₀ =>
          cases g₀ with
          | box hv _ _ => subst hv; exact h
          | tuple hv _ _ _ => subst hv; exact h
          | mutLoan hv _ _ _ => subst hv; exact h
          | shrLoan hv _ _ _ => subst hv; exact h
          | mutBorrow hv _ _ _ _ => subst hv; exact h
          | shrBorrow hv _ _ _ => subst hv; exact h
          | adt hv _ _ _ _ _ => subst hv; exact h
          | cons hv _ _ _ _ => subst hv; exact h
          | consAdt _ hv _ _ _ _ _ _ => subst hv; exact h
          | adtStruct _ hv _ _ _ _ _ _ => subst hv; exact h
          | refl _ =>
              exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?, SubtypeT.fam?])
          | mutLoanSame _ _ _ =>
              exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?, SubtypeT.fam?])
          | shrLoanRight _ _ _ =>
              exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?, SubtypeT.fam?])
          | mutLoanDeadLeft _ _ _ _ =>
              exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?, SubtypeT.fam?])
          | shrLoanDeadLeft _ _ _ _ =>
              exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?, SubtypeT.fam?])
          | mutLoanRight _ _ _ _ =>
              exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?, SubtypeT.fam?])
          | bot _ _ _ _ =>
              exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?, SubtypeT.fam?])
          | mutBorrowDeadRight _ _ _ _ _ =>
              exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?, SubtypeT.fam?])
          | shrBorrowDeadRight _ _ _ _ =>
              exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?, SubtypeT.fam?])

/-- ✅ **…and its right endpoint's family.**  ⚠ Note `Subtype-Cons-Adt` has a
    `.cons` left endpoint and an `.adt` right one, and `Subtype-Adt-Struct` the
    reverse — so this lemma is *false* for any refinement of `Fam` that
    separates the two.  The four-ADT-rules-one-family choice is forced, not
    convenient. -/
theorem Gen.blockFam?_right {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    {F : Fam} (h : g.famB? = some F) : b.blockFam? = some F := by
  cases g with
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ => exact Value.blockFam?_substDecl h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h (by simp [Gen.famB?])
  | flip _ => exact absurd h (by simp [Gen.famB?])
  | both _ _ => exact absurd h (by simp [Gen.famB?])
  | base h₀ =>
      cases h₀ with
      | contravariant _ =>
          exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?])
      | invariant _ _ =>
          exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?])
      | covariant g₀ =>
          cases g₀ with
          | box _ hv' _ => subst hv'; exact h
          | tuple _ hv' _ _ => subst hv'; exact h
          | mutLoan _ hv' _ _ => subst hv'; exact h
          | shrLoan _ hv' _ _ => subst hv'; exact h
          | mutBorrow _ hv' _ _ _ => subst hv'; exact h
          | shrBorrow _ hv' _ _ => subst hv'; exact h
          | adt _ hv' _ _ _ _ => subst hv'; exact h
          | cons _ hv' _ _ _ => subst hv'; exact h
          | consAdt _ _ hv' _ _ _ _ _ => subst hv'; exact h
          | adtStruct _ _ hv' _ _ _ _ _ => subst hv'; exact h
          | refl _ =>
              exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?, SubtypeT.fam?])
          | mutLoanSame _ _ _ =>
              exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?, SubtypeT.fam?])
          | shrLoanRight _ _ _ =>
              exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?, SubtypeT.fam?])
          | mutLoanDeadLeft _ _ _ _ =>
              exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?, SubtypeT.fam?])
          | shrLoanDeadLeft _ _ _ _ =>
              exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?, SubtypeT.fam?])
          | mutLoanRight _ _ _ _ =>
              exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?, SubtypeT.fam?])
          | bot _ _ _ _ =>
              exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?, SubtypeT.fam?])
          | mutBorrowDeadRight _ _ _ _ _ =>
              exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?, SubtypeT.fam?])
          | shrBorrowDeadRight _ _ _ _ =>
              exact absurd h (by simp [Gen.famB?, SubtypeVT.fam?, SubtypeT.fam?])

/-! ## §4 — adjacency, in one line

`fam_agree` (`ChainCombination.lean:319`) is a nineteen-arm `cases` resting on
eight `LeftShape` lemmas.  Over `Gen`, with §3 in hand, the same statement is a
single `Option.some.inj`: the two elements *share* the value between them, and
§3 says each of them reads its family off that value. -/

/-- ✅ **Two adjacent elements that have families have the same family** —
    blocks included, at any variance, with no `Normal` hypothesis. -/
theorem genB_fam_agree {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) {F F' : Fam} (hg : g.famB? = some F)
    (hh : h.famB? = some F') : F = F' :=
  Option.some.inj ((Gen.blockFam?_right g hg).symm.trans (Gen.blockFam?_left h hh))

/-! ## §5 — the element view, and the one shape it cannot read -/

/-- ⚠⚠ **The one declared-type head whose blocked view cannot exist**: a block
    over a mutable borrow.

    `Gen.asMutBorrowBlkF?` (`Step/Loans.lean:1561`) *does* construct both
    children of such a block — but it hands the promise child **bare**, with no
    `Descends`, and `Gen.asMutBorrowB?` (which `GenChain.asMutBorrow?` consumes)
    demands one.  ⚠ The missing obligation is **false**, not merely unproved:
    the promise child lives at `p.reverse`, `Gen.npromoAt` is polarity-indexed,
    and `SubtypeVT.npromoAt_add_reverse` says the two polarities charge
    *complementary* halves of each premise.  See `Scratch/Coverage.lean`
    §1530–§1566 and `Step/Loans.lean:1745`.

    So this hypothesis names a **structural boundary**, not a to-do. -/
def _root_.BorrowCheck.BC.Gen.IsMutBorrowBlock {p : Variance} {a b : Value} :
    Gen D Δ Γ p a b → Prop
  | .subst _ (.mutBorrow _ _ _) _ _ _ _ _ _ _ _ _ _ _ => True
  | _ => False

/-- ✅ **An element with a family is read by that family's blocked view** —
    blocks included, except the mutable-borrow block of §7.

    The `base` arm delegates to `elem_famView` / `elem_famViewB` verbatim, so
    nothing about the existing argument changes; the eight block arms are `rfl`
    against the `Blk`/`F`/`B` tower of §70/§146. -/
theorem elem_famViewB_of_famB? {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) {F : Fam} (hf : g.famB? = some F)
    (hmb : ¬ Gen.IsMutBorrowBlock g) : Gen.FamViewB g hnr F := by
  cases g with
  | base h => exact elem_famViewB (Gen.base h) hnr F (elem_famView (Gen.base h) hnr hf)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hf (by simp [Gen.famB?])
  | flip _ => exact absurd hf (by simp [Gen.famB?])
  | both _ _ => exact absurd hf (by simp [Gen.famB?])
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | box _ => injection hf with e; subst e; exact rfl
      | tuple _ => injection hf with e; subst e; exact rfl
      | mutLoan _ _ => injection hf with e; subst e; exact rfl
      | shrLoan _ _ => injection hf with e; subst e; exact rfl
      | shrBorrow _ _ => injection hf with e; subst e; exact rfl
      | adt _ _ _ => injection hf with e; subst e; exact rfl
      | cons _ _ _ _ _ => injection hf with e; subst e; exact rfl
      | mutBorrow _ _ _ => exact absurd trivial hmb
      | var _ => exact absurd hf (by simp [Gen.famB?, Value.blockFam?])
      | lit _ => exact absurd hf (by simp [Gen.famB?, Value.blockFam?])
      | bot _ => exact absurd hf (by simp [Gen.famB?, Value.blockFam?])

/-! ## §6 — the chain lifts, and the payoff

⚠ `chain_famView_single` and `chain_famView_cons` (`ChainCombination.lean:649`,
`:683`) are stated over `Gen.FamViewB`, not over `fam?` — so they are reused
here **verbatim**.  Only the two steps that produce a `FamViewB` are new. -/

/-- A chain all of whose elements are comparisons of family `F`, blocks
    included. -/
def _root_.BorrowCheck.BC.GenChain.AllFamB {p : Variance} (F : Fam) :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.famB? = some F
  | _, _, .cons g c => g.famB? = some F ∧ GenChain.AllFamB F c

/-- A chain every element of which is *some* comparison, blocks included. -/
def _root_.BorrowCheck.BC.GenChain.AllComparisonB {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.famB?.isSome = true
  | _, _, .cons g c => g.famB?.isSome = true ∧ GenChain.AllComparisonB c

/-- ⚠ …and holds no mutable-borrow block (§7). -/
def _root_.BorrowCheck.BC.GenChain.NoMutBorrowBlock {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => ¬ Gen.IsMutBorrowBlock g
  | _, _, .cons g c => ¬ Gen.IsMutBorrowBlock g ∧ GenChain.NoMutBorrowBlock c

/-- …and against a whole chain. -/
theorem genB_chain_fam_agree {p : Variance} {a m : Value} (g : Gen D Δ Γ p a m) :
    {b : Value} → (c : GenChain D Δ Γ p m b) → {F F' : Fam} →
    g.famB? = some F → GenChain.AllFamB F' c → F = F'
  | _, .single h, _, _, hg, hc => genB_fam_agree g h hg hc
  | _, .cons h _, _, _, hg, hc => genB_fam_agree g h hg hc.1

/-- ✅ **A chain uniformly of family `F` is claimed by `F`'s chain view** —
    blocks included. -/
theorem chain_famViewB {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) → (F : Fam) →
    GenChain.AllFamB F c → GenChain.NoMutBorrowBlock c →
    GenChain.FamViewC c hnr F
  | _, _, .single g, hnr, F, hall, hmb =>
      chain_famView_single g hnr F (elem_famViewB_of_famB? g hnr hall hmb)
  | _, _, .cons g t, hnr, F, hall, hmb =>
      chain_famView_cons g t hnr F
        (elem_famViewB_of_famB? g hnr.1 hall.1 hmb.1)
        (chain_famViewB t hnr.2 F hall.2 hmb.2)

/-- ✅ **An all-comparison chain is uniform in family** — blocks included. -/
theorem allComparisonB_uniform {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → GenChain.AllComparisonB c →
    ∃ F : Fam, GenChain.AllFamB F c
  | _, _, .single g, hall => by
      cases hf : g.famB? with
      | none =>
          have h1 : g.famB?.isSome = true := hall
          rw [hf] at h1
          exact absurd h1 (by simp)
      | some F => exact ⟨F, hf⟩
  | _, _, .cons g t, hall => by
      obtain ⟨F', ht⟩ := allComparisonB_uniform t hall.2
      cases hf : g.famB? with
      | none =>
          have h1 : g.famB?.isSome = true := hall.1
          rw [hf] at h1
          exact absurd h1 (by simp)
      | some F =>
          have he : F = F' := genB_chain_fam_agree g t hf ht
          subst he
          exact ⟨F, hf, ht⟩

/-- ✅✅ **The payoff: `allComparison_covered` widened to blocks.**

    On a `NoRefl` chain every element of which is a structural comparison **or a
    substitution block over a comparison-shaped declared type**, one of the
    seven all-element chain views fires — so `composeFuel`'s fallback is
    unreachable on the widened all-`C` fragment.

    ⚠ Three things this does *not* say, each of which is a separate item:
    * whether the guard the view feeds then returns `some` — `composeAdt`'s
      folded-endpoint `dite` and `composeField`'s `hsp` are untouched, exactly
      as for `allComparison_covered`;
    * anything about chains holding an introduction, an elimination or a gate —
      §8 shows those do **not** widen;
    * anything about mutable-borrow blocks — §7. -/
theorem allComparisonB_covered {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (hnr : c.NoRefl)
    (hall : GenChain.AllComparisonB c) (hmb : GenChain.NoMutBorrowBlock c) :
    (c.asBox? hnr).isSome = true ∨ (c.asTuple? hnr).isSome = true ∨
      c.asMutLoan?.isSome = true ∨ c.asShrLoan?.isSome = true ∨
      c.asMutBorrow?.isSome = true ∨ c.asShrBorrow?.isSome = true ∨
      c.asAdtHeader?.isSome = true := by
  obtain ⟨F, hF⟩ := allComparisonB_uniform c hall
  have h := chain_famViewB c hnr F hF hmb
  cases F with
  | box => exact Or.inl h
  | tuple => exact Or.inr (Or.inl h)
  | mutLoan => exact Or.inr (Or.inr (Or.inl h))
  | shrLoan => exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  | mutBorrow => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  | shrBorrow => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  | adt => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-! ## §7 — ⚠ anti-vacuity: the widened predicate is strictly weaker than
     `AllCovBase`, and it is **not** trivially true

`AllCovBase` was refuted globally (`CovBaseResidue.lean` §7), so a replacement
that happened to admit *everything* would look like progress while proving
nothing.  Both halves are checked here rather than asserted. -/

/-- ✅ **The widening is real, half 1: `AllComparisonB` strictly extends
    `AllComparison`.**  Every chain the old predicate accepts, the new one
    accepts. -/
theorem allComparisonB_of_allComparison {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → GenChain.AllComparison c →
    GenChain.AllComparisonB c
  | _, _, .single g, hall => by
      have h1 : g.fam?.isSome = true := hall
      cases hf : g.fam? with
      | none =>
          rw [hf] at h1
          exact absurd h1 (by simp)
      | some F =>
          show g.famB?.isSome = true
          rw [Gen.famB?_of_fam? hf]
          rfl
  | _, _, .cons g t, hall => by
      refine ⟨?_, allComparisonB_of_allComparison t hall.2⟩
      cases hf : g.fam? with
      | none =>
          have h1 : g.fam?.isSome = true := hall.1
          rw [hf] at h1
          exact absurd h1 (by simp)
      | some F =>
          show g.famB?.isSome = true
          rw [Gen.famB?_of_fam? hf]
          rfl

/-- ✅ **The widening is real, half 2: a block chain satisfies the new predicate
    and NOT `AllCovBase`.**  Stated as a schema over an arbitrary mutable-loan
    block, so it separates the two predicates on *every* such chain, not on a
    contrived one.  `CovBaseResidue.substArg_not_uses_noSubst` supplies the fact
    that blocks occur on reachable chains. -/
theorem block_allComparisonB_not_allCovBase {p : Variance}
    {T_d : TypeDecl} {α₀ : Option Lifetime} {σ₀ : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    {hv hwf har hα hτsh hok ps} :
    letI g : Gen D Δ Γ p _ _ :=
      Gen.subst T_d (.mutLoan α₀ σ₀) αs αs' τs τs' hv hwf har hα hτsh hok ps
    GenChain.AllComparisonB (GenChain.single g) ∧
      GenChain.NoMutBorrowBlock (GenChain.single g) ∧
      ¬ GenChain.AllCovBase (GenChain.single g) :=
  ⟨rfl, fun h => h, fun h => h⟩

/-- ⚠⚠ **…and the new predicate is NOT trivially true**: a chain holding a
    dead-left elimination fails it.  This is the check that distinguishes a
    genuine weakening from a predicate that admits everything. -/
theorem elim_not_allComparisonB {a b : Value}
    {α : Option Lifetime} {τ τ' : Value}
    (hv : a = .mutLoan α τ) (hv' : b = τ') (hd : LftDead Γ α)
    (hin : SubtypeT D Δ Γ τ τ') :
    ¬ GenChain.AllComparisonB (GenChain.single
        (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant (SubtypeT.mutLoanDeadLeft hv hv' hd hin)))) := by
  intro h
  exact absurd h (by simp [GenChain.AllComparisonB, Gen.famB?, SubtypeVT.fam?,
    SubtypeT.fam?])

/-! ## §8 — ⚠⚠ the **special** rows do not widen, and that is a theorem

`ChainCombination`'s two walks do not consume a *classification*; they consume
three **dispatch** statements — `pred_of_elim_pairStep` (`:1270`),
`succ_of_intro_pairStep` (`:1502`) and `Gen.pairContract?_isSome_of_gate_cmp`
(`:2221`) — each of which concludes that a **pair redex fires**.

`Gen.pairRewriteStep?` and `Gen.pairContract?` (`Step/Loans.lean`) answer `none`
unless *both* elements are `base`; their own docstring says so.  So all three
conclusions are **false** at a block, and no definition of `cls?` can repair
them.  That is what is proved below, at an arbitrary variance against an
arbitrary partner, so it cannot be an artefact of a chosen witness. -/

/-- A `Gen.subst` block, opaque in its declared type. -/
def _root_.BorrowCheck.BC.Gen.IsBlock {p : Variance} {a b : Value} :
    Gen D Δ Γ p a b → Prop
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | _ => False

theorem pairRewriteStep_none_of_blockL {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) (hb : Gen.IsBlock g) :
    g.pairRewriteStep? h = none := by
  cases g with
  | base _ => exact absurd hb id
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hb id
  | flip _ => exact absurd hb id
  | both _ _ => exact absurd hb id

theorem pairRewriteStep_none_of_blockR {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) (hb : Gen.IsBlock h) :
    g.pairRewriteStep? h = none := by
  cases g with
  | base _ =>
      cases h with
      | base _ => exact absurd hb id
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hb id
      | flip _ => exact absurd hb id
      | both _ _ => exact absurd hb id
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

theorem cancel_none_of_blockL {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) (hb : Gen.IsBlock g) :
    g.cancel? h = none := by
  cases g with
  | base _ => exact absurd hb id
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hb id
  | flip _ => exact absurd hb id
  | both _ _ => exact absurd hb id

theorem cancel_none_of_blockR {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) (hb : Gen.IsBlock h) :
    g.cancel? h = none := by
  cases h with
  | base _ => exact absurd hb id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hb id
  | flip _ => exact absurd hb id
  | both _ _ => exact absurd hb id
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [Gen.cancel?, Gen.cancelMut?, Gen.cancelShr?,
        Gen.asMutLoanDeadLeftFirst?, Gen.asShrLoanDeadLeftFirst?]
      rcases hx : g.asMutLoanSameLast? with _ | wg
      case none =>
          rcases hy : g.asShrLoanRightLast? with _ | wg'
          case none => rfl
          case some => rfl
      case some =>
          rcases hy : g.asShrLoanRightLast? with _ | wg'
          case none => rfl
          case some => rfl

/-- ⚠⚠ **No pair whose LEFT element is a block is ever a local rewrite.** -/
theorem pairStep_none_of_blockL {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) (hb : Gen.IsBlock g) :
    g.pairStep? h = none := by
  simp only [Gen.pairStep?, cancel_none_of_blockL g h hb,
    pairRewriteStep_none_of_blockL g h hb]

/-- ⚠⚠ …nor one whose RIGHT element is. -/
theorem pairStep_none_of_blockR {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) (hb : Gen.IsBlock h) :
    g.pairStep? h = none := by
  simp only [Gen.pairStep?, cancel_none_of_blockR g h hb,
    pairRewriteStep_none_of_blockR g h hb]

/-- ⚠⚠ **…and never a contraction either**, whatever the classical guard
    decides.  This is the row that kills `gate_gateOut`'s `(G, C)` alternative:
    it has no escape disjunct at all. -/
theorem pairContract_none_of_blockL {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) (hb : Gen.IsBlock g) :
    g.pairContract? h = none := by
  simp only [Gen.pairContract?]
  split
  case isTrue =>
      cases g with
      | base _ => exact absurd hb id
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hb id
      | flip _ => exact absurd hb id
      | both _ _ => exact absurd hb id
  case isFalse => rfl

theorem pairContract_none_of_blockR {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) (hb : Gen.IsBlock h) :
    g.pairContract? h = none := by
  simp only [Gen.pairContract?]
  split
  case isTrue =>
      cases g with
      | base _ =>
          cases h with
          | base _ => exact absurd hb id
          | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
          | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hb id
          | flip _ => exact absurd hb id
          | both _ _ => exact absurd hb id
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
      | flip _ => rfl
      | both _ _ => rfl
  case isFalse => rfl

/-! ### §8.2 — the consequence: a two-element chain that **nothing** claims

§8.1 refutes the three dispatch rows.  This subsection turns that into a
refutation of the *statement* `covBase_coveredOrLastGate` proves: a mutable-loan
block followed by `Subtype-MutableLoan-Dead-Left` is `NoRefl`, `Normal`,
covariant and `AllUses GenKinds.baseOrSubst`, and **every one of the fourteen
alternatives declines it**.

⚠ Each alternative declines for a *different* reason — the head's declared type
is a loan, or the head is not a base, or the last element is not an
introduction, or no pair is a redex — which is what makes this a wall rather
than a coincidence.

⚠⚠ **This is a wall, not yet a counterexample to the construction**: it exhibits
a well-typed chain in the domain, not a *reachable* one.  See §D.2.4 of
`reports/report-d-investigation.md`. -/

/-- A block over a mutable-loan declared type. -/
def _root_.BorrowCheck.BC.Gen.IsMutLoanBlock {p : Variance} {a b : Value} :
    Gen D Δ Γ p a b → Prop
  | .subst _ (.mutLoan _ _) _ _ _ _ _ _ _ _ _ _ _ => True
  | _ => False

theorem Gen.IsBlock.of_mutLoan {p : Variance} {a b : Value}
    {g : Gen D Δ Γ p a b} (h : Gen.IsMutLoanBlock g) : Gen.IsBlock g := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact trivial
  | base _ => exact absurd h id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | flip _ => exact absurd h id
  | both _ _ => exact absurd h id

/-- The element-level profile of a mutable-loan block: every view except the
    mutable-loan one declines it. -/
theorem mutLoanBlock_elemProfile {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hg : Gen.IsMutLoanBlock g) (hnr : g.isRefl? = none) :
    (g.asBoxB? hnr) = none ∧ (g.asTupleB? hnr) = none ∧
    g.asShrLoanB? = none ∧ g.asMutBorrowB? = none ∧ g.asShrBorrowB? = none ∧
    g.asAdtHeader? = none ∧
    g.asMutLoanDeadLeftFirst? = none ∧ g.asShrLoanDeadLeftFirst? = none ∧
    g.asMutLoanRightLast? = none := by
  cases g with
  | base _ => exact absurd hg id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | flip _ => exact absurd hg id
  | both _ _ => exact absurd hg id
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ =>
      cases σ with
      | mutLoan _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | box _ => exact absurd hg id
      | tuple _ => exact absurd hg id
      | shrLoan _ _ => exact absurd hg id
      | mutBorrow _ _ _ => exact absurd hg id
      | shrBorrow _ _ => exact absurd hg id
      | adt _ _ _ => exact absurd hg id
      | cons _ _ _ _ _ => exact absurd hg id
      | var _ => exact absurd hg id
      | lit _ => exact absurd hg id
      | bot _ => exact absurd hg id

/-- ✅ …and it is in the widened domain: `Normal` does not remove it, it uses
    only `baseOrSubst`, and it is not a reflexivity. -/
theorem mutLoanBlock_domain {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : Gen.IsMutLoanBlock g) :
    g.handOut? = none ∧ g.Uses GenKinds.baseOrSubst ∧ g.isRefl? = none := by
  cases g with
  | base _ => exact absurd hg id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | flip _ => exact absurd hg id
  | both _ _ => exact absurd hg id
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ =>
      cases σ with
      | mutLoan _ _ => exact ⟨rfl, trivial, rfl⟩
      | box _ => exact absurd hg id
      | tuple _ => exact absurd hg id
      | shrLoan _ _ => exact absurd hg id
      | mutBorrow _ _ _ => exact absurd hg id
      | shrBorrow _ _ => exact absurd hg id
      | adt _ _ _ => exact absurd hg id
      | cons _ _ _ _ _ => exact absurd hg id
      | var _ => exact absurd hg id
      | lit _ => exact absurd hg id
      | bot _ => exact absurd hg id

/-- ⚠⚠ **The shape `covBase_coveredOrLastGate` cannot claim.** -/
theorem blockThenElim_uncovered {a m : Value}
    (blk : Gen D Δ Γ .covariant a m) (hblk : Gen.IsMutLoanBlock blk)
    {α₂ : Option Lifetime} {τ₂ τ₃ : Value}
    (hw : m = .mutLoan α₂ τ₂) (hd : LftDead Γ α₂)
    (hin : SubtypeT D Δ Γ τ₂ τ₃)
    (hnr : (GenChain.cons blk (GenChain.single
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.mutLoanDeadLeft hw rfl hd hin))))).NoRefl) :
    letI elm : Gen D Δ Γ .covariant m τ₃ :=
      Gen.base (.covariant (SubtypeT.mutLoanDeadLeft hw rfl hd hin))
    ((GenChain.cons blk (GenChain.single elm)).asBox? hnr) = none ∧
    ((GenChain.cons blk (GenChain.single elm)).asTuple? hnr) = none ∧
    (GenChain.cons blk (GenChain.single elm)).asMutLoan? = none ∧
    (GenChain.cons blk (GenChain.single elm)).asShrLoan? = none ∧
    (GenChain.cons blk (GenChain.single elm)).asMutBorrow? = none ∧
    (GenChain.cons blk (GenChain.single elm)).asShrBorrow? = none ∧
    (GenChain.cons blk (GenChain.single elm)).asAdtHeader? = none ∧
    (GenChain.cons blk (GenChain.single elm)).asMutLoanSame? = none ∧
    (GenChain.cons blk (GenChain.single elm)).asShrLoanRight? = none ∧
    (GenChain.cons blk (GenChain.single elm)).asMutLoanDeadLeft? = none ∧
    (GenChain.cons blk (GenChain.single elm)).asShrLoanDeadLeft? = none ∧
    (GenChain.cons blk (GenChain.single elm)).asLoanCancel? = none ∧
    (GenChain.cons blk (GenChain.single elm)).asMutLoanRight? = none ∧
    ¬ GenChain.LastIsGate (GenChain.cons blk (GenChain.single elm)) := by
  have hb : Gen.IsBlock blk := Gen.IsBlock.of_mutLoan hblk
  have ht : (GenChain.single (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
      (p := .covariant)
      (.covariant (SubtypeT.mutLoanDeadLeft hw rfl hd hin)))).asMutLoan?
      = none := rfl
  have hlast : (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.mutLoanDeadLeft hw rfl hd hin))).asMutLoanRightLast?
      = none := rfl
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ :=
    mutLoanBlock_elemProfile blk hblk hnr.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_1 => simp only [GenChain.asBox?, e1]
  case refine_2 => simp only [GenChain.asTuple?, e2]
  case refine_3 =>
      rcases hx : blk.asMutLoanB? with _ | w
      case none => simp only [GenChain.asMutLoan?, hx]
      case some => simp only [GenChain.asMutLoan?, hx]; rfl
  case refine_4 => simp only [GenChain.asShrLoan?, e3]
  case refine_5 => simp only [GenChain.asMutBorrow?, e4]
  case refine_6 => simp only [GenChain.asShrBorrow?, e5]
  case refine_7 => simp only [GenChain.asAdtHeader?, e6]
  case refine_8 =>
      -- ⚠ No longer `rfl` after `lanefg2`'s R1 fold: the `cons`/`none` branch of
      -- `GenChain.asMutLoanSame?` now whnf's `blk.asMutLoanSameLast?`, and `blk`
      -- is symbolic here, so the reduction is stuck.  The claim is still TRUE —
      -- the trailing element is a dead-left elimination whose right end is not a
      -- loan, so `Gen.asMutLoanBlk?` declines on it and the arm answers `none`.
      exact GenChain.asMutLoanSame?_cons_single_eq_none blk _ rfl
        (GenChain.endReadArm?_eq_none_of_blk blk _ rfl)
  case refine_9 =>
      -- ⚠ The shared mirror of `refine_8`: once `GenChain.shrEndReadArm?` is wired
      -- into `asShrLoanRight?`, this too whnf's `blk.asShrLoanRightLast?` on a
      -- symbolic `blk` and `rfl` is stuck.  The claim is still TRUE — the
      -- trailing element's right end is not a shared loan, so `Gen.asShrLoanBlk?`
      -- declines and the arm answers `none`.  Robust to the wiring toggling.
      first
        | exact GenChain.asShrLoanRight?_cons_single_eq_none blk _ rfl
            (GenChain.shrEndReadArm?_eq_none_of_blk blk _ rfl)
        | rfl
  case refine_10 => simp only [GenChain.asMutLoanDeadLeft?, e7]
  case refine_11 => simp only [GenChain.asShrLoanDeadLeft?, e8]
  case refine_12 =>
      simp only [GenChain.asLoanCancel?,
        pairStep_none_of_blockL blk _ hb, pairContract_none_of_blockL blk _ hb]
  case refine_13 => simp only [GenChain.asMutLoanRight?, hlast, e9, ht]
  case refine_14 =>
      rintro (h | h)
      case inl =>
          exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
      case inr =>
          exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])

/-- ✅ …and the chain really is in the widened domain. -/
theorem blockThenElim_domain {a m : Value}
    (blk : Gen D Δ Γ .covariant a m) (hblk : Gen.IsMutLoanBlock blk)
    {α₂ : Option Lifetime} {τ₂ τ₃ : Value}
    (hw : m = .mutLoan α₂ τ₂) (hd : LftDead Γ α₂)
    (hin : SubtypeT D Δ Γ τ₂ τ₃) :
    letI elm : Gen D Δ Γ .covariant m τ₃ :=
      Gen.base (.covariant (SubtypeT.mutLoanDeadLeft hw rfl hd hin))
    (GenChain.cons blk (GenChain.single elm)).Normal ∧
    (GenChain.cons blk (GenChain.single elm)).AllUses GenKinds.baseOrSubst ∧
    (GenChain.cons blk (GenChain.single elm)).NoRefl := by
  obtain ⟨d1, d2, d3⟩ := mutLoanBlock_domain blk hblk
  exact ⟨⟨d1, rfl⟩, ⟨d2, trivial⟩, ⟨d3, rfl⟩⟩

end Coverage

/-! ## §9 — axiom audit -/

#print axioms BorrowCheck.BC.Coverage.allComparisonB_covered
#print axioms BorrowCheck.BC.Coverage.genB_fam_agree
#print axioms BorrowCheck.BC.Coverage.allComparisonB_of_allComparison
#print axioms BorrowCheck.BC.Coverage.block_allComparisonB_not_allCovBase
#print axioms BorrowCheck.BC.Coverage.elim_not_allComparisonB
#print axioms BorrowCheck.BC.Coverage.pairStep_none_of_blockL
#print axioms BorrowCheck.BC.Coverage.pairStep_none_of_blockR
#print axioms BorrowCheck.BC.Coverage.pairContract_none_of_blockL
#print axioms BorrowCheck.BC.Coverage.pairContract_none_of_blockR
#print axioms BorrowCheck.BC.Coverage.blockThenElim_uncovered
#print axioms BorrowCheck.BC.Coverage.blockThenElim_domain

end BorrowCheck.BC
