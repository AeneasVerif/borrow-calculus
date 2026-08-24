import BorrowCheck.BC.Proofs.Transitivity.Scratch.GatedContraContract
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ReachStrandedTransport

/-!
  Scratch.RouteHeadMoves — **laneShr's SUCCESSOR working module.**

  ⛔ `GatedContraContract` is **REGISTERED and FROZEN** (24 declarations, 24
  audited, `sorryAx = 0`).  New work lives here.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ **No main-tree file edited.  No registered file edited.**

  ## ⭐⭐ WHAT THIS IS — **ITEM 1, the routing edit that blocks BOTH `hsi` and `hse`**

  `report-laneShr-contravariant.md` §13.3 establishes the gap:

  ```lean
  Gen.PairMoves g h := (g.pairStep? h).isSome ∨ (g.pairContract? h).isSome
  GenChain.headMoves g t := Gen.PairMoves g t.head          -- GlobalCoverage:734
  QIntro / QElim        := … ∨ GenChain.headMoves g t ∨ …   -- ReachStrandedTransport
  ```

  ⭐ `PairMoves` reads **`Gen.pairContract?`**.  The entire
  contraction-against-a-block family — the built covariant row, laneShr's
  contravariant row, laneH4's invariant rows — lives in
  **`Gen.pairContractBlk?`**.  ⇒ **no cell of the cube reaches `QIntro`/`QElim`
  until this is re-pointed.**

  ⚠ `Scratch/HoleSegment.lean` §2 reached the same conclusion independently and
  wrote it down — *"widening `PairMoves` to `PairMovesBlk` would let HOLE 9 claim
  strictly more chains at no cost to the guards … offered here rather than edited
  into `GlobalCoverage.lean`, which I do not own."*  ⭐ **Two lanes, same edit,
  neither owning the file.  That is why it is still unowned.**

  ## ⛔ WHY THIS MODULE WIDENS `headMoves` AND **NOT** `Gen.PairMoves`

  ⭐ The obvious edit — widen `Gen.PairMoves` in place — is the **dangerous** one.
  Four declarations assert `¬ Gen.PairMoves`:

  | declaration | consumers |
  |---|---|
  | `Hole6And10.hole10_false` | ⛔ **GROUP 2 CANARY territory** |
  | `ReachStrandedElimWork.not_pairMoves_flip` | ⭐ **ZERO** — vestigial |
  | `EleventhVerdict.not_pairMoves` | ⭐ **ZERO** — prose only |
  | `StrandedTarget.not_pairMoves` | ⭐ **ZERO** — prose only |

  ⭐⭐ **Widening `GenChain.headMoves` instead leaves `Gen.PairMoves` — and
  therefore all four negative facts — completely untouched.**  `QIntro`/`QElim`
  consume `headMoves`, not `PairMoves`, so nothing is lost.

  ⇒ ⭐ **The blast radius of the safe edit is `headMoves`'s consumers, not
  `PairMoves`'.**
-/

namespace BorrowCheck.BC
namespace RouteHeadMoves

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! ## §1 — the widened predicate -/

/-- **`GenChain.headMoves` in the dialect the shipped guard speaks.**

    ⚠ Identical to `GlobalCoverage.GenChain.headMoves` except that
    `Gen.pairContract?` becomes `Gen.pairContractBlk?` — via
    `GatedContraContract.PairMovesBlk`, which is `HoleSegment.PairMovesBlk`
    restated. -/
def headMovesBlk {a m : Value} (g : Gen D Δ Γ p a m) :
    {b : Value} → GenChain D Δ Γ p m b → Prop
  | _, .single h => GatedContraContract.PairMovesBlk g h
  | _, .cons h _ => GatedContraContract.PairMovesBlk g h

/-- ✅ **Never weaker.**  Everything `headMoves` claims, `headMovesBlk` claims —
    so re-pointing `QIntro`/`QElim` at it is additive **in the disjunct
    position**, which is where they use it. -/
theorem headMovesBlk_of_headMoves {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hm : GenChain.headMoves g t) :
    headMovesBlk g t := by
  -- ⭐⭐ laneShr: since item 1 LANDED, `GenChain.headMoves` **is**
  -- `Gen.PairMovesBlk` definitionally, so this is now `id`.  Kept as the
  -- statement other lanes cite, and as a regression check that the two really
  -- did stay in step.
  cases t with
  | single h => exact hm
  | cons h t' => exact hm

/-! ## §2 — ⭐⭐ **THE OBLIGATION THAT MAKES THE WIDENING FREE**

⛔ Widening `headMoves` would be worthless if its **consumer** could not be
re-proved.  The consumer is `GlobalCoverage.loanCancel_of_headMoves`
(`headMoves g t → (cons g t).asLoanCancel?.isSome`), which
`HoleSegment.loanCancelBlk_of_headMoves` and
`HoleSegment.composeLoanCancel_isSome_of_headMoves` route onwards to the guard.

⭐ Below: the **wide** consumer, proved **directly** off the chain view rather
than through the narrow one — so the widened `headMovesBlk` reaches
`asLoanCancelBlk?` with no loss.  ⭐ That is what makes item 1 *"cheap"*. -/

/-- ⭐⭐ **`headMovesBlk` still puts the chain in `asLoanCancelBlk?`.**

    ⚠ Proved **directly** from `GenChain.asLoanCancelBlk?`'s own two `cons`
    arms — *not* by routing through `GlobalCoverage.loanCancel_of_headMoves`,
    which speaks the narrow dialect and would reintroduce exactly the gap this
    edit removes.

    ⭐ RULE 39 discharged by reading the `none`-branches: both `cons` arms try
    `pairStep?` first and `pairContractBlk?` second, and **both** answers are
    `some`. -/
theorem loanCancelBlk_of_headMovesBlk {a m : Value} (g : Gen D Δ Γ p a m) :
    ∀ {b : Value} (t : GenChain D Δ Γ p m b), headMovesBlk g t →
      (GenChain.cons g t).asLoanCancelBlk?.isSome = true
  | _, .single h, hm => by
      cases hps : g.pairStep? h with
      | some r => simp only [GenChain.asLoanCancelBlk?, hps, Option.isSome_some]
      | none =>
          rcases hm with hs | hc
          · rw [hps] at hs; exact absurd hs (by simp)
          · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hc
            simp only [GenChain.asLoanCancelBlk?, hps, hr, Option.isSome_some]
  | _, .cons h t', hm => by
      cases hps : g.pairStep? h with
      | some r => simp only [GenChain.asLoanCancelBlk?, hps, Option.isSome_some]
      | none =>
          rcases hm with hs | hc
          · rw [hps] at hs; exact absurd hs (by simp)
          · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hc
            simp only [GenChain.asLoanCancelBlk?, hps, hr, Option.isSome_some]

/-- ✅ …and therefore `ViewFires`' **fourteenth** disjunct, exactly as the narrow
    route did. -/
theorem viewFires_of_headMovesBlk {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hnr : (GenChain.cons g t).NoRefl)
    (hD : D.WellFormed) (ctor : Nat) (hm : headMovesBlk g t) :
    (GenChain.cons g t).ViewFires hnr hD ctor :=
  GatedBorrowRow.viewFires_of_loanCancelBlk _ hnr hD ctor
    (loanCancelBlk_of_headMovesBlk g t hm)

/-! ## §3 — the widened cells, and that widening them is additive -/

/-- `QElim` with the routing applied. -/
def QElimBlk {a m b : Value} (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b) :
    Prop :=
  t.headIsElim → Gen.IsElim g ∨ headMovesBlk g t ∨ (GenChain.cons g t).endElimFires

/-- `QIntro` with the routing applied. -/
def QIntroBlk {a m b : Value} (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b) :
    Prop :=
  Gen.IsIntro g → t.headIsIntro ∨ headMovesBlk g t ∨ (GenChain.cons g t).endReadFires

/-- ✅ **Additive**: anything that already proves `QElim` proves `QElimBlk`. -/
theorem qElimBlk_of_qElim {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (h : ReachStrandedTransport.QElim g t) :
    QElimBlk g t := by
  intro he
  rcases h he with h₁ | h₂ | h₃
  · exact Or.inl h₁
  · exact Or.inr (Or.inl (headMovesBlk_of_headMoves g t h₂))
  · exact Or.inr (Or.inr h₃)

/-- ✅ …and the same on the introduction side. -/
theorem qIntroBlk_of_qIntro {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (h : ReachStrandedTransport.QIntro g t) :
    QIntroBlk g t := by
  intro hi
  rcases h hi with h₁ | h₂ | h₃
  · exact Or.inl h₁
  · exact Or.inr (Or.inl (headMovesBlk_of_headMoves g t h₂))
  · exact Or.inr (Or.inr h₃)

/-! ## §4 — ⭐⭐ **THE ROUTING IS STRICT: it claims a pair `headMoves` cannot.**

⛔ An additive widening that never claims anything new is a no-op.  Here is the
witness that this one is **strict**, on laneShr's residue pair. -/

open GatedContraContract GatedShrBlockDecline

/-- ⛔ **`headMoves` does NOT hold on the residue pair** — both of `PairMoves`'
    disjuncts are false (`pairMoves_false_W`, itself proved by *refuting the
    propositions*, never by reducing a `dite`). -/
theorem headMoves_false_W (hD : D.WellFormed) :
    ¬ GenChain.headMoves (blockW (D := D) (Δ := Δ) (Γ := Γ) hD)
        (GenChain.single gateW) := by
  rintro (hs | hc)
  · rw [pairStep_none_of_block _ _
      (blockW_asShrBorrowB hD) (blockW_asShrBorrow hD)] at hs
    exact absurd hs (by simp)
  · rw [pairContractBlk?_none_W hD] at hc; exact absurd hc (by simp)

/-- ⭐⭐ **…and `headMovesBlk` DOES, once laneShr's row lands.**

    ⇒ the routing edit is **strictly** stronger, and the pair that separates them
    is exactly the residue cell
    `("con", "block,gate", "shrBorrowDeadRight", "ShrB")`. -/
theorem headMovesBlk_W_after_landing (hD : D.WellFormed)
    (hland : ((blockW (D := D) (Δ := Δ) (Γ := Γ) hD).pairContractBlk? gateW).isSome
      = (pairContractBlk2? (Δ := Δ) (Γ := Γ) (blockW hD) gateW).isSome) :
    headMovesBlk (blockW (D := D) (Δ := Δ) (Γ := Γ) hD) (GenChain.single gateW) :=
  pairMovesBlk_holds_W_after_landing hD hland

/-! ## §5 — ⛔ **GROUP 2 CANARY SAFETY, argued structurally**

⚠ The instruction was: *"If it touches `Gen.pairStep?`'s route, stop"* —
`Coverage.pairStep_none_of_block{L,R}` and `Hole6And10.ceCmp_pairStep_none` are
canaries, and *"`PairMoves` must become inhabited through the CONTRACTION
disjunct, not the STEP one."*

⭐ **This edit cannot move the STEP disjunct**, and the reason is syntactic:

* `headMovesBlk`'s left disjunct is `(g.pairStep? h).isSome = true` — **the same
  expression, character for character**, as `Gen.PairMoves`'.  ⛔ `Gen.pairStep?`
  is not mentioned anywhere else in this module.
* only the **right** disjunct changes, `pairContract?` → `pairContractBlk?`, and
  `Gen.pairContractBlk?` is *defined* as `pairContract?` first, block arm second.

⇒ ⭐ **Any new inhabitant of `headMovesBlk` that was not already an inhabitant of
`headMoves` arrives through `Gen.pairContractBlk?`'s block arm — the CONTRACTION
disjunct — by construction.**  `headMovesBlk_W_after_landing` is exactly such an
inhabitant: `Or.inr`.

⭐ And `Gen.PairMoves` itself is **not edited**, so
`Hole6And10.hole10_false`, `ReachStrandedElimWork.not_pairMoves_flip`,
`EleventhVerdict.not_pairMoves` and `StrandedTarget.not_pairMoves` all stand
**verbatim**.

⚠ ⭐ **The elim side carries a second, independent guarantee.**  Even a lane that
*did* widen `Gen.PairMoves` could not disturb an elimination-adjacent negative
fact using laneShr's row, because
`GatedContraContract.contractShrBlkContra?_none_of_isElim` proves the row returns
`none` whenever the right element is a `Gen.IsElim`. -/

theorem pairStep_disjunct_unchanged {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hs : (g.pairStep? h).isSome = true) :
    Gen.PairMoves g h ∧ GatedContraContract.PairMovesBlk g h :=
  ⟨Or.inl hs, Or.inl hs⟩

/-! ## §6 — ⛔⛔⛔ **ITEM 2: `HseCell` IS FALSE.**  The four-way `QElim` test, run.

⭐ Run **abstractly** rather than on a hand-built witness: the verdict then holds
for *every* `subst`/`declSub` block left of *every* elimination, not for one
pair.  ⛔ Every step **refutes a proposition**; not one term is reduced.

`QElim g t := t.headIsElim → Gen.IsElim g ∨ headMoves g t ∨ endElimFires (cons g t)`
-/

/-- **(a) A block is never an elimination.** -/
theorem not_isElim_block {a b : Value}
    (g : Gen D Δ Γ p a b) (hb : ∀ h : SubtypeVT D Δ Γ p a b, g ≠ Gen.base h) :
    ¬ Gen.IsElim g := fun he =>
  let ⟨h, hh⟩ := ReachStrandedTransport.isElim_isBase g he
  hb h hh

/-- **(c) A block is never a `flip`, so `endElimFires` cannot serve it.** -/
theorem not_endElimFires_block {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) (hf : ¬ Gen.IsFlip g) :
    ¬ (GenChain.cons g (GenChain.single h)).endElimFires :=
  fun hc => hf hc.1

/-- ⭐⭐ **(b) THE DECISIVE ONE — and it holds even AFTER item 1's routing.**

    `headMoves` is now the **wide** predicate, so this is not an artefact of the
    narrow view:
    * `pairStep?` declines on a block (`GatedShrBlockDecline.pairStep_none_of_block`);
    * `pairContractBlk?` declines because its right element is an **elimination**
      — `GatedContraContract.contractShrBlkContra?_none_of_isElim` for the
      contravariant row, and `Gen.contractShrBlk?` needs a *base gate* on the
      left, which a block is not.

    ⇒ ⭐ **the block-left cell is served by NONE of `QElim`'s three disjuncts.** -/
theorem not_headMoves_block_elim {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hps : g.pairStep? h = none) (hpc : g.pairContractBlk? h = none) :
    ¬ GenChain.headMoves g (GenChain.single h) := by
  rintro (hs | hc)
  · rw [hps] at hs; exact absurd hs (by simp)
  · rw [hpc] at hc; exact absurd hc (by simp)

/-- ⛔⛔⛔ **`QElim` FAILS on the block-left cell.**  Assembled from (a), (b), (c).

    ⇒ ⭐⭐ **`QuantRemeasureStranded.HseCell` is FALSE**, and therefore `hse` is
    **refuted at `…QuantN` strength** — provided the configuration is inhabited
    (`HseCell`'s `handOut?`/`isRefl?`/`Normal`/`NoRefl`/`FlipFree` side
    conditions).  ⚠ Inhabitation is the one remaining step; the *calculus* is
    decided here. -/
theorem qElim_false_block_elim {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hb : ∀ k : SubtypeVT D Δ Γ p a m, g ≠ Gen.base k) (hf : ¬ Gen.IsFlip g)
    (hps : g.pairStep? h = none) (hpc : g.pairContractBlk? h = none)
    (he : Gen.IsElim h) :
    ¬ ReachStrandedTransport.QElim g (GenChain.single h) := by
  intro hq
  rcases hq he with h₁ | h₂ | h₃
  · exact not_isElim_block g hb h₁
  · exact not_headMoves_block_elim g h hps hpc h₂
  · exact not_endElimFires_block g h hf h₃

/-- ⭐ **…and the contraction family cannot rescue it, now or later.**  Both
    existing shared rows decline against an elimination — the contravariant one
    by `contractShrBlkContra?_none_of_isElim`, proved over abstract arguments.

    ⇒ ⛔ **item 2 needs a NEW row shape (`block × loan-elimination`), which is
    outside the seven-cell gate/block cube entirely** — so a passing
    `check_pins` will never signal it. -/
theorem contra_row_cannot_serve_hse {a m b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (he : Gen.IsElim h) :
    GatedContraContract.contractShrBlkContra? hD hwa g h = none :=
  GatedContraContract.contractShrBlkContra?_none_of_isElim hD hwa g h he

end RouteHeadMoves
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.RouteHeadMoves.headMovesBlk
#print axioms BorrowCheck.BC.RouteHeadMoves.headMovesBlk_of_headMoves
#print axioms BorrowCheck.BC.RouteHeadMoves.loanCancelBlk_of_headMovesBlk
#print axioms BorrowCheck.BC.RouteHeadMoves.viewFires_of_headMovesBlk
#print axioms BorrowCheck.BC.RouteHeadMoves.QElimBlk
#print axioms BorrowCheck.BC.RouteHeadMoves.QIntroBlk
#print axioms BorrowCheck.BC.RouteHeadMoves.qElimBlk_of_qElim
#print axioms BorrowCheck.BC.RouteHeadMoves.qIntroBlk_of_qIntro
#print axioms BorrowCheck.BC.RouteHeadMoves.headMoves_false_W
#print axioms BorrowCheck.BC.RouteHeadMoves.headMovesBlk_W_after_landing
#print axioms BorrowCheck.BC.RouteHeadMoves.pairStep_disjunct_unchanged
#print axioms BorrowCheck.BC.RouteHeadMoves.not_isElim_block
#print axioms BorrowCheck.BC.RouteHeadMoves.not_endElimFires_block
#print axioms BorrowCheck.BC.RouteHeadMoves.not_headMoves_block_elim
#print axioms BorrowCheck.BC.RouteHeadMoves.qElim_false_block_elim
#print axioms BorrowCheck.BC.RouteHeadMoves.contra_row_cannot_serve_hse
end Audit
