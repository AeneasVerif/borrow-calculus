/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Split — laneH1.

  ⭐⭐⭐ **The machine-checked DIVISION OF LABOUR for `ViewedOrAllBlock`.**

  `ViewedOrAllBlock s := blockView s ∨ s.w.1.AllElemBlk` (`Block1MixedReach.lean`).  A
  *mixed* chain (a `subst`@`.mutBorrow` block **and** a non-block element) is `¬ AllElemBlk`
  yet `¬ blockView` — so `¬ AllElemBlk → blockView` is **false** on mixed chains, and the
  split cannot be two-valued.  The correct interface uses an intermediate predicate
  `GenChain.NoBlock` ("no element is a `subst`@`.mutBorrow` block"):

  * ⭐ **laneH1's piece** — `NoBlockOfNotAllBlk`: a chain that is *not* all-block has **no**
    `subst`@`.mutBorrow` block (i.e. the mixed shape is unreachable; block-carrying chains
    are uniform).  This is the reachability/uniformity obligation, driven by the round-5
    field-chain-uniformity engine.
  * ⭐ **laneQuant's piece** — `ViewedOfNoBlock`: a chain with no `subst`@`.mutBorrow` block
    is fully viewed (`blockView`).  This is exactly `HevQuantN` **minus** the
    `subst`@`.mutBorrow` case — the `base`/`both` viewability frontier laneQuant owns.

  `viewedOrAllBlock_of_split` (below, `sorry`-free) composes them into `ViewedOrAllBlock`,
  which — via `Block1MixedReach` and `Block1Headline` — closes block 1 of the headline.
  ⇒ the two lanes now have **precise, composable, machine-checked** targets; neither can
  silently diverge from the other.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1MixedReach

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-- ⛔⛔ **FLIP-CLOSED (round 12 repair).**  An element is a `subst`@`.mutBorrow` block —
    directly, **or under a `Gen.flip`** (laneShr's §A shape, `SectionAReach`).  ⚠ The old
    reader-based definition (`asMutBorrowBlk?.isSome ∧ asMutBorrowB? = none`) was
    **FLIP-BLIND**: `asMutBorrowBlk?` (and the core `asMutBorrowBlkF?`, `Loans.lean:1690`,
    `| flip _ => none`) return `none` on `flip(subst@mutBorrow)`, so the old `NoBlock` did
    **not** exclude it — yet it is unviewed (`asMutBorrowB?(flip(subst@mutBorrow)) = none`),
    breaking `ViewedOfNoBlock`.  This structural predicate closes that blind spot.
    ⚠ **`both` over a block is a parallel candidate blind spot — flagged, pending laneQuant
    confirmation of whether `both(subst@mutBorrow)` is unviewed (see round-12 report).** -/
def Gen.IsSubstMutBorrowBlock {a b : Value} : Gen D Δ Γ p a b → Prop
  | .subst _ (.mutBorrow _ _ _) _ _ _ _ _ _ _ _ _ _ _ => True
  | .flip (.subst _ (.mutBorrow _ _ _) _ _ _ _ _ _ _ _ _ _ _) => True
  | _ => False

/-- The chain carries **no** `subst`@`.mutBorrow` block element. -/
def GenChain.NoBlock : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => ¬ g.IsSubstMutBorrowBlock
  | _, _, .cons g t => ¬ g.IsSubstMutBorrowBlock ∧ GenChain.NoBlock t

/-- ⛔ **KNOWN-FALSE-AS-STATED (round 13); SUPERSEDED by the three-way split (`Block1Split3`).**
    laneH1's obligation *as literally stated here* is refuted by §A: `flip(subst@mutBorrow)`
    is **reachable** (via `entry` base-ADT → `adtField`/`adtBlockField` → `mutBorrowSpliceEnd`,
    laneShr `sectionA_reachable_of_splice`), and a §A chain is `¬ AllElemBlk` (arm-blind) yet
    `¬ NoBlock` (flip-closed) — so `¬ AllElemBlk → NoBlock` fails.  ⭐ **POST-ARM STATUS (rounds
    22–25):** the flip-aware **21st arm** `Block1FlipArm.composeMutBorrowBlkFlip` is BUILT, its
    cascade **termination is GREEN** (`Block1FlipCascadeExp`), and its reachability provider
    **`hrp` is now DISCHARGED, axiom-clean** (`Block1FlipBridge.hrpFlipOf`, via the core flip
    view `GenChain.asMutBorrowBlkFF?` + the additive descents `mutBorrowPromise/CurrentBlkFF`).
    `AllElemBlkFlip` is the flip-closed successor of `AllElemBlk`; the three-way split routes
    §A's flip-block leg to the arm and keeps `Third` as the named slot.  ⚠ **Remaining:** wiring
    the arm into the **registered** cascade needs the 21-way coverage disjunct (the block-1
    coverage routing, a `Block1Split3` obligation) — until that lands, treat
    `NoBlockOfNotAllBlk` and `Subtype.transOfSplit` as **OPEN**, superseded by `Block1Split3`. -/
def NoBlockOfNotAllBlk (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ s : AdmittedState D Δ, ¬ s.w.1.AllElemBlk → s.w.1.NoBlock

/-- ⛔⛔ **KNOWN-FALSE (retracted).**  laneQuant's old obligation — a chain with no
    `subst`@`.mutBorrow` block is fully viewed.  **Refuted by a reachable witness:**
    `MixedBorrowReach.reachedChain` is `NoBlock`, `Reachable`, yet `¬ AllElemViewQ`
    (`reachedChain_not_allElemViewQ`) because its `base(invariant (mutBorrowDeadRight)
    (mutBorrow-congruence))` element is blind (`mixed_head_not_hasElemViewQ`).  So
    `ViewedOfNoBlock` is **NOT provable**; `ViewedNoBlk.viewedOfNoBlock_proved` keeps
    three `sorry`s at exactly this residue.  ⭐ SUPERSEDED by the three-way split: the
    blind non-block shape is `Block1Split3.Third`, positively characterised in
    `Block1Third` (`third_iff`) and served by `MutBorrowGateArm.composeMutBorrowGateInvMirror`
    (not `ViewedOfNoBlock`).  ⛔ Do not build a coverage argument on this def. -/
def ViewedOfNoBlock (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ s : AdmittedState D Δ, s.w.1.NoBlock → Block1Empty.blockView s

/-- ⭐⭐⭐ **THE COMPOSITION, machine-checked.**  laneH1's uniformity piece and laneQuant's
    viewability piece compose into `ViewedOrAllBlock` — hence (via `Block1MixedReach`) close
    block 1 of the headline.  `sorry`-free. -/
theorem viewedOrAllBlock_of_split
    (Hmine : NoBlockOfNotAllBlk D Δ) (Hlq : ViewedOfNoBlock D Δ) :
    ViewedOrAllBlock D Δ :=
  fun s => (Classical.em s.w.1.AllElemBlk).elim Or.inr
    (fun h => Or.inl (Hlq s (Hmine s h)))

/-- ✅ …and therefore transitivity, from the two split pieces plus the standing `h3`/`h4`. -/
theorem Subtype.transOfSplit
    (Hmine : ∀ {D : DeclCtx} {Δ : TyVarCtx}, NoBlockOfNotAllBlk D Δ)
    (Hlq : ∀ {D : DeclCtx} {Δ : TyVarCtx}, ViewedOfNoBlock D Δ)
    (h3 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlockR → ¬ s.IsSingle → s.Covered)
    (h4 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → ¬ s.GateBlockR → s.Covered)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Subtype.transOfViewedOrAllBlock
    (fun {_D _Δ} => viewedOrAllBlock_of_split Hmine Hlq)
    (fun {_D _Δ} s => h3 s) (fun {_D _Δ} s => h4 s) hD hwa h₀ h₁

end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.viewedOrAllBlock_of_split
#print axioms BorrowCheck.BC.Subtype.transOfSplit
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
