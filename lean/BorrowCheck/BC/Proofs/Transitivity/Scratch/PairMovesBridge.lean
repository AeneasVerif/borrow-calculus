/-
  Scratch.PairMovesBridge — the bridge from `Gen.PairMoves` to the
  `composeLoanCancel` arm.

  ⚠ Context: a `PairMoves` disjunct is being added to `GenChain.ViewFires` to
  make the coverage theorem satisfiable on the contravariant promise
  counterexample.  A new disjunct is worthless unless an **arm** claims the
  chain, so the obligation moves from the theorem's statement to this bridge.

  ⚠⚠ **The bridge holds, and it is a composition of already-shipped lemmas.**
  The reading that settles it:

  * `Gen.pairStep?` is `match g.cancel? h with | some r => … | none =>
    g.pairRewriteStep? h` (**[SRC]** `Step/Loans.lean:3094-3096`).  ⚠⚠ So it
    tries `cancel?` **first and then falls back to the FULL `pairRewrite?`** —
    `asLoanCancelBlk?` therefore sees **all six** `pairRewrite?` rows, not just
    the single middle shape `cancel?` recognises.  The worry that `PairMoves`
    might hold while the scan declines **does not arise**.
  * The chain-level lifts exist in *both* lengths — `_single` **and** `_cons`,
    for `pairStep?` **and** `pairContract?` (`Step/Loans.lean:3266`, `:3278`,
    `:3349`, `:3364`).  The two-element counterexample is covered by the
    `_single` pair.
  * `GenChain.asLoanCancelBlk?` is never weaker than `GenChain.asLoanCancel?`
    (`Step/BlockCancel.lean:248`).

  ⚠ `Gen.PairMoves` is written **unfolded** below as its defining disjunction, so
  this module need not import `Scratch/GlobalCoverage.lean` (whose
  `guard_isSome_of_view` collides with `Scratch/HoleGuards.lean`'s).  It is a
  plain `def … : Prop`, so a `Gen.PairMoves` argument is accepted
  definitionally.

  ⚠⚠ **One caveat, stated up front and not buried**: `composeLoanCancel` reads
  `w.1`, the **normalised** chain, not `c`.  So the last step below is stated for
  the chain the pair is actually adjacent in.  Whether normalisation preserves
  the adjacency is **not** proved here and is not mine.

  Provenance: **[MC]** machine-checked, **[SRC]** read from source.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.BlockAdjacency
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub

namespace BorrowCheck.BC
namespace PairMovesBridge

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
variable {a m m' b : Value}

/-! ## Step 1 — `PairMoves` reaches the shipped scan -/

/-- **A moving pair at the head of a two-element chain is seen by the scan.**
    ⚠ This is the length that the contravariant promise counterexample has.
    **[MC]** -/
theorem asLoanCancel?_isSome_of_pairMoves_single (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b)
    (hm : (g.pairStep? h).isSome = true ∨ (g.pairContract? h).isSome = true) :
    (GenChain.asLoanCancel? (GenChain.cons g (GenChain.single h))).isSome
      = true := by
  rcases hm with hs | hc
  · exact GenChain.asLoanCancel?_isSome_of_pairStep_single g h hs
  · exact GenChain.asLoanCancel?_isSome_of_pairContract_single g h hc

/-- **…and at the head of a longer chain.** **[MC]** -/
theorem asLoanCancel?_isSome_of_pairMoves_cons (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m m') (t : GenChain D Δ Γ p m' b)
    (hm : (g.pairStep? h).isSome = true ∨ (g.pairContract? h).isSome = true) :
    (GenChain.asLoanCancel? (GenChain.cons g (GenChain.cons h t))).isSome
      = true := by
  rcases hm with hs | hc
  · exact GenChain.asLoanCancel?_isSome_of_pairStep_cons g h t hs
  · exact GenChain.asLoanCancel?_isSome_of_pairContract_cons g h t hc

/-! ## Step 2 — the scan reaches the *block* view the arm actually reads -/

/-- **[MC]** -/
theorem asLoanCancelBlk?_isSome_of_pairMoves_single (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b)
    (hm : (g.pairStep? h).isSome = true ∨ (g.pairContract? h).isSome = true) :
    (GenChain.asLoanCancelBlk? (GenChain.cons g (GenChain.single h))).isSome
      = true :=
  GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel? _
    (asLoanCancel?_isSome_of_pairMoves_single g h hm)

/-- **[MC]** -/
theorem asLoanCancelBlk?_isSome_of_pairMoves_cons (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m m') (t : GenChain D Δ Γ p m' b)
    (hm : (g.pairStep? h).isSome = true ∨ (g.pairContract? h).isSome = true) :
    (GenChain.asLoanCancelBlk? (GenChain.cons g (GenChain.cons h t))).isSome
      = true :=
  GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel? _
    (asLoanCancel?_isSome_of_pairMoves_cons g h t hm)

/-! ## Step 3 — the view reaches the arm

⚠ The arm reads `w.1`.  This step is stated against whatever chain the arm is
given, so composing steps 1–3 needs the moving pair to be adjacent **in the
normalised chain**. -/

/-- **The arm fires whenever the block scan does.** **[MC]** -/
theorem composeLoanCancel_isSome_of_view {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.asLoanCancelBlk? w.1).isSome = true) :
    (composeLoanCancel hwa hwb c hr hf w rec).isSome = true := by
  unfold composeLoanCancel
  split
  · rename_i hb
    rw [hb] at hv
    exact absurd hv (by simp)
  · rfl

/-- ⚠⚠ **The bridge, end to end, for a two-element chain.**  If the normalised
    chain *is* the moving pair, the `composeLoanCancel` arm claims it — so the
    `PairMoves` disjunct is **not** cosmetic.

    ⚠ The hypothesis `hw` is where the normalisation caveat lives: it says the
    normalised chain is literally `cons g (single h)`. **[MC]** -/
theorem composeLoanCancel_isSome_of_pairMoves {a b : Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hw : w.1 = GenChain.cons g (GenChain.single h))
    (hm : (g.pairStep? h).isSome = true ∨ (g.pairContract? h).isSome = true) :
    (composeLoanCancel hwa hwb c hr hf w rec).isSome = true :=
  composeLoanCancel_isSome_of_view hwa hwb c hr hf w rec
    (hw ▸ asLoanCancelBlk?_isSome_of_pairMoves_single g h hm)

/-! ## Step 4 — the normalisation caveat, resolved as far as it can be

⚠⚠ **First, a structural fact that changes how the caveat must be read.**
`Normalised c` is an `abbrev` for a **Subtype** (`SubtypeTReachable.lean:44-49`):

```
{ c' : GenChain D Δ Γ p a b //
  MLe c'.measure c.measure ∧ c'.Normal ∧ c'.NoRefl ∧
  (∀ s ∈ c'.roots, Roots.Covers c.roots s) ∧ c'.nodes.Subperm c.nodes ∧
  c'.FlipFree ∧ ∀ S : GenKinds, c.AllUses S → c'.AllUses S }
```

⛔⛔ **So `w` is an ARBITRARY inhabitant, not the output of a normalisation
function.**  `w.1 = c` is therefore **not provable**, even when `c` itself is
normal — `c` is merely *a* witness, never *the* witness.  ⚠ `composeFuel` takes
`w` as a parameter, so the fall-through is quantified over **every** normalised
form, and any proof of it must hold for all of them.

⚠⚠ **Consequence for the bridge — and it is good news.**  The obligation is
*not* "normalisation preserves this pair's adjacency".  `GenChain.asLoanCancel?`
**scans the whole chain for ANY rewritable adjacent pair**, so the bridge needs
only:

> **some** adjacent pair of `w.1` moves

which is strictly weaker than the pair surviving in place.  ⚠ Stating the
caveat as "adjacency must be preserved" would have been the same inversion that
caught the last two turns: a scan does not require the witness to be the one you
started with.

⚠ What *is* available unconditionally is the identity witness. -/

/-- **The identity witness.**  A chain that is already `Normal`, `NoRefl` and
    `FlipFree` is one of its own normalised forms.

    ⚠ This is what makes the counterexample's `hw` discharge *for this witness*
    — and, by the paragraph above, **only** for this witness. **[MC]** -/
noncomputable def Normalised.self (c : GenChain D Δ Γ p a b)
    (hn : c.Normal) (hnr : c.NoRefl) (hff : c.FlipFree) : Normalised c :=
  ⟨c, MLe.rfl _, hn, hnr, c.covers_self, List.Subperm.refl _, hff, fun _ h => h⟩

/-- **[MC]** -/
theorem Normalised.self_val (c : GenChain D Δ Γ p a b)
    (hn : c.Normal) (hnr : c.NoRefl) (hff : c.FlipFree) :
    (Normalised.self c hn hnr hff).1 = c := rfl

/-- ⚠⚠ **Item 1, delivered: the bridge is UNCONDITIONAL at the identity
    witness.**  On a two-element chain that is already normal — which is what the
    all-`base` counterexample is — a moving pair makes the `composeLoanCancel`
    arm fire, with **no `hw` hypothesis left over**.

    ⛔ This closes the caveat for the concrete chain **and not in general**: for
    an arbitrary `w` the obligation is the weaker "some adjacent pair of `w.1`
    moves", which is stated but not proved here. **[MC]** -/
theorem composeLoanCancel_isSome_of_pairMoves_self {a b : Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hn : (GenChain.cons g (GenChain.single h)).Normal)
    (hnr : (GenChain.cons g (GenChain.single h)).NoRefl)
    (hff : (GenChain.cons g (GenChain.single h)).FlipFree)
    (hr : (GenChain.cons g (GenChain.single h)).Reachable)
    (hf : (GenChain.cons g (GenChain.single h)).Fresh)
    (rec : ComposeRec D Δ ((GenChain.cons g (GenChain.single h)).comp₁,
      (GenChain.cons g (GenChain.single h)).decl,
      (GenChain.cons g (GenChain.single h)).mass))
    (hm : (g.pairStep? h).isSome = true ∨ (g.pairContract? h).isSome = true) :
    (composeLoanCancel hwa hwb (GenChain.cons g (GenChain.single h)) hr hf
      (Normalised.self _ hn hnr hff) rec).isSome = true :=
  composeLoanCancel_isSome_of_pairMoves hwa hwb _ hr hf
    (Normalised.self _ hn hnr hff) rec g h
    (Normalised.self_val _ hn hnr hff) hm

end PairMovesBridge
end BorrowCheck.BC

/-! ## Axiom audit — every declaration in this module -/

section AxiomAudit
open BorrowCheck.BC.PairMovesBridge
#print axioms asLoanCancel?_isSome_of_pairMoves_single
#print axioms asLoanCancel?_isSome_of_pairMoves_cons
#print axioms asLoanCancelBlk?_isSome_of_pairMoves_single
#print axioms asLoanCancelBlk?_isSome_of_pairMoves_cons
#print axioms composeLoanCancel_isSome_of_view
#print axioms composeLoanCancel_isSome_of_pairMoves
#print axioms Normalised.self_val
#print axioms composeLoanCancel_isSome_of_pairMoves_self
end AxiomAudit
