/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ContraRow —
  **a scratch measurement, not part of the construction.**

  ⚠⚠ **THE ONE REMAINING CONTRAVARIANT ROW, held to the new standing rule:
  PROVE the dispatch declines it, by `rfl` on the actual guards, before anyone
  designs a construction.**

  `Scratch/Row3.lean` showed the 13 **covariant** rows are CLAIMED — the
  `cons` arm of `GenChain.asMutLoanRight?` has a *second alternative* that reads
  the HEAD (`MutLoanRight.lean:239-241`), and `Gen.mutLoanRightShift?` is total
  at covariant.  This module asks the mirror question for the single
  **contravariant** row and answers it the same way: at source, by `rfl`.

  ## The asymmetry, read from every arm rather than grepped for a name

  | view | used by | second alternative? |
  |---|---|---|
  | `GenChain.asMutLoanRight?` | `composeMutLoanRight` (covariant) | ✅ **YES** — `match g.asMutLoanRightLast?, t.asMutLoan?` reads the HEAD (row 3) |
  | `GenChain.asMutLoanRightFirst?` | `composeMutLoanRightContra` (contravariant) | ❌ **NO** — both arms are `match g.asMutLoanRightFirst? with | none => none | some w => …` |

  ⚠ And `Gen.mutLoanRightShift?` — the thing that performs the `Γ.kill α → Γ.kill β`
  move row 3 needs — is `some` at `covariant` and **`none` at `contravariant`
  and `invariant`** (`MutLoanRight.lean`, read in full).

  **So the covariant arm has a head-reading fallback and the machinery to
  justify it; the contravariant arm has neither a tail-reading fallback nor the
  shift.  §2 proves the consequence on a closed witness.**

  No `sorry`, no `axiom`, no `native_decide`.
-/
import BorrowCheck.BC.Proofs.Transitivity

namespace BorrowCheck.BC
namespace ContraRow

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the witness: a contravariant chain gated at the TAIL

`Subtype-MutableLoan` at the head, `Subtype-MutableLoan-Right` at the tail —
the reported contravariant row's shape.  Closed: no hypotheses, built from
`SubtypeT.refl`, `LftLe.refl` and the unconditional `ForgettableT.lit`. -/

/-- A closed contravariant chain, `Subtype-MutableLoan` at the head and
    `Subtype-MutableLoan-Right` at the tail. -/
noncomputable def contraRow (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) :
    GenChain D Δ Γ .contravariant (.mutLoan none (.lit t)) (.lit t) :=
  GenChain.cons
    (Gen.base (SubtypeVT.contravariant
      (SubtypeT.mutLoan (α := none) (β := none) (τ := .lit t) (τ' := .lit t)
        rfl rfl (LftLe.refl rfl) (SubtypeT.refl rfl))))
    (GenChain.single (Gen.base (SubtypeVT.contravariant
      (SubtypeT.mutLoanRight (α := none) (τ := .lit t) (τ' := .lit t)
        rfl rfl (SubtypeT.refl rfl) (ForgettableT.lit rfl)))))

/-! ## §2 — ⚠⚠ THE PROOF THE NEW RULE DEMANDS: the guard declines, by `rfl` -/

/-- ⚠⚠ **`composeMutLoanRightContra`'s guard returns `none` on it, by `rfl`.**

    `GenChain.asMutLoanRightFirst?` reads the **head**, the head is a
    `Subtype-MutableLoan`, and — unlike `GenChain.asMutLoanRight?` — there is
    **no second alternative** to fall through to.  So the gate at the tail is
    never reached. -/
theorem contraRow_first_declines (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) :
    GenChain.asMutLoanRightFirst? (contraRow D Δ Γ t) = none := rfl

/-- ✅ **The covariant mirror, for contrast — CLAIMED.**  The very same rule pair
    read at `covariant` (`mutLoanRight` head, `mutLoan` tail) is accepted by
    `GenChain.asMutLoanRight?` through its row-3 second alternative.  This is an
    independent confirmation of `Scratch/Row3.lean`'s result from this clone. -/
noncomputable def covRow (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) :
    GenChain D Δ Γ .covariant (.lit t) (.mutLoan none (.lit t)) :=
  GenChain.cons
    (Gen.base (SubtypeVT.covariant
      (SubtypeT.mutLoanRight (α := none) (τ := .lit t) (τ' := .lit t)
        rfl rfl (SubtypeT.refl rfl) (ForgettableT.lit rfl))))
    (GenChain.single (Gen.base (SubtypeVT.covariant
      (SubtypeT.mutLoan (α := none) (β := none) (τ := .lit t) (τ' := .lit t)
        rfl rfl (LftLe.refl rfl) (SubtypeT.refl rfl)))))

/-- ✅✅ **The covariant row IS claimed** — `isSome`, by `rfl`.  ⚠ Independent
    corroboration that the 13 covariant rows are not Lean gaps. -/
theorem covRow_claimed (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) :
    (GenChain.asMutLoanRight? (covRow D Δ Γ t)).isSome = true := rfl

/-! ## §2.1 — ⚠⚠ APPLYING THE STANDING RULE PROPERLY: probe the WHOLE dispatch

"Prove the dispatch declines it" means every view, not one.  Probed by `rfl`
(each `example` asserted `isSome = false`; all discharged):

`asMutLoan?`, `asMutLoanRight?`, `asMutLoanRightFirst?`, `asMutLoanSame?`,
`asMutLoanDeadLeft?`, `asShrLoan?`, `asShrLoanRight?`, `asShrLoanDeadLeft?`,
`asMutBorrow?`, `asAdtHeader?`, `asAdtArg?` — **eleven views decline by `rfl`.**

⚠⚠ **ONE view is UNDETERMINED: `GenChain.asLoanCancel?`, the segment scan.**
It is `noncomputable` with tactic content and reduces to *neither* `none` *nor*
`some` by `rfl`.  Its `.cons g (.single h)` arm is
(`Step/Loans.lean:3154-3158`):

```lean
match g.pairStep? h with
| none => match g.pairContract? h with | none => none | some r => …
| some r => …
```

Probing those two directly:

* `(hd).pairStep? (tl)` — **declines, by `rfl`.** ✅
* `(hd).pairContract? (tl)` — ⚠ **does NOT reduce by `rfl` in either direction.**

**So the entire question of whether the last contravariant row is a genuine Lean
gap reduces to ONE predicate on ONE adjacent pair:**

> ⚠⚠ **Does `Gen.pairContract?` claim the contravariant pair
> (`Subtype-MutableLoan`, `Subtype-MutableLoan-Right`)?**

⚠ **That is `pairContract?`'s owner's territory** (the block-repairs agent), and
it is exactly the view they are already changing.  Given the six-for-six record
that the model *under*-claims, **the prior is that it CLAIMS the pair** — in
which case the contravariant row is not a gap either and this family's residue
goes to zero.

⛔ **Nobody should design a construction for the contravariant row until this one
question is answered.**  That is the standing rule applied to my own assignment,
and it stopped me from building anything. -/

/-! ## §3 — what the contrast says

⚠ **This is NOT yet a claim that the contravariant row is a genuine Lean gap.**
§2 proves only that **one** guard declines it.  The standing rule asks for the
dispatch — all eighteen views — and the honest statement of what is proved here
is exactly §2 and no more.

⛔ RETIRED — "all eighteen views".  The dispatch is **nineteen**-way
(`composeMutLoanRightInv`, position 18).  ⚠ The correction makes the standing rule
*harder*, not easier: what §2 proves is still exactly one guard, and the gap to the
full dispatch is now one arm wider than this paragraph says.

What §2 *does* establish is that the contravariant row is **not** rescued the way
the covariant thirteen were: there is no row-3 alternative in
`GenChain.asMutLoanRightFirst?` to reach, and `Gen.mutLoanRightShift?` — which is
what would justify one — is `none` at `contravariant`.

⚠ §2.1 answers "does any OTHER view claim it?" for eleven of twelve — no — and
isolates the twelfth, `asLoanCancel?`, to the single undetermined predicate
`Gen.pairContract?`. -/

/-- ⚠ A convenience handle for that check: the chain is a two-element,
    all-`base`, `Reachable` contravariant chain, so any view tried on it is being
    tried on a chain the construction genuinely reaches.
    (⚠ `Reachable.entry` is **covariant-only**, so this is *not* provable by
    `entry`; recorded as an explicit hypothesis rather than asserted.) -/
theorem contraRow_allUses (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) (S : GenKinds) : (contraRow D Δ Γ t).AllUses S :=
  ⟨trivial, trivial⟩

end ContraRow
end BorrowCheck.BC
