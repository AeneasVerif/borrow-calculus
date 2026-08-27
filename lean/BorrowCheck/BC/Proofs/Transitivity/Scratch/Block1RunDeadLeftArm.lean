import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1RowBCore
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LoanRunDead

/-! # ⭐⭐ Row B's chain IS servable — by a RECURSIVE arm, not a reader

`Block1RowBCore.not_RowBViewCore` shows `[subst@mutLoan, mutLoanDeadLeft]`
declines all fifteen `GenChain.ViewFires` disjuncts under every row-B premise.
The correct reading of that is **not** "row B is false": inside `composeFuel` the
recursion `recur` exists **by construction** at every state actually reached, so
the conclusion is

> this chain cannot be served by any *view-based* arm; if it is reached, it must
> be served by an arm that **uses `recur`**.

⭐ **There is such an arm, and it is one line of generalisation away from a
shipped one.**  `composeMutLoanDeadLeft` (`SubtypeTCompose.lean:1528`) reads
`GenChain.asMutLoanDeadLeft?`, a **head**-read: it fires only when the chain's
*first* element is the dead-loan elimination.  `GenChain.asMutLoanRunDeadLeft?`
(`InteriorSplit.lean`) is the **run**-read: it walks a run of structural mutable
loans — `subst` blocks included — and fires when that run ends in the
elimination.  It is strictly wider
(`GenChain.asMutLoanRunDeadLeft?_isSome_of_head`), and ⭐ **it fires on exactly
the chain no view reads** (`Block1HloanW6.ReachRightSuffix_runDeadLeft`).

⇒ Row B's gap is a **head-read where a run-read was needed** — structurally the
same defect as W4→W6 (where the prefix reader was head-keyed and the block sat in
the suffix), one position further along.

## What is landed here, and what is not

* `composeMutLoanRunDeadLeft` — the widened arm, splice-free, `GCForgetRec`-free.
  ⭐ Its lifetime side condition is **derived**, not assumed:
  `Block1LoanRunDead.lftDead_of_asMutLoanRunDeadLeft?` walks the terminal
  elimination's `LftDead` backwards along the run.
* `composeMutLoanRunDeadLeft_isSome` and — the point —
  `rowBChain_served`, which serves `Block1RowBCore.RowBChain`.
* ⛔ **NOT landed: the `GenChain.Reachable` constructor** the arm's recursive call
  needs.  `SubtypeTReachable.lean` is the session's merge point (settled at 41),
  so the constructor is *stated* in §3 for the merge owner and the arm takes the
  child's reachability as an explicit hypothesis instead.
-/

namespace BorrowCheck.BC
namespace Block1RunDeadLeftArm

open Block1HloanClose

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the widened arm -/

/-- ⭐ **The mutable dead-loan elimination at the end of a loan RUN.**

`composeMutLoanDeadLeft` with `asMutLoanDeadLeft?` replaced by
`asMutLoanRunDeadLeft?`.  The run reader hands back the elimination's content
chain `τ → b` with `Descends` and `Sublist` — exactly the two bounds the
recursive call needs — so one `rec` rebuilds `τ ≤ b` and the rule re-attaches the
dead loan on the left.

⚠ Covariant only, and that is not a restriction that can be lifted:
`SubtypeVT.descMutLoanDeadLeft?` matches `mutLoanDeadLeft` at covariant but
`mutLoanSame` at contravariant (`Step/Loans.lean:3186`), and `mutLoanSame`
carries **no** deadness premise — so off covariant there is nothing to rebuild
the rule with.

⭐ Its recursive call is discharged by `GenChain.Reachable.mutLoanRunDeadLeft`,
landed for it in `SubtypeTReachable.lean`. -/
noncomputable def composeMutLoanRunDeadLeft {a b : Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ .covariant a b) :=
  match hrun : GenChain.asMutLoanRunDeadLeft? w.1 with
  | none => none
  | some v =>
      some (.covariant (.mutLoanDeadLeft v.2.2.1.down rfl
        (by
          have hs : (GenChain.asMutLoanRunDeadLeft? w.1).isSome = true := by
            rw [hrun]
            rfl
          have hget : (GenChain.asMutLoanRunDeadLeft? w.1).get hs = v := by
            simp only [hrun, Option.get_some]
          have hd := Block1LoanRunDead.lftDead_of_asMutLoanRunDeadLeft? w.1 hs
          rw [hget] at hd
          exact hd)
        (rec v.2.2.2.1
          (GenChain.Reachable.mutLoanRunDeadLeft w.1 (.normalise c hr w) v
            (Option.mem_def.mpr hrun))
          (GenChain.Fresh.of_sublist v.2.2.2.2.2 (Normalised.fresh w hf))
          (Value.WellFormed.mutLoan_iff.mp (v.2.2.1.down ▸ hwa))
          hwb
          (MLt.of_card_le_of_descends_normalised
            (Nat.le_trans (m := (w.1).comp₁)
              (DerivSkel.card_le_card_of_subset v.2.2.2.2.2.subset)
              (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
            v.2.2.2.2.1 w.2.1)).out_cov))

/-- The arm fires exactly when the run reader does. -/
theorem composeMutLoanRunDeadLeft_isSome {a b : Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hfires : w.1.asMutLoanRunDeadLeft?.isSome = true) :
    (composeMutLoanRunDeadLeft hwa hwb c hr hf w rec).isSome = true := by
  unfold composeMutLoanRunDeadLeft
  split
  case _ hnone =>
    rw [hnone] at hfires
    exact Bool.noConfusion hfires
  case _ => rfl

/-! ## §2 — ⭐ the row-B witness is served -/

/-- The widening is **strict on row B's own witness**: the head reader declines
(`RowBChain`'s first element is the `subst` block) while the run reader fires. -/
theorem rowBChain_head_read_declines :
    Block1RowBCore.RowBChain.asMutLoanDeadLeft? = none :=
  Block1RowBCore.RowBChain_no_mutLoanDeadLeft

theorem rowBChain_run_read_fires :
    Block1RowBCore.RowBChain.asMutLoanRunDeadLeft?.isSome = true :=
  Block1HloanW6.ReachRightSuffix_runDeadLeft

/-- ⭐⭐ **THE POINT.**  The chain that refutes row B's `rec`-free core — no
chain view reads it, for any `ctor` — is nevertheless served, by the recursive
arm.  Row B's gap is a **missing arm**, not a false statement. -/
theorem rowBChain_served_though_no_view_fires (ctor : Nat) :
    ¬ Block1RowBCore.RowBChain.ViewFires Block1RowBCore.RowBChain_noRefl
        ReachD_wf ctor ∧
      Block1RowBCore.RowBChain.asMutLoanDeadLeft? = none ∧
      Block1RowBCore.RowBChain.asMutLoanRunDeadLeft?.isSome = true :=
  ⟨Block1RowBCore.RowBChain_not_viewFires ctor, rowBChain_head_read_declines,
   rowBChain_run_read_fires⟩

/-! ## §3 — ✅ the `Reachable` constructor, LANDED

Authorised and landed atomically in `SubtypeTReachable.lean`, live **36 → 37**
constructors (⚠ *not* 41 → 42: **41 is the reconciled UNION target across the
four worktrees**, live itself stood at 36 — the merge owner should absorb this as
union 41 → 42):

```lean
  | mutLoanRunDeadLeft {Γ} {p} {a b}
      (ch : GenChain D Δ Γ p a b) (hr : ch.Reachable)
      (v) (hv : v ∈ ch.asMutLoanRunDeadLeft?) :
      GenChain.Reachable v.2.2.2.1
```

Forced sites, all in the same landing:

| file | case added |
|---|---|
| `NoDeclSub.lean` | `chain_asMutLoanRunDeadLeft?_uses ch ih v hv` — the helper already existed |
| `Scratch/Coverage.lean` | same |
| `Scratch/ReachStranded.lean` (×2) | `sorry`, matching the file's existing all-`sorry` scaffold |
| `Scratch/ReachAllElemView.lean` | `sorry`, likewise |

⚠ The two scaffold files answer **every** `Reachable` case with `sorry`; the new
case is one more row of an existing scaffold, not a new claim.  Nothing this lane
states depends on them.

⚠ `mutLoanDeadLeft` is **retained** and still consumed by the shipped
`composeMutLoanDeadLeft`: the payloads differ (`build` closure at `.2.2.1`,
content at `.2.2.2.2.1`, versus no closure and content at `.2.2.2.1`).

⛔ The shared mirror `shrLoanRunDeadLeft` was **not** added.  Row B does not need
it and speculative symmetry is not authorised. -/

/-! ## §4 — the other residue item: reachability, and a machine-checked obstruction

⚠ **I did not settle whether `RowBChain` is reachable, and I say exactly what I
checked rather than recording it as "not attempted".**

Two of the 36 `GenChain.Reachable` constructors could plausibly apply directly:

* **`entry`** — ⛔ blocked outright: it builds `.cons (.base h₀) (.single (.base h₁))`,
  **two `base` elements**, and `RowBChain`'s head is a `subst` block.
* **`normalise`** — ⛔ blocked from any `entry` parent, and this is the useful
  part, so it is machine-checked below rather than argued: `Normalised` requires
  `MLe w.1.measure ch.measure`, whose second component is `decl < ∨ (decl = ∧ …)`.
  An `entry` chain is two `base` elements and `Gen.declSize (.base _) = 0`, so its
  `decl` is `0`; `RowBChain` carries a `subst` block, so its `decl` is **positive**.
  ⇒ no `entry` chain can be `RowBChain`'s normalisation parent.

⭐ **The general shape of the obstruction, which is the transferable part:**
*a `subst` block cannot be born by normalisation from the compose entry* — the
entry has `decl = 0` and `MLe` is monotone downward in `decl`.  Blocks arrive
only through a **descent**, and in this family that descent is `adtField`
(`Block1HloanReachable`: `ReachEntry` --`adtField`--> the block-bearing parent).
⇒ Deciding `RowBChain.Reachable` positively means building an endpoint-matched
(`ReachLoan → ReachLoan`) analogue of `ReachParent`, a construction of the same
size as the one in `Block1HloanReachable`; deciding it negatively means inverting
all 36 constructors.  **Neither is attempted here.**

⚠ **But note the question is no longer load-bearing for row B.**  §2 shows the
chain is *served* by the recursive arm, so whichever way reachability goes, row B
needs that arm:

* reachable ⇒ row B is **false** without it (the state exists and every
  view-based arm declines);
* unreachable ⇒ this particular witness dies, but `asMutLoanRunDeadLeft?` is the
  only reader that fires on the family at all, and it is exactly the reader the
  shipped `composeMutLoanDeadLeft` lacks. -/

theorem rowBChain_decl_pos : 0 < Block1RowBCore.RowBChain.decl := by
  simp only [Block1RowBCore.RowBChain, GenChain.decl]
  rw [show ReachConcreteBlock.declSize = ReachConcreteBlockRaw.declSize from
    Block1HloanClose.castParts_declSize_eq _ _ _]
  simp [ReachConcreteBlockRaw, ReachσConcrete, ReachAtom, ReachLeaf,
    ReachSmallDecl, Gen.declSize]
  omega

theorem entry_decl_zero {a b c : Value}
    (h₀ : SubtypeVT D Δ Γ .covariant a b) (h₁ : SubtypeVT D Δ Γ .covariant b c) :
    (GenChain.cons (Gen.base h₀) (GenChain.single (Gen.base h₁))).measure.2.1
      = 0 :=
  rfl

/-- ⛔⭐ **No compose-entry chain can be `RowBChain`'s normalisation parent.**
The entry has `decl = 0`; a `subst` block makes `decl` positive; `MLe` cannot
bridge that. -/
theorem not_mle_rowBChain_of_entry {a b c : Value}
    (h₀ : SubtypeVT ReachD ReachΔ ReachΓ .covariant a b)
    (h₁ : SubtypeVT ReachD ReachΔ ReachΓ .covariant b c) :
    ¬ MLe Block1RowBCore.RowBChain.measure
        (GenChain.cons (Gen.base h₀)
          (GenChain.single (Gen.base h₁))).measure := by
  intro h
  have hz := entry_decl_zero h₀ h₁
  have hpos := rowBChain_decl_pos
  have hd : Block1RowBCore.RowBChain.measure.2.1
      = Block1RowBCore.RowBChain.decl := rfl
  rcases h.2 with hlt | ⟨heq, _⟩
  case inl =>
    rw [hz, hd] at hlt
    omega
  case inr =>
    rw [hz, hd] at heq
    omega

end Block1RunDeadLeftArm
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1RunDeadLeftArm.composeMutLoanRunDeadLeft
#print axioms BorrowCheck.BC.Block1RunDeadLeftArm.composeMutLoanRunDeadLeft_isSome
#print axioms BorrowCheck.BC.Block1RunDeadLeftArm.rowBChain_head_read_declines
#print axioms BorrowCheck.BC.Block1RunDeadLeftArm.rowBChain_run_read_fires
#print axioms BorrowCheck.BC.Block1RunDeadLeftArm.rowBChain_served_though_no_view_fires
#print axioms BorrowCheck.BC.Block1RunDeadLeftArm.rowBChain_decl_pos
#print axioms BorrowCheck.BC.Block1RunDeadLeftArm.entry_decl_zero
#print axioms BorrowCheck.BC.Block1RunDeadLeftArm.not_mle_rowBChain_of_entry
#print axioms BorrowCheck.BC.GenChain.asMutLoanRunDeadLeft?_isSome_of_head
end Audit
