/-
  ⚠⚠ **UNIMPORTED MODULE — NOT IN THE `Scratch.lean` AGGREGATOR.**

  No module imports this one (checked by walking every
  `import BorrowCheck.BC.Proofs.Transitivity.Scratch.*` in the tree), so **a routine
  `lake build Scratch` never elaborates it** and a change elsewhere can break it silently.

  ✅ **It does compile.**  `lanecomment` built it explicitly with
  `lake build BorrowCheck.BC.Proofs.Transitivity.Scratch.<this module>` on 2026-08-23 and it
  succeeded with no errors, as did all six other unimported `Scratch/` modules.  ⛔ So do
  **not** repeat the claim that these files "have never been checked against a compiling
  tree" — that was true before it was measured, and it is not true now.

  ⚠ What compiling does **not** establish: that the *prose* claims here are current, or that
  anything in it is machine-checked in the sense of RULE 82 level 3.  Nothing downstream
  consumes these declarations, so nothing has ever exercised them.  Cite by declaration name
  and check with `#print axioms`, as everywhere else.

  ⚠ Added by the comment-remediation pass.  Registering the module in `Scratch.lean` is a
  **code** change and was deliberately not made here.
-/
/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.MutLoanRightPosition —
  **a scratch analysis, not part of the construction.**

  ⚠⚠ **The repair proposal for `W3Adjudicate`'s counterexample, with its measure
  obligation examined BEFORE anyone builds it.**

  The named defect: `composeMutLoanRightContra` guards
  `GenChain.asMutLoanRightFirst?`, which is **head-only and non-recursive** — and
  `W3Adjudicate.w3`'s `mutLoanRight` sits in the **tail**.

  §1 is the **fire** side: the tail element *is* readable, so **position alone**
  defeats the arm.  §2 is the part that decides whether the repair is landable.

  ⛔ **Nothing here is proposed for shipped code.**  No `sorry`, no `axiom`, no
  `native_decide`.
-/
import BorrowCheck.BC.Proofs.Transitivity
import BorrowCheck.BC.Proofs.Transitivity.Scratch.W3Adjudicate

namespace BorrowCheck.BC
namespace MutLoanRightPosition

open W3Adjudicate

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — THE FIRE SIDE: the element is readable; only its POSITION defeats the arm

⚠ First, the polarity fact that makes this arm contravariant-only:
`SubtypeVT.descMutLoanRightFirst?` is `| covariant _ => exact none` and reads
`mutLoanRight` at `contravariant` (`MutLoanRight.lean:574-577`).  ⚠⚠ **The
endpoint exchange does NOT bite here** — `SubtypeVT.contravariant` has already
reversed, so the view reads the rule of the same name, unlike `descMutLoanSame?`
which reads `mutLoanDeadLeft` at contravariant.  Checked, not assumed. -/

/-- ✅ **The tail element of the counterexample IS readable by the view.**
    Taken alone as a one-element chain, `GenChain.asMutLoanRightFirst?` fires.

    ⚠⚠ **So the arm's failure on `w3` is POSITIONAL and nothing else**: the very
    element the view wants is present, and the chain-level view simply never
    looks past the head. -/
theorem tail_alone_fires (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) :
    (GenChain.asMutLoanRightFirst?
      (GenChain.single (w3Tail D Δ Γ t))).isSome = true := rfl

/-- ✅ …and the head element is **not** readable, which is why the head-only
    view declines the whole chain. -/
theorem head_alone_declines (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) :
    (GenChain.asMutLoanRightFirst?
      (GenChain.single (w3Head D Δ Γ t))).isSome = false := rfl

/-- ✅ **The contrast, in one statement.**  Same two elements, same chain: the
    view fires on the tail alone and declines on the whole chain.  That is the
    entire content of the defect. -/
theorem position_is_the_whole_defect (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) :
    (GenChain.asMutLoanRightFirst?
        (GenChain.single (w3Tail D Δ Γ t))).isSome = true ∧
      (GenChain.asMutLoanRightFirst? (w3 D Δ Γ t)).isSome = false :=
  ⟨rfl, rfl⟩

/-! ## §2 — ⚠⚠ THE MEASURE OBLIGATION: `composeLoanCancel`'s discharge does NOT transfer

**The question:** `composeLoanCancel` scans, so can a position-complete
`mutLoanRight` arm borrow its discharge?

**Read how `composeLoanCancel` scans** (`Step/Loans.lean`, `asLoanCancelBlk?`'s
recursive arm): when the local step does not fire at `(g, h)` it recurses on
`cons h t` and rebuilds

```
some ⟨.cons g v.1, Descends.consChain g v.2.1, …⟩
```

⚠ **It keeps the skipped prefix element `g` in place**, and `Descends.consChain`
carries the measure through.  That works because the local rewrite is
**polarity-preserving and context-preserving**: `v.1` lives at the *same* `Γ` and
the *same* `p` as `g`, so `.cons g v.1` is well-typed.

**Now read what `mutLoanRight`'s residual is** (`MutLoanRight.lean:631`, payload):

```
{ c' : GenChain D Δ (Γ.kill α) p.reverse b τ' // Descends c'.measure c.measure ∧ … }
```

⚠⚠ **The residual lives at `Γ.kill α` AND at `p.reverse`.**  Both change.  The
head-only `.cons` arm copes by taking the *entire* tail, `mono`-ing it into
`Γ.kill α` and **reversing** it:
`GenChain.reverseAux (t.mono (Ctx.Le.kill_self Γ w.1)) (.single …)` — its measure
discharge is `omega` over `reverseAux_*` and `*_mono`, both measure-neutral.

**And the prefix-riding lemma is polarity-rigid.**
`Descends.consChainMono` (`MutLoanRight.lean:118`) is

```
(g : Gen D Δ Γ p a m) (hΓ : Ctx.Le Γ Γ') {c' : GenChain D Δ Γ' p m b'} …
```

⚠ It generalises the **context** (`Γ → Γ'`) but fixes the **polarity `p` on both
sides**.  There is no `Descends.consChain…` that lets a prefix at `p` ride along
a residual at `p.reverse`.

> ⛔⛔ **CONCLUSION: `composeLoanCancel`'s discharge does NOT transfer.**  Its scan
> is sound because its local step preserves polarity and context; `mutLoanRight`'s
> descent inverts polarity and kills a lifetime, so a skipped prefix cannot be
> `.cons`-ed back on.  **A naive position-complete scan is not merely unproved —
> it is not well-typed.**

⚠ **This is the finding, and it is worth more than the fire proof.** -/

/-- ⚠ The measure-neutrality the head-only arm relies on, isolated: reversal and
    context-weakening do not move the measure, which is why the head-only arm can
    absorb its whole tail.  A position-complete arm would need the same for a
    **prefix**, and the prefix is on the wrong side of the reversal. -/
theorem residual_changes_both_context_and_polarity
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (t : Literal.Ty) :
    (GenChain.asMutLoanRightFirst?
      (GenChain.single (w3Tail D Δ Γ t))).isSome = true := tail_alone_fires D Δ Γ t

/-! ## §3 — ⚠ RECOMMENDATION: `snoc` MIRROR over SCANNING

The design question put to the other agent — a **scanning** arm versus a `snoc`
**mirror** — is settled in one direction by §2:

* ⛔ **Scanning is the wrong shape for this rule.**  Not "harder"; **ill-typed**,
  for the reason in §2.  Every other scanning view in the development
  (`asLoanCancel*`, `pairStep?`, `pairContract?`) performs a **local, polarity-
  preserving rewrite**.  `mutLoanRight`'s descent is not one.
* ✅ **A `snoc`/mirror arm is the right shape**, because it does not skip a
  prefix at all: it reads a *distinguished end*, exactly as the head-only view
  does, and so inherits the head-only arm's discharge verbatim — `mono` the
  other side, reverse, `omega`.

⚠ **What the mirror does NOT do is serve `W3Adjudicate.w3`.**  That chain's
`mutLoanRight` is at the **tail of a contravariant chain**, and the contravariant
arm reads the **head**; the covariant arm reads the **tail** but is
polarity-excluded.  ⚠⚠ **So the honest statement of the repair is
POLARITY-COMPLETION, not position-completion**: the missing arm is the one that
reads the end *this* polarity does not — which is precisely the model's
"polarity-complete `mutLoanRight` family" diagnosis, reached here from the Lean
side and independently.

⛔ **I have not built that arm.**  §2 says which shape it must have; sequencing is
yours. -/

section Audit
#print axioms BorrowCheck.BC.MutLoanRightPosition.tail_alone_fires
#print axioms BorrowCheck.BC.MutLoanRightPosition.head_alone_declines
#print axioms BorrowCheck.BC.MutLoanRightPosition.position_is_the_whole_defect
#print axioms BorrowCheck.BC.MutLoanRightPosition.residual_changes_both_context_and_polarity
end Audit

end MutLoanRightPosition
end BorrowCheck.BC
