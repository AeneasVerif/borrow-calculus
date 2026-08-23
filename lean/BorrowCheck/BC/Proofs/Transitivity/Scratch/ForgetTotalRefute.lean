import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetTotalProbe

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetTotalRefute —
  **Lane E-refute**: the attempt to REFUTE `Coverage.ForgetBackTotalOn`
  on the `allBase` domain (hole D9 / `hT`) by an actual counterexample.

  Created empty by the supervisor and pre-registered in the `Scratch` aggregator
  so that the owning agent never has to edit `Scratch.lean` (a shared file).

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace ForgetTotalRefute

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## The domain constrains nothing about the value shape

`hT`'s domain is `P c := c.AllUses GenKinds.allBase`.  Because `Gen.Uses` of a
`base` element is `True` for **every** `GenKinds` (`SubtypeTGen.lean:377`,
`Gen.Uses.base`), a one-element `base` chain lies in `P` whatever `SubtypeVT`
derivation it wraps — including a `Subtype-MutableBorrow` derivation over a
`mutBorrow` value.  So the domain gives **no** protection against the
mutable-borrow → splice route below: the refuting chain lives inside it. -/
theorem single_base_allBase {p : Variance} {a b : Value}
    (d : SubtypeVT D Δ Γ p a b) :
    (GenChain.single (Gen.base d)).AllUses GenKinds.allBase := trivial

/-! ## The load-bearing mechanism — the budget-gated arm declines at the zero budget

`forgetMutBorrow` (`ForgetBack.lean:1366`) is dispatch arm 8, the ONLY arm of
`forgetDispatch`'s fourteen that reads the `FrozenGC` budget.  Both of its
readings — the endable one (`hf.descMutBorrow = .inr`, which makes NO recursive
`rec` call) and the descending one (`.inl`) — route through `gc.splice?`, which
declines unless `MLt (k.comp₁, k.decl, k.mass) gc.X`.  At the zero budget
`(0,0,0)` nothing is `MLt`-below it (`ForgetTotalProbe.not_mlt_zero`), so the
splice is uniformly `none`.

⚠ **Scope of "no fallback":** the lemma below proves only that *this arm* returns
`none` at `zeroGC` — there is no fallback **inside** `forgetMutBorrow`.  It does
NOT say `forgetDispatch` returns `none`: seven budget-free arms precede
`forgetMutBorrow` and six follow it, and any of the thirteen may fire.  Whether
the whole dispatch declines is a SEPARATE, open question (see the status note at
the end of this file). -/
theorem forgetMutBorrow_none_zeroGC {ins : Bool} {a b : Value}
    (c nc : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
    forgetMutBorrow c nc hf hle hnd (ForgetTotalProbe.zeroGC) rec = none := by
  simp only [forgetMutBorrow]
  cases hv : GenChain.asMutBorrowBlkF? nc with
  | none => rfl
  | some v =>
      obtain ⟨α, τ_p, τ_c, β, τ'_p, τ'_c, ⟨ha⟩, ⟨hb⟩, ⟨hlc⟩, pc, ccw⟩ := v
      subst hb
      dsimp only
      cases hf.descMutBorrow with
      | inr hend =>
          simp only [ForgetTotalProbe.splice?_none_zeroGC]
      | inl hmb =>
          cases hrec : rec ccw.1 hmb.2.1
              (MLt.forget_step_card_nodes
                (ForgetState.comp₁_le (ccw.2.trans hnd).subperm
                  hmb.2.2.2.2.subperm)
                hmb.2.2.2.1) with
          | none => simp only [hrec]
          | some hcur =>
              simp only [hrec, ForgetTotalProbe.splice?_none_zeroGC]

/-! ## Status of the refutation, and the strategic conclusion

**PROVED, machine-checked (the two lemmas above):** the `allBase` domain admits a
`mutBorrow`-valued `base` (`single_base_allBase`), and the sole budget-gated
dispatch arm returns `none` at `zeroGC` (`forgetMutBorrow_none_zeroGC`).

**ESTABLISHED — `Coverage.ForgetBackTotalOn allBase` is FALSE (as universally
quantified over `gc`).**  Both gaps the earlier review flagged are now closed;
the two facts machine-checked here (`single_base_allBase`,
`forgetMutBorrow_none_zeroGC`) supply the domain-membership and arm-8 halves, and
`laneep`'s `Scratch/ForgetTotalProve.lean` supplies the exclusivity of the other
thirteen arms.  On a single live `Subtype-MutableBorrow` base at `zeroGC`:

* **The twelve value-shaped arms (2–7, 9–14) decline by type-level
  impossibility.**  Each `some`-branch `obtain`s a witness carrying
  `ha : a = <that arm's shape>` (`.box`/`.tuple`/`.mutLoan`/`.shrLoan`/`.adt`/…);
  with `a = .mutBorrow …` no such witness exists.
* **Arm 1 `forgetFront` declines** — `SubtypeVT.asForgetGate?` accepts only
  `bot`/`mutBorrowDeadRight`/`shrBorrowDeadRight`, so a LIVE mutable borrow hits
  `_ => none`.  Machine-checked by `laneep`:
  `ForgetTotalProve.asForgetGate?_none_of_mutBorrow`,
  `forgetFront_none_of_mutBorrow_single`.
* **Arm 8 `forgetMutBorrow`** is the unique `mutBorrow` arm and both exits route
  through `gc.splice?`, which dies at `zeroGC` (`forgetMutBorrow_none_zeroGC`
  above; `ForgetTotalProve.forgetMutBorrow_eq_none_of_splice_none`).

⇒ all fourteen arms return `none` ⇒ `forgetBack = none` ⇒ `hT` is FALSE.

⭐ **The `normaliseFull` wall is DISSOLVED, not proved.**  Earlier I flagged the
one-element-preservation identity as a required, load-bearing step (RULE-41,
`ForgetCoverage.lean` §33.1/§39.2).  It is NOT needed: `normaliseFull`'s result
type is `… ⊕ …` with **both summands `GenChain D Δ Γ' .covariant a b`**, so the
**endpoint index `a` is invariant** under normalisation; and on the `allBase`
domain there is no `subst` for `handOut` to rewrite.  The twelve value-shaped
arms therefore decline **whatever chain normalisation produces**, because they
key on `a`, which is fixed.  So no payload-pinning is required.

**⇒ The budget-aware restatement IS required** — `hT` cannot be discharged as
literally stated.  `hT` is consumed at `Hole16.lean:240` →
`FrontWalk.composeForgetGate_isSome_of_walk` (`:221`), which supplies the budget
**itself**: `gc := ⟨(c.comp₁, c.decl, c.mass), rec⟩` (`FrontWalk.lean:229`),
applied only to single materialised bases `GenChain.single g.materialise`
(`FrontWalk.lean:114`).  The real call site never uses `zeroGC`; its budget is
the enclosing chain's GC-measure, which the sub-element chains sit below.  The
honest object is totality under the side-condition `MLe (c.comp₁, c.decl, c.mass)
gc.X`, proved as the bridging lemma in `Scratch/ForgetTotalBudget.lean`. -/

end ForgetTotalRefute
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ForgetTotalRefute.single_base_allBase
#print axioms BorrowCheck.BC.ForgetTotalRefute.forgetMutBorrow_none_zeroGC
end Audit
