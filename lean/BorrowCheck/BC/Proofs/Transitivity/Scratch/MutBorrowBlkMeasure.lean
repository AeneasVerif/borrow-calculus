import BorrowCheck.BC.Proofs.Transitivity
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MeasureFirstComp

/-!
# ⚠⚠ Probe 2 — `Gen.asMutBorrowBlk?`, built

`Step/Loans.lean:1548` records the block arm of the mutable-borrow view as a
**measure obstruction**: the promise child returns at `p.reverse`, `Descends`'
first component is `Gen.npromoAt`, and `npromoAt` charges disjoint halves by
polarity, so `Descends` asks `Σ h.npromo ≤ 0`.

Probe 1 (`MeasureFirstComp.lean`) showed the *only* consumer of that `Descends`,
`MLt.of_card_le_of_descends_normalised`, **discards its first component**.

This file builds the view with the promise child's obligation weakened to
`Descends₀` — comp₂/comp₃ only — and nothing else changed.  ⚠ The **current**
child keeps the FULL `Descends`: at the unreversed polarity `npromoAt` is equal
on both sides, so nothing is lost there.
-/

namespace BorrowCheck.BC
open MeasureFirstComp

/-- The GC-side mutable-borrow payload, with the promise child's `Descends`
    weakened to the part its consumer actually reads. -/
abbrev MutBorrowBlk (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (a b : Value) (g : Gen D Δ Γ p a b) : Type :=
  (α : Option Lifetime) ×' (τ_p : Value) ×' (τ_c : Value) ×'
    (β : Option Lifetime) ×' (τ'_p : Value) ×' (τ'_c : Value) ×'
    PLift (a = .mutBorrow α τ_p τ_c) ×' PLift (b = .mutBorrow β τ'_p τ'_c) ×'
    PLift (LftComp Γ p α β) ×'
    { gp : Gen D Δ Γ p.reverse τ_p τ'_p //
      Descends₀ gp.measure g.measure ∧ gp.nodes.Subperm g.nodes } ×'
    { gc : Gen D Δ Γ p τ_c τ'_c //
      Descends gc.measure g.measure ∧ gc.nodes.Sublist g.nodes }

/-- ⚠⚠ **The block arm, built.**  This is the arm `Gen.asMutBorrowB?` cannot
    carry.  Both children are `Gen.subst` over the two halves of the declared
    `.mutBorrow`; the promise sits at `p.reverse` and the current at `p`. -/
noncomputable def Gen.asMutBorrowBlk_subst
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    (T_d : TypeDecl) (β₀ : Option Lifetime) (σp σc : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv : WfVariance D false p T_d (.mutBorrow β₀ σp σc))
    (hwf : (Value.mutBorrow β₀ σp σc).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.mutBorrow β₀ σp σc).ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    MutBorrowBlk D Δ Γ p _ _
      (Gen.subst T_d (.mutBorrow β₀ σp σc) αs αs' τs τs'
        hv hwf har hα hτsh hok ps) := by
  refine ⟨β₀.bind (T_d.lftArg αs), σp.substDecl T_d αs τs,
    σc.substDecl T_d αs τs, β₀.bind (T_d.lftArg αs'),
    σp.substDecl T_d αs' τs', σc.substDecl T_d αs' τs',
    ⟨by rw [Value.substDecl]⟩, ⟨by rw [Value.substDecl]⟩,
    ⟨hv.mutBorrow_substDecl_lftComp hα⟩,
    ⟨.subst T_d σp αs αs' τs τs' hv.mutBorrow_inv_promise
      (Value.WellFormed.mutBorrow_iff.mp hwf).2.1 har.1 hα hτsh hok ps, ?_, ?_⟩,
    ⟨.subst T_d σc αs αs' τs τs' hv.mutBorrow_inv_content
      (Value.WellFormed.mutBorrow_iff.mp hwf).2.2 har.2 hα hτsh hok ps, ?_, ?_⟩⟩
  -- promise: comp₂ strictly drops, comp₃ does not rise.  comp₁ is NOT asked.
  · simp only [Descends₀, Gen.measure, Gen.declSize, Gen.mass,
      Value.declOccW, Value.mutBorrow.sizeOf_spec]
    omega
  · exact List.Subperm.refl _
  -- current: the FULL `Descends`, comp₁ included — it is an equality here.
  · simp only [Descends, Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass,
      Value.declOccW, Value.mutBorrow.sizeOf_spec]
    omega
  · exact List.Sublist.refl _

end BorrowCheck.BC

namespace BorrowCheck.BC
open MeasureFirstComp

/-! ## ⚠ Probe 3 — does the weakened payload still FEED the recursion?

`composeMutBorrow` (`SubtypeTCompose.lean:1398`) turns the promise child's
payload into the `MLt` that `ComposeRec` demands via

```
MLt.of_card_le_of_descends_normalised
  (Nat.le_trans (DerivSkel.card_le_card_of_subset  …nodes….subset)
                (GenChain.comp₁_le_of_nodes_subperm …))
  …Descends…  …MLe…
```

Only the middle argument changes.  The card bound — the component that is the
*actual* recursion key — is derived from the **nodes**, which the weakened
payload still carries in full. -/

/-- ✅ **The card bound survives verbatim**: it is built from the nodes clause,
    which `Descends₀` does not touch. -/
theorem promise_card_bound {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {c : GenChain D Δ Γ p a b}
    {q : Variance} {x y : Value} {gp : Gen D Δ Γ q x y}
    (hsub : gp.nodes.Subperm c.nodes) :
    DerivSkel.card gp.nodes ≤ c.comp₁ :=
  DerivSkel.card_le_card_of_subset hsub.subset

/-- ⚠⚠ **End to end: the weakened promise payload still produces the `MLt`.**
    Same shape as the shipped call, with `of_card_le_of_descends₀_normalised`
    in place of the full-`Descends` bridge. -/
theorem promise_step_MLt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {c : GenChain D Δ Γ p a b}
    {q : Variance} {x y : Value} {gp : Gen D Δ Γ q x y}
    {n₁ : Nat} {dd dm y' nd nm z gd gm : Nat}
    (hsub : gp.nodes.Subperm c.nodes) (hcc : c.comp₁ ≤ n₁)
    (hd : Descends₀ (gp.measure.1, dd, dm) (y', nd, nm))
    (hn : MLe (y', nd, nm) (z, gd, gm)) :
    MLt (DerivSkel.card gp.nodes, dd, dm) (n₁, gd, gm) :=
  MeasureFirstComp.of_card_le_of_descends₀_normalised
    (Nat.le_trans (promise_card_bound hsub) hcc) hd hn

end BorrowCheck.BC
