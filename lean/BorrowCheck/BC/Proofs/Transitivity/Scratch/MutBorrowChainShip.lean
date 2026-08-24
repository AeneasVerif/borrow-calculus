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
  Scratch.MutBorrowChainShip — §A piece 1: the block-aware CHAIN walk.

  ⚠ Finding first: a block-aware chain walk **already exists, twice**.  The gap
  is one layer down, in the element view's `flip` arm.  See the report.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MutBorrowBlkRecursive

namespace BorrowCheck.BC
namespace MutBorrowChainShip
open MeasureFirstComp

set_option maxHeartbeats 4000000 in
/-- **The walk, pushing through the repointed element view.**  Structurally
    identical to `GenChain.asMutBorrowBlk?` (`MutBorrowBlkChain.lean:178`); the
    ONLY change is `g.asMutBorrowBlk?` ↦ `Gen.asMutBorrowBlkShip?`. -/
noncomputable def GenChain.asMutBorrowBlkShip? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option (MutBorrowChainBlk D Δ Γ p a b c.measure c.nodes)
  | _, _, .single g =>
      match MutBorrowBlkRecursive.Gen.asMutBorrowBlkShip? g with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
            w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
            ⟨.single w.2.2.2.2.2.2.2.2.2.1.1,
              w.2.2.2.2.2.2.2.2.2.1.2.1, w.2.2.2.2.2.2.2.2.2.1.2.2⟩,
            ⟨.single w.2.2.2.2.2.2.2.2.2.2.1,
              w.2.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  | _, _, .cons g c =>
      match MutBorrowBlkRecursive.Gen.asMutBorrowBlkShip? g, GenChain.asMutBorrowBlkShip? c with
      | some w, some v => by
          have hm := Value.mutBorrow_inj3
            (w.2.2.2.2.2.2.2.1.down.symm.trans v.2.2.2.2.2.2.1.down)
          exact some ⟨w.1, w.2.1, w.2.2.1, v.2.2.2.1, v.2.2.2.2.1,
            v.2.2.2.2.2.1, w.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.1,
            ⟨LftComp.trans_of_eq hm.1 w.2.2.2.2.2.2.2.2.1.down
              v.2.2.2.2.2.2.2.2.1.down⟩,
            ⟨.cons w.2.2.2.2.2.2.2.2.2.1.1
              (GenChain.castLeft hm.2.1.symm v.2.2.2.2.2.2.2.2.2.1.1).1,
              GenChain.cons_castLeft_descends₀ g c hm.2.1.symm
                w.2.2.2.2.2.2.2.2.2.1.1 v.2.2.2.2.2.2.2.2.2.1.1
                w.2.2.2.2.2.2.2.2.2.1.2.1 v.2.2.2.2.2.2.2.2.2.1.2.1,
              GenChain.cons_castLeft_subperm g c hm.2.1.symm
                w.2.2.2.2.2.2.2.2.2.1.1 v.2.2.2.2.2.2.2.2.2.1.1
                w.2.2.2.2.2.2.2.2.2.1.2.2 v.2.2.2.2.2.2.2.2.2.1.2.2⟩,
            ⟨.cons w.2.2.2.2.2.2.2.2.2.2.1
              (GenChain.castLeft hm.2.2.symm v.2.2.2.2.2.2.2.2.2.2.1).1,
              GenChain.cons_castLeft_descends g c hm.2.2.symm
                w.2.2.2.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.2.2.1
                w.2.2.2.2.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.2.2.2.1,
              GenChain.cons_castLeft_sublist g c hm.2.2.symm
                w.2.2.2.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.2.2.1
                w.2.2.2.2.2.2.2.2.2.2.2.2 v.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
      | _, _ => none

/-! ## ⚠⚠⚠ The three-way CHAIN-level adjudication, on one term

`cA := GenChain.single (Gen.flip (Gen.subst … (.mutBorrow β₀ σp σc) …))` — a
chain holding §A's residue element. -/

section Adjudicate
variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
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
      ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))

noncomputable abbrev cA :=
  GenChain.single (Gen.flip (Gen.subst (Δ := Δ) (Γ := Γ) T_d
    (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok ps))

/-- ⛔ **(a) The SHIPPED walk dies** — this is the content of the other agent's
    `asMutBorrow?_eq_none_of_hasSectionA`, on this term. -/
theorem shipped_walk_none :
    (cA T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps).asMutBorrow?
      = none := rfl

/-- ⛔ **(b) Route 2's block walk ALSO dies** — not because the walk is narrow,
    but because its ELEMENT view declines a `flip`. -/
theorem route2_walk_none :
    (cA T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps).asMutBorrowBlk?
      = none := rfl

/-- ✅✅✅ **(c) The repointed walk FIRES.**  Same chain, same `rfl`. -/
theorem ship_walk_fires :
    (GenChain.asMutBorrowBlkShip?
      (cA T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps)).isSome
      = true := rfl

end Adjudicate

#print axioms shipped_walk_none
#print axioms route2_walk_none
#print axioms ship_walk_fires
#print axioms GenChain.asMutBorrowBlkShip?

end MutBorrowChainShip
end BorrowCheck.BC
