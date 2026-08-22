/-
  Scratch.SectionAComposed — items 1 + 2 composed: the block-aware CHAIN walk
  pushing through the RECURSIVE element view.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MutBorrowBlkRec

namespace BorrowCheck.BC
namespace SectionAComposed
open MeasureFirstComp

set_option maxHeartbeats 4000000 in
/-- **The walk over the recursive element view.**  Route 2's
    `GenChain.asMutBorrowBlk?` verbatim, with the element view swapped for
    `MutBorrowBlkRec.Gen.asMutBorrowBlkR?`. -/
noncomputable def GenChain.asMutBorrowBlkRWalk? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option (MutBorrowChainBlk D Δ Γ p a b c.measure c.nodes)
  | _, _, .single g =>
      match MutBorrowBlkRec.Gen.asMutBorrowBlkR? g with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
            w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
            ⟨.single w.2.2.2.2.2.2.2.2.2.1.1,
              w.2.2.2.2.2.2.2.2.2.1.2.1, w.2.2.2.2.2.2.2.2.2.1.2.2⟩,
            ⟨.single w.2.2.2.2.2.2.2.2.2.2.1,
              w.2.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  | _, _, .cons g c =>
      match MutBorrowBlkRec.Gen.asMutBorrowBlkR? g,
            GenChain.asMutBorrowBlkRWalk? c with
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

/-! ## The §A chains -/

section Fires
variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
  (T_d : TypeDecl) (β₀ : Option Lifetime) (σp σc : Value)
  (αs : List (Option Lifetime)) (τs : List Value)
  (hv : WfVariance D false p T_d (.mutBorrow β₀ σp σc))
  (hwf : (Value.mutBorrow β₀ σp σc).WellFormed D T_d.boundTyVarCtx)
  (har : (Value.mutBorrow β₀ σp σc).ArityOk D)
  (hα : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs (T_d.lifetimes[l]).name))
  (hτsh : ∀ j (hj : j < T_d.typeVars.length),
    SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
  (hok : SubstWfOk D T_d Δ τs τs)
  (ps : ∀ i, i < T_d.typeVars.length →
    SubtypeVT D Δ Γ (T_d.tyVarVariance i)
      ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
      ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))

/-- The §A element, with `αs = αs'` and `τs = τs'` so both endpoints coincide
    and chains of it compose. -/
noncomputable abbrev e :=
  Gen.flip (Gen.subst (Δ := Δ) (Γ := Γ) T_d (.mutBorrow β₀ σp σc)
    αs αs τs τs hv hwf har hα hτsh hok ps)

/-- ⛔ The shipped walk declines a ONE-element §A chain… -/
theorem shipped_single_none :
    (GenChain.single (e T_d β₀ σp σc αs τs hv hwf har hα hτsh hok ps)).asMutBorrow?
      = none := rfl

/-- ⛔ …and a TWO-element one. -/
theorem shipped_cons_none :
    (GenChain.cons (e T_d β₀ σp σc αs τs hv hwf har hα hτsh hok ps)
      (.single (e T_d β₀ σp σc αs τs hv hwf har hα hτsh hok ps))).asMutBorrow?
      = none := rfl

/-- ✅✅✅ The composed walk FIRES on the one-element §A chain… -/
theorem composed_single_fires :
    (GenChain.asMutBorrowBlkRWalk?
      (GenChain.single (e T_d β₀ σp σc αs τs hv hwf har hα hτsh hok ps))).isSome
      = true := rfl

/-- ✅✅✅ …and on a **two-element** §A chain — the `cons` step composes. -/
theorem composed_cons_fires :
    (GenChain.asMutBorrowBlkRWalk?
      (GenChain.cons (e T_d β₀ σp σc αs τs hv hwf har hα hτsh hok ps)
        (.single (e T_d β₀ σp σc αs τs hv hwf har hα hτsh hok ps)))).isSome
      = true := rfl

end Fires

#print axioms GenChain.asMutBorrowBlkRWalk?
#print axioms shipped_single_none
#print axioms shipped_cons_none
#print axioms composed_single_fires
#print axioms composed_cons_fires

end SectionAComposed
end BorrowCheck.BC
