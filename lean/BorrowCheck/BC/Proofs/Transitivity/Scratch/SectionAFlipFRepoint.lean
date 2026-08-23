/-
  Scratch.SectionAFlipFRepoint — the recursive flip arm for the **SHIPPED**
  F-side block view.

  ## Why this file exists

  Every existing §A recursive-flip experiment (`MutBorrowBlkRec.asMutBorrowBlkR?`,
  `MutBorrowFlipRepoint.asMutBorrowBlkFlip?`) is written against the **B/GC-side**
  payload `MutBorrowBlkGC` (`Scratch/MutBorrowBlkChain.lean:47`), which is
  Scratch-only.  But the **shipped** call site that reads §A chains is
  `GenChain.Reachable.mutBorrowSplice` / `.mutBorrowSpliceEnd`
  (`SubtypeTReachable.lean:225,251`), and those consume the **F-side**
  `GenChain.asMutBorrowBlkF?` → `Gen.asMutBorrowBlkF?`
  (`Step/Loans.lean:1649,1707`), whose payload is `MutBorrowBlkF`
  (`Step/Loans.lean:1637`) and whose `flip` arm is `| flip _ => exact none`
  (`Step/Loans.lean:1758`).

  So the decision-relevant question — *does the recursive flip arm type-check on
  the shipped F-side payload?* — has never been run.  This file runs it.

  The F-side payload is asymmetric: the promise child is a **bare** `Gen … p.reverse`
  and the content child is `{ gc : Gen … p // gc.nodes.Sublist ns }`.  The flip
  transport swaps the two endpoints, re-`flip`s both children, and reverses the
  `LftComp` via `LftComp.of_reverse ∘ Variance.reverse_reverse` — exactly as the
  GC-side arm does, minus the (absent) measure obligations.
-/
import BorrowCheck.BC.Proofs.Transitivity

namespace BorrowCheck.BC
namespace SectionAFlipFRepoint

set_option maxHeartbeats 4000000 in
/-- **The recursive flip arm on the shipped F-side payload.**  Written in
    EQUATION style (`| _, _, _, .flip g₀ => …`) so that the equation compiler
    binds the child polarity `q` with parent `p = q.reverse`, which makes every
    flip transport definitional; a `cases g with` form fails dependent
    elimination on `Gen.flip`.  Off the `flip` arm it is the shipped
    `Gen.asMutBorrowBlkF?` verbatim. -/
noncomputable def Gen.asMutBorrowBlkFR? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} : {p : Variance} → {a b : Value} → (g : Gen D Δ Γ p a b) →
    Option (MutBorrowBlkF D Δ Γ p a b g.nodes)
  | _, _, _, .flip g₀ =>
      match Gen.asMutBorrowBlkFR? g₀ with
      | none => none
      | some w =>
          some ⟨w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.1, w.2.1, w.2.2.1,
            w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
            ⟨LftComp.of_reverse (by
              rw [Variance.reverse_reverse]
              exact w.2.2.2.2.2.2.2.2.1.down)⟩,
            Gen.flip w.2.2.2.2.2.2.2.2.2.1,
            ⟨Gen.flip w.2.2.2.2.2.2.2.2.2.2.1, by
              simpa only [Gen.nodes] using w.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  | _, _, _, g => Gen.asMutBorrowBlkF? g

/-! ## §1 — the four properties -/

/-- ✅ **(3) Unchanged off the `flip` arm** — by `rfl`. -/
theorem FR_eq_shipped_base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Gen.asMutBorrowBlkFR? (Gen.base h) = (Gen.base h).asMutBorrowBlkF? := rfl

theorem FR_eq_shipped_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (g₀ : Gen D Δ Γ .covariant a b) (g₁ : Gen D Δ Γ .covariant b a) :
    Gen.asMutBorrowBlkFR? (Gen.both g₀ g₁) = (Gen.both g₀ g₁).asMutBorrowBlkF? := rfl

/-- ✅✅ **(2) NO REGRESSION** — whatever the shipped F-side view accepts, the
    recursive arm accepts.  Off `flip` it is definitionally equal; on `flip` the
    shipped view is `none`, so there is nothing to preserve. -/
theorem FR_isSome_of_shipped {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asMutBorrowBlkF?.isSome = true) :
    (Gen.asMutBorrowBlkFR? g).isSome = true := by
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | both _ _ => exact h
  | flip _ => exact absurd h (by simp [Gen.asMutBorrowBlkF?])

/-! ## §2 — fires on §A, and on nested flips -/

section Fires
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

noncomputable abbrev blk :=
  Gen.subst (Δ := Δ) (Γ := Γ) T_d (.mutBorrow β₀ σp σc) αs αs' τs τs'
    hv hwf har hα hτsh hok ps

/-- ⛔ **The shipped F-side view DECLINES the §A residue** — the `| flip _ => none`
    obstruction. -/
theorem shipped_declines_sectionA :
    (Gen.flip (blk T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps)).asMutBorrowBlkF?
      = none := rfl

/-- ✅✅✅ **THE RESULT: the recursive F-side arm FIRES on the §A residue.** -/
theorem FR_fires_on_sectionA :
    (Gen.asMutBorrowBlkFR? (Gen.flip
      (blk T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps))).isSome
      = true := rfl

/-- ✅✅ …and on a **doubly** flipped block, which a single peel would miss. -/
theorem FR_fires_on_double_flip :
    (Gen.asMutBorrowBlkFR? (Gen.flip (Gen.flip
      (blk T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps)))).isSome
      = true := rfl

end Fires

/-! ## §3 — the block-aware CHAIN WALK over the recursive F-side element view

Route: the shipped `GenChain.asMutBorrowBlkF?` (`Step/Loans.lean:1707`) verbatim,
with the element view swapped for `Gen.asMutBorrowBlkFR?`.  The `cons`
composition, the endpoint stitching (`Value.mutBorrow_inj3`,
`LftComp.trans_of_eq`, `GenChain.castLeft`), and the node bound
(`GenChain.cons_castLeft_sublist`) are unchanged — the only new behaviour is that
the element view now reads a §A element instead of declining it. -/

set_option maxHeartbeats 4000000 in
/-- **The block-aware chain walk over the recursive F-side element view.** -/
noncomputable def GenChain.asMutBorrowBlkFRWalk? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option (MutBorrowChainBlkF D Δ Γ p a b c.nodes)
  | _, _, .single g =>
      (Gen.asMutBorrowBlkFR? g).map fun w =>
        ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
          w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
          .single w.2.2.2.2.2.2.2.2.2.1,
          ⟨.single w.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  | _, _, .cons g c =>
      match Gen.asMutBorrowBlkFR? g, GenChain.asMutBorrowBlkFRWalk? c with
      | some w, some v => by
          have hm := Value.mutBorrow_inj3
            (w.2.2.2.2.2.2.2.1.down.symm.trans v.2.2.2.2.2.2.1.down)
          exact some ⟨w.1, w.2.1, w.2.2.1, v.2.2.2.1, v.2.2.2.2.1,
            v.2.2.2.2.2.1, w.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.1,
            ⟨LftComp.trans_of_eq hm.1 w.2.2.2.2.2.2.2.2.1.down
              v.2.2.2.2.2.2.2.2.1.down⟩,
            .cons w.2.2.2.2.2.2.2.2.2.1
              (GenChain.castLeft hm.2.1.symm v.2.2.2.2.2.2.2.2.2.1).1,
            ⟨.cons w.2.2.2.2.2.2.2.2.2.2.1
              (GenChain.castLeft hm.2.2.symm v.2.2.2.2.2.2.2.2.2.2.1).1,
              GenChain.cons_castLeft_sublist g c hm.2.2.symm
                w.2.2.2.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.2.2.1
                w.2.2.2.2.2.2.2.2.2.2.2 v.2.2.2.2.2.2.2.2.2.2.2⟩⟩
      | _, _ => none

/-- ✅ **No regression at the chain level** — off any `flip` element the walk
    agrees with the shipped `GenChain.asMutBorrowBlkF?` on a `single`. -/
theorem FRWalk_single_eq_shipped {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    GenChain.asMutBorrowBlkFRWalk? (GenChain.single (Gen.base h))
      = (GenChain.single (Gen.base h)).asMutBorrowBlkF? := rfl

section WalkFires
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

/-- The §A element with both endpoints equal (`αs = αs'`, `τs = τs'`), so a
    chain of copies composes. -/
noncomputable abbrev e :=
  Gen.flip (Gen.subst (Δ := Δ) (Γ := Γ) T_d (.mutBorrow β₀ σp σc)
    αs αs τs τs hv hwf har hα hτsh hok ps)

/-- ⛔ The shipped walk declines a one-element §A chain… -/
theorem shipped_walk_single_none :
    (GenChain.single (e T_d β₀ σp σc αs τs hv hwf har hα hτsh hok ps)).asMutBorrowBlkF?
      = none := rfl

/-- ⛔ …and a two-element one. -/
theorem shipped_walk_cons_none :
    (GenChain.cons (e T_d β₀ σp σc αs τs hv hwf har hα hτsh hok ps)
      (.single (e T_d β₀ σp σc αs τs hv hwf har hα hτsh hok ps))).asMutBorrowBlkF?
      = none := rfl

/-- ✅✅✅ The recursive F-side walk FIRES on the one-element §A chain… -/
theorem FRWalk_single_fires :
    (GenChain.asMutBorrowBlkFRWalk?
      (GenChain.single (e T_d β₀ σp σc αs τs hv hwf har hα hτsh hok ps))).isSome
      = true := rfl

/-- ✅✅✅ …and on a **two-element** §A chain — the `cons` step composes. -/
theorem FRWalk_cons_fires :
    (GenChain.asMutBorrowBlkFRWalk?
      (GenChain.cons (e T_d β₀ σp σc αs τs hv hwf har hα hτsh hok ps)
        (.single (e T_d β₀ σp σc αs τs hv hwf har hα hτsh hok ps)))).isSome
      = true := rfl

end WalkFires

#print axioms Gen.asMutBorrowBlkFR?
#print axioms FR_eq_shipped_base
#print axioms FR_eq_shipped_both
#print axioms FR_isSome_of_shipped
#print axioms shipped_declines_sectionA
#print axioms FR_fires_on_sectionA
#print axioms FR_fires_on_double_flip
#print axioms GenChain.asMutBorrowBlkFRWalk?
#print axioms FRWalk_single_eq_shipped
#print axioms shipped_walk_single_none
#print axioms shipped_walk_cons_none
#print axioms FRWalk_single_fires
#print axioms FRWalk_cons_fires

end SectionAFlipFRepoint
end BorrowCheck.BC
