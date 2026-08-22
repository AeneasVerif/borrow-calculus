/-
  Scratch.MutBorrowBlkRecursive — the SHIPPED form of the repoint.

  ⚠ `Scratch/MutBorrowFlipRepoint.lean` built the flip arm as a separate
  wrapper, which is **not recursive**: it calls `Gen.asMutBorrowBlk?`.  Inlining
  it into that definition makes it recursive for the first time.  This module
  builds the inlined form and answers whether it needs a `decreasing_by`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MutBorrowBlkChain
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MutBorrowBMiddleStep
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MutBorrowFlipRepoint

namespace BorrowCheck.BC
namespace MutBorrowBlkRecursive
open MeasureFirstComp

/-- **The core**: every constructor but `flip`.  ⚠ Split out so the `flip` arm
    can peel into it **without recursion**, exactly as the shipped
    `Gen.asMutBorrowF?` / `Gen.asMutLoanF?` do. -/
noncomputable def Gen.asMutBorrowBlkCore? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option (MutBorrowBlkGC D Δ Γ p a b g.measure g.nodes) := by
  cases g with
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | mutBorrow β₀ σp σc =>
          refine some ⟨β₀.bind (T_d.lftArg αs), σp.substDecl T_d αs τs,
            σc.substDecl T_d αs τs, β₀.bind (T_d.lftArg αs'),
            σp.substDecl T_d αs' τs', σc.substDecl T_d αs' τs',
            ⟨by rw [Value.substDecl]⟩, ⟨by rw [Value.substDecl]⟩,
            ⟨hv.mutBorrow_substDecl_lftComp hα⟩,
            ⟨.subst T_d σp αs αs' τs τs' hv.mutBorrow_inv_promise
              (Value.WellFormed.mutBorrow_iff.mp hwf).2.1 har.1 hα hτsh hok ps,
              ?_, ?_⟩,
            ⟨.subst T_d σc αs αs' τs τs' hv.mutBorrow_inv_content
              (Value.WellFormed.mutBorrow_iff.mp hwf).2.2 har.2 hα hτsh hok ps,
              ?_, ?_⟩⟩
          · simp only [Descends₀, Gen.measure, Gen.declSize, Gen.mass,
              Value.declOccW, Value.mutBorrow.sizeOf_spec]
            omega
          · exact List.Subperm.refl _
          · simp only [Descends, Gen.measure, Gen.npromoAt, Gen.declSize,
              Gen.mass, Value.declOccW, Value.mutBorrow.sizeOf_spec]
            omega
          · exact List.Sublist.refl _
      | lit _ => exact none
      | var _ => exact none
      | tuple _ => exact none
      | mutLoan _ _ => exact none
      | shrBorrow _ _ => exact none
      | shrLoan _ _ => exact none
      | box _ => exact none
      | adt _ _ _ => exact none
      | cons _ _ _ _ _ => exact none
      | bot _ => exact none
  | base h => exact ((Gen.base h).asMutBorrowB?).map MutBorrowBlkGC.ofB
  | both g₀ g₁ => exact ((Gen.both g₀ g₁).asMutBorrowB?).map MutBorrowBlkGC.ofB
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none

/-- **The shipped form**: one `flip` peeled into the core.  ⚠ **Non-recursive**,
    so it needs no `termination_by`/`decreasing_by` — matching the convention of
    `Gen.asMutBorrowF?` (`Step/Loans.lean:1314`), which also peels exactly one. -/
noncomputable def Gen.asMutBorrowBlkShip? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) →
    Option (MutBorrowBlkGC D Δ Γ p a b g.measure g.nodes)
  | .flip g₀ =>
      match Gen.asMutBorrowBlkCore? g₀ with
        | none => none
        | some w =>
            some ⟨w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.1, w.2.1, w.2.2.1,
              w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
              ⟨LftComp.of_reverse (by
                rw [Variance.reverse_reverse]
                exact w.2.2.2.2.2.2.2.2.1.down)⟩,
              ⟨Gen.flip w.2.2.2.2.2.2.2.2.2.1.1, by
                simpa only [Gen.measure_flip] using w.2.2.2.2.2.2.2.2.2.1.2.1,
                by simpa only [Gen.nodes] using w.2.2.2.2.2.2.2.2.2.1.2.2⟩,
              ⟨Gen.flip w.2.2.2.2.2.2.2.2.2.2.1, by
                simpa only [Gen.measure_flip] using w.2.2.2.2.2.2.2.2.2.2.2.1,
                by simpa only [Gen.nodes] using w.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  | .base h => ((Gen.base h).asMutBorrowB?).map MutBorrowBlkGC.ofB
  | .both g₀ g₁ => ((Gen.both g₀ g₁).asMutBorrowB?).map MutBorrowBlkGC.ofB
  | g => Gen.asMutBorrowBlkCore? g

/-! ## The four acceptance properties, against the SHIPPED object -/

/-- ✅ **(3) Unchanged off the `flip` arm** — `Ship?` is `Core?` there, by `rfl`,
    and `Core?` is Route 2's `asMutBorrowBlk?` verbatim on those constructors. -/
theorem ship_eq_core_base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Gen.asMutBorrowBlkShip? (Gen.base h)
      = Gen.asMutBorrowBlkCore? (Gen.base h) := rfl

theorem ship_eq_blk_base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Gen.asMutBorrowBlkShip? (Gen.base h) = (Gen.base h).asMutBorrowBlk? := rfl

/-- ✅ The core accepts whatever the narrow shipped view accepts. -/
theorem core_isSome_of_asMutBorrow? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asMutBorrow?.isSome = true) :
    (Gen.asMutBorrowBlkCore? g).isSome = true := by
  cases g with
  | base h₀ =>
      have hb := Gen.asMutBorrowB?_isSome_of_asMutBorrow? (Gen.base h₀) h
      cases hc : (Gen.base h₀).asMutBorrowB? with
      | none => rw [hc] at hb; exact absurd hb (by simp)
      | some w => simp only [Gen.asMutBorrowBlkCore?, hc]; rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h (by simp [Gen.asMutBorrow?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asMutBorrow?])
  | flip _ => exact absurd h (by simp [Gen.asMutBorrow?])
  | both _ _ => exact absurd h (by simp [Gen.asMutBorrow?])

set_option maxHeartbeats 2000000 in
/-- ✅✅ **(2) NO REGRESSION.**  *Statement*: whatever Route 2's shipped-candidate
    `Gen.asMutBorrowBlk?` accepts on a `flip`, the peel-into-core form accepts.
    ⚠ Routed through the peeled child, which is where the content lives —
    `Gen.asMutBorrow?` has no `flip` arm, so the obligation must be moved. -/
theorem ship_isSome_of_blk_flip {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {q : Variance} {a b : Value} (g₀ : Gen D Δ Γ q a b)
    (h : (Gen.flip g₀).asMutBorrowBlk?.isSome = true) :
    (Gen.asMutBorrowBlkShip? (Gen.flip g₀)).isSome = true := by
  have hB : (Gen.flip g₀).asMutBorrowB?.isSome = true :=
    (MutBorrowFlipRepoint.blk_flip_isSome_eq g₀) ▸ h
  have h0 : g₀.asMutBorrow?.isSome = true :=
    (Gen.asMutBorrowB?_flip_isSome g₀) ▸ hB
  have hc0 := core_isSome_of_asMutBorrow? g₀ h0
  simp only [Gen.asMutBorrowBlkShip?]
  cases hc : Gen.asMutBorrowBlkCore? g₀ with
  | none => rw [hc] at hc0; exact absurd hc0 (by simp)
  | some w => rfl

/-- ✅✅✅ **(1) FIRES ON §A.**  *Statement*: the shipped-shaped view returns
    `some` on `Gen.flip (Gen.subst … (.mutBorrow β₀ σp σc) …)` — the residue
    element that `Gen.asMutBorrowBlk?` and `Gen.asMutBorrowBlkF?` both decline
    (`MutBorrowFlipRepoint.decline`, `.decline_F`, on the same term). -/
theorem ship_fires_on_sectionA {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (T_d : TypeDecl) (β₀ : Option Lifetime) (σp σc : Value)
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
    (Gen.asMutBorrowBlkShip? (Gen.flip (Gen.subst T_d (.mutBorrow β₀ σp σc)
      αs αs' τs τs' hv hwf har hα hτsh hok ps))).isSome = true := rfl

#print axioms ship_fires_on_sectionA
#print axioms core_isSome_of_asMutBorrow?
#print axioms ship_isSome_of_blk_flip
#print axioms ship_eq_blk_base
#print axioms Gen.asMutBorrowBlkCore?
#print axioms Gen.asMutBorrowBlkShip?

end MutBorrowBlkRecursive
end BorrowCheck.BC
