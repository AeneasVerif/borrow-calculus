/-
  Scratch.MutBorrowBlkRec — the RECURSIVE flip arm, attempted.

  ⚠ The model measures 327 newly-admitted chains (all UNIFORM, MIXED = 0) for a
  block view whose `flip` arm RECURSES rather than delegates.  The falsifiable
  part is whether that recursion type-checks: the return type is
  `MutBorrowBlkGC … g.measure g.nodes`, so recursing under a `flip` must
  re-derive those bounds.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MutBorrowBlkRecursive

namespace BorrowCheck.BC
namespace MutBorrowBlkRec
open MeasureFirstComp

set_option maxHeartbeats 4000000 in
/-- **The recursive flip arm.**  ⚠ Written in EQUATION style: the parent in the
    `flip` case is literally `.flip g₀`, which is what a `decreasing_by` goal
    needs in order to unfold.  (A `cases g with` version fails: structural
    recursion cannot eliminate the call because `Gen.flip` changes the indices,
    and the tactic form leaves the parent equation unsubstituted.) -/
noncomputable def Gen.asMutBorrowBlkR? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} : {p : Variance} → {a b : Value} → (g : Gen D Δ Γ p a b) →
    Option (MutBorrowBlkGC D Δ Γ p a b g.measure g.nodes)
  | _, _, _, .flip g₀ =>
      match Gen.asMutBorrowBlkR? g₀ with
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
  | _, _, _, g => MutBorrowBlkRecursive.Gen.asMutBorrowBlkCore? g

/-! ## §2 — the four properties -/

/-- ✅ **(3) Unchanged off the `flip` arm** — by `rfl`. -/
theorem R_eq_core_base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Gen.asMutBorrowBlkR? (Gen.base h)
      = MutBorrowBlkRecursive.Gen.asMutBorrowBlkCore? (Gen.base h) := rfl

theorem R_eq_blk_base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Gen.asMutBorrowBlkR? (Gen.base h) = (Gen.base h).asMutBorrowBlk? := rfl

/-- ✅ The recursive view subsumes the core. -/
theorem R_isSome_of_core {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : (MutBorrowBlkRecursive.Gen.asMutBorrowBlkCore? g).isSome = true) :
    (Gen.asMutBorrowBlkR? g).isSome = true := by
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | both _ _ => exact h
  | flip _ => exact absurd h (by simp [MutBorrowBlkRecursive.Gen.asMutBorrowBlkCore?])

set_option maxHeartbeats 4000000 in
/-- ✅✅ **(2) NO REGRESSION** — *statement*: whatever Route 2's
    `Gen.asMutBorrowBlk?` accepts on a `flip`, the recursive arm accepts. -/
theorem R_isSome_of_blk_flip {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {q : Variance} {a b : Value} (g₀ : Gen D Δ Γ q a b)
    (h : (Gen.flip g₀).asMutBorrowBlk?.isSome = true) :
    (Gen.asMutBorrowBlkR? (Gen.flip g₀)).isSome = true := by
  have hB : (Gen.flip g₀).asMutBorrowB?.isSome = true :=
    (MutBorrowFlipRepoint.blk_flip_isSome_eq g₀) ▸ h
  have h0 : g₀.asMutBorrow?.isSome = true :=
    (Gen.asMutBorrowB?_flip_isSome g₀) ▸ hB
  have hR : (Gen.asMutBorrowBlkR? g₀).isSome = true :=
    R_isSome_of_core g₀ (MutBorrowBlkRecursive.core_isSome_of_asMutBorrow? g₀ h0)
  simp only [Gen.asMutBorrowBlkR?]
  cases hc : Gen.asMutBorrowBlkR? g₀ with
  | none => rw [hc] at hR; exact absurd hR (by simp)
  | some w => rfl

/-! ### §2.1 (1) Fires on §A — and on NESTED flips, which is what recursion buys -/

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

/-- ✅✅✅ **(1) FIRES ON §A.** -/
theorem R_fires_on_sectionA :
    (Gen.asMutBorrowBlkR? (Gen.flip
      (blk T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps))).isSome
      = true := rfl

/-- ✅✅ …and on a **doubly** flipped block, which a single peel would miss.
    ⚠ This is the difference the model measured between delegating and
    recursing. -/
theorem R_fires_on_double_flip :
    (Gen.asMutBorrowBlkR? (Gen.flip (Gen.flip
      (blk T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps)))).isSome
      = true := rfl

end Fires

#print axioms R_eq_blk_base
#print axioms R_isSome_of_blk_flip
#print axioms R_fires_on_sectionA
#print axioms R_fires_on_double_flip
#print axioms Gen.asMutBorrowBlkR?

end MutBorrowBlkRec
end BorrowCheck.BC
