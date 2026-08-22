import BorrowCheck.BC.Proofs.Transitivity
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MeasureFirstComp

/-!
# ⚠⚠ The CHAIN LIFT for the mutable-borrow block view

`GenChain.asMutBorrow?` (`Step/Loans.lean:1496`) is a **uniform walk**: its `cons`
case demands `g.asMutBorrowB?` *and* `c.asMutBorrow?` both `some`, else `none`.
So the element-level arm does **not** lift automatically — every element of the
chain must carry the view, and today a chain mixing a `subst`-block `mutBorrow`
with an ordinary one falls through at the block.

This file supplies the whole walk with the block arm included, promise obligation
weakened to `Descends₀` (the part `MLt.of_card_le_of_descends_normalised` reads —
see `MeasureFirstComp.lean`).

⚠ **The `flip` arm is deliberately `none`** — the flip wrapper is owned by
another workstream; see §"What this does NOT do" at the end.
-/

namespace BorrowCheck.BC
open MeasureFirstComp

/-! ## §1 — `Descends₀` composes exactly as `Descends` does -/

theorem Descends₀.add {m₁ m₁' m₂ m₂' : Nat × Nat × Nat}
    (h₁ : Descends₀ m₁ m₁') (h₂ : Descends₀ m₂ m₂') :
    Descends₀ (m₁.1 + m₂.1, m₁.2.1 + m₂.2.1, m₁.2.2 + m₂.2.2)
      (m₁'.1 + m₂'.1, m₁'.2.1 + m₂'.2.1, m₁'.2.2 + m₂'.2.2) := by
  simp only [Descends₀] at h₁ h₂ ⊢
  omega

/-- The promise half of the `cons` case, on the weakened obligation. -/
theorem GenChain.cons_castLeft_descends₀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {a mid b x m m' y : Value} (g : Gen D Δ Γ p a mid)
    (c : GenChain D Δ Γ p mid b) (hm : m' = m) (gp : Gen D Δ Γ q x m)
    (cp : GenChain D Δ Γ q m' y) (hgd : Descends₀ gp.measure g.measure)
    (hcd : Descends₀ cp.measure c.measure) :
    Descends₀ (GenChain.cons gp (GenChain.castLeft hm cp).1).measure
      (GenChain.cons g c).measure := by
  simp only [GenChain.measure_cons, (GenChain.castLeft hm cp).2.1]
  exact Descends₀.add hgd hcd

/-! ## §2 — the element payload and the element view -/

/-- The GC-side mutable-borrow payload, promise obligation weakened. -/
abbrev MutBorrowBlkGC (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (a b : Value) (m : Nat × Nat × Nat) (ns : List DerivSkel) : Type :=
  (α : Option Lifetime) ×' (τ_p : Value) ×' (τ_c : Value) ×'
    (β : Option Lifetime) ×' (τ'_p : Value) ×' (τ'_c : Value) ×'
    PLift (a = .mutBorrow α τ_p τ_c) ×' PLift (b = .mutBorrow β τ'_p τ'_c) ×'
    PLift (LftComp Γ p α β) ×'
    { gp : Gen D Δ Γ p.reverse τ_p τ'_p //
      Descends₀ gp.measure m ∧ gp.nodes.Subperm ns } ×'
    { gc : Gen D Δ Γ p τ_c τ'_c //
      Descends gc.measure m ∧ gc.nodes.Sublist ns }

/-- Weaken a shipped `asMutBorrowB?` payload to the block-view payload: only the
    promise child's obligation changes, by `descends_to₀`. -/
def MutBorrowBlkGC.ofB {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} {m : Nat × Nat × Nat} {ns : List DerivSkel}
    (w : (α : Option Lifetime) ×' (τ_p : Value) ×' (τ_c : Value) ×'
      (β : Option Lifetime) ×' (τ'_p : Value) ×' (τ'_c : Value) ×'
      PLift (a = .mutBorrow α τ_p τ_c) ×' PLift (b = .mutBorrow β τ'_p τ'_c) ×'
      PLift (LftComp Γ p α β) ×'
      { gp : Gen D Δ Γ p.reverse τ_p τ'_p //
        Descends gp.measure m ∧ gp.nodes.Subperm ns } ×'
      { gc : Gen D Δ Γ p τ_c τ'_c //
        Descends gc.measure m ∧ gc.nodes.Sublist ns }) :
    MutBorrowBlkGC D Δ Γ p a b m ns :=
  ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
    w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
    ⟨w.2.2.2.2.2.2.2.2.2.1.1,
      descends_to₀ w.2.2.2.2.2.2.2.2.2.1.2.1,
      w.2.2.2.2.2.2.2.2.2.1.2.2⟩,
    w.2.2.2.2.2.2.2.2.2.2⟩

/-- ⚠⚠ **The element view, block arm included.**  `base`/`both` delegate to the
    shipped `Gen.asMutBorrowB?` and weaken the promise obligation; the `subst`
    arm over a `.mutBorrow` declared type is the one §70.3 called impossible. -/
noncomputable def Gen.asMutBorrowBlk? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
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
  -- ⚠ `Gen.asMutBorrowB?` falls through to `Gen.asMutBorrowF?`, which DOES have
  -- a `flip` arm, so declining here would be a REGRESSION.  Delegate.
  | flip g₀ => exact ((Gen.flip g₀).asMutBorrowB?).map MutBorrowBlkGC.ofB

/-! ## §3 — no regression: the new view claims everything the shipped one does -/

/-- ✅ **`asMutBorrowBlk?` extends `asMutBorrowB?`.**  So replacing the walk's
    element view cannot lose a chain that is accepted today. -/
theorem Gen.asMutBorrowBlk?_isSome_of_B {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asMutBorrowB?.isSome = true) : g.asMutBorrowBlk?.isSome = true := by
  cases g with
  | base _ => simpa [Gen.asMutBorrowBlk?] using h
  | both _ _ => simpa [Gen.asMutBorrowBlk?] using h
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ => cases σ <;> exact Bool.noConfusion h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Bool.noConfusion h
  | flip _ => simpa [Gen.asMutBorrowBlk?] using h

/-- ⚠⚠ …and it strictly extends it: on a `subst` block over a `.mutBorrow`
    declared type the shipped view is `none` and the new one **fires**. -/
theorem Gen.asMutBorrowBlk?_fires_on_block {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} (T_d : TypeDecl) (β₀ : Option Lifetime)
    (σp σc : Value) (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc)
        αs αs' τs τs' hv hwf har hα hτsh hok ps).asMutBorrowB? = none ∧
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc)
        αs αs' τs τs' hv hwf har hα hτsh hok ps).asMutBorrowBlk?.isSome = true :=
  ⟨rfl, rfl⟩

end BorrowCheck.BC

namespace BorrowCheck.BC
open MeasureFirstComp

/-! ## §4 — ⚠⚠ THE CHAIN LIFT

`GenChain.asMutBorrow?`'s walk, with the element view replaced by
`Gen.asMutBorrowBlk?` and the promise obligation weakened to `Descends₀`. -/

/-- The chain payload. -/
abbrev MutBorrowChainBlk (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (p : Variance) (a b : Value) (m : Nat × Nat × Nat)
    (ns : List DerivSkel) : Type :=
  (α : Option Lifetime) ×' (τ_p : Value) ×' (τ_c : Value) ×'
    (β : Option Lifetime) ×' (τ'_p : Value) ×' (τ'_c : Value) ×'
    PLift (a = .mutBorrow α τ_p τ_c) ×' PLift (b = .mutBorrow β τ'_p τ'_c) ×'
    PLift (LftComp Γ p α β) ×'
    { pc : GenChain D Δ Γ p.reverse τ_p τ'_p //
      Descends₀ pc.measure m ∧ pc.nodes.Subperm ns } ×'
    { cc : GenChain D Δ Γ p τ_c τ'_c //
      Descends cc.measure m ∧ cc.nodes.Sublist ns }

set_option maxHeartbeats 4000000 in
/-- ⚠⚠ **The uniform walk, block arm included.**  Every element must carry the
    view — that is what makes the lift non-automatic — and now a `subst` block
    over a `.mutBorrow` declared type carries it, so a chain **mixing** a block
    element with ordinary ones no longer falls through at the block. -/
noncomputable def GenChain.asMutBorrowBlk? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option (MutBorrowChainBlk D Δ Γ p a b c.measure c.nodes)
  | _, _, .single g =>
      match g.asMutBorrowBlk? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
            w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
            ⟨.single w.2.2.2.2.2.2.2.2.2.1.1,
              w.2.2.2.2.2.2.2.2.2.1.2.1, w.2.2.2.2.2.2.2.2.2.1.2.2⟩,
            ⟨.single w.2.2.2.2.2.2.2.2.2.2.1,
              w.2.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  | _, _, .cons g c =>
      match g.asMutBorrowBlk?, c.asMutBorrowBlk? with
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

/-! ## §5 — ⚠ what this does NOT reach

`Gen.asMutBorrowF?` (`Step/Loans.lean:1315`) — the shipped `flip` wrapper —
peels a `flip` and calls `g₀.asMutBorrow?`, the **narrow** view, which declines
`subst`.  So §A's actual shape, `Gen.flip (Gen.subst … at mutBorrow …)`, is
still `none`: the block arm and the flip wrapper do not yet compose. -/

/-- ⚠⚠ **The gap, machine-checked.**  A block under a `flip` is still declined —
    by the shipped wrapper, and therefore by this view, which delegates to it. -/
theorem Gen.asMutBorrowBlk?_flip_block_still_none {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} (T_d : TypeDecl) (β₀ : Option Lifetime)
    (σp σc : Value) (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    (Gen.flip (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow β₀ σp σc) αs αs' τs τs'
      hv hwf har hα hτsh hok ps)).asMutBorrowBlk? = none := rfl

end BorrowCheck.BC

namespace BorrowCheck.BC

/-! ## §6 — ⚠⚠ DOES THE UNIFORM WALK LIFT?

The question is not whether the *walk* composes — it is whether every element
of a mixed chain carries the view.  §6.1 says the walk composes; §6.2 says
exactly which element shape still refuses. -/

/-- ✅ **The walk composes.**  A `cons` is accepted whenever **both** its head
    element and its tail chain are — so a chain mixing a `subst`-block
    `mutBorrow` element with ordinary ones walks, provided every element is
    individually accepted. -/
theorem GenChain.asMutBorrowBlk?_cons_isSome {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (c : GenChain D Δ Γ p m b)
    (hg : g.asMutBorrowBlk?.isSome = true)
    (hc : c.asMutBorrowBlk?.isSome = true) :
    (GenChain.cons g c).asMutBorrowBlk?.isSome = true := by
  rw [Option.isSome_iff_exists] at hg hc
  obtain ⟨w, hw⟩ := hg
  obtain ⟨v, hv⟩ := hc
  simp only [GenChain.asMutBorrowBlk?, hw, hv]
  rfl

/-- ✅ …and a one-element chain is accepted exactly when its element is. -/
theorem GenChain.asMutBorrowBlk?_single_isSome {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : g.asMutBorrowBlk?.isSome = true) :
    (GenChain.single g).asMutBorrowBlk?.isSome = true := by
  rw [Option.isSome_iff_exists] at hg
  obtain ⟨w, hw⟩ := hg
  simp only [GenChain.asMutBorrowBlk?, hw]
  rfl

/-- ⚠⚠ **…and the walk is no worse than the shipped one, elementwise.** -/
theorem GenChain.asMutBorrowBlk?_cons_of_B {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (c : GenChain D Δ Γ p m b)
    (hg : g.asMutBorrowB?.isSome = true)
    (hc : c.asMutBorrowBlk?.isSome = true) :
    (GenChain.cons g c).asMutBorrowBlk?.isSome = true :=
  GenChain.asMutBorrowBlk?_cons_isSome g c (Gen.asMutBorrowBlk?_isSome_of_B g hg) hc

end BorrowCheck.BC
