/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.UnfGate5 —
  **laneH2's block-half experiment.**  A scratch module; ⛔ deliberately **NOT
  registered** in `Scratch.lean` while it is being written.

  `Scratch/UnfGate3.lean` and `Scratch/UnfGate4.lean` prove `Hunf` — all four of
  `composeField`'s gates — at `covariant` and at `contravariant`, on chains whose
  state chain satisfies `GenChain.AllUses GenKinds.allBase`.  Two restrictions
  remain: the polarity (`invariant`) and that block restriction.

  This module attacks the **block** restriction, at the point `UnfGate4`'s §5
  named as the cheapest test: gate 3's **third** disjunct,
  `AllDeclNonRaising ∧ HasConsBlock`, evaluated on the blocks the ADT field
  descent actually manufactures.

  ⛔ **No dead-loan reasoning is used here**, and nothing in this file mentions
  `SubtypeT.mutLoanDeadLeft` or `SubtypeT.shrLoanDeadLeft`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.UnfGate4
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HeaderReach

namespace BorrowCheck.BC
namespace UnfGate5

/-! ## §1 — ⭐⭐ ON A BLOCK, THE THIRD DISJUNCT'S TWO CONJUNCTS ARE THE SAME TEST

`wallChain_escapes_fail` (`Scratch/WallDispatch.lean`) records the `base` half of
this: `Gen.DeclNonRaising` on a `base` is the *same* test as `Gen.IsBaseUnfold`,
so gate 3's third disjunct is "dead twice over" on an all-`base` chain.

⭐ The **block** half is the mirror, and it has the opposite sign.  Read at
source (`SubtypeTCompose.lean`):

```lean
def Gen.IsConsBlock    | .subst _ σ … => σ.IsCons | _ => False
def Gen.DeclNonRaising | .base h => (h.adtFields?).isSome = true
                       | .subst _ σ … => σ.IsCons | _ => False
```
⇒ on **every non-`base` element** the two predicates are literally the same
proposition. -/

/-- ⭐ **On a non-`base` element, `DeclNonRaising` *is* `IsConsBlock`.** -/
theorem declNonRaising_iff_isConsBlock_of_not_base {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnb : ¬ g.IsBase) : g.DeclNonRaising ↔ g.IsConsBlock := by
  cases g
  case base h => exact absurd trivial hnb
  all_goals exact Iff.rfl

/-- ⇒ **a block that is not a cons block kills both conjuncts at once.** -/
theorem not_declNonRaising_of_not_isConsBlock {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnb : ¬ g.IsBase) (hc : ¬ g.IsConsBlock) : ¬ g.DeclNonRaising :=
  fun h => hc ((declNonRaising_iff_isConsBlock_of_not_base g hnb).mp h)

/-! ## §2 — ⭐ THE PROBE, ON THE BLOCK THE FIELD DESCENT REALLY BUILDS

`Gen.fieldBlock` (`Step/Adt.lean`) returns
`⟨.subst T_d ((T_d.ctor n).fields[k]) …, _⟩` — a `Gen.subst` whose declared type
`σ` is **the declared field type**.  So `Gen.IsConsBlock` on it is
`((T_d.ctor n).fields[k]).IsCons`: ⭐ a property of the **declaration**, not of
the chain, not of the derivation, and not of any measure.

`FieldCE.blk₀` is exactly such a block, built by `Gen.fieldBlock` at
`T = "T"`, `ctor = 0`, `k = 0`, whose declared field type is `box (var "X")`. -/

/-- ⛔ **The block the ADT field descent builds is NOT a cons block** — its
    declared field type is `box (var "X")`. -/
theorem blk₀_not_isConsBlock : ¬ Gen.IsConsBlock FieldCE.blk₀.1 := by
  show ¬ (Value.box (Value.var "X")).IsCons
  intro h
  exact absurd h (by simp [Value.IsCons])

/-- ⛔ …and therefore **not `DeclNonRaising` either** — the same test. -/
theorem blk₀_not_declNonRaising : ¬ Gen.DeclNonRaising FieldCE.blk₀.1 := by
  show ¬ (Value.box (Value.var "X")).IsCons
  intro h
  exact absurd h (by simp [Value.IsCons])

/-! ### …and it survives the endpoint cast the descent applies -/

theorem castParts_declNonRaising_iff {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) :
    (Gen.castParts hx hy g).1.DeclNonRaising ↔ g.DeclNonRaising := by
  subst hx; subst hy; exact Iff.rfl

theorem castParts_isConsBlock_iff {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) :
    (Gen.castParts hx hy g).1.IsConsBlock ↔ g.IsConsBlock := by
  subst hx; subst hy; exact Iff.rfl

theorem blk₀'_not_declNonRaising (s t : Nat) :
    ¬ Gen.DeclNonRaising (FieldCE.blk₀' s t).1 := by
  show ¬ (Value.box (Value.var "X")).IsCons
  intro h
  exact absurd h (by simp [Value.IsCons])

theorem blk'_not_declNonRaising (s t : Nat) :
    ¬ Gen.DeclNonRaising (FieldCE.blk' s t) := by
  show ¬ Gen.DeclNonRaising
    (Gen.castParts FieldCE.substDecl_A FieldCE.substDecl_L (FieldCE.blk₀' s t).1).1
  rw [castParts_declNonRaising_iff]
  exact blk₀'_not_declNonRaising s t

/-- ⛔⛔ **GATE 3'S THIRD DISJUNCT FAILS ON THE CHAIN THE FIELD DESCENT ACTUALLY
    HANDS BACK.**  `FieldCE.child'` is the child chain of the *stamped* entry
    chain `FieldCE.c'` — the one `UnfGate3.c'_gate3` shows gate 3 passes on — and
    its head element is the block `Gen.fieldBlock` built.  `AllDeclNonRaising` is
    elementwise, so one non-cons block kills it. -/
theorem child'_not_allDeclNonRaising :
    ¬ GenChain.AllDeclNonRaising FieldCE.child' := by
  intro h
  exact blk'_not_declNonRaising 0 1 h.1

/-! ## §3 — ⭐⭐ THE `invariant` POLARITY: I TESTED MY OWN SUSPICION AND IT IS WRONG

⚰ **RETRACTION.**  This lane's report §49 named `invariant` as *"the likeliest of
the three"* for `Hunf` to be **false**, on this reasoning:

> *"`SubtypeVT.mkAdtFields` is `none` in **both** polarity branches at once there
> (`consAdtCov_none_inv`, `adtStructContra_none_inv`) — so **both** `(cons, adt)`
> and `(adt, cons)` are dangerous simultaneously, whereas each other polarity has
> exactly one dangerous pair and a struct argument that kills it."*

⛔ **Both halves of that are true and the conclusion drawn from them is wrong.**
The reasoning counted the dangerous *pairs* and forgot to count the *derivations*.

⭐ An `invariant` element is `SubtypeVT.invariant h₀ h₁` — it carries the
derivation in **BOTH directions**: `h₀ : a ≤ b` **and** `h₁ : b ≤ a`.  Whichever
of the two mixed shapes occurs, **one of those two halves is an `adt ≤ cons`** —
and `adt ≤ cons` is `Subtype-Adt-Struct`, single-constructor only.

⇒ ⭐⭐ **At `invariant`, having twice as many dangerous pairs is not twice the
problem — it is the reason there is no problem.  The extra derivation the
polarity demands is exactly the one that forces the struct.**

⭐ And the crux is **already in the tree**: `HeaderReach.adt_not_below_multi_cons`
(this lane's own predecessor) says precisely that no `adt` sits below a
multi-constructor `cons`.  ⭐ **Sixth "already in the tree", found prospectively
by grepping the NAME before declaring it, per §45.** -/

/-- ⭐⭐ **At `invariant`, BOTH of `SubtypeVT.mkAdtFields`'s `none` branches force
    a struct** — so neither can arise at a multi-constructor declaration.  The
    invariant element supplies the `adt ≤ cons` derivation itself. -/
theorem struct_of_invariant_mixed {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {τs υs : List Value} {U : String} {βs : List (Option Lifetime)}
    {σs : List Value} (h : SubtypeVT D Δ Γ Variance.invariant a b)
    (hmix : (a = Value.cons T n αs τs υs ∧ b = Value.adt U βs σs) ∨
            (b = Value.cons T n αs τs υs ∧ a = Value.adt U βs σs)) :
    (D.lookup T).constructors.length = 1 := by
  by_contra hm
  cases h
  case invariant h₀ h₁ =>
      rcases hmix with ⟨hac, hba⟩ | ⟨hbc, haa⟩
      · exact HeaderReach.adt_not_below_multi_cons (hac ▸ h₁) hm hba
      · exact HeaderReach.adt_not_below_multi_cons (hbc ▸ h₀) hm haa

/-- The `mkAdtFields`-facing corollary: at `invariant` the endpoints are either
    **both** constructor values, **both** folded, or the declaration is a struct.
    ⭐ Those are exactly the three cases in which `SubtypeVT.mkAdtFields` fires —
    its only `none` branches are the two *mixed* ones at a non-struct. -/
theorem invariant_not_mixed {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} {T : String} {ctor : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' left right : List Value}
    (h : SubtypeVT D Δ Γ Variance.invariant a b)
    (ha : a.HasAdtFields D T αs τs ctor left)
    (hb : b.HasAdtFields D T αs' τs' ctor right) :
    (a = Value.cons T ctor αs τs left ∧ b = Value.cons T ctor αs' τs' right) ∨
      (a = Value.adt T αs τs ∧ b = Value.adt T αs' τs') ∨
      (D.lookup T).constructors.length = 1 := by
  rcases ha with ⟨hea, -⟩ | ⟨υsa, hea, hfa⟩
  · rcases hb with ⟨heb, -⟩ | ⟨υsb, heb, hfb⟩
    · exact Or.inr (Or.inl ⟨hea, heb⟩)
    · refine Or.inr (Or.inr (struct_of_invariant_mixed (T := T) (n := ctor)
        (αs := αs') (τs := τs') (υs := υsb) (U := T) (βs := αs) (σs := τs)
        h (Or.inr ⟨heb, hea⟩)))
  · rcases hb with ⟨heb, -⟩ | ⟨υsb, heb, hfb⟩
    · refine Or.inr (Or.inr (struct_of_invariant_mixed (T := T) (n := ctor)
        (αs := αs) (τs := τs) (υs := υsa) (U := T) (βs := αs') (σs := τs')
        h (Or.inl ⟨hea, heb⟩)))
    · exact Or.inl ⟨by rw [hfa]; exact hea, by rw [hfb]; exact heb⟩

/-! ## §4 — ⭐⭐ THE MISSING INVARIANT COMPANION

`Step/Fields.lean` has `SubtypeVT.consumesUnfold_covariant` and
`…_contravariant` but **no invariant companion**, and its absence is the reason
`UnfGate3.gate3_of_allBase` carries `hp : p ≠ Variance.invariant`.  It is the
last structural gap between `Hunf`-at-two-polarities and `Hunf`-at-all-three.

⭐ The split is `h₀`'s, with `l₂` widened to `l₂ ++ h₁.nodes`: an invariant
element's nodes are `h₀.nodes ++ h₁.nodes` (`SubtypeVT.nodes_invariant`), its
field children are `.invariant (w.fs k) (cast (v.fs k))`, and the `h₁` half of a
child is a `Sublist` of `h₁.nodes` (`SubtypeT.adtFields?_nodes_subset`).  The two
halves glue with `append_subperm_append`. -/

theorem consumesUnfold_invariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b a)
    (hc : h₀.ConsumesUnfold) :
    (SubtypeVT.invariant h₀ h₁).ConsumesUnfold := by
  intro w hw
  simp only [SubtypeVT.adtFields?] at hw
  cases hh0 : h₀.adtFields? with
  | none => rw [hh0] at hw; simp at hw
  | some v₀ =>
      cases hh1 : h₁.adtFields? with
      | none => rw [hh0, hh1] at hw; simp at hw
      | some v₁ =>
          simp only [hh0, hh1] at hw
          by_cases hcc : v₁.ctor = v₀.ctor
          · rw [dif_pos hcc] at hw
            rw [Option.mem_def] at hw
            injection hw with hw'
            subst hw'
            obtain ⟨l₁, x, l₂, hsplit, hsub⟩ := hc v₀ (Option.mem_def.mpr hh0)
            refine ⟨l₁, x, l₂ ++ h₁.nodes, ?_, ?_⟩
            · rw [SubtypeVT.nodes_invariant, hsplit]
              simp
            · intro k hk hk'
              show (SubtypeVT.invariant (v₀.fs k hk hk')
                (SubtypeT.castEnds _ _ (v₁.fs k _ _)).1).nodes.Subperm _
              rw [SubtypeVT.nodes_invariant, SubtypeT.castEnds_nodes,
                ← List.append_assoc]
              exact append_subperm_append (hsub k hk hk')
                (SubtypeT.adtFields?_nodes_subset h₁ v₁
                  (Option.mem_def.mpr hh1) k _ _).subperm
          · rw [dif_neg hcc] at hw
            simp at hw

/-- ⭐ **The element-level gate-3 fact at `invariant`, with no polarity
    restriction left.**  `UnfGate3.consumesUnfold_of_adt_endpointV` carries
    `hp : p ≠ Variance.invariant` **only** because the companion above did not
    exist; this is the missing third case. -/
theorem consumesUnfold_of_adt_endpoint_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (h : SubtypeVT D Δ Γ Variance.invariant a b)
    (hs : (h.adtFields?).isSome = true)
    (hadt : (∃ T βs σs, a = Value.adt T βs σs) ∨
            (∃ T βs σs, b = Value.adt T βs σs)) :
    h.ConsumesUnfold := by
  cases h
  case invariant h₀ h₁ =>
      refine consumesUnfold_invariant h₀ h₁
        (UnfGate3.consumesUnfold_of_adt_endpoint h₀ ?_ hadt)
      cases hh0 : h₀.adtFields? with
      | none =>
          simp only [SubtypeVT.adtFields?, hh0] at hs
          exact absurd hs (by simp)
      | some _ => simp

/-- …and its `Gen`-element form, the drop-in replacement for
    `UnfGate3.base_consumesUnfold_of_adt_endpoint` at `invariant`. -/
theorem base_consumesUnfold_of_adt_endpoint_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (hD : D.WellFormed) (ctor : Nat)
    (h : SubtypeVT D Δ Γ Variance.invariant a b)
    (hs : (h.adtFields?).isSome = true)
    (hadt : (∃ T βs σs, a = Value.adt T βs σs) ∨
            (∃ T βs σs, b = Value.adt T βs σs)) :
    (Gen.base h).ConsumesUnfold hD ctor :=
  Gen.consumesUnfold_base hD ctor h hs (consumesUnfold_of_adt_endpoint_inv h hs hadt)

/-! ## Axiom audit — ⭐ CONSOLIDATED FOR ALL THREE MODULES

⭐ **This is the WORKING module, so it is the one that can always be forced to
a real rebuild.**  It therefore carries the audit for the two **frozen**
modules as well: `#print axioms` reaches across an import, so a content change
here re-emits every report for `UnfGate3` and `UnfGate4` **without unfreezing
either of them**.  Each frozen module is thus audited twice — its own block on
replay, and this consolidated block on a forced rebuild — and ⭐ **the second is
the one that cannot be a silent replay.**

⛔⛔ **How the check must be written** (seven artefacts were found in this
method in one day; three were in the remediation itself):

1. Match the **whole `[…]` block across newlines** — Lake wraps long axiom
   lists, and a continuation line reads ` sorryAx,` with **no name on it**.
2. ⛔ **Scope by FILE PATH, never by declaration name.**  "Scope the grep to
   your own declarations" is the instruction that *creates* the blindness.
3. Capture names with `\S+` / a negated class — a truncating class fails in the
   **false-PASS** direction when both sides truncate identically.
4. **Generate both sides**; a hand-maintained list is the one that lies.
5. Report **three** columns — declared / in-block / **emitted**; only the third
   distinguishes *clean* from *measured nothing*.
6. ⭐ **Validate against a control that WRAPS.**
   `DeclineSpec.declineInhabitedWeak_of_declineInhabited` wraps;
   `DeclineSpec.ComposeRec.ofFuel` does **not**, so it passes on a broken
   checker and proves nothing.

⭐ The validated checker is `reports/axiom_audit.py`. -/

#print axioms base_consumesUnfold_of_adt_endpoint_inv
#print axioms blk'_not_declNonRaising
#print axioms blk₀'_not_declNonRaising
#print axioms blk₀_not_declNonRaising
#print axioms blk₀_not_isConsBlock
#print axioms castParts_declNonRaising_iff
#print axioms castParts_isConsBlock_iff
#print axioms child'_not_allDeclNonRaising
#print axioms consumesUnfold_invariant
#print axioms consumesUnfold_of_adt_endpoint_inv
#print axioms declNonRaising_iff_isConsBlock_of_not_base
#print axioms invariant_not_mixed
#print axioms not_declNonRaising_of_not_isConsBlock
#print axioms struct_of_invariant_mixed

/-! ### Consolidated audit of the frozen `UnfGate3` -/

#print axioms UnfGate3.CtorOk
#print axioms UnfGate3.adtFieldsV_ctor_left
#print axioms UnfGate3.adtFieldsV_ctor_right
#print axioms UnfGate3.allFieldable_of_allBase_covariant
#print axioms UnfGate3.base_consumesUnfold_of_adt_endpoint
#print axioms UnfGate3.base_endpoints_adt_of_adtFields?_none
#print axioms UnfGate3.base_fieldable_of_adtFields
#print axioms UnfGate3.base_step_covariant
#print axioms UnfGate3.base_unfold_or_endpoints_adt
#print axioms UnfGate3.c'_asAdtField?_isSome
#print axioms UnfGate3.c'_asAdtHeader?_isSome
#print axioms UnfGate3.c'_flipFree
#print axioms UnfGate3.c'_fresh
#print axioms UnfGate3.c'_gate3
#print axioms UnfGate3.c'_head_fieldable
#print axioms UnfGate3.c'_noRefl
#print axioms UnfGate3.c'_normal
#print axioms UnfGate3.c'_tail_consumesUnfold
#print axioms UnfGate3.c'_tail_fieldable
#print axioms UnfGate3.c_not_fresh
#print axioms UnfGate3.cons_head_fieldable
#print axioms UnfGate3.cons_head_headered
#print axioms UnfGate3.cons_tail_fieldable
#print axioms UnfGate3.cons_tail_headered
#print axioms UnfGate3.consumesUnfold_of_adt_endpoint
#print axioms UnfGate3.consumesUnfold_of_adt_endpointV
#print axioms UnfGate3.consumesUnfold_of_allBaseUnfold_adt
#print axioms UnfGate3.ctorOk_adt
#print axioms UnfGate3.ctorOk_cons
#print axioms UnfGate3.ctorOk_of_hasAdtArgs
#print axioms UnfGate3.exists_base_of_isBase
#print axioms UnfGate3.fieldCtor_a_b
#print axioms UnfGate3.gate2_of_allBase_covariant
#print axioms UnfGate3.gate2_of_hunf_hypotheses
#print axioms UnfGate3.gate3_guard_of_allBase
#print axioms UnfGate3.gate3_of_allBase
#print axioms UnfGate3.gates23_of_hunf_hypotheses
#print axioms UnfGate3.gen_step_covariant
#print axioms UnfGate3.single_fieldable
#print axioms UnfGate3.single_headered

/-! ### Consolidated audit of the frozen `UnfGate4` -/

#print axioms UnfGate4.adtStructContra_none_cov
#print axioms UnfGate4.adtStructContra_none_inv
#print axioms UnfGate4.allBase_of_allUses_allBase
#print axioms UnfGate4.allFieldable_of_allBase_contravariant
#print axioms UnfGate4.base_step_contravariant
#print axioms UnfGate4.base_step_folded
#print axioms UnfGate4.base_step_unfolded_contra
#print axioms UnfGate4.composeField_isSome_of_allBase_contravariant
#print axioms UnfGate4.composeField_isSome_of_allBase_covariant
#print axioms UnfGate4.composeField_isSome_of_entry_allBase
#print axioms UnfGate4.composeField_isSome_of_entry_allBase_contra
#print axioms UnfGate4.consAdtCov_none_inv
#print axioms UnfGate4.ctorOk_right_contra
#print axioms UnfGate4.gate2_of_hunf_hypotheses_contra
#print axioms UnfGate4.gate4_hok
#print axioms UnfGate4.gate4_hok_contra
#print axioms UnfGate4.gen_step_contravariant
#print axioms UnfGate4.gen_step_folded
#print axioms UnfGate4.gen_step_unfolded_contra
#print axioms UnfGate4.isBase_of_uses_allBase
#print axioms UnfGate4.mkAdtFields_isSome_contravariant
#print axioms UnfGate4.mkAdtFields_isSome_covariant
#print axioms UnfGate4.normal_not_allBase
#print axioms UnfGate4.struct_of_cons_to_adt_contra
#print axioms UnfGate4.struct_of_folded_left
#print axioms UnfGate4.struct_or_cons_contra

end UnfGate5
end BorrowCheck.BC
