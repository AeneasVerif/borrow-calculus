/-
  Scratch.ConsumerReroute — Route 3 probe.

  Q: can `composeMutBorrow` be restructured so it no longer needs the promise
  child's full `Descends` — the obligation blocked at the reversed polarity?

  §1 answers item 1: the precise difference between the two orderings.
  §2 tests the consequence.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace ConsumerReroute

/-! ## §1 — the two orderings, side by side

`Descends m m' = m.1 ≤ m'.1 ∧ m.2.1 ≤ m'.2.1 ∧ m.2.2 ≤ m'.2.2 ∧
                 (m.2.1 < m'.2.1 ∨ m.2.2 < m'.2.2)`   (`SubtypeTMeasure.lean:1101`)

⚠ **`m.1 ≤ m'.1` is the `npromoAt` clause — the one blocked at `p.reverse`.**

* `composeMutBorrow` orders on **`MLt`**, a **3-tuple** `(comp₁, decl, mass)`,
  every component a property **of the chain**.
* `forgetMutBorrow` orders on **`FLt`**, a **4-tuple** `(k, fs, decl, mass)`
  whose second component `fs` is the **carried `ForgettableT` derivation's
  size** — a quantity that lives *outside* the chain and strictly drops at every
  `F` step. -/

/-- **The `F`-side ordering, restated.**  `MLt.forget_step_card`
    (`ForgetBack.lean:139`) takes `_hd : Descends m m'` and `_hn : MLe m' m''`
    **underscore-prefixed — unused** — and `MLt.forget_step_card_nodes`
    (`:150`) is the same statement with them deleted.  All the work is done by
    `hk : k ≤ k'` and `hfs : fs < gs`. -/
theorem forgetSide_needs_no_descends {k k' fs gs d d' m m' : Nat}
    (hk : k ≤ k') (hfs : fs < gs) : FLt (k, fs, d, m) (k', gs, d', m') :=
  MLt.forget_step_card_nodes hk hfs

/-! ### §1.1 ⚠⚠ …and the GC-side ordering does not read the blocked clause either

`MLt.of_card_le_of_descends_normalised` (`SubtypeTCompose.lean:111`) has

```
(hc1 : c₁ ≤ n₁) (hd : Descends (x, dd, dm) (y, nd, nm))
    (hn : MLe (y, nd, nm) (z, gd, gm)) : MLt (c₁, dd, dm) (n₁, gd, gm)
```

⚠ **`x`, `y` and `z` occur nowhere in the conclusion.**  The `comp₁` side of the
conclusion is supplied by `hc1`, which the caller obtains from the **nodes**
bound (`DerivSkel.card_le_card_of_subset` ∘ `comp₁_le_of_nodes_subperm`), not
from `Descends`. -/

/-- **`Descends` minus its `npromoAt` clause.**  ⚠ This is a *payload* predicate
    for a view, **not** a change to `Descends`, `MLt` or `npromoAt` — those are
    Route 2's and are untouched. -/
def DescendsNP (m m' : Nat × Nat × Nat) : Prop :=
  m.2.1 ≤ m'.2.1 ∧ m.2.2 ≤ m'.2.2 ∧ (m.2.1 < m'.2.1 ∨ m.2.2 < m'.2.2)

theorem Descends.toNP {m m' : Nat × Nat × Nat} (h : Descends m m') :
    DescendsNP m m' := ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- ✅✅ **THE FINDING.**  The consumer's ordering lemma goes through with the
    blocked clause **deleted**.  Same hypotheses otherwise, same conclusion. -/
theorem MLt.of_card_le_of_descendsNP_normalised
    {c₁ n₁ x dd dm y nd nm z gd gm : Nat} (hc1 : c₁ ≤ n₁)
    (hd : DescendsNP (x, dd, dm) (y, nd, nm))
    (hn : MLe (y, nd, nm) (z, gd, gm)) :
    MLt (c₁, dd, dm) (n₁, gd, gm) := by
  simp only [DescendsNP] at hd
  simp only [MLe] at hn
  simp only [MLt]
  omega

/-- ✅ …and it really is weaker: the original follows from it. -/
theorem original_factors_through
    {c₁ n₁ x dd dm y nd nm z gd gm : Nat} (hc1 : c₁ ≤ n₁)
    (hd : Descends (x, dd, dm) (y, nd, nm))
    (hn : MLe (y, nd, nm) (z, gd, gm)) :
    MLt (c₁, dd, dm) (n₁, gd, gm) :=
  MLt.of_card_le_of_descendsNP_normalised hc1 (Descends.toNP hd) hn

/-- ⚠ **A control, with its premise shown satisfiable** — `DescendsNP` is not
    vacuously true, so §1.1 is not proving something trivial.  Here `npromoAt`
    RISES (`5 > 0`), which `Descends` would forbid, yet the ordering still
    holds. -/
theorem descendsNP_satisfiable_where_descends_fails :
    DescendsNP (5, 0, 0) (0, 1, 0) ∧ ¬ Descends (5, 0, 0) (0, 1, 0) := by
  refine ⟨⟨?_, ?_, Or.inl ?_⟩, ?_⟩
  · show (0:Nat) ≤ 1; omega
  · show (0:Nat) ≤ 0; omega
  · show (0:Nat) < 1; omega
  · intro h
    have : (5:Nat) ≤ 0 := h.1
    omega

/-! ## §2 — can the PROMISE child be built with the weaker payload?

⚠ The blocked obligation is `Descends`'s **first** clause at `p.reverse`.
`DescendsNP` drops exactly that clause, so the promise child needs only a `decl`
bound, a `mass` bound, and a strict drop in one of them.

Both are available for a `subst` block over a `.mutBorrow` declared type:

* `Gen.declSize (.subst _ σ …) = sizeOf σ` (`SubtypeTMeasure.lean:768`), and
  `sizeOf σ_p < sizeOf (.mutBorrow β₀ σ_p σ_c)` — ✅ **strict drop**;
* `Value.declOccW T_d w (.mutBorrow _ σ_p σ_c) = declOccW σ_p + declOccW σ_c`
  (`SubtypeTMeasure.lean:943`), and the child carries the **same** premise family
  `ps`, so the weight function is identical — ✅ **mass cannot rise**.

⚠ **Built, not inferred.** -/

/-- ✅✅ **The promise child of a `subst`-over-`mutBorrow`, with `DescendsNP` at
    the REVERSED polarity.**  This is the element the shipped `Gen.asMutBorrow?`
    declines (`| subst … => exact none`) and which no element view reads. -/
noncomputable def Gen.mutBorrowPromiseNP {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ_p : Value) ×' (β : Option Lifetime) ×'
      (τ'_p : Value) ×'
      { g' : Gen D Δ Γ p.reverse τ_p τ'_p //
        DescendsNP g'.measure g.measure ∧ g'.nodes.Sublist g.nodes }) := by
  cases g with
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | mutBorrow β₀ σp σc =>
          refine some ⟨β₀.bind (T_d.lftArg αs), σp.substDecl T_d αs τs,
            β₀.bind (T_d.lftArg αs'), σp.substDecl T_d αs' τs',
            .subst T_d σp αs αs' τs τs' hv.mutBorrow_inv_promise
              (Value.WellFormed.mutBorrow_iff.mp hwf).2.1 har.1 hα hτsh hok ps,
            ⟨?_, ?_, Or.inl ?_⟩, ?_⟩
          · simp only [Gen.measure, Gen.declSize, Value.mutBorrow.sizeOf_spec]
            omega
          · simp only [Gen.measure, Gen.mass, Value.declOccW]
            omega
          · simp only [Gen.measure, Gen.declSize, Value.mutBorrow.sizeOf_spec]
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
  | base _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- ⚠ **The control this needs**: the arm must FIRE on the blocked shape, not
    merely exist.  Every premise is a real binder of `Gen.subst`
    (`SubtypeTGen.lean:137-155`), so the hypothesis is satisfiable by anything
    that constructs such an element — the shape is not vacuous. -/
theorem mutBorrowPromiseNP_fires {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
    (Gen.mutBorrowPromiseNP (Δ := Δ) (Γ := Γ)
      (Gen.subst T_d (.mutBorrow β₀ σp σc) αs αs' τs τs'
        hv hwf har hα hτsh hok ps)).isSome = true := rfl

/-- ⚠⚠ …and the **shipped** element view declines that very element — so this is
    the family with no reader, not a shape already covered. -/
theorem shipped_asMutBorrow_declines_it {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (T_d : TypeDecl) (σ : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv : WfVariance D false p T_d σ)
    (hwf : σ.WellFormed D T_d.boundTyVarCtx) (har : σ.ArityOk D)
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
    Gen.asMutBorrow? (Gen.subst T_d σ αs αs' τs τs'
      hv hwf har hα hτsh hok ps) = none := rfl

/-! ## §3 — the chain step, and termination

`GenChain.asMutBorrow?`'s `cons` case composes the two children's `Descends`
with `Descends.add`.  The weaker payload composes the same way. -/

/-- ✅ `DescendsNP` is closed under the chain's `cons` composition. -/
theorem DescendsNP.add {m₁ m₁' m₂ m₂' : Nat × Nat × Nat}
    (h₁ : DescendsNP m₁ m₁') (h₂ : DescendsNP m₂ m₂') :
    DescendsNP (m₁.1 + m₂.1, m₁.2.1 + m₂.2.1, m₁.2.2 + m₂.2.2)
      (m₁'.1 + m₂'.1, m₁'.2.1 + m₂'.2.1, m₁'.2.2 + m₂'.2.2) := by
  simp only [DescendsNP] at h₁ h₂ ⊢
  omega

/-- ✅ **Termination is untouched.**  `composeFuel`'s `decreasing_by` is
    `fuelLt hlt h₁ h₂ h₃` in every arm (`SubtypeTCompose.lean`), and `fuelLt`
    (`:85`) consumes only an `MLt` plus the three fuel bounds.  A re-routed arm
    supplies **the same `MLt`** by a different lemma, so the well-founded
    relation, the measure and every `decreasing_by` goal are unchanged. -/
theorem termination_unchanged {d₁ d₂ d₃ c₁ c₂ c₃ n₁ n₂ n₃ : Nat}
    (hc1 : d₁ ≤ c₁) (hd : DescendsNP (0, d₂, d₃) (0, c₂, c₃))
    (hn : MLe (0, c₂, c₃) (0, c₂, c₃))
    (h₁ : c₁ ≤ n₁) (h₂ : c₂ ≤ n₂) (h₃ : c₃ ≤ n₃) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (d₁, d₂, d₃) (n₁, n₂, n₃) :=
  fuelLt (MLt.of_card_le_of_descendsNP_normalised hc1 hd hn) h₁ h₂ h₃

/-! ## §4 — ⚠⚠⚠ THE FLIP WRAPPER, AND THE SWAP VERDICT

The §A residue is `Gen.flip (Gen.subst … at mutBorrow …)`.  §2 built the `subst`
arm; this section peels the `flip`.

**The swap.**  `Gen.flip : Gen D Δ Γ p a b → Gen D Δ Γ p.reverse b a`
(`SubtypeTGen.lean:184`).  So for `flip g` at polarity `q = p.reverse`, the
promise child sits at `q.reverse = p` and the current child at `q = p.reverse`
— ⚠ **the two children's polarities really do exchange.**

⚠⚠ **But the measure does not see it.**  Checked, not inferred: -/

theorem flip_npromoAt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (g : Gen D Δ Γ p a b) : (Gen.flip g).npromoAt = g.npromoAt :=
  rfl

theorem flip_declSize {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (g : Gen D Δ Γ p a b) : (Gen.flip g).declSize = g.declSize :=
  rfl

theorem flip_mass {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (g : Gen D Δ Γ p a b) : (Gen.flip g).mass = g.mass := rfl

theorem flip_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (g : Gen D Δ Γ p a b) : (Gen.flip g).nodes = g.nodes := rfl

/-- ✅✅ **`Gen.flip` is measure-transparent, all three components at once.**
    ⚠ Note `npromoAt` does **not** re-evaluate at the reversed polarity
    (`SubtypeTMeasure.lean:733`): it reuses the child's value verbatim. -/
theorem flip_measure {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (g : Gen D Δ Γ p a b) : (Gen.flip g).measure = g.measure := rfl

/-- ✅✅✅ **THE SWAP VERDICT.**  A payload transported across a `flip` on both
    sides is **literally the same proposition**.  So whichever child was blocked
    before the peel is blocked after it, and whichever was fine stays fine —
    the exchange of polarities moves no measure obligation. -/
theorem descendsNP_survives_flip {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {a b a' b' : Value} (g' : Gen D Δ Γ q a' b')
    (g : Gen D Δ Γ p a b) :
    DescendsNP (Gen.flip g').measure (Gen.flip g).measure
      ↔ DescendsNP g'.measure g.measure := Iff.rfl

/-! ### §4.1 The wrapper -/

/-- ✅ **One `flip` peeled.**  The promise child of `flip g` is the `flip` of the
    promise child of `g`, and by `flip_measure` it carries the very same
    `DescendsNP`. -/
noncomputable def Gen.mutBorrowPromiseNPF {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ_p : Value) ×' (β : Option Lifetime) ×'
      (τ'_p : Value) ×'
      { g' : Gen D Δ Γ p.reverse τ_p τ'_p //
        DescendsNP g'.measure g.measure ∧ g'.nodes.Sublist g.nodes })
  | .flip g₀ =>
      match Gen.mutBorrowPromiseNP g₀ with
      | none => none
      | some w =>
          some ⟨w.2.2.1, w.2.2.2.1, w.1, w.2.1,
            (Gen.flip w.2.2.2.2.1), w.2.2.2.2.2.1, w.2.2.2.2.2.2⟩
  | g => Gen.mutBorrowPromiseNP g

/-- ⚠ **The control: the wrapper FIRES on the §A shape** — a `flip` over a
    `subst` at a `mutBorrow` declared type, the family no shipped element view
    reads. -/
theorem mutBorrowPromiseNPF_fires_on_flip {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} (T_d : TypeDecl) (β₀ : Option Lifetime)
    (σp σc : Value) (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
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
    (Gen.mutBorrowPromiseNPF (Gen.flip (Gen.subst T_d (.mutBorrow β₀ σp σc)
      αs αs' τs τs' hv hwf har hα hτsh hok ps))).isSome = true := rfl

/-- ⚠⚠ …and the shipped `F`-side view declines that same element — `| flip _ =>
    exact none` — so the wrapper closes a real hole, not a covered one. -/
theorem shipped_BlkF_declines_flip {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Gen.asMutBorrowBlkF? (Gen.flip g) = none := rfl

/-! ### §4.2 ⚠ The case where BOTH children would need weakening

`DescendsNP.add` composes two weakened payloads, so an arm needing `DescendsNP`
on **both** children still yields the `MLt` the consumer wants — the ordering
never depended on which child supplied the strictness. -/

theorem both_children_weakened_still_orders
    {c₁ n₁ d₂ d₃ e₂ e₃ n₂ n₃ z gd gm : Nat} (hc1 : c₁ ≤ n₁)
    (h₁ : DescendsNP (0, d₂, d₃) (0, n₂, n₃))
    (h₂ : DescendsNP (0, e₂, e₃) (0, n₂, n₃))
    (hn : MLe (0, n₂, n₃) (z, gd, gm)) :
    MLt (c₁, d₂, d₃) (n₁, gd, gm) ∧ MLt (c₁, e₂, e₃) (n₁, gd, gm) :=
  ⟨MLt.of_card_le_of_descendsNP_normalised hc1 h₁ hn,
   MLt.of_card_le_of_descendsNP_normalised hc1 h₂ hn⟩

#print axioms flip_measure
#print axioms descendsNP_survives_flip
#print axioms Gen.mutBorrowPromiseNPF
#print axioms mutBorrowPromiseNPF_fires_on_flip
#print axioms both_children_weakened_still_orders
#print axioms DescendsNP.add
#print axioms termination_unchanged
#print axioms Gen.mutBorrowPromiseNP
#print axioms MLt.of_card_le_of_descendsNP_normalised
#print axioms descendsNP_satisfiable_where_descends_fails

end ConsumerReroute
end BorrowCheck.BC
