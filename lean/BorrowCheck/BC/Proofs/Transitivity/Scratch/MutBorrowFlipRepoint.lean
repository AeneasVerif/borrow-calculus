/-
  Scratch.MutBorrowFlipRepoint — Route 3, final step.

  §A's residue is `Gen.flip (Gen.subst … at mutBorrow …)`.  Route 2's element
  view `Gen.asMutBorrowBlk?` reads the `subst` block but its `flip` arm
  delegates to the shipped chain `asMutBorrowB? → asMutBorrowF?`, whose flip arm
  calls the NARROW `Gen.asMutBorrow?` — which declines a `subst`.  Hence
  `Gen.asMutBorrowBlk?_flip_block_still_none`.

  ⚠ Route 2 left that arm deliberately `none`: "the flip wrapper is owned by
  another workstream".  This module builds it.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MutBorrowBlkChain
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MutBorrowBMiddleStep

namespace BorrowCheck.BC
namespace MutBorrowFlipRepoint

/-! ## §1 — the repointed flip wrapper

⚠ It peels the `flip` and recurses into `Gen.asMutBorrowBlk?` itself, rather
than delegating to the shipped `asMutBorrowB?` chain.  The six endpoint fields
swap (the flip exchanges `a` and `b`) and both children are `Gen.flip`ped;
`Gen.measure_flip` and `Gen.nodes` carry both obligations across unchanged. -/

noncomputable def Gen.asMutBorrowBlkFlip? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) →
    Option (MutBorrowBlkGC D Δ Γ p a b g.measure g.nodes)
  | .flip g₀ =>
      match g₀.asMutBorrowBlk? with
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
  | g => g.asMutBorrowBlk?

/-! ## §2 — ⚠⚠⚠ THE ADJUDICATOR: fire / decline on the SAME shape

Route 2's blocker theorem **says**: `asMutBorrowBlk?` returns `none` on
`Gen.flip (Gen.subst … (.mutBorrow β₀ σp σc) …)`.  Below is its exact mirror for
the repointed wrapper, on the same element, with every hypothesis a real
`Gen.subst` binder (`SubtypeTGen.lean:137-155`) — so the shape is inhabited,
not vacuous. -/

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

/-- The §A residue element: a `flip` over a `subst` at a `.mutBorrow` declared
    type. -/
noncomputable abbrev gA :=
  Gen.flip (Gen.subst (Δ := Δ) (Γ := Γ) T_d (.mutBorrow β₀ σp σc) αs αs' τs τs'
    hv hwf har hα hτsh hok ps)

/-- ⛔ **DECLINE** — Route 2's blocker, restated on this element.  The shipped
    element view sees nothing. -/
theorem decline :
    (gA T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps).asMutBorrowBlk?
      = none := rfl

/-- ⛔ **DECLINE** — and the shipped `F`-side view too. -/
theorem decline_F :
    Gen.asMutBorrowBlkF?
      (gA T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps) = none := rfl

/-- ✅✅✅ **FIRE** — the repointed wrapper returns `some` on that very element.
    ⚠ This is the mirror of `decline`, by `rfl`, on the same term. -/
theorem fire :
    (Gen.asMutBorrowBlkFlip?
      (gA T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps)).isSome
      = true := rfl

end Adjudicate

/-! ## §3 — no regression -/

/-- ✅ **Off the `flip` arm the wrapper IS `Gen.asMutBorrowBlk?`** — by `rfl`,
    so nothing outside that arm can change. -/
theorem flipRepoint_eq_base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Gen.asMutBorrowBlkFlip? (Gen.base h) = (Gen.base h).asMutBorrowBlk? := rfl

theorem flipRepoint_eq_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (g₀ : Gen D Δ Γ .covariant a b)
    (g₁ : Gen D Δ Γ .covariant b a) :
    Gen.asMutBorrowBlkFlip? (Gen.both g₀ g₁)
      = (Gen.both g₀ g₁).asMutBorrowBlk? := rfl

set_option maxHeartbeats 2000000 in
/-- ✅ **On a `flip`, the wrapper fires whenever the PEELED child is read.**
    This is the strict extension: Route 2's arm throws the peeled child away and
    delegates, this one uses it. -/
theorem flipRepoint_fires_of_child {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {q : Variance} {a b : Value} (g₀ : Gen D Δ Γ q a b)
    (h : g₀.asMutBorrowBlk?.isSome = true) :
    (Gen.asMutBorrowBlkFlip? (Gen.flip g₀)).isSome = true := by
  simp only [Gen.asMutBorrowBlkFlip?]
  cases hc : g₀.asMutBorrowBlk? with
  | none => rw [hc] at h; exact absurd h (by simp)
  | some w => rfl

/-! ## §4 — ⚠⚠ NO REGRESSION: the recursion accepts everything the delegation did

Route 2's shipped `flip` arm is `((Gen.flip g₀).asMutBorrowB?).map MutBorrowBlkGC.ofB`
— it throws the peeled child away and delegates.  Mine recurses into
`g₀.asMutBorrowBlk?`.  ⚠ **So "no regression" is exactly: whatever the
delegation accepted, the recursion accepts.** -/

/-- ✅ On a `flip`, the shipped arm's answer is `some` exactly when the
    delegation's is — it is a `map`. -/
theorem blk_flip_isSome_eq {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {q : Variance} {a b : Value} (g₀ : Gen D Δ Γ q a b) :
    (Gen.flip g₀).asMutBorrowBlk?.isSome = (Gen.flip g₀).asMutBorrowB?.isSome := by
  cases hc : (Gen.flip g₀).asMutBorrowB? <;>
    simp only [Gen.asMutBorrowBlk?, hc, Option.map_none, Option.map_some,
      Option.isSome_none, Option.isSome_some]

/-- ✅✅ **THE NO-REGRESSION THEOREM.**  *Statement*: if the shipped element view
    `Gen.asMutBorrowBlk?` answers `some` on ANY element, so does the repointed
    wrapper.  ⚠ On the `flip` arm this is not definitional — it needs
    `Gen.asMutBorrowBlk?_of_flip_delegation`, whose *statement* is "if
    `(Gen.flip g₀).asMutBorrowB?` is `some` then `g₀.asMutBorrowBlk?` is `some`",
    i.e. it moves the obligation onto the **peeled child**, which is what the
    recursion consumes. -/
theorem asMutBorrowBlkFlip?_isSome_of_Blk {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asMutBorrowBlk?.isSome = true) :
    (Gen.asMutBorrowBlkFlip? g).isSome = true := by
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | both _ _ => exact h
  | flip g₀ =>
      exact flipRepoint_fires_of_child g₀
        (Gen.asMutBorrowBlk?_of_flip_delegation g₀
          ((blk_flip_isSome_eq g₀) ▸ h))

/-! ⚠ The extension is **strict**, and that is carried by `decline` + `fire` of
§2 on the same term — not by a separate theorem.  A `True := trivial` here would
assert nothing. -/

#print axioms blk_flip_isSome_eq
#print axioms asMutBorrowBlkFlip?_isSome_of_Blk
#print axioms decline
#print axioms decline_F
#print axioms fire
#print axioms Gen.asMutBorrowBlkFlip?
#print axioms flipRepoint_fires_of_child
#print axioms flipRepoint_eq_base

end MutBorrowFlipRepoint
end BorrowCheck.BC
