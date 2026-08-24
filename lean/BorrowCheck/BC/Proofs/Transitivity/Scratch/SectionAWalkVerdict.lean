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
  Scratch.SectionAWalkVerdict — item 1, answered by CONSTRUCTION.

  Q: now that `Gen.asMutBorrowF?` has a real `flip` arm (step 1), does the
  shipped uniform walk `GenChain.asMutBorrow?` already see through a §A element
  `Gen.flip (Gen.subst … at .mutBorrow …)`?
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MutBorrowFlipRepoint

namespace BorrowCheck.BC
namespace SectionAWalkVerdict

/-! ## §1 — the correct general fact about `asMutBorrowB?` on a `flip`

⛔ The withdrawn lemma claimed `(Gen.flip g).asMutBorrowB? = none` for an
ARBITRARY `g`.  That is false after step 1.  ✅ The true statement is already
proved in `MutBorrowBMiddleStep`, and it is an **equation, not a constant**: -/

/-- ✅ *Statement*: `(Gen.flip g₀).asMutBorrowB?` is `some` **exactly when**
    `g₀.asMutBorrow?` is.  So the walk's behaviour on a `flip` is decided
    entirely by the **peeled child**, not by the `flip`. -/
theorem flip_isSome_iff_child {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g₀ : Gen D Δ Γ p a b) :
    (Gen.flip g₀).asMutBorrowB?.isSome = g₀.asMutBorrow?.isSome :=
  Gen.asMutBorrowB?_flip_isSome g₀

/-- ⚠⚠ **The withdrawn lemma is refuted, positively.**  Take `g₀` a `base`
    whose derivation IS a structural mutable borrow: then `g₀.asMutBorrow?` is
    `some`, hence so is `(Gen.flip g₀).asMutBorrowB?` — a `flip` the uniform
    walk **does** see through. -/
theorem flip_of_readable_base_isSome {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g₀ : Gen D Δ Γ p a b)
    (h : g₀.asMutBorrow?.isSome = true) :
    (Gen.flip g₀).asMutBorrowB?.isSome = true := by
  rw [flip_isSome_iff_child]; exact h

/-! ## §2 — ⚠⚠⚠ THE VERDICT for the §A shape

The §A element is `flip (subst … at .mutBorrow …)`.  By §1 the walk's answer is
the peeled child's, and the peeled child is a **`subst` block** — which
`Gen.asMutBorrow?` declines by `| subst … => none`.  **That is §70.3's block
obstruction, and it is the ONLY reason.** -/

section Verdict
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

/-- The peeled child of the §A element. -/
noncomputable abbrev child :=
  Gen.subst (Δ := Δ) (Γ := Γ) T_d (.mutBorrow β₀ σp σc) αs αs' τs τs'
    hv hwf har hα hτsh hok ps

/-- ⛔ **The narrow reason, isolated**: `Gen.asMutBorrow?` declines the peeled
    child because it is a `subst` **block**, not because of any `flip`. -/
theorem child_declined :
    (child T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps).asMutBorrow?
      = none := rfl

/-- ⛔⛔ **THE VERDICT: the shipped uniform walk still does NOT see a §A
    element** — but by §1 this is *exactly* `child_declined` transported, i.e.
    §70.3's block obstruction, and **not** the withdrawn "any `flip`" claim. -/
theorem sectionA_element_declined :
    (Gen.flip (child T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps)).asMutBorrowB?
      = none := rfl

/-- ⛔ …and therefore the chain walk declines a chain holding one. -/
theorem sectionA_chain_declined :
    (GenChain.single (Gen.flip
      (child T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps))).asMutBorrow?
      = none := rfl

end Verdict

#print axioms flip_isSome_iff_child
#print axioms flip_of_readable_base_isSome
#print axioms child_declined
#print axioms sectionA_element_declined
#print axioms sectionA_chain_declined

end SectionAWalkVerdict
end BorrowCheck.BC
