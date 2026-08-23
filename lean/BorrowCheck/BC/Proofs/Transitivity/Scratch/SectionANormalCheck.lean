/-
  Scratch.SectionANormalCheck — §407 / the `Normal` exclusion question, for §A.

  Supervisor's claim: `GenChain.Normal` (elementwise `Gen.handOut? = none`,
  `Step/Normalise.lean:364`) excludes the non-viewable block unfoldings, because
  `Gen.handOut?` (`Step/Normalise.lean:200`) hands out a `subst` over `.var`,
  `.lit`, or `.bot` (turning it into a `.base`).

  ⚠ **The §A residue is a `subst` over a `.mutBorrow`, which is NOT one of those
  three arms.**  It falls to `Gen.handOut?`'s `| _ => none` catch-all.  So the
  §A residue has `handOut? = none` and is `Normal`-compatible: `Normal` does
  **not** exclude §A.  Verified at source below, machine-checked.
-/
import BorrowCheck.BC.Proofs.Transitivity

namespace BorrowCheck.BC
namespace SectionANormalCheck

section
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

/-- The §A block: a `subst` over a `.mutBorrow` declared type. -/
noncomputable abbrev blk :=
  Gen.subst (Δ := Δ) (Γ := Γ) T_d (.mutBorrow β₀ σp σc) αs αs' τs τs'
    hv hwf har hα hτsh hok ps

/-- ✅ **The §A block is NOT handed out** — `Gen.handOut?` hands out only
    `subst` over `.var`/`.lit`/`.bot`; a `.mutBorrow` subst hits the `_ => none`
    catch-all. -/
theorem blk_handOut_none :
    (blk T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps).handOut? = none :=
  rfl

/-- ✅✅ **The §A residue `flip (subst at .mutBorrow)` is NOT handed out either** —
    via `Gen.handOut?_flip_eq_none`.  So it is `Normal`-compatible. -/
theorem sectionA_residue_handOut_none :
    (Gen.flip (blk T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps)).handOut?
      = none :=
  Gen.handOut?_flip_eq_none
    (blk_handOut_none T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps)

/-- ✅✅✅ **A §A chain IS `Normal`** — `Normal` does NOT exclude §A.  So the §A
    residue genuinely can appear as `w.1` (the normalised dispatch chain), and
    the F-side landing that makes the block view fire on it is NOT moot. -/
theorem sectionA_chain_Normal :
    (GenChain.single (Gen.flip
      (blk T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps))).Normal := by
  simp only [GenChain.Normal]
  exact sectionA_residue_handOut_none T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps

end

end SectionANormalCheck
end BorrowCheck.BC

#print axioms BorrowCheck.BC.SectionANormalCheck.blk_handOut_none
#print axioms BorrowCheck.BC.SectionANormalCheck.sectionA_residue_handOut_none
#print axioms BorrowCheck.BC.SectionANormalCheck.sectionA_chain_Normal
