import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Arm
import BorrowCheck.BC.Proofs.Transitivity.Scratch.CovBaseResidue
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetCoverage

/-! # `AllCovBase` from the head-arm declines — the `noSubst` enumeration

⭐ Mined route (`CovBaseResidue.lean` §5–§6): `AllCovBase ⟺ AllUses noSubst`.
Both `subst` sources hand `composeFuel` a **single** chain (`Fields.lean:2306`,
`Adt.lean:1545`), so on `single (Gen.subst … σ …)` the chain view = element view,
and `σ` fires the head arm keyed on its shape via the repointed chain views
(`GenChain.asMutLoan?` → `asMutLoanB?` → `asMutLoanF?` → `asMutLoanBlk?`).
`var`/`lit`/`⊥` are excluded by `Normal` (`handOut?` fires on them).
-/

namespace BorrowCheck.BC
namespace Block1ThirdNoSubst

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- ⭐⭐ **`AllCovBase` from `noSubst`** — the mined reduction. -/
theorem allCovBase_of_noSubst
    {a b : Value} (c : GenChain D Δ Γ Variance.covariant a b)
    (hr : c.Reachable) (hnr : c.NoRefl) (hff : c.FlipFree)
    (hns : c.AllUses GenKinds.noSubst) :
    c.AllCovBase :=
  Coverage.GenChain.allCovBase_of_reachable_of_noSubst c hr hnr hff hns

/-- ⭐⭐⭐ **The single-`subst` enumeration.**  On `single (Gen.subst … σ …)`, if
    every head chain-view declines and the chain is `Normal`, contradiction —
    `σ` must fire the view keyed on its own shape, and `var`/`lit`/`⊥` fail
    `Normal`. -/
theorem no_single_subst
    {p : Variance}
    (T_d : TypeDecl) (σ : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (hv hwf har hα hτsh hok ps)
    (hnr : (GenChain.single (Gen.subst T_d σ αs αs' τs τs'
        hv hwf har hα hτsh hok ps : Gen D Δ Γ p _ _)).NoRefl)
    (hn : (GenChain.single (Gen.subst T_d σ αs αs' τs τs'
        hv hwf har hα hτsh hok ps : Gen D Δ Γ p _ _)).Normal)
    (hbox : GenChain.asBox? (GenChain.single (Gen.subst T_d σ αs αs' τs τs'
        hv hwf har hα hτsh hok ps)) hnr = none)
    (htup : GenChain.asTuple? (GenChain.single (Gen.subst T_d σ αs αs' τs τs'
        hv hwf har hα hτsh hok ps)) hnr = none)
    (hadt : GenChain.asAdtHeader? (GenChain.single (Gen.subst T_d σ αs αs' τs τs'
        hv hwf har hα hτsh hok ps)) = none)
    (hml : GenChain.asMutLoan? (GenChain.single (Gen.subst T_d σ αs αs' τs τs'
        hv hwf har hα hτsh hok ps)) = none)
    (hsl : GenChain.asShrLoan? (GenChain.single (Gen.subst T_d σ αs αs' τs τs'
        hv hwf har hα hτsh hok ps)) = none)
    (hsb : GenChain.asShrBorrow? (GenChain.single (Gen.subst T_d σ αs αs' τs τs'
        hv hwf har hα hτsh hok ps)) = none)
    (hmbb : Gen.asMutBorrowBlkF? (Gen.subst T_d σ αs αs' τs τs'
        hv hwf har hα hτsh hok ps : Gen D Δ Γ p _ _) = none) :
    False := by
  cases σ with
  | box σ₀ =>
      simp [GenChain.asBox?, Gen.asBoxB?, Gen.asBoxF?, Gen.asBox?] at hbox
  | tuple σs =>
      simp [GenChain.asTuple?, Gen.asTupleB?, Gen.asTupleF?, Gen.asTuple?] at htup
  | adt T βs σs =>
      simp [GenChain.asAdtHeader?, Gen.asAdtHeader?, Value.adtArgs?] at hadt
  | cons T n βs σs υs =>
      simp [GenChain.asAdtHeader?, Gen.asAdtHeader?, Value.adtArgs?] at hadt
  | mutLoan α₀ σ₀ =>
      simp [GenChain.asMutLoan?, Gen.asMutLoanB?, Gen.asMutLoanF?, Gen.asMutLoanBlk?] at hml
  | shrLoan α₀ σ₀ =>
      simp [GenChain.asShrLoan?, Gen.asShrLoanB?, Gen.asShrLoanF?, Gen.asShrLoanBlk?] at hsl
  | mutBorrow α₀ σp σc =>
      simp [Gen.asMutBorrowBlkF?] at hmbb
  | shrBorrow α₀ σ₀ =>
      simp [GenChain.asShrBorrow?, Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?] at hsb
  | var x =>
      exact Coverage.Gen.handOut?_subst_var_ne_none _ _ _ _ _ _ _ hn
  | lit l =>
      exact Coverage.Gen.handOut?_subst_lit_ne_none _ _ _ _ _ _ _ hn
  | bot _ =>
      exact Coverage.Gen.handOut?_subst_bot_ne_none _ _ _ _ _ _ _ hn

/-- ⭐⭐⭐ **The element dichotomy.**  On a single element `g` of a `Normal`,
    `NoRefl`, `FlipFree` chain, if every head chain-view except the mutBorrow
    block declines, then `g` is either **not a `subst`** (`Uses noSubst`) or a
    `subst`-over-`mutBorrow` on which the **block view fires** (routed to arm 20).
    No mutBorrow decline is needed — that shape is *served*, not excluded. -/
theorem single_noSubst_or_blkView
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hn : (GenChain.single g).Normal)
    (hnr : (GenChain.single g).NoRefl)
    (hff : (GenChain.single g).FlipFree)
    (hbox : GenChain.asBox? (GenChain.single g) hnr = none)
    (htup : GenChain.asTuple? (GenChain.single g) hnr = none)
    (hadt : GenChain.asAdtHeader? (GenChain.single g) = none)
    (hml : GenChain.asMutLoan? (GenChain.single g) = none)
    (hsl : GenChain.asShrLoan? (GenChain.single g) = none)
    (hsb : GenChain.asShrBorrow? (GenChain.single g) = none) :
    g.Uses GenKinds.noSubst ∨ (Gen.asMutBorrowBlk? g).isSome = true ∨
      (match g with | Gen.flip _ => True | Gen.both _ _ => True | _ => False) := by
  cases g with
  | base h => exact Or.inl trivial
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Or.inl trivial
  | flip g₀ => exact Or.inr (Or.inr trivial)
  | both g₀ g₁ => exact Or.inr (Or.inr trivial)
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | box σ₀ =>
          simp [GenChain.asBox?, Gen.asBoxB?, Gen.asBoxF?, Gen.asBox?] at hbox
      | tuple σs =>
          simp [GenChain.asTuple?, Gen.asTupleB?, Gen.asTupleF?, Gen.asTuple?] at htup
      | adt T βs σs =>
          simp [GenChain.asAdtHeader?, Gen.asAdtHeader?, Value.adtArgs?] at hadt
      | cons T n βs σs υs =>
          simp [GenChain.asAdtHeader?, Gen.asAdtHeader?, Value.adtArgs?] at hadt
      | mutLoan α₀ σ₀ =>
          simp [GenChain.asMutLoan?, Gen.asMutLoanB?, Gen.asMutLoanF?, Gen.asMutLoanBlk?] at hml
      | shrLoan α₀ σ₀ =>
          simp [GenChain.asShrLoan?, Gen.asShrLoanB?, Gen.asShrLoanF?, Gen.asShrLoanBlk?] at hsl
      | mutBorrow β₀ σp σc =>
          exact Or.inr (Or.inl (by simp [Gen.asMutBorrowBlk?]))
      | shrBorrow α₀ σ₀ =>
          simp [GenChain.asShrBorrow?, Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?] at hsb
      | var x => exact absurd hn (Coverage.Gen.handOut?_subst_var_ne_none _ _ _ _ _ _ _)
      | lit l => exact absurd hn (Coverage.Gen.handOut?_subst_lit_ne_none _ _ _ _ _ _ _)
      | bot _ => exact absurd hn (Coverage.Gen.handOut?_subst_bot_ne_none _ _ _ _ _ _ _)


end Block1ThirdNoSubst
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1ThirdNoSubst.allCovBase_of_noSubst
#print axioms BorrowCheck.BC.Block1ThirdNoSubst.no_single_subst
#print axioms BorrowCheck.BC.Block1ThirdNoSubst.single_noSubst_or_blkView
end Audit
