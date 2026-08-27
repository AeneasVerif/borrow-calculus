import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetBackCases

/-! # FAMILY B — the two NEEDS-A-LEMMA rows

`Forgettable.ofSubtypeTStep` consumes `Subtype.trans` at **exactly two** of its
nineteen cases: `mutBorrow` (three calls) and `adt`'s `struct` sub-case (four
closures of `SubstHdrT.ofPositional`).  Those two are transcribed here, with the
banned supplier replaced by the induction hypotheses:

| original's supplier | replacement |
|---|---|
| `Subtype.trans` at `mutBorrow` | ⭐ `ihp.2` / `ihc.1` — `TransPortInfra.Bundle` at the rule's **own** two premises |
| `SubstHdrT.ofPositional` at `adt` | ⭐ `HdrFromIH.hdrOfComp` — the header from `motive_2` |

⛔ Nothing here consumes `Subtype.trans`, `Forgettable.of_subtype`,
`Forgettable.ofSubtypeT`, `ComposeRec.ofFuel` or `Subtype.forgettable_left`.
-/

namespace BorrowCheck.BC
namespace ForgetBackCases

open TransPortInfra BundleElim AdtHeaderFromIH HdrFromIH

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- **`Subtype-MutableBorrow`, family B.**  ⭐ The one case where backward
    forgettability genuinely needs *transitivity*, and it needs it only at the
    rule's own two premises.

    `Forgettable-MutableBorrow` at the target hands over `τ'_c ≤ τ'_p`; the rule's
    covariant premise composes on the **left** of it (`ihc.1`) and its
    contravariant premise on the **right** (`ihp.2`), producing `τ_c ≤ τ_p`.
    ⭐⭐ This is the same `.1`/`.2` pairing `BundleMutBorrow.mutBorrow_structural_step`
    found on the transitivity side — the two premises are consumed at exactly one
    projection each. -/
theorem fb_mutBorrow {v₀ v₁ : Value} {α β : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c : Value}
    (he₀ : v₀ = .mutBorrow α τ_p τ_c) (he₁ : v₁ = .mutBorrow β τ'_p τ'_c)
    (hlft : LftGe Γ α β)
    (ihp : Bundle D Δ Γ τ'_p τ_p) (ihc : Bundle D Δ Γ τ_c τ'_c)
    (ihcForget : ForgetBack D Δ Γ τ_c τ'_c) :
    ForgetBack D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  intro Γ' ins hΓ h
  cases h with
  | mutBorrow hv hpc hcurrent =>
      injection hv with hβ hp' hc'
      subst hβ
      subst hp'
      subst hc'
      refine .mutBorrow rfl ?_ (ihcForget hΓ hcurrent)
      have hΓk : Ctx.Le Γ (Γ'.kill α) := hΓ.trans (Ctx.Le.kill_self Γ' α)
      have hpc' : Subtype D Δ (Γ'.kill α) τ'_c τ'_p :=
        hpc.mono (Ctx.Le.kill_le (hΓ.lftLe hlft))
      exact ihp.2 _ hΓk (Nat.lt_succ_self _)
        (ihc.1 _ hΓk (Nat.lt_succ_self _) hpc')
  | mutBorrowEndable hv hpc =>
      injection hv with hβ hp' hc'
      subst hβ
      subst hp'
      subst hc'
      refine .mutBorrowEndable rfl ?_
      exact ihp.2 _ hΓ (Nat.lt_succ_self _)
        (ihc.1 _ hΓ (Nat.lt_succ_self _) hpc)
  | var hv _ _ => exact nomatch hv
  | box hv _ => exact nomatch hv
  | tuple hv _ => exact nomatch hv
  | lit hv => exact nomatch hv
  | shrBorrow hv => exact nomatch hv
  | mutLoan hv _ _ => exact nomatch hv
  | shrLoan hv _ _ => exact nomatch hv
  | adt hv _ _ _ _ _ _ => exact nomatch hv
  | cons hv _ _ _ _ _ => exact nomatch hv
  | struct hv _ _ _ _ _ => exact nomatch hv
  | bot hv => exact nomatch hv

/-- **`Subtype-Adt`, family B.**  The `Forgettable-Adt` reading transports each
    clause premise back across the rule's own type-argument premise
    (`ForgetComp`'s covariant conjunct); the `Forgettable-Struct` reading has to
    move the target's *unfolded* fields to the source's own instantiation, which
    is `Forgettable.substDeclTrans` across a `SubstHdrT`.

    ⭐ The header is `HdrFromIH.hdrOfComp` — built from `motive_2` at this rule's
    own type-argument premises, ⛔ **not** from `SubstHdrT.ofPositional`'s shipped
    `Subtype.trans` closures, which is what the original consumes. -/
theorem fb_adt {v₀ v₁ : Value} {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (he₀ : v₀ = .adt T αs τs) (he₁ : v₁ = .adt T αs' τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeV D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs'[j])
    (comp : ∀ j (hj : j < τs.length),
      SubtypeVComp D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (fcomp : ∀ j (hj : j < τs.length),
      ForgetComp D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (hD : D.WellFormed) (hwf : v₀.WellFormed D Δ) (hwf' : v₁.WellFormed D Δ) :
    ForgetBack D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  obtain ⟨hndl, hndt⟩ := hD.lookup_nodup T
  obtain ⟨⟨_, hlenαd, hlenτd⟩, hwτs⟩ := Value.WellFormed.adt_iff.mp hwf
  obtain ⟨⟨_, _, hlenτd'⟩, hwτs'⟩ := Value.WellFormed.adt_iff.mp hwf'
  have hsubwf : SubstWfOk D (D.lookup T) Δ τs τs' :=
    ⟨hD, hlenτd, hlenτd', hwτs, hwτs',
      List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
        simp only [List.length_map] at h₀ h₁
        simp only [List.getElem_map]
        exact (hτ i h₀).toShape)⟩
  have hdr : SubstHdrT D Δ Γ (D.lookup T) αs αs' τs τs' :=
    HdrFromIH.hdrOfComp hD hndl hndt hsubwf hlenα hα hlenτ hτ comp fcomp
  intro Γ' ins hΓ h
  rcases h.adt_inv with
    ⟨C, _, _, hforget, hinside, hent, hfg⟩ | ⟨τf', hone, hτf', hfg⟩
  · refine .adt rfl hlenαd hlenτd hforget hinside
      (AdtLftForgettable.ofComp hlenα (fun i hi => (hα i hi).mono hΓ) hent) ?_
    intro j hj insj hvj
    have hcov : Variance.covariant ≤ (D.lookup T).tyVarVariance j := by
      have hne := hD.forget_var_ne_contravariant hforget (by omega) hvj
      cases hv : (D.lookup T).tyVarVariance j with
      | covariant => exact Variance.le_refl
      | contravariant => exact absurd hv hne
      | invariant => exact Variance.le_invariant
    exact (fcomp j hj).1 hcov hΓ (hfg j (by omega) insj hvj)
  · subst hτf'
    refine .struct rfl hlenαd hlenτd hone rfl ?_
    intro k hk
    have hk' : k < ((D.lookup T).ctor 0).fields.length := by
      simpa only [TypeDecl.fieldTypes, List.length_map] using hk
    have hfd : WfDeclTy D false .covariant (D.lookup T)
        ((D.lookup T).ctor 0).fields[k] :=
      ⟨hD.ctor_wfVariance T 0 (List.getElem_mem hk'),
        hD.ctor_wellFormed T 0 (List.getElem_mem hk')⟩
    have hd := hfg k
      (by simpa only [TypeDecl.fieldTypes, List.length_map] using hk')
    simp only [TypeDecl.fieldTypes, List.getElem_map]
    refine (Forgettable.substDeclTrans hD hdr hd hΓ hfd).1 Variance.le_refl ?_
    simp only [TypeDecl.fieldTypes, List.getElem_map]

end ForgetBackCases
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ForgetBackCases.fb_mutBorrow
#print axioms BorrowCheck.BC.ForgetBackCases.fb_adt
end Audit
