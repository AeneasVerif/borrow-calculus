module

public import BorrowCheck.LLBCA.Proofs.Typing.RealizedCases266C

/-!
# The realized transport core, case group D: mutable loans (round m266A)

`reports/bc3-wA-m266.md`. Twins of the cases `mutLoan` and `mutLoanDeadLeft` of the step part of
`key` in `transportSubtypeBackwardCoreHKeptF`. The dead virtual-loan branches use the sequence part
of the induction (`KeySeqR_m265A`) and then the step part.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck
open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- Case `mutLoan` (twin of `:2801`). -/
theorem KeyStepR_m265A.mutLoanCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n) (ihS : KeySeqR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    {α β : Option Lifetime} {τ_inner τ'_inner : BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .mutLoan α τ_inner) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.mutLoan β τ'_inner))
    (hα : BC.LftLe Γ α β) (hinner : BC.SubtypeTF D Δ.toBC Γ Α τ_inner τ'_inner)
    (hsize : v.workR_m265A + twR_m265A (.mutLoan β τ'_inner) < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.mutLoan β τ'_inner) := by
  have hsubTF : BC.SubtypeTF D Δ.toBC Γ Α (.mutLoan α τ_inner) (.mutLoan β τ'_inner) :=
    .mutLoan rfl rfl hα hinner
  have hsubBC := hsubTF.toSubtype
  have hwfτ'C : BC.Ty.WellFormed D Δ.toBC (.mutLoan β τ'_inner) :=
    hsubBC.wf_fwd hD (hto ▸ (hwf.weak hD).toBCWF)
  have hβ := (sizeOf_le_coe_m266A β).2
  have htwA : twR_m265A τ'_inner + (sizeOf β + 2) ≤
      twR_m265A (.mutLoan (BC.LftVar.ofOpt β) τ'_inner) :=
    twR_add_m266A (d := sizeOf (BC.LftVar.ofOpt β) + 1)
      (by simp only [BC.Ty.mutLoan.sizeOf_spec]; omega) (by omega)
  apply ih.cases_m266A hD hΛ hto hwf hHL hAD hvalid hallτ' hsubTF hsize hk hR id
  case fnPtr =>
    intro _ _ _ _ hv he
    subst hv
    exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
  case litVisible | ifThenElseTrue | ifThenElseFalse =>
    intros
    rename_i he
    cases he
  case resBorrowMutable =>
    intros
    subst_vars
    simp only [reduceCtorEq] at *
  case cyclicMutLoanVisible =>
    intros
    rename_i hv htype
    injection htype
    subst_lft_m266A
    rename_i ℓ Α_c current τ_f τs
    by_cases hβlive : BC.LftValid Γ β
    · have hseq := hwf.2.2.1.snoc hinner.toSubtype
      exact ⟨.cyclicMutLoan true ℓ Α_c β τ_f (τs ++ [τ'_inner]),
        .cyclicMutLoan rfl rfl hα ⟨[τ'_inner], rfl⟩ hseq (by simp),
        (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, latestFuture_append_one]),
        ⟨by simp, hwf.2.1, hseq, hwf.2.2.2.1, by
            intro t ht
            rcases List.mem_append.mp ht with ht | ht
            · exact hwf.2.2.2.2 t ht
            · simp only [List.mem_singleton] at ht
              subst t
              exact (BC.Ty.WellFormed.mutLoan_iff.mp hwfτ'C).1⟩,
        by
          simp only [Value.workR_m265A, twListR_append_one_m265A, BC.LftVar.monadLift_eq_ofOpt]
          omega,
        ⟨(by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid.2.1, hvalid.2.2.1, by
          intro t ht
          rcases List.mem_append.mp ht with ht | ht
          · exact hvalid.2.2.2 t ht
          · simp only [List.mem_singleton] at ht
            subst t
            exact (by have h := hallτ'; avl_simp_m266A at h; exact h.2)⟩,
        fun Alpha hdead => by
          have hβnot : β ∉ Alpha.image some := by
            cases β with
            | none => simp
            | some β =>
                simpa only [Finset.mem_image, Option.some.injEq, exists_eq_right] using
                  (fun hβ => LftCtxWellFormed.not_live_of_dead
                    (hdead β hβ) (BC.LftValid_some.mp hβlive))
          simp [Value.hardCount, hβnot],
        by simp only [Value.resTrueCount, le_refl],
          ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_leaf rfl⟩,
        by ar_leaf_m266A⟩
    · have hdeadβ : BC.LftDead Γ β := by
        cases β with
        | none => exact (BC.LftDead.emptyDead rfl)
        | some β => exact .dead rfl (fun h => hβlive (BC.LftValid_some.mpr h))
      have hdeadCurrent : BC.LftDead Γ current := BC.LftDead.leDead hdeadβ hα
      obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
        hideCyclicMutLoanStep_m266A (Λ := Λ) rfl hdeadCurrent hwf hvalid
          (BC.Ty.WellFormed.mutLoan_iff.mp hwfτ'C).1
          (by have h := hallτ'; avl_simp_m266A at h; exact h.2) hinner.toSubtype
      refine ⟨.fakeMutLoan β (.cyclicMutLoan false ℓ Α_c current τ_f (τs ++ [τ'_inner])),
        .fakeMutLoanRight rfl rfl hsubV,
        (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), hwf', ?_,
        ⟨(by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid'⟩,
        fun _ _ => Nat.le_refl _, Nat.le_refl _,
          ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_wrapSole rfl (.of_leaf rfl)⟩,
        .fakeMutLoan_m266A (by ar_leaf_m266A)⟩
      simp only [Value.workR_m265A, twListR_append_one_m265A, BC.LftVar.monadLift_eq_ofOpt]
      omega
  case cyclicMutBorrow | pinnedMutBorrow =>
    intros
    rename_i hv htype
    simp at htype
  case mutLoanVisible =>
    intros
    rename_i hv htype
    injection htype
    subst_lft_m266A
    rename_i ℓ α₀ current τ_f τs
    cases β with
    | none =>
        have hdeadCurrent : BC.LftDead Γ (some current) :=
          BC.LftDead.leDead (BC.LftDead.emptyDead rfl) hα
        obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
          hideMutLoanStep_m266A (Λ := Λ) rfl hdeadCurrent hwf hvalid
            (BC.Ty.WellFormed.mutLoan_iff.mp hwfτ'C).1
            (by have h := hallτ'; avl_simp_m266A at h; exact h.2) hinner.toSubtype
        refine ⟨.fakeMutLoan none (.mutLoan false ℓ α₀ current τ_f (τs ++ [τ'_inner])),
          .fakeMutLoanRight rfl rfl hsubV,
          (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_none, hto']),
          hwf', ?_, ⟨Or.inl rfl, hvalid'⟩, fun _ _ => Nat.le_refl _, Nat.le_refl _,
          ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_wrapSole rfl (.of_leaf rfl)⟩,
          .fakeMutLoan_m266A (by ar_leaf_m266A)⟩
        simp only [Option.none.sizeOf_spec, Value.workR_m265A, twListR_append_one_m265A,
          BC.LftVar.monadLift_eq_ofOpt] at htwA ⊢
        omega
    | some β =>
        have hsβ := sizeOf_coe_some_m266A β
        simp only [BC.LftVar.ofOpt_some, Option.some.sizeOf_spec] at htwA
        by_cases hβlive : BC.LftLive Γ β
        · have hseq := hwf.2.2.1.snoc hinner.toSubtype
          exact ⟨.mutLoan true ℓ α₀ β τ_f (τs ++ [τ'_inner]),
            .mutLoan rfl rfl hα ⟨[τ'_inner], rfl⟩ hseq (by simp),
            (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
                BC.LftVar.ofOpt_some, latestFuture_append_one]),
            ⟨BC.LftLe.trans hwf.1 hα, by simp, hseq,
              hwf.2.2.2.1, by
                intro t ht
                rcases List.mem_append.mp ht with ht | ht
                · exact hwf.2.2.2.2 t ht
                · simp only [List.mem_singleton] at ht
                  subst t
                  exact (BC.Ty.WellFormed.mutLoan_iff.mp hwfτ'C).1⟩,
            by
              simp only [Value.workR_m265A, twListR_append_one_m265A,
                BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some]
              omega,
            ⟨hvalid.1,
              (by have h := hallτ'; avl_simp_m266A at h; exact BC.LftValid_some.mp h.1),
              hvalid.2.2.1, by
              intro t ht
              rcases List.mem_append.mp ht with ht | ht
              · exact hvalid.2.2.2 t ht
              · simp only [List.mem_singleton] at ht
                subst t
                exact (by have h := hallτ'; avl_simp_m266A at h; exact h.2)⟩,
            fun Alpha hdead => by
              have hβnot : β ∉ Alpha := fun hβ => (hdead β hβ).not_live hβlive
              simp only [Value.hardCount, if_neg hβnot]
              omega,
            by simp only [Value.resTrueCount, le_refl],
              ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_leaf rfl⟩,
            by ar_leaf_m266A⟩
        · have hdeadCurrent : BC.LftDead Γ (some current) :=
            BC.LftDead.leDead (.dead rfl hβlive) hα
          obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
            hideMutLoanStep_m266A (Λ := Λ) rfl hdeadCurrent hwf hvalid
              (BC.Ty.WellFormed.mutLoan_iff.mp hwfτ'C).1
              (by have h := hallτ'; avl_simp_m266A at h; exact h.2) hinner.toSubtype
          refine ⟨.fakeMutLoan (some β) (.mutLoan false ℓ α₀ current τ_f (τs ++ [τ'_inner])),
            .fakeMutLoanRight rfl rfl hsubV,
            (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some, hto']),
            hwf', ?_,
            ⟨(by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid'⟩,
            fun _ _ => Nat.le_refl _, Nat.le_refl _,
              ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_wrapSole rfl (.of_leaf rfl)⟩,
            .fakeMutLoan_m266A (by ar_leaf_m266A)⟩
          simp only [Value.workR_m265A, twListR_append_one_m265A, Option.some.sizeOf_spec,
            BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some]
          omega
  case virtualMutLoan =>
    intros
    rename_i hv htype
    injection htype
    subst_lft_m266A
    rename_i α₀ current v_inner τ_f τs
    have hRin : v_inner.ActRealized0_m257I := hR.of_child_m265A (e := .loan) rfl
    cases β with
    | none =>
        change v_inner.loanSet ⊆ Λ at hΛ
        have hbase := hwf.2.2.1
        have hcurrentDead : BC.LftDead Γ (some current) :=
          .dead rfl (fun hlv => hα.not_le_none hlv)
        have hfixedDead : BC.LftDead Γ (some α₀) := .leDead hcurrentDead hwf.2.1
        have hbaseΓ : BC.Subtype D Δ.toBC Γ Α v_inner.toBC τ_f :=
          hbase.mono (BC.Ctx.Le.kill_dead_reverse hfixedDead)
        have hfullSeq : subtypeSequence D Δ Γ Α v_inner.toBC (τ_f :: τs) :=
          ⟨hbaseΓ, hwf.2.2.2.1⟩
        simp only [Option.none.sizeOf_spec] at htwA
        obtain ⟨v_f, hseqV, hto_f, hwf_f, hwork_f, hvalid_f, hclean_f, hrc_f, hkept_f, hR_f⟩ :=
          ihS Finset.Subset.rfl hΛ rfl hwf.1 hHL hAD hvalid.2.2.1
            (by
              intro t ht
              rcases List.mem_cons.mp ht with rfl | ht
              · exact hvalid.2.2.2.1
              · exact hvalid.2.2.2.2 t ht)
            hfullSeq (by
              simp only [Value.workR_m265A, twListR_m265A, List.length_cons,
                BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
              omega) (by simpa only [Value.resTrueCount] using hk) hRin
        have hsubExpose : Subtype D Δ Γ Α Λ (.virtualMutLoan α₀ current v_inner τ_f τs) v_f :=
          Subtype.virtualMutLoanDeadLeftRule rfl hcurrentDead hseqV
        have hΛFinal : v_f.loanSet ⊆ Λ ∪ v_f.loanSet := Finset.subset_union_right
        obtain ⟨v', hsubFinal, hto', hwf', hwork', hvalid', hclean', hrc', hkept', hR'⟩ :=
          ih hΛFinal hto_f hwf_f
            (fun η hη => hHL η (hsubExpose.hidden_subset η hη))
            (hsubExpose.anchorsDead hAD) hvalid_f
            (by have h := hallτ'; avl_simp_m266A at h; exact h.2) hinner (by
              simp only [Value.workR_m265A, twListR_m265A,
                BC.LftVar.monadLift_eq_ofOpt] at hsize hwork_f ⊢
              omega) (le_trans hrc_f (by simpa only [Value.resTrueCount] using hk)) hR_f
        have hwrap : Subtype D Δ Γ Α (Λ ∪ v_f.loanSet) v_f (.fakeMutLoan none v') :=
          .fakeMutLoanRight rfl rfl hsubFinal
        have hsubResult : Subtype D Δ Γ Α Λ (.virtualMutLoan α₀ current v_inner τ_f τs)
            (.fakeMutLoan none v') :=
          Subtype.trans hsubExpose hwrap
            (Finset.union_subset Finset.subset_union_left
              (Finset.Subset.trans hΛ Finset.subset_union_left))
        exact ⟨.fakeMutLoan none v', hsubResult,
          (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_none, hto']),
          hwf',
          by
            simp only [Option.none.sizeOf_spec, Value.workR_m265A, twListR_m265A,
              BC.LftVar.monadLift_eq_ofOpt] at hwork_f hwork' ⊢
            omega, ⟨Or.inl rfl, hvalid'⟩,
          fun Alpha hdead => by
            have h1 := hclean_f Alpha hdead
            have h2 := hclean' Alpha hdead
            simp only [Value.hardCount]
            omega,
          by simp only [Value.resTrueCount] at hk ⊢; omega,
          ⟨fun _ _ _ hle hl hΑ hv => hkept'.1 hle hl hΑ (hkept_f.1 hle hl hΑ hv),
            fun r hr => hkept'.2.1 r (hkept_f.2.1 r hr),
            fun hd => ⟨((Value.ACKept.trans hkept_f.2.2.1 hkept'.2.2.1) hd).1,
              fun hc => ((Value.ACKept.trans hkept_f.2.2.1 hkept'.2.2.1) hd).2 hc.2⟩,
            Value.FoldFieldsKeptV.of_sole rfl rfl (hkept_f.2.2.2.trans hkept'.2.2.2)⟩,
          .fakeMutLoan_m266A hR'⟩
    | some β =>
        have hsβ := sizeOf_coe_some_m266A β
        simp only [BC.LftVar.ofOpt_some, Option.some.sizeOf_spec] at htwA
        by_cases hβlive : BC.LftLive Γ β
        · have hbase := hwf.2.2.1
          have hseq := hwf.2.2.2.1.snoc hinner.toSubtype
          exact ⟨.virtualMutLoan α₀ β v_inner τ_f (τs ++ [τ'_inner]),
            .virtualMutLoan rfl rfl hα ⟨[τ'_inner], rfl⟩ (.refl rfl) hseq hbase
              (hwf.2.2.2.2.1.change_alpha_inside),
            (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
                BC.LftVar.ofOpt_some, latestFuture_append_one]),
            ⟨hwf.1, BC.LftLe.trans hwf.2.1 hα,
              hwf.2.2.1, hseq, hwf.2.2.2.2.1,
              hwf.2.2.2.2.2.1, by
                intro t ht
                rcases List.mem_append.mp ht with ht | ht
                · exact hwf.2.2.2.2.2.2 t ht
                · simp only [List.mem_singleton] at ht
                  subst t
                  exact (BC.Ty.WellFormed.mutLoan_iff.mp hwfτ'C).1⟩,
            by
              simp only [Value.workR_m265A, twListR_append_one_m265A, List.length_append,
                List.length_singleton, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some]
              omega,
            ⟨hvalid.1, (by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid.2.2.1,
              hvalid.2.2.2.1, by
                intro t ht
                rcases List.mem_append.mp ht with ht | ht
                · exact hvalid.2.2.2.2 t ht
                · simp only [List.mem_singleton] at ht
                  subst t
                  exact (by have h := hallτ'; avl_simp_m266A at h; exact h.2)⟩,
            fun Alpha hdead => by
              have hβnot : β ∉ Alpha := fun hβ => (hdead β hβ).not_live hβlive
              simp only [Value.hardCount, if_neg hβnot]
              omega,
            by simp only [Value.resTrueCount, le_refl],
              ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_sole rfl rfl (.refl _)⟩,
            .virtualMutLoan_m266A hRin⟩
        · have hβdead : BC.LftDead Γ (some β) := .dead rfl hβlive
          have hcurrentDead : BC.LftDead Γ (some current) := .leDead hβdead hα
          have hfixedDead : BC.LftDead Γ (some α₀) := .leDead hcurrentDead hwf.2.1
          change v_inner.loanSet ⊆ Λ at hΛ
          have hbase := hwf.2.2.1
          have hbaseΓ : BC.Subtype D Δ.toBC Γ Α v_inner.toBC τ_f :=
            hbase.mono (BC.Ctx.Le.kill_dead_reverse hfixedDead)
          have hfullSeq : subtypeSequence D Δ Γ Α v_inner.toBC (τ_f :: τs) :=
            ⟨hbaseΓ, hwf.2.2.2.1⟩
          obtain ⟨v_f, hseqV, hto_f, hwf_f, hwork_f, hvalid_f, hclean_f, hrc_f, hkept_f,
              hR_f⟩ :=
            ihS Finset.Subset.rfl hΛ rfl hwf.1 hHL hAD hvalid.2.2.1
              (by
                intro t ht
                rcases List.mem_cons.mp ht with rfl | ht
                · exact hvalid.2.2.2.1
                · exact hvalid.2.2.2.2 t ht)
              hfullSeq (by
                simp only [Value.workR_m265A, twListR_m265A, List.length_cons,
                  BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some] at hsize ⊢
                omega) (by simpa only [Value.resTrueCount] using hk) hRin
          have hsubExpose : Subtype D Δ Γ Α Λ (.virtualMutLoan α₀ current v_inner τ_f τs) v_f :=
            Subtype.virtualMutLoanDeadLeftRule rfl hcurrentDead hseqV
          have hΛFinal : v_f.loanSet ⊆ Λ ∪ v_f.loanSet := Finset.subset_union_right
          obtain ⟨v', hsubFinal, hto', hwf', hwork', hvalid', hclean', hrc', hkept', hR'⟩ :=
            ih hΛFinal hto_f hwf_f
              (fun η hη => hHL η (hsubExpose.hidden_subset η hη))
              (hsubExpose.anchorsDead hAD) hvalid_f
              (by have h := hallτ'; avl_simp_m266A at h; exact h.2) hinner (by
                simp only [Value.workR_m265A, twListR_m265A,
                  BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some] at hsize hwork_f ⊢
                omega) (le_trans hrc_f (by simpa only [Value.resTrueCount] using hk)) hR_f
          have hwrap : Subtype D Δ Γ Α (Λ ∪ v_f.loanSet) v_f (.fakeMutLoan (some β) v') :=
            .fakeMutLoanRight rfl rfl hsubFinal
          have hsubResult : Subtype D Δ Γ Α Λ (.virtualMutLoan α₀ current v_inner τ_f τs)
              (.fakeMutLoan (some β) v') :=
            Subtype.trans hsubExpose hwrap
              (Finset.union_subset Finset.subset_union_left
                (Finset.Subset.trans hΛ Finset.subset_union_left))
          exact ⟨.fakeMutLoan (some β) v', hsubResult,
            (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some, hto']),
            hwf',
            by
              simp only [Value.workR_m265A, twListR_m265A, Option.some.sizeOf_spec,
                BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some] at hwork_f hwork' ⊢
              omega,
            ⟨(by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid'⟩,
            fun Alpha hdead => by
              have h1 := hclean_f Alpha hdead
              have h2 := hclean' Alpha hdead
              simp only [Value.hardCount]
              omega,
            by simp only [Value.resTrueCount] at hk ⊢; omega,
            ⟨fun _ _ _ hle hl hΑ hv => hkept'.1 hle hl hΑ (hkept_f.1 hle hl hΑ hv),
              fun r hr => hkept'.2.1 r (hkept_f.2.1 r hr),
              fun hd => ⟨((Value.ACKept.trans hkept_f.2.2.1 hkept'.2.2.1) hd).1,
                fun hc => ((Value.ACKept.trans hkept_f.2.2.1 hkept'.2.2.1) hd).2 hc.2⟩,
              Value.FoldFieldsKeptV.of_sole rfl rfl (hkept_f.2.2.2.trans hkept'.2.2.2)⟩,
            .fakeMutLoan_m266A hR'⟩
  case fakeMutLoan =>
    intros
    rename_i hv htoInner htype
    revert htoInner
    injection htype
    subst_lft_m266A
    intro htoInner
    rename_i source v_inner τ_inner
    have hRin : v_inner.ActRealized0_m257I := hR.of_child_m265A (e := .loan) rfl
    change v_inner.loanSet ⊆ Λ at hΛ
    change v_inner.WellFormed D Δ Γ Α true at hwf
    obtain ⟨v', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hkept', hR'⟩ :=
      ih hΛ htoInner hwf hHL hAD hvalid.2
        (by have h := hallτ'; avl_simp_m266A at h; exact h.2) hinner (by
          simp only [Value.workR_m265A, BC.LftVar.monadLift_eq_ofOpt] at hsize
          omega) (by simpa only [Value.resTrueCount] using hk) hRin
    exact ⟨.fakeMutLoan β v',
      .fakeMutLoan rfl rfl hα hsubV,
      (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), hwf',
      by
        simp only [Value.workR_m265A, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
        omega, ⟨(by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid'⟩,
      fun Alpha hdead => hclean' Alpha hdead,
      by simp only [Value.resTrueCount] at hk ⊢; omega,
        ⟨fun _ _ _ hle hl hΑ hv => hkept'.1 hle hl hΑ hv, fun r hr => hkept'.2.1 r hr,
          fun hd => hkept'.2.2.1 hd, .of_sole rfl rfl hkept'.2.2.2⟩,
      .fakeMutLoan_m266A hR'⟩
  case litUntagged | litHidden | var | tuple | mutBorrow | adt | cons | deadMutBorrow
      | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *
  case resLoanReserved | resBorrowReserved | activatedResLoan | activatedResBorrow
      | cyclicResBorrow =>
    intros
    rename_i htype
    cases htype
  case resLoanVisible =>
    intro ℓ α₀ a p current β₀ b f τs hv htype
    subst hv
    injection htype with ha hf
    simp only [BC.LftVar.monadLift_inj] at ha
    rw [eq_comm] at ha
    subst ha
    subst hf
    have hseq := hwf.2.2.2.2.2.2.1.snoc hinner.toSubtype
    have hhidden := hwf.2.2.2.2.2.2.2.1 rfl
    have hstep : Subtype D Δ Γ Α Λ
        (.resLoan false ℓ α₀ a p current true β₀ b f τs)
        (.resLoan false ℓ α₀ a p current true β₀ β f (τs ++ [τ'_inner])) :=
      .resLoan rfl rfl (.refl) hα (.refl)
        (.refl rfl) ⟨[τ'_inner], rfl⟩ hseq
        (fun _ => hhidden.1) (fun _ => hhidden.2.2)
        (fun _ => hhidden.2.1) (by simp)
    refine ⟨_, hstep, ?_, (hwf.subtype hD hstep hHL), ?_, ?_,
      fun _ _ => Nat.le_refl _, Nat.le_refl _,
        ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_sole rfl rfl (.refl _)⟩,
      .resLoan_m266A (hR.of_child_m265A (e := .loan) rfl)⟩
    · simp only [Value.toBC, latestFuture_append_one]
    · simp only [Value.workR_m265A, twListR_append_one_m265A, BC.LftVar.monadLift_eq_ofOpt]
      omega
    · rcases hvalid with ⟨hα₀, ha, hβ₀, hb, hc, hp, hf, hts⟩
      refine ⟨hα₀, ha, hβ₀, (by have h := hallτ'; avl_simp_m266A at h; exact h.1), hc, hp, hf, ?_⟩
      intro σ hσ
      rcases List.mem_append.mp hσ with hσ | hσ
      · exact hts σ hσ
      · exact List.mem_singleton.mp hσ ▸ (by have h := hallτ'; avl_simp_m266A at h; exact h.2)
  case cyclicResLoanVisible =>
    intro ℓ Α_c β₀ b f τs current hv htype
    subst hv
    injection htype with ha hf
    simp only [BC.LftVar.monadLift_eq_some_free] at ha
    rw [eq_comm] at ha
    subst ha
    subst hf
    have hRc : current.ActRealized0_m257I := hR.of_child_m265A (e := .loan) rfl
    by_cases hdeadTarget : BC.LftDead Γ β
    · have hd := hdeadTarget.leDead hα
      have hseq := hwf.2.2.1.snoc hinner.toSubtype
      have hs : Subtype D Δ Γ Α Λ
          (.cyclicResLoan true ℓ Α_c β₀ b f τs current)
          (.cyclicResLoan false ℓ Α_c β₀ b f (τs ++ [τ'_inner]) current) :=
        .cyclicResLoan rfl rfl (.refl) (List.prefix_append _ _) hseq (fun _ => hd)
      have hstep : Subtype D Δ Γ Α Λ
          (.cyclicResLoan true ℓ Α_c β₀ b f τs current)
          (.fakeMutLoan β (.cyclicResLoan false ℓ Α_c β₀ b f (τs ++ [τ'_inner]) current)) :=
        .fakeMutLoanRight rfl rfl hs
      refine ⟨_, hstep, ?_, (hwf.subtype hD hstep hHL), ?_, ?_, fun _ _ => Nat.le_refl _,
        Nat.le_refl _,
          ⟨.refl _, fun _ h => h, Value.ACKept.refl _,
            .of_wrapSole rfl (.of_sole rfl rfl (.refl _))⟩,
        .fakeMutLoan_m266A (.cyclicResLoan_m266A hRc)⟩
      · simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, latestFuture_append_one]
      · simp only [Value.workR_m265A, twListR_append_one_m265A, BC.LftVar.monadLift_eq_ofOpt]
        omega
      · refine ⟨(by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid.1, hvalid.2.1,
          hvalid.2.2.1, hvalid.2.2.2.1, hvalid.2.2.2.2.1, ?_⟩
        intro σ hσ
        rcases List.mem_append.mp hσ with hσ | hσ
        · exact hvalid.2.2.2.2.2 σ hσ
        · exact List.mem_singleton.mp hσ ▸ (by have h := hallτ'; avl_simp_m266A at h; exact h.2)
    · cases β with
      | none => exact (hdeadTarget (.emptyDead rfl)).elim
      | some b' =>
        have hbLive : BC.LftLive Γ b' := by
          by_contra hn
          exact hdeadTarget (.dead rfl hn)
        have hsb := sizeOf_coe_some_m266A b'
        simp only [BC.LftVar.ofOpt_some, Option.some.sizeOf_spec] at htwA
        have hseq := hwf.2.2.1.snoc hinner.toSubtype
        have hstep : Subtype D Δ Γ Α Λ
            (.cyclicResLoan true ℓ Α_c β₀ b f τs current)
            (.cyclicResLoan true ℓ Α_c β₀ b' f (τs ++ [τ'_inner]) current) :=
          .cyclicResLoan rfl rfl hα ⟨[τ'_inner], rfl⟩ hseq (by simp)
        refine ⟨_, hstep, ?_, (hwf.subtype hD hstep hHL), ?_, ?_,
          fun Alpha hdead => by
            have hb' : b' ∉ Alpha := fun hb' => (hdead b' hb').not_live hbLive
            simp only [Value.hardCount, if_neg hb']
            omega,
          by simp only [Value.resTrueCount, le_refl],
            ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_sole rfl rfl (.refl _)⟩,
          .cyclicResLoan_m266A hRc⟩
        · simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
            latestFuture_append_one]
        · simp only [Value.workR_m265A, twListR_append_one_m265A, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_some]
          omega
        · rcases hvalid with ⟨hβ₀, hb, hA, hc, hf, hts⟩
          refine ⟨hβ₀, (by have h := hallτ'; avl_simp_m266A at h; exact BC.LftValid_some.mp h.1),
            hA, hc, hf, ?_⟩
          intro σ hσ
          rcases List.mem_append.mp hσ with hσ | hσ
          · exact hts σ hσ
          · exact List.mem_singleton.mp hσ ▸
              (by have h := hallτ'; avl_simp_m266A at h; exact h.2)

/-- Case `mutLoanDeadLeft` (twin of `:3965`). -/
theorem KeyStepR_m265A.mutLoanDeadLeftCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n) (ihS : KeySeqR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    {α : Option Lifetime} {τ_inner τ' : BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .mutLoan α τ_inner) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ')
    (hdead : BC.LftDead Γ α) (hinner : BC.SubtypeTF D Δ.toBC Γ Α τ_inner τ')
    (hsize : v.workR_m265A + twR_m265A τ' < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v τ' := by
  have hsubTF : BC.SubtypeTF D Δ.toBC Γ Α (.mutLoan α τ_inner) τ' :=
    .mutLoanDeadLeft rfl rfl hdead hinner
  have hsubBC := hsubTF.toSubtype
  have hwfτ'C : BC.Ty.WellFormed D Δ.toBC τ' := hsubBC.wf_fwd hD (hto ▸ (hwf.weak hD).toBCWF)
  have htw4 := twR_pos_m265A τ'
  apply ih.cases_m266A hD hΛ hto hwf hHL hAD hvalid hallτ' hsubTF hsize hk hR id
  case fnPtr =>
    intro _ _ _ _ hv he
    subst hv
    exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
  case litVisible | ifThenElseTrue | ifThenElseFalse =>
    intros
    rename_i he
    cases he
  case resBorrowMutable =>
    intros
    subst_vars
    simp only [reduceCtorEq] at *
  case cyclicMutLoanVisible =>
    intros
    rename_i hv htype
    injection htype
    subst_lft_m266A
    obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
      hideCyclicMutLoanStep_m266A (Λ := Λ) rfl hdead hwf hvalid hwfτ'C hallτ' hinner.toSubtype
    refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
      fun _ _ => Nat.le_refl _, Nat.le_refl _,
        ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_leaf rfl⟩, by ar_leaf_m266A⟩
    simp only [Value.workR_m265A, twListR_append_one_m265A]
    omega
  case cyclicMutBorrow | pinnedMutBorrow =>
    intros
    rename_i hv htype
    simp at htype
  case mutLoanVisible =>
    intros
    rename_i hv htype
    injection htype
    subst_lft_m266A
    obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
      hideMutLoanStep_m266A (Λ := Λ) rfl hdead hwf hvalid hwfτ'C hallτ' hinner.toSubtype
    refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
      fun _ _ => Nat.le_refl _, Nat.le_refl _,
        ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_leaf rfl⟩, by ar_leaf_m266A⟩
    simp only [Value.workR_m265A, twListR_append_one_m265A]
    omega
  case virtualMutLoan =>
    intros
    rename_i hv htype
    injection htype
    subst_lft_m266A
    rename_i α₀ current v_inner τ_f τs
    have hRin : v_inner.ActRealized0_m257I := hR.of_child_m265A (e := .loan) rfl
    change v_inner.loanSet ⊆ Λ at hΛ
    have hbase := hwf.2.2.1
    have hfixedDead : BC.LftDead Γ (some α₀) := .leDead hdead hwf.2.1
    have hbaseΓ : BC.Subtype D Δ.toBC Γ Α v_inner.toBC τ_f :=
      hbase.mono (BC.Ctx.Le.kill_dead_reverse hfixedDead)
    have hfullSeq : subtypeSequence D Δ Γ Α v_inner.toBC (τ_f :: τs) :=
      ⟨hbaseΓ, hwf.2.2.2.1⟩
    obtain ⟨v_f, hseqV, hto_f, hwf_f, hwork_f, hvalid_f, hclean_f, hrc_f, hkept_f, hR_f⟩ :=
      ihS Finset.Subset.rfl hΛ rfl hwf.1 hHL hAD hvalid.2.2.1
        (by
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hvalid.2.2.2.1
          · exact hvalid.2.2.2.2 t ht)
        hfullSeq (by
          simp only [Value.workR_m265A, twListR_m265A, List.length_cons] at hsize ⊢
          omega) (by simpa only [Value.resTrueCount] using hk) hRin
    have hsubExpose : Subtype D Δ Γ Α Λ (.virtualMutLoan α₀ current v_inner τ_f τs) v_f :=
      Subtype.virtualMutLoanDeadLeftRule rfl hdead hseqV
    have hΛFinal : v_f.loanSet ⊆ Λ ∪ v_f.loanSet := Finset.subset_union_right
    obtain ⟨v', hsubFinal, hto', hwf', hwork', hvalid', hclean', hrc', hkept', hR'⟩ :=
      ih hΛFinal hto_f hwf_f
        (fun η hη => hHL η (hsubExpose.hidden_subset η hη))
        (hsubExpose.anchorsDead hAD) hvalid_f hallτ' hinner (by
          simp only [Value.workR_m265A, twListR_m265A] at hsize hwork_f ⊢
          omega) (le_trans hrc_f (by simpa only [Value.resTrueCount] using hk)) hR_f
    have hsubResult : Subtype D Δ Γ Α Λ (.virtualMutLoan α₀ current v_inner τ_f τs) v' :=
      Subtype.trans hsubExpose hsubFinal
        (Finset.union_subset Finset.subset_union_left
          (Finset.Subset.trans hΛ Finset.subset_union_left))
    exact ⟨v', hsubResult, hto', hwf',
      by
        simp only [Value.workR_m265A, twListR_m265A] at hwork_f hwork' ⊢
        omega, hvalid',
      fun Alpha hdead => by
        have h1 := hclean_f Alpha hdead
        have h2 := hclean' Alpha hdead
        simp only [Value.hardCount]
        omega,
      by simp only [Value.resTrueCount] at hk ⊢; omega,
      ⟨fun _ _ _ hle hl hΑ hv => hkept'.1 hle hl hΑ (hkept_f.1 hle hl hΑ hv),
        fun r hr => hkept'.2.1 r (hkept_f.2.1 r hr),
        fun hd => ⟨((Value.ACKept.trans hkept_f.2.2.1 hkept'.2.2.1) hd).1,
          fun hc => ((Value.ACKept.trans hkept_f.2.2.1 hkept'.2.2.1) hd).2 hc.2⟩,
        Value.FoldFieldsKeptV.of_unwrapSole rfl (hkept_f.2.2.2.trans hkept'.2.2.2)⟩, hR'⟩
  case fakeMutLoan =>
    intros
    rename_i hv htoInner htype
    revert htoInner
    injection htype
    subst_lft_m266A
    intro htoInner
    rename_i source v_inner τ_inner
    have hRin : v_inner.ActRealized0_m257I := hR.of_child_m265A (e := .loan) rfl
    change v_inner.loanSet ⊆ Λ at hΛ
    change v_inner.WellFormed D Δ Γ Α true at hwf
    obtain ⟨v', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hkept', hR'⟩ :=
      ih hΛ htoInner hwf hHL hAD hvalid.2 hallτ' hinner (by
        simp only [Value.workR_m265A] at hsize
        omega) (by simpa only [Value.resTrueCount] using hk) hRin
    exact ⟨v', .fakeMutLoanDeadLeft rfl hdead hsubV,
      hto', hwf',
      by
        simp only [Value.workR_m265A] at hwork' ⊢
        omega, hvalid',
      fun Alpha hdead => hclean' Alpha hdead,
      by simp only [Value.resTrueCount] at hk ⊢; omega,
        ⟨fun _ _ _ hle hl hΑ hv => hkept'.1 hle hl hΑ hv, fun r hr => hkept'.2.1 r hr,
          fun hd => hkept'.2.2.1 hd, .of_unwrapSole rfl hkept'.2.2.2⟩, hR'⟩
  case litUntagged | litHidden | var | tuple | mutBorrow | adt | cons | deadMutBorrow
      | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *
  case resLoanReserved | resBorrowReserved | activatedResLoan | activatedResBorrow
      | cyclicResBorrow =>
    intros
    rename_i htype
    cases htype
  case resLoanVisible =>
    intro ℓ a₀ a p current b₀ b f ts hv htype
    subst hv
    injection htype with hb hf
    simp only [BC.LftVar.monadLift_inj] at hb
    rw [eq_comm] at hb
    subst hb
    subst hf
    have hseq := hwf.2.2.2.2.2.2.1.snoc hinner.toSubtype
    have hh := hwf.2.2.2.2.2.2.2.1 rfl
    have hs : Subtype D Δ Γ Α Λ
        (.resLoan false ℓ a₀ a p current true b₀ b f ts)
        (.resLoan false ℓ a₀ a p current false b₀ b f (ts ++ [τ'])) :=
      .resLoan rfl rfl (.refl) (.refl) (.refl)
        (.refl rfl)
        (List.prefix_append _ _) hseq (fun _ => hh.1) (fun _ => hh.2.2)
        (fun _ => hh.2.1) (fun _ => hdead)
    refine ⟨_, hs, ?_, (hwf.subtype hD hs hHL), ?_, ?_, fun _ _ => Nat.le_refl _,
      Nat.le_refl _, ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_sole rfl rfl (.refl _)⟩,
      .resLoan_m266A (hR.of_child_m265A (e := .loan) rfl)⟩
    · simp only [Value.toBC, latestFuture_append_one]
    · simp only [Value.workR_m265A, twListR_append_one_m265A]
      omega
    · refine ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1,
        hvalid.2.2.2.2.1, hvalid.2.2.2.2.2.1, hvalid.2.2.2.2.2.2.1, ?_⟩
      intro σ hσ
      rcases List.mem_append.mp hσ with hσ | hσ
      · exact hvalid.2.2.2.2.2.2.2 σ hσ
      · exact List.mem_singleton.mp hσ ▸ hallτ'
  case cyclicResLoanVisible =>
    intro ℓ Α_c b₀ b f ts current hv htype
    subst hv
    injection htype with hb hf
    simp only [BC.LftVar.monadLift_eq_some_free] at hb
    rw [eq_comm] at hb
    subst hb
    subst hf
    have hseq := hwf.2.2.1.snoc hinner.toSubtype
    have hs : Subtype D Δ Γ Α Λ
        (.cyclicResLoan true ℓ Α_c b₀ b f ts current)
        (.cyclicResLoan false ℓ Α_c b₀ b f (ts ++ [τ']) current) :=
      .cyclicResLoan rfl rfl (.refl) (List.prefix_append _ _) hseq (fun _ => hdead)
    refine ⟨_, hs, ?_, (hwf.subtype hD hs hHL), ?_, ?_, fun _ _ => Nat.le_refl _,
      Nat.le_refl _, ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_sole rfl rfl (.refl _)⟩,
      .cyclicResLoan_m266A (hR.of_child_m265A (e := .loan) rfl)⟩
    · simp only [Value.toBC, latestFuture_append_one]
    · simp only [Value.workR_m265A, twListR_append_one_m265A]
      omega
    · refine ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1, hvalid.2.2.2.2.1, ?_⟩
      intro σ hσ
      rcases List.mem_append.mp hσ with hσ | hσ
      · exact hvalid.2.2.2.2.2 σ hσ
      · exact List.mem_singleton.mp hσ ▸ hallτ'

end BorrowCheck.LLBCA
