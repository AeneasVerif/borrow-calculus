module

public import BorrowCheck.LLBCA.Proofs.Typing.RealizedCases266B

/-!
# The realized transport core, case group C: borrows and shared loans (round m266A)

`reports/bc3-wA-m266.md`. Twins of the cases `mutBorrow`, `shrBorrow`, `shrLoan`, `shrLoanDeadLeft`,
`shrLoanSubsumed` of the step part of `key` in `transportSubtypeBackwardCoreHKeptF`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck
open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- Case `mutBorrow` (twin of `:2336`). -/
theorem KeyStepR_m265A.mutBorrowCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .mutBorrow α τ_p τ_c) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.mutBorrow β τ'_p τ'_c))
    (hα : BC.LftGe Γ α β) (hpromise : BC.SubtypeTF D Δ.toBC Γ ∅ τ'_p τ_p)
    (hcurrent : BC.SubtypeTF D Δ.toBC Γ (BC.LftSet.filterLe Γ α Α) τ_c τ'_c)
    (hwpR : BC.Ty.WellFormed D Δ.toBC τ'_p)
    (hsize : v.workR_m265A + twR_m265A (.mutBorrow β τ'_p τ'_c) < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.mutBorrow β τ'_p τ'_c) := by
  have hsubTF : BC.SubtypeTF D Δ.toBC Γ Α (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) :=
    .mutBorrow rfl rfl hα hpromise hcurrent hwpR
  have hsubBC := hsubTF.toSubtype
  have hwfτ : BC.Ty.WellFormedL D Δ.toBC v.toBC := hwf.toBC
  rw [hto] at hwfτ
  have hwfτ' : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow β τ'_p τ'_c) :=
    (BC.Subtype.wellFormedL_compat hD hsubBC (hto ▸ (hwf.weak hD).toBC_closed)).1.mp hwfτ
  have hwfτ'C : BC.Ty.WellFormed D Δ.toBC (.mutBorrow β τ'_p τ'_c) :=
    hsubBC.wf_fwd hD (hto ▸ (hwf.weak hD).toBCWF)
  have hwfC : BC.Ty.WellFormedL D Δ.toBC τ_c := (BC.Ty.WellFormedL.mutBorrow_iff.mp hwfτ).2.2
  have hwfP' : BC.Ty.WellFormedL D Δ.toBC τ'_p := (BC.Ty.WellFormedL.mutBorrow_iff.mp hwfτ').2.1
  have hβ := (sizeOf_le_coe_m266A β).2
  have htw0 := twR_ge_size_m266A (.mutBorrow (BC.LftVar.ofOpt β) τ'_p τ'_c)
  simp only [BC.Ty.mutBorrow.sizeOf_spec] at htw0
  have htw1 : twR_m265A τ'_c + (sizeOf β + sizeOf τ'_p) ≤
      twR_m265A (.mutBorrow (BC.LftVar.ofOpt β) τ'_p τ'_c) :=
    twR_add_m266A (d := sizeOf (BC.LftVar.ofOpt β) + sizeOf τ'_p)
      (by simp only [BC.Ty.mutBorrow.sizeOf_spec]; omega) (by omega)
  have htw2 : twR_m265A τ'_p + twR_m265A τ'_c + sizeOf β ≤
      twR_m265A (.mutBorrow (BC.LftVar.ofOpt β) τ'_p τ'_c) :=
    twR_add2_m266A (d := sizeOf (BC.LftVar.ofOpt β))
      (by simp only [BC.Ty.mutBorrow.sizeOf_spec]; omega) (by omega)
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
    intro ℓ α₀ a p₀ ts β₀ b fpin f hv he
    subst hv
    injection he with ha hp hc
    simp only [BC.LftVar.monadLift_inj] at ha
    rw [eq_comm] at ha
    subst ha
    subst hp
    subst hc
    obtain ⟨hstep, he', hw', hv', hcount⟩ :=
      materializeReservedBorrowMutable hD hwf hHL hvalid
        (hwf.2.2.2.1 rfl) hα
        (hcurrent.toSubtype.retarget_alpha (BC.AlphaRetarget.filterLe_le hwf.2.1))
        hpromise.toSubtype hallτ'
    refine ⟨_, hstep, he', hw', ?_, hv', fun Alpha _ => (hcount Alpha).le,
      by simp only [Value.resTrueCount, Nat.zero_le],
        ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_leaf rfl⟩,
      by ar_leaf_m266A⟩
    simp only [Value.workR_m265A, twListR_append_one_m265A, Bool.false_eq_true, ↓reduceIte,
      BC.LftVar.monadLift_eq_ofOpt]
    omega
  case cyclicMutLoanVisible =>
    intros
    rename_i hv htype
    simp at htype
  case cyclicMutBorrow =>
    intros
    rename_i hv htype
    injection htype with hαeq hpeq hceq
    simp only [BC.LftVar.monadLift_inj] at hαeq
    rw [eq_comm] at hαeq
    subst hαeq
    subst hpeq
    subst hceq
    subst hv
    have hsubP : BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p := hpromise.toSubtype
    have hsubC : BC.Subtype D Δ.toBC Γ ∅ τ_c τ'_c :=
      (hcurrent.retarget_alpha (alphaRetarget_filterLe_dead_m266A hwf.2.1)).toSubtype
    refine ⟨.cyclicMutBorrow _ _ β _ τ'_p _ τ'_c _,
      .cyclicMutBorrow rfl rfl hα hsubP hsubC, (by simp only [Value.toBC,
          BC.LftVar.monadLift_eq_ofOpt]),
      (hwf.subtype hD (Subtype.cyclicMutBorrow (Λ := Λ) rfl rfl hα hsubP hsubC) hHL), ?_,
      ⟨(by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid.2.1, hvalid.2.2.1,
          (by have h := hallτ'; avl_simp_m266A at h; exact h.2.1),
          hvalid.2.2.2.2.1, (by have h := hallτ'; avl_simp_m266A at h; exact h.2.2),
        hvalid.2.2.2.2.2.2⟩,
      fun _ _ => Nat.le_refl _, Nat.le_refl _,
        ⟨fun _ _ _ _ _ _ h => by
            simp only [Value.FoldsOk] at h ⊢
            exact h.change_alpha_inside,
          fun _ h => h, Value.ACKept.refl _, .of_sole rfl rfl (.refl _)⟩,
      hR.of_children_m265A (fun e x hx => by
          cases e with
          | cycle => exact hx
          | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hx)
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)⟩
    simp only [Value.workR_m265A, BC.LftVar.monadLift_eq_ofOpt]
    omega
  case pinnedMutBorrow =>
    intros
    rename_i hv htype
    injection htype with hαeq hpeq hceq
    simp only [BC.LftVar.monadLift_inj] at hαeq
    rw [eq_comm] at hαeq
    subst hαeq
    subst hpeq
    subst hceq
    subst hv
    have hsubP : BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p := hpromise.toSubtype
    have hsubC : BC.Subtype D Δ.toBC Γ ∅ τ_c τ'_c :=
      (hcurrent.retarget_alpha
        (alphaRetarget_filterLe_dead_m266A hwf.2.2.2.2.2.2)).toSubtype
    refine ⟨.pinnedMutBorrow _ _ β _ τ'_p τ'_c _,
      .pinnedMutBorrow rfl rfl hα hsubP hsubC, (by simp only [Value.toBC,
          BC.LftVar.monadLift_eq_ofOpt]),
      (hwf.subtype hD (Subtype.pinnedMutBorrow (Λ := Λ) rfl rfl hα hsubP hsubC) hHL),
      ?_,
      ⟨hvalid.1, (by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid.2.2.1,
        (by have h := hallτ'; avl_simp_m266A at h; exact h.2.1),
        (by have h := hallτ'; avl_simp_m266A at h; exact h.2.2),
        hvalid.2.2.2.2.2⟩,
      fun _ _ => Nat.le_refl _, Nat.le_refl _,
        ⟨fun _ _ _ _ _ _ h => by
            simp only [Value.FoldsOk] at h ⊢
            exact h.change_alpha_inside,
          fun _ h => h, Value.ACKept.refl _, .of_sole rfl rfl (.refl _)⟩,
      .pinnedMutBorrow_m266A (hR.of_child_m265A (e := .deref) rfl)⟩
    simp only [Value.workR_m265A, BC.LftVar.monadLift_eq_ofOpt]
    omega
  case cyclicResBorrow =>
    intro ℓ Α_c β₀ γ τ_fpin τ_f τ_base τs hv htype
    subst hv
    injection htype with hγ hf hc
    simp only [BC.LftVar.monadLift_inj] at hγ
    rw [eq_comm] at hγ
    subst hγ
    subst hf
    subst hc
    have hcur0 : BC.Subtype D Δ.toBC Γ (BC.LftSet.filterLe Γ (some β₀) Α)
        (latestFuture τ_base τs) τ'_c :=
      (hcurrent.retarget_alpha (BC.AlphaRetarget.filterLe_le hwf.1)).toSubtype
    have hseq := hwf.2.2.2.2.1.snoc hcur0
    have hstep : Subtype D Δ Γ Α Λ
        (.cyclicResBorrow ℓ Α_c β₀ γ τ_fpin τ_p τ_base τs)
        (.cyclicResBorrow ℓ Α_c β₀ β τ_fpin τ'_p τ_base (τs ++ [τ'_c])) :=
      .cyclicResBorrow rfl rfl hα (List.prefix_append _ _) hpromise.toSubtype hseq
    refine ⟨_, hstep, ?_, (hwf.subtype hD hstep hHL), ?_,
      ⟨hvalid.1, (by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid.2.2.1,
          hvalid.2.2.2.1, (by have h := hallτ'; avl_simp_m266A at h; exact h.2.1),
        hvalid.2.2.2.2.2.1, ?_⟩,
      fun _ _ => Nat.le_refl _, Nat.le_refl _,
        ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_leaf rfl⟩, by ar_leaf_m266A⟩
    · simp only [Value.toBC, latestFuture_append_one]
    · simp only [Value.workR_m265A, twListR_append_one_m265A, BC.LftVar.monadLift_eq_ofOpt]
      omega
    · intro σ hσ
      rcases List.mem_append.mp hσ with hσ | hσ
      · exact hvalid.2.2.2.2.2.2 σ hσ
      · exact List.mem_singleton.mp hσ ▸
          (by have h := hallτ'; avl_simp_m266A at h; exact h.2.2)
  case mutBorrow =>
    intros
    rename_i hv htoInner htype
    revert htoInner
    injection htype
    subst_lft_m266A
    intro htoInner
    rename_i ℓ α₀ α τ_p_0 τ_p v_c τ_c
    have hΛInner : v_c.loanSet ⊆ Λ := by
      intro k hk
      exact hΛ (by
        rw [Value.loanSet_mutBorrow]
        exact Finset.mem_insert_of_mem hk)
    obtain ⟨v', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hkept', hR'⟩ :=
      ih (Λ := insert ℓ Λ)
        (Finset.Subset.trans hΛInner (Finset.subset_insert ℓ Λ))
        htoInner hwf.2.2.2.1 hHL hAD hvalid.2.2.2.2
        (by have h := hallτ'; avl_simp_m266A at h; exact h.2.2)
        (hcurrent.retarget_alpha (BC.AlphaRetarget.filterLe_le hwf.1)) (by
          simp only [Value.workR_m265A, BC.LftVar.monadLift_eq_ofOpt] at hsize
          omega) (by simpa only [Value.resTrueCount] using hk)
        (hR.of_child_m265A (e := .deref) rfl)
    have hcompat : BC.Compat D τ_c τ_p := htoInner ▸ hwf.2.1
    have hcompat' : BC.Compat D τ'_c τ'_p :=
      BC.Compat.trans
        (BC.Compat.symm (hcurrent.toSubtype.toCompatRec hD hwfC))
        (BC.Compat.trans hcompat
          (BC.Compat.symm (hpromise.toSubtype.toCompatRec hD hwfP')))
    exact ⟨.mutBorrow ℓ α₀ β τ_p_0 τ'_p v',
      .mutBorrow rfl rfl hα hpromise.toSubtype hsubV,
      (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']),
      ⟨BC.LftLe.trans hα hwf.1,
        (by simpa only [CompatType, hto'] using hcompat'),
        hpromise.toSubtype.trans hwf.2.2.1, hwf',
        (BC.Ty.WellFormed.mutBorrow_iff.mp hwfτ'C).2.1⟩,
      by
        simp only [Value.workR_m265A, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
        omega,
      ⟨hvalid.1, (by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid.2.2.1,
        (by have h := hallτ'; avl_simp_m266A at h; exact h.2.1), hvalid'⟩,
      fun Alpha hdead => by
        have h := hclean' Alpha hdead
        simp only [Value.hardCount]
        omega,
      by simpa only [Value.resTrueCount] using hrc',
      ⟨fun _ _ _ hle hl _ hv => hkept'.1.apply_inside hle hl hv, fun r hr => hkept'.2.1 r hr,
          fun hd => ⟨(hkept'.2.2.1 hd).1,
            fun hc => ⟨(hkept'.2.2.1 hc.1).1, (hkept'.2.2.1 hd).2 hc.2⟩⟩,
          Value.FoldFieldsKeptV.of_sole rfl rfl hkept'.2.2.2⟩,
      .mutBorrow_m266A hR'⟩
  case deadMutBorrow =>
    intros
    rename_i hv htype
    injection htype
    subst_lft_m266A
    rename_i α₁ τ_p_0 τ_p τ_c_0 τ_c v?
    have hcurrent :=
      hcurrent.retarget_alpha
        (alphaRetarget_filterLe_dead_m266A (Value.WellFormed.deadMutBorrow_iff.mp hwf).2.1)
    cases v? with
    | none =>
        exact ⟨.deadMutBorrow β _ τ'_p _ τ'_c none,
          .deadMutBorrow rfl rfl hα hpromise.toSubtype hcurrent.toSubtype,
          (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]),
          hwf.subtype hD (Subtype.deadMutBorrow (Λ := Λ) rfl rfl hα
            hpromise.toSubtype hcurrent.toSubtype) hHL,
          by
            simp only [Value.workR_m265A, BC.LftVar.monadLift_eq_ofOpt]
            omega,
          ⟨(by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid.2.1,
            (by have h := hallτ'; avl_simp_m266A at h; exact h.2.1), hvalid.2.2.2.1,
            (by have h := hallτ'; avl_simp_m266A at h; exact h.2.2)⟩,
          fun _ _ => Nat.zero_le _,
          by simp only [Value.resTrueCount, Nat.zero_le],
            ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_leaf rfl⟩,
          by ar_leaf_m266A⟩
    | some w =>
        exact ⟨.deadMutBorrow β _ τ'_p _ τ'_c (some w),
          .deadMutBorrow rfl rfl hα hpromise.toSubtype hcurrent.toSubtype,
          (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]),
          hwf.subtype hD (Subtype.deadMutBorrow (Λ := Λ) rfl rfl hα
            hpromise.toSubtype hcurrent.toSubtype) hHL,
          by
            simp only [Value.workR_m265A, BC.LftVar.monadLift_eq_ofOpt]
            omega,
          ⟨(by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid.2.1,
            (by have h := hallτ'; avl_simp_m266A at h; exact h.2.1), hvalid.2.2.2.1,
            (by have h := hallτ'; avl_simp_m266A at h; exact h.2.2), hvalid.2.2.2.2.2⟩,
          fun _ _ => by simp only [Value.hardCount, le_refl],
          Nat.le_refl _, ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_sole rfl rfl (.refl _)⟩,
          .deadMutBorrow_m266A (hR.of_child_m265A (e := .bot) rfl)⟩
  case var | litUntagged | litHidden | mutLoanVisible | virtualMutLoan | shrBorrow
      | deadShrBorrow | bot | adt =>
    intros
    rename_i hv htype
    simp at htype
  case tuple =>
    intros
    rename_i hv htype _ _
    simp at htype
  case fakeMutLoan | shrLoanVisible | box =>
    intros
    rename_i hv _ htype
    simp at htype
  case cons =>
    intros
    rename_i hv _ _ htype
    simp at htype
  case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
      | activatedResBorrow | cyclicResLoanVisible =>
    intros
    rename_i htype
    cases htype

/-- Case `shrBorrow` (twin of `:2666`). -/
theorem KeyStepR_m265A.shrBorrowCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    {α β : Option Lifetime} {τ_inner τ'_inner : BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .shrBorrow α τ_inner) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.shrBorrow β τ'_inner))
    (hα : BC.LftGe Γ α β) (hshared : BC.SharedSubtype D Δ.toBC Γ τ_inner τ'_inner)
    (hsize : v.workR_m265A + twR_m265A (.shrBorrow β τ'_inner) < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.shrBorrow β τ'_inner) := by
  have hsubTF : BC.SubtypeTF D Δ.toBC Γ Α (.shrBorrow α τ_inner) (.shrBorrow β τ'_inner) :=
    .shrBorrow rfl rfl hα hshared
  have hsubBC := hsubTF.toSubtype
  have hwfτ'C : BC.Ty.WellFormed D Δ.toBC (.shrBorrow β τ'_inner) :=
    hsubBC.wf_fwd hD (hto ▸ (hwf.weak hD).toBCWF)
  have hβ := (sizeOf_le_coe_m266A β).2
  have htw0 := twR_ge_size_m266A (.shrBorrow (BC.LftVar.ofOpt β) τ'_inner)
  simp only [BC.Ty.shrBorrow.sizeOf_spec] at htw0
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
  case cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow =>
    intros
    rename_i hv htype
    simp at htype
  case shrBorrow =>
    intros
    rename_i hv htype
    injection htype
    subst_lft_m266A
    rename_i ℓ α₀ τ₀ α τ_inner
    exact ⟨.shrBorrow ℓ α₀ τ₀ β τ'_inner,
      .shrBorrow rfl rfl hα hshared,
      (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]),
      ⟨BC.LftLe.trans hα hwf.1,
        BC.SubtypeM.trans hwf.2.1 hshared,
        hwf.2.2.1, (BC.Ty.WellFormed.shrBorrow_iff.mp hwfτ'C).1⟩,
      by
        simp only [Value.workR_m265A, BC.LftVar.monadLift_eq_ofOpt]
        omega,
      ⟨hvalid.1, hvalid.2.1, (by have h := hallτ'; avl_simp_m266A at h; exact h.1),
        (by have h := hallτ'; avl_simp_m266A at h; exact h.2)⟩,
      fun _ _ => Nat.le_refl _, Nat.le_refl _,
        ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_leaf rfl⟩, by ar_leaf_m266A⟩
  case deadShrBorrow =>
    intros
    rename_i hv htype
    injection htype
    subst_lft_m266A
    rename_i α₁ τ₀ τ_b v?
    cases v? with
    | none =>
        exact ⟨.deadShrBorrow β _ τ'_inner none, .deadShrBorrow rfl rfl hα hshared,
          (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]),
          hwf.subtype hD (Subtype.deadShrBorrow (Λ := Λ) rfl rfl hα hshared) hHL,
          by
            simp only [Value.workR_m265A, BC.LftVar.monadLift_eq_ofOpt]
            omega,
          ⟨(by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid.2.1,
            (by have h := hallτ'; avl_simp_m266A at h; exact h.2)⟩,
          fun _ _ => Nat.zero_le _,
          by simp only [Value.resTrueCount, le_refl],
            ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_leaf rfl⟩,
          by ar_leaf_m266A⟩
    | some w =>
        exact ⟨.deadShrBorrow β _ τ'_inner (some w), .deadShrBorrow rfl rfl hα hshared,
          (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]),
          hwf.subtype hD (Subtype.deadShrBorrow (Λ := Λ) rfl rfl hα hshared) hHL,
          by
            simp only [Value.workR_m265A, BC.LftVar.monadLift_eq_ofOpt]
            omega,
          ⟨(by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid.2.1,
            (by have h := hallτ'; avl_simp_m266A at h; exact h.2), hvalid.2.2.2⟩,
          fun _ _ => by simp only [Value.hardCount, le_refl],
          by simp only [Value.resTrueCount, le_refl],
            ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_sole rfl rfl (.refl _)⟩,
          .deadShrBorrow_m266A (hR.of_child_m265A (e := .bot) rfl)⟩
  case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
      | deadMutBorrow | virtualMutLoan | fakeMutLoan | shrLoanVisible | box | bot =>
    intros
    simp only [reduceCtorEq] at *
  case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
      | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
    intros
    rename_i htype
    cases htype

/-- Case `shrLoan` (twin of `:3362`). -/
theorem KeyStepR_m265A.shrLoanCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    {α β : Option Lifetime} {τ_inner τ'_inner : BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .shrLoan α τ_inner) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.shrLoan β τ'_inner))
    (hα : BC.LftLe Γ α β) (hinner : BC.SubtypeTF D Δ.toBC Γ (insert β Α) τ_inner τ'_inner)
    (hsize : v.workR_m265A + twR_m265A (.shrLoan β τ'_inner) < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.shrLoan β τ'_inner) := by
  have hsubTF : BC.SubtypeTF D Δ.toBC Γ Α (.shrLoan α τ_inner) (.shrLoan β τ'_inner) :=
    .shrLoan rfl rfl hα hinner
  have hβ := (sizeOf_le_coe_m266A β).2
  have htw1 : twR_m265A τ'_inner + (sizeOf β + 1) ≤
      twR_m265A (.shrLoan (BC.LftVar.ofOpt β) τ'_inner) :=
    twR_add_m266A (d := sizeOf (BC.LftVar.ofOpt β) + 1)
      (by simp only [BC.Ty.shrLoan.sizeOf_spec]; omega) (by omega)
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
  case cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow =>
    intros
    rename_i hv htype
    simp at htype
  case shrLoanVisible =>
    intros
    rename_i hv htoInner htype
    revert htoInner
    injection htype
    subst_lft_m266A
    intro htoInner
    rename_i ℓ α v_inner τ_inner
    have hRin : v_inner.ActRealized0_m257I := hR.of_child_m265A (e := .loan) rfl
    obtain ⟨-, hwf⟩ := hwf
    have hΛInner : v_inner.loanSet ⊆ Λ := by
      intro k hk
      exact hΛ (by
        rw [Value.loanSet_shrLoan]
        exact Finset.mem_insert_of_mem hk)
    obtain ⟨v', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hkept', hR'⟩ :=
      ih (Λ := insert ℓ Λ)
        (Finset.Subset.trans hΛInner (Finset.subset_insert ℓ Λ))
        htoInner
        (hwf.relax_alpha (fun γ hγ => by
          rcases Finset.mem_insert.mp hγ with rfl | hγ
          · exact ⟨β, Finset.mem_insert_self _ _,
              by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hα⟩
          · exact ⟨γ, Finset.mem_insert_of_mem hγ, BC.LftLe.refl⟩) hHL)
        hHL hAD hvalid.2 (by have h := hallτ'; avl_simp_m266A at h; exact h.2) hinner (by
          simp only [Value.workR_m265A, BC.LftVar.monadLift_eq_ofOpt] at hsize
          omega) (by simpa only [Value.resTrueCount] using hk) hRin
    exact ⟨.shrLoan true ℓ β v',
      .shrLoan rfl rfl hα (fun h => by simp at h)
        (by simpa using hsubV),
      (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), ⟨by simp, hwf'⟩,
      by
        simp only [Value.workR_m265A, BC.LftVar.monadLift_eq_ofOpt] at hwork' ⊢
        omega, ⟨(by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid'⟩,
      fun Alpha hdead => hclean' Alpha hdead,
      by simp only [Value.resTrueCount] at hk ⊢; omega,
      ⟨fun _ _ _ hle hl hΑ hv => hkept'.1 hle hl (BC.LftSet.cover_ite_insert (vis := true) hΑ)
        (Value.FoldsOk.change_alpha (v := v_inner) (Α := insert α _) hv (fun b hb => by
            rcases Finset.mem_insert.mp hb with rfl | hb
            · exact Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, hle.lftLe
                (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hα)⟩)
            · exact Or.inr (Or.inr ⟨b, Finset.mem_insert_of_mem hb, BC.LftLe.reflOld rfl⟩))
          fun η hη => hl η (hHL η hη)), fun r hr => hkept'.2.1 r hr, hkept'.2.2.1,
            Value.FoldFieldsKeptV.of_sole rfl rfl hkept'.2.2.2⟩,
      .shrLoan_m266A hR'⟩
  case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
      | deadMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *
  case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
      | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
    intros
    rename_i htype
    cases htype

/-- Case `shrLoanDeadLeft` (twin of `:4216`). -/
theorem KeyStepR_m265A.shrLoanDeadLeftCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    {α : Option Lifetime} {τ_inner τ' : BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .shrLoan α τ_inner) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ')
    (hdead : BC.LftDead Γ α) (hinner : BC.SubtypeTF D Δ.toBC Γ Α τ_inner τ')
    (hsize : v.workR_m265A + twR_m265A τ' < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v τ' := by
  have hsubTF : BC.SubtypeTF D Δ.toBC Γ Α (.shrLoan α τ_inner) τ' :=
    .shrLoanDeadLeft rfl rfl hdead hinner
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
  case cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow =>
    intros
    rename_i hv htype
    simp at htype
  case shrLoanVisible =>
    intros
    rename_i hv htoInner htype
    revert htoInner
    injection htype
    subst_lft_m266A
    intro htoInner
    rename_i ℓ α v_inner τ_inner
    have hRin : v_inner.ActRealized0_m257I := hR.of_child_m265A (e := .loan) rfl
    obtain ⟨-, hwf⟩ := hwf
    have hΛInner : v_inner.loanSet ⊆ Λ := by
      intro k hk
      exact hΛ (by
        rw [Value.loanSet_shrLoan]
        exact Finset.mem_insert_of_mem hk)
    obtain ⟨v', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hkept', hR'⟩ :=
      ih (Λ := insert ℓ Λ)
        (Finset.Subset.trans hΛInner (Finset.subset_insert ℓ Λ))
        htoInner
        (hwf.change_alpha (fun γ hγ => by
          rcases Finset.mem_insert.mp hγ with rfl | hγ
          · exact Or.inl (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hdead)
          · exact Or.inr ⟨γ, hγ, BC.LftLe.refl⟩) hHL)
        hHL hAD hvalid.2 hallτ' hinner (by
          simp only [Value.workR_m265A] at hsize
          omega) (by simpa only [Value.resTrueCount] using hk) hRin
    exact ⟨v', .shrLoanDeadLeft rfl hdead hsubV,
      hto', hwf',
      by
        simp only [Value.workR_m265A] at hwork' ⊢
        omega, hvalid',
      fun Alpha hdead => hclean' Alpha hdead,
      by simp only [Value.resTrueCount] at hk ⊢; omega,
      ⟨fun _ _ _ hle hl hΑ hv => hkept'.1 hle hl hΑ
        (Value.FoldsOk.change_alpha (v := v_inner) (Α := insert α _) hv (fun b hb => by
            rcases Finset.mem_insert.mp hb with rfl | hb
            · exact Or.inr (Or.inl (hle.lftDead
                (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hdead)))
            · exact Or.inr (Or.inr ⟨b, hb, BC.LftLe.reflOld rfl⟩))
          fun η hη => hl η (hHL η hη)), fun r hr => hkept'.2.1 r hr, hkept'.2.2.1,
            Value.FoldFieldsKeptV.of_unwrapSole rfl hkept'.2.2.2⟩,
      hR'⟩
  case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
      | deadMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *
  case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
      | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
    intros
    rename_i htype
    cases htype

/-- Case `shrLoanSubsumed` (twin of `:4340`). -/
theorem KeyStepR_m265A.shrLoanSubsumedCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (hl : ∀ α, BC.LftLive Γ' α → BC.LftLive Γh α)
    (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    {α β : Option Lifetime} {τ_inner τ' : BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .shrLoan α τ_inner) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ')
    (hmem : β ∈ Α) (hle : BC.LftLe Γ α β) (hinner : BC.SubtypeTF D Δ.toBC Γ Α τ_inner τ')
    (hsize : v.workR_m265A + twR_m265A τ' < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v τ' := by
  have hsubTF : BC.SubtypeTF D Δ.toBC Γ Α (.shrLoan α τ_inner) τ' :=
    .shrLoanSubsumed rfl rfl hmem hle hinner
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
  case shrLoanVisible =>
    intros
    rename_i hv htoInner htype
    revert htoInner
    injection htype
    subst_lft_m266A
    intro htoInner
    rename_i ℓ α₁ v_inner τ₁
    have hRin : v_inner.ActRealized0_m257I := hR.of_child_m265A (e := .loan) rfl
    obtain ⟨-, hwf⟩ := hwf
    have hΛInner : v_inner.loanSet ⊆ insert ℓ Λ := by
      intro k hk
      exact Finset.mem_insert_of_mem (hΛ (by
        rw [Value.loanSet_shrLoan]
        exact Finset.mem_insert_of_mem hk))
    obtain ⟨v', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hkept', hR'⟩ :=
      ih (Λ := insert ℓ Λ) hΛInner
        htoInner
        (hwf.relax_alpha (fun γ hγ => by
          rcases Finset.mem_insert.mp hγ with rfl | hγ
          · exact ⟨β, hmem, by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hle⟩
          · exact ⟨γ, hγ, BC.LftLe.refl⟩) hHL)
        hHL hAD hvalid.2 hallτ' hinner (by
          simp only [Value.workR_m265A] at hsize
          omega) (by simpa only [Value.resTrueCount] using hk) hRin
    refine ⟨.shrLoan false ℓ α₁ v',
      .shrLoan rfl rfl (BC.LftLe.refl)
        (fun _ => Or.inr ⟨β, hmem, hle⟩) (by simpa using hsubV),
      (by simpa only [Value.toBC] using hto'),
      ⟨fun _ => hiddenJustify rfl (Or.inr ⟨β, hmem, hle⟩), hwf'⟩, ?_,
      ⟨liveOptH_mono hl hvalid.1, hvalid'⟩,
      fun Alpha hdead => by
        simpa only [Value.hardCount] using hclean' Alpha hdead,
      by simp only [Value.resTrueCount] at hk ⊢; omega,
      ⟨fun _ _ _ hle' hl hΑ hv => hkept'.1 hle' hl hΑ
        (Value.FoldsOk.change_alpha (v := v_inner) (Α := insert α₁ _) hv (fun b hb => by
            rcases Finset.mem_insert.mp hb with rfl | hb
            · have hb' := hle'.lftLe hle
              rcases hΑ β hmem with hin | hd | ⟨γ, hγ, hγle⟩
              · exact Or.inl hin
              · exact Or.inr (Or.inl (BC.LftDead.leDead hd hb'))
              · exact Or.inr (Or.inr ⟨γ, hγ, BC.LftLe.trans hb' hγle⟩)
            · exact Or.inr (Or.inr ⟨b, hb, BC.LftLe.reflOld rfl⟩))
          fun η hη => hl η (hHL η hη)), fun r hr => hkept'.2.1 r hr, hkept'.2.2.1,
            Value.FoldFieldsKeptV.of_sole rfl rfl hkept'.2.2.2⟩,
      .shrLoan_m266A hR'⟩
    simp only [Value.workR_m265A] at hwork' ⊢
    omega
  case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
      | deadMutBorrow | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow
      | fakeMutLoan | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *
  case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
      | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
    intros
    rename_i htype
    cases htype

end BorrowCheck.LLBCA
