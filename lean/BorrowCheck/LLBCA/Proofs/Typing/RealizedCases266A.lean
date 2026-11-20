module

public import BorrowCheck.LLBCA.Proofs.Typing.RealizedKit266

/-!
# The realized transport core, case group A: literal, symbolic, conditional, bottom, the `…Right`
# loan wrappers, the dead-right borrows, function pointers (round m266A)

`reports/bc3-wA-m266.md`. Each lemma is the twin of one BC-rule case of the step part of `key` in
`transportSubtypeBackwardCoreHKeptF` (`Typing/TransportLiveSubtypeBackward.lean`), with the measure
`Value.workR_m265A` / `twR_m265A` and `Value.ActRealized0_m257I` in and out.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck
open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- Case `refl` (twin of `:1486`). -/
theorem KeyStepR_m265A.reflCase {Δ : TyVarCtx} {Γ' Γh : LftCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value} {τ : BC.Ty}
    (hto : v.toBC = τ) (hwf : v.WellFormed D Δ Γ Α true) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v τ :=
  ⟨v, .refl rfl, hto, hwf, Nat.le_add_right _ _, hvalid, fun _ _ => Nat.le_refl _, Nat.le_refl _,
    ⟨Value.FoldsKept.refl _, fun _ h => h, Value.ACKept.refl _, Value.FoldFieldsKeptV.refl _⟩, hR⟩

/-- The local helper `symbolicLeft` (twin of `:1182`): the source's BC type is symbolic, the step
    starts from its literal annotation. -/
theorem KeyStepR_m265A.symbolicLeftCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value} {s : SymbolicId}
    {l : BC.Literal.Ty} {τ' : BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .symbolic s l) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ')
    (hcont : BC.SubtypeTF D Δ.toBC Γ Α (.lit l) τ')
    (hsize : v.workR_m265A + twR_m265A τ' < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v τ' := by
  apply ih.cases_m266A hD hΛ hto hwf hHL hAD hvalid hallτ' (.symbolicLeft rfl hcont) hsize hk hR id
  case fnPtr =>
    intro _ _ _ _ hv he
    subst hv
    exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
  case litVisible =>
    intro s' lv hv he
    subst hv
    cases he
    obtain ⟨out, hs, he, hw, hwork, hlive, hcount, hrc, hkept, hR'⟩ :=
      ih (v := .lit (some (s, false)) lv) (Λ := Λ)
        (by simp [Value.loanSet, Value.loans])
        (by simp only [Value.toBC]) trivial
        (fun η hη => by simp [Value.hidden] at hη) trivial trivial hallτ' hcont (by
          simp [Value.workR_m265A] at hsize ⊢
          omega) (by simp only [Value.resTrueCount]; omega) (by ar_leaf_m266A)
    refine ⟨out, .transRule (.symbolicElim rfl rfl)
      (by simpa [Value.loanSet, Value.loans] using hs),
      he, hw, ?_, hlive, ?_, by simpa only [Value.resTrueCount] using hrc,
      ⟨fun _ _ _ hle hl hΑ _ => hkept.1 hle hl hΑ trivial, fun r hr => hkept.2.1 r hr, hkept.2.2.1,
        Value.FoldFieldsKeptV.of_leafSource rfl hkept.2.2.2⟩, hR'⟩
    · simp [Value.workR_m265A] at hwork ⊢
      omega
    · intro Alpha hdead
      simpa only [Value.hardCount] using hcount Alpha hdead
  case tuple =>
    intro vs ts hv ht hlen hfields
    cases ht
  case litUntagged | litHidden | var | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan
      | shrLoanVisible | shrBorrow | deadShrBorrow | resLoanReserved | resLoanVisible
      | resBorrowReserved | resBorrowMutable | activatedResLoan | activatedResBorrow
      | cyclicResLoanVisible | cyclicResBorrow | box | bot | ifThenElseTrue | ifThenElseFalse =>
    intros
    rename_i he
    cases he

/-- Case `literalValue` (twin of `:1265`). -/
theorem KeyStepR_m265A.literalValueCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value} {actual : BC.Literal.Val}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .lit (.val actual)) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' actual.toType)
    (hsize : v.workR_m265A + twR_m265A actual.toType < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v actual.toType := by
  apply ih.cases_m266A hD hΛ hto hwf hHL hAD hvalid hallτ' (.literalValue rfl rfl) hsize hk hR id
  case fnPtr =>
    intro _ _ _ _ hv he
    subst hv
    exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
  case litUntagged =>
    intro lv hv he
    subst hv
    obtain rfl := Literal.singleton_inv_m266A (BC.Ty.lit.inj he).symm
    refine ⟨.lit none ⟨false, actual⟩, .literalValue rfl rfl, ?_,
      trivial, ?_, trivial, fun _ _ => Nat.le_refl _, Nat.le_refl _,
        ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_leaf rfl⟩,
      by ar_leaf_m266A⟩
    · simp only [Value.toBC, Literal.toBC, BC.Literal.Val.toType]
    · simp [Value.workR_m265A]
  case litHidden =>
    intro s lv hv he
    subst hv
    obtain rfl := Literal.singleton_inv_m266A (BC.Ty.lit.inj he).symm
    refine ⟨.lit (some (s, false)) ⟨false, actual⟩,
      .symbolicSubtype rfl rfl (.literalValue rfl rfl), ?_,
      trivial, ?_, trivial, fun _ _ => Nat.le_refl _, Nat.le_refl _,
        ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_leaf rfl⟩,
      by ar_leaf_m266A⟩
    · simp only [Value.toBC, Literal.toBC, BC.Literal.Val.toType]
    · simp [Value.workR_m265A]
  case tuple =>
    intro vs ts hv ht hlen hfields
    cases ht
  case var | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan
      | shrLoanVisible | shrBorrow | deadShrBorrow | resLoanReserved | resLoanVisible
      | resBorrowReserved | resBorrowMutable | activatedResLoan | activatedResBorrow
      | cyclicResLoanVisible | cyclicResBorrow | box | bot | litVisible
      | ifThenElseTrue | ifThenElseFalse =>
    intros
    rename_i he
    cases he

/-- Case `symbolicSubtype` (twin of `:1334`). -/
theorem KeyStepR_m265A.symbolicSubtypeCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value} {s : SymbolicId}
    {l l' : BC.Literal.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .symbolic s l) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.symbolic s l'))
    (hinner : BC.SubtypeTF D Δ.toBC Γ Α (.lit l) (.lit l'))
    (hsize : v.workR_m265A + twR_m265A (.symbolic s l') < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.symbolic s l') := by
  apply ih.cases_m266A hD hΛ hto hwf hHL hAD hvalid hallτ' (.symbolicSubtype rfl rfl hinner)
    hsize hk hR id
  case fnPtr =>
    intro _ _ _ _ hv he
    subst hv
    exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
  case litVisible =>
    intro s' lv hv he
    subst hv
    cases he
    obtain ⟨lv', hs, htype, hsizeLit⟩ := Literal.materialize_tf_m266A (Λ := Λ) hinner
    refine ⟨.lit (some (_, true)) lv', .symbolicSubtype rfl rfl hs, ?_,
      trivial, ?_, trivial, fun _ _ => Nat.le_refl _, Nat.le_refl _,
        ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_leaf rfl⟩,
      by ar_leaf_m266A⟩
    · simp only [Value.toBC, htype]
    · simp only [Value.workR_m265A, hsizeLit]
      omega
  case tuple =>
    intro vs ts hv ht hlen hfields
    cases ht
  case litUntagged | litHidden | var | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan
      | shrLoanVisible | shrBorrow | deadShrBorrow | resLoanReserved | resLoanVisible
      | resBorrowReserved | resBorrowMutable | activatedResLoan | activatedResBorrow
      | cyclicResLoanVisible | cyclicResBorrow | box | bot | ifThenElseTrue | ifThenElseFalse =>
    intros
    rename_i he
    cases he

/-- Case `ifThenElse` (twin of `:1394`). -/
theorem KeyStepR_m265A.ifThenElseCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value} {s : SymbolicId}
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .ifThenElse s τ₀ τ₁) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.ifThenElse s τ'₀ τ'₁))
    (h₀ : BC.SubtypeTF D Δ.toBC Γ Α τ₀ τ'₀) (h₁ : BC.SubtypeTF D Δ.toBC Γ Α τ₁ τ'₁)
    (hsize : v.workR_m265A + twR_m265A (.ifThenElse s τ'₀ τ'₁) < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.ifThenElse s τ'₀ τ'₁) := by
  have hm₀ : twR_m265A τ'₀ + sizeOf τ'₁ ≤ twR_m265A (.ifThenElse s τ'₀ τ'₁) :=
    twR_add_m266A (d := sizeOf τ'₁ + 1) (by simp only [BC.Ty.ifThenElse.sizeOf_spec]; omega)
      (by omega)
  have hm₁ : twR_m265A τ'₁ + sizeOf τ'₀ ≤ twR_m265A (.ifThenElse s τ'₀ τ'₁) :=
    twR_add_m266A (d := sizeOf τ'₀ + 1) (by simp only [BC.Ty.ifThenElse.sizeOf_spec]; omega)
      (by omega)
  apply ih.cases_m266A hD hΛ hto hwf hHL hAD hvalid hallτ' (.ifThenElse rfl rfl h₀ h₁) hsize hk
    hR id
  case fnPtr =>
    intro _ _ _ _ hv he
    subst hv
    exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
  case ifThenElseTrue =>
    intro s inner τinner τ_i_0 τother hv htoInner he
    subst hv
    cases he
    have hΛinner : inner.loanSet ⊆ Λ := by
      simpa only [Value.loanSet, Value.loans] using hΛ
    obtain ⟨inner', hs, he', hw', hwork, hl', hcount, hrc, hkept, hR'⟩ :=
      ih hΛinner htoInner hwf.1 hHL hAD hvalid.1
        (by have h := hallτ'; avl_simp_m266A at h; exact h.1) h₀ (by
          simp only [Value.workR_m265A] at hsize
          omega) (by simpa only [Value.resTrueCount] using hk)
        (hR.of_child_m265A (e := .ifThenElse) rfl)
    refine ⟨.ifThenElse _ true inner' _ _, .ifThenElse rfl rfl hs h₁.toSubtype,
      ?_, (hwf.subtype hD (.ifThenElse rfl rfl hs h₁.toSubtype) hHL), ?_,
      ⟨hl', hvalid.2.1, (by have h := hallτ'; avl_simp_m266A at h; exact h.2)⟩, ?_,
      by simpa only [Value.resTrueCount] using hrc,
        ⟨fun _ _ _ hle hl hΑ hv => hkept.1 hle hl hΑ hv, fun r hr => hkept.2.1 r hr,
          fun hd => hkept.2.2.1 hd, .of_sole rfl rfl hkept.2.2.2⟩,
      .ifThenElse_m266A hR'⟩
    · simp only [Value.toBC, ↓reduceIte, he']
    · simp only [Value.workR_m265A] at hwork ⊢
      omega
    · intro Alpha hdead
      simpa only [Value.hardCount] using hcount Alpha hdead
  case ifThenElseFalse =>
    intro s inner τinner τ_i_0 τother hv htoInner he
    subst hv
    cases he
    have hΛinner : inner.loanSet ⊆ Λ := by
      simpa only [Value.loanSet, Value.loans] using hΛ
    obtain ⟨inner', hs, he', hw', hwork, hl', hcount, hrc, hkept, hR'⟩ :=
      ih hΛinner htoInner hwf.1 hHL hAD hvalid.1
        (by have h := hallτ'; avl_simp_m266A at h; exact h.2) h₁ (by
          simp only [Value.workR_m265A] at hsize
          omega) (by simpa only [Value.resTrueCount] using hk)
        (hR.of_child_m265A (e := .ifThenElse) rfl)
    refine ⟨.ifThenElse _ false inner' _ _, .ifThenElse rfl rfl hs h₀.toSubtype,
      ?_, (hwf.subtype hD (.ifThenElse rfl rfl hs h₀.toSubtype) hHL), ?_,
      ⟨hl', hvalid.2.1, (by have h := hallτ'; avl_simp_m266A at h; exact h.1)⟩, ?_,
      by simpa only [Value.resTrueCount] using hrc,
        ⟨fun _ _ _ hle hl hΑ hv => hkept.1 hle hl hΑ hv, fun r hr => hkept.2.1 r hr,
          fun hd => hkept.2.2.1 hd, .of_sole rfl rfl hkept.2.2.2⟩,
      .ifThenElse_m266A hR'⟩
    · simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, he']
    · simp only [Value.workR_m265A] at hwork ⊢
      omega
    · intro Alpha hdead
      simpa only [Value.hardCount] using hcount Alpha hdead
  case tuple =>
    intro vs ts hv ht hlen hfields
    cases ht
  case litUntagged | litHidden | var | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan
      | shrLoanVisible | shrBorrow | deadShrBorrow | resLoanReserved | resLoanVisible
      | resBorrowReserved | resBorrowMutable | activatedResLoan | activatedResBorrow
      | cyclicResLoanVisible | cyclicResBorrow | box | bot | litVisible =>
    intros
    rename_i he
    cases he

/-- Case `bot` (twin of `:2152`). -/
theorem KeyStepR_m265A.botCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} (hD : D.WellFormed)
    (hl : ∀ α, BC.LftLive Γ' α → BC.LftLive Γh α)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value} {τ τ_b : BC.Ty}
    (hto : v.toBC = τ) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hforget : BC.Forgettable D Δ.toBC Γ Α false τ) (hcompat : BC.Compat D τ_b τ)
    (hwbR : BC.Ty.WellFormed D Δ.toBC τ_b) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.bot τ_b) := by
  have hforgetV : Forgettable D Δ Γ Α false v :=
    transportForgettableBackward hD hwf (Value.AllValidLifetimesH.toValid hl hvalid)
      hto hforget hHL hAD
  have hwfb : BC.Ty.WellFormed D Δ.toBC τ_b := hwbR
  have htw := twR_ge_size_m266A (.bot τ_b)
  exact ⟨.bot (some v) _, .bot rfl rfl (.refl rfl)
    hforgetV (by simpa only [CompatType, hto] using BC.Compat.symm hcompat),
    (by simp only [Value.toBC]), ⟨hforgetV,
      (by simpa only [CompatType, hto] using BC.Compat.symm hcompat), hwf, hwfb⟩,
    by
      simp only [Value.workR_m265A]
      simp only [BC.Ty.bot.sizeOf_spec] at htw
      omega, hvalid,
    fun _ _ => Nat.le_refl _, Nat.le_refl _,
      ⟨.of_target fun _ _ _ => trivial, fun _ h => h, by
          intro _ hd
          simp only [Value.AnchorsDead, Value.AnchorsContained] at hd ⊢
          simp_all, .of_wrapSole rfl (.refl _)⟩, .bot_m266A hR⟩

/-- Case `mutBorrowDeadRight` (twin of `:2168`). -/
theorem KeyStepR_m265A.mutBorrowDeadRightCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} (hD : D.WellFormed)
    (hl : ∀ α, BC.LftLive Γ' α → BC.LftLive Γh α)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value} {τ : BC.Ty}
    {α : Option Lifetime} {τ_p τ_c : BC.Ty}
    (hto : v.toBC = τ) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.mutBorrow α τ_p τ_c))
    (hsubBC : BC.Subtype D Δ.toBC Γ Α τ (.mutBorrow α τ_p τ_c))
    (hdead : BC.LftDead Γ α) (hforget : BC.Forgettable D Δ.toBC Γ Α false τ)
    (hpc : BC.Compat D τ_p τ_c) (hcompat : BC.Compat D τ (.mutBorrow α τ_p τ_c))
    (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.mutBorrow α τ_p τ_c) := by
  have hforgetV : Forgettable D Δ Γ Α false v :=
    transportForgettableBackward hD hwf (Value.AllValidLifetimesH.toValid hl hvalid)
      hto hforget hHL hAD
  have hct : CompatType D v (.mutBorrow α τ_p τ_c) := by
    simpa only [CompatType, hto] using hcompat
  have hwfτ'C : BC.Ty.WellFormed D Δ.toBC (.mutBorrow α τ_p τ_c) :=
    hsubBC.wf_fwd hD (hto ▸ (hwf.weak hD).toBCWF)
  have hwfb := BC.Ty.WellFormed.mutBorrow_iff.mp hwfτ'C
  have hall := hallτ'
  avl_simp_m266A at hall
  have htw := twR_ge_size_m266A (.mutBorrow (BC.LftVar.ofOpt α) τ_p τ_c)
  exact ⟨.deadMutBorrow _ _ _ _ _ (some v),
    .mutBorrowDeadRight rfl hdead (.refl rfl) hforgetV hpc hct,
    (by simp only [Value.toBC]),
    ⟨hpc, hdead, hwfb.2.1, hwfb.2.2.1, .refl, .refl, hwfb.2.2.1, hforgetV, hct, hwf⟩,
    by
      simp only [Value.workR_m265A, BC.LftVar.monadLift_eq_ofOpt]
      simp only [BC.Ty.mutBorrow.sizeOf_spec] at htw
      have := sizeOf_le_coe_m266A α
      omega,
    ⟨hall.1, hall.2.1, hall.2.1, hall.2.2, hall.2.2, hvalid⟩,
    fun _ _ => by simp only [Value.hardCount, le_refl],
    Nat.le_refl _,
      ⟨.of_target fun _ _ _ => trivial, fun _ h => h, by
          intro _ hd
          simp only [Value.AnchorsDead, Value.AnchorsContained] at hd ⊢
          simp_all, .of_wrapSole rfl (.refl _)⟩, .deadMutBorrow_m266A hR⟩

/-- Case `shrBorrowDeadRight` (twin of `:2191`). -/
theorem KeyStepR_m265A.shrBorrowDeadRightCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} (hD : D.WellFormed)
    (hl : ∀ α, BC.LftLive Γ' α → BC.LftLive Γh α)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value} {τ : BC.Ty}
    {α : Option Lifetime} {τ_b : BC.Ty}
    (hto : v.toBC = τ) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.shrBorrow α τ_b))
    (hsubBC : BC.Subtype D Δ.toBC Γ Α τ (.shrBorrow α τ_b))
    (hdead : BC.LftDead Γ α) (hforget : BC.Forgettable D Δ.toBC Γ Α false τ)
    (hcompat : BC.Compat D τ (.shrBorrow α τ_b))
    (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.shrBorrow α τ_b) := by
  have hforgetV : Forgettable D Δ Γ Α false v :=
    transportForgettableBackward hD hwf (Value.AllValidLifetimesH.toValid hl hvalid)
      hto hforget hHL hAD
  have hct : CompatType D v (.shrBorrow α τ_b) := by
    simpa only [CompatType, hto] using hcompat
  have hwfτ'C : BC.Ty.WellFormed D Δ.toBC (.shrBorrow α τ_b) :=
    hsubBC.wf_fwd hD (hto ▸ (hwf.weak hD).toBCWF)
  have hwfb := BC.Ty.WellFormed.shrBorrow_iff.mp hwfτ'C
  have hall := hallτ'
  avl_simp_m266A at hall
  have htw := twR_ge_size_m266A (.shrBorrow (BC.LftVar.ofOpt α) τ_b)
  exact ⟨.deadShrBorrow _ _ _ (some v),
    .shrBorrowDeadRight rfl hdead (.refl rfl) hforgetV hct,
    (by simp only [Value.toBC]),
    ⟨hdead, hwfb.1, .refl, hwfb.1, hforgetV, hct, hwf⟩,
    by
      simp only [Value.workR_m265A, BC.LftVar.monadLift_eq_ofOpt]
      simp only [BC.Ty.shrBorrow.sizeOf_spec] at htw
      have := sizeOf_le_coe_m266A α
      omega,
    ⟨hall.1, hall.2, hall.2, hvalid⟩,
    fun _ _ => by simp only [Value.hardCount, le_refl],
    Nat.le_refl _,
      ⟨.of_target fun _ _ _ => trivial, fun _ h => h, by
          intro _ hd
          simp only [Value.AnchorsDead, Value.AnchorsContained] at hd ⊢
          simp_all, .of_wrapSole rfl (.refl _)⟩, .deadShrBorrow_m266A hR⟩

/-- Case `mutLoanRightForget` (twin of `:2213`). -/
theorem KeyStepR_m265A.mutLoanRightForgetCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (hl : ∀ α, BC.LftLive Γ' α → BC.LftLive Γh α)
    (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value} {τ τ_inner : BC.Ty}
    {α : Option Lifetime}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = τ) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.mutLoan α τ_inner))
    (hsubBC : BC.Subtype D Δ.toBC Γ Α τ (.mutLoan α τ_inner))
    (hinner : BC.SubtypeTF D Δ.toBC (Γ.killOpt α) Α τ τ_inner)
    (hforget : BC.Forgettable D Δ.toBC Γ Α true τ)
    (hsize : v.workR_m265A + twR_m265A (.mutLoan α τ_inner) < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.mutLoan α τ_inner) := by
  have hwfτ'C : BC.Ty.WellFormed D Δ.toBC (.mutLoan α τ_inner) :=
    hsubBC.wf_fwd hD (hto ▸ (hwf.weak hD).toBCWF)
  rcases α with _ | α
  · have hm : twR_m265A τ_inner + 2 ≤ twR_m265A (.mutLoan (BC.LftVar.ofOpt none) τ_inner) :=
      twR_add_m266A (d := 1)
        (by
          simp only [BC.Ty.mutLoan.sizeOf_spec, BC.LftVar.ofOpt_none, Option.none.sizeOf_spec]
          omega)
        (by omega)
    simp only [BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
    obtain ⟨v', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hkept', hR'⟩ :=
      ih hΛ hto hwf hHL hAD hvalid (by have h := hallτ'; avl_simp_m266A at h; exact h.2)
        hinner (by omega) hk hR
    exact ⟨.fakeMutLoan none v',
      .fakeMutLoanRight rfl rfl hsubV,
      (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), hwf',
      by
        simp only [Option.none.sizeOf_spec, Value.workR_m265A] at hwork' ⊢
        omega, ⟨Or.inl rfl, hvalid'⟩,
      fun Alpha hdead => hclean' Alpha hdead,
      by simpa only [Value.resTrueCount] using hrc',
        ⟨fun _ _ _ hle hl hΑ hv => hkept'.1 hle hl hΑ hv, fun r hr => hkept'.2.1 r hr,
          fun hd => hkept'.2.2.1 hd, .of_wrapSole rfl hkept'.2.2.2⟩,
      .fakeMutLoan_m266A hR'⟩
  · have hsα := sizeOf_coe_some_m266A α
    by_cases hlv : BC.LftLive Γ α
    · have hforgetV : Forgettable D Δ Γ Α true v :=
        transportForgettableBackward hD hwf
          (Value.AllValidLifetimesH.toValid hl hvalid) hto hforget hHL hAD
      have hm : twR_m265A τ_inner + (1 + sizeOf α + sizeOf α) ≤
          twR_m265A (.mutLoan (some (BC.LftVar.free α)) τ_inner) :=
        twR_add_m266A (d := 1 + sizeOf α) (by simp only [BC.Ty.mutLoan.sizeOf_spec]; omega)
          (by omega)
      exact ⟨.virtualMutLoan α α v _ [],
        .virtualMutLoanRight rfl rfl hlv
          (.refl rfl)
          hforgetV (hto.symm ▸ hinner.toSubtype) trivial,
        (by simp only [Value.toBC, latestFuture]; rfl),
        ⟨hwf, BC.LftLe.refl,
          (by simpa only [HasType, hto] using hinner.toSubtype), trivial,
          hforgetV.change_alpha_inside,
          (BC.Ty.WellFormed.mutLoan_iff.mp hwfτ'C).1,
          by simp⟩,
        by
          simp only [Value.workR_m265A, twListR_m265A, List.length_nil,
            BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some]
          omega,
        ⟨(by have h := hallτ'; avl_simp_m266A at h; exact h.1),
            (by have h := hallτ'; avl_simp_m266A at h; exact h.1),
          hvalid, (by have h := hallτ'; avl_simp_m266A at h; exact h.2), by simp⟩,
        fun Alpha hdead => by
          have hαnot : α ∉ Alpha := fun hα => (hdead α hα).not_live hlv
          simp [Value.hardCount, hαnot],
        Nat.le_of_eq (by simp only [Value.resTrueCount]),
          ⟨.refl _, fun _ h => h,
            fun hd => ⟨hd, fun hc => ⟨hd.mono fun _ hζ => hζ.kill_mono _, hc⟩⟩,
            .of_wrapSole rfl (.refl _)⟩,
        .virtualMutLoan_m266A hR⟩
    · have hdead : BC.LftDead Γ (some α) := .dead rfl hlv
      have hinner' := hinner.mono (BC.Ctx.Le.kill_dead_reverse hdead)
      have hm : twR_m265A τ_inner + (1 + sizeOf α + 1) ≤
          twR_m265A (.mutLoan (some (BC.LftVar.free α)) τ_inner) :=
        twR_add_m266A (d := 1 + sizeOf α) (by simp only [BC.Ty.mutLoan.sizeOf_spec]; omega)
          (by omega)
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some] at hsize hm ⊢
      obtain ⟨v', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hkept', hR'⟩ :=
        ih hΛ hto hwf hHL hAD hvalid (by have h := hallτ'; avl_simp_m266A at h; exact h.2)
          hinner' (by omega) hk hR
      exact ⟨.fakeMutLoan (some α) v',
        .fakeMutLoanRight rfl rfl hsubV,
        (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some, hto']),
        hwf',
        by
          simp only [Value.workR_m265A, Option.some.sizeOf_spec] at hwork' ⊢
          omega, ⟨(by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid'⟩,
        fun Alpha hdead => hclean' Alpha hdead,
        by simpa only [Value.resTrueCount] using hrc',
          ⟨fun _ _ _ hle hl hΑ hv => hkept'.1 hle hl hΑ hv, fun r hr => hkept'.2.1 r hr,
            fun hd => hkept'.2.2.1 hd, .of_wrapSole rfl hkept'.2.2.2⟩,
        .fakeMutLoan_m266A hR'⟩

/-- Case `mutLoanRight` (twin of `:2286`). -/
theorem KeyStepR_m265A.mutLoanRightCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value} {τ τ_inner : BC.Ty}
    {α : Option Lifetime}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = τ) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.mutLoan α τ_inner))
    (hinner : BC.SubtypeTF D Δ.toBC Γ Α τ τ_inner)
    (hsize : v.workR_m265A + twR_m265A (.mutLoan α τ_inner) < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.mutLoan α τ_inner) := by
  have hα := sizeOf_le_coe_m266A α
  have hm : twR_m265A τ_inner + (1 + sizeOf α) ≤
      twR_m265A (.mutLoan (BC.LftVar.ofOpt α) τ_inner) :=
    twR_add_m266A (d := 1 + sizeOf α) (by simp only [BC.Ty.mutLoan.sizeOf_spec]; omega) (by omega)
  simp only [BC.LftVar.monadLift_eq_ofOpt] at hsize ⊢
  obtain ⟨v', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hkept', hR'⟩ :=
    ih hΛ hto hwf hHL hAD hvalid (by have h := hallτ'; avl_simp_m266A at h; exact h.2) hinner
      (by omega) hk hR
  exact ⟨.fakeMutLoan α v',
    .fakeMutLoanRight rfl rfl hsubV,
    (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), hwf',
    by
      simp only [Value.workR_m265A] at hwork' ⊢
      omega, ⟨(by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid'⟩,
    fun Alpha hdead => hclean' Alpha hdead,
    by simpa only [Value.resTrueCount] using hrc',
      ⟨fun _ _ _ hle hl hΑ hv => hkept'.1 hle hl hΑ hv, fun r hr => hkept'.2.1 r hr,
        fun hd => hkept'.2.2.1 hd, .of_wrapSole rfl hkept'.2.2.2⟩,
    .fakeMutLoan_m266A hR'⟩

/-- Case `shrLoanRight` (twin of `:2308`). -/
theorem KeyStepR_m265A.shrLoanRightCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value} {τ τ_inner : BC.Ty}
    {α : Option Lifetime}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = τ) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.shrLoan α τ_inner))
    (hinner : BC.SubtypeTF D Δ.toBC Γ (insert α Α) τ τ_inner)
    (hsize : v.workR_m265A + twR_m265A (.shrLoan α τ_inner) < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.shrLoan α τ_inner) := by
  have hα := sizeOf_le_coe_m266A α
  have hm : twR_m265A τ_inner + (1 + sizeOf α) ≤
      twR_m265A (.shrLoan (BC.LftVar.ofOpt α) τ_inner) :=
    twR_add_m266A (d := 1 + sizeOf α) (by simp only [BC.Ty.shrLoan.sizeOf_spec]; omega) (by omega)
  simp only [BC.LftVar.monadLift_eq_ofOpt] at hsize hinner ⊢
  obtain ⟨ℓ, hfresh⟩ := exists_freshLoanOutside_m266A Λ
  obtain ⟨v', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hkept', hR'⟩ :=
    ih (Finset.Subset.trans hΛ (Finset.subset_insert ℓ Λ)) hto
      (hwf.mono_alpha (Finset.subset_insert _ _)) hHL hAD hvalid
      (by have h := hallτ'; avl_simp_m266A at h; exact h.2)
      hinner (by omega) hk hR
  exact ⟨.shrLoan true ℓ _ v',
    .shrLoanRight rfl rfl hfresh
      (fun hmem => hfresh (hΛ hmem)) (by simp) hsubV,
    (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, hto']), ⟨by simp, hwf'⟩,
    by
      simp only [Value.workR_m265A] at hwork' ⊢
      omega, ⟨(by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid'⟩,
    fun Alpha hdead => hclean' Alpha hdead,
    by simpa only [Value.resTrueCount] using hrc',
    ⟨fun _ _ _ hle hl hΑ hv => hkept'.1 hle hl (BC.LftSet.cover_ite_insert (vis := true) hΑ)
      (hv.mono_alpha (Finset.subset_insert _ _) fun η hη => hl η (hHL η hη)),
        fun r hr => hkept'.2.1 r hr,
      hkept'.2.2.1, Value.FoldFieldsKeptV.of_wrapSole rfl hkept'.2.2.2⟩,
    .shrLoan_m266A hR'⟩

/-- Case `fnPtr` (twin of `:3600`). -/
theorem KeyStepR_m265A.fnPtrCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    {m m' : Nat} {C C' : List BC.LftVarConstraint} {τs τs' : List BC.Ty} {τr τr' : BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .fnPtr m C τs τr) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.fnPtr m' C' τs' τr'))
    (hsubFn : BC.Subtype D Δ.toBC Γ ∅ (.fnPtr m C τs τr) (.fnPtr m' C' τs' τr'))
    (hsize : v.workR_m265A + twR_m265A (.fnPtr m' C' τs' τr') < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.fnPtr m' C' τs' τr') := by
  apply ih.cases_m266A hD hΛ hto hwf hHL hAD hvalid hallτ' (.fnPtr rfl rfl hsubFn) hsize hk hR id
  case litVisible | ifThenElseTrue | ifThenElseFalse =>
    intros
    rename_i he
    cases he
  case cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow =>
    intros
    rename_i hv htype
    simp at htype
  case fnPtr =>
    intro f τs₀ τ_fn τ_fn_0 hv he
    subst hv
    subst he
    have hsubV : Subtype D Δ Γ Α Λ (.fnPtr f τs₀ (.fnPtr _ _ _ _) τ_fn_0)
        (.fnPtr f τs₀ (.fnPtr _ _ _ _) τ_fn_0) :=
      .fnPtr rfl rfl rfl hsubFn
    exact ⟨_, hsubV, by simp only [Value.toBC], Value.WellFormed.subtype hD hwf hsubV hHL,
      by
        simp only [Value.workR_m265A]
        omega, ⟨hvalid.1, hallτ', hvalid.2.2⟩,
      fun _ _ => Nat.le_refl _, Nat.le_refl _,
        ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_leaf rfl⟩, by ar_leaf_m266A⟩
  case litUntagged | litHidden | var | tuple | box | mutLoanVisible | mutBorrow | adt | cons
      | deadMutBorrow | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow
      | bot | resBorrowMutable =>
    intros
    simp only [reduceCtorEq] at *
  case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
      | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
    intros
    rename_i htype
    cases htype

end BorrowCheck.LLBCA
