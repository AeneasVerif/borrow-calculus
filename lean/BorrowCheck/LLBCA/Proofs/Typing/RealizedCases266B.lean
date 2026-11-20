module

public import BorrowCheck.LLBCA.Proofs.Typing.RealizedCases266A

/-!
# The realized transport core, case group B: reserved loans and borrows (round m266A)

`reports/bc3-wA-m266.md`. Twins of the cases `resLoan`, `resBorrow`, `resLoanLeft`, `resBorrowLeft`
of the step part of `key` in `transportSubtypeBackwardCoreHKeptF`. The activated branches of `resLoan` /
`resBorrow` are m265A's realized raises (`KeyStepR_m265A.arlRaise` / `.arbRaise` / `.arbRight`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck
open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- Case `resLoan` (twin of `:1531`). -/
theorem KeyStepR_m265A.resLoanCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    {α α' β β' : Option Lifetime} {p p' c c' f f' : BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .resLoan α p c β f) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.resLoan α' p' c' β' f'))
    (hα : BC.LftGe Γ α α') (hβ : BC.LftLe Γ β β')
    (hp : BC.SubtypeTF D Δ.toBC Γ ∅ p' p)
    (hc : BC.SubtypeTF D Δ.toBC Γ (BC.LftSet.filterLe Γ α Α) c c')
    (hf : BC.SubtypeTF D Δ.toBC Γ Α f f') (hwpR : BC.Ty.WellFormed D Δ.toBC p')
    (hsize : v.workR_m265A + twR_m265A (.resLoan α' p' c' β' f') < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.resLoan α' p' c' β' f') := by
  have hsubTF : BC.SubtypeTF D Δ.toBC Γ Α (.resLoan α p c β f) (.resLoan α' p' c' β' f') :=
    .resLoan rfl rfl hα hβ hp hc hf hwpR
  have hsubBC := hsubTF.toSubtype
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
  case resLoanReserved =>
    intro ℓ α₀ a p₀ current vis β₀ b f₀ ts hv he
    subst hv
    injection he with ha hp₀ hc₀ hb hf₀
    simp only [BC.LftVar.monadLift_inj] at ha
    rw [eq_comm] at ha
    subst ha
    subst hp₀
    subst hc₀
    simp only [BC.LftVar.monadLift_inj] at hb
    rw [eq_comm] at hb
    subst hb
    subst hf₀
    have hthree := twR_resLoan_three_m265A (α' : Option BC.LftVar) (β' : Option BC.LftVar) p' c' f'
    have hcR : twR_m265A c' + 1 ≤ twR_m265A (.resLoan α' p' c' β' f') :=
      twR_add_m266A (d := 1) (by simp only [BC.Ty.resLoan.sizeOf_spec]; omega) (by omega)
    have hΛc : current.loanSet ⊆ insert ℓ Λ := by
      intro k hk
      exact Finset.mem_insert_of_mem (hΛ (by
        simpa only [Value.loanSet, Value.loans, List.toFinset_cons,
          List.toFinset_append, Finset.mem_insert, Finset.mem_union]
          using Or.inr hk))
    obtain ⟨current', hs, he', hw', hwork, hl', hcount, hrc, hkept, hR'⟩ :=
      ih hΛc rfl hwf.2.2.2.1 hHL hAD hvalid.2.2.2.2.1
        (by have h := hallτ'; avl_simp_m266A at h; exact h.2.2.2.1)
        (hc.retarget_alpha (BC.AlphaRetarget.filterLe_le hwf.1)) (by
          simp only [Value.workR_m265A, ↓reduceIte] at hsize
          omega) (by simp only [Value.resTrueCount] at hk; omega)
        (hR.of_child_m265A (e := .loan) rfl)
    have hseq := hwf.2.2.2.2.2.2.1.snoc hf.toSubtype
    have hstep : Subtype D Δ Γ Α Λ
        (.resLoan true ℓ α₀ a p current vis β₀ b f₀ ts)
        (.resLoan true ℓ α₀ α' p' current' true β₀ β' f₀ (ts ++ [f'])) :=
      .resLoan rfl rfl hα hβ hp.toSubtype hs
        (List.prefix_append _ _) hseq (by simp) (by simp) (by simp) (by simp)
    refine ⟨_, hstep, ?_, (hwf.subtype hD hstep hHL), ?_, ?_, ?_, ?_⟩
    · simp only [Value.toBC, he', latestFuture_append_one]
    · simp only [Value.workR_m265A, twListR_append_one_m265A, ↓reduceIte,
        BC.LftVar.monadLift_eq_ofOpt] at hwork hthree ⊢
      have := (sizeOf_le_coe_m266A α').2
      have := (sizeOf_le_coe_m266A β').2
      omega
    · refine ⟨hvalid.1, (by have h := hallτ'; avl_simp_m266A at h; exact h.1), hvalid.2.2.1,
        (by have h := hallτ'; avl_simp_m266A at h; exact h.2.1), hl',
        (by have h := hallτ'; avl_simp_m266A at h; exact h.2.2.1), hvalid.2.2.2.2.2.2.1, ?_⟩
      intro σ hσ
      rcases List.mem_append.mp hσ with hσ | hσ
      · exact hvalid.2.2.2.2.2.2.2 σ hσ
      · exact List.mem_singleton.mp hσ ▸
          (by have h := hallτ'; avl_simp_m266A at h; exact h.2.2.2.2)
    · intro Alpha hdead
      have hh := hcount Alpha hdead
      simp only [Value.hardCount]
      omega
    · refine ⟨?_, ⟨fun _ _ _ hle hl _ hv hr => hkept.1.apply_inside hle hl (hv hr),
        fun r hr => hkept.2.1 r hr,
        fun hd => ⟨(hkept.2.2.1 hd).1, fun hc => ⟨(hkept.2.2.1 hc.1).1, (hkept.2.2.1 hd).2 hc.2⟩⟩,
        Value.FoldFieldsKeptV.of_sole rfl rfl hkept.2.2.2⟩, .resLoan_m266A hR'⟩
      simp only [Value.resTrueCount]
      omega
  case activatedResLoan =>
    intro a p₀ c₀ b f₀ inner hv he
    subst hv
    injection he with ha hp₀ hc₀ hb hf₀
    simp only [BC.LftVar.monadLift_inj] at ha
    rw [eq_comm] at ha
    subst ha
    subst hp₀
    subst hc₀
    simp only [BC.LftVar.monadLift_inj] at hb
    rw [eq_comm] at hb
    subst hb
    subst hf₀
    have ht := BC.Subtype.trans hwf.2.2.2 (BC.SubtypeM.mutLoan rfl rfl hβ hf.toSubtype)
    exact ih.arlRaise hD hΛ hwf hHL hAD hvalid hallτ' hsubBC (BC.LftDead.leDead hwf.1 hα) ht
      hsize hk hR
  case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
      | deadMutBorrow | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow
      | deadShrBorrow | resLoanVisible | resBorrowReserved | activatedResBorrow
      | cyclicResLoanVisible | cyclicResBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *

/-- Case `resBorrow` (twin of `:1666`). -/
theorem KeyStepR_m265A.resBorrowCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    {α α' β β' : Option Lifetime} {p p' f f' : BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .resBorrow α p β f) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.resBorrow α' p' β' f'))
    (hα : BC.LftLe Γ α α') (hβ : BC.LftGe Γ β β')
    (hp : BC.SubtypeTF D Δ.toBC Γ (BC.LftSet.filterLe Γ β Α) p p')
    (hf : BC.SubtypeTF D Δ.toBC Γ ∅ f' f) (hwfR : BC.Ty.WellFormed D Δ.toBC f')
    (hsize : v.workR_m265A + twR_m265A (.resBorrow α' p' β' f') < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.resBorrow α' p' β' f') := by
  have hsubTF : BC.SubtypeTF D Δ.toBC Γ Α (.resBorrow α p β f) (.resBorrow α' p' β' f') :=
    .resBorrow rfl rfl hα hβ hp hf hwfR
  have hsubBC := hsubTF.toSubtype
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
  case resBorrowReserved =>
    intro ℓ α₀ a p₀ ts β₀ b fpin f₀ hv he
    subst hv
    injection he with ha hp₀ hb hf₀
    simp only [BC.LftVar.monadLift_eq_some_free] at ha
    rw [eq_comm] at ha
    subst ha
    subst hp₀
    simp only [BC.LftVar.monadLift_inj] at hb
    rw [eq_comm] at hb
    subst hb
    subst hf₀
    by_cases hdeadTarget : BC.LftDead Γ α'
    · have hdeadSource := hdeadTarget.leDead hα
      have htyped : BC.Subtype D Δ.toBC Γ Α
          (Value.resBorrow true ℓ α₀ a p₀ ts β₀ b fpin f).toBC (.mutBorrow β' f' p') :=
        BC.SubtypeM.trans (.resBorrowActivate (by simp only [Value.toBC]; rfl) rfl (by
            decide)
          hdeadSource) (.mutBorrow rfl rfl hβ hf.toSubtype hp.toSubtype)
      exact ih.arbRight hD hΛ hwf hHL hAD hvalid hallτ' htyped hsize hk hR
    · cases α' with
      | none => exact (hdeadTarget (.emptyDead rfl)).elim
      | some a' =>
        have ha'Live : BC.LftLive Γ a' := by
          by_contra hn
          exact hdeadTarget (.dead rfl hn)
        have hseq := hwf.2.2.2.2.1.snoc
          (hp.toSubtype.retarget_alpha (BC.AlphaRetarget.filterLe_le hwf.2.1))
        have hstep : Subtype D Δ Γ Α Λ
            (.resBorrow true ℓ α₀ a p₀ ts β₀ b fpin f)
            (.resBorrow true ℓ α₀ a' p₀ (ts ++ [p']) β₀ β' fpin f') :=
          .resBorrow rfl rfl hα hβ (List.prefix_append _ _) hseq hf.toSubtype
            (by simp)
        have htw : twR_m265A p' + twR_m265A f' + (sizeOf a' + sizeOf β') ≤
            twR_m265A (.resBorrow (some (BC.LftVar.free a')) p' (BC.LftVar.ofOpt β') f') :=
          twR_add2_m266A (d := sizeOf (some (BC.LftVar.free a')) + sizeOf (BC.LftVar.ofOpt β'))
            (by simp only [BC.Ty.resBorrow.sizeOf_spec]; omega)
            (by
              have := (sizeOf_coe_some_m266A a').2.1
              have := (sizeOf_le_coe_m266A β').2
              omega)
        refine ⟨_, hstep, ?_, (hwf.subtype hD hstep hHL), ?_, ?_,
          fun Alpha hdead => by
            have ha' : a' ∉ Alpha := fun hm => (hdead a' hm).not_live ha'Live
            simp only [Value.hardCount, if_neg ha']
            omega,
          Nat.le_refl _, ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_leaf rfl⟩,
          by ar_leaf_m266A⟩
        · simp only [Value.toBC, latestFuture_append_one,
            BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some]
        · simp only [Value.workR_m265A, twListR_append_one_m265A,
            BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some, ↓reduceIte]
          omega
        · refine ⟨hvalid.1,
            (by have h := hallτ'; avl_simp_m266A at h; exact BC.LftValid_some.mp h.1),
            hvalid.2.2.1, (by have h := hallτ'; avl_simp_m266A at h; exact h.2.1),
            hvalid.2.2.2.2.1, hvalid.2.2.2.2.2.1,
            (by have h := hallτ'; avl_simp_m266A at h; exact h.2.2.2), ?_⟩
          intro σ hσ
          rcases List.mem_append.mp hσ with hσ | hσ
          · exact hvalid.2.2.2.2.2.2.2 σ hσ
          · exact List.mem_singleton.mp hσ ▸
              (by have h := hallτ'; avl_simp_m266A at h; exact h.2.2.1)
  case activatedResBorrow =>
    intro a p₀ b f₀ inner hv he
    subst hv
    injection he with ha hp₀ hb hf₀
    simp only [BC.LftVar.monadLift_inj] at ha
    rw [eq_comm] at ha
    subst ha
    subst hp₀
    simp only [BC.LftVar.monadLift_inj] at hb
    rw [eq_comm] at hb
    subst hb
    subst hf₀
    have hpMB : BC.Subtype D Δ.toBC Γ (BC.LftSet.filterLe Γ b Α) p p' := hp.toSubtype
    have ht := BC.Subtype.trans hwf.2.2 (BC.SubtypeM.mutBorrow rfl rfl hβ hf.toSubtype hpMB)
    exact ih.arbRaise hD hΛ hwf hHL hAD hvalid hallτ' hsubBC ht hsize hk hR
  case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
      | deadMutBorrow | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow
      | deadShrBorrow | resLoanVisible | resLoanReserved | activatedResLoan
      | cyclicResLoanVisible | cyclicResBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *

/-- Case `resLoanLeft` (twin of `:1816`). -/
theorem KeyStepR_m265A.resLoanLeftCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (hl : ∀ α, BC.LftLive Γ' α → BC.LftLive Γh α)
    (ihk : ∀ m < k, ∀ n', KeyStepR_m265A D Δ Γ' Γh m n' ∧ KeySeqR_m265A D Δ Γ' Γh m n')
    (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    {α β : Option Lifetime} {p c f e τ' : BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .resLoan α p c β f) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ')
    (hpc : BC.Compat D p c) (hcf : BC.Compat D c f)
    (hcs : BC.Subtype D Δ.toBC Γ (BC.LftSet.filterLe Γ α Α) c e) (hce : BC.Compat D c e)
    (hforget : BC.Forgettable D Δ.toBC Γ ∅ false (.mutBorrow none p e))
    (hcont : BC.SubtypeTF D Δ.toBC Γ Α (.mutLoan β f) τ')
    (hwpR : BC.Ty.WellFormed D Δ.toBC p)
    (hsize : v.workR_m265A + twR_m265A τ' < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v τ' := by
  have hsubTF : BC.SubtypeTF D Δ.toBC Γ Α (.resLoan α p c β f) τ' :=
    .resLoanLeft rfl hpc hcf hcs hce hforget hcont hwpR
  have hallτ : BC.Ty.ValidLifetimes Γ' (.resLoan α p c β f) :=
    toBC_allLiveH (hwf.weak hD) hvalid hto
  have hcurrent : BC.Subtype D Δ.toBC Γ ∅ e p ∧ BC.Forgettable D Δ.toBC Γ ∅ true e := by
    have hwc : c.WellFormed D Δ.toBC := by
      have hw := hwf.toBC.toWF hwf.toBC_closed
      rw [hto] at hw
      exact (BC.Ty.WellFormed.resLoan_iff.mp hw).2.2.2.1
    exact hforget.mutBorrow_inv (β := none) hD (BC.Ty.WellFormed.mutBorrow_iff.mpr
      ⟨hpc.trans hce, hwpR, hcs.wf_fwd hD hwc, trivial⟩)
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
  case resLoanReserved =>
    intro ℓ α₀ a p₀ current vis β₀ b f₀ ts hv he
    subst hv
    injection he with ha hp₀ hc₀ hb hf₀
    simp only [BC.LftVar.monadLift_inj] at ha
    rw [eq_comm] at ha
    subst ha
    subst hp₀
    subst hc₀
    simp only [BC.LftVar.monadLift_inj] at hb
    rw [eq_comm] at hb
    subst hb
    subst hf₀
    have hwc : BC.Ty.WellFormedL D Δ.toBC current.toBC := hwf.2.2.2.1.toBC
    have hcc : current.toBC.Closed := (hwf.2.2.2.1.weak hD).toBC_closed
    obtain ⟨e₀, hce₀, he₀e, hvalid₀⟩ :=
      _root_.BorrowCheck.BC.Subtype.guidedErase hD (hwf.2.2.2.1.weak hD).toBCWF hcs
    have hce₀c : e₀.Closed := (hce₀.closed_iff hD).mp hcc
    have he₀p : BC.Subtype D Δ.toBC Γ ∅ e₀ p := BC.Subtype.trans he₀e hcurrent.1
    have hfe₀ : BC.Forgettable D Δ.toBC Γ ∅ true e₀ :=
      BC.Subtype.forgettable_leftRecCS he₀e hcurrent.2
    have hΛc : current.loanSet ⊆ insert ℓ Λ := by
      intro l hl
      exact Finset.mem_insert_of_mem (hΛ (by
        simpa only [Value.loanSet, Value.loans, List.toFinset_cons,
          List.toFinset_append, Finset.mem_insert, Finset.mem_union]
          using Or.inr hl))
    have hkc : current.resTrueCount < k := by
      simp only [Value.resTrueCount, ↓reduceIte] at hk
      omega
    obtain ⟨current', hs, he', hw', -, hl', hcount, hrc, hkept, hRc⟩ :=
      (ihk _ hkc (current.workR_m265A + twR_m265A e₀ + 1)).1
        (Λ := insert ℓ Λ) hΛc rfl hwf.2.2.2.1 hHL hAD hvalid.2.2.2.2.1
        (hvalid₀ Γ' (toBC_allLiveH (hwf.2.2.2.1.weak hD) hvalid.2.2.2.2.1 rfl))
        ((hce₀.retarget_alpha (BC.AlphaRetarget.filterLe_le hwf.1)).toTransFreeRec
          hD (hwf.2.2.2.1.weak hD).toBCWF hcc hce₀c)
        (Nat.lt_succ_self _) (Nat.le_refl _) (hR.of_child_m265A (e := .loan) rfl)
    have hfc : Forgettable D Δ Γ ∅ true current' :=
      (transportForgettableBackward hD hw' (Value.AllValidLifetimesH.toValid hl hl') he'
        (hfe₀.change_alpha_inside)
        (fun η hη => hHL η (hs.hidden_subset η hη))
        (hs.anchorsDead hAD)).change_alpha_inside
    have hfirst : Subtype D Δ Γ Α Λ
        (.resLoan true ℓ α₀ a p current vis β₀ b f₀ ts)
        (.resLoan false ℓ α₀ none p current' true β₀ b f₀ ts) :=
      .resLoan rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl)
        hs ⟨[], by simp⟩ hwf.2.2.2.2.2.2.1
        (fun _ => (.emptyDead rfl)) (fun _ => hfc) (fun _ => he' ▸ he₀p) (by simp)
    have hlv : (Value.resLoan false ℓ α₀ none p current' true β₀ b f₀
        ts).AllValidLifetimesH Γ' Γh :=
      ⟨hvalid.1, Or.inl rfl, hvalid.2.2.1, hvalid.2.2.2.1, hl', hvalid.2.2.2.2.2⟩
    have hkf : (Value.resLoan false ℓ α₀ none p current' true β₀ b f₀
        ts).resTrueCount < k := by
      simp only [Value.resTrueCount, ↓reduceIte, Bool.false_eq_true] at hk ⊢
      omega
    obtain ⟨out, hs₂, he₂, hw₂, hwork₂, hl₂, hcount₂, hrc₂, hkept₂, hR₂⟩ :=
      (ihk _ hkf ((Value.resLoan false ℓ α₀ none p current' true β₀ b f₀
          ts).workR_m265A + twR_m265A τ' + 1)).1
        (v := .resLoan false ℓ α₀ none p current' true β₀ b f₀ ts)
        (Λ := Λ ∪ _) Finset.subset_union_right (by simp only [Value.toBC])
        ((hwf.subtype hD hfirst hHL)) (fun η hη => hHL η (hfirst.hidden_subset η hη))
        (hfirst.anchorsDead hAD) hlv hallτ' hcont (Nat.lt_succ_self _)
        (Nat.le_refl _) (.resLoan_m266A hRc)
    have hstep := Subtype.trans hfirst hs₂
      (Finset.union_subset Finset.subset_union_left
        (Finset.Subset.trans hΛ Finset.subset_union_left))
    refine ⟨out, hstep, he₂, hw₂, ?_, hl₂, ?_, ?_, ?_, hR₂⟩
    · have := (sizeOf_le_coe_m266A a).1
      simp only [Value.workR_m265A, ↓reduceIte, Bool.false_eq_true,
        Option.none.sizeOf_spec] at hwork₂ ⊢
      omega
    · intro Alpha hdead
      have hh := hcount₂ Alpha hdead
      have hc := hcount Alpha hdead
      simp only [Value.hardCount] at hh ⊢
      omega
    · simp only [Value.resTrueCount, ↓reduceIte, Bool.false_eq_true] at hrc₂ ⊢
      omega
    · exact ⟨(Value.FoldsKept.of_target
          (v' := .resLoan false ℓ α₀ none p current' true β₀ b f₀ ts)
          fun _ _ _ h => by cases h).trans hkept₂.1, fun r hr => hkept₂.2.1 r
          (List.mem_append_right _ (hkept.2.1 r (by simpa [Value.resFalseLoans] using hr))),
        Value.ACKept.trans (v₀ := .resLoan true ℓ α₀ a p current vis β₀ b f₀ ts)
          (v₁ := .resLoan false ℓ α₀ none p current' true β₀ b f₀ ts)
          (fun hd => ⟨(hkept.2.2.1 hd).1,
            fun hc => ⟨(hkept.2.2.1 hc.1).1, (hkept.2.2.1 hd).2 hc.2⟩⟩) hkept₂.2.2.1,
        (Value.FoldFieldsKeptV.of_sole rfl rfl hkept.2.2.2).trans hkept₂.2.2.2⟩
  case activatedResLoan =>
    intro a p₀ c₀ b f₀ inner hv he
    subst hv
    injection he with ha hp₀ hc₀ hb hf₀
    simp only [BC.LftVar.monadLift_inj] at ha
    rw [eq_comm] at ha
    subst ha
    subst hp₀
    subst hc₀
    simp only [BC.LftVar.monadLift_inj] at hb
    rw [eq_comm] at hb
    subst hb
    subst hf₀
    have htyped : BC.SubtypeTF D Δ.toBC Γ Α inner.toBC (.mutLoan b f) :=
      hwf.2.2.2.toTransFreeRec hD (hwf.2.2.1.weak hD).toBCWF (hwf.2.2.1.weak hD).toBC_closed
        ((hwf.2.2.2.closed_iff hD).mp (hwf.2.2.1.weak hD).toBC_closed)
    obtain ⟨middle, hs, he', hw', hwork, hl', hcount, hrc, hkept, hRm⟩ :=
      ih (v := inner) (τ' := .mutLoan b f) hΛ rfl hwf.2.2.1 hHL hAD hvalid.2.2.1
        (by
          avl_simp_goal_m266A
          exact ⟨(by have h := hallτ; avl_simp_m266A at h; exact h.2.1),
            (by have h := hallτ; avl_simp_m266A at h; exact h.2.2.2.2)⟩) htyped (by
          simp only [Value.workR_m265A] at hsize
          omega) (by simpa only [Value.resTrueCount] using hk)
        (hR.of_child_m265A (e := .loan) rfl)
    have hce₀ : BC.Subtype D Δ.toBC Γ ∅ c e :=
      hcs.retarget_alpha (alphaRetarget_filterLe_dead_m266A hwf.1)
    have hforgetα : BC.Forgettable D Δ.toBC Γ ∅ false (.mutBorrow a p c) :=
      .mutBorrow rfl
        (by
          simpa only [BC.LftCtx.kill_eq_of_dead hwf.1] using
            BC.Subtype.trans hce₀ hcurrent.1)
        (BC.Subtype.forgettable_leftRecCS hce₀ hcurrent.2).change_alpha_inside
    have hfirst : Subtype D Δ Γ Α Λ (.activatedResLoan a p c b f inner) middle :=
      .activatedResLoanLeft rfl hforgetα hwf.1 hs he'
    have hrc₀ : middle.resTrueCount ≤ k := by
      simp only [Value.resTrueCount] at hk
      omega
    obtain ⟨out, hs₂, he₂, hw₂, hwork₂, hl₂, hcount₂, hrc₂, hkept₂, hR₂⟩ :=
      ih (Λ := Λ ∪ middle.loanSet) Finset.subset_union_right
        he' hw' (fun η hη => hHL η (hfirst.hidden_subset η hη)) (hfirst.anchorsDead hAD) hl'
        hallτ' hcont (by
          simp only [Value.workR_m265A] at hsize
          omega) hrc₀ hRm
    have hstep := Subtype.trans hfirst hs₂
      (Finset.union_subset Finset.subset_union_left
        (Finset.Subset.trans hΛ Finset.subset_union_left))
    refine ⟨out, hstep, he₂, hw₂, ?_, hl₂,
      fun Alpha hdead => Nat.le_trans (hcount₂ Alpha hdead) (hcount Alpha hdead), ?_, ?_, hR₂⟩
    · simp only [Value.workR_m265A]
      omega
    · simp only [Value.resTrueCount]
      omega
    · exact Value.TransportKeptF.trans (v₁ := middle)
        ⟨fun _ _ _ hle hl hΑ hv => hkept.1 hle hl hΑ hv, fun r hr => hkept.2.1 r hr,
          hkept.2.2.1, Value.FoldFieldsKeptV.of_unwrapSole rfl hkept.2.2.2⟩ hkept₂
  case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
      | deadMutBorrow | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow
      | deadShrBorrow | resLoanVisible | resBorrowReserved | activatedResBorrow
      | cyclicResLoanVisible | cyclicResBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *

/-- Case `resBorrowLeft` (twin of `:2024`). -/
theorem KeyStepR_m265A.resBorrowLeftCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    {α β : Option Lifetime} {p f τ' : BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .resBorrow α p β f) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ')
    (hdead : BC.LftDead Γ α) (hcont : BC.SubtypeTF D Δ.toBC Γ Α (.mutBorrow β f p) τ')
    (hsize : v.workR_m265A + twR_m265A τ' < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v τ' := by
  have hsubTF : BC.SubtypeTF D Δ.toBC Γ Α (.resBorrow α p β f) τ' := .resBorrowLeft rfl hdead hcont
  have hallτ : BC.Ty.ValidLifetimes Γ' (.resBorrow α p β f) :=
    toBC_allLiveH (hwf.weak hD) hvalid hto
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
  case resBorrowReserved =>
    intro ℓ α₀ a p₀ ts β₀ b fpin f₀ hv he
    subst hv
    injection he with ha hp₀ hb hf₀
    simp only [BC.LftVar.monadLift_eq_some_free] at ha
    rw [eq_comm] at ha
    subst ha
    subst hp₀
    simp only [BC.LftVar.monadLift_inj] at hb
    rw [eq_comm] at hb
    subst hb
    subst hf₀
    have hfirst : Subtype D Δ Γ Α Λ
        (.resBorrow true ℓ α₀ a p₀ ts β₀ b fpin f)
        (.resBorrow false ℓ α₀ a p₀ ts β₀ b fpin f) :=
      .resBorrow rfl rfl (.refl) (.refl) (List.prefix_refl _)
        hwf.2.2.2.2.1 (.refl) (fun _ => hdead)
    have hsmall : (Value.resBorrow false ℓ α₀ a p₀ ts β₀ b fpin f).workR_m265A <
        (Value.resBorrow true ℓ α₀ a p₀ ts β₀ b fpin f).workR_m265A := by
      simp only [Value.workR_m265A, Bool.false_eq_true, ↓reduceIte]
      omega
    obtain ⟨out, hs, he', hw', hwork, hl', hcount, hrc, hkept, hR'⟩ :=
      ih (v := .resBorrow false ℓ α₀ a p₀ ts β₀ b fpin f)
        hΛ (by simp only [Value.toBC]) ((hwf.subtype hD hfirst hHL))
        hHL hAD hvalid hallτ' hcont (by omega) (by simp only [Value.resTrueCount]; omega)
        (by ar_leaf_m266A)
    refine ⟨out, Subtype.trans hfirst hs
      (Finset.union_subset (Finset.Subset.refl Λ) hΛ),
      he', hw', by omega, hl', ?_, by simpa only [Value.resTrueCount] using hrc,
      ⟨fun _ _ _ hle hl hΑ _ => hkept.1 hle hl hΑ trivial, fun r hr => hkept.2.1 r hr, hkept.2.2.1,
        Value.FoldFieldsKeptV.of_leafSource rfl hkept.2.2.2⟩, hR'⟩
    intro Alpha hdead
    exact hcount Alpha hdead
  case activatedResBorrow =>
    intro a p₀ b f₀ inner hv he
    subst hv
    injection he with ha hp₀ hb hf₀
    simp only [BC.LftVar.monadLift_inj] at ha
    rw [eq_comm] at ha
    subst ha
    subst hp₀
    simp only [BC.LftVar.monadLift_inj] at hb
    rw [eq_comm] at hb
    subst hb
    subst hf₀
    have htyped : BC.SubtypeTF D Δ.toBC Γ Α inner.toBC (.mutBorrow b f p) :=
      hwf.2.2.toTransFreeRec hD (hwf.2.1.weak hD).toBCWF (hwf.2.1.weak hD).toBC_closed
        ((hwf.2.2.closed_iff hD).mp (hwf.2.1.weak hD).toBC_closed)
    obtain ⟨middle, hs, he', hw', hwork, hl', hcount, hrc, hkept, hRm⟩ :=
      ih (v := inner) (τ' := .mutBorrow b f p) hΛ rfl hwf.2.1 hHL hAD hvalid.2.2.1
        (by
          avl_simp_goal_m266A
          exact ⟨(by have h := hallτ; avl_simp_m266A at h; exact h.2.1),
            (by have h := hallτ; avl_simp_m266A at h; exact h.2.2.2),
            (by have h := hallτ; avl_simp_m266A at h; exact h.2.2.1)⟩) htyped (by
          simp only [Value.workR_m265A] at hsize
          omega) (by simpa only [Value.resTrueCount] using hk)
        (hR.of_child_m265A (e := .loan) rfl)
    have hfirst : Subtype D Δ Γ Α Λ (.activatedResBorrow a p b f inner) middle :=
      .activatedResBorrowLeft rfl hdead hs he'
    have hrc₀ : middle.resTrueCount ≤ k := by
      simp only [Value.resTrueCount] at hk
      omega
    obtain ⟨out, hs₂, he₂, hw₂, hwork₂, hl₂, hcount₂, hrc₂, hkept₂, hR₂⟩ :=
      ih (Λ := Λ ∪ middle.loanSet) Finset.subset_union_right
        he' hw' (fun η hη => hHL η (hfirst.hidden_subset η hη)) (hfirst.anchorsDead hAD) hl'
        hallτ' hcont (by
          simp only [Value.workR_m265A] at hsize
          omega) hrc₀ hRm
    have hstep := Subtype.trans hfirst hs₂
      (Finset.union_subset Finset.subset_union_left
        (Finset.Subset.trans hΛ Finset.subset_union_left))
    refine ⟨out, hstep, he₂, hw₂, ?_, hl₂,
      fun Alpha hdead => Nat.le_trans (hcount₂ Alpha hdead) (hcount Alpha hdead), ?_, ?_, hR₂⟩
    · simp only [Value.workR_m265A]
      omega
    · simp only [Value.resTrueCount]
      omega
    · exact Value.TransportKeptF.trans (v₁ := middle)
        ⟨fun _ _ _ hle hl hΑ hv => hkept.1 hle hl hΑ hv, fun r hr => hkept.2.1 r hr,
          hkept.2.2.1, Value.FoldFieldsKeptV.of_unwrapSole rfl hkept.2.2.2⟩ hkept₂
  case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons
      | deadMutBorrow | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow
      | deadShrBorrow | resLoanVisible | resLoanReserved | activatedResLoan
      | cyclicResLoanVisible | cyclicResBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *

end BorrowCheck.LLBCA
