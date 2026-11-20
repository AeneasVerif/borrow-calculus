module

public import BorrowCheck.LLBCA.Proofs.Typing.RealizedCases266D

/-!
# The realized transport core, case group E: tuples, constructors, folded ADTs (round m266A)

`reports/bc3-wA-m266.md`. Twins of the cases `tuple`, `cons`, `adt` of the step part of `key` in
`transportSubtypeBackwardCoreHKeptF`. The field-by-field construction (`build`) carries one more
invariant: every produced field is realized.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck
open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- Case `tuple` (twin of `:3686`). -/
theorem KeyStepR_m265A.tupleCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value} {τs τs' : List BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .tuple τs) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.tuple τs'))
    (hlen : τs.length = τs'.length)
    (hcomponents : ∀ i (hi : i < τs.length), BC.SubtypeTF D Δ.toBC Γ Α τs[i] τs'[i])
    (hsize : v.workR_m265A + twR_m265A (.tuple τs') < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.tuple τs') := by
  have hsubTF : BC.SubtypeTF D Δ.toBC Γ Α (.tuple τs) (.tuple τs') :=
    .tuple rfl rfl hlen hcomponents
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
  case tuple =>
    intro vs τs₀ hv htype hlenTo htos
    subst hv
    injection htype with hτs
    subst τs₀
    classical
    change Values.WellFormed D Δ Γ Α vs true at hwf
    change Values.AllValidLifetimesH Γ' Γh vs at hvalid
    avl_simp_m266A at hallτ'
    have build : ∀ i, (hi : i ≤ vs.length) →
        ∃ outs : List Value,
          outs.length = i ∧
          (∀ j (hj : j < i) (hjOut : j < outs.length),
            Subtype D Δ Γ Α (Λ ∪ (Value.tuple (outs.take j)).loanSet)
              (vs.get ⟨j, by omega⟩) (outs.get ⟨j, hjOut⟩)) ∧
          (∀ j (hj : j < i) (hjOut : j < outs.length),
            ((outs.get ⟨j, hjOut⟩).toBC = (τs'.get ⟨j, by omega⟩))) ∧
          Values.WellFormed D Δ Γ Α outs true ∧
          Values.workR_m265A outs ≤ Values.workR_m265A (vs.take i) + twListR_m265A (τs'.take i) ∧
          Values.AllValidLifetimesH Γ' Γh outs ∧
          (∀ (Alpha : Finset Lifetime), (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
            Values.hardCount Alpha outs ≤ Values.hardCount Alpha (vs.take i)) ∧
          Values.resTrueCount outs ≤ Values.resTrueCount (vs.take i) ∧
          (∀ j (hj : j < i) (hjOut : j < outs.length),
            (vs.get ⟨j, by omega⟩).TransportKeptF D Δ Γ Α (outs.get ⟨j, hjOut⟩)) ∧
          (∀ w ∈ outs, w.ActRealized0_m257I) := by
      intro i hi
      induction i with
      | zero =>
          exact ⟨[], rfl, (fun _ hj _ => by omega), (fun _ hj _ => by omega), trivial,
            by simp [Values.workR_m265A, twListR_m265A], trivial,
            (fun _ _ => Nat.zero_le _), Nat.zero_le _, (fun _ hj _ => by omega),
            fun _ h => by simp at h⟩
      | succ i ihi =>
          have hiElem : i < vs.length := by omega
          have hiTarget : i < τs'.length := by omega
          obtain ⟨outs, hlenOut, hsubsOut, htosOut, hwfOut, hworkOut, hvalidOut,
              hcleanOut, hrcOut, hkeptsOut, hROut⟩ := ihi (by omega)
          have hΛi : vs[i].loanSet ⊆ Λ ∪ (Value.tuple outs).loanSet := by
            intro ℓ hℓ
            exact Finset.mem_union_left _ (hΛ (loanSet_get_subset_tuple_m266A vs i hiElem hℓ))
          obtain ⟨out, hsubOut, htoOut, hwfOne, hworkOne, hvalidOne, hcleanOne, hrcOne,
              hkeptOne, hROne⟩ :=
            ih hΛi (htos i hiElem)
              (Values.WellFormed.get hwf i hiElem)
              (fun η hη => hHL η (Values.mem_hidden_of_getElem hiElem hη))
              (Values.anchorsDead_get_m266A hAD i hiElem)
              (Values.AllValidLifetimesH.get hvalid i hiElem)
              (BC.Tys.ValidLifetimes.get hallτ' i hiTarget)
              (hcomponents i (by omega)) (by
                have hvWork := Values.workR_get_le_m266A vs i hiElem
                have hτ := twR_tuple_get_m266A τs' i hiTarget
                simp only [Value.workR_m265A] at hsize
                omega)
              (le_trans (Values.resTrueCount_get_le_m266A vs i hiElem)
                (by simpa only [Value.resTrueCount] using hk))
              (hR.get_m266A i hiElem)
          refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
            Values.WellFormed.append_one_m266A hwfOut hwfOne, ?_,
            Values.AllValidLifetimesH.append_one hvalidOut hvalidOne, ?_, ?_, ?_, ?_⟩
          · intro j hj hjOut
            by_cases hji : j < i
            · convert hsubsOut j hji (by omega) using 1
              · rw [List.take_append_of_le_length (by omega)]
              · simp only [List.get_eq_getElem]
                exact List.getElem_append_left (by omega)
            · have hjiEq : j = i := by omega
              subst j
              have htakeOut : outs.take i = outs := (List.take_eq_self_iff outs).mpr (by omega)
              simpa [hlenOut, htakeOut,
                List.take_append_of_le_length (show i ≤ outs.length by omega)] using hsubOut
          · intro j hj hjOut
            by_cases hji : j < i
            · convert htosOut j hji (by omega) using 1
              simp only [List.get_eq_getElem]
              exact congrArg Value.toBC (List.getElem_append_left (by omega))
            · have hjiEq : j = i := by omega
              subst j
              simpa [hlenOut] using htoOut
          · have htakeVs : vs.take (i + 1) = vs.take i ++ [vs[i]] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hiElem]
              rfl
            have htakeTargets : τs'.take (i + 1) = τs'.take i ++ [τs'[i]] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hiTarget]
              rfl
            rw [Values.workR_append_one_m266A, htakeVs, htakeTargets,
              Values.workR_append_one_m266A, twListR_append_one_m265A]
            omega
          · intro Alpha hdead
            have h1 := hcleanOut Alpha hdead
            have h2 := hcleanOne Alpha hdead
            have htakeVs : vs.take (i + 1) = vs.take i ++ [vs[i]] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hiElem]
              rfl
            rw [htakeVs, Values.hardCount_append_one, Values.hardCount_append_one]
            omega
          · have htakeVs : vs.take (i + 1) = vs.take i ++ [vs[i]] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hiElem]
              rfl
            rw [htakeVs, Values.resTrueCount_append_one_m266A,
              Values.resTrueCount_append_one_m266A]
            omega
          · intro j hj hjOut
            by_cases hji : j < i
            · have h := hkeptsOut j hji (by omega)
              simp only [List.get_eq_getElem] at h ⊢
              rwa [List.getElem_append_left (by omega)]
            · have hjiEq : j = i := by omega
              subst j
              simp only [List.get_eq_getElem]
              have hlast : (outs ++ [out])[i]'hjOut = out := by simp [hlenOut]
              rw [hlast]
              exact hkeptOne
          · intro w hw
            rcases List.mem_append.mp hw with hw | hw
            · exact hROut w hw
            · rw [List.mem_singleton.mp hw]
              exact hROne
    obtain ⟨outs, hlenOut, hsubsOut, htosOut, hwfOut, hworkOut, hvalidOut,
        hcleanOut, hrcOut, hkeptsOut, hROut⟩ := build vs.length (by omega)
    have htakeVs : vs.take vs.length = vs := (List.take_eq_self_iff vs).mpr (by omega)
    have htakeTargets : τs'.take vs.length = τs' := (List.take_eq_self_iff τs').mpr (by omega)
    rw [htakeVs, htakeTargets] at hworkOut
    rw [htakeVs] at hrcOut
    have hbcWork := twListR_le_tuple_m265A τs'
    exact ⟨.tuple outs,
      .tuple rfl rfl hlenOut.symm (fun i hi => by
        refine Subtype.narrowLoans (hsubsOut i hi (by omega)) ?_
        intro ℓ hℓ
        simp only [Finset.mem_union] at hℓ ⊢
        rcases hℓ with (hbase | hprefix)
        · rcases hbase with hbase | hother
          · exact Or.inl hbase
          · exact Or.inl (hΛ (tupleLoanSet_mono_m266A
              (fun w hw => by
                simp only [List.mem_append] at hw
                rcases hw with hw | hw
                · exact List.mem_of_mem_take hw
                · exact List.mem_of_mem_drop hw)
              hother))
        · exact Or.inr hprefix),
      (by
        simp only [Value.toBC]
        exact congrArg BC.Ty.tuple
          (Values.toBC_map_eq (by omega) (fun i hi => htosOut i (by omega) hi))),
      hwfOut,
      by
        simp only [Value.workR_m265A]
        omega,
      hvalidOut,
      fun Alpha hdead => by
        have h := hcleanOut Alpha hdead
        simpa only [Value.hardCount, List.take_length] using h,
      by simpa only [Value.resTrueCount] using hrcOut,
      ⟨fun _ _ _ hle hl hΑ hv => Values.FoldsOk.of_get fun j hj => by
        simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj).1 hle hl hΑ
          (Values.FoldsOk.get (show Values.FoldsOk D Δ _ _ _ vs from hv) j (by omega)),
        fun r hr => Values.resKept_of_get (by simp [hlenOut]) (fun j _ hj' => by
          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.1) r hr,
        fun hd => Values.acKept_of_get (by simp [hlenOut]) (fun j _ hj' {_} hdj => by
          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.1
            (by simpa only [List.get_eq_getElem] using hdj)) hd,
        Value.FoldFieldsKeptV.of_fields_plain rfl rfl
          (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (by simp [hlenOut]) (fun j _ hj' => by
            simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.2)⟩,
      .tuple_m266A hROut⟩
  case litUntagged | litHidden | var | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
      | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *
  case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
      | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
    intros
    rename_i htype
    cases htype

/-- Case `cons` (twin of `:4985`). -/
theorem KeyStepR_m265A.consCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    {T : String} {m : Nat} {τs' τs'' μs μs' : List BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .cons T m τs' μs) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.cons T m τs'' μs'))
    (hlenτ : τs'.length = τs''.length)
    (hargs : ∀ j (hj : j < τs'.length), BC.Compat D τs'[j] τs''[j])
    (hlenυ : μs.length = μs'.length)
    (hfields : ∀ k (hk : k < μs.length), BC.SubtypeTF D Δ.toBC Γ Α μs[k] μs'[k])
    (hwTR : ∀ j (hj : j < τs''.length), BC.Ty.WellFormed D Δ.toBC τs''[j])
    (hsize : v.workR_m265A + twR_m265A (.cons T m τs'' μs') < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.cons T m τs'' μs') := by
  have hsubTF : BC.SubtypeTF D Δ.toBC Γ Α (.cons T m τs' μs) (.cons T m τs'' μs') :=
    .cons rfl rfl hlenτ hargs hlenυ hfields hwTR
  have hsubBC := hsubTF.toSubtype
  have hwfτ0 : BC.Ty.WellFormedL D Δ.toBC v.toBC := hwf.toBC
  rw [hto] at hwfτ0
  have hwfτ' : BC.Ty.WellFormedL D Δ.toBC (.cons T m τs'' μs') :=
    (BC.Subtype.wellFormedL_compat hD hsubBC (hto ▸ (hwf.weak hD).toBC_closed)).1.mp hwfτ0
  have hwfτ'C : BC.Ty.WellFormed D Δ.toBC (.cons T m τs'' μs') :=
    hsubBC.wf_fwd hD (hto ▸ (hwf.weak hD).toBCWF)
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
  case cons =>
    intros
    rename_i _ _ αs τs vs ηs ζ φ _ hv hlenTo htos hτ
    injection hτ with hT hn hτs hμ
    subst hT; subst hn; subst hτs; subst hμ
    subst hv
    classical
    obtain ⟨T_d, hd, hshape, hlenβ, hlenτs, hnnlt, hcons, -, -, -, -, hwfvs₁, -⟩ := hwf
    have hnone := hshape.mp rfl
    subst αs
    obtain ⟨rfl, rfl, rfl⟩ := hcons rfl
    have hvalidvs : Values.AllValidLifetimesH Γ' Γh vs := hvalid.2
    have hallμs' : BC.Tys.ValidLifetimes Γ' μs' := by
      avl_simp_m266A at hallτ'
      exact hallτ'
    have build : ∀ i, (hi : i ≤ vs.length) →
        ∃ outs : List Value,
          outs.length = i ∧
          (∀ j (hj : j < i) (hjOut : j < outs.length),
            Subtype D Δ Γ Α (Λ ∪ (Value.tuple (outs.take j)).loanSet)
              (vs.get ⟨j, by omega⟩) (outs.get ⟨j, hjOut⟩)) ∧
          (∀ j (hj : j < i) (hjOut : j < outs.length),
            ((outs.get ⟨j, hjOut⟩).toBC = (μs'.get ⟨j, by omega⟩))) ∧
          Values.WellFormed D Δ Γ Α outs true ∧
          Values.workR_m265A outs ≤ Values.workR_m265A (vs.take i) + twListR_m265A (μs'.take i) ∧
          Values.AllValidLifetimesH Γ' Γh outs ∧
          (∀ (Alpha : Finset Lifetime), (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
            Values.hardCount Alpha outs ≤ Values.hardCount Alpha (vs.take i)) ∧
          Values.resTrueCount outs ≤ Values.resTrueCount (vs.take i) ∧
          (∀ j (hj : j < i) (hjOut : j < outs.length),
            (vs.get ⟨j, by omega⟩).TransportKeptF D Δ Γ Α (outs.get ⟨j, hjOut⟩)) ∧
          (∀ w ∈ outs, w.ActRealized0_m257I) := by
      intro i hi
      induction i with
      | zero =>
          exact ⟨[], rfl, (fun _ hj _ => by omega), (fun _ hj _ => by omega), trivial,
            by simp [Values.workR_m265A, twListR_m265A], trivial,
            (fun _ _ => Nat.zero_le _), Nat.zero_le _, (fun _ hj _ => by omega),
            fun _ h => by simp at h⟩
      | succ i ihi =>
          have hiElem : i < vs.length := by omega
          have hiTarget : i < μs'.length := by omega
          obtain ⟨outs, hlenOut, hsubsOut, htosOut, hwfOut, hworkOut, hvalidOut,
              hcleanOut, hrcOut, hkeptsOut, hROut⟩ := ihi (by omega)
          have hΛi : vs[i].loanSet ⊆ Λ ∪ (Value.tuple outs).loanSet := by
            intro ℓ hℓ
            exact Finset.mem_union_left _ (hΛ (loanSet_get_subset_tuple_m266A vs i hiElem hℓ))
          obtain ⟨out, hsubOut, htoOut, hwfOne, hworkOne, hvalidOne, hcleanOne, hrcOne,
              hkeptOne, hROne⟩ :=
            ih hΛi (htos i hiElem)
              (Values.WellFormed.get hwfvs₁ i hiElem)
              (fun η hη => hHL η (by
                simp only [Value.hidden, List.mem_append]
                exact Or.inr (Values.mem_hidden_of_getElem hiElem hη)))
              (Values.anchorsDead_get_m266A hAD.2 i hiElem)
              (Values.AllValidLifetimesH.get hvalidvs i hiElem)
              (BC.Tys.ValidLifetimes.get hallμs' i hiTarget)
              (hfields i (by omega)) (by
                have hvWork := Values.workR_get_le_m266A vs i hiElem
                have hτ := twR_cons_get_m266A T m τs'' μs' i hiTarget
                simp only [Value.workR_m265A] at hsize
                omega)
              (le_trans (Values.resTrueCount_get_le_m266A vs i hiElem)
                (by simpa only [Value.resTrueCount] using hk))
              (hR.adt_get_m266A i hiElem)
          refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
            Values.WellFormed.append_one_m266A hwfOut hwfOne, ?_,
            Values.AllValidLifetimesH.append_one hvalidOut hvalidOne, ?_, ?_, ?_, ?_⟩
          · intro j hj hjOut
            by_cases hji : j < i
            · convert hsubsOut j hji (by omega) using 1
              · rw [List.take_append_of_le_length (by omega)]
              · simp only [List.get_eq_getElem]
                exact List.getElem_append_left (by omega)
            · have hjiEq : j = i := by omega
              subst j
              have htakeOut : outs.take i = outs := (List.take_eq_self_iff outs).mpr (by omega)
              simpa [hlenOut, htakeOut,
                List.take_append_of_le_length (show i ≤ outs.length by omega)] using hsubOut
          · intro j hj hjOut
            by_cases hji : j < i
            · convert htosOut j hji (by omega) using 1
              simp only [List.get_eq_getElem]
              exact congrArg Value.toBC (List.getElem_append_left (by omega))
            · have hjiEq : j = i := by omega
              subst j
              simpa [hlenOut] using htoOut
          · have htakeVs : vs.take (i + 1) = vs.take i ++ [vs[i]] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hiElem]
              rfl
            have htakeTargets : μs'.take (i + 1) = μs'.take i ++ [μs'[i]] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hiTarget]
              rfl
            rw [Values.workR_append_one_m266A, htakeVs, htakeTargets,
              Values.workR_append_one_m266A, twListR_append_one_m265A]
            omega
          · intro Alpha hdead
            have h1 := hcleanOut Alpha hdead
            have h2 := hcleanOne Alpha hdead
            have htakeVs : vs.take (i + 1) = vs.take i ++ [vs[i]] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hiElem]
              rfl
            rw [htakeVs, Values.hardCount_append_one, Values.hardCount_append_one]
            omega
          · have htakeVs : vs.take (i + 1) = vs.take i ++ [vs[i]] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hiElem]
              rfl
            rw [htakeVs, Values.resTrueCount_append_one_m266A,
              Values.resTrueCount_append_one_m266A]
            omega
          · intro j hj hjOut
            by_cases hji : j < i
            · have h := hkeptsOut j hji (by omega)
              simp only [List.get_eq_getElem] at h ⊢
              rwa [List.getElem_append_left (by omega)]
            · have hjiEq : j = i := by omega
              subst j
              simp only [List.get_eq_getElem]
              have hlast : (outs ++ [out])[i]'hjOut = out := by simp [hlenOut]
              rw [hlast]
              exact hkeptOne
          · intro w hw
            rcases List.mem_append.mp hw with hw | hw
            · exact hROut w hw
            · rw [List.mem_singleton.mp hw]
              exact hROne
    obtain ⟨outs, hlenOut, hsubsOut, htosOut, hwfOut, hworkOut, hvalidOut,
        hcleanOut, hrcOut, hkeptsOut, hROut⟩ := build vs.length (by omega)
    have htakeVs : vs.take vs.length = vs := (List.take_eq_self_iff vs).mpr (by omega)
    have htakeTargets : μs'.take vs.length = μs' := (List.take_eq_self_iff μs').mpr (by omega)
    rw [htakeVs, htakeTargets] at hworkOut
    rw [htakeVs] at hrcOut
    have hsubs : ∀ k (hk : k < vs.length),
        Subtype D Δ Γ Α
          ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
            (Value.tuple (outs.take k)).loanSet)
          vs[k] (outs[k]'(by omega)) := by
      intro k hk
      refine Subtype.narrowLoans (hsubsOut k hk (by omega)) ?_
      intro ℓ hℓ
      simp only [Finset.mem_union] at hℓ ⊢
      rcases hℓ with (hbase | hprefix)
      · rcases hbase with hbase | hother
        · exact Or.inl hbase
        · exact Or.inl (hΛ (tupleLoanSet_mono_m266A
            (fun w hw => by
              simp only [List.mem_append] at hw
              rcases hw with hw | hw
              · exact List.mem_of_mem_take hw
              · exact List.mem_of_mem_drop hw)
            hother))
      · exact Or.inr hprefix
    have hcompatOut : ∀ k (hk : k < outs.length)
        (hk' : k < (T_d.fieldTypes m (List.replicate T_d.lifetimes.length none) τs'').length),
        CompatType D outs[k]
          (T_d.fieldTypes m (List.replicate T_d.lifetimes.length none) τs'')[k] := by
      intro k hk hk'
      obtain ⟨_, ⟨_, hd', _, _, hlenμ, hcμ⟩, _⟩ := BC.Ty.WellFormedL.cons_iff.mp hwfτ'
      obtain rfl := hd.unique hd'
      have hto' : outs[k].toBC = μs'[k]'(by omega) := htosOut k (by omega) (by omega)
      simpa only [CompatType, hto'] using (hcμ k hk' (by omega)).symm
    have htw := twListR_cons_m266A T m τs'' μs'
    refine ⟨.adt T m true none τs'' outs [] none false,
      .adt rfl rfl (by simp) (by simp) hlenτ hargs
        (by simp) (fun h => (h rfl).elim) (by simp) (by simp) (fun h => (h rfl).elim)
        (by omega) (fun k hk => hsubs k hk)
        (by simp),
      (by
        simp only [Value.toBC]
        exact congrArg (BC.Ty.cons T m τs'')
          (Values.toBC_map_eq (by omega) (fun k hk => htosOut k (by omega) (by omega)))),
      ?_, ?_, ?_, ?_, ?_, ?_, .adt_m266A hROut⟩
    · obtain ⟨_, ⟨_, hd', _, _, hlenμ, _⟩, _⟩ := BC.Ty.WellFormedL.cons_iff.mp hwfτ'
      obtain rfl := hd.unique hd'
      refine ⟨T_d, hd, by simp, by simp, by omega, hnnlt, fun _ => ⟨rfl, rfl, rfl⟩,
        by simp, ?_, ?_, by simp, hwfOut, (BC.Ty.WellFormed.cons_iff.mp hwfτ'C).1⟩
      · simp only [↓reduceIte, BC.TypeDecl.fieldTypesExists_replicate_none]
        omega
      · simp only [↓reduceIte, BC.TypeDecl.fieldTypesExists_replicate_none]
        exact hcompatOut
    · simp only [Value.workR_m265A]
      omega
    · exact ⟨by simp [BC.LftValid], hvalidOut⟩
    · intro Alpha hdead
      have h := hcleanOut Alpha hdead
      simpa only [Value.hardCount, List.take_length] using h
    · simpa only [Value.resTrueCount] using hrcOut
    · refine ⟨?_, fun r hr => Values.resKept_of_get (by simp [hlenOut]) (fun j _ hj' => by
          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.1) r hr,
        fun hd => by
          simp only [Value.AnchorsDead, Value.AnchorsContained] at hd ⊢
          have hk := Values.acKept_of_get (outs := outs) (by simp [hlenOut])
            (fun j _ hj' {_} hdj => by
              simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.1
                (by simpa only [List.get_eq_getElem] using hdj)) hd.2
          exact ⟨⟨.emptyDead rfl, hk.1⟩, hk.2⟩,
        Value.FoldFieldsKeptV.of_fields_plain rfl rfl
          (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (by simp [hlenOut]) (fun j _ hj' => by
            simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.2)⟩
      intro _ _ _ hle hl hΑ hv
      refine ⟨Or.inl (.emptyDead rfl), Values.FoldsOk.of_get fun j hj => ?_⟩
      have hfo := Values.FoldsOk.get hv.2 j (by omega)
      simp only [Option.toList_none, List.flatMap_nil, List.map_nil,
        BC.LftCtx.extend_nil_nil] at hfo ⊢
      simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj).1 hle hl hΑ hfo
  case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | deadMutBorrow
      | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *
  case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
      | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
    intros
    rename_i htype
    cases htype

/-- Case `adt` (twin of `:4458`). -/
theorem KeyStepR_m265A.adtCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    {T : String} {T_d0 : BC.TypeDecl}
    {βs βs' : List (Option Lifetime)} {τs' τs'' : List BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .adt T (βs.map BC.LftVar.ofOpt) τs')
    (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.adt T (βs'.map BC.LftVar.ofOpt) τs''))
    (hdB : D.HasTypeDecl T T_d0)
    (hlenα : βs.length = βs'.length)
    (hlft : ∀ i (hi : i < βs.length), BC.LftComp Γ (T_d0.lftVariance i) βs[i] βs'[i])
    (hlenτ : τs'.length = τs''.length)
    (hargs : ∀ j (hj : j < τs'.length),
      BC.SubtypeVTF D Δ.toBC Γ (T_d0.tyVarVariance j) τs'[j] τs''[j])
    (hcall : ∀ j (hj : j < τs'.length), T_d0.varIsCall j = true →
      BC.SubtypeMV D Δ.toBC Γ .fnptr (T_d0.tyVarVariance j) τs'[j] τs''[j])
    (hwTR : ∀ j (hj : j < τs''.length), BC.Ty.WellFormed D Δ.toBC τs''[j])
    (hwSR : ∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ.toBC τs'[j])
    (hsize : v.workR_m265A + twR_m265A (.adt T (βs'.map BC.LftVar.ofOpt) τs'') < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.adt T (βs'.map BC.LftVar.ofOpt) τs'') := by
  have hsubTF : BC.SubtypeTF D Δ.toBC Γ Α (.adt T (βs.map BC.LftVar.ofOpt) τs')
      (.adt T (βs'.map BC.LftVar.ofOpt) τs'') :=
    .adt rfl rfl hdB hlenα hlft hlenτ hargs hcall hwTR hwSR
  have hsubBC := hsubTF.toSubtype
  have hwfτ : BC.Ty.WellFormedL D Δ.toBC v.toBC := hwf.toBC
  rw [hto] at hwfτ
  have hwfτ' : BC.Ty.WellFormedL D Δ.toBC (.adt T (βs'.map BC.LftVar.ofOpt) τs'') :=
    (BC.Subtype.wellFormedL_compat hD hsubBC (hto ▸ (hwf.weak hD).toBC_closed)).1.mp hwfτ
  have hwfτ'C : BC.Ty.WellFormed D Δ.toBC (.adt T (βs'.map BC.LftVar.ofOpt) τs'') :=
    hsubBC.wf_fwd hD (hto ▸ (hwf.weak hD).toBCWF)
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
  case adt =>
    intros
    rename_i _ nn αs τs vs ηs ζ φ hv hτ
    subst hv
    have hsome : ∃ lfts, αs = some lfts := by
      cases αs with
      | none =>
          obtain ⟨Td, hd, hshape, _⟩ := hwf
          simp at hshape
      | some lfts => exact ⟨lfts, rfl⟩
    obtain ⟨⟨lfts, θ₀⟩, rfl⟩ := hsome
    simp only [Option.map_some, Option.getD_some] at hτ
    injection hτ with hT hβ hτs
    subst hT; subst hτs
    rw [coeLfts_eq_map_m266A, BC.LftVar.map_ofOpt_inj] at hβ
    subst βs
    have hRvs := Value.ActRealized0_m257I.adt_mem_m266A hR
    have hbcsub :
        BC.Subtype D Δ.toBC Γ Α (.adt T (lfts.map BC.LftVar.ofOpt) τs')
          (.adt T (βs'.map BC.LftVar.ofOpt) τs'') :=
      .adtOld rfl rfl hdB hlenα hlft hlenτ (fun j hj => by
        unfold BC.TypeDecl.adtMode
        split
        · exact hcall j hj ‹_›
        · exact (hargs j hj).toSubtypeV)
    obtain ⟨T_d, hd, hshape, hlenβ, hlenτs, hnnlt, -, hnc, hlenvf, -, hhas,
      hwfvs₁, hwfvs₂⟩ := hwf
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
      at hlenvf hhas
    obtain ⟨hηnd, hηlen'⟩ := And.intro (hnc rfl).2 (hnc rfl).1
    obtain ⟨hηlen, -⟩ := hnc rfl
    obtain rfl := hd.unique hdB
    obtain ⟨hlenl, hθshape, hθwf, hθsub⟩ := hlenβ lfts θ₀ rfl
    have hlenβ' : βs'.length = T_d.lifetimes.length := by omega
    have hcC : ∀ t ∈ τs', t.Closed := fun t ht =>
      BC.Ty.WellFormed.closed _ (hwfvs₂ t ht)
    have hcT : ∀ t ∈ τs'', t.Closed := fun t ht =>
      BC.Ty.WellFormed.closed _ ((BC.Ty.WellFormed.adt_iff.mp hwfτ'C).2.1 t ht)
    have hcompArgs : ∀ j (hj : j < τs'.length), BC.Compat D τs'[j] τs''[j] := by
      intro j hj
      exact BC.Compat.ofShapeRec
        ((BC.Ty.WellFormedL.adt_iff.mp hwfτ).2 _ (List.getElem_mem hj))
        ((BC.Ty.WellFormedL.adt_iff.mp hwfτ').2 _ (List.getElem_mem (by omega)))
        (hcC _ (List.getElem_mem hj)) (hcT _ (List.getElem_mem (by omega)))
        (hargs j hj).toSubtypeV.toShape
    have hokf : BC.SubstWfOk D T_d Δ.toBC τs' τs'' :=
      ⟨hD, hlenτs.symm, hlenτs.symm.trans hlenτ,
        (BC.Ty.WellFormedL.adt_iff.mp hwfτ).2,
        (BC.Ty.WellFormedL.adt_iff.mp hwfτ').2,
        List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
          simp only [List.length_map] at h₀ h₁
          simp only [List.getElem_map]
          exact (hargs i h₀).toSubtypeV.toShape), hcC, hcT⟩
    have hfsub : ∀ (m : Nat) k
        (hk : k < (T_d.fieldTypesExists m lfts τs' (ηs.map some)).length),
        BC.Subtype D Δ.toBC Γ Α
          (T_d.fieldTypesExists m lfts τs' (ηs.map some))[k]
          ((T_d.fieldTypesExists m βs' τs'' (ηs.map some))[k]'(by
            simpa only [BC.TypeDecl.length_fieldTypesExists] using hk)) :=
      fun m => BC.TypeDecl.fieldTypesExists_subtype (hD.consistent hd)
        (hD.wfVarianceCond hd) (hD.wellFormedCtors hd) (hD.wfCall hd) hokf
        hlenα hlft hlenτ (fun j hj => by
          unfold BC.TypeDecl.adtMode
          split
          · exact hcall j hj ‹_›
          · exact (hargs j hj).toSubtypeV) hwfvs₂
        (BC.Ty.WellFormed.adt_iff.mp hwfτ'C).2.1
    have hlenf : ∀ m : Nat,
        (T_d.fieldTypesExists m lfts τs' (ηs.map some)).length =
          (T_d.fieldTypesExists m βs' τs'' (ηs.map some)).length := by
      intro m; simp [BC.TypeDecl.length_fieldTypesExists]
    have hhasType : ∀ k (hk : k < vs.length)
          (hk' : k < (T_d.fieldTypesExists nn βs' τs'' (ηs.map some)).length),
          HasType D Δ (Γ.killOpt ζ) Α vs[k]
            (T_d.fieldTypesExists nn βs' τs'' (ηs.map some))[k] := by
      intro k hk hk'
      have hsubμ := hhas trivial k hk (by rw [hlenf nn]; exact hk')
      exact BC.Subtype.trans hsubμ
        ((hfsub nn k (by rw [hlenf nn]; exact hk')).mono (BC.Ctx.Le.kill_self Γ ζ))
    have hcompatType : ∀ k (hk : k < vs.length)
          (hk' : k < (T_d.fieldTypesExists nn βs' τs'' (ηs.map some)).length),
          CompatType D vs[k] (T_d.fieldTypesExists nn βs' τs'' (ηs.map some))[k] := by
      intro k hk hk'
      have hsubμ := hhasType k hk hk'
      exact BC.Subtype.toCompatRec hD hsubμ (Values.WellFormed.get hwfvs₁ k hk).toBC
    obtain ⟨⟨Td', hd', -, -⟩, -, -⟩ := BC.Ty.WellFormed.adt_iff.mp hwfτ'C
    obtain rfl := hd.unique hd'
    refine ⟨.adt T nn false (some (βs', θ₀)) τs'' vs ηs ζ φ,
      .adt rfl rfl (by simp) (by simp) hlenτ hcompArgs
        (fun xs θ ys θ' hx hy => by
          simp only [Option.some.injEq, Prod.mk.injEq] at hx hy
          obtain ⟨rfl, rfl⟩ := hx
          obtain ⟨rfl, rfl⟩ := hy
          rw [coeLfts_eq_map_m266A, coeLfts_eq_map_m266A]
          exact ⟨rfl, hbcsub⟩)
        (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (fun h => (h rfl).elim)
        rfl (fun k _ => .refl rfl)
        (fun _ => by
          exact ⟨T_d, βs', θ₀, rfl, fun h => absurd h (by decide), hd, hlenβ', hnnlt, hηlen,
            fun τf hτf k hk hk' => by
            subst hτf
            simpa only [BC.TypeDecl.fieldTypesExists, BC.Constructor.types,
              List.getElem_map, HasType] using
              hhasType k (by simpa using hk) (by
                simpa only [BC.TypeDecl.length_fieldTypesExists, BC.Constructor.types,
                  List.length_map] using hk')⟩),
      (by simp only [Value.toBC, coeLfts_eq_map_m266A]), ?_, ?_, ?_,
      fun _ _ => Nat.le_refl _, Nat.le_refl _,
        ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_adt_header⟩, .adt_m266A hRvs⟩
    · refine ⟨T_d, hd, by simp,
        (by
          intro xs θ hx
          simp only [Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          exact ⟨hlenβ', hθshape, hθwf,
            BC.SharedSubtype.trans hD hθwf hθsub hbcsub.toShared⟩), by omega,
        hnnlt, by simp, fun _ => ⟨hηlen, hηnd⟩, ?_, ?_, ?_, hwfvs₁,
        (BC.Ty.WellFormed.adt_iff.mp hwfτ'C).2.1⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
        rw [hlenvf, hlenf nn]
      · intro k hk hk'
        exact hcompatType k hk hk'
      · intro _ k hk hk'
        exact hhasType k hk hk'
    · have h₁ := twListR_adt_m266A T (βs'.map BC.LftVar.ofOpt) τs''
      have h₂ := sizeOf_le_map_ofOpt_m266A βs'
      simp only [Value.workR_m265A, Option.map_some, Option.some.sizeOf_spec]
      omega
    · simp only [Value.AllValidLifetimesH] at hvalid ⊢
      rw [BC.Ty.ValidLifetimes_adt] at hallτ'
      refine ⟨liveLfts_of_validOrBound_m266A hallτ'.1, ?_, hvalid.2.2⟩
      intro τ hτ
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
      exact hallτ'.2 _ (List.getElem_mem hj)
  case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | cons | deadMutBorrow
      | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *
  case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
      | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
    intros
    rename_i htype
    cases htype

end BorrowCheck.LLBCA
