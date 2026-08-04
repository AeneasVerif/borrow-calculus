import BorrowCheck.LLBCA.Proofs.Subtyping.TransportForgettableBackward
import BorrowCheck.LLBCA.Proofs.Subtyping.SubtypeTrans
import BorrowCheck.LLBCA.Typing
import BorrowCheck.BC.Proofs.Reorganization

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem subtypeSequence.append_one {Γ : LftCtx} {τ_f τ' : BC.Value}
    {τs : List BC.Value}
    (hseq : subtypeSequence Γ τ_f τs)
    (hsub : BC.Subtype Γ (latestFuture τ_f τs) τ') :
    subtypeSequence Γ τ_f (τs ++ [τ']) := by
  induction τs generalizing τ_f with
  | nil =>
      simpa [subtypeSequence, latestFuture] using hsub
  | cons τ τs ih =>
      exact ⟨hseq.1, ih hseq.2 hsub⟩

@[simp] theorem latestFuture_append_one (τ_f τ' : BC.Value)
    (τs : List BC.Value) :
    latestFuture τ_f (τs ++ [τ']) = τ' := by
  induction τs generalizing τ_f with
  | nil => rfl
  | cons τ τs ih => exact ih τ

private theorem exists_freshLoanOutside (Λ : Finset LoanId) :
    ∃ ℓ, ℓ ∉ Λ := by
  let n := (Λ.toList.map LLBC.LoanId.id).foldr Nat.max 0 + 1
  refine ⟨⟨n⟩, ?_⟩
  intro hmem
  have hid : n ∈ Λ.toList.map LLBC.LoanId.id :=
    List.mem_map.mpr ⟨⟨n⟩, by simpa using hmem, rfl⟩
  have hle : ∀ (xs : List Nat) (k : Nat),
      k ∈ xs → k ≤ xs.foldr Nat.max 0 := by
    intro xs
    induction xs with
    | nil =>
        intro k hk
        simp at hk
    | cons x xs ih =>
        intro k hk
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih k hk) (Nat.le_max_right _ _)
  exact (Nat.not_succ_le_self _) (hle _ n hid)

private noncomputable def bcValueWork (τ : BC.Value) : Nat :=
  4 * (sizeOf τ + 1)

private noncomputable def bcListWork : List BC.Value → Nat
  | [] => 0
  | τ :: τs => bcValueWork τ + bcListWork τs

@[simp] private theorem bcListWork_append_one
    (τs : List BC.Value) (τ : BC.Value) :
    bcListWork (τs ++ [τ]) = bcListWork τs + bcValueWork τ := by
  induction τs with
  | nil => simp [bcListWork]
  | cons τ' τs ih =>
      simp only [List.cons_append, bcListWork, ih, Nat.add_assoc]

private noncomputable def Value.transportWork : Value → Nat
  | .lit lv => 1 + sizeOf lv
  | .pair v₁ v₂ => 1 + v₁.transportWork + v₂.transportWork
  | .mutLoan _ α₀ α τ_f τs =>
      1 + sizeOf α₀ + sizeOf α +
        bcValueWork τ_f + bcListWork τs + τs.length
  | .mutBorrow _ α₀ α τ_p v =>
      1 + sizeOf α₀ + sizeOf α + sizeOf τ_p + v.transportWork
  | .deadMutBorrow α τ_p τ_c none =>
      1 + sizeOf α + sizeOf τ_p + sizeOf τ_c
  | .deadMutBorrow α τ_p τ_c (some v) =>
      1 + sizeOf α + sizeOf τ_p + sizeOf τ_c + v.transportWork
  | .virtualMutLoan α₀ α v τ_f τs =>
      1 + sizeOf α₀ + sizeOf α + v.transportWork +
        bcValueWork τ_f + bcListWork τs + τs.length
  | .fakeMutLoan α v => 1 + sizeOf α + v.transportWork
  | .shrLoan _ α v => 1 + sizeOf α + v.transportWork
  | .shrBorrow _ P α₀ τ₀ α τ =>
      1 + sizeOf P + sizeOf α₀ + sizeOf τ₀ + sizeOf α + sizeOf τ
  | .deadShrBorrow α τ none => 1 + sizeOf α + sizeOf τ
  | .deadShrBorrow α τ (some v) =>
      1 + sizeOf α + sizeOf τ + v.transportWork
  | .box v => 1 + v.transportWork
  | .bot none τ => 1 + sizeOf τ
  | .bot (some v) τ => 1 + v.transportWork + sizeOf τ

/-- LLBCα subtyping is antitone in the set of loan identifiers reserved by
    the surrounding value. -/
theorem Subtype.antiLoanSet {Γ : LftCtx} {Λ Λ' : Finset LoanId}
    {v v' : Value}
    (hΛ : Λ ⊆ Λ')
    (hsub : Subtype Γ Λ' v v') :
    Subtype Γ Λ v v' := by
  revert Λ
  change (fun (_ : Subtype Γ Λ' v v') =>
    ∀ {Λ_target}, Λ_target ⊆ Λ' →
      Subtype Γ Λ_target v v') hsub
  refine Subtype.rec (t := hsub)
    (motive_1 := fun Λ_source source target
      (_ : Subtype Γ Λ_source source target) =>
      ∀ {Λ_target}, Λ_target ⊆ Λ_source →
        Subtype Γ Λ_target source target)
    (motive_2 := fun α inside value
      (_ : Forgettable Γ α inside value) => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_1 =>
    intro Λ' v v' hv Λ hΛ
    exact .refl hv
  case refine_2 =>
    intro Λ' v v' ℓ α₀ α β τ_p τ'_p v_c v'_c
      hv hv' hα hpromise hinner ih Λ hΛ
    exact .mutBorrow hv hv' hα hpromise (ih hΛ)
  case refine_3 =>
    intro Λ' v v' α β τ_p τ'_p τ_c τ'_c v_inner
      hv hv' hα hpromise hcurrent Λ hΛ
    exact .deadMutBorrow hv hv' hα hpromise hcurrent
  case refine_4 =>
    intro Λ' v v' ℓ P α₀ τ₀ α β τ τ'
      hv hv' hα hshared Λ hΛ
    exact .shrBorrow hv hv' hα hshared
  case refine_5 =>
    intro Λ' v v' α β τ τ' v_inner
      hv hv' hα hshared Λ hΛ
    exact .deadShrBorrow hv hv' hα hshared
  case refine_6 =>
    intro Λ' v v' ℓ α₀ α β τ_f τ_seq τ'_seq
      hv hv' hα hprefix hseq Λ hΛ
    exact .mutLoan hv hv' hα hprefix hseq
  case refine_7 =>
    intro Λ' v v' v_inner v'_inner α₀ α β τ_f τ_v
      τ_seq τ'_seq hv hv' hα hprefix hinner hseq hto hbase
      hforget ih _ Λ hΛ
    exact .virtualMutLoan hv hv' hα hprefix (ih hΛ) hseq hto
      hbase hforget
  case refine_8 =>
    intro Λ' v v' v_inner v'_inner α β
      hv hv' hα hinner ih Λ hΛ
    exact .fakeMutLoan hv hv' hα (ih hΛ)
  case refine_9 =>
    intro Λ' v v' v_inner α₀ α τ_f τ_seq vl
      hv hdead hlen hfirst hlast hsteps htos ih Λ hΛ
    exact .virtualMutLoanDeadLeft vl hv hdead hlen hfirst hlast
      (fun i hi => ih i hi hΛ) htos
  case refine_10 =>
    intro Λ' v v' v_inner α hv hdead hinner ih Λ hΛ
    exact .fakeMutLoanDeadLeft hv hdead (ih hΛ)
  case refine_11 =>
    intro Λ' v v' v_inner v'_inner ℓ α β
      hv hv' hα hinner ih Λ hΛ
    exact .shrLoan hv hv' hα (ih hΛ)
  case refine_12 =>
    intro Λ' v v' v_inner ℓ α hv hdead hinner ih Λ hΛ
    exact .shrLoanDeadLeft hv hdead (ih hΛ)
  case refine_13 =>
    intro Λ' v v' v_inner v'_inner hv hv' hinner ih Λ hΛ
    exact .box hv hv' (ih hΛ)
  case refine_14 =>
    intro Λ' v v' v₁ v₂ v'₁ v'₂ hv hv'
      hleft hright ihleft ihright Λ hΛ
    exact .pair hv hv' (ihleft hΛ)
      (ihright (Finset.union_subset_union hΛ Finset.Subset.rfl))
  case refine_15 =>
    intro Λ' v v' v_inner v'_inner τ_b hv hv'
      hinner hforget hcompat ih _ Λ hΛ
    exact .bot hv hv' (ih hΛ) hforget hcompat
  case refine_16 =>
    intro Λ' v v' τ τ_b hv hv' hcompat Λ hΛ
    exact .botBotEmpty hv hv' hcompat
  case refine_17 =>
    intro Λ' v v' v_inner τ τ_b τ_v hv hv'
      hcompat hto hinner Λ hΛ
    exact .botBotSameValue hv hv' hcompat hto hinner
  case refine_18 =>
    intro Λ' v v' v_inner w_inner τ τ' hv hv'
      hcompat hinner hforget hinnerCompat ih _ Λ hΛ
    exact .botBotValue hv hv' hcompat (ih hΛ) hforget hinnerCompat
  case refine_19 =>
    intro Λ' v v' α τ_p τ_c hv hdead hforget hcompat
      hinnerCompat _ Λ hΛ
    exact .mutBorrowDeadRight hv hdead hforget hcompat hinnerCompat
  case refine_20 =>
    intro Λ' v v' α τ hv hdead hforget hinnerCompat _ Λ hΛ
    exact .shrBorrowDeadRight hv hdead hforget hinnerCompat
  case refine_21 =>
    intro Λ' v v' v_inner v'_inner α τ_f τ_v τ_seq
      hv hv' hlive hinner hforget hto hbase hseq ih _ Λ hΛ
    exact .virtualMutLoanRight hv hv' hlive (ih hΛ) hforget hto
      hbase hseq
  case refine_22 =>
    intro Λ' v v' v_inner v'_inner α hv hv'
      hinner ih Λ hΛ
    exact .fakeMutLoanRight hv hv' (ih hΛ)
  case refine_23 =>
    intro Λ' v v' v_inner v'_inner ℓ α hv hv'
      hfresh hinner ih Λ hΛ
    have hfresh' : ℓ ∉ Λ := fun hmem => hfresh (hΛ hmem)
    exact .shrLoanRight hv hv' hfresh'
      (ih (Finset.insert_subset_insert ℓ hΛ))
  case refine_24 => intros; trivial
  case refine_25 => intros; trivial
  case refine_26 => intros; trivial
  case refine_27 => intros; trivial
  case refine_28 => intros; trivial
  case refine_29 => intros; trivial
  case refine_30 => intros; trivial
  case refine_31 => intros; trivial
  case refine_32 => intros; trivial
  case refine_33 => intros; trivial
  case refine_34 => intros; trivial
  case refine_35 => intros; trivial

/-- Transport BC subtyping back to LLBCα. Concrete mutable loans must have
    live current lifetimes because they contain no value that
    `Subtype-MutableLoan-Dead-Left` could expose (we may eliminate
    virtual mutable loans or fake mutable loans through subtyping, but real
    mutable loans can only be eliminated by reorganizing the context).

    This is a key lemma to prove the case `Subtype-VirtualMutableLoan-Right`
    of the theorem that states that there is a forward simulation when
    applying `Reorg-Subtype` (the proof of `transportSubtypeBackward` itself
    actually also has to do something similar in the case `Subtype-VirtualMutableLoan-Right`),
    and when proving the cases `ReorgEnd-VirtualMutLoan` and `ReorgEnd-MutableBorrow-Kill` of
    the forward simulation about `ReorgEnd`.

    For the `ReorgEnd` theorems in particular, the key difficulty is to prove that
    the shared views over the mutable loan are preserved: the idea is to prove that
    there exists a sequence of subtypes (by means of this theorem) that satisfies the
    stored future views, then use the fact that shared views are preserved by subtyping
    (see the shared view preservation theorem). As we need the precondition `v.MutLoansLive Γ`,
    the proof of simulation about reorganization must end the inner mutable loans before
    ending the outer mutable borrows.
-/
theorem transportSubtypeBackward
    {Γ : LftCtx} {Λ : Finset LoanId} {v : Value} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hΛ : v.loanSet ⊆ Λ)
    (hml : v.MutLoansLive Γ)
    (hwf : v.WellFormed Γ)
    (hto : ToBC v τ)
    (hsub : BC.Subtype Γ τ τ') :
    ∃ v', Subtype Γ Λ v v' ∧ ToBC v' τ' := by
  have key : ∀ n,
      (∀ {Γ : LftCtx} {Λ : Finset LoanId} {v : Value}
        {τ τ' : BC.Value},
        LftCtxWellFormed Γ →
        v.loanSet ⊆ Λ →
        ToBC v τ → v.WellFormed Γ →
        v.MutLoansLive Γ →
        BC.Subtype Γ τ τ' →
        v.transportWork + bcValueWork τ' < n →
        ∃ v', Subtype Γ Λ v v' ∧ ToBC v' τ' ∧
          v'.WellFormed Γ ∧ v'.MutLoansLive Γ ∧
          v'.transportWork ≤ v.transportWork + bcValueWork τ') ∧
      (∀ {Γ : LftCtx} {Λ₀ Λ : Finset LoanId}
        {v : Value} {τ : BC.Value} {τs : List BC.Value},
        LftCtxWellFormed Γ →
        Λ₀ ⊆ Λ →
        v.loanSet ⊆ Λ →
        ToBC v τ → v.WellFormed Γ →
        v.MutLoansLive Γ →
        subtypeSequence Γ τ τs →
        v.transportWork + bcListWork τs + τs.length < n →
        ∃ v', subtypedValSequence Γ Λ₀ v τs v' ∧
          ToBC v' (latestFuture τ τs) ∧
          v'.WellFormed Γ ∧ v'.MutLoansLive Γ ∧
          v'.transportWork ≤ v.transportWork + bcListWork τs) := by
    intro n
    induction n with
    | zero =>
        constructor
        · intro Γ Λ v τ τ' hΓ hΛ hto hwf hml hsub hsize
          omega
        · intro Γ Λ₀ Λ v τ τs hΓ hΛ₀ hΛ hto hwf hml hseq hsize
          omega
    | succ n ih =>
        constructor
        · intro Γ Λ v τ τ' hΓ hΛ hto hwf hml hsub hsize
          cases hsub with
          | refl heq =>
              subst heq
              exact ⟨v, .refl rfl, hto, hwf, hml, by omega⟩
          | bot hsource htarget hforget hcompat =>
              subst hsource
              subst htarget
              have hforgetV : Forgettable Γ none false v :=
                transportForgettableBackward hwf hto hforget
              exact ⟨.bot (some v) _, .bot rfl rfl (.refl rfl)
                hforgetV ⟨τ, hto, BC.Compat.symm hcompat⟩,
                .bot rfl rfl, ⟨hforgetV,
                  ⟨τ, hto, BC.Compat.symm hcompat⟩, hwf⟩, hml,
                by
                  simp only [Value.transportWork, bcValueWork,
                    BC.Value.bot.sizeOf_spec]
                  omega⟩
          | mutBorrowDeadRight htarget hdead hforget hpc hcompat =>
              subst htarget
              have hforgetV : Forgettable Γ none false v :=
                transportForgettableBackward hwf hto hforget
              exact ⟨.deadMutBorrow _ _ _ (some v),
                .mutBorrowDeadRight rfl hdead hforgetV hpc
                  ⟨τ, hto, hcompat⟩,
                .deadMutBorrow rfl rfl,
                ⟨hpc, hdead, ⟨τ, hto, hcompat⟩,
                  hforgetV, hwf⟩, hml,
                by
                  simp only [Value.transportWork, bcValueWork,
                    BC.Value.mutBorrow.sizeOf_spec]
                  omega⟩
          | shrBorrowDeadRight htarget hdead hforget hcompat =>
              subst htarget
              have hforgetV : Forgettable Γ none false v :=
                transportForgettableBackward hwf hto hforget
              exact ⟨.deadShrBorrow _ _ (some v),
                .shrBorrowDeadRight rfl hdead hforgetV
                  ⟨τ, hto, hcompat⟩,
                .deadShrBorrow rfl rfl,
                ⟨hdead, ⟨τ, hto, hcompat⟩, hforgetV, hwf⟩, hml,
                by
                  simp only [Value.transportWork, bcValueWork,
                    BC.Value.shrBorrow.sizeOf_spec]
                  omega⟩
          | mutLoanRight hsource htarget hinner hforget =>
              subst hsource
              subst htarget
              rename_i α τ_inner
              cases α with
              | none =>
                  obtain ⟨v', hsubV, hto', hwf', hml', hwork'⟩ :=
                    ih.1 hΓ hΛ hto hwf hml hinner (by
                      simp only [bcValueWork,
                        BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                      omega)
                  exact ⟨.fakeMutLoan none v',
                    .fakeMutLoanRight rfl rfl hsubV,
                    .fakeMutLoan rfl hto' rfl, hwf', hml',
                    by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.mutLoan.sizeOf_spec] at hwork' ⊢
                      omega⟩
              | some α =>
                  by_cases hlive : BC.LftLive Γ α
                  · have hforgetV : Forgettable Γ (some α) true v :=
                      transportForgettableBackward hwf hto hforget
                    exact ⟨.virtualMutLoan α α v _ [],
                      .virtualMutLoanRight rfl rfl hlive (.refl rfl)
                        hforgetV hto hinner trivial,
                      .virtualMutLoan rfl rfl,
                      ⟨hwf, BC.LftLe.refl rfl,
                        ⟨τ, hto, hinner⟩, trivial, hforgetV⟩, hml,
                      by
                        simp only [Value.transportWork, bcValueWork,
                          bcListWork, List.length_nil,
                          BC.Value.mutLoan.sizeOf_spec,
                          Option.some.sizeOf_spec]
                        omega⟩
                  · have hdead : BC.LftDead Γ (some α) := .mem hlive
                    have hinner' :=
                      hinner.mono (BC.Ctx.Le.kill_dead_reverse hdead)
                    obtain ⟨v', hsubV, hto', hwf', hml', hwork'⟩ :=
                      ih.1 hΓ hΛ hto hwf hml hinner' (by
                        simp only [bcValueWork,
                          BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                        omega)
                    exact ⟨.fakeMutLoan (some α) v',
                      .fakeMutLoanRight rfl rfl hsubV,
                      .fakeMutLoan rfl hto' rfl, hwf', hml',
                      by
                        simp only [Value.transportWork, bcValueWork,
                          BC.Value.mutLoan.sizeOf_spec] at hwork' ⊢
                        omega⟩
          | mutLoanSame hsource htarget hinner =>
              subst hsource
              subst htarget
              obtain ⟨v', hsubV, hto', hwf', hml', hwork'⟩ :=
                ih.1 hΓ hΛ hto hwf hml hinner (by
                  simp only [bcValueWork,
                    BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                  omega)
              exact ⟨.fakeMutLoan _ v',
                .fakeMutLoanRight rfl rfl hsubV,
                .fakeMutLoan rfl hto' rfl, hwf', hml',
                by
                  simp only [Value.transportWork, bcValueWork,
                    BC.Value.mutLoan.sizeOf_spec] at hwork' ⊢
                  omega⟩
          | shrLoanRight hsource htarget hinner =>
              subst hsource
              subst htarget
              obtain ⟨ℓ, hfresh⟩ := exists_freshLoanOutside Λ
              obtain ⟨v', hsubV, hto', hwf', hml', hwork'⟩ :=
                ih.1 hΓ (Finset.Subset.trans hΛ
                    (Finset.subset_insert ℓ Λ)) hto hwf hml hinner (by
                    simp only [bcValueWork,
                      BC.Value.shrLoan.sizeOf_spec] at hsize ⊢
                    omega)
              exact ⟨.shrLoan ℓ _ v',
                .shrLoanRight rfl rfl hfresh hsubV,
                .shrLoan rfl hto' rfl, hwf', hml',
                by
                  simp only [Value.transportWork, bcValueWork,
                    BC.Value.shrLoan.sizeOf_spec] at hwork' ⊢
                  omega⟩
          | mutBorrow hsource htarget hα hpromise hcurrent =>
              subst hsource
              subst htarget
              rename_i α β τ_p τ'_p τ_c τ'_c
              cases hto with
              | mutBorrow hv htoInner htype =>
                  injection htype
                  subst_vars
                  rename_i ℓ α₀ α τ_p v_c τ_c
                  have hΛInner : v_c.loanSet ⊆ Λ := by
                    intro k hk
                    exact hΛ (by
                      rw [Value.loanSet_mutBorrow]
                      exact Finset.mem_insert_of_mem hk)
                  obtain ⟨v', hsubV, hto', hwf', hml', hwork'⟩ :=
                    ih.1 hΓ hΛInner htoInner hwf.2.2 hml hcurrent (by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.mutBorrow.sizeOf_spec] at hsize ⊢
                      omega)
                  obtain ⟨τ_compat, htoCompat, hcompat⟩ := hwf.2.1
                  have hcompatEq : τ_compat = τ_c :=
                    htoCompat.toBC_eq.symm.trans htoInner.toBC_eq
                  subst τ_compat
                  have hcompat' : BC.Compat τ'_c τ'_p :=
                    BC.Compat.trans (BC.Compat.symm hcurrent.toCompat)
                      (BC.Compat.trans hcompat
                        (BC.Compat.symm hpromise.toCompat))
                  exact ⟨.mutBorrow ℓ α₀ β τ'_p v',
                    .mutBorrow rfl rfl hα hpromise hsubV,
                    .mutBorrow rfl hto' rfl,
                    ⟨BC.LftLe.trans hα hwf.1,
                      ⟨τ'_c, hto', hcompat'⟩, hwf'⟩, hml',
                    by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.mutBorrow.sizeOf_spec] at hwork' ⊢
                      omega⟩
              | deadMutBorrow hv htype =>
                  injection htype
                  subst_vars
                  rename_i α τ_p τ_c v_inner
                  cases v_inner with
                  | none =>
                      exact ⟨.deadMutBorrow β τ'_p τ'_c none,
                        .deadMutBorrow rfl rfl hα hpromise hcurrent,
                        .deadMutBorrow rfl rfl,
                        ⟨BC.Compat.trans hpromise.toCompat
                            (BC.Compat.trans hwf.1 hcurrent.toCompat),
                          BC.LftDead.leDead hwf.2 hα⟩, trivial,
                        by
                          simp only [Value.transportWork, bcValueWork,
                            BC.Value.mutBorrow.sizeOf_spec]
                          omega⟩
                  | some v_inner =>
                      have hbc : BC.Subtype Γ
                          (.mutBorrow α τ_p τ_c)
                          (.mutBorrow β τ'_p τ'_c) :=
                        .mutBorrow rfl rfl hα hpromise hcurrent
                      obtain ⟨τ_compat, htoCompat, hcompat⟩ :=
                        hwf.2.2.1
                      have hcompatTarget : CompatType v_inner
                          (.mutBorrow β τ'_p τ'_c) := by
                        refine ⟨τ_compat, htoCompat, ?_⟩
                        exact BC.Compat.trans hcompat hbc.toCompat
                      exact ⟨.deadMutBorrow β τ'_p τ'_c (some v_inner),
                        .deadMutBorrow rfl rfl hα hpromise hcurrent,
                        .deadMutBorrow rfl rfl,
                        ⟨BC.Compat.trans hpromise.toCompat
                            (BC.Compat.trans hwf.1 hcurrent.toCompat),
                          BC.LftDead.leDead hwf.2.1 hα,
                          hcompatTarget,
                          hwf.2.2.2.1, hwf.2.2.2.2⟩, hml,
                        by
                          simp only [Value.transportWork, bcValueWork,
                            BC.Value.mutBorrow.sizeOf_spec]
                          omega⟩
              | lit hv htype => simp [BC.Literal.Val.toType] at htype
              | pair hv htype _ _ => simp at htype
              | mutLoan hv htype => simp at htype
              | virtualMutLoan hv htype => simp at htype
              | fakeMutLoan hv _ htype => simp at htype
              | shrLoan hv _ htype => simp at htype
              | shrBorrow hv htype => simp at htype
              | deadShrBorrow hv htype => simp at htype
              | box hv _ htype => simp at htype
              | bot hv htype => simp at htype
          | shrBorrow hsource htarget hα hshared =>
              subst hsource
              subst htarget
              rename_i α β τ_inner τ'_inner
              cases hto with
              | shrBorrow hv htype =>
                  injection htype
                  subst_vars
                  rename_i ℓ P α₀ τ₀ α τ_inner
                  exact ⟨.shrBorrow ℓ P α₀ τ₀ β τ'_inner,
                    .shrBorrow rfl rfl hα hshared,
                    .shrBorrow rfl rfl,
                    ⟨BC.LftLe.trans hα hwf.1,
                      BC.SharedSubtype.trans hwf.2 hshared⟩, trivial,
                    by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.shrBorrow.sizeOf_spec]
                      omega⟩
              | deadShrBorrow hv htype =>
                  injection htype
                  subst_vars
                  rename_i α τ_inner v_inner
                  cases v_inner with
                  | none =>
                      exact ⟨.deadShrBorrow β τ'_inner none,
                        .deadShrBorrow rfl rfl hα hshared,
                        .deadShrBorrow rfl rfl,
                        BC.LftDead.leDead hwf hα, trivial,
                        by
                          simp only [Value.transportWork, bcValueWork,
                            BC.Value.shrBorrow.sizeOf_spec]
                          omega⟩
                  | some v_inner =>
                      obtain ⟨τ_compat, htoCompat, hcompat⟩ :=
                        hwf.2.1
                      have hcompatTarget : CompatType v_inner
                          (.shrBorrow β τ'_inner) := by
                        refine ⟨τ_compat, htoCompat, ?_⟩
                        exact BC.Compat.trans hcompat
                          (BC.Compat.shrBorrow rfl rfl hshared.toCompat)
                      exact ⟨.deadShrBorrow β τ'_inner (some v_inner),
                        .deadShrBorrow rfl rfl hα hshared,
                        .deadShrBorrow rfl rfl,
                        ⟨BC.LftDead.leDead hwf.1 hα,
                          hcompatTarget,
                          hwf.2.2.1, hwf.2.2.2⟩, hml,
                        by
                          simp only [Value.transportWork, bcValueWork,
                            BC.Value.shrBorrow.sizeOf_spec]
                          omega⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | mutLoan hsource htarget hα hinner =>
              subst hsource
              subst htarget
              rename_i α β τ_inner τ'_inner
              cases hto with
              | mutLoan hv htype =>
                  injection htype
                  subst_vars
                  rename_i ℓ α₀ current τ_f τs
                  cases β with
                  | none =>
                      exact False.elim
                        (hΓ.not_le_none hml hα)
                  | some β =>
                      have hseq :=
                        subtypeSequence.append_one hwf.2 hinner
                      exact ⟨.mutLoan ℓ α₀ β τ_f (τs ++ [τ'_inner]),
                        .mutLoan rfl rfl hα ⟨[τ'_inner], rfl⟩ hseq,
                        .mutLoan rfl (by
                          simp only [latestFuture_append_one]),
                        ⟨BC.LftLe.trans hwf.1 hα, hseq⟩,
                        hΓ.2 current β hml hα,
                        by
                          simp only [Value.transportWork, bcValueWork,
                            bcListWork_append_one, List.length_append,
                            List.length_singleton,
                            BC.Value.mutLoan.sizeOf_spec,
                            Option.some.sizeOf_spec]
                          omega⟩
              | virtualMutLoan hv htype =>
                  injection htype
                  subst_vars
                  rename_i α₀ current v_inner τ_f τs
                  cases β with
                  | none =>
                      change v_inner.loanSet ⊆ Λ at hΛ
                      obtain ⟨τ_v, htoInner, hbase⟩ := hwf.2.2.1
                      have hcurrentDead :
                          BC.LftDead Γ (some current) :=
                        .mem (fun hlive =>
                          hΓ.not_le_none hlive hα)
                      have hfixedDead :
                          BC.LftDead Γ (some α₀) :=
                        .leDead hcurrentDead hwf.2.1
                      have hbaseΓ : BC.Subtype Γ τ_v τ_f :=
                        hbase.mono
                          (BC.Ctx.Le.kill_dead_reverse hfixedDead)
                      have hfullSeq :
                          subtypeSequence Γ τ_v (τ_f :: τs) :=
                        ⟨hbaseΓ, hwf.2.2.2.1⟩
                      obtain ⟨v_f, hseqV, hto_f, hwf_f, hml_f,
                          hwork_f⟩ :=
                        ih.2 hΓ Finset.Subset.rfl hΛ htoInner hwf.1
                          hml hfullSeq (by
                            simp only [Value.transportWork, bcListWork,
                              List.length_cons, bcValueWork] at hsize ⊢
                            omega)
                      have hsubExpose :
                          Subtype Γ Λ
                            (.virtualMutLoan α₀ current v_inner τ_f τs)
                            v_f :=
                        Subtype.virtualMutLoanDeadLeftRule rfl
                          hcurrentDead hseqV
                      have hΛFinal :
                          v_f.loanSet ⊆ Λ ∪ v_f.loanSet :=
                        Finset.subset_union_right
                      obtain ⟨v', hsubFinal, hto', hwf', hml',
                          hwork'⟩ :=
                        ih.1 hΓ hΛFinal hto_f hwf_f hml_f hinner (by
                          simp only [Value.transportWork, bcValueWork,
                            bcListWork,
                            BC.Value.mutLoan.sizeOf_spec] at hsize hwork_f ⊢
                          omega)
                      have hwrap :
                          Subtype Γ (Λ ∪ v_f.loanSet) v_f
                            (.fakeMutLoan none v') :=
                        .fakeMutLoanRight rfl rfl hsubFinal
                      have hsubResult :
                          Subtype Γ Λ
                            (.virtualMutLoan α₀ current v_inner τ_f τs)
                            (.fakeMutLoan none v') :=
                        Subtype.trans hsubExpose hwrap hΛ
                          Finset.subset_union_left
                          Finset.subset_union_right
                      exact ⟨.fakeMutLoan none v', hsubResult,
                        .fakeMutLoan rfl hto' rfl, hwf', hml',
                        by
                          simp only [Value.transportWork, bcValueWork,
                            bcListWork,
                            BC.Value.mutLoan.sizeOf_spec] at hwork_f hwork' ⊢
                          omega⟩
                  | some β =>
                      obtain ⟨τ_v, htoInner, hbase⟩ := hwf.2.2.1
                      have hseq :=
                        subtypeSequence.append_one hwf.2.2.2.1 hinner
                      exact ⟨.virtualMutLoan α₀ β v_inner
                          τ_f (τs ++ [τ'_inner]),
                        .virtualMutLoan rfl rfl hα ⟨[τ'_inner], rfl⟩
                          (.refl rfl) hseq htoInner hbase
                          hwf.2.2.2.2,
                        .virtualMutLoan rfl (by
                          simp only [latestFuture_append_one]),
                        ⟨hwf.1, BC.LftLe.trans hwf.2.1 hα,
                          hwf.2.2.1, hseq, hwf.2.2.2.2⟩, hml,
                        by
                          simp only [Value.transportWork, bcValueWork,
                            bcListWork_append_one, List.length_append,
                            List.length_singleton,
                            BC.Value.mutLoan.sizeOf_spec,
                            Option.some.sizeOf_spec]
                          omega⟩
              | fakeMutLoan hv htoInner htype =>
                  injection htype
                  subst_vars
                  rename_i source v_inner τ_inner
                  change v_inner.loanSet ⊆ Λ at hΛ
                  change v_inner.WellFormed Γ at hwf
                  change v_inner.MutLoansLive Γ at hml
                  obtain ⟨v', hsubV, hto', hwf', hml', hwork'⟩ :=
                    ih.1 hΓ hΛ htoInner hwf hml hinner (by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                      omega)
                  exact ⟨.fakeMutLoan β v',
                    .fakeMutLoan rfl rfl hα hsubV,
                    .fakeMutLoan rfl hto' rfl, hwf', hml',
                    by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.mutLoan.sizeOf_spec] at hwork' ⊢
                      omega⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | shrLoan hsource htarget hα hinner =>
              subst hsource
              subst htarget
              rename_i α β τ_inner τ'_inner
              cases hto with
              | shrLoan hv htoInner htype =>
                  injection htype
                  subst_vars
                  rename_i ℓ α v_inner τ_inner
                  change v_inner.WellFormed Γ at hwf
                  change v_inner.MutLoansLive Γ at hml
                  have hΛInner : v_inner.loanSet ⊆ Λ := by
                    intro k hk
                    exact hΛ (by
                      rw [Value.loanSet_shrLoan]
                      exact Finset.mem_insert_of_mem hk)
                  obtain ⟨v', hsubV, hto', hwf', hml', hwork'⟩ :=
                    ih.1 hΓ hΛInner htoInner hwf hml hinner (by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.shrLoan.sizeOf_spec] at hsize ⊢
                      omega)
                  exact ⟨.shrLoan ℓ β v',
                    .shrLoan rfl rfl hα hsubV,
                    .shrLoan rfl hto' rfl, hwf', hml',
                    by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.shrLoan.sizeOf_spec] at hwork' ⊢
                      omega⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | box hsource htarget hinner =>
              subst hsource
              subst htarget
              cases hto with
              | box hv htoInner htype =>
                  injection htype
                  subst_vars
                  rename_i v_inner τ_inner
                  change v_inner.loanSet ⊆ Λ at hΛ
                  change v_inner.WellFormed Γ at hwf
                  change v_inner.MutLoansLive Γ at hml
                  obtain ⟨v', hsubV, hto', hwf', hml', hwork'⟩ :=
                    ih.1 hΓ hΛ htoInner hwf hml hinner (by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.box.sizeOf_spec] at hsize ⊢
                      omega)
                  exact ⟨.box v', .box rfl rfl hsubV,
                    .box rfl hto' rfl, hwf', hml',
                    by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.box.sizeOf_spec] at hwork' ⊢
                      omega⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | pair hsource htarget hleft hright =>
              subst hsource
              subst htarget
              cases hto with
              | pair hv htype htoLeft htoRight =>
                  injection htype
                  subst_vars
                  rename_i v₁ v₂ τ₁ τ₂
                  have hΛLeft : v₁.loanSet ⊆ Λ := by
                    intro k hk
                    exact hΛ (by
                      rw [Value.loanSet_pair]
                      exact Finset.mem_union_left _ hk)
                  obtain ⟨v'₁, hsubLeft, hto'Left, hwfLeft, hmlLeft,
                      hworkLeft⟩ :=
                    ih.1 (Λ := Λ) hΓ hΛLeft htoLeft
                      hwf.1 hml.1 hleft (by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.pair.sizeOf_spec] at hsize ⊢
                      omega)
                  have hΛRight :
                      v₂.loanSet ⊆ Λ ∪ v'₁.loanSet := by
                    intro k hk
                    exact Finset.mem_union_left _ (hΛ (by
                      rw [Value.loanSet_pair]
                      exact Finset.mem_union_right _ hk))
                  obtain ⟨v'₂, hsubRight, hto'Right, hwfRight, hmlRight,
                      hworkRight⟩ :=
                    ih.1 (Λ := Λ ∪ v'₁.loanSet) hΓ hΛRight htoRight
                      hwf.2 hml.2 hright (by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.pair.sizeOf_spec] at hsize ⊢
                      omega)
                  exact ⟨.pair v'₁ v'₂,
                    .pair rfl rfl hsubLeft hsubRight,
                    .pair rfl rfl hto'Left hto'Right,
                    ⟨hwfLeft, hwfRight⟩, ⟨hmlLeft, hmlRight⟩,
                    by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.pair.sizeOf_spec] at hworkLeft hworkRight ⊢
                      omega⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | mutLoanDeadLeft hsource htarget hdead hinner =>
              subst hsource
              subst htarget
              rename_i α τ_inner
              cases hto with
              | mutLoan hv htype =>
                  injection htype
                  subst_vars
                  exact False.elim
                    (hΓ.not_live_of_dead hdead hml)
              | virtualMutLoan hv htype =>
                  injection htype
                  subst_vars
                  rename_i α₀ current v_inner τ_f τs
                  change v_inner.loanSet ⊆ Λ at hΛ
                  obtain ⟨τ_v, htoInner, hbase⟩ := hwf.2.2.1
                  have hfixedDead :
                      BC.LftDead Γ (some α₀) :=
                    .leDead hdead hwf.2.1
                  have hbaseΓ : BC.Subtype Γ τ_v τ_f :=
                    hbase.mono
                      (BC.Ctx.Le.kill_dead_reverse hfixedDead)
                  have hfullSeq :
                      subtypeSequence Γ τ_v (τ_f :: τs) :=
                    ⟨hbaseΓ, hwf.2.2.2.1⟩
                  obtain ⟨v_f, hseqV, hto_f, hwf_f, hml_f,
                      hwork_f⟩ :=
                    ih.2 hΓ Finset.Subset.rfl hΛ htoInner hwf.1
                      hml hfullSeq (by
                        simp only [Value.transportWork, bcListWork,
                          List.length_cons, bcValueWork] at hsize ⊢
                        omega)
                  have hsubExpose :
                      Subtype Γ Λ
                        (.virtualMutLoan α₀ current v_inner τ_f τs)
                        v_f :=
                    Subtype.virtualMutLoanDeadLeftRule rfl hdead hseqV
                  have hΛFinal :
                      v_f.loanSet ⊆ Λ ∪ v_f.loanSet :=
                    Finset.subset_union_right
                  obtain ⟨v', hsubFinal, hto', hwf', hml',
                      hwork'⟩ :=
                    ih.1 hΓ hΛFinal hto_f hwf_f hml_f hinner (by
                      simp only [Value.transportWork, bcValueWork,
                        bcListWork] at hsize hwork_f ⊢
                      omega)
                  have hsubResult :
                      Subtype Γ Λ
                        (.virtualMutLoan α₀ current v_inner τ_f τs)
                        v' :=
                    Subtype.trans hsubExpose hsubFinal hΛ
                      Finset.subset_union_left
                      Finset.subset_union_right
                  exact ⟨v', hsubResult, hto', hwf', hml',
                    by
                      simp only [Value.transportWork, bcValueWork,
                        bcListWork] at hwork_f hwork' ⊢
                      omega⟩
              | fakeMutLoan hv htoInner htype =>
                  injection htype
                  subst_vars
                  rename_i source v_inner τ_inner
                  change v_inner.loanSet ⊆ Λ at hΛ
                  change v_inner.WellFormed Γ at hwf
                  change v_inner.MutLoansLive Γ at hml
                  obtain ⟨v', hsubV, hto', hwf', hml', hwork'⟩ :=
                    ih.1 hΓ hΛ htoInner hwf hml hinner (by
                      simp only [Value.transportWork, bcValueWork] at hsize ⊢
                      omega)
                  exact ⟨v', .fakeMutLoanDeadLeft rfl hdead hsubV,
                    hto', hwf', hml',
                    by
                      simp only [Value.transportWork, bcValueWork] at hwork' ⊢
                      omega⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | shrLoanDeadLeft hsource htarget hdead hinner =>
              subst hsource
              subst htarget
              rename_i α τ_inner
              cases hto with
              | shrLoan hv htoInner htype =>
                  injection htype
                  subst_vars
                  rename_i ℓ α v_inner τ_inner
                  change v_inner.WellFormed Γ at hwf
                  change v_inner.MutLoansLive Γ at hml
                  have hΛInner : v_inner.loanSet ⊆ Λ := by
                    intro k hk
                    exact hΛ (by
                      rw [Value.loanSet_shrLoan]
                      exact Finset.mem_insert_of_mem hk)
                  obtain ⟨v', hsubV, hto', hwf', hml', hwork'⟩ :=
                    ih.1 hΓ hΛInner htoInner hwf hml hinner (by
                      simp only [Value.transportWork, bcValueWork] at hsize ⊢
                      omega)
                  exact ⟨v', .shrLoanDeadLeft rfl hdead hsubV,
                    hto', hwf', hml',
                    by
                      simp only [Value.transportWork, bcValueWork] at hwork' ⊢
                      omega⟩
              | _ => simp_all [BC.Literal.Val.toType]
        · intro Γ Λ₀ Λ v τ τs hΓ hΛ₀ hΛ hto hwf hml hseq hsize
          cases τs with
          | nil =>
              exact ⟨v, rfl, hto, hwf, hml, by
                simp [bcListWork]⟩
          | cons τ' τs =>
              obtain ⟨v₁, hsub₁, hto₁, hwf₁, hml₁, hwork₁⟩ :=
                ih.1 hΓ hΛ hto hwf hml hseq.1 (by
                  simp only [bcListWork, List.length_cons] at hsize
                  omega)
              have hsub₁Base : Subtype Γ Λ₀ v v₁ :=
                hsub₁.antiLoanSet hΛ₀
              have hΛ₀Next : Λ₀ ⊆ Λ ∪ v₁.loanSet :=
                Finset.Subset.trans hΛ₀ Finset.subset_union_left
              have hΛNext : v₁.loanSet ⊆ Λ ∪ v₁.loanSet :=
                Finset.subset_union_right
              obtain ⟨v_f, hrest, hto_f, hwf_f, hml_f, hwork_f⟩ :=
                ih.2 hΓ hΛ₀Next hΛNext hto₁ hwf₁ hml₁ hseq.2 (by
                  simp only [bcListWork, List.length_cons] at hsize
                  omega)
              exact ⟨v_f, ⟨v₁, hsub₁Base, hto₁, hrest⟩,
                hto_f, hwf_f, hml_f, by
                  simp only [bcListWork] at hwork_f ⊢
                  omega⟩
  obtain ⟨v', hsub', hto', _, _, _⟩ :=
    (key (v.transportWork + bcValueWork τ' + 1)).1
      (Λ := Λ) hΓ hΛ hto hwf hml hsub (by omega)
  exact ⟨v', hsub', hto'⟩

end BorrowCheck.LLBCA
