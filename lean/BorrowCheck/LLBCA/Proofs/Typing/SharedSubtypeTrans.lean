import BorrowCheck.LLBCA.Proofs.Typing.ToCompat

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {Ξ : TyVarCtx}

/-- Shared subtyping from well-formed LLBCα values composes with BC shared
    subtyping. -/
theorem SharedSubtypeVT.trans {Γ Γwf : LftCtx}
    {v : Value} {τ τ' : BC.Value}
    (hwf : v.WellFormed Ξ Γwf)
    (h : SharedSubtypeVT Ξ Γ v τ)
    (h' : BC.SharedSubtype Ξ.toBC Γ τ τ') :
    SharedSubtypeVT Ξ Γ v τ' := by
  have key : ∀ n, ∀ {Γ Γwf : LftCtx}
      {v : Value} {τ τ' : BC.Value},
      v.WellFormed Ξ Γwf →
      SharedSubtypeVT Ξ Γ v τ →
      BC.SharedSubtype Ξ.toBC Γ τ τ' →
      sizeOf v + sizeOf τ + sizeOf τ' < n →
      SharedSubtypeVT Ξ Γ v τ' := by
    intro n
    induction n with
    | zero =>
        intro Γ Γwf v τ τ' hwf h h' hsize
        omega
    | succ n ih =>
        intro Γ Γwf v τ τ' hwf h h' hsize
        cases h' with
        | refl heq =>
            subst heq
            exact h
        | bot hsource htarget hcompat =>
            subst hsource
            subst htarget
            exact .bot rfl
              ((SharedSubtypeVT.toCompat
                (Γ := Γ) (Γwf := Γwf) hwf h).compat hcompat)
        | mutBorrowDeadRight htarget hdead hcompat =>
            subst htarget
            exact .mutBorrowDeadRight rfl hdead
              ((SharedSubtypeVT.toCompat
                (Γ := Γ) (Γwf := Γwf) hwf h).compat hcompat)
        | shrBorrowDeadRight htarget hdead hcompat =>
            subst htarget
            exact .shrBorrowDeadRight rfl hdead
              ((SharedSubtypeVT.toCompat
                (Γ := Γ) (Γwf := Γwf) hwf h).compat hcompat)
        | mutLoanRight hsource htarget hinner =>
            subst hsource
            subst htarget
            rename_i α τ'_inner
            have hctx := BC.Ctx.Le.kill_self Γ α
            exact .mutLoanRight rfl
              (ih hwf (h.mono hctx) hinner (by
                simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
                omega))
        | shrLoanDeadRight hsource htarget hdead hinner =>
            subst hsource
            subst htarget
            exact .shrLoanDeadRight rfl hdead
              (ih hwf h hinner (by
                simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
                omega))
        | mutBorrow hsource htarget hα hpromise hcurrent =>
            subst hsource
            subst htarget
            rename_i α β τ_p τ'_p τ_c τ'_c
            cases h with
            | var hv hτ hcontains => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise₀ hinner =>
                injection hτ
                subst_vars
                exact .mutBorrow rfl rfl (BC.LftLe.trans hα hα₀)
                  (BC.Compat.trans hpromise₀ hpromise)
                  (ih hwf.2.2 hinner hcurrent (by
                    simp_all [BC.Value.mutBorrow.sizeOf_spec]
                    omega))
            | deadMutBorrow hv hτ hα₀ hpromise₀ hinner =>
                injection hτ
                subst_vars
                exact .deadMutBorrow rfl rfl (BC.LftLe.trans hα hα₀)
                  (BC.Compat.trans hpromise₀ hpromise)
                  (BC.SharedSubtype.trans hinner hcurrent)
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ih hwf.2.2.2.2 hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp_all [Value.deadMutBorrow.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2 hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp_all [Value.deadShrBorrow.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ih hwf.1 hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp_all [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ τ_source v_inner
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp only [Value.shrLoan.sizeOf_spec] at hsize
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2 hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp_all [Value.bot.sizeOf_spec]
                      omega))
            | mutBorrowDeadRight hτ hdead hcompat =>
                injection hτ
                subst_vars
                exact .mutBorrowDeadRight rfl
                  (BC.LftDead.leDead hdead hα)
                  (hcompat.compat
                    (BC.SharedSubtype.mutBorrow
                      rfl rfl hα hpromise hcurrent).toCompat)
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | tuple hv hτ hlen hcomponents => simp_all
            | shrBorrow hv hτ hα₀ hinner => simp_all
            | deadShrBorrow hv hτ hα₀ hinner => simp_all
            | mutLoan hv hα₀ hmem hinner =>
                exact .mutLoan (by assumption) (by assumption) (by assumption)
                  (BC.SharedSubtype.trans (by assumption)
                    (.mutBorrow rfl rfl hα hpromise hcurrent))
            | virtualMutLoan hv hα₀ hmem hinner =>
                exact .virtualMutLoan (by assumption) (by assumption) (by assumption)
                  (BC.SharedSubtype.trans (by assumption)
                    (.mutBorrow rfl rfl hα hpromise hcurrent))
            | fakeMutLoan hv hτ hα₀ hinner => simp_all
            | shrLoan hv hτ hα₀ hinner => simp_all
            | box hv hτ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | mutLoanRight hτ hinner => simp_all
            | shrLoanDeadRight hτ hdead hinner => simp_all
            | shrBorrowDeadRight hτ hdead hcompat => simp_all
        | shrBorrow hsource htarget hα hcurrent =>
            subst hsource
            subst htarget
            rename_i α β τ_inner τ'_inner
            cases h with
            | var hv hτ hcontains => simp at hτ
            | shrBorrow hv hτ hα₀ hinner =>
                injection hτ
                subst_vars
                exact .shrBorrow rfl rfl (BC.LftLe.trans hα hα₀)
                  (BC.SharedSubtype.trans hinner hcurrent)
            | deadShrBorrow hv hτ hα₀ hinner =>
                injection hτ
                subst_vars
                exact .deadShrBorrow rfl rfl (BC.LftLe.trans hα hα₀)
                  (BC.SharedSubtype.trans hinner hcurrent)
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ih hwf.2.2.2.2 hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp_all [Value.deadMutBorrow.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2 hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp_all [Value.deadShrBorrow.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ih hwf.1 hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp_all [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp only [Value.shrLoan.sizeOf_spec] at hsize
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2 hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp_all [Value.bot.sizeOf_spec]
                      omega))
            | shrBorrowDeadRight hτ hdead hcompat =>
                injection hτ
                subst_vars
                exact .shrBorrowDeadRight rfl
                  (BC.LftDead.leDead hdead hα)
                  (hcompat.compat
                    (BC.SharedSubtype.shrBorrow
                      rfl rfl hα hcurrent).toCompat)
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | tuple hv hτ hlen hcomponents => simp_all
            | mutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | mutLoan hv hα₀ hmem hinner =>
                exact .mutLoan (by assumption) (by assumption) (by assumption)
                  (BC.SharedSubtype.trans (by assumption)
                    (.shrBorrow rfl rfl hα hcurrent))
            | virtualMutLoan hv hα₀ hmem hinner =>
                exact .virtualMutLoan (by assumption) (by assumption) (by assumption)
                  (BC.SharedSubtype.trans (by assumption)
                    (.shrBorrow rfl rfl hα hcurrent))
            | fakeMutLoan hv hτ hα₀ hinner => simp_all
            | shrLoan hv hτ hα₀ hinner => simp_all
            | box hv hτ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | mutLoanRight hτ hinner => simp_all
            | shrLoanDeadRight hτ hdead hinner => simp_all
            | mutBorrowDeadRight hτ hdead hcompat => simp_all
        | mutLoan hsource htarget hα hcurrent =>
            subst hsource
            subst htarget
            rename_i α β τ_inner τ'_inner
            cases h with
            | var hv hτ hcontains => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                exact .mutLoan (by assumption) (by assumption) (by assumption)
                  (BC.SharedSubtype.trans (by assumption)
                    (.mutLoan rfl rfl hα hcurrent))
            | virtualMutLoan hv hα₀ hmem hinner =>
                exact .virtualMutLoan (by assumption) (by assumption) (by assumption)
                  (BC.SharedSubtype.trans (by assumption)
                    (.mutLoan rfl rfl hα hcurrent))
            | fakeMutLoan hv hτ hα₀ hinner =>
                injection hτ
                subst_vars
                rename_i α₁ β₀ v_inner τ_source
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .fakeMutLoan rfl rfl (BC.LftLe.trans hα₀ hα)
                  (ih hwf hinner hcurrent (by
                    simp only [Value.fakeMutLoan.sizeOf_spec,
                      BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                    omega))
            | mutLoanRight hτ hinner =>
                injection hτ
                subst_vars
                rename_i α₀ τ_source
                have hctx : BC.Ctx.Le (Γ.kill α₀) (Γ.kill β) :=
                  BC.Ctx.Le.kill_le hα
                exact .mutLoanRight rfl
                  (ih hwf
                    (hinner.mono hctx)
                    (hcurrent.mono (BC.Ctx.Le.kill_self Γ β)) (by
                      simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
                      omega))
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ih hwf.2.2.2.2 hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp_all [Value.deadMutBorrow.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2 hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp_all [Value.deadShrBorrow.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ih hwf.1 hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp_all [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp only [Value.shrLoan.sizeOf_spec] at hsize
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2 hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp_all [Value.bot.sizeOf_spec]
                      omega))
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | tuple hv hτ hlen hcomponents => simp_all
            | mutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | shrBorrow hv hτ hα₀ hinner => simp_all
            | deadShrBorrow hv hτ hα₀ hinner => simp_all
            | shrLoan hv hτ hα₀ hinner => simp_all
            | box hv hτ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | shrLoanDeadRight hτ hdead hinner => simp_all
            | mutBorrowDeadRight hτ hdead hcompat => simp_all
            | shrBorrowDeadRight hτ hdead hcompat => simp_all
        | shrLoan hsource htarget hα hcurrent =>
            subst hsource
            subst htarget
            rename_i α β τ_inner τ'_inner
            cases h with
            | var hv hτ hcontains => simp at hτ
            | shrLoan hv hτ hα₀ hinner =>
                injection hτ
                subst_vars
                rename_i ℓ α₁ β₀ v_inner τ_source
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .shrLoan rfl rfl (BC.LftLe.trans hα hα₀)
                  (ih hwf hinner hcurrent (by
                    simp only [Value.shrLoan.sizeOf_spec,
                      BC.Value.shrLoan.sizeOf_spec] at hsize
                    omega))
            | shrLoanDeadRight hτ hdead hinner =>
                injection hτ
                subst_vars
                exact .shrLoanDeadRight rfl
                  (BC.LftDead.leDead hdead hα)
                  (ih hwf hinner hcurrent (by
                    simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
                    omega))
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ih hwf.2.2.2.2 hinner
                    (.shrLoan rfl rfl hα hcurrent) (by
                      simp_all [Value.deadMutBorrow.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2 hinner
                    (.shrLoan rfl rfl hα hcurrent) (by
                      simp_all [Value.deadShrBorrow.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ih hwf.1 hinner
                    (.shrLoan rfl rfl hα hcurrent) (by
                      simp_all [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner
                    (.shrLoan rfl rfl hα hcurrent) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner
                    (.shrLoan rfl rfl hα hcurrent) (by
                      simp only [Value.shrLoan.sizeOf_spec] at hsize
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2 hinner
                    (.shrLoan rfl rfl hα hcurrent) (by
                      simp_all [Value.bot.sizeOf_spec]
                      omega))
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | tuple hv hτ hlen hcomponents => simp_all
            | mutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | shrBorrow hv hτ hα₀ hinner => simp_all
            | deadShrBorrow hv hτ hα₀ hinner => simp_all
            | mutLoan hv hα₀ hmem hinner =>
                exact .mutLoan (by assumption) (by assumption) (by assumption)
                  (BC.SharedSubtype.trans (by assumption)
                    (.shrLoan rfl rfl hα hcurrent))
            | virtualMutLoan hv hα₀ hmem hinner =>
                exact .virtualMutLoan (by assumption) (by assumption) (by assumption)
                  (BC.SharedSubtype.trans (by assumption)
                    (.shrLoan rfl rfl hα hcurrent))
            | fakeMutLoan hv hτ hα₀ hinner => simp_all
            | box hv hτ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | mutLoanRight hτ hinner => simp_all
            | mutBorrowDeadRight hτ hdead hcompat => simp_all
            | shrBorrowDeadRight hτ hdead hcompat => simp_all
        | box hsource htarget hcurrent =>
            subst hsource
            subst htarget
            rename_i τ_inner τ'_inner
            cases h with
            | var hv hτ hcontains => simp at hτ
            | box hv hτ hinner =>
                injection hτ
                subst_vars
                rename_i v_inner τ_source
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .box rfl rfl
                  (ih hwf hinner hcurrent (by
                    simp only [Value.box.sizeOf_spec,
                      BC.Value.box.sizeOf_spec] at hsize
                    omega))
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ih hwf.2.2.2.2 hinner
                    (.box rfl rfl hcurrent) (by
                      simp_all [Value.deadMutBorrow.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2 hinner
                    (.box rfl rfl hcurrent) (by
                      simp_all [Value.deadShrBorrow.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ih hwf.1 hinner
                    (.box rfl rfl hcurrent) (by
                      simp_all [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner (.box rfl rfl hcurrent) (by
                    simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner (.box rfl rfl hcurrent) (by
                    simp only [Value.shrLoan.sizeOf_spec] at hsize
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2 hinner (.box rfl rfl hcurrent) (by
                    simp_all [Value.bot.sizeOf_spec]
                    omega))
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | tuple hv hτ hlen hcomponents => simp_all
            | mutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | shrBorrow hv hτ hα₀ hinner => simp_all
            | deadShrBorrow hv hτ hα₀ hinner => simp_all
            | mutLoan hv hα₀ hmem hinner =>
                exact .mutLoan (by assumption) (by assumption) (by assumption)
                  (BC.SharedSubtype.trans (by assumption) (.box rfl rfl hcurrent))
            | virtualMutLoan hv hα₀ hmem hinner =>
                exact .virtualMutLoan (by assumption) (by assumption) (by assumption)
                  (BC.SharedSubtype.trans (by assumption) (.box rfl rfl hcurrent))
            | fakeMutLoan hv hτ hα₀ hinner => simp_all
            | shrLoan hv hτ hα₀ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | mutLoanRight hτ hinner => simp_all
            | shrLoanDeadRight hτ hdead hinner => simp_all
            | mutBorrowDeadRight hτ hdead hcompat => simp_all
            | shrBorrowDeadRight hτ hdead hcompat => simp_all
        | tuple hsource htarget hlen hcomponents =>
            subst hsource
            subst htarget
            rename_i τs τs'
            have htuple : BC.SharedSubtype Ξ.toBC Γ (.tuple τs) (.tuple τs') :=
              .tuple rfl rfl hlen hcomponents
            cases h with
            | var hv hτ hcontains => simp at hτ
            | tuple hv hτ hlen₀ hcomponents₀ =>
                injection hτ
                subst_vars
                rename_i vs τs₀
                exact .tuple rfl rfl (by omega) (fun i hi => by
                  have hi₀ : i < τs₀.length := by omega
                  have hi' : i < τs'.length := by omega
                  apply ih (Values.WellFormed.get hwf i hi)
                    (hcomponents₀ i hi) (hcomponents i hi₀)
                  have hvlt := Value.getElem_size_lt vs i hi
                  have hτlt := BC.Value.getElem_size_lt τs₀ i hi₀
                  have hτ'lt := BC.Value.getElem_size_lt τs' i hi'
                  omega)
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ih hwf.2.2.2.2 hinner
                    htuple (by
                      simp_all [Value.deadMutBorrow.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2 hinner
                    htuple (by
                      simp_all [Value.deadShrBorrow.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ih hwf.1 hinner
                    htuple (by
                      simp_all [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner htuple (by
                    simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner htuple (by
                    simp only [Value.shrLoan.sizeOf_spec] at hsize
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2 hinner htuple (by
                    simp_all [Value.bot.sizeOf_spec]
                    omega))
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | mutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | shrBorrow hv hτ hα₀ hinner => simp_all
            | deadShrBorrow hv hτ hα₀ hinner => simp_all
            | mutLoan hv hα₀ hmem hinner =>
                exact .mutLoan (by assumption) (by assumption) (by assumption)
                  (BC.SharedSubtype.trans (by assumption) htuple)
            | virtualMutLoan hv hα₀ hmem hinner =>
                exact .virtualMutLoan (by assumption) (by assumption) (by assumption)
                  (BC.SharedSubtype.trans (by assumption) htuple)
            | fakeMutLoan hv hτ hα₀ hinner => simp_all
            | shrLoan hv hτ hα₀ hinner => simp_all
            | box hv hτ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | mutLoanRight hτ hinner => simp_all
            | shrLoanDeadRight hτ hdead hinner => simp_all
            | mutBorrowDeadRight hτ hdead hcompat => simp_all
            | shrBorrowDeadRight hτ hdead hcompat => simp_all
        | mutLoanDeadLeft hsource htarget hdead hcurrent =>
            subst hsource
            subst htarget
            rename_i α_lft τ_source
            have houter : BC.SharedSubtype Ξ.toBC Γ
                (.mutLoan α_lft τ_source) τ' :=
              .mutLoanDeadLeft rfl rfl hdead hcurrent
            cases h with
            | var hv hτ hcontains => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                exact .mutLoan (by assumption) (by assumption) (by assumption)
                  (BC.SharedSubtype.trans (by assumption) houter)
            | virtualMutLoan hv hα₀ hmem hinner =>
                exact .virtualMutLoan (by assumption) (by assumption) (by assumption)
                  (BC.SharedSubtype.trans (by assumption) houter)
            | fakeMutLoan hv hτ hα₀ hinner =>
                injection hτ
                subst_vars
                rename_i α₀ v_inner τ_source
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner hcurrent (by
                    simp only [Value.fakeMutLoan.sizeOf_spec,
                      BC.Value.mutLoan.sizeOf_spec] at hsize
                    omega))
            | mutLoanRight hτ hinner =>
                injection hτ
                subst_vars
                rename_i α₀ τ_source
                cases α₀ with
                | none =>
                    exact ih hwf hinner hcurrent (by
                      simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
                      omega)
                | some α₀ =>
                    have hkill := BC.Ctx.Le.kill_self Γ (some α₀)
                    have hback := BC.Ctx.Le.kill_dead_reverse hdead
                    exact (ih hwf hinner
                      (hcurrent.mono hkill) (by
                        simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
                        omega)).mono hback
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ih hwf.2.2.2.2 hinner
                    houter (by
                      simp_all [Value.deadMutBorrow.sizeOf_spec,
                        BC.Value.mutLoan.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2 hinner
                    houter (by
                      simp_all [Value.deadShrBorrow.sizeOf_spec,
                        BC.Value.mutLoan.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ih hwf.1 hinner houter (by
                    simp_all [Value.virtualMutLoan.sizeOf_spec,
                      BC.Value.mutLoan.sizeOf_spec]
                    omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner houter (by
                    simp only [Value.fakeMutLoan.sizeOf_spec,
                      BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner houter (by
                    simp only [Value.shrLoan.sizeOf_spec,
                      BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2 hinner houter (by
                    simp_all [Value.bot.sizeOf_spec,
                      BC.Value.mutLoan.sizeOf_spec]
                    omega))
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | tuple hv hτ hlen hcomponents => simp_all
            | mutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | shrBorrow hv hτ hα₀ hinner => simp_all
            | deadShrBorrow hv hτ hα₀ hinner => simp_all
            | shrLoan hv hτ hα₀ hinner => simp_all
            | box hv hτ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | shrLoanDeadRight hτ hdead hinner => simp_all
            | mutBorrowDeadRight hτ hdead hcompat => simp_all
            | shrBorrowDeadRight hτ hdead hcompat => simp_all
        | shrLoanLeft hsource htarget hcurrent =>
            subst hsource
            subst htarget
            rename_i α_lft τ_source
            have houter : BC.SharedSubtype Ξ.toBC Γ
                (.shrLoan α_lft τ_source) τ' :=
              .shrLoanLeft rfl rfl hcurrent
            cases h with
            | var hv hτ hcontains => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                exact .mutLoan (by assumption) (by assumption) (by assumption)
                  (BC.SharedSubtype.trans (by assumption)
                    houter)
            | virtualMutLoan hv hα₀ hmem hinner =>
                exact .virtualMutLoan (by assumption) (by assumption) (by assumption)
                  (BC.SharedSubtype.trans (by assumption)
                    houter)
            | shrLoan hv hτ hα₀ hinner =>
                injection hτ
                subst_vars
                rename_i ℓ α₀ v_inner τ_source
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner hcurrent (by
                    simp only [Value.shrLoan.sizeOf_spec,
                      BC.Value.shrLoan.sizeOf_spec] at hsize
                    omega))
            | shrLoanDeadRight hτ hdead hinner =>
                injection hτ
                subst_vars
                exact ih hwf hinner hcurrent (by
                  simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
                  omega)
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ih hwf.2.2.2.2 hinner houter (by
                    simp_all [Value.deadMutBorrow.sizeOf_spec,
                      BC.Value.shrLoan.sizeOf_spec]
                    omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2 hinner houter (by
                    simp_all [Value.deadShrBorrow.sizeOf_spec,
                      BC.Value.shrLoan.sizeOf_spec]
                    omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ih hwf.1 hinner houter (by
                    simp_all [Value.virtualMutLoan.sizeOf_spec,
                      BC.Value.shrLoan.sizeOf_spec]
                    omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner houter (by
                    simp only [Value.fakeMutLoan.sizeOf_spec,
                      BC.Value.shrLoan.sizeOf_spec] at hsize ⊢
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                change v_inner.WellFormed Ξ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner houter (by
                    simp only [Value.shrLoan.sizeOf_spec,
                      BC.Value.shrLoan.sizeOf_spec] at hsize ⊢
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2 hinner houter (by
                    simp_all [Value.bot.sizeOf_spec,
                      BC.Value.shrLoan.sizeOf_spec]
                    omega))
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | tuple hv hτ hlen hcomponents => simp_all
            | mutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | shrBorrow hv hτ hα₀ hinner => simp_all
            | deadShrBorrow hv hτ hα₀ hinner => simp_all
            | fakeMutLoan hv hτ hα₀ hinner => simp_all
            | box hv hτ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | mutLoanRight hτ hinner => simp_all
            | mutBorrowDeadRight hτ hdead hcompat => simp_all
            | shrBorrowDeadRight hτ hdead hcompat => simp_all
  exact key (sizeOf v + sizeOf τ + sizeOf τ' + 1)
    hwf h h' (by omega)

end BorrowCheck.LLBCA
