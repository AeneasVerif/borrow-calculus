import BorrowCheck.LLBCA.Proofs.Typing.ToCompat

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Shared subtyping from well-formed LLBCα values composes with BC shared
    subtyping. -/
theorem SharedSubtypeVT.trans {Δ : TyVarCtx} {Γ Γwf : LftCtx}
    {v : Value} {τ τ' : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf)
    (h : SharedSubtypeVT D Δ Γ v τ)
    (h' : BC.SharedSubtype D Δ.toBC Γ τ τ') :
    SharedSubtypeVT D Δ Γ v τ' := by
  have key : ∀ n, ∀ {Γ Γwf : LftCtx}
      {v : Value} {τ τ' : BC.Value},
      v.WellFormed D Δ Γwf →
      SharedSubtypeVT D Δ Γ v τ →
      BC.SharedSubtype D Δ.toBC Γ τ τ' →
      sizeOf v + sizeOf τ + sizeOf τ' < n →
      SharedSubtypeVT D Δ Γ v τ' := by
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
                (Γ := Γ) (Γwf := Γwf) hD hwf h).compat hcompat)
        | mutBorrowDeadRight htarget hdead hcompat =>
            subst htarget
            exact .mutBorrowDeadRight rfl hdead
              ((SharedSubtypeVT.toCompat
                (Γ := Γ) (Γwf := Γwf) hD hwf h).compat hcompat)
        | shrBorrowDeadRight htarget hdead hcompat =>
            subst htarget
            exact .shrBorrowDeadRight rfl hdead
              ((SharedSubtypeVT.toCompat
                (Γ := Γ) (Γwf := Γwf) hD hwf h).compat hcompat)
        | mutLoanRight hsource htarget hinner =>
            subst hsource
            subst htarget
            rename_i α τ'_inner
            have hctx := BC.Ctx.Le.kill_self Γ α
            exact .mutLoanRight rfl
              (ih hwf (h.mono hctx) hinner (by
                simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
                omega))
        | shrLoanRight hsource htarget hinner =>
            subst hsource
            subst htarget
            exact .shrLoanRight rfl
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
                  (ih hwf.2.2.1 hinner hcurrent (by
                    simp_all [BC.Value.mutBorrow.sizeOf_spec]
                    omega))
            | deadMutBorrow hv hτ hα₀ hpromise₀ hinner =>
                injection hτ
                subst_vars
                exact .deadMutBorrow rfl rfl (BC.LftLe.trans hα hα₀)
                  (BC.Compat.trans hpromise₀ hpromise)
                  (BC.SharedSubtype.trans hD (deadMutBorrow_wf_inv hwf).2.2
                    hinner hcurrent)
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ih hwf.2.2.2.2.1 hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp_all [Value.deadMutBorrow.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2.1 hinner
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
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp only [Value.shrLoan.sizeOf_spec] at hsize
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2.1 hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp_all [Value.bot.sizeOf_spec]
                      omega))
            | mutBorrowDeadRight hτ hdead hcompat =>
                injection hτ
                subst_vars
                exact .mutBorrowDeadRight rfl
                  (BC.LftDead.leDead hdead hα)
                  (hcompat.compat
                    ((BC.SharedSubtype.mutBorrow
                      rfl rfl hα hpromise hcurrent).toCompat hD
                      (CompatType.wellFormed_target hD hwf hcompat)))
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | tuple hv hτ hlen hcomponents => simp_all
            | shrBorrow hv hτ hα₀ hinner => simp_all
            | deadShrBorrow hv hτ hα₀ hinner => simp_all
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (mutLoan_wf_view hwf hmem))
                    hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (virtualMutLoan_wf_view hwf hmem))
                    hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent))
            | fakeMutLoan hv hτ hα₀ hinner => simp_all
            | shrLoan hv hτ hinner => simp_all
            | box hv hτ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | mutLoanRight hτ hinner => simp_all
            | shrLoanRight hτ hinner => simp_all
            | shrBorrowDeadRight hτ hdead hcompat => simp_all
            | adt hv hτ hshared => simp_all
            | cons hv hτ hshared hlen hfields => simp_all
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
                  (BC.SharedSubtype.trans hD hwf.2.2.1 hinner hcurrent)
            | deadShrBorrow hv hτ hα₀ hinner =>
                injection hτ
                subst_vars
                exact .deadShrBorrow rfl rfl (BC.LftLe.trans hα hα₀)
                  (BC.SharedSubtype.trans hD (deadShrBorrow_wf_inv hwf)
                    hinner hcurrent)
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ih hwf.2.2.2.2.1 hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp_all [Value.deadMutBorrow.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2.1 hinner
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
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp only [Value.shrLoan.sizeOf_spec] at hsize
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2.1 hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp_all [Value.bot.sizeOf_spec]
                      omega))
            | shrBorrowDeadRight hτ hdead hcompat =>
                injection hτ
                subst_vars
                exact .shrBorrowDeadRight rfl
                  (BC.LftDead.leDead hdead hα)
                  (hcompat.compat
                    ((BC.SharedSubtype.shrBorrow
                      rfl rfl hα hcurrent).toCompat hD
                      (CompatType.wellFormed_target hD hwf hcompat)))
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | tuple hv hτ hlen hcomponents => simp_all
            | mutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (mutLoan_wf_view hwf hmem))
                    hinner
                    (.shrBorrow rfl rfl hα hcurrent))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (virtualMutLoan_wf_view hwf hmem))
                    hinner
                    (.shrBorrow rfl rfl hα hcurrent))
            | fakeMutLoan hv hτ hα₀ hinner => simp_all
            | shrLoan hv hτ hinner => simp_all
            | box hv hτ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | mutLoanRight hτ hinner => simp_all
            | shrLoanRight hτ hinner => simp_all
            | mutBorrowDeadRight hτ hdead hcompat => simp_all
            | adt hv hτ hshared => simp_all
            | cons hv hτ hshared hlen hfields => simp_all
        | mutLoan hsource htarget hα hcurrent =>
            subst hsource
            subst htarget
            rename_i α β τ_inner τ'_inner
            cases h with
            | var hv hτ hcontains => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (mutLoan_wf_view hwf hmem))
                    hinner
                    (.mutLoan rfl rfl hα hcurrent))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (virtualMutLoan_wf_view hwf hmem))
                    hinner
                    (.mutLoan rfl rfl hα hcurrent))
            | fakeMutLoan hv hτ hα₀ hinner =>
                injection hτ
                subst_vars
                rename_i α₁ β₀ v_inner τ_source
                change v_inner.WellFormed D Δ Γwf at hwf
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
                  (ih hwf.2.2.2.2.1 hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp_all [Value.deadMutBorrow.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2.1 hinner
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
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp only [Value.shrLoan.sizeOf_spec] at hsize
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2.1 hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp_all [Value.bot.sizeOf_spec]
                      omega))
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | tuple hv hτ hlen hcomponents => simp_all
            | mutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | shrBorrow hv hτ hα₀ hinner => simp_all
            | deadShrBorrow hv hτ hα₀ hinner => simp_all
            | shrLoan hv hτ hinner => simp_all
            | box hv hτ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | shrLoanRight hτ hinner => simp_all
            | mutBorrowDeadRight hτ hdead hcompat => simp_all
            | shrBorrowDeadRight hτ hdead hcompat => simp_all
            | adt hv hτ hshared => simp_all
            | cons hv hτ hshared hlen hfields => simp_all
        | shrLoan hsource htarget hcurrent =>
            subst hsource
            subst htarget
            rename_i α β τ_inner τ'_inner
            cases h with
            | var hv hτ hcontains => simp at hτ
            | shrLoan hv hτ hinner =>
                injection hτ
                subst_vars
                rename_i ℓ α₁ β₀ v_inner τ_source
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .shrLoan rfl rfl
                  (ih hwf hinner hcurrent (by
                    simp only [Value.shrLoan.sizeOf_spec,
                      BC.Value.shrLoan.sizeOf_spec] at hsize
                    omega))
            | shrLoanRight hτ hinner =>
                injection hτ
                subst_vars
                exact .shrLoanRight rfl
                  (ih hwf hinner hcurrent (by
                    simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
                    omega))
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ih hwf.2.2.2.2.1 hinner
                    (.shrLoan rfl rfl hcurrent) (by
                      simp_all [Value.deadMutBorrow.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2.1 hinner
                    (.shrLoan rfl rfl hcurrent) (by
                      simp_all [Value.deadShrBorrow.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ih hwf.1 hinner
                    (.shrLoan rfl rfl hcurrent) (by
                      simp_all [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner
                    (.shrLoan rfl rfl hcurrent) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner
                    (.shrLoan rfl rfl hcurrent) (by
                      simp only [Value.shrLoan.sizeOf_spec] at hsize
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2.1 hinner
                    (.shrLoan rfl rfl hcurrent) (by
                      simp_all [Value.bot.sizeOf_spec]
                      omega))
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | tuple hv hτ hlen hcomponents => simp_all
            | mutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | shrBorrow hv hτ hα₀ hinner => simp_all
            | deadShrBorrow hv hτ hα₀ hinner => simp_all
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (mutLoan_wf_view hwf hmem))
                    hinner
                    (.shrLoan rfl rfl hcurrent))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (virtualMutLoan_wf_view hwf hmem))
                    hinner
                    (.shrLoan rfl rfl hcurrent))
            | fakeMutLoan hv hτ hα₀ hinner => simp_all
            | box hv hτ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | mutLoanRight hτ hinner => simp_all
            | mutBorrowDeadRight hτ hdead hcompat => simp_all
            | shrBorrowDeadRight hτ hdead hcompat => simp_all
            | adt hv hτ hshared => simp_all
            | cons hv hτ hshared hlen hfields => simp_all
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
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .box rfl rfl
                  (ih hwf hinner hcurrent (by
                    simp only [Value.box.sizeOf_spec,
                      BC.Value.box.sizeOf_spec] at hsize
                    omega))
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ih hwf.2.2.2.2.1 hinner
                    (.box rfl rfl hcurrent) (by
                      simp_all [Value.deadMutBorrow.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2.1 hinner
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
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner (.box rfl rfl hcurrent) (by
                    simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner (.box rfl rfl hcurrent) (by
                    simp only [Value.shrLoan.sizeOf_spec] at hsize
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2.1 hinner (.box rfl rfl hcurrent) (by
                    simp_all [Value.bot.sizeOf_spec]
                    omega))
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | tuple hv hτ hlen hcomponents => simp_all
            | mutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | shrBorrow hv hτ hα₀ hinner => simp_all
            | deadShrBorrow hv hτ hα₀ hinner => simp_all
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (mutLoan_wf_view hwf hmem))
                    hinner (.box rfl rfl hcurrent))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (virtualMutLoan_wf_view hwf hmem))
                    hinner (.box rfl rfl hcurrent))
            | fakeMutLoan hv hτ hα₀ hinner => simp_all
            | shrLoan hv hτ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | mutLoanRight hτ hinner => simp_all
            | shrLoanRight hτ hinner => simp_all
            | mutBorrowDeadRight hτ hdead hcompat => simp_all
            | shrBorrowDeadRight hτ hdead hcompat => simp_all
            | adt hv hτ hshared => simp_all
            | cons hv hτ hshared hlen hfields => simp_all
        | tuple hsource htarget hlen hcomponents =>
            subst hsource
            subst htarget
            rename_i τs τs'
            have htuple : BC.SharedSubtype D Δ.toBC Γ (.tuple τs) (.tuple τs') :=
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
                  (ih hwf.2.2.2.2.1 hinner
                    htuple (by
                      simp_all [Value.deadMutBorrow.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2.1 hinner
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
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner htuple (by
                    simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner htuple (by
                    simp only [Value.shrLoan.sizeOf_spec] at hsize
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2.1 hinner htuple (by
                    simp_all [Value.bot.sizeOf_spec]
                    omega))
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | mutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | shrBorrow hv hτ hα₀ hinner => simp_all
            | deadShrBorrow hv hτ hα₀ hinner => simp_all
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (mutLoan_wf_view hwf hmem))
                    hinner htuple)
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (virtualMutLoan_wf_view hwf hmem))
                    hinner htuple)
            | fakeMutLoan hv hτ hα₀ hinner => simp_all
            | shrLoan hv hτ hinner => simp_all
            | box hv hτ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | mutLoanRight hτ hinner => simp_all
            | shrLoanRight hτ hinner => simp_all
            | mutBorrowDeadRight hτ hdead hcompat => simp_all
            | shrBorrowDeadRight hτ hdead hcompat => simp_all
            | adt hv hτ hshared => simp_all
            | cons hv hτ hshared hlen hfields => simp_all
        | mutLoanDeadLeft hsource htarget hdead hcurrent =>
            subst hsource
            subst htarget
            rename_i α_lft τ_source
            have houter : BC.SharedSubtype D Δ.toBC Γ
                (.mutLoan α_lft τ_source) τ' :=
              .mutLoanDeadLeft rfl rfl hdead hcurrent
            cases h with
            | var hv hτ hcontains => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (mutLoan_wf_view hwf hmem))
                    hinner houter)
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (virtualMutLoan_wf_view hwf hmem))
                    hinner houter)
            | fakeMutLoan hv hτ hα₀ hinner =>
                injection hτ
                subst_vars
                rename_i α₀ v_inner τ_source
                change v_inner.WellFormed D Δ Γwf at hwf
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
                  (ih hwf.2.2.2.2.1 hinner
                    houter (by
                      simp_all [Value.deadMutBorrow.sizeOf_spec,
                        BC.Value.mutLoan.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2.1 hinner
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
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner houter (by
                    simp only [Value.fakeMutLoan.sizeOf_spec,
                      BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner houter (by
                    simp only [Value.shrLoan.sizeOf_spec,
                      BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2.1 hinner houter (by
                    simp_all [Value.bot.sizeOf_spec,
                      BC.Value.mutLoan.sizeOf_spec]
                    omega))
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | tuple hv hτ hlen hcomponents => simp_all
            | mutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp_all
            | shrBorrow hv hτ hα₀ hinner => simp_all
            | deadShrBorrow hv hτ hα₀ hinner => simp_all
            | shrLoan hv hτ hinner => simp_all
            | box hv hτ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | shrLoanRight hτ hinner => simp_all
            | mutBorrowDeadRight hτ hdead hcompat => simp_all
            | shrBorrowDeadRight hτ hdead hcompat => simp_all
            | adt hv hτ hshared => simp_all
            | cons hv hτ hshared hlen hfields => simp_all
        | shrLoanLeft hsource htarget hcurrent =>
            subst hsource
            subst htarget
            rename_i α_lft τ_source
            have houter : BC.SharedSubtype D Δ.toBC Γ
                (.shrLoan α_lft τ_source) τ' :=
              .shrLoanLeft rfl rfl hcurrent
            cases h with
            | var hv hτ hcontains => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (mutLoan_wf_view hwf hmem))
                    hinner
                    houter)
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (virtualMutLoan_wf_view hwf hmem))
                    hinner
                    houter)
            | shrLoan hv hτ hinner =>
                injection hτ
                subst_vars
                rename_i ℓ α₀ v_inner τ_source
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner hcurrent (by
                    simp only [Value.shrLoan.sizeOf_spec,
                      BC.Value.shrLoan.sizeOf_spec] at hsize
                    omega))
            | shrLoanRight hτ hinner =>
                injection hτ
                subst_vars
                exact ih hwf hinner hcurrent (by
                  simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
                  omega)
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ih hwf.2.2.2.2.1 hinner houter (by
                    simp_all [Value.deadMutBorrow.sizeOf_spec,
                      BC.Value.shrLoan.sizeOf_spec]
                    omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2.1 hinner houter (by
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
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner houter (by
                    simp only [Value.fakeMutLoan.sizeOf_spec,
                      BC.Value.shrLoan.sizeOf_spec] at hsize ⊢
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                change v_inner.WellFormed D Δ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner houter (by
                    simp only [Value.shrLoan.sizeOf_spec,
                      BC.Value.shrLoan.sizeOf_spec] at hsize ⊢
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2.1 hinner houter (by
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
            | adt hv hτ hshared => simp_all
            | cons hv hτ hshared hlen hfields => simp_all
        | adt hsource htarget hlenα hlft hlenτ hargs =>
            subst hsource
            subst htarget
            cases h with
            | adt hv hτ hshared =>
                injection hτ
                subst_vars
                exact .adt rfl rfl
                  (BC.SharedSubtype.trans hD hwf.2.2.1 hshared (.adt rfl rfl hlenα hlft hlenτ hargs))
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ih hwf.2.2.2.2.1 hinner (.adt rfl rfl hlenα hlft hlenτ hargs) (by
                      simp_all [Value.deadMutBorrow.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2.1 hinner (.adt rfl rfl hlenα hlft hlenτ hargs) (by
                      simp_all [Value.deadShrBorrow.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ih hwf.1 hinner (.adt rfl rfl hlenα hlft hlenτ hargs) (by
                      simp_all [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner (.adt rfl rfl hlenα hlft hlenτ hargs) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                change vinner.WellFormed D Δ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner (.adt rfl rfl hlenα hlft hlenτ hargs) (by
                      simp only [Value.shrLoan.sizeOf_spec] at hsize
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2.1 hinner (.adt rfl rfl hlenα hlft hlenτ hargs) (by
                      simp_all [Value.bot.sizeOf_spec]
                      omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (mutLoan_wf_view hwf hmem))
                    hinner (.adt rfl rfl hlenα hlft hlenτ hargs))
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (virtualMutLoan_wf_view hwf hmem))
                    hinner (.adt rfl rfl hlenα hlft hlenτ hargs))
            | var hv hτ hcontains => simp at hτ
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | tuple hv hτ hlen hcomponents => simp_all
            | mutBorrow hv hτ ha0 hpromise hinner => simp_all
            | deadMutBorrow hv hτ ha0 hpromise hinner => simp_all
            | shrBorrow hv hτ ha0 hinner => simp_all
            | deadShrBorrow hv hτ ha0 hinner => simp_all
            | fakeMutLoan hv hτ ha0 hinner => simp_all
            | shrLoan hv hτ hinner => simp_all
            | box hv hτ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | mutLoanRight hτ hinner => simp_all
            | shrLoanRight hτ hinner => simp_all
            | mutBorrowDeadRight hτ hdead hcompat => simp_all
            | shrBorrowDeadRight hτ hdead hcompat => simp_all
            | cons hv hτ hshared hlen hfields => simp_all
        | cons hsource htarget hargs hlenυ hfields =>
            subst hsource
            subst htarget
            cases h with
            | cons hv hτ hshared hlenv hfieldsv =>
                injection hτ
                subst_vars
                refine .cons rfl rfl
                  (BC.SharedSubtype.trans hD hwf.2.2.1 hshared hargs)
                  (by omega) (fun k hk => ?_)
                have hkμ := hlenv ▸ hk
                apply ih (Values.WellFormed.get hwf.2.1 k hk)
                  (hfieldsv k hk) (hfields k hkμ)
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                have hμlt := BC.Values.getElem_sizeOf_lt _ k hkμ
                have hυ'lt := BC.Values.getElem_sizeOf_lt _ k (hlenυ ▸ hkμ)
                simp only [Value.adt.sizeOf_spec,
                  BC.Value.cons.sizeOf_spec] at hsize
                omega
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ih hwf.2.2.2.2.1 hinner (.cons rfl rfl hargs hlenυ hfields) (by
                      simp_all [Value.deadMutBorrow.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2.1 hinner (.cons rfl rfl hargs hlenυ hfields) (by
                      simp_all [Value.deadShrBorrow.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ih hwf.1 hinner (.cons rfl rfl hargs hlenυ hfields) (by
                      simp_all [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner (.cons rfl rfl hargs hlenυ hfields) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                change vinner.WellFormed D Δ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner (.cons rfl rfl hargs hlenυ hfields) (by
                      simp only [Value.shrLoan.sizeOf_spec] at hsize
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2.1 hinner (.cons rfl rfl hargs hlenυ hfields) (by
                      simp_all [Value.bot.sizeOf_spec]
                      omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (mutLoan_wf_view hwf hmem))
                    hinner (.cons rfl rfl hargs hlenυ hfields))
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (virtualMutLoan_wf_view hwf hmem))
                    hinner (.cons rfl rfl hargs hlenυ hfields))
            | var hv hτ hcontains => simp at hτ
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | tuple hv hτ hlen hcomponents => simp_all
            | mutBorrow hv hτ ha0 hpromise hinner => simp_all
            | deadMutBorrow hv hτ ha0 hpromise hinner => simp_all
            | shrBorrow hv hτ ha0 hinner => simp_all
            | deadShrBorrow hv hτ ha0 hinner => simp_all
            | fakeMutLoan hv hτ ha0 hinner => simp_all
            | shrLoan hv hτ hinner => simp_all
            | box hv hτ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | mutLoanRight hτ hinner => simp_all
            | shrLoanRight hτ hinner => simp_all
            | mutBorrowDeadRight hτ hdead hcompat => simp_all
            | shrBorrowDeadRight hτ hdead hcompat => simp_all
            | adt hv hτ hshared => simp_all
        | consAdt hsource htarget hargs hnidx hfieldTypes hlenυ hfields =>
            subst hsource
            subst htarget
            cases h with
            | cons hv hτ hshared hlenv hfieldsv =>
                -- The target of `SharedSubtype-Cons-Adt` is a *folded* ADT, and
                -- `SharedSubtype-Adt` (LLBCα) has no field premises: only the
                -- BC subtyping on the type arguments has to be composed.
                injection hτ
                subst_vars
                exact .adt rfl rfl
                  (BC.SharedSubtype.trans hD hwf.2.2.1 hshared hargs)
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ih hwf.2.2.2.2.1 hinner (.consAdt rfl rfl hargs hnidx rfl hlenυ hfields) (by
                      simp_all [Value.deadMutBorrow.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2.1 hinner (.consAdt rfl rfl hargs hnidx rfl hlenυ hfields) (by
                      simp_all [Value.deadShrBorrow.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ih hwf.1 hinner (.consAdt rfl rfl hargs hnidx rfl hlenυ hfields) (by
                      simp_all [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner (.consAdt rfl rfl hargs hnidx rfl hlenυ hfields) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                change vinner.WellFormed D Δ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner (.consAdt rfl rfl hargs hnidx rfl hlenυ hfields) (by
                      simp only [Value.shrLoan.sizeOf_spec] at hsize
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2.1 hinner (.consAdt rfl rfl hargs hnidx rfl hlenυ hfields) (by
                      simp_all [Value.bot.sizeOf_spec]
                      omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (mutLoan_wf_view hwf hmem))
                    hinner (.consAdt rfl rfl hargs hnidx hfieldTypes hlenυ hfields))
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (virtualMutLoan_wf_view hwf hmem))
                    hinner (.consAdt rfl rfl hargs hnidx hfieldTypes hlenυ hfields))
            | var hv hτ hcontains => simp at hτ
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | tuple hv hτ hlen hcomponents => simp_all
            | mutBorrow hv hτ ha0 hpromise hinner => simp_all
            | deadMutBorrow hv hτ ha0 hpromise hinner => simp_all
            | shrBorrow hv hτ ha0 hinner => simp_all
            | deadShrBorrow hv hτ ha0 hinner => simp_all
            | fakeMutLoan hv hτ ha0 hinner => simp_all
            | shrLoan hv hτ hinner => simp_all
            | box hv hτ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | mutLoanRight hτ hinner => simp_all
            | shrLoanRight hτ hinner => simp_all
            | mutBorrowDeadRight hτ hdead hcompat => simp_all
            | shrBorrowDeadRight hτ hdead hcompat => simp_all
            | adt hv hτ hshared => simp_all
        | adtStruct hsource htarget hone hargs hfieldTypes hlenυ hfields =>
            subst hsource
            subst htarget
            cases h with
            | adt hv hτ hshared =>
                /- **BLOCKER — not provable from the current premises, and
                   apparently false as stated.**

                   `h` was derived by `SharedSubtype-Adt`, whose only premise is
                   `adt T ᾱ τ̄ ≤ˢ adt T ᾱ₃ τ̄₃` on the value's *stored shared
                   view* `(ᾱ, τ̄)`; it says nothing about the field values `ṿ`.
                   The BC step then unfolds the target with
                   `SharedSubtype-Adt-Struct`, so the goal is a shared view at a
                   *constructor application*, and the only LLBCα rule that can
                   conclude it is `SharedSubtype-Cons`, which demands a
                   *pointwise* `ṿ[k] ≤ˢ ῡ[k]`.

                   That pointwise fact is not derivable.  `Value.WellFormed`
                   relates the field values only to the field types of the
                   *current* arguments, `fieldTypes n β̄ τ̄'`, whereas `ῡ` sits
                   above the field types of `τ`'s own arguments,
                   `fieldTypes n ᾱ₃ τ̄₃`.  Note three distinct argument tuples
                   are in play: the value's stored shared view `(ᾱ, τ̄)`, its
                   current view `(β̄, τ̄')` — where `ṿ` lives — and `τ`'s
                   arguments, which `SharedSubtype-Adt` only places *above* the
                   stored shared view, not equal to it.  The sole connection is
                   `Subtype (adt T ᾱ τ̄) (adt T β̄ τ̄')` (well-formedness), i.e.
                   the stored shared view is a *subtype* of the current one, so
                   `ṿ` and `τ`'s field types are both above a common lower
                   bound — which relates neither to the other.  Note this is a
                   gap in the premises, not a missing lemma: variance
                   monotonicity of `fieldTypes` already exists
                   (`TypeDecl.fieldTypes_subtype` / `_sharedSubtype`,
                   `BC.Proofs.Variance`) and only ever transports along that
                   same direction, so it does not bridge it.

                   Counterexample sketch (single-constructor, covariant
                   `struct S<X> { f : X }`).  Take `A = shrBorrow α_A σ` and
                   `B = shrBorrow α_B σ` with `α_B < α_A` strictly in `Γ`, so
                   `A ≤ B` by `Subtype-SharedBorrow` but *not* `B ≤ˢ A`.  Let
                   `v = adt S (some 0) false [] [A] [] [B] [w]` with `w` of
                   current view `B`: `v` is well formed (`A ≤ B` is exactly the
                   shared-below-current clause, and `w` is typed at
                   `fieldTypes 0 [] [B] = [B]`), and `v ≤ˢ adt S [] [A]` holds
                   by `SharedSubtype-Adt`.  BC then gives
                   `adt S [] [A] ≤ˢ cons S 0 [] [A] [A]`, but the conclusion
                   would require `w ≤ˢ A`, i.e. essentially `B ≤ˢ A`, which
                   fails.

                   Closing this needs a *rule or invariant* change, which is out
                   of scope here — either strengthen `Value.WellFormed` so an
                   ADT's field values are also related to its shared-view field
                   types, or restrict `SharedSubtype-Adt` so a stored shared
                   view cannot be a strict subtype of the current type. -/
                sorry
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ih hwf.2.2.2.2.1 hinner (.adtStruct rfl rfl hone hargs rfl hlenυ hfields) (by
                      simp_all [Value.deadMutBorrow.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ih hwf.2.2.2.1 hinner (.adtStruct rfl rfl hone hargs rfl hlenυ hfields) (by
                      simp_all [Value.deadShrBorrow.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ih hwf.1 hinner (.adtStruct rfl rfl hone hargs rfl hlenυ hfields) (by
                      simp_all [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf at hwf
                exact .fakeMutLoanSkip rfl
                  (ih hwf hinner (.adtStruct rfl rfl hone hargs rfl hlenυ hfields) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                change vinner.WellFormed D Δ Γwf at hwf
                exact .shrLoanLeft rfl
                  (ih hwf hinner (.adtStruct rfl rfl hone hargs rfl hlenυ hfields) (by
                      simp only [Value.shrLoan.sizeOf_spec] at hsize
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ih hwf.2.2.1 hinner (.adtStruct rfl rfl hone hargs rfl hlenυ hfields) (by
                      simp_all [Value.bot.sizeOf_spec]
                      omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (mutLoan_wf_view hwf hmem))
                    hinner (.adtStruct rfl rfl hone hargs hfieldTypes hlenυ hfields))
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (virtualMutLoan_wf_view hwf hmem))
                    hinner (.adtStruct rfl rfl hone hargs hfieldTypes hlenυ hfields))
            | var hv hτ hcontains => simp at hτ
            | lit hv hτ => simp_all [BC.Literal.Val.toType]
            | tuple hv hτ hlen hcomponents => simp_all
            | mutBorrow hv hτ ha0 hpromise hinner => simp_all
            | deadMutBorrow hv hτ ha0 hpromise hinner => simp_all
            | shrBorrow hv hτ ha0 hinner => simp_all
            | deadShrBorrow hv hτ ha0 hinner => simp_all
            | fakeMutLoan hv hτ ha0 hinner => simp_all
            | shrLoan hv hτ hinner => simp_all
            | box hv hτ hinner => simp_all
            | botBot hv hτ hcompat => simp_all
            | bot hτ hcompat => simp_all
            | mutLoanRight hτ hinner => simp_all
            | shrLoanRight hτ hinner => simp_all
            | mutBorrowDeadRight hτ hdead hcompat => simp_all
            | shrBorrowDeadRight hτ hdead hcompat => simp_all
            | cons hv hτ hshared hlen hfieldsv => simp_all
  exact key (sizeOf v + sizeOf τ + sizeOf τ' + 1)
    hwf h h' (by omega)

end BorrowCheck.LLBCA
