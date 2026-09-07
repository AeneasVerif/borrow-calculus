module

public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

set_option maxHeartbeats 1000000 in
/-- Shared subtyping from well-formed LLBCα values composes with BC shared
    subtyping. -/
theorem SharedSubtypeVT.trans {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Αwf : BC.LftSet}
    {allowDead : Bool} {v : Value} {τ τ' : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead)
    (h : SharedSubtypeVT D Δ Γ v τ)
    (h' : BC.SharedSubtype D Δ.toBC Γ τ τ') :
    SharedSubtypeVT D Δ Γ v τ' := by
  /- **Termination.** `SharedSubtype-Adt`'s field premises force the recursion to
     compose a field value with a BC step through a *computed field type*, whose
     size is not bounded by `sizeOf v + sizeOf τ + sizeOf τ'`. What does strictly
     decrease in those cases is the value `v` (the field `vs[k]` is a subterm of
     `v`). So the primary measure is `sizeOf v`: `keyInner` runs the whole case
     analysis for a fixed `v`, using the outer hypothesis `ihv` for every recursion
     that strictly shrinks `v`, and an inner induction on `sizeOf τ + sizeOf τ'`
     only for the two value-preserving `…-Right` steps
     (`SharedSubtype-MutableLoan-Right`, `SharedSubtype-SharedLoan-Right`). -/
  have keyInner : ∀ {Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
      {v : Value},
      (∀ {Γ₀ Γwf₀ : LftCtx} {Αwf₀ : BC.LftSet} {allowDead₀ : Bool}
          {v₀ : Value} {τ₀ τ₀' : BC.Value},
        v₀.WellFormed D Δ Γwf₀ Αwf₀ allowDead₀ →
        SharedSubtypeVT D Δ Γ₀ v₀ τ₀ →
        BC.SharedSubtype D Δ.toBC Γ₀ τ₀ τ₀' →
        sizeOf v₀ < sizeOf v →
        SharedSubtypeVT D Δ Γ₀ v₀ τ₀') →
      v.WellFormed D Δ Γwf Αwf allowDead →
      ∀ n, ∀ {Γ : LftCtx} {τ τ' : BC.Value},
      SharedSubtypeVT D Δ Γ v τ →
      BC.SharedSubtype D Δ.toBC Γ τ τ' →
      sizeOf τ + sizeOf τ' < n →
      SharedSubtypeVT D Δ Γ v τ' := by
    intro Γwf Αwf allowDead v ihv hwf n
    induction n with
    | zero =>
        intro Γ τ τ' h h' hsize
        omega
    | succ n ih =>
        intro Γ τ τ' h h' hsize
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
              (ih (h.mono hctx) hinner (by
                simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
                omega))
        | shrLoanRight hsource htarget hinner =>
            subst hsource
            subst htarget
            exact .shrLoanRight rfl
              (ih h hinner (by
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
                  (ihv hwf.2.2.1 hinner hcurrent (by
                    simp only [Value.mutBorrow.sizeOf_spec]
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
                  (ihv hwf.2.2.2.2.1 hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ihv hwf.2.2.2.1 hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ τ_source v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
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
            | lit hv hτ => simp [BC.Literal.Val.toType] at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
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
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (cyclicMutLoan_wf_view hwf hmem))
                    hinner
                    (.mutBorrow rfl rfl hα hpromise hcurrent))
            | cyclicMutBorrow hv hτ hαC hpromiseC hinnerC =>
                injection hτ
                subst_vars
                exact .cyclicMutBorrow rfl rfl
                  (BC.LftLe.trans hα hαC)
                  (BC.Compat.trans hpromiseC hpromise)
                  (BC.SharedSubtype.trans hD hwf.2.2.2.2.2 hinnerC hcurrent)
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
                  (ihv hwf.2.2.2.2.1 hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ihv hwf.2.2.2.1 hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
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
            | lit hv hτ => simp [BC.Literal.Val.toType] at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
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
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (cyclicMutLoan_wf_view hwf hmem))
                    hinner
                    (.shrBorrow rfl rfl hα hcurrent))
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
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
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoan rfl rfl (BC.LftLe.trans hα₀ hα)
                  (ihv hwf hinner hcurrent (by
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
                  (ih
                    (hinner.mono hctx)
                    (hcurrent.mono (BC.Ctx.Le.kill_self Γ β)) (by
                      simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
                      omega))
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ihv hwf.2.2.2.2.1 hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ihv hwf.2.2.2.1 hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner
                    (.mutLoan rfl rfl hα hcurrent) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | lit hv hτ => simp [BC.Literal.Val.toType] at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (cyclicMutLoan_wf_view hwf hmem))
                    hinner
                    (.mutLoan rfl rfl hα hcurrent))
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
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
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoan rfl rfl
                  (ihv hwf hinner hcurrent (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | shrLoanRight hτ hinner =>
                injection hτ
                subst_vars
                exact .shrLoanRight rfl
                  (ih hinner hcurrent (by
                    simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
                    omega))
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ihv hwf.2.2.2.2.1 hinner
                    (.shrLoan rfl rfl hcurrent) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ihv hwf.2.2.2.1 hinner
                    (.shrLoan rfl rfl hcurrent) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner
                    (.shrLoan rfl rfl hcurrent) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner
                    (.shrLoan rfl rfl hcurrent) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner
                    (.shrLoan rfl rfl hcurrent) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner
                    (.shrLoan rfl rfl hcurrent) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | lit hv hτ => simp [BC.Literal.Val.toType] at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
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
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (cyclicMutLoan_wf_view hwf hmem))
                    hinner
                    (.shrLoan rfl rfl hcurrent))
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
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
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .box rfl rfl
                  (ihv hwf hinner hcurrent (by
                    simp only [Value.box.sizeOf_spec]
                    omega))
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ihv hwf.2.2.2.2.1 hinner
                    (.box rfl rfl hcurrent) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ihv hwf.2.2.2.1 hinner
                    (.box rfl rfl hcurrent) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner
                    (.box rfl rfl hcurrent) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (.box rfl rfl hcurrent) (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (.box rfl rfl hcurrent) (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (.box rfl rfl hcurrent) (by
                    simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | lit hv hτ => simp [BC.Literal.Val.toType] at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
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
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (cyclicMutLoan_wf_view hwf hmem))
                    hinner (.box rfl rfl hcurrent))
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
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
                  exact ihv (Values.WellFormed.get hwf i hi)
                    (hcomponents₀ i hi) (hcomponents i hi₀)
                    (Value.getElem_size_lt vs i hi))
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ihv hwf.2.2.2.2.1 hinner
                    htuple (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ihv hwf.2.2.2.1 hinner
                    htuple (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner
                    htuple (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner htuple (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner htuple (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner htuple (by
                    simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | lit hv hτ => simp [BC.Literal.Val.toType] at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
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
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (cyclicMutLoan_wf_view hwf hmem))
                    hinner htuple)
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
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
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner hcurrent (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | mutLoanRight hτ hinner =>
                injection hτ
                subst_vars
                rename_i α₀ τ_source
                cases α₀ with
                | none =>
                    exact ih hinner hcurrent (by
                      simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
                      omega)
                | some α₀ =>
                    have hkill := BC.Ctx.Le.kill_self Γ (some α₀)
                    have hback := BC.Ctx.Le.kill_dead_reverse hdead
                    exact (ih hinner
                      (hcurrent.mono hkill) (by
                        simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
                        omega)).mono hback
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ihv hwf.2.2.2.2.1 hinner
                    houter (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ihv hwf.2.2.2.1 hinner
                    houter (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner houter (by
                    simp only [Value.virtualMutLoan.sizeOf_spec]
                    omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner houter (by
                    simp only [Value.fakeMutLoan.sizeOf_spec,
                      BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner houter (by
                    simp only [Value.shrLoan.sizeOf_spec,
                      BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner houter (by
                    simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | lit hv hτ => simp [BC.Literal.Val.toType] at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (cyclicMutLoan_wf_view hwf hmem))
                    hinner houter)
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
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
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner hcurrent (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | shrLoanRight hτ hinner =>
                injection hτ
                subst_vars
                exact ih hinner hcurrent (by
                  simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
                  omega)
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ihv hwf.2.2.2.2.1 hinner houter (by
                    simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ihv hwf.2.2.2.1 hinner houter (by
                    simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner houter (by
                    simp only [Value.virtualMutLoan.sizeOf_spec]
                    omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner houter (by
                    simp only [Value.fakeMutLoan.sizeOf_spec,
                      BC.Value.shrLoan.sizeOf_spec] at hsize ⊢
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner houter (by
                    simp only [Value.shrLoan.sizeOf_spec,
                      BC.Value.shrLoan.sizeOf_spec] at hsize ⊢
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner houter (by
                    simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | lit hv hτ => simp [BC.Literal.Val.toType] at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (cyclicMutLoan_wf_view hwf hmem))
                    hinner
                    houter)
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
        | adt hsource htarget hdB hlenα hlft hlenτ hargs =>
            subst hsource
            subst htarget
            cases h with
            | adt hv hτ hdV hcompat hidx hm hfieldTypes hlen hfields =>
                /- Both the intermediate `τ` and the target `τ'` are folded ADTs.
                   The BC `SharedSubtype-Adt` step carries the pointwise
                   lifetime/type-argument premises (`hlenα`, `hlft`, `hlenτ`,
                   `hargs`), which `TypeDecl.fieldTypes_sharedSubtype` turns into a
                   BC shared subtyping between the field types at the two argument
                   tuples. Composing `SharedSubtype-Adt`'s own field premises
                   (`hfields`, at the intermediate arguments) with those field
                   steps through `ihv` (on the strictly smaller `vs[k]`) supplies
                   the field premises at the target arguments. -/
                injection hτ
                subst_vars
                /- The intermediate view's well-formedness comes from the value's
                   own BC header well-formedness through `SharedSubtype-Adt`'s
                   compatibility premise. -/
                have hwfCur := (BC.Compat.wellFormed_iff hD hcompat).mp hwf.2.2
                obtain rfl := hdB.unique hdV
                have hstep := BC.SharedSubtype.adt rfl rfl hdB hlenα hlft hlenτ hargs
                have hwfTgt := (hstep.wellFormed_iff hD).mp hwfCur
                obtain ⟨⟨_, hdCur, _, hlenTVcur⟩, hargsCur⟩ :=
                  BC.Value.WellFormed.adt_iff.mp hwfCur
                obtain rfl := hdB.unique hdCur
                obtain ⟨⟨_, hdTgt, _, hlenTVtgt⟩, hargsTgt⟩ :=
                  BC.Value.WellFormed.adt_iff.mp hwfTgt
                obtain rfl := hdB.unique hdTgt
                have hok : BC.SubstWfOk D _ Δ.toBC _ _ :=
                  ⟨hD, hlenTVcur, hlenTVtgt, hargsCur, hargsTgt, by
                    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
                    simp only [List.getElem_map]
                    exact (hargs j (by simpa using hj)).toShape⟩
                /- The rebuilt `SharedSubtype-Adt` needs its header at the *target*
                   arguments: compose the stored one with the BC step, which is a
                   compatibility because its source is well formed. -/
                have hcompatTgt := hcompat.trans (hstep.toCompat hD hwfCur)
                refine .adt rfl rfl hdB hcompatTgt
                  rfl hm rfl (by
                    simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen ⊢
                    omega) (fun k hk hk' => ?_)
                have hkS := hlen ▸ hk
                refine ihv (Values.WellFormed.get hwf.2.1 k hk)
                  (hfields k hk hkS)
                  (BC.TypeDecl.fieldTypes_sharedSubtype (hD.consistent hdB)
                    (hD.wfVarianceCond hdB) (hD.wellFormedCtors hdB) hok
                    hlenα hlft hlenτ hargs k hkS) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.adt.sizeOf_spec]
                omega
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ihv hwf.2.2.2.2.1 hinner (.adt rfl rfl hdB hlenα hlft hlenτ hargs) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ihv hwf.2.2.2.1 hinner (.adt rfl rfl hdB hlenα hlft hlenτ hargs) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (.adt rfl rfl hdB hlenα hlft hlenτ hargs) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (.adt rfl rfl hdB hlenα hlft hlenτ hargs) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (.adt rfl rfl hdB hlenα hlft hlenτ hargs) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (.adt rfl rfl hdB hlenα hlft hlenτ hargs) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (mutLoan_wf_view hwf hmem))
                    hinner (.adt rfl rfl hdB hlenα hlft hlenτ hargs))
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (virtualMutLoan_wf_view hwf hmem))
                    hinner (.adt rfl rfl hdB hlenα hlft hlenτ hargs))
            | var hv hτ hcontains => simp at hτ
            | lit hv hτ => simp [BC.Literal.Val.toType] at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | shrBorrow hv hτ ha0 hinner => simp at hτ
            | deadShrBorrow hv hτ ha0 hinner => simp at hτ
            | fakeMutLoan hv hτ ha0 hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (cyclicMutLoan_wf_view hwf hmem))
                    hinner (.adt rfl rfl hdB hlenα hlft hlenτ hargs))
            | cyclicMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
        | cons hsource htarget hargs hlenυ hfields =>
            subst hsource
            subst htarget
            cases h with
            | cons hv hτ hcompat hlenv hfieldsv =>
                injection hτ
                subst_vars
                /- The rebuilt `SharedSubtype-Cons` header is this rule's own
                   compatibility premise composed with the compatibility read off
                   the BC `SharedSubtype-Cons` step's header. -/
                have hwfMid := (BC.Compat.wellFormed_iff hD hcompat).mp hwf.2.2
                refine .cons rfl rfl
                  (hcompat.trans (hargs.toCompat hD hwfMid))
                  (by omega) (fun k hk => ?_)
                have hkμ := hlenv ▸ hk
                apply ihv (Values.WellFormed.get hwf.2.1 k hk)
                  (hfieldsv k hk) (hfields k hkμ)
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.adt.sizeOf_spec]
                omega
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ihv hwf.2.2.2.2.1 hinner (.cons rfl rfl hargs hlenυ hfields) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ihv hwf.2.2.2.1 hinner (.cons rfl rfl hargs hlenυ hfields) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (.cons rfl rfl hargs hlenυ hfields) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (.cons rfl rfl hargs hlenυ hfields) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (.cons rfl rfl hargs hlenυ hfields) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (.cons rfl rfl hargs hlenυ hfields) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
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
            | lit hv hτ => simp [BC.Literal.Val.toType] at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | shrBorrow hv hτ ha0 hinner => simp at hτ
            | deadShrBorrow hv hτ ha0 hinner => simp at hτ
            | fakeMutLoan hv hτ ha0 hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat => simp at hτ
            | adt hv hτ => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (cyclicMutLoan_wf_view hwf hmem))
                    hinner (.cons rfl rfl hargs hlenυ hfields))
            | cyclicMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
        | consAdt hsource htarget hdB hargs hnidx hfieldTypes hlenυ hfields =>
            subst hsource
            subst htarget
            cases h with
            | cons hv hτ hcompat hlenv hfieldsv =>
                /- Compose the LLBCα field premises `vs[k] ≤ˢ υs[k]` with the BC
                   `SharedSubtype-Cons-Adt` field steps `υs[k] ≤ τf[k]` via `ihv`
                   (on the strictly smaller field value `vs[k]`). The rebuilt
                   `SharedSubtype-Adt` needs a compatibility header at the target
                   arguments: compose `SharedSubtype-Cons`'s own compatibility
                   header with the compatibility read off the BC step. -/
                injection hτ
                subst_vars
                have hwfMid := (BC.Compat.wellFormed_iff hD hcompat).mp hwf.2.2
                have hcompatTgt := hcompat.trans (hargs.toCompat hD hwfMid)
                refine .adt rfl rfl hdB hcompatTgt
                  rfl hnidx rfl (by omega) (fun k hk hk' => ?_)
                refine ihv (Values.WellFormed.get hwf.2.1 k hk)
                  (hfieldsv k hk) (hfields k (by omega)) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.adt.sizeOf_spec]
                omega
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ihv hwf.2.2.2.2.1 hinner (.consAdt rfl rfl hdB hargs hnidx rfl hlenυ hfields) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ihv hwf.2.2.2.1 hinner (.consAdt rfl rfl hdB hargs hnidx rfl hlenυ hfields) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (.consAdt rfl rfl hdB hargs hnidx rfl hlenυ hfields) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (.consAdt rfl rfl hdB hargs hnidx rfl hlenυ hfields) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (.consAdt rfl rfl hdB hargs hnidx rfl hlenυ hfields) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (.consAdt rfl rfl hdB hargs hnidx rfl hlenυ hfields) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (mutLoan_wf_view hwf hmem))
                    hinner (.consAdt rfl rfl hdB hargs hnidx hfieldTypes hlenυ hfields))
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (virtualMutLoan_wf_view hwf hmem))
                    hinner (.consAdt rfl rfl hdB hargs hnidx hfieldTypes hlenυ hfields))
            | var hv hτ hcontains => simp at hτ
            | lit hv hτ => simp [BC.Literal.Val.toType] at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | shrBorrow hv hτ ha0 hinner => simp at hτ
            | deadShrBorrow hv hτ ha0 hinner => simp at hτ
            | fakeMutLoan hv hτ ha0 hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat => simp at hτ
            | adt hv hτ => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (cyclicMutLoan_wf_view hwf hmem))
                    hinner (.consAdt rfl rfl hdB hargs hnidx hfieldTypes hlenυ hfields))
            | cyclicMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
        | adtStruct hsource htarget hdB hone hargs hfieldTypes hlenυ hfields =>
            subst hsource
            subst htarget
            cases h with
            | adt hv hτ hdV hcompatv hidxv hmv hfieldTypesv hlenv hfieldsv =>
                /- `SharedSubtype-Adt` carries its field premises `hfieldsv`
                   (`vs[k] ≤ˢ (fieldTypes m ᾱ' τ̄')[k]`), instantiated at the target
                   ADT's arguments. `Adt-Struct` forces a single constructor
                   (`hone`), so `m = 0` and those field types are exactly the
                   `Adt-Struct` field types read by `hfields` (`(fieldTypes 0 …)[k]
                   ≤ υs[k]`). Composing the two pointwise through `ihv` closes the
                   `SharedSubtype-Cons` field premises. -/
                injection hτ
                subst_vars
                obtain rfl := hdB.unique hdV
                obtain rfl := Nat.lt_one_iff.mp (hone ▸ hmv)
                /- The rebuilt `SharedSubtype-Cons` header is `SharedSubtype-Adt`'s
                   own compatibility premise composed with the compatibility read
                   off the BC `SharedSubtype-Adt-Struct` step's header. Both are
                   between ADT headers, and compatibility is transitive, so the
                   span closes -- which it does not for an ordering premise. -/
                have hwfMid := (BC.Compat.wellFormed_iff hD hcompatv).mp hwf.2.2
                refine .cons rfl rfl
                  (hcompatv.trans (hargs.toCompat hD hwfMid))
                  (by omega) (fun k hk => ?_)
                have hkf := hlenv ▸ hk
                refine ihv (Values.WellFormed.get hwf.2.1 k hk)
                  (hfieldsv k hk hkf) (hfields k hkf) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.adt.sizeOf_spec]
                omega
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ihv hwf.2.2.2.2.1 hinner (.adtStruct rfl rfl hdB hone hargs rfl hlenυ hfields) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ihv hwf.2.2.2.1 hinner (.adtStruct rfl rfl hdB hone hargs rfl hlenυ hfields) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (.adtStruct rfl rfl hdB hone hargs rfl hlenυ hfields) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (.adtStruct rfl rfl hdB hone hargs rfl hlenυ hfields) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (.adtStruct rfl rfl hdB hone hargs rfl hlenυ hfields) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (.adtStruct rfl rfl hdB hone hargs rfl hlenυ hfields) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (mutLoan_wf_view hwf hmem))
                    hinner (.adtStruct rfl rfl hdB hone hargs hfieldTypes hlenυ hfields))
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (virtualMutLoan_wf_view hwf hmem))
                    hinner (.adtStruct rfl rfl hdB hone hargs hfieldTypes hlenυ hfields))
            | var hv hτ hcontains => simp at hτ
            | lit hv hτ => simp [BC.Literal.Val.toType] at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | shrBorrow hv hτ ha0 hinner => simp at hτ
            | deadShrBorrow hv hτ ha0 hinner => simp at hτ
            | fakeMutLoan hv hτ ha0 hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat => simp at hτ
            | cons hv hτ hcompat hlen hfieldsv => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SharedSubtype.trans hD
                    (BC.Value.WellFormed.mutLoan_iff.mpr (cyclicMutLoan_wf_view hwf hmem))
                    hinner (.adtStruct rfl rfl hdB hone hargs hfieldTypes hlenυ hfields))
            | cyclicMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
  have key : ∀ N, ∀ {Γ Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
      {v : Value} {τ τ' : BC.Value},
      v.WellFormed D Δ Γwf Αwf allowDead →
      SharedSubtypeVT D Δ Γ v τ →
      BC.SharedSubtype D Δ.toBC Γ τ τ' →
      sizeOf v < N →
      SharedSubtypeVT D Δ Γ v τ' := by
    intro N
    induction N with
    | zero =>
        intro Γ Γwf Αwf allowDead v τ τ' hwf h h' hv
        omega
    | succ N ihN =>
        intro Γ Γwf Αwf allowDead v τ τ' hwf h h' hv
        exact keyInner
          (fun hwf₀ h₀ h₀' hlt => ihN hwf₀ h₀ h₀' (by omega)) hwf
          (sizeOf τ + sizeOf τ' + 1) h h' (by omega)
  exact key (sizeOf v + 1) hwf h h' (by omega)

/-- A well-formed value admits its deterministic BC conversion as a shared view.

    Moved here (from `Typing/ToBC.lean`, now deleted) so that its folded-ADT case can
    use `SharedSubtypeVT.trans`: a field value is shared-below its own `toBC`
    (`ih`), whose ordinary BC subtype to the declared field type (`Value.WellFormed`'s
    `HasType` clause, turned into a shared subtype by `BC.Subtype.toShared`) then
    composes to the `SharedSubtype-Adt` field premise `vs[k] ≤ˢ (fieldTypes m ᾱ τ̄)[k]`. -/
theorem Value.WellFormed.shared_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ Γ Α allowDead) :
    SharedSubtypeVT D Δ Γ v v.toBC := by
  have key : ∀ n, ∀ {Α : BC.LftSet} {v : Value}, v.WellFormed D Δ Γ Α allowDead →
      sizeOf v < n → SharedSubtypeVT D Δ Γ v v.toBC := by
    intro n
    induction n with
    | zero =>
        intro Α v hwf hsize
        omega
    | succ n ih =>
        intro Α v hwf hsize
        cases v with
        | lit lv => exact .lit rfl (by simp only [Value.toBC])
        | var name v =>
            obtain ⟨τ, hlookup, _⟩ := hwf
            exact .var rfl (by simp only [Value.toBC]) ⟨τ, hlookup⟩
        | tuple vs =>
            exact .tuple (τs := vs.map Value.toBC)
              rfl (by simp only [Value.toBC])
              (by simp) (fun i hi => by
                simpa only [List.getElem_map] using
                  ih (Values.WellFormed.get hwf i hi)
                    (by
                      have hcomponent := Value.getElem_size_lt vs i hi
                      omega))
        | mutLoan vis ℓ α₀ α τ_f τs =>
            /- ToBc-MutLoan-Visible keeps the BC mutable-loan wrapper, so the shared
               view is reflexive; ToBc-MutLoan-Hidden drops it, and
               SharedSubtype-MutableLoan-Dead-Left bridges the gap using the
               deadness that well-formedness forces on a hidden loan. -/
            cases vis with
            | false =>
                exact .mutLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                  (.mutLoanDeadLeft rfl (by simp only [Value.toBC])
                    (hwf.2.1 rfl)
                    (BC.SharedSubtype.refl (Δ := Δ.toBC) rfl))
            | true =>
                exact .mutLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                  (BC.SharedSubtype.refl (Δ := Δ.toBC)
                    (by simp only [Value.toBC]))
        | mutBorrow ℓ α₀ α τ_p v =>
            exact .mutBorrow rfl (by simp only [Value.toBC])
              hwf.1 (BC.Compat.refl rfl)
              (ih hwf.2.2.1 (by simp_all; omega))
        | deadMutBorrow α τ_p τ_c v_inner =>
            exact .deadMutBorrow rfl (by simp only [Value.toBC])
              (BC.LftLe.refl rfl)
              (BC.Compat.refl rfl) (BC.SharedSubtype.refl (Δ := Δ.toBC) rfl)
        | cyclicMutBorrow ℓ β τ_p τ_c v =>
            /- A cyclic mutable borrow is a dead borrow, so the shared view is
               reflexive on its stored lifetime and its two stored types. -/
            exact .cyclicMutBorrow rfl (by simp only [Value.toBC])
              (BC.LftLe.refl rfl)
              (BC.Compat.refl rfl) (BC.SharedSubtype.refl (Δ := Δ.toBC) rfl)
        | cyclicMutLoan vis ℓ α τ_f τs =>
            cases vis with
            | false =>
                exact .cyclicMutLoan rfl
                  (latestFuture_mem τ_f τs)
                  (.mutLoanDeadLeft rfl (by simp only [Value.toBC])
                    (hwf.1 rfl)
                    (BC.SharedSubtype.refl (Δ := Δ.toBC) rfl))
            | true =>
                exact .cyclicMutLoan (β := α) rfl
                  (latestFuture_mem τ_f τs)
                  (BC.SharedSubtype.refl (Δ := Δ.toBC)
                    (by simp only [Value.toBC]))
        | virtualMutLoan α₀ α v τ_f τs =>
            exact .virtualMutLoan rfl hwf.2.1
              (latestFuture_mem τ_f τs)
              (BC.SharedSubtype.refl (Δ := Δ.toBC)
                (by simp only [Value.toBC]))
        | fakeMutLoan α v =>
            exact .fakeMutLoan rfl (by simp only [Value.toBC])
              (BC.LftLe.refl rfl)
              (ih hwf (by
                simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                omega))
        | shrLoan vis ℓ α v =>
            /- ToBc-SharedLoan-Visible keeps the BC shared-loan wrapper, so the
               shared view is `SharedSubtype-SharedLoan`; ToBc-SharedLoan-Hidden
               drops it, and `SharedSubtype-SharedLoan-Left`, which carries no
               side condition, bridges the gap. -/
            cases vis with
            | true =>
                exact .shrLoan (β := α) rfl (by simp only [Value.toBC])
                  (ih hwf.2 (by
                    simp only [Value.shrLoan.sizeOf_spec] at hsize
                    omega))
            | false =>
                exact .shrLoanLeft rfl
                  (by
                    simp only [Value.toBC]
                    exact ih hwf.2 (by
                      simp only [Value.shrLoan.sizeOf_spec] at hsize
                      omega))
        | shrBorrow ℓ P α₀ τ₀ α τ =>
            exact .shrBorrow rfl (by simp only [Value.toBC]) hwf.1 hwf.2.1
        | deadShrBorrow α τ v_inner =>
            exact .deadShrBorrow rfl (by simp only [Value.toBC])
              (BC.LftLe.refl rfl)
              (BC.SharedSubtype.refl (Δ := Δ.toBC) rfl)
        | box v =>
            exact .box rfl (by simp only [Value.toBC]) (ih hwf (by
              simp only [Value.box.sizeOf_spec] at hsize
              omega))
        | bot v τ =>
            exact .botBot rfl (by simp only [Value.toBC]) (BC.Compat.refl rfl)
        | adt T n? cons αs τs vs =>
            obtain ⟨⟨T_d, hd, _, _, m, hn_eq, hnlt, hfield_clause⟩, hvs, hwfa⟩ := hwf
            have hfields : ∀ k (hk : k < vs.length),
                SharedSubtypeVT D Δ Γ vs[k] vs[k].toBC := by
              intro k hk
              refine ih (Values.WellFormed.get hvs k hk) ?_
              have hcomponent := Values.getElem_sizeOf_lt vs k hk
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            match hn : n?, hc : cons with
            | some n, true =>
                subst hn
                subst hc
                refine .cons (μs := vs.map Value.toBC)
                  rfl (by simp only [Value.toBC]) (BC.Compat.refl rfl)
                  (by simp) (fun k hk => ?_)
                simpa only [List.getElem_map] using hfields k hk
            | some n, false =>
                subst hn
                subst hc
                obtain ⟨hlen, _, hhas⟩ := hfield_clause _ rfl
                refine .adt rfl (by simp only [Value.toBC]) hd
                  (BC.Compat.refl rfl) hn_eq hnlt rfl hlen (fun k hk hk' => ?_)
                /- `SharedSubtype-Adt`'s field premise `vs[k] ≤ˢ (fieldTypes m ᾱ τ̄)[k]`
                   follows by `SharedSubtypeVT.trans`: `ih` gives `vs[k] ≤ˢ vs[k].toBC`,
                   and `Value.WellFormed`'s `HasType` (`¬cons`) clause gives
                   `vs[k].toBC ≤ (fieldTypes m ᾱ τ̄)[k]` (`BC.Subtype`), which
                   `BC.Subtype.toShared` turns into a `BC.SharedSubtype` step. -/
                have hwfk := Values.WellFormed.get hvs k hk
                obtain ⟨μ, hto, hsub⟩ := hhas rfl k hk hk'
                have hsub' : BC.Subtype D Δ.toBC Γ Α vs[k].toBC
                    (T_d.fieldTypes m αs τs)[k] := by
                  rw [hto.toBC_eq]; exact hsub
                exact SharedSubtypeVT.trans hD hwfk (hfields k hk)
                  (hsub'.toShared hD hwfk.toBC)
            | none, _ =>
                subst hn
                exact absurd hn_eq (by simp)
  exact key (sizeOf v + 1) hwf (Nat.lt_succ_self _)

end BorrowCheck.LLBCA

end
