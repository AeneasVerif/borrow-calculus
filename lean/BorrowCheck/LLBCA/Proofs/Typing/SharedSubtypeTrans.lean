module

public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedSharedHidden
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- The type arguments related by the premises of `SharedSubtype-Adt` have the
    same shapes. -/
private theorem adtArgs_toShape {Δ : BC.TyVarCtx} {Γ : LftCtx} {T_d : BC.TypeDecl}
    {m : BC.SubtypeMode} {τs τs' : List BC.Ty} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      BC.SubtypeMV D Δ Γ (T_d.adtMode j m) (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega))) :
    ∀ j (hj : j < τs.length), τs[j].shape = (τs'[j]'(by omega)).shape :=
  fun j hj => (hτ j hj).toShape

/-- A shared view at a mutable-loan type `.mutLoan β f` either comes from a
    rule whose BC premise can absorb any further BC step from `.mutLoan β f`, or
    carries a view of the payload `f` below `β`. The split avoids needing `β` to
    be dead in `Γ.kill β`, which fails for a bound `β` (reachable in BC through
    `Lft-Dead-Le`). -/
private theorem SharedSubtypeVT.loanView {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Value} {τ : BC.Ty} (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {β : Option Lifetime} {f}, τ = .mutLoan β f →
      (∀ {τ'}, BC.SharedSubtype D Δ.toBC Γ (.mutLoan β f) τ' →
        SharedSubtypeVT D Δ Γ v τ') ∨
      SharedSubtypeVT D Δ (Γ.killOpt β) v f := by
  induction h with
  | lit hv ht hs => intro β f he; cases ht; cases he
  | folded hv hne hs =>
      intro β f he
      subst he
      exact .inl fun hτ => .folded hv hne (BC.SubtypeM.trans hs hτ)
  | fnPtr hv hτ =>
      intro β f he
      subst he
      cases hτ
  | symbolicElim hv ht hi ih | symbolicSubtype hv ht hi ih
  | ifThenElseTrue hv ht hi ht' ih | ifThenElseFalse hv ht ht' hi ih =>
      intro β f he
      cases ht
      cases he
  | var hv ht hc => intro β f he; cases ht; cases he
  | tuple hv ht hl hs ih => intro β f he; cases ht; cases he
  | mutBorrow hv ht hb hp hc ih => intro β f he; cases ht; cases he
  | cyclicMutBorrow hv ht hb hp hc => intro β f he; cases ht; cases he
  | pinnedMutBorrow hv ht hb hp hc => intro β f he; cases ht; cases he
  | deadMutBorrow hv ht hb hp hc => intro β f he; cases ht; cases he
  | shrBorrow hv ht hb hi => intro β f he; cases ht; cases he
  | deadShrBorrow hv ht hb hi => intro β f he; cases ht; cases he
  | mutLoan hv hb hm hs =>
      intro β f he
      subst he
      exact .inl fun hτ => .mutLoan hv hb hm (BC.SubtypeM.trans hs hτ)
  | virtualMutLoan hv hb hm hs =>
      intro β f he
      subst he
      exact .inl fun hτ => .virtualMutLoan hv hb hm (BC.SubtypeM.trans hs hτ)
  | cyclicMutLoan hv hm hs =>
      intro β f he
      subst he
      exact .inl fun hτ => .cyclicMutLoan hv hm (BC.SubtypeM.trans hs hτ)
  | fakeMutLoan hv ht hb hi ih =>
      intro β f he
      cases ht
      injection he with hβ hf
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ hf
      exact .inr (.fakeMutLoanSkip hv (hi.mono (BC.Ctx.Le.kill_self _ _)))
  | virtualMutLoanSkip hv hi ih =>
      intro β f he
      rcases ih he with hl | hr
      · exact .inl fun hτ => .virtualMutLoanSkip hv (hl hτ)
      · exact .inr (.virtualMutLoanSkip hv hr)
  | fakeMutLoanSkip hv hi ih =>
      intro β f he
      rcases ih he with hl | hr
      · exact .inl fun hτ => .fakeMutLoanSkip hv (hl hτ)
      · exact .inr (.fakeMutLoanSkip hv hr)
  | resLoan hv ha hb hp hc hm hs ih =>
      intro β f he
      subst he
      exact .inl fun hτ => .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs hτ)
  | resBorrow hv ha hb hm hf hs =>
      intro β f he
      subst he
      exact .inl fun hτ => .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs hτ)
  | cyclicResLoan hv hb hm hs =>
      intro β f he
      subst he
      exact .inl fun hτ => .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs hτ)
  | cyclicResBorrow hv ht hb hm hf hc => intro β f he; cases ht; cases he
  | activatedResLoan hv ht hd hp hc hi ih => intro β f he; cases ht; cases he
  | activatedResBorrow hv ht hi ih => intro β f he; cases ht; cases he
  | activatedResLoanSkip hv hi ih =>
      intro β f he
      rcases ih he with hl | hr
      · exact .inl fun hτ => .activatedResLoanSkip hv (hl hτ)
      · exact .inr (.activatedResLoanSkip hv hr)
  | activatedResBorrowSkip hv hi ih =>
      intro β f he
      rcases ih he with hl | hr
      · exact .inl fun hτ => .activatedResBorrowSkip hv (hl hτ)
      · exact .inr (.activatedResBorrowSkip hv hr)
  | shrLoan hv ht hi ih => intro β f he; cases ht; cases he
  | box hv ht hi ih => intro β f he; cases ht; cases he
  | botBot hv ht hc => intro β f he; cases ht; cases he
  | botEnter hv hi ih =>
      intro β f he
      rcases ih he with hl | hr
      · exact .inl fun hτ => .botEnter hv (hl hτ)
      · exact .inr (.botEnter hv hr)
  | deadMutBorrowEnter hv hi ih =>
      intro β f he
      rcases ih he with hl | hr
      · exact .inl fun hτ => .deadMutBorrowEnter hv (hl hτ)
      · exact .inr (.deadMutBorrowEnter hv hr)
  | deadShrBorrowEnter hv hi ih =>
      intro β f he
      rcases ih he with hl | hr
      · exact .inl fun hτ => .deadShrBorrowEnter hv (hl hτ)
      · exact .inr (.deadShrBorrowEnter hv hr)
  | adt hv ht => intro β f he; cases ht; cases he
  | cons hv ht => intro β f he; cases ht; cases he
  | variants hv ht | consVariants hv ht | variantsAdt hv ht | variantsCons hv ht =>
      intro β f he; cases ht; cases he
  | bot ht hc => intro β f he; cases ht; cases he
  | mutBorrowDeadRight ht hc => intro β f he; cases ht; cases he
  | shrBorrowDeadRight ht hc => intro β f he; cases ht; cases he
  | shrLoanLeft hv hi ih =>
      intro β f he
      rcases ih he with hl | hr
      · exact .inl fun hτ => .shrLoanLeft hv (hl hτ)
      · exact .inr (.shrLoanLeft hv hr)
  | mutLoanRight ht hi ih =>
      intro β f he
      cases ht
      injection he with hβ hf
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ hf
      exact .inr hi
  | shrLoanRight ht hi ih => intro β f he; cases ht; cases he
  | resLoanDeadRight ht hd hpc hcf hi ih => intro β f he; cases ht; cases he
  | resBorrowRight ht hi ih => intro β f he; cases ht; cases he

private theorem SharedSubtypeVT.literal_view {Δ : TyVarCtx} {Γ : LftCtx}
    {lv : Literal} {l : BC.Literal.Ty}
    (h : SharedSubtypeVT D Δ Γ (.lit none lv) (.lit l)) :
    BC.SharedSubtype D Δ.toBC Γ (.lit (.val lv.lit)) (.lit l) := by
  cases h with
  | lit hv ht hs => cases hv; cases ht; exact hs
  | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv
  | folded hv | shrBorrow hv | deadShrBorrow hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | resLoan hv | resBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | activatedResLoanSkip hv | activatedResBorrowSkip hv | shrLoan hv | box hv
  | botBot hv | botEnter hv | deadMutBorrowEnter hv | deadShrBorrowEnter hv | adt hv | cons hv | shrLoanLeft hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | fnPtr hv | variants hv | consVariants hv | variantsAdt hv | variantsCons hv => cases hv
  | bot ht | mutBorrowDeadRight ht | shrBorrowDeadRight ht | mutLoanRight ht | shrLoanRight ht
  | resLoanDeadRight ht | resBorrowRight ht => cases ht

/-- In a set of variants with a single present variant `n`, any present variant is `n`. -/
private theorem lookup_unique_index {V : List (Option (List BC.Ty))} {n n₀ : Nat}
    {υs μs : List BC.Ty} (hn : BC.Variants.lookup V n = some υs)
    (hnone : ∀ n', n' ≠ n → BC.Variants.lookup V n' = none)
    (hlk : BC.Variants.lookup V n₀ = some μs) : n₀ = n ∧ μs = υs := by
  by_cases hne : n₀ = n
  · subst hne
    rw [hn] at hlk
    exact ⟨rfl, (Option.some.inj hlk).symm⟩
  · rw [hnone n₀ hne] at hlk
    cases hlk

set_option maxHeartbeats 1000000 in
/-- Shared subtyping from well-formed LLBCα values composes with BC shared
    subtyping. -/
theorem SharedSubtypeVT.trans {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Αwf : BC.LftSet}
    {allowDead : Bool} {v : Value} {τ τ' : BC.Ty}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead)
    (h : SharedSubtypeVT D Δ Γ v τ)
    (h' : BC.SharedSubtype D Δ.toBC Γ τ τ') :
    SharedSubtypeVT D Δ Γ v τ' := by
  /- Recurse on the value for field and hidden-wrapper descent, and induct on
     the BC derivation for value-preserving steps and primitive composition.
     Generalizing the observation context permits the recursive loan steps to
     kill lifetimes without changing the derivation used by the induction. -/
  have keyBorrow : ∀ {Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
      {v : Value},
      (∀ {Γ₀ Γwf₀ : LftCtx} {Αwf₀ : BC.LftSet} {allowDead₀ : Bool}
          {v₀ : Value} {τ₀ τ₀' : BC.Ty},
        v₀.WellFormed D Δ Γwf₀ Αwf₀ allowDead₀ →
        SharedSubtypeVT D Δ Γ₀ v₀ τ₀ →
        BC.SharedSubtype D Δ.toBC Γ₀ τ₀ τ₀' →
        sizeOf v₀ < sizeOf v →
        SharedSubtypeVT D Δ Γ₀ v₀ τ₀') →
      v.WellFormed D Δ Γwf Αwf allowDead →
      ∀ {Γ : LftCtx} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Ty},
      BC.LftLe Γ β α → BC.SharedSubtype D Δ.toBC Γ τ'_p τ_p →
      BC.SharedSubtype D Δ.toBC Γ τ_c τ'_c →
      SharedSubtypeVT D Δ Γ v (.mutBorrow α τ_p τ_c) →
      SharedSubtypeVT D Δ Γ v (.mutBorrow β τ'_p τ'_c) := by
    intro Γwf Αwf allowDead v ihv hwf Γ α β τ_p τ'_p τ_c τ'_c hα hpromise hcurrent h
    have hstep := BC.SubtypeM.mutBorrow (m := .shared) (Α := ∅) rfl rfl hα hpromise
        hcurrent.of_empty_alpha
    cases h with
    | fnPtr hv hτ => cases hτ
    | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
    | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
        cases ht
    | resLoan hv ha hb hp hc hm hs =>
        exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs hstep)
    | resBorrow hv ha hb hm hf hs =>
        exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs hstep)
    | cyclicResLoan hv hb hm hs =>
        exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs hstep)
    | cyclicResBorrow hv ht hb hm hf hc =>
        injection ht
        subst_free
        exact .cyclicResBorrow rfl rfl (BC.LftLe.trans hα hb) hm
          (BC.SubtypeM.trans hpromise hf) (BC.SubtypeM.trans hc hcurrent)
    | activatedResLoan hv ht => simp at ht
    | activatedResBorrow hv ht => simp at ht
    | activatedResLoanSkip hv hi =>
        subst hv
        exact .activatedResLoanSkip rfl
          (ihv hwf.2.2.1 hi hstep (by
            simp only [Value.activatedResLoan.sizeOf_spec]; omega))
    | activatedResBorrowSkip hv hi =>
        subst hv
        exact .activatedResBorrowSkip rfl
          (ihv hwf.2.1 hi hstep (by
            simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
    | resLoanDeadRight ht => simp at ht
    | resBorrowRight ht => simp at ht
    | var hv hτ hcontains => simp at hτ
    | mutBorrow hv hτ hα₀ hpromise₀ hinner =>
        injection hτ
        subst_free
        exact .mutBorrow rfl rfl (BC.LftLe.trans hα hα₀)
          (BC.SubtypeM.trans hpromise hpromise₀)
          (ihv hwf.2.2.2.1 hinner hcurrent (by
            simp only [Value.mutBorrow.sizeOf_spec]; omega))
    | deadMutBorrow hv hτ hα₀ hpromise₀ hinner =>
        injection hτ
        subst_free
        exact .deadMutBorrow rfl rfl (BC.LftLe.trans hα hα₀)
          (BC.SubtypeM.trans hpromise hpromise₀)
          (BC.SubtypeM.trans hinner hcurrent)
    | virtualMutLoanSkip hv hinner =>
        subst_vars
        exact .virtualMutLoanSkip rfl (ihv hwf.1 hinner hstep (by
          simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
    | fakeMutLoanSkip hv hinner =>
        subst_vars
        exact .fakeMutLoanSkip rfl (ihv hwf hinner hstep (by
          simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
    | shrLoanLeft hv hinner =>
        subst_vars
        exact .shrLoanLeft rfl (ihv hwf.2 hinner hstep (by
          simp only [Value.shrLoan.sizeOf_spec]; omega))
    | botEnter hv hinner =>
        subst_vars
        exact .botEnter rfl (ihv hwf.2.2.1 hinner hstep (by
          simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
    | deadMutBorrowEnter hv hinner =>
        subst_vars
        exact .deadMutBorrowEnter rfl (ihv hwf.2.2.2.2.2.2.2.2.2 hinner hstep (by
          simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
    | deadShrBorrowEnter hv hinner =>
        subst_vars
        exact .deadShrBorrowEnter rfl (ihv hwf.2.2.2.2.2.2 hinner hstep (by
          simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
    | lit hv hτ hs => simp at hτ
    | tuple hv hτ hlen hcomponents => simp at hτ
    | shrBorrow hv hτ hα₀ hinner => simp at hτ
    | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
    | mutLoan hv hα₀ hmem hinner =>
        exact .mutLoan hv hα₀ hmem (BC.SubtypeM.trans hinner hstep)
    | virtualMutLoan hv hα₀ hmem hinner =>
        exact .virtualMutLoan hv hα₀ hmem (BC.SubtypeM.trans hinner hstep)
    | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
    | shrLoan hv hτ hinner => simp at hτ
    | box hv hτ hinner => simp at hτ
    | botBot hv hτ hcompat => simp at hτ
    | bot hτ hcompat => simp at hτ
    | mutBorrowDeadRight hτ hdead hcompat =>
        injection hτ
        subst_free
        exact .mutBorrowDeadRight rfl (BC.LftDead.leDead hdead hα)
          (hcompat.compat (hstep.toCompatRec hD (CompatType.wellFormedL_target hD hwf hcompat)
            ((BC.Compat.closed_iff hD hcompat).mp hwf.toBC_closed)))
    | shrBorrowDeadRight hτ hcompat => simp at hτ
    | mutLoanRight hτ hinner => simp at hτ
    | shrLoanRight hτ hinner => simp at hτ
    | adt hv hτ => simp at hτ
    | cons hv hτ hcompat hlen _ hfields => simp at hτ
    | cyclicMutLoan hv hmem hinner =>
        exact .cyclicMutLoan hv hmem (BC.SubtypeM.trans hinner hstep)
    | cyclicMutBorrow hv hτ hαC hpromiseC hinnerC =>
        injection hτ
        subst_free
        exact .cyclicMutBorrow rfl rfl (BC.LftLe.trans hα hαC)
          (BC.SubtypeM.trans hpromise hpromiseC)
          (BC.SubtypeM.trans hinnerC hcurrent)
    | pinnedMutBorrow hv hτ hα₀ hpromise₀ hinner =>
        injection hτ
        subst_free
        exact .pinnedMutBorrow rfl rfl (BC.LftLe.trans hα hα₀)
          (BC.SubtypeM.trans hpromise hpromise₀)
          (ihv hwf.2.2.2.1 hinner hcurrent (by
            simp only [Value.pinnedMutBorrow.sizeOf_spec]; omega))
    | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
        simp at hτ
  have keyInner : ∀ {Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
      {v : Value},
      (∀ {Γ₀ Γwf₀ : LftCtx} {Αwf₀ : BC.LftSet} {allowDead₀ : Bool}
          {v₀ : Value} {τ₀ τ₀' : BC.Ty},
        v₀.WellFormed D Δ Γwf₀ Αwf₀ allowDead₀ →
        SharedSubtypeVT D Δ Γ₀ v₀ τ₀ →
        BC.SharedSubtype D Δ.toBC Γ₀ τ₀ τ₀' →
        sizeOf v₀ < sizeOf v →
        SharedSubtypeVT D Δ Γ₀ v₀ τ₀') →
      v.WellFormed D Δ Γwf Αwf allowDead →
      ∀ {Γ₀ : LftCtx} {τ τ' : BC.Ty},
      BC.SharedSubtype D Δ.toBC Γ₀ τ τ' →
      ∀ {Γ : LftCtx}, BC.Ctx.Le Γ₀ Γ →
      SharedSubtypeVT D Δ Γ v τ →
      SharedSubtypeVT D Δ Γ v τ' := by
    intro Γwf Αwf allowDead v ihv hwf Γ₀ τ τ' h'
    have h'ₘ : BC.SubtypeM _ _ _ ∅ .shared _ _ := h'
    clear h'
    generalize (∅ : BC.LftSet) = Α at h'ₘ
    induction h'ₘ using BC.SharedSubtype.recShared (motive_2 := fun _ _ _ _ _ => True) with
        | covariant h ih => trivial
        | contravariant h ih => trivial
        | invariant h₀₁ h₁₀ ih₀₁ ih₁₀ => trivial
        | fnPtr hγ hΓ_fb hsource htarget hlen hfresh hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat
            hargs hres =>
            intro Γ hΓ h
            have hstep :=
              (BC.SubtypeM.fnPtrOld (Α := ∅) (m := .shared) hγ hΓ_fb hsource htarget hlen hfresh hC'
                  hΓ' hδ hΓ₃
                hιlen hιlive hC hsat hargs hres).mono hΓ
            obtain ⟨_, _, _, rfl⟩ := BC.Ty.eq_fnPtr_of_mapOptLifetimes hsource
            obtain ⟨_, _, _, rfl⟩ := BC.Ty.eq_fnPtr_of_mapOptLifetimes htarget
            cases h with
            | fnPtr hv hτ hs' =>
                cases hτ
                exact .fnPtr hv rfl (BC.SubtypeM.trans hs' hstep)
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | lit hv ht hs => cases ht
            | symbolicElim hv ht hi => cases ht
            | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht => cases ht
            | mutLoan hv ha hm hs => exact .mutLoan hv ha hm (BC.SubtypeM.trans hs hstep)
            | virtualMutLoan hv ha hm hs => exact .virtualMutLoan hv ha hm (BC.SubtypeM.trans hs hstep)
            | cyclicMutLoan hv hm hs => exact .cyclicMutLoan hv hm (BC.SubtypeM.trans hs hstep)
            | resLoan hv ha hb hp hc hm hs => exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs hstep)
            | resBorrow hv ha hb hm hf hs => exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs hstep)
            | cyclicResLoan hv hb hm hs => exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | virtualMutLoanSkip hv hi =>
                subst v
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi hstep (by
                  simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst v
                exact .fakeMutLoanSkip rfl (ihv hwf hi hstep (by
                  simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst v
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep (by
                  simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst v
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep (by
                  simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst v
                exact .shrLoanLeft rfl (ihv hwf.2 hi hstep (by
                  simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst v
                exact .botEnter rfl (ihv hwf.2.2.1 hi hstep (by
                  simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadMutBorrowEnter hv hi =>
                subst v
                exact .deadMutBorrowEnter rfl (ihv hwf.2.2.2.2.2.2.2.2.2 hi hstep (by
                  simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowEnter hv hi =>
                subst v
                exact .deadShrBorrowEnter rfl (ihv hwf.2.2.2.2.2.2 hi hstep (by
                  simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | var hv ht | tuple hv ht | mutBorrow hv ht | deadMutBorrow hv ht
            | cyclicMutBorrow hv ht | pinnedMutBorrow hv ht | shrBorrow hv ht | deadShrBorrow hv ht
            | fakeMutLoan hv ht | cyclicResBorrow hv ht | activatedResLoan hv ht
            | activatedResBorrow hv ht | shrLoan hv ht | box hv ht | botBot hv ht
            | adt hv ht | cons hv ht => cases ht
            | bot ht | mutBorrowDeadRight ht | shrBorrowDeadRight ht | mutLoanRight ht | shrLoanRight ht
            | resLoanDeadRight ht | resBorrowRight ht => cases ht
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | transRule h₀₁ h₁₂ ih₀₁ ih₁₂ =>
            intro Γ hΓ h
            exact ih₁₂ hΓ (ih₀₁ hΓ h)
        | refl heq =>
            intro Γ hΓ h
            subst heq
            exact h
        | @literalValue Γbase _ src tgt lit hsource htarget =>
            intro Γ hΓ h
            subst src; subst tgt
            have hstep := BC.SubtypeM.literalValue (Α := ∅) (m := .shared) (D := D) (Δ := Δ.toBC)
                (Γ := Γ)
              (lit := lit) rfl rfl
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | lit hv ht hs =>
                cases ht
                exact .lit hv rfl (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht hi =>
                cases ht
                exact .symbolicElim hv rfl (.lit rfl rfl (BC.SubtypeM.trans hi.literal_view hstep))
            | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht => cases ht
            | mutLoan hv ha hm hs => exact .mutLoan hv ha hm (BC.SubtypeM.trans hs hstep)
            | virtualMutLoan hv ha hm hs => exact .virtualMutLoan hv ha hm (BC.SubtypeM.trans hs hstep)
            | cyclicMutLoan hv hm hs => exact .cyclicMutLoan hv hm (BC.SubtypeM.trans hs hstep)
            | resLoan hv ha hb hp hc hm hs => exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs hstep)
            | resBorrow hv ha hb hm hf hs => exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs hstep)
            | cyclicResLoan hv hb hm hs => exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | virtualMutLoanSkip hv hi =>
                subst v
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi hstep (by
                  simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst v
                exact .fakeMutLoanSkip rfl (ihv hwf hi hstep (by
                  simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst v
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep (by
                  simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst v
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep (by
                  simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst v
                exact .shrLoanLeft rfl (ihv hwf.2 hi hstep (by
                  simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst v
                exact .botEnter rfl (ihv hwf.2.2.1 hi hstep (by
                  simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadMutBorrowEnter hv hi =>
                subst v
                exact .deadMutBorrowEnter rfl (ihv hwf.2.2.2.2.2.2.2.2.2 hi hstep (by
                  simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowEnter hv hi =>
                subst v
                exact .deadShrBorrowEnter rfl (ihv hwf.2.2.2.2.2.2 hi hstep (by
                  simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | var hv ht | tuple hv ht | mutBorrow hv ht | deadMutBorrow hv ht
            | cyclicMutBorrow hv ht | pinnedMutBorrow hv ht | shrBorrow hv ht | deadShrBorrow hv ht
            | fakeMutLoan hv ht | cyclicResBorrow hv ht | activatedResLoan hv ht
            | activatedResBorrow hv ht | shrLoan hv ht | box hv ht | botBot hv ht
            | adt hv ht | cons hv ht => cases ht
            | bot ht | mutBorrowDeadRight ht | shrBorrowDeadRight ht | mutLoanRight ht | shrLoanRight ht
            | resLoanDeadRight ht | resBorrowRight ht => cases ht
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | @symbolicElim Γbase _ src tgt s l hsource htarget =>
            intro Γ hΓ h
            subst src; subst tgt
            have hstep := BC.SubtypeM.symbolicElim (Α := ∅) (m := .shared) (D := D) (Δ := Δ.toBC)
                (Γ := Γ)
              (s := s) (τ_lit := l) rfl rfl (by decide)
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicSubtype hv ht hi =>
                cases ht
                exact .symbolicElim hv rfl hi
            | lit hv ht | symbolicElim hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | mutLoan hv ha hm hs => exact .mutLoan hv ha hm (BC.SubtypeM.trans hs hstep)
            | virtualMutLoan hv ha hm hs => exact .virtualMutLoan hv ha hm (BC.SubtypeM.trans hs hstep)
            | cyclicMutLoan hv hm hs => exact .cyclicMutLoan hv hm (BC.SubtypeM.trans hs hstep)
            | resLoan hv ha hb hp hc hm hs => exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs hstep)
            | resBorrow hv ha hb hm hf hs => exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs hstep)
            | cyclicResLoan hv hb hm hs => exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | virtualMutLoanSkip hv hi =>
                subst v
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi hstep (by
                  simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst v
                exact .fakeMutLoanSkip rfl (ihv hwf hi hstep (by
                  simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst v
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep (by
                  simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst v
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep (by
                  simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst v
                exact .shrLoanLeft rfl (ihv hwf.2 hi hstep (by
                  simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst v
                exact .botEnter rfl (ihv hwf.2.2.1 hi hstep (by
                  simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadMutBorrowEnter hv hi =>
                subst v
                exact .deadMutBorrowEnter rfl (ihv hwf.2.2.2.2.2.2.2.2.2 hi hstep (by
                  simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowEnter hv hi =>
                subst v
                exact .deadShrBorrowEnter rfl (ihv hwf.2.2.2.2.2.2 hi hstep (by
                  simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | var hv ht | tuple hv ht | mutBorrow hv ht | deadMutBorrow hv ht
            | cyclicMutBorrow hv ht | pinnedMutBorrow hv ht | shrBorrow hv ht | deadShrBorrow hv ht
            | fakeMutLoan hv ht | cyclicResBorrow hv ht | activatedResLoan hv ht
            | activatedResBorrow hv ht | shrLoan hv ht | box hv ht | botBot hv ht
            | adt hv ht | cons hv ht => cases ht
            | bot ht | mutBorrowDeadRight ht | shrBorrowDeadRight ht | mutLoanRight ht | shrLoanRight ht
            | resLoanDeadRight ht | resBorrowRight ht => cases ht
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | @symbolicSubtype Γbase _ src tgt s l l' hsource htarget hinner ihInner =>
            intro Γ hΓ h
            subst src; subst tgt
            have hl := hinner.mono hΓ
            have hstep := BC.SubtypeM.symbolicSubtype (Α := ∅) (m := .shared) (s := s) rfl rfl
                (by decide) (hl.shared_change_alpha ∅)
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicSubtype hv ht hi =>
                cases ht
                exact .symbolicSubtype hv rfl (.lit rfl rfl (BC.SubtypeM.trans hi.literal_view
                    (hl.shared_change_alpha ∅)))
            | lit hv ht | symbolicElim hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | mutLoan hv ha hm hs => exact .mutLoan hv ha hm (BC.SubtypeM.trans hs
                (hstep.shared_change_alpha ∅))
            | virtualMutLoan hv ha hm hs => exact .virtualMutLoan hv ha hm (BC.SubtypeM.trans hs
                (hstep.shared_change_alpha ∅))
            | cyclicMutLoan hv hm hs => exact .cyclicMutLoan hv hm (BC.SubtypeM.trans hs
                (hstep.shared_change_alpha ∅))
            | resLoan hv ha hb hp hc hm hs => exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs
                (hstep.shared_change_alpha ∅))
            | resBorrow hv ha hb hm hf hs => exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs
                (hstep.shared_change_alpha ∅))
            | cyclicResLoan hv hb hm hs => exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs
                (hstep.shared_change_alpha ∅))
            | virtualMutLoanSkip hv hi =>
                subst v
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi (hstep.shared_change_alpha ∅) (by
                  simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst v
                exact .fakeMutLoanSkip rfl (ihv hwf hi (hstep.shared_change_alpha ∅) (by
                  simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst v
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi (hstep.shared_change_alpha ∅) (by
                  simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst v
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi (hstep.shared_change_alpha ∅) (by
                  simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst v
                exact .shrLoanLeft rfl (ihv hwf.2 hi (hstep.shared_change_alpha ∅) (by
                  simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst v
                exact .botEnter rfl (ihv hwf.2.2.1 hi (hstep.shared_change_alpha ∅) (by
                  simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadMutBorrowEnter hv hi =>
                subst v
                exact .deadMutBorrowEnter rfl (ihv hwf.2.2.2.2.2.2.2.2.2 hi (hstep.shared_change_alpha ∅) (by
                  simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowEnter hv hi =>
                subst v
                exact .deadShrBorrowEnter rfl (ihv hwf.2.2.2.2.2.2 hi (hstep.shared_change_alpha ∅) (by
                  simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | var hv ht | tuple hv ht | mutBorrow hv ht | deadMutBorrow hv ht
            | cyclicMutBorrow hv ht | pinnedMutBorrow hv ht | shrBorrow hv ht | deadShrBorrow hv ht
            | fakeMutLoan hv ht | cyclicResBorrow hv ht | activatedResLoan hv ht
            | activatedResBorrow hv ht | shrLoan hv ht | box hv ht | botBot hv ht
            | adt hv ht | cons hv ht => cases ht
            | bot ht | mutBorrowDeadRight ht | shrBorrowDeadRight ht | mutLoanRight ht | shrLoanRight ht
            | resLoanDeadRight ht | resBorrowRight ht => cases ht
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | @ifThenElse Γbase _ src tgt τ₀ τ₁ τ'₀ τ'₁ s hsource htarget h₀ h₁ ih₀ ih₁ =>
            intro Γ hΓ h
            subst src; subst tgt
            have hb₀ := h₀.mono hΓ
            have hb₁ := h₁.mono hΓ
            have hstep := BC.SubtypeM.ifThenElse (Α := ∅) (m := .shared) (s := s) rfl rfl
                (hb₀.shared_change_alpha ∅) (hb₁.shared_change_alpha ∅)
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | ifThenElseTrue hv ht hi ha =>
                cases ht
                subst v
                exact .ifThenElseTrue rfl rfl
                  (ihv hwf.1 hi (hb₀.shared_change_alpha ∅)
                      (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (BC.SubtypeM.trans ha (hb₁.shared_change_alpha ∅))
            | ifThenElseFalse hv ht ha hi =>
                cases ht
                subst v
                exact .ifThenElseFalse rfl rfl (BC.SubtypeM.trans ha (hb₀.shared_change_alpha ∅))
                  (ihv hwf.1 hi (hb₁.shared_change_alpha ∅)
                      (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | lit hv ht | symbolicElim hv ht | symbolicSubtype hv ht => cases ht
            | mutLoan hv ha hm hs => exact .mutLoan hv ha hm (BC.SubtypeM.trans hs
                (hstep.shared_change_alpha ∅))
            | virtualMutLoan hv ha hm hs => exact .virtualMutLoan hv ha hm (BC.SubtypeM.trans hs
                (hstep.shared_change_alpha ∅))
            | cyclicMutLoan hv hm hs => exact .cyclicMutLoan hv hm (BC.SubtypeM.trans hs
                (hstep.shared_change_alpha ∅))
            | resLoan hv ha hb hp hc hm hs => exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs
                (hstep.shared_change_alpha ∅))
            | resBorrow hv ha hb hm hf hs => exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs
                (hstep.shared_change_alpha ∅))
            | cyclicResLoan hv hb hm hs => exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs
                (hstep.shared_change_alpha ∅))
            | virtualMutLoanSkip hv hi =>
                subst v
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi (hstep.shared_change_alpha ∅) (by
                  simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst v
                exact .fakeMutLoanSkip rfl (ihv hwf hi (hstep.shared_change_alpha ∅) (by
                  simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst v
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi (hstep.shared_change_alpha ∅) (by
                  simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst v
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi (hstep.shared_change_alpha ∅) (by
                  simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst v
                exact .shrLoanLeft rfl (ihv hwf.2 hi (hstep.shared_change_alpha ∅) (by
                  simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst v
                exact .botEnter rfl (ihv hwf.2.2.1 hi (hstep.shared_change_alpha ∅) (by
                  simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadMutBorrowEnter hv hi =>
                subst v
                exact .deadMutBorrowEnter rfl (ihv hwf.2.2.2.2.2.2.2.2.2 hi (hstep.shared_change_alpha ∅) (by
                  simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowEnter hv hi =>
                subst v
                exact .deadShrBorrowEnter rfl (ihv hwf.2.2.2.2.2.2 hi (hstep.shared_change_alpha ∅) (by
                  simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | var hv ht | tuple hv ht | mutBorrow hv ht | deadMutBorrow hv ht
            | cyclicMutBorrow hv ht | pinnedMutBorrow hv ht | shrBorrow hv ht | deadShrBorrow hv ht
            | fakeMutLoan hv ht | cyclicResBorrow hv ht | activatedResLoan hv ht
            | activatedResBorrow hv ht | shrLoan hv ht | box hv ht | botBot hv ht
            | adt hv ht | cons hv ht => cases ht
            | bot ht | mutBorrowDeadRight ht | shrBorrowDeadRight ht | mutLoanRight ht | shrLoanRight ht
            | resLoanDeadRight ht | resBorrowRight ht => cases ht
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | sharedBot hsource htarget hcompat =>
            intro Γ hΓ h
            subst hsource
            subst htarget
            exact .bot rfl
              ((SharedSubtypeVT.toCompat
                (Γ := Γ) (Γwf := Γwf) hD hwf h).compat hcompat)
        | mutBorrowDeadRight hs ht hd _ _ hcompat =>
            intro Γ hΓ h
            subst hs
            subst ht
            exact .mutBorrowDeadRight rfl (hΓ.lftDead hd)
              ((SharedSubtypeVT.toCompat
                (Γ := Γ) (Γwf := Γwf) hD hwf h).compat hcompat)
        | sharedMutBorrowDeadRight hs ht hd hcompat =>
            intro Γ hΓ h
            subst hs
            subst ht
            exact .mutBorrowDeadRight rfl (hΓ.lftDead hd)
              ((SharedSubtypeVT.toCompat
                (Γ := Γ) (Γwf := Γwf) hD hwf h).compat hcompat)
        | shrBorrowDeadRight hs ht hd _ hcompat =>
            intro Γ hΓ h
            subst hs
            subst ht
            exact .shrBorrowDeadRight rfl (hΓ.lftDead hd)
              ((SharedSubtypeVT.toCompat
                (Γ := Γ) (Γwf := Γwf) hD hwf h).compat hcompat)
        | sharedShrBorrowDeadRight hs ht hd hcompat =>
            intro Γ hΓ h
            subst hs
            subst ht
            exact .shrBorrowDeadRight rfl (hΓ.lftDead hd)
              ((SharedSubtypeVT.toCompat
                (Γ := Γ) (Γwf := Γwf) hD hwf h).compat hcompat)
        | sharedMutLoanRight hsource htarget hinner ihInner =>
            intro Γ hΓ h
            subst hsource
            subst htarget
            rename_i α τ'_inner
            have hctx := BC.Ctx.Le.kill_self Γ α
            exact .mutLoanRight rfl
              (ihInner (BC.Ctx.Le.kill hΓ _) (h.mono hctx))
        | shrLoanRight hsource htarget hinner ihInner =>
            intro Γ hΓ h
            subst hsource
            subst htarget
            exact .shrLoanRight rfl
              (ihInner hΓ h)
        | resLoanDeadRight hsource htarget hd hpc hcf =>
            intro Γ hΓ h
            subst hsource
            exact .resLoanDeadRight htarget (hΓ.lftDead hd) hpc hcf h
        | resBorrowRight hsource htarget =>
            intro Γ hΓ h
            subst hsource
            exact .resBorrowRight htarget h
        | sharedResLoan hsource htarget ha hb hp hc hf ihC ihF =>
            intro Γ hΓ h
            replace ha := hΓ.lftLe ha
            replace hb := hΓ.lftLe hb
            replace hc := hc.mono hΓ
            replace hf := hf.mono hΓ
            subst hsource
            subst htarget
            rename_i α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f
            have hstep := BC.SubtypeM.sharedResLoan (Α := ∅) rfl rfl rfl ha hb hp
              (hc.shared_change_alpha _) (hf.shared_change_alpha _)
            have hwt := (hstep.wellFormedL_iff hD (h.closed hD hwf)).mp (h.wellFormed hD hwf)
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | lit hv ht => simp at ht
            | var hv ht => cases ht
            | tuple hv ht => cases ht
            | mutBorrow hv ht => cases ht
            | cyclicMutBorrow hv ht => cases ht
            | pinnedMutBorrow hv ht => cases ht
            | deadMutBorrow hv ht => cases ht
            | shrBorrow hv ht => cases ht
            | deadShrBorrow hv ht => cases ht
            | fakeMutLoan hv ht => cases ht
            | cyclicResBorrow hv ht => cases ht
            | activatedResBorrow hv ht => cases ht
            | shrLoan hv ht => cases ht
            | box hv ht => cases ht
            | botBot hv ht => cases ht
            | adt hv ht => cases ht
            | cons hv ht => cases ht
            | bot ht => cases ht
            | mutBorrowDeadRight ht => cases ht
            | shrBorrowDeadRight ht => cases ht
            | mutLoanRight ht => cases ht
            | shrLoanRight ht => cases ht
            | resBorrowRight ht => cases ht
            | mutLoan hv hb₀ hm hs =>
                exact .mutLoan hv hb₀ hm (BC.SubtypeM.trans hs hstep)
            | virtualMutLoan hv hb₀ hm hs =>
                exact .virtualMutLoan hv hb₀ hm (BC.SubtypeM.trans hs hstep)
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (BC.SubtypeM.trans hs hstep)
            | resLoan hv ha₀ hb₀ hp₀ hc₀ hm hs =>
                exact .resLoan hv ha₀ hb₀ hp₀ hc₀ hm (BC.SubtypeM.trans hs hstep)
            | resBorrow hv ha₀ hb₀ hm hf₀ hs =>
                exact .resBorrow hv ha₀ hb₀ hm hf₀ (BC.SubtypeM.trans hs hstep)
            | cyclicResLoan hv hb₀ hm hs =>
                exact .cyclicResLoan hv hb₀ hm (BC.SubtypeM.trans hs hstep)
            | activatedResLoan hv ht hd hp₀ hc₀ hi =>
                injection ht
                subst_free
                exact .activatedResLoan rfl rfl (hd.leDead ha) (hp₀.trans hp)
                  (BC.SubtypeM.trans hc₀ (hc.shared_change_alpha ∅))
                  (ihv hwf.2.2.1 hi (.mutLoan rfl rfl hb (hf.shared_change_alpha ∅))
                    (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | resLoanDeadRight ht hd hpc hcf hi =>
                injection ht
                subst_free
                rw [BC.Ty.WellFormedL.resLoan_iff] at hwt
                refine .resLoanDeadRight rfl (hd.leDead ha) hwt.1
                  (hwt.1.symm.trans hwt.2.1) ?_
                rcases hi.loanView rfl with hl | hr
                · exact hl (.mutLoan rfl rfl hb (hf.shared_change_alpha ∅))
                · exact .mutLoanRight rfl (ihF (hΓ.trans (BC.Ctx.Le.kill_self Γ β'))
                    (hr.mono (BC.Ctx.Le.kill_le hb)))
            | virtualMutLoanSkip hv hi =>
                subst hv
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi hstep
                  (by simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst hv
                exact .fakeMutLoanSkip rfl (ihv hwf hi hstep
                  (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst hv
                exact .shrLoanLeft rfl (ihv hwf.2 hi hstep
                  (by simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst hv
                exact .botEnter rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadMutBorrowEnter hv hi =>
                subst hv
                exact .deadMutBorrowEnter rfl (ihv hwf.2.2.2.2.2.2.2.2.2 hi hstep
                  (by simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowEnter hv hi =>
                subst hv
                exact .deadShrBorrowEnter rfl (ihv hwf.2.2.2.2.2.2 hi hstep
                  (by simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | resBorrow hsource htarget ha hb hp hf ihP =>
            intro Γ hΓ h
            replace ha := hΓ.lftLe ha
            replace hb := hΓ.lftLe hb
            replace hp := hp.mono hΓ
            replace hf := hf.mono hΓ
            subst hsource
            subst htarget
            have hstep := BC.SubtypeM.resBorrow (m := .shared) (Α := ∅) rfl rfl ha hb
                (hp.shared_change_alpha _) hf
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | lit hv ht => simp at ht
            | var hv ht => cases ht
            | tuple hv ht => cases ht
            | mutBorrow hv ht => cases ht
            | cyclicMutBorrow hv ht => cases ht
            | pinnedMutBorrow hv ht => cases ht
            | deadMutBorrow hv ht => cases ht
            | shrBorrow hv ht => cases ht
            | deadShrBorrow hv ht => cases ht
            | fakeMutLoan hv ht => cases ht
            | cyclicResBorrow hv ht => cases ht
            | activatedResLoan hv ht => cases ht
            | shrLoan hv ht => cases ht
            | box hv ht => cases ht
            | botBot hv ht => cases ht
            | adt hv ht => cases ht
            | cons hv ht => cases ht
            | bot ht => cases ht
            | mutBorrowDeadRight ht => cases ht
            | shrBorrowDeadRight ht => cases ht
            | mutLoanRight ht => cases ht
            | shrLoanRight ht => cases ht
            | resLoanDeadRight ht => cases ht
            | mutLoan hv hb₀ hm hs =>
                exact .mutLoan hv hb₀ hm (BC.SubtypeM.trans hs hstep)
            | virtualMutLoan hv hb₀ hm hs =>
                exact .virtualMutLoan hv hb₀ hm (BC.SubtypeM.trans hs hstep)
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (BC.SubtypeM.trans hs hstep)
            | resLoan hv ha₀ hb₀ hp₀ hc₀ hm hs =>
                exact .resLoan hv ha₀ hb₀ hp₀ hc₀ hm (BC.SubtypeM.trans hs hstep)
            | resBorrow hv ha₀ hb₀ hm hf₀ hs =>
                exact .resBorrow hv ha₀ hb₀ hm hf₀ (BC.SubtypeM.trans hs hstep)
            | cyclicResLoan hv hb₀ hm hs =>
                exact .cyclicResLoan hv hb₀ hm (BC.SubtypeM.trans hs hstep)
            | activatedResBorrow hv ht hi =>
                injection ht
                subst_free
                exact .activatedResBorrow rfl rfl
                  (ihv hwf.2.1 hi (.mutBorrow rfl rfl hb hf (hp.shared_change_alpha _))
                    (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resBorrowRight ht hi =>
                injection ht
                subst_free
                exact .resBorrowRight rfl
                  (keyBorrow ihv hwf hb hf (hp.shared_change_alpha ∅) hi)
            | virtualMutLoanSkip hv hi =>
                subst hv
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi hstep
                  (by simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst hv
                exact .fakeMutLoanSkip rfl (ihv hwf hi hstep
                  (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst hv
                exact .shrLoanLeft rfl (ihv hwf.2 hi hstep
                  (by simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst hv
                exact .botEnter rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadMutBorrowEnter hv hi =>
                subst hv
                exact .deadMutBorrowEnter rfl (ihv hwf.2.2.2.2.2.2.2.2.2 hi hstep
                  (by simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowEnter hv hi =>
                subst hv
                exact .deadShrBorrowEnter rfl (ihv hwf.2.2.2.2.2.2 hi hstep
                  (by simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | @sharedResLoanActivate Γbase _ src tgt α β p c f hsource htarget hd hpc hcf =>
            intro Γ hΓ h
            replace hd := hΓ.lftDead hd
            subst hsource
            subst htarget
            have hstep := BC.SubtypeM.sharedResLoanActivate (Α := ∅) rfl (Δ := Δ.toBC) (β := β)
              rfl rfl hd hpc hcf
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | lit hv ht => simp at ht
            | var hv ht => cases ht
            | tuple hv ht => cases ht
            | mutBorrow hv ht => cases ht
            | cyclicMutBorrow hv ht => cases ht
            | pinnedMutBorrow hv ht => cases ht
            | deadMutBorrow hv ht => cases ht
            | shrBorrow hv ht => cases ht
            | deadShrBorrow hv ht => cases ht
            | fakeMutLoan hv ht => cases ht
            | cyclicResBorrow hv ht => cases ht
            | activatedResBorrow hv ht => cases ht
            | shrLoan hv ht => cases ht
            | box hv ht => cases ht
            | botBot hv ht => cases ht
            | adt hv ht => cases ht
            | cons hv ht => cases ht
            | bot ht => cases ht
            | mutBorrowDeadRight ht => cases ht
            | shrBorrowDeadRight ht => cases ht
            | mutLoanRight ht => cases ht
            | shrLoanRight ht => cases ht
            | resBorrowRight ht => cases ht
            | mutLoan hv hb hm hs =>
                exact .mutLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | virtualMutLoan hv hb hm hs =>
                exact .virtualMutLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (BC.SubtypeM.trans hs hstep)
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | activatedResLoan hv ht hd hp hc hi =>
                injection ht
                subst_free
                exact .activatedResLoanSkip rfl hi
            | resLoanDeadRight ht hd hpc hcf hi =>
                injection ht
                subst_free
                exact hi
            | virtualMutLoanSkip hv hi =>
                subst hv
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi hstep
                  (by simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst hv
                exact .fakeMutLoanSkip rfl (ihv hwf hi hstep
                  (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst hv
                exact .shrLoanLeft rfl (ihv hwf.2 hi hstep
                  (by simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst hv
                exact .botEnter rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadMutBorrowEnter hv hi =>
                subst hv
                exact .deadMutBorrowEnter rfl (ihv hwf.2.2.2.2.2.2.2.2.2 hi hstep
                  (by simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowEnter hv hi =>
                subst hv
                exact .deadShrBorrowEnter rfl (ihv hwf.2.2.2.2.2.2 hi hstep
                  (by simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | @resLoanActivate Γbase _ src tgt α β p c f hsource htarget hd hcf hforg =>
            intro Γ hΓ h
            replace hd := hΓ.lftDead hd
            subst hsource
            subst htarget
            have hstep := BC.SubtypeM.resLoanActivate (Α := ∅) (m := .shared) (Δ := Δ.toBC) (β := β)
              rfl rfl (by decide) hd hcf (hforg.mono hΓ)
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | lit hv ht => simp at ht
            | var hv ht => cases ht
            | tuple hv ht => cases ht
            | mutBorrow hv ht => cases ht
            | cyclicMutBorrow hv ht => cases ht
            | pinnedMutBorrow hv ht => cases ht
            | deadMutBorrow hv ht => cases ht
            | shrBorrow hv ht => cases ht
            | deadShrBorrow hv ht => cases ht
            | fakeMutLoan hv ht => cases ht
            | cyclicResBorrow hv ht => cases ht
            | activatedResBorrow hv ht => cases ht
            | shrLoan hv ht => cases ht
            | box hv ht => cases ht
            | botBot hv ht => cases ht
            | adt hv ht => cases ht
            | cons hv ht => cases ht
            | bot ht => cases ht
            | mutBorrowDeadRight ht => cases ht
            | shrBorrowDeadRight ht => cases ht
            | mutLoanRight ht => cases ht
            | shrLoanRight ht => cases ht
            | resBorrowRight ht => cases ht
            | mutLoan hv hb hm hs =>
                exact .mutLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | virtualMutLoan hv hb hm hs =>
                exact .virtualMutLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (BC.SubtypeM.trans hs hstep)
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | activatedResLoan hv ht hd hp hc hi =>
                injection ht
                subst_free
                exact .activatedResLoanSkip rfl hi
            | resLoanDeadRight ht hd hpc hcf hi =>
                injection ht
                subst_free
                exact hi
            | virtualMutLoanSkip hv hi =>
                subst hv
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi hstep
                  (by simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst hv
                exact .fakeMutLoanSkip rfl (ihv hwf hi hstep
                  (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst hv
                exact .shrLoanLeft rfl (ihv hwf.2 hi hstep
                  (by simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst hv
                exact .botEnter rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadMutBorrowEnter hv hi =>
                subst hv
                exact .deadMutBorrowEnter rfl (ihv hwf.2.2.2.2.2.2.2.2.2 hi hstep
                  (by simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowEnter hv hi =>
                subst hv
                exact .deadShrBorrowEnter rfl (ihv hwf.2.2.2.2.2.2 hi hstep
                  (by simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | @resBorrowActivate Γbase _ src tgt α β p f hsource htarget hd =>
            intro Γ hΓ h
            replace hd := hΓ.lftDead hd
            subst hsource
            subst htarget
            have hstep := BC.SubtypeM.resBorrowActivate (Α := ∅) (m := .shared) (D := D) (Δ :=
                Δ.toBC)
              (β := β) (τ_p := p) (τ_f := f) rfl rfl (by decide) hd
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | lit hv ht => simp at ht
            | var hv ht => cases ht
            | tuple hv ht => cases ht
            | mutBorrow hv ht => cases ht
            | cyclicMutBorrow hv ht => cases ht
            | pinnedMutBorrow hv ht => cases ht
            | deadMutBorrow hv ht => cases ht
            | shrBorrow hv ht => cases ht
            | deadShrBorrow hv ht => cases ht
            | fakeMutLoan hv ht => cases ht
            | cyclicResBorrow hv ht => cases ht
            | activatedResLoan hv ht => cases ht
            | shrLoan hv ht => cases ht
            | box hv ht => cases ht
            | botBot hv ht => cases ht
            | adt hv ht => cases ht
            | cons hv ht => cases ht
            | bot ht => cases ht
            | mutBorrowDeadRight ht => cases ht
            | shrBorrowDeadRight ht => cases ht
            | mutLoanRight ht => cases ht
            | shrLoanRight ht => cases ht
            | resLoanDeadRight ht => cases ht
            | mutLoan hv hb hm hs =>
                exact .mutLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | virtualMutLoan hv hb hm hs =>
                exact .virtualMutLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (BC.SubtypeM.trans hs hstep)
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | activatedResBorrow hv ht hi =>
                injection ht
                subst_free
                exact .activatedResBorrowSkip rfl hi
            | resBorrowRight ht hi =>
                injection ht
                subst_free
                exact hi
            | virtualMutLoanSkip hv hi =>
                subst hv
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi hstep
                  (by simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst hv
                exact .fakeMutLoanSkip rfl (ihv hwf hi hstep
                  (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst hv
                exact .shrLoanLeft rfl (ihv hwf.2 hi hstep
                  (by simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst hv
                exact .botEnter rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadMutBorrowEnter hv hi =>
                subst hv
                exact .deadMutBorrowEnter rfl (ihv hwf.2.2.2.2.2.2.2.2.2 hi hstep
                  (by simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowEnter hv hi =>
                subst hv
                exact .deadShrBorrowEnter rfl (ihv hwf.2.2.2.2.2.2 hi hstep
                  (by simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | mutBorrow hsource htarget hα hpromise hcurrent ihCurrent =>
            intro Γ hΓ h
            replace hα := hΓ.lftLe hα
            replace hpromise := hpromise.mono hΓ
            replace hcurrent := hcurrent.mono hΓ
            subst hsource
            subst htarget
            rename_i α β τ_p τ'_p τ_c τ'_c
            have hstep := BC.SubtypeM.mutBorrow (m := .shared) (Α := ∅) rfl rfl hα hpromise
              (hcurrent.shared_change_alpha _)
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | cyclicResBorrow hv ht hb hm hf hc =>
                injection ht
                subst_free
                exact .cyclicResBorrow rfl rfl (BC.LftLe.trans hα hb) hm
                  (BC.SubtypeM.trans hpromise hf) (BC.SubtypeM.trans hc (hcurrent.shared_change_alpha ∅))
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl
                  (ihv hwf.2.2.1 hi hstep (by
                    simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl
                  (ihv hwf.2.1 hi hstep (by
                    simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise₀ hinner =>
                injection hτ
                subst_free
                exact .mutBorrow rfl rfl (BC.LftLe.trans hα hα₀)
                  (BC.SubtypeM.trans hpromise hpromise₀)
                  (ihv hwf.2.2.2.1 hinner (hcurrent.shared_change_alpha ∅) (by
                    simp only [Value.mutBorrow.sizeOf_spec]
                    omega))
            | deadMutBorrow hv hτ hα₀ hpromise₀ hinner =>
                injection hτ
                subst_free
                exact .deadMutBorrow rfl rfl (BC.LftLe.trans hα hα₀)
                  (BC.SubtypeM.trans hpromise hpromise₀)
                  (BC.SubtypeM.trans hinner (hcurrent.shared_change_alpha ∅))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner
                    (.mutBorrow rfl rfl hα hpromise (hcurrent.shared_change_alpha _)) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ τ_source v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner
                    (.mutBorrow rfl rfl hα hpromise (hcurrent.shared_change_alpha _)) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner
                    (.mutBorrow rfl rfl hα hpromise (hcurrent.shared_change_alpha _)) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner
                    (.mutBorrow rfl rfl hα hpromise (hcurrent.shared_change_alpha _)) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadMutBorrowEnter hv hinner =>
                subst_vars
                exact .deadMutBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2.2.2.2 hinner
                    (.mutBorrow rfl rfl hα hpromise (hcurrent.shared_change_alpha _)) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowEnter hv hinner =>
                subst_vars
                exact .deadShrBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2 hinner
                    (.mutBorrow rfl rfl hα hpromise (hcurrent.shared_change_alpha _)) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner
                    (.mutBorrow rfl rfl hα hpromise (hcurrent.shared_change_alpha _)))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner
                    (.mutBorrow rfl rfl hα hpromise (hcurrent.shared_change_alpha _)))
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat =>
                injection hτ
                subst_free
                exact .mutBorrowDeadRight rfl (BC.LftDead.leDead hdead hα)
                  (hcompat.compat (hstep.toCompatRec hD (CompatType.wellFormedL_target hD hwf hcompat)
                    ((BC.Compat.closed_iff hD hcompat).mp hwf.toBC_closed)))
            | shrBorrowDeadRight hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SubtypeM.trans
                    hinner
                    (.mutBorrow rfl rfl hα hpromise (hcurrent.shared_change_alpha _)))
            | cyclicMutBorrow hv hτ hαC hpromiseC hinnerC =>
                injection hτ
                subst_free
                exact .cyclicMutBorrow rfl rfl
                  (BC.LftLe.trans hα hαC)
                  (BC.SubtypeM.trans hpromise hpromiseC)
                  (BC.SubtypeM.trans hinnerC (hcurrent.shared_change_alpha ∅))
            | pinnedMutBorrow hv hτ hα₀ hpromise₀ hinner =>
                injection hτ
                subst_free
                exact .pinnedMutBorrow rfl rfl (BC.LftLe.trans hα hα₀)
                  (BC.SubtypeM.trans hpromise hpromise₀)
                  (ihv hwf.2.2.2.1 hinner (hcurrent.shared_change_alpha ∅) (by
                    simp only [Value.pinnedMutBorrow.sizeOf_spec]
                    omega))
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | shrBorrow hsource htarget hα hcurrent ihCurrent =>
            intro Γ hΓ h
            replace hα := hΓ.lftLe hα
            replace hcurrent := hcurrent.mono hΓ
            subst hsource
            subst htarget
            rename_i α β τ_inner τ'_inner
            have hstep := BC.SubtypeM.shrBorrow (Α := ∅) (m := .shared) rfl rfl hα hcurrent
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl
                  (ihv hwf.2.2.1 hi hstep (by
                    simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl
                  (ihv hwf.2.1 hi hstep (by
                    simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | shrBorrow hv hτ hα₀ hinner =>
                injection hτ
                subst_free
                exact .shrBorrow rfl rfl (BC.LftLe.trans hα hα₀)
                  (BC.SubtypeM.trans hinner hcurrent)
            | deadShrBorrow hv hτ hα₀ hinner =>
                injection hτ
                subst_free
                exact .deadShrBorrow rfl rfl (BC.LftLe.trans hα hα₀)
                  (BC.SubtypeM.trans hinner hcurrent)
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
            | deadMutBorrowEnter hv hinner =>
                subst_vars
                exact .deadMutBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2.2.2.2 hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowEnter hv hinner =>
                subst_vars
                exact .deadShrBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2 hinner
                    (.shrBorrow rfl rfl hα hcurrent) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner
                    (.shrBorrow rfl rfl hα hcurrent))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner
                    (.shrBorrow rfl rfl hα hcurrent))
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutBorrowDeadRight hτ hcompat => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat =>
                injection hτ
                subst_free
                exact .shrBorrowDeadRight rfl (BC.LftDead.leDead hdead hα)
                  (hcompat.compat
                    ((BC.SubtypeM.shrBorrow (m := .shared) (Α := ∅) rfl rfl hα hcurrent).toCompatRec hD
                      (CompatType.wellFormedL_target hD hwf hcompat)
                      ((BC.Compat.closed_iff hD hcompat).mp hwf.toBC_closed)))
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SubtypeM.trans
                    hinner
                    (.shrBorrow rfl rfl hα hcurrent))
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | pinnedMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | @mutLoan Γbase _ src tgt α β τ_inner τ'_inner hsource htarget hα hcurrent ihCurrent =>
            intro Γ hΓ h
            replace hα := hΓ.lftLe hα
            replace hcurrent := hcurrent.mono hΓ
            subst hsource
            subst htarget
            have hstep := BC.SubtypeM.mutLoan (Α := ∅) (m := .shared) rfl rfl hα
                (hcurrent.shared_change_alpha ∅)
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs (hstep.shared_change_alpha ∅))
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs (hstep.shared_change_alpha ∅))
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs (hstep.shared_change_alpha ∅))
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl
                  (ihv hwf.2.2.1 hi (hstep.shared_change_alpha ∅) (by
                    simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl
                  (ihv hwf.2.1 hi (hstep.shared_change_alpha ∅) (by
                    simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner
                    (.mutLoan rfl rfl hα (hcurrent.shared_change_alpha ∅)))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner
                    (.mutLoan rfl rfl hα (hcurrent.shared_change_alpha ∅)))
            | fakeMutLoan hv hτ hα₀ hinner =>
                injection hτ
                subst_free
                rename_i α₁ β₀ v_inner τ_source
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoan rfl rfl (BC.LftLe.trans hα₀ hα)
                  (ihv hwf hinner (hcurrent.shared_change_alpha ∅) (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | mutLoanRight hτ hinner =>
                injection hτ
                subst_free
                rename_i α₀ τ_source
                have hctx : BC.Ctx.Le (Γ.killOpt α₀) (Γ.killOpt β) :=
                  BC.Ctx.Le.kill_le hα
                exact .mutLoanRight rfl
                  (ihCurrent (BC.Ctx.Le.trans hΓ (BC.Ctx.Le.kill_self Γ β))
                    (hinner.mono hctx))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner
                    (.mutLoan rfl rfl hα (hcurrent.shared_change_alpha ∅)) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner
                    (.mutLoan rfl rfl hα (hcurrent.shared_change_alpha ∅)) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner
                    (.mutLoan rfl rfl hα (hcurrent.shared_change_alpha ∅)) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner
                    (.mutLoan rfl rfl hα (hcurrent.shared_change_alpha ∅)) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadMutBorrowEnter hv hinner =>
                subst_vars
                exact .deadMutBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2.2.2.2 hinner
                    (.mutLoan rfl rfl hα (hcurrent.shared_change_alpha ∅)) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowEnter hv hinner =>
                subst_vars
                exact .deadShrBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2 hinner
                    (.mutLoan rfl rfl hα (hcurrent.shared_change_alpha ∅)) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutBorrowDeadRight hτ hcompat => simp at hτ
            | shrBorrowDeadRight hτ hcompat => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SubtypeM.trans
                    hinner
                    (.mutLoan rfl rfl hα (hcurrent.shared_change_alpha ∅)))
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | pinnedMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | shrLoan hsource htarget _ hcurrent ihCurrent =>
            intro Γ hΓ h
            replace hcurrent := hcurrent.mono hΓ
            subst hsource
            subst htarget
            rename_i α β τ_inner τ'_inner _
            have hstep := BC.SubtypeM.shrLoan_shared (Α := ∅) (α := α) (β := β)
                (hcurrent.shared_change_alpha ∅)
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | shrLoan hv hτ hinner =>
                injection hτ
                subst_free
                rename_i ℓ α₁ β₀ v_inner τ_source
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoan rfl rfl
                  (ihv hwf hinner (hcurrent.shared_change_alpha ∅) (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | shrLoanRight hτ hinner =>
                injection hτ
                subst_free
                exact .shrLoanRight rfl
                  (ihCurrent hΓ hinner)
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner
                    (BC.SubtypeM.shrLoan_shared (hcurrent.shared_change_alpha ∅)) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner
                    (BC.SubtypeM.shrLoan_shared (hcurrent.shared_change_alpha ∅)) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner
                    (BC.SubtypeM.shrLoan_shared (hcurrent.shared_change_alpha ∅)) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner
                    (BC.SubtypeM.shrLoan_shared (hcurrent.shared_change_alpha ∅)) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadMutBorrowEnter hv hinner =>
                subst_vars
                exact .deadMutBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2.2.2.2 hinner
                    (BC.SubtypeM.shrLoan_shared (hcurrent.shared_change_alpha ∅)) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowEnter hv hinner =>
                subst_vars
                exact .deadShrBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2 hinner
                    (BC.SubtypeM.shrLoan_shared (hcurrent.shared_change_alpha ∅)) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner
                    (BC.SubtypeM.shrLoan_shared (hcurrent.shared_change_alpha ∅)))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner
                    (BC.SubtypeM.shrLoan_shared (hcurrent.shared_change_alpha ∅)))
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutBorrowDeadRight hτ hcompat => simp at hτ
            | shrBorrowDeadRight hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SubtypeM.trans
                    hinner
                    (BC.SubtypeM.shrLoan_shared (hcurrent.shared_change_alpha ∅)))
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | pinnedMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | box hsource htarget hcurrent ihCurrent =>
            intro Γ hΓ h
            replace hcurrent := hcurrent.mono hΓ
            subst hsource
            subst htarget
            rename_i τ_inner τ'_inner
            have hstep := BC.SubtypeM.box (Α := ∅) (m := .shared) rfl rfl
                (hcurrent.shared_change_alpha ∅)
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs (hstep.shared_change_alpha ∅))
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs (hstep.shared_change_alpha ∅))
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs (hstep.shared_change_alpha ∅))
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi (hstep.shared_change_alpha ∅)
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi (hstep.shared_change_alpha ∅)
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | box hv hτ hinner =>
                injection hτ
                subst_free
                rename_i v_inner τ_source
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .box rfl rfl
                  (ihv hwf hinner (hcurrent.shared_change_alpha ∅) (by
                    simp only [Value.box.sizeOf_spec]
                    omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner
                    (.box rfl rfl (hcurrent.shared_change_alpha ∅)) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (.box rfl rfl (hcurrent.shared_change_alpha ∅)) (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (.box rfl rfl (hcurrent.shared_change_alpha ∅)) (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (.box rfl rfl (hcurrent.shared_change_alpha ∅)) (by
                    simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | deadMutBorrowEnter hv hinner =>
                subst_vars
                exact .deadMutBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2.2.2.2 hinner (.box rfl rfl (hcurrent.shared_change_alpha ∅)) (by
                    simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | deadShrBorrowEnter hv hinner =>
                subst_vars
                exact .deadShrBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2 hinner (.box rfl rfl (hcurrent.shared_change_alpha ∅)) (by
                    simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner (.box rfl rfl (hcurrent.shared_change_alpha ∅)))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner (.box rfl rfl (hcurrent.shared_change_alpha ∅)))
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutBorrowDeadRight hτ hcompat => simp at hτ
            | shrBorrowDeadRight hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SubtypeM.trans
                    hinner (.box rfl rfl (hcurrent.shared_change_alpha ∅)))
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | pinnedMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | @tuple Γbase _ src tgt τs τs' hsource htarget hlen hcomponents ihComponents =>
            intro Γ hΓ h
            replace hcomponents := fun i hi => (hcomponents i hi).mono hΓ
            subst hsource
            subst htarget
            have htuple : BC.SharedSubtype D Δ.toBC Γ (.tuple τs) (.tuple τs') :=
              .tuple rfl rfl hlen (fun i hi => (hcomponents i hi).shared_change_alpha ∅)
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs htuple)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs htuple)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs htuple)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs htuple)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi htuple
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi htuple
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | tuple hv hτ hlen₀ hcomponents₀ =>
                injection hτ
                subst_free
                rename_i vs τs₀
                exact .tuple rfl rfl (by omega) (fun i hi => by
                  have hi₀ : i < τs₀.length := by omega
                  exact ihv (Values.WellFormed.get hwf i hi)
                    (hcomponents₀ i hi) ((hcomponents i hi₀).shared_change_alpha ∅)
                    (Value.getElem_size_lt vs i hi))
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
            | deadMutBorrowEnter hv hinner =>
                subst_vars
                exact .deadMutBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2.2.2.2 hinner htuple (by
                    simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | deadShrBorrowEnter hv hinner =>
                subst_vars
                exact .deadShrBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2 hinner htuple (by
                    simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | lit hv hτ => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner htuple)
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner htuple)
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutBorrowDeadRight hτ hcompat => simp at hτ
            | shrBorrowDeadRight hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SubtypeM.trans
                    hinner htuple)
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | pinnedMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | @mutLoanDeadLeft Γbase _ src tgt α_lft τ_source τ_target hsource htarget hdead hcurrent ihCurrent =>
            intro Γ hΓ h
            replace hdead := hΓ.lftDead hdead
            replace hcurrent := hcurrent.mono hΓ
            subst hsource
            subst htarget
            have houter := BC.SubtypeM.mutLoanDeadLeftOld (Α := ∅) (m := .shared) rfl rfl (by decide)
                hdead (hcurrent.shared_change_alpha ∅)
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs houter)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs (houter.shared_change_alpha ∅))
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs (houter.shared_change_alpha ∅))
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs (houter.shared_change_alpha ∅))
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi (houter.shared_change_alpha ∅)
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi (houter.shared_change_alpha ∅)
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner (houter.shared_change_alpha ∅))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner (houter.shared_change_alpha ∅))
            | fakeMutLoan hv hτ hα₀ hinner =>
                injection hτ
                subst_free
                rename_i α₀ v_inner τ_source
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (hcurrent.shared_change_alpha ∅) (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | mutLoanRight hτ hinner =>
                injection hτ
                subst_free
                rename_i α₀ τ_source
                cases α₀ with
                | none =>
                    exact ihCurrent hΓ hinner
                | some α₀ =>
                    have hkill := BC.Ctx.Le.kill_self Γ (some α₀)
                    have hback := BC.Ctx.Le.kill_dead_reverse hdead
                    exact (ihCurrent (hΓ.trans hkill) hinner).mono hback
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.virtualMutLoan.sizeOf_spec]
                    omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | deadMutBorrowEnter hv hinner =>
                subst_vars
                exact .deadMutBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2.2.2.2 hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | deadShrBorrowEnter hv hinner =>
                subst_vars
                exact .deadShrBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2 hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | shrLoan hv hτ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutBorrowDeadRight hτ hcompat => simp at hτ
            | shrBorrowDeadRight hτ hcompat => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SubtypeM.trans
                    hinner (houter.shared_change_alpha ∅))
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | pinnedMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | @sharedShrLoanLeft Γbase _ src tgt α_lft τ_source τ_target hsource htarget hcurrent ihCurrent =>
            intro Γ hΓ h
            replace hcurrent := hcurrent.mono hΓ
            subst hsource
            subst htarget
            have houter := BC.SubtypeM.sharedShrLoanLeftOld (Α := ∅) rfl (α := α_lft) rfl rfl
                (hcurrent.shared_change_alpha ∅)
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs houter)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs (houter.shared_change_alpha ∅))
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs (houter.shared_change_alpha ∅))
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs (houter.shared_change_alpha ∅))
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi (houter.shared_change_alpha ∅)
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi (houter.shared_change_alpha ∅)
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner
                    (houter.shared_change_alpha ∅))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner
                    (houter.shared_change_alpha ∅))
            | shrLoan hv hτ hinner =>
                injection hτ
                subst_free
                rename_i ℓ α₀ v_inner τ_source
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (hcurrent.shared_change_alpha ∅) (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | shrLoanRight hτ hinner =>
                injection hτ
                subst_free
                exact ihCurrent hΓ hinner
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.virtualMutLoan.sizeOf_spec]
                    omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | deadMutBorrowEnter hv hinner =>
                subst_vars
                exact .deadMutBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2.2.2.2 hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | deadShrBorrowEnter hv hinner =>
                subst_vars
                exact .deadShrBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2 hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutBorrowDeadRight hτ hcompat => simp at hτ
            | shrBorrowDeadRight hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SubtypeM.trans
                    hinner
                    (houter.shared_change_alpha ∅))
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | pinnedMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | @shrLoanSubsumed Γbase _ src tgt α_lft _ τ_source τ_target hsource htarget _ _ hcurrent
            ihCurrent =>
            intro Γ hΓ h
            replace hcurrent := hcurrent.mono hΓ
            subst hsource
            subst htarget
            have houter := BC.SubtypeM.sharedShrLoanLeftOld (Α := ∅) rfl (α := α_lft) rfl rfl
                (hcurrent.shared_change_alpha ∅)
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs houter)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs (houter.shared_change_alpha ∅))
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs (houter.shared_change_alpha ∅))
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs (houter.shared_change_alpha ∅))
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi (houter.shared_change_alpha ∅)
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi (houter.shared_change_alpha ∅)
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner
                    (houter.shared_change_alpha ∅))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner
                    (houter.shared_change_alpha ∅))
            | shrLoan hv hτ hinner =>
                injection hτ
                subst_free
                rename_i ℓ α₀ v_inner τ_source
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (hcurrent.shared_change_alpha ∅) (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | shrLoanRight hτ hinner =>
                injection hτ
                subst_free
                exact ihCurrent hΓ hinner
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.virtualMutLoan.sizeOf_spec]
                    omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | deadMutBorrowEnter hv hinner =>
                subst_vars
                exact .deadMutBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2.2.2.2 hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | deadShrBorrowEnter hv hinner =>
                subst_vars
                exact .deadShrBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2 hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutBorrowDeadRight hτ hcompat => simp at hτ
            | shrBorrowDeadRight hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SubtypeM.trans
                    hinner
                    (houter.shared_change_alpha ∅))
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | pinnedMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | @shrLoanDeadLeft Γbase _ src tgt α_lft τ_source τ_target hsource htarget _ hcurrent
            ihCurrent =>
            intro Γ hΓ h
            replace hcurrent := hcurrent.mono hΓ
            subst hsource
            subst htarget
            have houter := BC.SubtypeM.sharedShrLoanLeftOld (Α := ∅) rfl (α := α_lft) rfl rfl
                (hcurrent.shared_change_alpha ∅)
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs houter)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs (houter.shared_change_alpha ∅))
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs (houter.shared_change_alpha ∅))
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs (houter.shared_change_alpha ∅))
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi (houter.shared_change_alpha ∅)
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi (houter.shared_change_alpha ∅)
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner
                    (houter.shared_change_alpha ∅))
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (BC.SubtypeM.trans
                    hinner
                    (houter.shared_change_alpha ∅))
            | shrLoan hv hτ hinner =>
                injection hτ
                subst_free
                rename_i ℓ α₀ v_inner τ_source
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (hcurrent.shared_change_alpha ∅) (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | shrLoanRight hτ hinner =>
                injection hτ
                subst_free
                exact ihCurrent hΓ hinner
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.virtualMutLoan.sizeOf_spec]
                    omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i α₀ v_inner
                change v_inner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | deadMutBorrowEnter hv hinner =>
                subst_vars
                exact .deadMutBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2.2.2.2 hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | deadShrBorrowEnter hv hinner =>
                subst_vars
                exact .deadShrBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2 hinner (houter.shared_change_alpha ∅) (by
                    simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                    omega))
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | fakeMutLoan hv hτ hα₀ hinner => simp at hτ
            | box hv hτ hinner => simp at hτ
            | botBot hv hτ hcompat => simp at hτ
            | bot hτ hcompat => simp at hτ
            | mutBorrowDeadRight hτ hcompat => simp at hτ
            | shrBorrowDeadRight hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SubtypeM.trans
                    hinner
                    (houter.shared_change_alpha ∅))
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | pinnedMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
        | adt hsource htarget hdB hlenα hlft hlenτ hargs ihArgs =>
            intro Γ hΓ h
            replace hlft := fun i hi => (hlft i hi).mono hΓ
            replace hargs := fun i hi => (hargs i hi).mono hΓ
            subst hsource
            subst htarget
            have hstep := BC.SubtypeM.adtOld (Α := ∅) (m := .shared) rfl rfl hdB hlenα hlft hlenτ
                hargs
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl
                  (ihv hwf.2.2.1 hi hstep (by
                    simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl
                  (ihv hwf.2.1 hi hstep (by
                    simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | adt hv hτ hdV hlenαV hlenτV hcompat hm hη hfieldTypes hlen hfields =>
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
                subst_free
                obtain ⟨hlen, hfields⟩ := SharedSubtypeVT.adt_fieldsOld rfl hlen hfields
                have hwfCur := SharedSubtypeVT.wellFormed hD hwf
                  (.adtOld rfl rfl hdV hlenαV hlenτV hcompat hm hη rfl hlen hfields)
                have hcCur := SharedSubtypeVT.closed hD hwf
                  (.adtOld rfl rfl hdV hlenαV hlenτV hcompat hm hη rfl hlen hfields)
                obtain rfl := hdB.unique hdV
                have hstep := BC.SubtypeM.adtOld (Α := ∅) (m := .shared) rfl rfl hdB hlenα hlft hlenτ
                    hargs
                have hwfTgt := (hstep.wellFormedL_iff hD hcCur).mp hwfCur
                have hwfCurW := SharedSubtypeVT.wellFormedWF hD hwf
                  (.adtOld rfl rfl hdV hlenαV hlenτV hcompat hm hη rfl hlen hfields)
                have hwfsV := (BC.Ty.WellFormed.adt_iff.mp hwfCurW).2.1
                have hwfsB := (BC.Ty.WellFormed.adt_iff.mp (hstep.wf_fwd hD hwfCurW)).2.1
                obtain ⟨⟨_, hdCur, _, hlenTVcur⟩, hargsCur⟩ :=
                  BC.Ty.WellFormedL.adt_iff.mp hwfCur
                obtain rfl := hdB.unique hdCur
                obtain ⟨⟨_, hdTgt, hlenLftTgt, hlenTVtgt⟩, hargsTgt⟩ :=
                  BC.Ty.WellFormedL.adt_iff.mp hwfTgt
                obtain rfl := hdB.unique hdTgt
                have hcCur := SharedSubtypeVT.closed hD hwf
                  (.adtOld rfl rfl hdV hlenαV hlenτV hcompat hm hη rfl hlen hfields)
                have hcTgt := (hstep.closed_iff hD).mp hcCur
                simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Tys.LC_iff,
                  List.forall_mem_map, BC.LftVar.LC_ofOpt, implies_true, true_and]
                  at hcCur hcTgt
                have hok : BC.SubstWfOk D _ Δ.toBC _ _ :=
                  ⟨hD, hlenTVcur, hlenTVtgt, hargsCur, hargsTgt, by
                    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
                    simp only [List.getElem_map]
                    exact adtArgs_toShape hlenτ hargs j (by simpa using hj), hcCur, hcTgt⟩
                refine .adtOld rfl rfl hdB (by simpa using hlenLftTgt.symm) (hlenτV.trans hlenτ)
                  (fun j hj => (hcompat j hj).trans
                    (BC.Compat.ofShapeRec (hargsCur _ (List.getElem_mem (by omega)))
                      (hargsTgt _ (List.getElem_mem (by omega)))
                      (hcCur _ (List.getElem_mem (by omega)))
                      (hcTgt _ (List.getElem_mem (by omega)))
                      (adtArgs_toShape hlenτ hargs j (by omega))))
                  hm hη rfl (by
                    simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen ⊢
                    omega) (fun k hk hk' => ?_)
                have hkS := hlen ▸ hk
                refine ihv (Values.WellFormed.get hwf.adt_values k hk)
                  (hfields k hk hkS)
                  (BC.TypeDecl.fieldTypes_sharedSubtype (hD.consistent hdB)
                    (hD.wfVarianceCond hdB) (hD.wellFormedCtors hdB) (hD.wfCall hdB) hok
                    hlenα hlft hlenτ hargs hwfsV hwfsB k hkS) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.adt.sizeOf_spec]
                omega
            | variantsAdt hv hτ hdV hlenαV hlenτV hcompat hm hex hfieldTypes hlen hfields =>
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
                subst_free
                obtain ⟨hlen, hfields⟩ := SharedSubtypeVT.adt_fieldsOld rfl hlen hfields
                have hwfCur := SharedSubtypeVT.wellFormed hD hwf
                  (.variantsAdtOld rfl rfl hdV hlenαV hlenτV hcompat hm hex rfl hlen hfields)
                have hcCur := SharedSubtypeVT.closed hD hwf
                  (.variantsAdtOld rfl rfl hdV hlenαV hlenτV hcompat hm hex rfl hlen hfields)
                obtain rfl := hdB.unique hdV
                have hstep := BC.SubtypeM.adtOld (Α := ∅) (m := .shared)
                    rfl rfl hdB hlenα hlft hlenτ
                    hargs
                have hwfTgt := (hstep.wellFormedL_iff hD hcCur).mp hwfCur
                have hwfCurW := SharedSubtypeVT.wellFormedWF hD hwf
                  (.variantsAdtOld rfl rfl hdV hlenαV hlenτV hcompat hm hex rfl hlen hfields)
                have hwfsV := (BC.Ty.WellFormed.adt_iff.mp hwfCurW).2.1
                have hwfsB := (BC.Ty.WellFormed.adt_iff.mp (hstep.wf_fwd hD hwfCurW)).2.1
                obtain ⟨⟨_, hdCur, _, hlenTVcur⟩, hargsCur⟩ :=
                  BC.Ty.WellFormedL.adt_iff.mp hwfCur
                obtain rfl := hdB.unique hdCur
                obtain ⟨⟨_, hdTgt, hlenLftTgt, hlenTVtgt⟩, hargsTgt⟩ :=
                  BC.Ty.WellFormedL.adt_iff.mp hwfTgt
                obtain rfl := hdB.unique hdTgt
                have hcCur := SharedSubtypeVT.closed hD hwf
                  (.variantsAdtOld rfl rfl hdV hlenαV hlenτV hcompat hm hex rfl hlen hfields)
                have hcTgt := (hstep.closed_iff hD).mp hcCur
                simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Tys.LC_iff,
                  List.forall_mem_map, BC.LftVar.LC_ofOpt, implies_true, true_and]
                  at hcCur hcTgt
                have hok : BC.SubstWfOk D _ Δ.toBC _ _ :=
                  ⟨hD, hlenTVcur, hlenTVtgt, hargsCur, hargsTgt, by
                    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
                    simp only [List.getElem_map]
                    exact adtArgs_toShape hlenτ hargs j (by simpa using hj), hcCur, hcTgt⟩
                refine .variantsAdtOld rfl rfl hdB (by simpa using hlenLftTgt.symm)
                    (hlenτV.trans hlenτ)
                  (fun j hj => (hcompat j hj).trans
                    (BC.Compat.ofShapeRec (hargsCur _ (List.getElem_mem (by omega)))
                      (hargsTgt _ (List.getElem_mem (by omega)))
                      (hcCur _ (List.getElem_mem (by omega)))
                      (hcTgt _ (List.getElem_mem (by omega)))
                      (adtArgs_toShape hlenτ hargs j (by omega))))
                  hm hex rfl (by
                    simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen ⊢
                    omega) (fun k hk hk' => ?_)
                have hkS := hlen ▸ hk
                refine ihv (Values.WellFormed.get hwf.2.2 k hk)
                  (hfields k hk hkS)
                  (BC.TypeDecl.fieldTypes_sharedSubtype (hD.consistent hdB)
                    (hD.wfVarianceCond hdB) (hD.wellFormedCtors hdB) (hD.wfCall hdB) hok
                    hlenα hlft hlenτ hargs hwfsV hwfsB k hkS) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.variants.sizeOf_spec]
                omega
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (.adtOld rfl rfl hdB hlenα hlft hlenτ hargs) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (.adtOld rfl rfl hdB hlenα hlft hlenτ hargs) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (.adtOld rfl rfl hdB hlenα hlft hlenτ hargs) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (.adtOld rfl rfl hdB hlenα hlft hlenτ hargs) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadMutBorrowEnter hv hinner =>
                subst_vars
                exact .deadMutBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2.2.2.2 hinner (.adtOld rfl rfl hdB hlenα hlft hlenτ hargs) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowEnter hv hinner =>
                subst_vars
                exact .deadShrBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2 hinner (.adtOld rfl rfl hdB hlenα hlft hlenτ hargs) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem
                  (BC.SubtypeM.trans
                    hinner (.adtOld rfl rfl hdB hlenα hlft hlenτ hargs))
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (BC.SubtypeM.trans
                    hinner (.adtOld rfl rfl hdB hlenα hlft hlenτ hargs))
            | var hv hτ hcontains => simp at hτ
            | lit hv hτ => simp at hτ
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
            | mutBorrowDeadRight hτ hcompat => simp at hτ
            | shrBorrowDeadRight hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SubtypeM.trans
                    hinner (.adtOld rfl rfl hdB hlenα hlft hlenτ hargs))
            | cyclicMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | pinnedMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | variants hv hτ | consVariants hv hτ | variantsCons hv hτ =>
                simp at hτ
        | cons hsource htarget hlenτ hargs hlenυ hfields ihFields =>
            intro Γ hΓ h
            replace hfields := fun i hi => (hfields i hi).mono hΓ
            subst hsource
            subst htarget
            rename_i T m τs τs' υs υs'
            have hstep := BC.SubtypeM.cons (Α := ∅) (m := .shared) (T := T) (n := m)
              rfl rfl hlenτ hargs hlenυ (fun k hk => (hfields k hk).shared_change_alpha ∅)
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs (hstep.shared_change_alpha ∅))
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs (hstep.shared_change_alpha ∅))
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs (hstep.shared_change_alpha ∅))
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi (hstep.shared_change_alpha ∅)
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi (hstep.shared_change_alpha ∅)
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | cons hv hτ hlenτV hcompat hlenv hfieldsv =>
                injection hτ
                subst_free
                refine .cons rfl rfl (hlenτV.trans hlenτ)
                  (fun j hj => (hcompat j hj).trans (hargs j (by omega)))
                  (by omega) (fun k hk => ?_)
                have hkμ := hlenv ▸ hk
                apply ihv (Values.WellFormed.get hwf.adt_values k hk)
                  (hfieldsv k hk) ((hfields k hkμ).shared_change_alpha ∅)
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.adt.sizeOf_spec]
                omega
            | variantsCons hv hτ hlenτV hcompat hlenv hfieldsv =>
                injection hτ
                subst_free
                refine .variantsCons rfl rfl (hlenτV.trans hlenτ)
                  (fun j hj => (hcompat j hj).trans (hargs j (by omega)))
                  (by omega) (fun k hk => ?_)
                have hkμ := hlenv ▸ hk
                apply ihv (Values.WellFormed.get hwf.2.2 k hk)
                  (hfieldsv k hk) ((hfields k hkμ).shared_change_alpha ∅)
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.variants.sizeOf_spec]
                omega
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (.cons rfl rfl hlenτ hargs hlenυ
                    (fun k hk => (hfields k hk).shared_change_alpha ∅)) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (.cons rfl rfl hlenτ hargs hlenυ
                    (fun k hk => (hfields k hk).shared_change_alpha ∅)) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (.cons rfl rfl hlenτ hargs hlenυ
                    (fun k hk => (hfields k hk).shared_change_alpha ∅)) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (.cons rfl rfl hlenτ hargs hlenυ
                    (fun k hk => (hfields k hk).shared_change_alpha ∅)) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadMutBorrowEnter hv hinner =>
                subst_vars
                exact .deadMutBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2.2.2.2 hinner (.cons rfl rfl hlenτ hargs hlenυ
                    (fun k hk => (hfields k hk).shared_change_alpha ∅)) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowEnter hv hinner =>
                subst_vars
                exact .deadShrBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2 hinner (.cons rfl rfl hlenτ hargs hlenυ
                    (fun k hk => (hfields k hk).shared_change_alpha ∅)) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem
                  (BC.SubtypeM.trans
                    hinner (.cons rfl rfl hlenτ hargs hlenυ
                    (fun k hk => (hfields k hk).shared_change_alpha ∅)))
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (BC.SubtypeM.trans
                    hinner (.cons rfl rfl hlenτ hargs hlenυ
                    (fun k hk => (hfields k hk).shared_change_alpha ∅)))
            | var hv hτ hcontains => simp at hτ
            | lit hv hτ => simp at hτ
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
            | mutBorrowDeadRight hτ hcompat => simp at hτ
            | shrBorrowDeadRight hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SubtypeM.trans
                    hinner (.cons rfl rfl hlenτ hargs hlenυ
                    (fun k hk => (hfields k hk).shared_change_alpha ∅)))
            | cyclicMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | pinnedMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ =>
                simp at hτ
        | consAdt hsource htarget hdB hlenα hlenτ hargs hnidx hfieldTypes hlenυ hfields ihFields
            harity hex =>
            intro Γ hΓ h
            replace hfields := fun i hi => (hfields i hi).mono hΓ
            subst hsource
            subst htarget
            have hstep := BC.SubtypeM.consAdtOld (Α := ∅) (m := .shared) rfl rfl hdB hlenα hlenτ hargs
              hnidx hfieldTypes hlenυ (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs (hstep.shared_change_alpha ∅))
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs (hstep.shared_change_alpha ∅))
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs (hstep.shared_change_alpha ∅))
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi (hstep.shared_change_alpha ∅)
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi (hstep.shared_change_alpha ∅)
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | cons hv hτ hlenτV hcompat hlenv hfieldsv =>
                /- Compose the field steps via `ihv` on strictly smaller values;
                   compose annotation compatibility separately. -/
                injection hτ
                subst_free
                refine .adtOld rfl rfl hdB hlenα (hlenτV.trans hlenτ)
                  (fun j hj => (hcompat j hj).trans (hargs j (by omega)))
                  hnidx hex rfl (by omega) (fun k hk hk' => ?_)
                refine ihv (Values.WellFormed.get hwf.adt_values k hk)
                  (hfieldsv k hk) ((hfields k (by omega)).shared_change_alpha ∅) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.adt.sizeOf_spec]
                omega
            | variantsCons hv hτ hlenτV hcompat hlenv hfieldsv =>
                /- Compose the field steps via `ihv` on strictly smaller values;
                   compose annotation compatibility separately. -/
                injection hτ
                subst_free
                refine .variantsAdtOld rfl rfl hdB hlenα (hlenτV.trans hlenτ)
                  (fun j hj => (hcompat j hj).trans (hargs j (by omega)))
                  hnidx hex rfl (by omega) (fun k hk hk' => ?_)
                refine ihv (Values.WellFormed.get hwf.2.2 k hk)
                  (hfieldsv k hk) ((hfields k (by omega)).shared_change_alpha ∅) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.variants.sizeOf_spec]
                omega
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (.consAdtOld rfl rfl hdB hlenα hlenτ hargs hnidx rfl
                      hlenυ (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (.consAdtOld rfl rfl hdB hlenα hlenτ hargs hnidx rfl hlenυ
                      (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (.consAdtOld rfl rfl hdB hlenα hlenτ hargs hnidx rfl hlenυ
                      (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (.consAdtOld rfl rfl hdB hlenα hlenτ hargs hnidx rfl
                      hlenυ (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadMutBorrowEnter hv hinner =>
                subst_vars
                exact .deadMutBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2.2.2.2 hinner (.consAdtOld rfl rfl hdB hlenα hlenτ hargs hnidx rfl
                      hlenυ (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowEnter hv hinner =>
                subst_vars
                exact .deadShrBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2 hinner (.consAdtOld rfl rfl hdB hlenα hlenτ hargs hnidx rfl
                      hlenυ (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem
                  (BC.SubtypeM.trans
                    hinner (.consAdtOld rfl rfl hdB hlenα hlenτ hargs hnidx hfieldTypes
                        hlenυ (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex))
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (BC.SubtypeM.trans
                    hinner (.consAdtOld rfl rfl hdB hlenα hlenτ hargs hnidx hfieldTypes
                        hlenυ (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex))
            | var hv hτ hcontains => simp at hτ
            | lit hv hτ => simp at hτ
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
            | mutBorrowDeadRight hτ hcompat => simp at hτ
            | shrBorrowDeadRight hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | adt hv hτ => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SubtypeM.trans
                    hinner (.consAdtOld rfl rfl hdB hlenα hlenτ hargs hnidx hfieldTypes
                        hlenυ (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex))
            | cyclicMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | pinnedMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ =>
                simp at hτ
        | adtStruct hsource htarget hdB hlenα hone hlenτ hargs hfieldTypes hlenυ
            hfields ihFields harity hex =>
            intro Γ hΓ h
            replace hfields := fun i hi => (hfields i hi).mono hΓ
            subst hsource
            subst htarget
            have hstep := BC.SubtypeM.adtStructOld (Α := ∅) (m := .shared) rfl rfl hdB hlenα hone hlenτ
              hargs hfieldTypes hlenυ (fun k hk => (hfields k
                  hk).shared_change_alpha ∅) harity hex
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs (hstep.shared_change_alpha ∅))
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs (hstep.shared_change_alpha ∅))
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs (hstep.shared_change_alpha ∅))
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi (hstep.shared_change_alpha ∅)
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi (hstep.shared_change_alpha ∅)
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | adt hv hτ hdV hlenαV hlenτV hcompatv hmv hηv hfieldTypesv hlenv hfieldsv =>
                /- `SharedSubtype-Adt` carries its field premises `hfieldsv`
                   (`vs[k] ≤ˢ (fieldTypes m ᾱ' τ̄')[k]`), instantiated at the target
                   ADT's arguments. `Adt-Struct` forces a single constructor
                   (`hone`), so `m = 0` and those field types are exactly the
                   `Adt-Struct` field types read by `hfields` (`(fieldTypes 0 …)[k]
                   ≤ υs[k]`). Composing the two pointwise through `ihv` closes the
                   `SharedSubtype-Cons` field premises. -/
                injection hτ
                subst_free
                obtain ⟨hlenv, hfieldsv⟩ := SharedSubtypeVT.adt_fieldsOld rfl hlenv hfieldsv
                obtain rfl := hdB.unique hdV
                obtain rfl := Nat.lt_one_iff.mp (hone ▸ hmv)
                refine .cons rfl rfl (hlenτV.trans hlenτ)
                  (fun j hj => (hcompatv j hj).trans (hargs j (by omega)))
                  (by omega) (fun k hk => ?_)
                have hkf := hlenv ▸ hk
                refine ihv (Values.WellFormed.get hwf.adt_values k hk)
                  (hfieldsv k hk hkf) ((hfields k hkf).shared_change_alpha ∅) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.adt.sizeOf_spec]
                omega
            | variantsAdt hv hτ hdV hlenαV hlenτV hcompatv hmv _ hfieldTypesv hlenv hfieldsv =>
                /- `SharedSubtype-Adt` carries its field premises `hfieldsv`
                   (`vs[k] ≤ˢ (fieldTypes m ᾱ' τ̄')[k]`), instantiated at the target
                   ADT's arguments. `Adt-Struct` forces a single constructor
                   (`hone`), so `m = 0` and those field types are exactly the
                   `Adt-Struct` field types read by `hfields` (`(fieldTypes 0 …)[k]
                   ≤ υs[k]`). Composing the two pointwise through `ihv` closes the
                   `SharedSubtype-Cons` field premises. -/
                injection hτ
                subst_free
                obtain ⟨hlenv, hfieldsv⟩ := SharedSubtypeVT.adt_fieldsOld rfl hlenv hfieldsv
                obtain rfl := hdB.unique hdV
                obtain rfl := Nat.lt_one_iff.mp (hone ▸ hmv)
                refine .variantsCons rfl rfl (hlenτV.trans hlenτ)
                  (fun j hj => (hcompatv j hj).trans (hargs j (by omega)))
                  (by omega) (fun k hk => ?_)
                have hkf := hlenv ▸ hk
                refine ihv (Values.WellFormed.get hwf.2.2 k hk)
                  (hfieldsv k hk hkf) ((hfields k hkf).shared_change_alpha ∅) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.variants.sizeOf_spec]
                omega
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (.adtStructOld rfl rfl hdB hlenα hone hlenτ hargs
                      rfl hlenυ (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (.adtStructOld rfl rfl hdB hlenα hone hlenτ hargs
                      rfl hlenυ (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (.adtStructOld rfl rfl hdB hlenα hone hlenτ hargs
                      rfl hlenυ (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (.adtStructOld rfl rfl hdB hlenα hone hlenτ hargs
                      rfl hlenυ (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadMutBorrowEnter hv hinner =>
                subst_vars
                exact .deadMutBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2.2.2.2 hinner (.adtStructOld rfl rfl hdB hlenα hone hlenτ hargs
                      rfl hlenυ (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowEnter hv hinner =>
                subst_vars
                exact .deadShrBorrowEnter rfl
                  (ihv hwf.2.2.2.2.2.2 hinner (.adtStructOld rfl rfl hdB hlenα hone hlenτ hargs
                      rfl hlenυ (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem
                  (BC.SubtypeM.trans
                    hinner (.adtStructOld rfl rfl hdB hlenα hone hlenτ hargs hfieldTypes hlenυ
                      (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex))
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (BC.SubtypeM.trans
                    hinner (.adtStructOld rfl rfl hdB hlenα hone hlenτ hargs hfieldTypes hlenυ
                      (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex))
            | var hv hτ hcontains => simp at hτ
            | lit hv hτ => simp at hτ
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
            | mutBorrowDeadRight hτ hcompat => simp at hτ
            | shrBorrowDeadRight hτ hcompat => simp at hτ
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | cons hv hτ hcompat hlen hfieldsv => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (BC.SubtypeM.trans
                    hinner (.adtStructOld rfl rfl hdB hlenα hone hlenτ hargs hfieldTypes hlenυ
                      (fun k hk => (hfields k hk).shared_change_alpha ∅) harity hex))
            | cyclicMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | pinnedMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
            | variants hv hτ | consVariants hv hτ | variantsCons hv hτ =>
                simp at hτ
        | @mutLoanRight Γbase _ src tgt α τ τ'_inner hsource htarget hinner ihInner =>
            intro Γ hΓ h
            subst hsource
            subst htarget
            have hctx := BC.Ctx.Le.kill_self Γ α
            exact .mutLoanRight rfl (ihInner (hΓ.trans hctx) (h.mono hctx))
        | @mutLoanRightForget Γbase _ src tgt α τ τ'_inner hsource htarget hinner _ ihInner =>
            intro Γ hΓ h
            subst hsource
            subst htarget
            have hctx := BC.Ctx.Le.kill_self Γ α
            exact .mutLoanRight rfl
              (ihInner (BC.Ctx.Le.kill hΓ _) (h.mono hctx))
        | variants hs ht hT hlenτ harity hτs hV hV' hnone hlenυ hυs hσ hlen hcomp ih =>
            intro Γ hΓ h
            have hυsΓ := fun m υs υs' (hm : _ ∧ _) k (hk : k < List.length υs)
                (hk' : k < List.length υs') =>
              ((hυs m υs υs' hm k hk hk').mono hΓ).shared_change_alpha ∅
            subst hs; subst ht
            have hstep := BC.SubtypeM.variants (Α := ∅) (m := .shared) (Γ := Γ) rfl rfl hT hlenτ
              harity hτs hV hV' hnone hlenυ hυsΓ hσ hlen hcomp
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht
            | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hinner hstep (by
                  simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl (ihv hwf hinner hstep (by
                  simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl (ihv hwf hinner hstep (by
                  simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl (ihv hwf.2.2.1 hinner hstep (by
                  simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadMutBorrowEnter hv hinner =>
                subst_vars
                exact .deadMutBorrowEnter rfl (ihv hwf.2.2.2.2.2.2.2.2.2 hinner hstep (by
                  simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowEnter hv hinner =>
                subst_vars
                exact .deadShrBorrowEnter rfl (ihv hwf.2.2.2.2.2.2 hinner hstep (by
                  simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem (BC.SubtypeM.trans hinner hstep)
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem (BC.SubtypeM.trans hinner hstep)
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem (BC.SubtypeM.trans hinner hstep)
            | var hv hτ | lit hv hτ | tuple hv hτ | mutBorrow hv hτ | deadMutBorrow hv hτ
            | shrBorrow hv hτ | deadShrBorrow hv hτ | fakeMutLoan hv hτ | shrLoan hv hτ | box hv hτ
            | botBot hv hτ | cyclicMutBorrow hv hτ | pinnedMutBorrow hv hτ => simp at hτ
            | bot hτ | mutBorrowDeadRight hτ | shrBorrowDeadRight hτ | mutLoanRight hτ
            | shrLoanRight hτ => simp at hτ
            | adt hv hτ | cons hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
            | variants hv hτ hd hlenτV hcompat hVlenV hlk hlenv hfieldsv hσv hlenm hcm =>
                have hvt := SharedSubtypeVT.variants hv hτ hd hlenτV hcompat hVlenV hlk hlenv
                  hfieldsv hσv hlenm hcm
                have hwfCur := SharedSubtypeVT.wellFormed hD hwf hvt
                have hcCur := SharedSubtypeVT.closed hD hwf hvt
                have hwfTgt := (hstep.wellFormedL_iff hD hcCur).mp hwfCur
                subst hv
                injection hτ
                subst_free
                obtain ⟨-, ⟨T_d', hd', -, hVlen', hlenF', hcompF'⟩, -⟩ :=
                  BC.Ty.WellFormedL.variants_iff.mp hwfTgt
                obtain rfl := hd.unique hd'
                obtain ⟨μs', hlk'⟩ := Option.ne_none_iff_exists'.mp
                  (hnone _ (by rw [hlk]; exact Option.some_ne_none _))
                have hlenμ := hlenυ _ _ _ ⟨hlk, hlk'⟩
                refine .variants rfl rfl hd (hlenτV.trans hlenτ)
                  (fun j hj => (hcompat j hj).trans (hτs j (by omega))) hVlen'.symm hlk'
                  (hlenv.trans hlenμ) (fun k hk => ?_) rfl
                  (fun m μs h => (hlenF' m μs h.2).symm) (fun m μs h => hcompF' m μs h.2)
                refine ihv (Values.WellFormed.get hwf.2.2 k hk) (hfieldsv k hk)
                  (hυsΓ _ _ _ ⟨hlk, hlk'⟩ k (by omega) (by omega)) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.variants.sizeOf_spec]
                omega
            | consVariants hv hτ hd hlenτV hcompat hVlenV hlk hlenv hfieldsv hσv hlenm hcm =>
                have hvt := SharedSubtypeVT.consVariants hv hτ hd hlenτV hcompat hVlenV hlk hlenv
                  hfieldsv hσv hlenm hcm
                have hwfCur := SharedSubtypeVT.wellFormed hD hwf hvt
                have hcCur := SharedSubtypeVT.closed hD hwf hvt
                have hwfTgt := (hstep.wellFormedL_iff hD hcCur).mp hwfCur
                subst hv
                injection hτ
                subst_free
                obtain ⟨-, ⟨T_d', hd', -, hVlen', hlenF', hcompF'⟩, -⟩ :=
                  BC.Ty.WellFormedL.variants_iff.mp hwfTgt
                obtain rfl := hd.unique hd'
                obtain ⟨μs', hlk'⟩ := Option.ne_none_iff_exists'.mp
                  (hnone _ (by rw [hlk]; exact Option.some_ne_none _))
                have hlenμ := hlenυ _ _ _ ⟨hlk, hlk'⟩
                refine .consVariants rfl rfl hd (hlenτV.trans hlenτ)
                  (fun j hj => (hcompat j hj).trans (hτs j (by omega))) hVlen'.symm hlk'
                  (hlenv.trans hlenμ) (fun k hk => ?_) rfl
                  (fun m μs h => (hlenF' m μs h.2).symm) (fun m μs h => hcompF' m μs h.2)
                refine ihv (Values.WellFormed.get hwf.adt_values k hk) (hfieldsv k hk)
                  (hυsΓ _ _ _ ⟨hlk, hlk'⟩ k (by omega) (by omega)) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.adt.sizeOf_spec]
                omega
        | consVariants hs ht hT hV hn hnone =>
            intro Γ hΓ h
            subst hs; subst ht
            rename_i T T_d n τs υs V
            have hstep := BC.SubtypeM.consVariants (D := D) (Δ := Δ.toBC) (Α := ∅) (m := .shared)
              (Γ := Γ) (τs := τs)
              rfl rfl hT hV hn hnone
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht
            | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hinner hstep (by
                  simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl (ihv hwf hinner hstep (by
                  simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl (ihv hwf hinner hstep (by
                  simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl (ihv hwf.2.2.1 hinner hstep (by
                  simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadMutBorrowEnter hv hinner =>
                subst_vars
                exact .deadMutBorrowEnter rfl (ihv hwf.2.2.2.2.2.2.2.2.2 hinner hstep (by
                  simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowEnter hv hinner =>
                subst_vars
                exact .deadShrBorrowEnter rfl (ihv hwf.2.2.2.2.2.2 hinner hstep (by
                  simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem (BC.SubtypeM.trans hinner hstep)
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem (BC.SubtypeM.trans hinner hstep)
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem (BC.SubtypeM.trans hinner hstep)
            | var hv hτ | lit hv hτ | tuple hv hτ | mutBorrow hv hτ | deadMutBorrow hv hτ
            | shrBorrow hv hτ | deadShrBorrow hv hτ | fakeMutLoan hv hτ | shrLoan hv hτ | box hv hτ
            | botBot hv hτ | cyclicMutBorrow hv hτ | pinnedMutBorrow hv hτ => simp at hτ
            | bot hτ | mutBorrowDeadRight hτ | shrBorrowDeadRight hτ | mutLoanRight hτ
            | shrLoanRight hτ => simp at hτ
            | adt hv hτ | variants hv hτ | variantsAdt hv hτ | consVariants hv hτ =>
                simp at hτ
            | cons hv hτ hlenτV hcompat hlenv hfieldsv =>
                injection hτ
                subst_free
                exact .consVariants rfl rfl hT hlenτV hcompat hV hn hlenv hfieldsv rfl
                  (fun m μs ⟨hmn, hm⟩ => by rw [hnone m hmn] at hm; cases hm)
                  (fun m μs ⟨hmn, hm⟩ => by rw [hnone m hmn] at hm; cases hm)
            | variantsCons hv hτ hlenτV hcompat hlenv hfieldsv =>
                injection hτ
                subst_free
                exact .variants rfl rfl hT hlenτV hcompat hV hn hlenv hfieldsv rfl
                  (fun m μs ⟨hmn, hm⟩ => by rw [hnone m hmn] at hm; cases hm)
                  (fun m μs ⟨hmn, hm⟩ => by rw [hnone m hmn] at hm; cases hm)
        | variantsCons hs ht hT hV hlenτ hτs hn hnone hlenυ hυs ih =>
            intro Γ hΓ h
            have hυsΓ := fun k (hk : k < _) => ((hυs k hk).mono hΓ).shared_change_alpha ∅
            subst hs; subst ht
            have hstep := BC.SubtypeM.variantsCons (Α := ∅) (m := .shared) (Γ := Γ) rfl rfl hT hV
              hlenτ hτs hn hnone hlenυ hυsΓ
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht
            | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hinner hstep (by
                  simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl (ihv hwf hinner hstep (by
                  simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl (ihv hwf hinner hstep (by
                  simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl (ihv hwf.2.2.1 hinner hstep (by
                  simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadMutBorrowEnter hv hinner =>
                subst_vars
                exact .deadMutBorrowEnter rfl (ihv hwf.2.2.2.2.2.2.2.2.2 hinner hstep (by
                  simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowEnter hv hinner =>
                subst_vars
                exact .deadShrBorrowEnter rfl (ihv hwf.2.2.2.2.2.2 hinner hstep (by
                  simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem (BC.SubtypeM.trans hinner hstep)
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem (BC.SubtypeM.trans hinner hstep)
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem (BC.SubtypeM.trans hinner hstep)
            | var hv hτ | lit hv hτ | tuple hv hτ | mutBorrow hv hτ | deadMutBorrow hv hτ
            | shrBorrow hv hτ | deadShrBorrow hv hτ | fakeMutLoan hv hτ | shrLoan hv hτ | box hv hτ
            | botBot hv hτ | cyclicMutBorrow hv hτ | pinnedMutBorrow hv hτ => simp at hτ
            | bot hτ | mutBorrowDeadRight hτ | shrBorrowDeadRight hτ | mutLoanRight hτ
            | shrLoanRight hτ => simp at hτ
            | adt hv hτ | cons hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
            | variants hv hτ hd hlenτV hcompat hVlenV hlk hlenv hfieldsv hσv hlenm hcm =>
                subst hv
                injection hτ
                subst_free
                obtain ⟨rfl, rfl⟩ := lookup_unique_index hn hnone hlk
                refine .variantsCons rfl rfl (hlenτV.trans hlenτ)
                  (fun j hj => (hcompat j hj).trans (hτs j (by omega))) (hlenv.trans hlenυ)
                  (fun k hk => ?_)
                refine ihv (Values.WellFormed.get hwf.2.2 k hk) (hfieldsv k hk)
                  (hυsΓ k (by omega)) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.variants.sizeOf_spec]
                omega
            | consVariants hv hτ hd hlenτV hcompat hVlenV hlk hlenv hfieldsv hσv hlenm hcm =>
                subst hv
                injection hτ
                subst_free
                obtain ⟨rfl, rfl⟩ := lookup_unique_index hn hnone hlk
                refine .cons rfl rfl (hlenτV.trans hlenτ)
                  (fun j hj => (hcompat j hj).trans (hτs j (by omega))) (hlenv.trans hlenυ)
                  (fun k hk => ?_)
                refine ihv (Values.WellFormed.get hwf.adt_values k hk) (hfieldsv k hk)
                  (hυsΓ k (by omega)) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.adt.sizeOf_spec]
                omega
        | variantsAdt hs ht hT hα hlenτ harity hτs hV hex hσ hlen hυs ih =>
            intro Γ hΓ h
            have hυsΓ := fun m υs (hm : BC.Variants.lookup _ m = some υs) k
                (hk : k < List.length υs)
                hk' => ((hυs m υs hm k hk hk').mono hΓ).shared_change_alpha ∅
            subst hs; subst ht
            have hstep := BC.SubtypeM.variantsAdt (Α := ∅) (m := .shared) (Γ := Γ) rfl rfl hT hα
              hlenτ harity hτs hV hex hσ hlen hυsΓ
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht
            | ifThenElseFalse hv ht =>
                cases ht
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (BC.SubtypeM.trans hs hstep)
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (BC.SubtypeM.trans hs hstep)
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (BC.SubtypeM.trans hs hstep)
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowRight ht => simp at ht
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hinner hstep (by
                  simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl (ihv hwf hinner hstep (by
                  simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl (ihv hwf hinner hstep (by
                  simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl (ihv hwf.2.2.1 hinner hstep (by
                  simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadMutBorrowEnter hv hinner =>
                subst_vars
                exact .deadMutBorrowEnter rfl (ihv hwf.2.2.2.2.2.2.2.2.2 hinner hstep (by
                  simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowEnter hv hinner =>
                subst_vars
                exact .deadShrBorrowEnter rfl (ihv hwf.2.2.2.2.2.2 hinner hstep (by
                  simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem (BC.SubtypeM.trans hinner hstep)
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem (BC.SubtypeM.trans hinner hstep)
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem (BC.SubtypeM.trans hinner hstep)
            | var hv hτ | lit hv hτ | tuple hv hτ | mutBorrow hv hτ | deadMutBorrow hv hτ
            | shrBorrow hv hτ | deadShrBorrow hv hτ | fakeMutLoan hv hτ | shrLoan hv hτ | box hv hτ
            | botBot hv hτ | cyclicMutBorrow hv hτ | pinnedMutBorrow hv hτ => simp at hτ
            | bot hτ | mutBorrowDeadRight hτ | shrBorrowDeadRight hτ | mutLoanRight hτ
            | shrLoanRight hτ => simp at hτ
            | adt hv hτ | cons hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
            | variants hv hτ hd hlenτV hcompat hVlenV hlk hlenv hfieldsv hσv hlenm hcm =>
                subst hv
                injection hτ
                subst_free
                have hn₀ := BC.Variants.lt_length_of_lookup hlk
                have hlenμ := hlen _ _ hlk
                refine .variantsAdt rfl rfl hT hα (hlenτV.trans hlenτ)
                  (fun j hj => (hcompat j hj).trans (hτs j (by omega))) (by omega) (hex _ _ hlk) rfl
                  (hlenv.trans hlenμ) (fun k hk => ?_)
                refine ihv (Values.WellFormed.get hwf.2.2 k hk) (hfieldsv k hk)
                  (hυsΓ _ _ hlk k (by omega) (by omega)) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.variants.sizeOf_spec]
                omega
            | consVariants hv hτ hd hlenτV hcompat hVlenV hlk hlenv hfieldsv hσv hlenm hcm =>
                subst hv
                injection hτ
                subst_free
                have hn₀ := BC.Variants.lt_length_of_lookup hlk
                have hlenμ := hlen _ _ hlk
                refine .adt rfl rfl hT hα (hlenτV.trans hlenτ)
                  (fun j hj => (hcompat j hj).trans (hτs j (by omega))) (by omega) (hex _ _ hlk) rfl
                  (hlenv.trans hlenμ) (fun k hk => ?_)
                refine ihv (Values.WellFormed.get hwf.adt_values k hk) (hfieldsv k hk)
                  (hυsΓ _ _ hlk k (by omega) (by omega)) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.adt.sizeOf_spec]
                omega
        | bot hsource htarget _ hcompat =>
            intro Γ hΓ h
            subst hsource
            subst htarget
            exact .bot rfl
              ((SharedSubtypeVT.toCompat
                (Γ := Γ) (Γwf := Γwf) hD hwf h).compat hcompat.symm)
        | resLoan hsource htarget ha hb hp hc hf _ ihC ihF =>
            intro Γ hΓ h
            replace ha := hΓ.lftLe ha
            replace hb := hΓ.lftLe hb
            replace hc := hc.mono hΓ
            replace hf := hf.mono hΓ
            subst hsource
            subst htarget
            rename_i α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f _
            replace hp := (BC.SubtypeM.toCompat_target hD hp
              (BC.Ty.WellFormed.resLoan_iff.mp (h.wellFormedWF hD hwf)).2.2.1).symm
            have hstep := BC.SubtypeM.sharedResLoan (Α := ∅) rfl rfl rfl ha hb hp
              (hc.shared_change_alpha _) (hf.shared_change_alpha _)
            have hwt := (hstep.wellFormedL_iff hD (h.closed hD hwf)).mp (h.wellFormed hD hwf)
            cases h with
            | fnPtr hv hτ => cases hτ
            | folded hv hne hs => exact .folded hv hne (BC.SubtypeM.trans hs hstep)
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | lit hv ht => simp at ht
            | var hv ht => cases ht
            | tuple hv ht => cases ht
            | mutBorrow hv ht => cases ht
            | cyclicMutBorrow hv ht => cases ht
            | pinnedMutBorrow hv ht => cases ht
            | deadMutBorrow hv ht => cases ht
            | shrBorrow hv ht => cases ht
            | deadShrBorrow hv ht => cases ht
            | fakeMutLoan hv ht => cases ht
            | cyclicResBorrow hv ht => cases ht
            | activatedResBorrow hv ht => cases ht
            | shrLoan hv ht => cases ht
            | box hv ht => cases ht
            | botBot hv ht => cases ht
            | adt hv ht => cases ht
            | cons hv ht => cases ht
            | bot ht => cases ht
            | mutBorrowDeadRight ht => cases ht
            | shrBorrowDeadRight ht => cases ht
            | mutLoanRight ht => cases ht
            | shrLoanRight ht => cases ht
            | resBorrowRight ht => cases ht
            | mutLoan hv hb₀ hm hs =>
                exact .mutLoan hv hb₀ hm (BC.SubtypeM.trans hs hstep)
            | virtualMutLoan hv hb₀ hm hs =>
                exact .virtualMutLoan hv hb₀ hm (BC.SubtypeM.trans hs hstep)
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (BC.SubtypeM.trans hs hstep)
            | resLoan hv ha₀ hb₀ hp₀ hc₀ hm hs =>
                exact .resLoan hv ha₀ hb₀ hp₀ hc₀ hm (BC.SubtypeM.trans hs hstep)
            | resBorrow hv ha₀ hb₀ hm hf₀ hs =>
                exact .resBorrow hv ha₀ hb₀ hm hf₀ (BC.SubtypeM.trans hs hstep)
            | cyclicResLoan hv hb₀ hm hs =>
                exact .cyclicResLoan hv hb₀ hm (BC.SubtypeM.trans hs hstep)
            | activatedResLoan hv ht hd hp₀ hc₀ hi =>
                injection ht
                subst_free
                exact .activatedResLoan rfl rfl (hd.leDead ha) (hp₀.trans hp)
                  (BC.SubtypeM.trans hc₀ (hc.shared_change_alpha ∅))
                  (ihv hwf.2.2.1 hi (.mutLoan rfl rfl hb (hf.shared_change_alpha ∅))
                    (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | resLoanDeadRight ht hd hpc hcf hi =>
                injection ht
                subst_free
                rw [BC.Ty.WellFormedL.resLoan_iff] at hwt
                refine .resLoanDeadRight rfl (hd.leDead ha) hwt.1
                  (hwt.1.symm.trans hwt.2.1) ?_
                rcases hi.loanView rfl with hl | hr
                · exact hl (.mutLoan rfl rfl hb (hf.shared_change_alpha ∅))
                · exact .mutLoanRight rfl (ihF (hΓ.trans (BC.Ctx.Le.kill_self Γ β'))
                    (hr.mono (BC.Ctx.Le.kill_le hb)))
            | virtualMutLoanSkip hv hi =>
                subst hv
                exact .virtualMutLoanSkip rfl (ihv hwf.1 hi hstep
                  (by simp only [Value.virtualMutLoan.sizeOf_spec]; omega))
            | fakeMutLoanSkip hv hi =>
                subst hv
                exact .fakeMutLoanSkip rfl (ihv hwf hi hstep
                  (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
            | shrLoanLeft hv hi =>
                subst hv
                exact .shrLoanLeft rfl (ihv hwf.2 hi hstep
                  (by simp only [Value.shrLoan.sizeOf_spec]; omega))
            | botEnter hv hi =>
                subst hv
                exact .botEnter rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadMutBorrowEnter hv hi =>
                subst hv
                exact .deadMutBorrowEnter rfl (ihv hwf.2.2.2.2.2.2.2.2.2 hi hstep
                  (by simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowEnter hv hi =>
                subst hv
                exact .deadShrBorrowEnter rfl (ihv hwf.2.2.2.2.2.2 hi hstep
                  (by simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | variants hv hτ | consVariants hv hτ | variantsAdt hv hτ | variantsCons hv hτ =>
                simp at hτ
  have key : ∀ N, ∀ {Γ Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
      {v : Value} {τ τ' : BC.Ty},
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
          h' (BC.Ctx.Le.refl Γ) h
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
  have key : ∀ n, ∀ {Α : BC.LftSet} {allowDead : Bool} {v : Value},
      v.WellFormed D Δ Γ Α allowDead →
      sizeOf v < n → SharedSubtypeVT D Δ Γ v v.toBC := by
    intro n
    induction n with
    | zero =>
        intro Α allowDead v hwf hsize
        omega
    | succ n ih =>
        intro Α allowDead v hwf hsize
        cases v with
        | fnPtr f τs τ_fn =>
            simpa only [Value.toBC] using hwf.fnPtr_selfView
        | lit q lv =>
            have hscalar : BC.SharedSubtype D Δ.toBC Γ
                (.lit (.val lv.lit)) (.lit lv.toBC) := by
              obtain ⟨transparent, lit⟩ := lv
              cases transparent with
              | false => exact .literalValue rfl rfl
              | true => exact .refl
            cases q with
            | none => exact .lit rfl (by simp only [Value.toBC]) hscalar
            | some tag =>
                obtain ⟨s, visible⟩ := tag
                cases visible with
                | false =>
                    exact .symbolicElim rfl (by simp only [Value.toBC]) (.lit rfl rfl hscalar)
                | true =>
                    exact .symbolicSubtype rfl (by simp only [Value.toBC]) (.lit rfl rfl hscalar)
        | ifThenElse s b v τ_i_0 τ =>
            have hinner := ih hwf.1 (by simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega)
            cases b with
            | false =>
                exact .ifThenElseFalse rfl (by simp [Value.toBC]) hwf.2.2.2.1 hinner
            | true =>
                exact .ifThenElseTrue rfl (by simp [Value.toBC]) hinner hwf.2.2.2.1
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
            /- `toBC`'s visible-ML case keeps the BC mutable-loan wrapper, so the shared
               view is reflexive; `toBC`'s hidden-ML case drops it, and
               SharedSubtype-MutableLoan-Dead-Left bridges the gap using the
               deadness that well-formedness forces on a hidden loan. -/
            cases vis with
            | false =>
                exact .mutLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                  (.mutLoanDeadLeft rfl (by decide)
                    (hwf.2.1 rfl)
                    (BC.SubtypeM.reflOld (Δ := Δ.toBC) (by simp only [Value.toBC])))
            | true =>
                exact .mutLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                  (BC.SubtypeM.reflOld (Δ := Δ.toBC) (by simp only [Value.toBC]; rfl))
        | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
            exact .mutBorrow rfl (by simp only [Value.toBC])
              hwf.1 (hwf.2.2.1.toSharedRec)
              (ih hwf.2.2.2.1 (by simp_all; omega))
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
            obtain ⟨_, _, hwfP, _, hsub, hshr, _⟩ := Value.WellFormed.deadMutBorrow_iff.mp hwf
            exact .deadMutBorrow rfl (by simp only [Value.toBC])
              (BC.LftLe.refl) (hsub.toSharedRec) hshr
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
            /- A cyclic mutable borrow is a dead borrow, so its shared view is
               its stored lifetime and stored types, bounded by its pins. -/
            obtain ⟨_, _, _, _, hwfP, _, hsub, hshr, _⟩ := hwf
            exact .cyclicMutBorrow rfl (by simp only [Value.toBC])
              (BC.LftLe.refl) (hsub.toSharedRec) hshr
        | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
            /- BC sees `&β mut (τ_p | τ_c)`, `β` dead; the content is typed at `τ_c`. -/
            obtain ⟨hsub, -, hty, hwfv, -, -, hdead⟩ := hwf
            exact .pinnedMutBorrow rfl (by simp only [Value.toBC]) (.deadLe hdead)
              (hsub.toSharedRec)
              (SharedSubtypeVT.trans hD hwfv (ih hwfv (by simp_all; omega))
                hty.toSharedRec)
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            cases vis with
            | false =>
                exact .cyclicMutLoan rfl
                  (latestFuture_mem τ_f τs)
                  (.mutLoanDeadLeft rfl (by decide)
                    (hwf.1 rfl)
                    (BC.SubtypeM.reflOld (Δ := Δ.toBC) (by simp only [Value.toBC])))
            | true =>
                exact .cyclicMutLoan (β := α) rfl
                  (latestFuture_mem τ_f τs)
                  (BC.SubtypeM.reflOld (Δ := Δ.toBC)
                    (by simp only [Value.toBC]))
        | virtualMutLoan α₀ α v τ_f τs =>
            exact .virtualMutLoan rfl hwf.2.1
              (latestFuture_mem τ_f τs)
              (BC.SubtypeM.reflOld (Δ := Δ.toBC)
                (by simp only [Value.toBC]; rfl))
        | fakeMutLoan α v =>
            exact .fakeMutLoan rfl (by simp only [Value.toBC])
              (BC.LftLe.refl)
              (ih hwf (by
                simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                omega))
        | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
            have hsource := hwf
            obtain ⟨hα, hβ, hab, hc, hcp, hpf, hs, hh, hvis, hwp, hwf, hts⟩ := hwf
            have hview := ih hc (by
              simp only [Value.resLoan.sizeOf_spec] at hsize
              omega)
            have hwlatest : (latestFuture τ_f τs).WellFormedL D Δ.toBC := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
              · rw [he]
                exact (hwf).toL
              · exact (hts _ hm).toL
            cases res with
            | true =>
                exact .resLoan rfl hα hβ (.refl) hview
                  (latestFuture_mem τ_f τs) (.reflOld (by simp only [Value.toBC]))
            | false =>
                cases vis with
                | false =>
                    simpa only [Value.toBC] using
                      SharedSubtypeVT.resLoan_hidden_future hD hsource (hvis rfl)
                        (latestFuture_mem τ_f τs) (BC.SubtypeM.reflOld rfl)
                | true =>
                    have hwlatestC : (latestFuture τ_f τs).Closed := by
                      rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
                      · rw [he]
                        exact BC.Ty.WellFormed.closed _ hwf
                      · exact BC.Ty.WellFormed.closed _ (hts _ hm)
                    have hcf := BC.Compat.ofShapeRec hc.toBC hwlatest (hc.weak hD).toBC_closed
                      hwlatestC
                      (hcp.toShape.trans (hpf.toShape.trans hs.latestFuture_shape.symm))
                    exact .resLoan rfl hα hβ (.refl) hview
                      (latestFuture_mem τ_f τs)
                      (.sharedResLoanActivate rfl rfl (by simp only [Value.toBC])
                        (hh rfl).1 hcp.symm hcf)
        | resBorrow res_b ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
            cases res_b with
            | false =>
                simpa only [Value.toBC] using SharedSubtypeVT.resBorrow_mutable_view hwf
            | true =>
                exact .resBorrow rfl hwf.1 hwf.2.1 (latestFuture_mem τ_p τs)
                  (hwf.2.2.2.2.2.2.1.toSharedRec)
                  (.reflOld (by simp only [Value.toBC]; rfl))
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
            cases vis with
            | true =>
                exact .cyclicResLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                  (.reflOld (by simp only [Value.toBC]; rfl))
            | false =>
                exact .cyclicResLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                  (.mutLoanDeadLeft rfl (by decide)
                    (hwf.2.1 rfl) (.reflOld (by simp only [Value.toBC])))
        | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
            exact .cyclicResBorrow rfl (by simp only [Value.toBC]) hwf.1
              (latestFuture_mem τ_p τs) (hwf.2.2.2.1.toSharedRec)
              (.refl)
        | activatedResLoan α τ_p τ_c β τ_f v_l =>
            have hi := ih hwf.2.2.1 (by
              simp only [Value.activatedResLoan.sizeOf_spec] at hsize
              omega)
            exact .activatedResLoan rfl (by simp only [Value.toBC]) hwf.1
              (.refl) (.refl)
              (SharedSubtypeVT.trans hD hwf.2.2.1 hi
                (hwf.2.2.2.toSharedRec))
        | activatedResBorrow α τ_p β τ_f v_b =>
            have hi := ih hwf.2.1 (by
              simp only [Value.activatedResBorrow.sizeOf_spec] at hsize
              omega)
            exact .activatedResBorrow (α' := α) rfl (by simp only [Value.toBC])
              (SharedSubtypeVT.trans hD hwf.2.1 hi
                (hwf.2.2.toSharedRec))
        | shrLoan vis ℓ α v =>
            /- `toBC`'s visible-SL case keeps the BC shared-loan wrapper, so the
               shared view is `SharedSubtype-SharedLoan`; `toBC`'s hidden-SL case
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
        | shrBorrow ℓ α₀ τ₀ α τ =>
            exact .shrBorrow rfl (by simp only [Value.toBC]) hwf.1 hwf.2.1
        | deadShrBorrow α τ₀ τ =>
            exact .deadShrBorrow rfl (by simp only [Value.toBC])
              (BC.LftLe.refl) (Value.WellFormed.deadShrBorrow_iff.mp hwf).2.2.1
        | box v =>
            exact .box rfl (by simp only [Value.toBC]) (ih hwf (by
              simp only [Value.box.sizeOf_spec] at hsize
              omega))
        | bot v τ =>
            cases v with
            | none => exact .botBot rfl (by simp only [Value.toBC]) (BC.Compat.reflOld rfl)
            | some v =>
                exact .botBot rfl (by simp only [Value.toBC]) (BC.Compat.reflOld rfl)
        | adt T m cons αs τs vs ηs ζ φ =>
            have hvs := hwf.adt_values
            have hfields : ∀ k (hk : k < vs.length),
                SharedSubtypeVT D Δ Γ vs[k] vs[k].toBC := by
              intro k hk
              refine ih (Values.WellFormed.get hvs k hk) ?_
              have hcomponent := Values.getElem_sizeOf_lt vs k hk
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            obtain ⟨T_d, hd, hshape, hlenα, -, hnlt, hcons, hnc, hlen, -, hhas, -, -⟩ := hwf
            cases cons with
            | true =>
                obtain ⟨rfl, rfl, rfl⟩ := hcons rfl
                refine .cons (μs := vs.map Value.toBC)
                  rfl (by simp only [Value.toBC]) rfl (fun _ _ => BC.Compat.reflOld rfl)
                  (by simp) (fun k hk => ?_)
                simpa only [List.getElem_map] using hfields k hk
            | false =>
                have hsome : ∃ lfts, αs = some lfts := by
                  cases αs with
                  | none => simp at hshape
                  | some lfts => exact ⟨lfts, rfl⟩
                obtain ⟨⟨lfts, θ₀⟩, rfl⟩ := hsome
                obtain ⟨hηlen, -⟩ := hnc rfl
                simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
                  at hlen hhas
                -- the pinned initial header is below the current one (local well-formedness)
                have hθ : BC.SharedSubtype D Δ.toBC Γ θ₀
                    (Value.adt T m false (some (lfts, θ₀)) τs vs ηs ζ φ).toBC := by
                  simpa only [Value.toBC, coeLft_eq_map] using (hlenα lfts θ₀ rfl).2.2.2
                by_cases hζ : ζ = none
                swap
                · /- An anchored folded value is seen through its pinned initial header
                     (SharedSubtype-Folded). -/
                  exact .folded rfl (.inr hζ) hθ
                subst hζ
                cases ηs with
                | cons η ηs =>
                    /- A folded value with hidden lifetimes is seen through its pinned
                       initial header (SharedSubtype-Folded). -/
                    exact .folded rfl (.inl (List.cons_ne_nil η ηs)) hθ
                | nil =>
                    have hex : T_d.ctorExists m = [] :=
                      List.eq_nil_of_length_eq_zero (by simpa using hηlen.symm)
                    have e : T_d.fieldTypesExists m lfts τs [] = T_d.fieldTypes m lfts τs :=
                      BC.TypeDecl.fieldTypesExists_replicate_none T_d m lfts τs 0
                    simp only [List.map_nil, e] at hlen hhas
                    refine .adtOld (αs' := lfts) rfl (by simp only [Value.toBC, coeLft_eq_map]) hd
                      (by simpa using (hlenα lfts θ₀ rfl).1) rfl (fun _ _ => BC.Compat.reflOld rfl)
                      hnlt hex rfl (by simpa using hlen) (fun k hk hk' => ?_)
                    have hwfk := Values.WellFormed.get hvs k hk
                    have hsub' : BC.Subtype D Δ.toBC Γ Α vs[k].toBC
                        (T_d.fieldTypes m lfts τs)[k] := by
                      have h := hhas trivial k hk (by simpa using hk')
                      simpa [HasType, BC.LftCtx.killOpt] using h
                    exact SharedSubtypeVT.trans hD hwfk (hfields k hk)
                      (hsub'.toSharedRec)
        | variants T m τs vs V =>
            obtain ⟨-, ⟨T_d, hd, hnlt, hV, -⟩, hvs⟩ := hwf
            have hfields : ∀ k (hk : k < vs.length),
                SharedSubtypeVT D Δ Γ vs[k] vs[k].toBC := by
              intro k hk
              refine ih (Values.WellFormed.get hvs k hk) ?_
              have hcomponent := Values.getElem_sizeOf_lt vs k hk
              simp only [Value.variants.sizeOf_spec] at hsize
              omega
            obtain ⟨-, ⟨T_d', hd', -, hVlen, hlenF, hcompF⟩, -⟩ :=
              BC.Ty.WellFormedL.variants_iff.mp hV.toL
            obtain rfl := hd.unique hd'
            rw [List.length_set] at hVlen
            have hnV : m < V.length := hVlen ▸ hnlt
            simp only [Value.toBC]
            refine .variants rfl rfl hd rfl (fun _ _ => BC.Compat.reflOld rfl)
              (by rw [List.length_set]; exact hVlen.symm) (BC.Variants.lookup_set_self hnV)
              (by simp) (fun k hk => ?_) rfl (fun m' μs hm => ?_) (fun m' μs hm l hl hl' => ?_)
            · simpa only [List.getElem_map] using hfields k hk
            · obtain ⟨hmn, hm'⟩ := hm
              rw [BC.Variants.lookup_set_ne hmn] at hm'
              exact (hlenF m' μs (by rw [BC.Variants.lookup_set_ne hmn]; exact hm')).symm
            · obtain ⟨hmn, hm'⟩ := hm
              rw [BC.Variants.lookup_set_ne hmn] at hm'
              exact hcompF m' μs (by rw [BC.Variants.lookup_set_ne hmn]; exact hm') l hl hl'
  exact key (sizeOf v + 1) hwf (Nat.lt_succ_self _)

end BorrowCheck.LLBCA

end
