module

public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedSharedHidden

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem SharedSubtypeVT.loanPayload {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ S v τ) :
    ∀ {β f}, τ = .mutLoan β f → SharedSubtypeVT D Δ (Γ.kill β) S v f := by
  induction h with
  | lit hv ht hs => intro β f he; cases ht; cases he
  | symbolicElim hv ht hi ih | symbolicSubtype hv ht hi ih
  | ifThenElseTrue hv ht hi ht' ih | ifThenElseFalse hv ht ht' hi ih =>
      intro β f he
      cases ht
      cases he
  | ifThenElseElim hv hi ht ih =>
      intro β f he
      subst he
      exact .ifThenElseElim hv (ih rfl) ht.mutLoan_payload
  | ifThenElseKnownElim hv hg hi ih =>
      intro β f he
      exact .ifThenElseKnownElim hv hg (ih he)
  | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht =>
      intro β f he
      cases ht
      cases he
  | var hv ht hc => intro β f he; cases ht; cases he
  | tuple hv ht hl hs ih => intro β f he; cases ht; cases he
  | mutBorrow hv ht hb hp hc ih => intro β f he; cases ht; cases he
  | cyclicMutBorrow hv ht hb hp hc => intro β f he; cases ht; cases he
  | deadMutBorrow hv ht hb hp hc => intro β f he; cases ht; cases he
  | deadMutBorrowSkip hv hi ih =>
      intro β f he
      exact .deadMutBorrowSkip hv (ih he)
  | shrBorrow hv ht hb hi => intro β f he; cases ht; cases he
  | deadShrBorrow hv ht hb hi => intro β f he; cases ht; cases he
  | deadShrBorrowSkip hv hi ih =>
      intro β f he
      exact .deadShrBorrowSkip hv (ih he)
  | mutLoan hv hb hm hs hw =>
      intro β f he
      subst he
      exact .mutLoan hv ((BC.Ctx.Le.kill_self _ β).lftLe hb) hm
        hs.mutLoan_payload (BC.Value.WellFormed.mutLoan_iff.mp hw)
  | virtualMutLoan hv hb hm hs hw =>
      intro β f he
      subst he
      exact .virtualMutLoan hv ((BC.Ctx.Le.kill_self _ β).lftLe hb) hm
        hs.mutLoan_payload (BC.Value.WellFormed.mutLoan_iff.mp hw)
  | cyclicMutLoan hv hm hs hw =>
      intro β f he
      subst he
      exact .cyclicMutLoan hv hm
        hs.mutLoan_payload (BC.Value.WellFormed.mutLoan_iff.mp hw)
  | fakeMutLoan hv ht hb hi ih =>
      intro β f he
      cases ht
      cases he
      exact .fakeMutLoanSkip hv (hi.mono (BC.Ctx.Le.kill_self _ _))
  | virtualMutLoanSkip hv hi ih =>
      intro β f he
      exact .virtualMutLoanSkip hv (ih he)
  | fakeMutLoanSkip hv hi ih =>
      intro β f he
      exact .fakeMutLoanSkip hv (ih he)
  | resLoan hv ha hb hp hc hm hs hw ih =>
      intro β f he
      subst he
      exact .resLoan hv ((BC.Ctx.Le.kill_self _ β).lftLe ha)
        ((BC.Ctx.Le.kill_self _ β).lftLe hb) hp (hc.mono (BC.Ctx.Le.kill_self _ β)) hm
        hs.mutLoan_payload (BC.Value.WellFormed.mutLoan_iff.mp hw)
  | resBorrow hv ha hb hm hf hs hw =>
      intro β f he
      subst he
      exact .resBorrow hv ((BC.Ctx.Le.kill_self _ β).lftLe ha)
        ((BC.Ctx.Le.kill_self _ β).lftLe hb) hm hf
        hs.mutLoan_payload (BC.Value.WellFormed.mutLoan_iff.mp hw)
  | cyclicResLoan hv hb hm hs hw =>
      intro β f he
      subst he
      exact .cyclicResLoan hv ((BC.Ctx.Le.kill_self _ β).lftLe hb) hm
        hs.mutLoan_payload (BC.Value.WellFormed.mutLoan_iff.mp hw)
  | cyclicResBorrow hv ht hb hm hf hc => intro β f he; cases ht; cases he
  | activatedResLoan hv ht hd hp hc hi ih => intro β f he; cases ht; cases he
  | activatedResBorrow hv ht hi ih => intro β f he; cases ht; cases he
  | activatedResLoanSkip hv hi ih =>
      intro β f he
      exact .activatedResLoanSkip hv (ih he)
  | activatedResBorrowSkip hv hi ih =>
      intro β f he
      exact .activatedResBorrowSkip hv (ih he)
  | shrLoan hv ht hi ih => intro β f he; cases ht; cases he
  | box hv ht hi ih => intro β f he; cases ht; cases he
  | botBot hv ht hc => intro β f he; cases ht; cases he
  | botEnter hv hi ih =>
      intro β f he
      exact .botEnter hv (ih he)
  | adt hv ht => intro β f he; cases ht; cases he
  | cons hv ht => intro β f he; cases ht; cases he
  | bot ht hc => intro β f he; cases ht; cases he
  | shrLoanLeft hv hi ih =>
      intro β f he
      exact .shrLoanLeft hv (ih he)
  | mutLoanRight ht hi ih =>
      intro β f he
      cases ht
      cases he
      exact hi
  | shrLoanRight ht hi ih => intro β f he; cases ht; cases he
  | mutBorrowDeadRight ht hd hc => intro β f he; cases ht; cases he
  | shrBorrowDeadRight ht hd hc => intro β f he; cases ht; cases he
  | resLoanDeadRight ht hd hpc hcf hi ih => intro β f he; cases ht; cases he
  | resBorrowDeadRight ht hi ih => intro β f he; cases ht; cases he

private theorem SharedSubtypeVT.literal_view {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts}
    {lv : Literal} {l : BC.Literal.Ty}
    (h : SharedSubtypeVT D Δ Γ S (.lit none lv) (.lit l)) :
    ResolvedSharedSubtype D Δ.toBC Γ S (.lit (.val lv.lit)) (.lit l) := by
  cases h with
  | lit hv ht hs => cases hv; cases ht; exact hs
  | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
  | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv | deadShrBorrowSkip hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | resLoan hv | resBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | activatedResLoanSkip hv | activatedResBorrowSkip hv | shrLoan hv | box hv
  | botBot hv | botEnter hv | adt hv | cons hv | shrLoanLeft hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | bot ht | mutLoanRight ht | shrLoanRight ht | mutBorrowDeadRight ht
  | shrBorrowDeadRight ht | resLoanDeadRight ht | resBorrowDeadRight ht
  | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht

set_option maxHeartbeats 1000000 in
/-- Shared subtyping from well-formed LLBCα values composes with BC shared
    subtyping. -/
theorem SharedSubtypeVT.trans {Δ : TyVarCtx} {Γ Γwf : LftCtx} {S : SymbolFacts} {Αwf : BC.LftSet}
    {allowDead : Bool} {v : Value} {τ τ' : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf S Αwf allowDead)
    (h : SharedSubtypeVT D Δ Γ S v τ)
    (h' : BC.SharedSubtype D Δ.toBC Γ τ τ') :
    SharedSubtypeVT D Δ Γ S v τ' := by
  /- Recurse on the value for field and hidden-wrapper descent, and induct on
     the BC derivation for value-preserving steps and primitive composition.
     Generalizing the observation context permits the recursive loan steps to
     kill lifetimes without changing the derivation used by the induction. -/
  have keyBorrow : ∀ {Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
      {v : Value},
      (∀ {Γ₀ Γwf₀ : LftCtx} {Αwf₀ : BC.LftSet} {allowDead₀ : Bool}
          {v₀ : Value} {τ₀ τ₀' : BC.Value},
        v₀.WellFormed D Δ Γwf₀ S Αwf₀ allowDead₀ →
        SharedSubtypeVT D Δ Γ₀ S v₀ τ₀ →
        BC.SharedSubtype D Δ.toBC Γ₀ τ₀ τ₀' →
        sizeOf v₀ < sizeOf v →
        SharedSubtypeVT D Δ Γ₀ S v₀ τ₀') →
      v.WellFormed D Δ Γwf S Αwf allowDead →
      ∀ {Γ : LftCtx} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Value},
      BC.LftLe Γ β α → BC.Compat D τ_p τ'_p →
      BC.SharedSubtype D Δ.toBC Γ τ_c τ'_c →
      SharedSubtypeVT D Δ Γ S v (.mutBorrow α τ_p τ_c) →
      SharedSubtypeVT D Δ Γ S v (.mutBorrow β τ'_p τ'_c) := by
    intro Γwf Αwf allowDead v ihv hwf Γ α β τ_p τ'_p τ_c τ'_c hα hpromise hcurrent h
    have hstep := BC.SharedSubtype.mutBorrow rfl rfl hα hpromise hcurrent
    have hwτ := h.wellFormed hD hwf
    have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
    cases h with
    | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht
    | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht =>
        cases ht
    | ifThenElseElim hv hi ht =>
        subst v
        exact .ifThenElseElim rfl
          (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
          (ht.trans_raw hD hstep hwτ)
    | ifThenElseKnownElim hv hg hi =>
        subst v
        exact .ifThenElseKnownElim rfl hg
          (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
    | resLoan hv ha hb hp hc hm hs =>
        exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD hstep hwτ) hwτ'
    | resBorrow hv ha hb hm hf hs =>
        exact .resBorrow hv ha hb hm hf (hs.trans_raw hD hstep hwτ) hwτ'
    | cyclicResLoan hv hb hm hs =>
        exact .cyclicResLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
    | cyclicResBorrow hv ht hb hm hf hc =>
        injection ht
        subst_vars
        exact .cyclicResBorrow rfl rfl (BC.LftLe.trans hα hb) hm
          (hf.trans hpromise)
          (hc.trans_raw hD hcurrent (BC.Value.WellFormed.mutBorrow_iff.mp hwτ).2.2) hwτ'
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
    | resBorrowDeadRight ht => simp at ht
    | var hv hτ hcontains => simp at hτ
    | mutBorrow hv hτ hα₀ hpromise₀ hinner =>
        injection hτ
        subst_vars
        exact .mutBorrow rfl rfl (BC.LftLe.trans hα hα₀)
          (BC.Compat.trans hpromise₀ hpromise)
          (ihv hwf.2.2.1 hinner hcurrent (by
            simp only [Value.mutBorrow.sizeOf_spec]; omega))
    | deadMutBorrow hv hτ hα₀ hpromise₀ hinner =>
        injection hτ
        subst_vars
        exact .deadMutBorrow rfl rfl (BC.LftLe.trans hα hα₀)
          (BC.Compat.trans hpromise₀ hpromise)
          (hinner.trans_raw hD hcurrent (BC.Value.WellFormed.mutBorrow_iff.mp hwτ).2.2) hwτ'
    | deadMutBorrowSkip hv hinner =>
        subst_vars
        exact .deadMutBorrowSkip rfl (ihv hwf.2.2.2.2.1 hinner hstep (by
          simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
    | deadShrBorrowSkip hv hinner =>
        subst_vars
        exact .deadShrBorrowSkip rfl (ihv hwf.2.2.2.1 hinner hstep (by
          simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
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
    | mutBorrowDeadRight hτ hdead hcompat =>
        injection hτ
        subst_vars
        exact .mutBorrowDeadRight rfl (BC.LftDead.leDead hdead hα)
          (hcompat.compat (hstep.toCompat hD
            (CompatType.wellFormed_target hD hwf hcompat)))
    | lit hv hτ hs => simp at hτ
    | tuple hv hτ hlen hcomponents => simp at hτ
    | shrBorrow hv hτ hα₀ hinner => simp at hτ
    | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
    | mutLoan hv hα₀ hmem hinner =>
        exact .mutLoan hv hα₀ hmem (hinner.trans_raw hD hstep hwτ) hwτ'
    | virtualMutLoan hv hα₀ hmem hinner =>
        exact .virtualMutLoan hv hα₀ hmem (hinner.trans_raw hD hstep hwτ) hwτ'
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
        exact .cyclicMutLoan hv hmem (hinner.trans_raw hD hstep hwτ) hwτ'
    | cyclicMutBorrow hv hτ hαC hpromiseC hinnerC =>
        injection hτ
        subst_vars
        exact .cyclicMutBorrow rfl rfl (BC.LftLe.trans hα hαC)
          (BC.Compat.trans hpromiseC hpromise)
          (hinnerC.trans_raw hD hcurrent (BC.Value.WellFormed.mutBorrow_iff.mp hwτ).2.2) hwτ'
  have keyInner : ∀ {Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
      {v : Value},
      (∀ {Γ₀ Γwf₀ : LftCtx} {Αwf₀ : BC.LftSet} {allowDead₀ : Bool}
          {v₀ : Value} {τ₀ τ₀' : BC.Value},
        v₀.WellFormed D Δ Γwf₀ S Αwf₀ allowDead₀ →
        SharedSubtypeVT D Δ Γ₀ S v₀ τ₀ →
        BC.SharedSubtype D Δ.toBC Γ₀ τ₀ τ₀' →
        sizeOf v₀ < sizeOf v →
        SharedSubtypeVT D Δ Γ₀ S v₀ τ₀') →
      v.WellFormed D Δ Γwf S Αwf allowDead →
      ∀ {Γ₀ : LftCtx} {τ τ' : BC.Value},
      BC.SharedSubtype D Δ.toBC Γ₀ τ τ' →
      ∀ {Γ : LftCtx}, BC.Ctx.Le Γ₀ Γ →
      SharedSubtypeVT D Δ Γ S v τ →
      SharedSubtypeVT D Δ Γ S v τ' := by
    intro Γwf Αwf allowDead v ihv hwf Γ₀ τ τ' h'
    induction h' using BC.SharedSubtype.rec (motive_2 := fun _ _ _ _ _ => True) with
        | covariant h ih => trivial
        | contravariant h ih => trivial
        | invariant h₀₁ h₁₀ ih₀₁ ih₁₀ => trivial
        | transRule h₀₁ h₁₂ ih₀₁ ih₁₂ =>
            intro Γ hΓ h
            exact ih₁₂ hΓ (ih₀₁ hΓ h)
        | refl heq =>
            intro Γ hΓ h
            subst heq
            exact h
        | @literalValue Γbase src tgt lit hsource htarget =>
            intro Γ hΓ h
            subst src; subst tgt
            have hstep := BC.SharedSubtype.literalValue (D := D) (Δ := Δ.toBC) (Γ := Γ)
              (lit := lit) rfl rfl
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
            cases h with
            | lit hv ht hs =>
                cases ht
                exact .lit hv rfl (hs.trans_raw hD hstep hwτ)
            | symbolicElim hv ht hi =>
                cases ht
                exact .symbolicElim hv rfl (.lit rfl rfl (hi.literal_view.trans_raw hD hstep hwτ))
            | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht => cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD hstep hwτ)
            | mutLoan hv ha hm hs => exact .mutLoan hv ha hm (hs.trans_raw hD hstep hwτ) hwτ'
            | virtualMutLoan hv ha hm hs =>
                exact .virtualMutLoan hv ha hm (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
            | deadMutBorrowSkip hv hi =>
                subst v
                exact .deadMutBorrowSkip rfl (ihv hwf.2.2.2.2.1 hi hstep (by
                  simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowSkip hv hi =>
                subst v
                exact .deadShrBorrowSkip rfl (ihv hwf.2.2.2.1 hi hstep (by
                  simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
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
            | var hv ht | tuple hv ht | mutBorrow hv ht | deadMutBorrow hv ht
            | cyclicMutBorrow hv ht | shrBorrow hv ht | deadShrBorrow hv ht
            | fakeMutLoan hv ht | cyclicResBorrow hv ht | activatedResLoan hv ht
            | activatedResBorrow hv ht | shrLoan hv ht | box hv ht | botBot hv ht
            | adt hv ht | cons hv ht => cases ht
            | bot ht | mutLoanRight ht | shrLoanRight ht | mutBorrowDeadRight ht
            | shrBorrowDeadRight ht | resLoanDeadRight ht | resBorrowDeadRight ht
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
        | @symbolicElim Γbase src tgt s l hsource htarget =>
            intro Γ hΓ h
            subst src; subst tgt
            have hstep := BC.SharedSubtype.symbolicElim (D := D) (Δ := Δ.toBC) (Γ := Γ)
              (s := s) (τ_lit := l) rfl rfl
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
            cases h with
            | symbolicSubtype hv ht hi =>
                cases ht
                exact .symbolicElim hv rfl hi
            | lit hv ht | symbolicElim hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD hstep hwτ)
            | mutLoan hv ha hm hs => exact .mutLoan hv ha hm (hs.trans_raw hD hstep hwτ) hwτ'
            | virtualMutLoan hv ha hm hs =>
                exact .virtualMutLoan hv ha hm (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
            | deadMutBorrowSkip hv hi =>
                subst v
                exact .deadMutBorrowSkip rfl (ihv hwf.2.2.2.2.1 hi hstep (by
                  simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowSkip hv hi =>
                subst v
                exact .deadShrBorrowSkip rfl (ihv hwf.2.2.2.1 hi hstep (by
                  simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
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
            | var hv ht | tuple hv ht | mutBorrow hv ht | deadMutBorrow hv ht
            | cyclicMutBorrow hv ht | shrBorrow hv ht | deadShrBorrow hv ht
            | fakeMutLoan hv ht | cyclicResBorrow hv ht | activatedResLoan hv ht
            | activatedResBorrow hv ht | shrLoan hv ht | box hv ht | botBot hv ht
            | adt hv ht | cons hv ht => cases ht
            | bot ht | mutLoanRight ht | shrLoanRight ht | mutBorrowDeadRight ht
            | shrBorrowDeadRight ht | resLoanDeadRight ht | resBorrowDeadRight ht
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
        | @symbolicSubtype Γbase src tgt s l l' hsource htarget hinner ihInner =>
            intro Γ hΓ h
            subst src; subst tgt
            have hl := hinner.mono hΓ
            have hstep := BC.SharedSubtype.symbolicSubtype (s := s) rfl rfl hl
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
            cases h with
            | symbolicSubtype hv ht hi =>
                cases ht
                exact .symbolicSubtype hv rfl (.lit rfl rfl
                  (hi.literal_view.trans_raw hD hl (by simp only [BC.Value.WellFormed.lit_iff])))
            | lit hv ht | symbolicElim hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD hstep hwτ)
            | mutLoan hv ha hm hs => exact .mutLoan hv ha hm (hs.trans_raw hD hstep hwτ) hwτ'
            | virtualMutLoan hv ha hm hs =>
                exact .virtualMutLoan hv ha hm (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
            | deadMutBorrowSkip hv hi =>
                subst v
                exact .deadMutBorrowSkip rfl (ihv hwf.2.2.2.2.1 hi hstep (by
                  simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowSkip hv hi =>
                subst v
                exact .deadShrBorrowSkip rfl (ihv hwf.2.2.2.1 hi hstep (by
                  simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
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
            | var hv ht | tuple hv ht | mutBorrow hv ht | deadMutBorrow hv ht
            | cyclicMutBorrow hv ht | shrBorrow hv ht | deadShrBorrow hv ht
            | fakeMutLoan hv ht | cyclicResBorrow hv ht | activatedResLoan hv ht
            | activatedResBorrow hv ht | shrLoan hv ht | box hv ht | botBot hv ht
            | adt hv ht | cons hv ht => cases ht
            | bot ht | mutLoanRight ht | shrLoanRight ht | mutBorrowDeadRight ht
            | shrBorrowDeadRight ht | resLoanDeadRight ht | resBorrowDeadRight ht
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
        | @ifThenElse Γbase src tgt τ₀ τ₁ τ'₀ τ'₁ s hsource htarget h₀ h₁ ih₀ ih₁ =>
            intro Γ hΓ h
            subst src; subst tgt
            have hb₀ := h₀.mono hΓ
            have hb₁ := h₁.mono hΓ
            have hstep := BC.SharedSubtype.ifThenElse (s := s) rfl rfl hb₀ hb₁
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
            cases h with
            | ifThenElseTrue hv ht hi ha =>
                cases ht
                subst v
                exact .ifThenElseTrue rfl rfl
                  (ihv hwf.1 hi hb₀ (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ha.trans_raw hD hb₁ (BC.Value.WellFormed.ifThenElse_iff.mp hwτ).2.2) hwτ'
            | ifThenElseFalse hv ht ha hi =>
                cases ht
                subst v
                exact .ifThenElseFalse rfl rfl
                  (ha.trans_raw hD hb₀ (BC.Value.WellFormed.ifThenElse_iff.mp hwτ).2.1)
                  (ihv hwf.1 hi hb₁ (by simp only [Value.ifThenElse.sizeOf_spec]; omega)) hwτ'
            | ifThenElseKnownIntroTrue ht hg hi =>
                cases ht
                obtain ⟨hc', _, hw₁'⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hwτ'
                exact .ifThenElseKnownIntroTrue rfl hg (ih₀ hΓ hi) hc' hw₁'
            | ifThenElseKnownIntroFalse ht hg hi =>
                cases ht
                obtain ⟨hc', hw₀', _⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hwτ'
                exact .ifThenElseKnownIntroFalse rfl hg (ih₁ hΓ hi) hc' hw₀'
            | lit hv ht | symbolicElim hv ht | symbolicSubtype hv ht => cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD hstep hwτ)
            | mutLoan hv ha hm hs => exact .mutLoan hv ha hm (hs.trans_raw hD hstep hwτ) hwτ'
            | virtualMutLoan hv ha hm hs =>
                exact .virtualMutLoan hv ha hm (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
            | deadMutBorrowSkip hv hi =>
                subst v
                exact .deadMutBorrowSkip rfl (ihv hwf.2.2.2.2.1 hi hstep (by
                  simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowSkip hv hi =>
                subst v
                exact .deadShrBorrowSkip rfl (ihv hwf.2.2.2.1 hi hstep (by
                  simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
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
            | var hv ht | tuple hv ht | mutBorrow hv ht | deadMutBorrow hv ht
            | cyclicMutBorrow hv ht | shrBorrow hv ht | deadShrBorrow hv ht
            | fakeMutLoan hv ht | cyclicResBorrow hv ht | activatedResLoan hv ht
            | activatedResBorrow hv ht | shrLoan hv ht | box hv ht | botBot hv ht
            | adt hv ht | cons hv ht => cases ht
            | bot ht | mutLoanRight ht | shrLoanRight ht | mutBorrowDeadRight ht
            | shrBorrowDeadRight ht | resLoanDeadRight ht | resBorrowDeadRight ht => cases ht
        | @ifThenElseElim Γbase src tgt τ₀ τ₁ s hsource h₀ h₁ ih₀ ih₁ =>
            intro Γ hΓ h
            subst src
            have hb₀ := h₀.mono hΓ
            have hb₁ := h₁.mono hΓ
            have hstep := BC.SharedSubtype.ifThenElseElim (s := s) rfl hb₀ hb₁
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
            cases h with
            | ifThenElseTrue hv ht hi ha =>
                cases ht
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hb₀ (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ha.trans_raw hD hb₁ (BC.Value.WellFormed.ifThenElse_iff.mp hwτ).2.2)
            | ifThenElseFalse hv ht ha hi =>
                cases ht
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hb₁ (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ha.trans_raw hD hb₀ (BC.Value.WellFormed.ifThenElse_iff.mp hwτ).2.1)
            | ifThenElseKnownIntroTrue ht hg hi =>
                cases ht
                exact ih₀ hΓ hi
            | ifThenElseKnownIntroFalse ht hg hi =>
                cases ht
                exact ih₁ hΓ hi
            | lit hv ht | symbolicElim hv ht | symbolicSubtype hv ht => cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD hstep hwτ)
            | mutLoan hv ha hm hs => exact .mutLoan hv ha hm (hs.trans_raw hD hstep hwτ) hwτ'
            | virtualMutLoan hv ha hm hs =>
                exact .virtualMutLoan hv ha hm (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
            | deadMutBorrowSkip hv hi =>
                subst v
                exact .deadMutBorrowSkip rfl (ihv hwf.2.2.2.2.1 hi hstep (by
                  simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowSkip hv hi =>
                subst v
                exact .deadShrBorrowSkip rfl (ihv hwf.2.2.2.1 hi hstep (by
                  simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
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
            | var hv ht | tuple hv ht | mutBorrow hv ht | deadMutBorrow hv ht
            | cyclicMutBorrow hv ht | shrBorrow hv ht | deadShrBorrow hv ht
            | fakeMutLoan hv ht | cyclicResBorrow hv ht | activatedResLoan hv ht
            | activatedResBorrow hv ht | shrLoan hv ht | box hv ht | botBot hv ht
            | adt hv ht | cons hv ht => cases ht
            | bot ht | mutLoanRight ht | shrLoanRight ht | mutBorrowDeadRight ht
            | shrBorrowDeadRight ht | resLoanDeadRight ht | resBorrowDeadRight ht => cases ht
        | bot hsource htarget hcompat =>
            intro Γ hΓ h
            subst hsource
            subst htarget
            exact .bot rfl
              ((SharedSubtypeVT.toCompat
                (Γ := Γ) (Γwf := Γwf) hD hwf h).compat hcompat)
        | mutBorrowDeadRight htarget hdead hcompat =>
            intro Γ hΓ h
            replace hdead := hΓ.lftDead hdead
            subst htarget
            exact .mutBorrowDeadRight rfl hdead
              ((SharedSubtypeVT.toCompat
                (Γ := Γ) (Γwf := Γwf) hD hwf h).compat hcompat)
        | shrBorrowDeadRight htarget hdead hcompat =>
            intro Γ hΓ h
            replace hdead := hΓ.lftDead hdead
            subst htarget
            exact .shrBorrowDeadRight rfl hdead
              ((SharedSubtypeVT.toCompat
                (Γ := Γ) (Γwf := Γwf) hD hwf h).compat hcompat)
        | mutLoanRight hsource htarget hinner ihInner =>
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
        | resBorrowDeadRight hsource htarget hd =>
            intro Γ hΓ h
            subst hsource
            exact .resBorrowDeadRight htarget h
        | resLoan hsource htarget ha hb hp hc hf ihC ihF =>
            intro Γ hΓ h
            replace ha := hΓ.lftLe ha
            replace hb := hΓ.lftLe hb
            replace hc := hc.mono hΓ
            replace hf := hf.mono hΓ
            subst hsource
            subst htarget
            rename_i α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f
            have hstep := BC.SharedSubtype.resLoan rfl rfl ha hb hp hc hf
            have hwt := (hstep.wellFormed_iff hD).mp (h.wellFormed hD hwf)
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
            cases h with
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD hstep hwτ)
            | lit hv ht => simp at ht
            | var hv ht => cases ht
            | tuple hv ht => cases ht
            | mutBorrow hv ht => cases ht
            | cyclicMutBorrow hv ht => cases ht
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
            | mutLoanRight ht => cases ht
            | shrLoanRight ht => cases ht
            | mutBorrowDeadRight ht => cases ht
            | shrBorrowDeadRight ht => cases ht
            | resBorrowDeadRight ht => cases ht
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
            | mutLoan hv hb₀ hm hs =>
                exact .mutLoan hv hb₀ hm (hs.trans_raw hD hstep hwτ) hwτ'
            | virtualMutLoan hv hb₀ hm hs =>
                exact .virtualMutLoan hv hb₀ hm (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resLoan hv ha₀ hb₀ hp₀ hc₀ hm hs =>
                exact .resLoan hv ha₀ hb₀ hp₀ hc₀ hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resBorrow hv ha₀ hb₀ hm hf₀ hs =>
                exact .resBorrow hv ha₀ hb₀ hm hf₀ (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResLoan hv hb₀ hm hs =>
                exact .cyclicResLoan hv hb₀ hm (hs.trans_raw hD hstep hwτ) hwτ'
            | activatedResLoan hv ht hd hp₀ hc₀ _ hi =>
                injection ht
                subst_vars
                exact .activatedResLoan rfl rfl (hd.leDead ha) (hp₀.trans hp)
                  (hc₀.trans_raw hD hc (BC.Value.WellFormed.resLoan_iff.mp hwτ).2.2.2.1) hwτ'
                  (ihv hwf.2.2.1 hi (.mutLoan rfl rfl hb hf)
                    (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | resLoanDeadRight ht hd hpc hcf hi =>
                injection ht
                subst_vars
                simp only [BC.Value.WellFormed] at hwt
                refine .resLoanDeadRight rfl (hd.leDead ha) hwt.1
                  (hwt.1.symm.trans hwt.2.1) (.mutLoanRight rfl ?_)
                exact ihF (hΓ.trans (BC.Ctx.Le.kill_self Γ β'))
                  ((hi.loanPayload rfl).mono (BC.Ctx.Le.kill_le hb))
            | deadMutBorrowSkip hv hi =>
                subst hv
                exact .deadMutBorrowSkip rfl (ihv hwf.2.2.2.2.1 hi hstep
                  (by simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowSkip hv hi =>
                subst hv
                exact .deadShrBorrowSkip rfl (ihv hwf.2.2.2.1 hi hstep
                  (by simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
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
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
        | resBorrow hsource htarget ha hb hp hf ihP =>
            intro Γ hΓ h
            replace ha := hΓ.lftLe ha
            replace hb := hΓ.lftLe hb
            replace hp := hp.mono hΓ
            subst hsource
            subst htarget
            have hstep := BC.SharedSubtype.resBorrow rfl rfl ha hb hp hf
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
            cases h with
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD hstep hwτ)
            | lit hv ht => simp at ht
            | var hv ht => cases ht
            | tuple hv ht => cases ht
            | mutBorrow hv ht => cases ht
            | cyclicMutBorrow hv ht => cases ht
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
            | mutLoanRight ht => cases ht
            | shrLoanRight ht => cases ht
            | mutBorrowDeadRight ht => cases ht
            | shrBorrowDeadRight ht => cases ht
            | resLoanDeadRight ht => cases ht
            | mutLoan hv hb₀ hm hs =>
                exact .mutLoan hv hb₀ hm (hs.trans_raw hD hstep hwτ) hwτ'
            | virtualMutLoan hv hb₀ hm hs =>
                exact .virtualMutLoan hv hb₀ hm (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resLoan hv ha₀ hb₀ hp₀ hc₀ hm hs =>
                exact .resLoan hv ha₀ hb₀ hp₀ hc₀ hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resBorrow hv ha₀ hb₀ hm hf₀ hs =>
                exact .resBorrow hv ha₀ hb₀ hm hf₀ (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResLoan hv hb₀ hm hs =>
                exact .cyclicResLoan hv hb₀ hm (hs.trans_raw hD hstep hwτ) hwτ'
            | activatedResBorrow hv ht hi =>
                injection ht
                subst_vars
                exact .activatedResBorrow rfl rfl
                  (ihv hwf.2.1 hi (.mutBorrow rfl rfl hb hf hp)
                    (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resBorrowDeadRight ht hi =>
                injection ht
                subst_vars
                exact .resBorrowDeadRight rfl
                  (keyBorrow ihv hwf hb hf hp hi)
            | deadMutBorrowSkip hv hi =>
                subst hv
                exact .deadMutBorrowSkip rfl (ihv hwf.2.2.2.2.1 hi hstep
                  (by simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowSkip hv hi =>
                subst hv
                exact .deadShrBorrowSkip rfl (ihv hwf.2.2.2.1 hi hstep
                  (by simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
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
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
        | @resLoanActivate Γbase src tgt α β p c f hsource htarget hd hpc hcf =>
            intro Γ hΓ h
            replace hd := hΓ.lftDead hd
            subst hsource
            subst htarget
            have hstep := BC.SharedSubtype.resLoanActivate (Δ := Δ.toBC) (β := β)
              rfl rfl hd hpc hcf
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
            cases h with
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD hstep hwτ)
            | lit hv ht => simp at ht
            | var hv ht => cases ht
            | tuple hv ht => cases ht
            | mutBorrow hv ht => cases ht
            | cyclicMutBorrow hv ht => cases ht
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
            | mutLoanRight ht => cases ht
            | shrLoanRight ht => cases ht
            | mutBorrowDeadRight ht => cases ht
            | shrBorrowDeadRight ht => cases ht
            | resBorrowDeadRight ht => cases ht
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
            | mutLoan hv hb hm hs =>
                exact .mutLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
            | virtualMutLoan hv hb hm hs =>
                exact .virtualMutLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
            | activatedResLoan hv ht hd hp hc _ hi =>
                cases ht
                exact .activatedResLoanSkip hv hi
            | resLoanDeadRight ht hd hpc hcf hi =>
                cases ht
                exact hi
            | deadMutBorrowSkip hv hi =>
                subst hv
                exact .deadMutBorrowSkip rfl (ihv hwf.2.2.2.2.1 hi hstep
                  (by simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowSkip hv hi =>
                subst hv
                exact .deadShrBorrowSkip rfl (ihv hwf.2.2.2.1 hi hstep
                  (by simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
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
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
        | @resBorrowActivate Γbase src tgt α β p f hsource htarget hd =>
            intro Γ hΓ h
            replace hd := hΓ.lftDead hd
            subst hsource
            subst htarget
            have hstep := BC.SharedSubtype.resBorrowActivate (D := D) (Δ := Δ.toBC)
              (β := β) (τ_p := p) (τ_f := f) rfl rfl hd
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
            cases h with
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD hstep hwτ)
            | lit hv ht => simp at ht
            | var hv ht => cases ht
            | tuple hv ht => cases ht
            | mutBorrow hv ht => cases ht
            | cyclicMutBorrow hv ht => cases ht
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
            | mutLoanRight ht => cases ht
            | shrLoanRight ht => cases ht
            | mutBorrowDeadRight ht => cases ht
            | shrBorrowDeadRight ht => cases ht
            | resLoanDeadRight ht => cases ht
            | mutLoan hv hb hm hs =>
                exact .mutLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
            | virtualMutLoan hv hb hm hs =>
                exact .virtualMutLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicMutLoan hv hm hs =>
                exact .cyclicMutLoan hv hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
            | activatedResBorrow hv ht hi =>
                cases ht
                exact .activatedResBorrowSkip hv hi
            | resBorrowDeadRight ht hi =>
                cases ht
                exact hi
            | deadMutBorrowSkip hv hi =>
                subst hv
                exact .deadMutBorrowSkip rfl (ihv hwf.2.2.2.2.1 hi hstep
                  (by simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
            | deadShrBorrowSkip hv hi =>
                subst hv
                exact .deadShrBorrowSkip rfl (ihv hwf.2.2.2.1 hi hstep
                  (by simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega))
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
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi hstep
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi hstep
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
        | mutBorrow hsource htarget hα hpromise hcurrent ihCurrent =>
            intro Γ hΓ h
            replace hα := hΓ.lftLe hα
            replace hcurrent := hcurrent.mono hΓ
            subst hsource
            subst htarget
            rename_i α β τ_p τ'_p τ_c τ'_c
            have hstep := BC.SharedSubtype.mutBorrow rfl rfl hα hpromise hcurrent
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
            cases h with
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD hstep hwτ)
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResBorrow hv ht hb hm hf hc =>
                injection ht
                subst_vars
                exact .cyclicResBorrow rfl rfl (BC.LftLe.trans hα hb) hm
                  (hf.trans hpromise)
                  (hc.trans_raw hD hcurrent (BC.Value.WellFormed.mutBorrow_iff.mp hwτ).2.2) hwτ'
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
            | resBorrowDeadRight ht => simp at ht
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
                  (hinner.trans_raw hD hcurrent
                    (BC.Value.WellFormed.mutBorrow_iff.mp hwτ).2.2) hwτ'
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
                change v_inner.WellFormed D Δ Γwf S Αwf allowDead at hwf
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
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (hinner.trans_raw hD (.mutBorrow rfl rfl hα hpromise hcurrent) hwτ) hwτ'
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (hinner.trans_raw hD (.mutBorrow rfl rfl hα hpromise hcurrent) hwτ) hwτ'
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
                  (hinner.trans_raw hD (.mutBorrow rfl rfl hα hpromise hcurrent) hwτ) hwτ'
            | cyclicMutBorrow hv hτ hαC hpromiseC hinnerC =>
                injection hτ
                subst_vars
                exact .cyclicMutBorrow rfl rfl
                  (BC.LftLe.trans hα hαC)
                  (BC.Compat.trans hpromiseC hpromise)
                  (hinnerC.trans_raw hD hcurrent
                    (BC.Value.WellFormed.mutBorrow_iff.mp hwτ).2.2) hwτ'
        | shrBorrow hsource htarget hα hcurrent ihCurrent =>
            intro Γ hΓ h
            replace hα := hΓ.lftLe hα
            replace hcurrent := hcurrent.mono hΓ
            subst hsource
            subst htarget
            rename_i α β τ_inner τ'_inner
            have hstep := BC.SharedSubtype.shrBorrow rfl rfl hα hcurrent
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
            cases h with
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD hstep hwτ)
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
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
            | resBorrowDeadRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | shrBorrow hv hτ hα₀ hinner =>
                injection hτ
                subst_vars
                exact .shrBorrow rfl rfl (BC.LftLe.trans hα hα₀)
                  (hinner.trans_raw hD hcurrent (BC.Value.WellFormed.shrBorrow_iff.mp hwτ)) hwτ'
            | deadShrBorrow hv hτ hα₀ hinner =>
                injection hτ
                subst_vars
                exact .deadShrBorrow rfl rfl (BC.LftLe.trans hα hα₀)
                  (hinner.trans_raw hD hcurrent (BC.Value.WellFormed.shrBorrow_iff.mp hwτ)) hwτ'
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
                change v_inner.WellFormed D Δ Γwf S Αwf allowDead at hwf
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
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (hinner.trans_raw hD (.shrBorrow rfl rfl hα hcurrent) hwτ) hwτ'
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (hinner.trans_raw hD (.shrBorrow rfl rfl hα hcurrent) hwτ) hwτ'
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
                  (hinner.trans_raw hD (.shrBorrow rfl rfl hα hcurrent) hwτ) hwτ'
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
        | @mutLoan Γbase src tgt α β τ_inner τ'_inner hsource htarget hα hcurrent ihCurrent =>
            intro Γ hΓ h
            replace hα := hΓ.lftLe hα
            replace hcurrent := hcurrent.mono hΓ
            subst hsource
            subst htarget
            have hstep := BC.SharedSubtype.mutLoan rfl rfl hα hcurrent
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
            cases h with
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD hstep hwτ)
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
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
            | resBorrowDeadRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (hinner.trans_raw hD (.mutLoan rfl rfl hα hcurrent) hwτ) hwτ'
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (hinner.trans_raw hD (.mutLoan rfl rfl hα hcurrent) hwτ) hwτ'
            | fakeMutLoan hv hτ hα₀ hinner =>
                injection hτ
                subst_vars
                rename_i α₁ β₀ v_inner τ_source
                change v_inner.WellFormed D Δ Γwf S Αwf allowDead at hwf
                exact .fakeMutLoan rfl rfl (BC.LftLe.trans hα₀ hα)
                  (ihv hwf hinner hcurrent (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | mutLoanRight hτ hinner =>
                injection hτ
                subst_vars
                rename_i α₀ τ_source
                have hctx : BC.Ctx.Le (Γ.kill α₀) (Γ.kill β) :=
                  BC.Ctx.Le.kill_le hα
                exact .mutLoanRight rfl
                  (ihCurrent (BC.Ctx.Le.trans hΓ (BC.Ctx.Le.kill_self Γ β))
                    (hinner.mono hctx))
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
                change v_inner.WellFormed D Δ Γwf S Αwf allowDead at hwf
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
            | shrLoanRight hτ hinner => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (hinner.trans_raw hD (.mutLoan rfl rfl hα hcurrent) hwτ) hwτ'
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
        | shrLoan hsource htarget hcurrent ihCurrent =>
            intro Γ hΓ h
            replace hcurrent := hcurrent.mono hΓ
            subst hsource
            subst htarget
            rename_i α β τ_inner τ'_inner
            have hstep := BC.SharedSubtype.shrLoan (α := α) (β := β) rfl rfl hcurrent
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
            cases h with
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD hstep hwτ)
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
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
            | resBorrowDeadRight ht => simp at ht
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
                  (ihCurrent hΓ hinner)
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
                change v_inner.WellFormed D Δ Γwf S Αwf allowDead at hwf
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
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (hinner.trans_raw hD (.shrLoan rfl rfl hcurrent) hwτ) hwτ'
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (hinner.trans_raw hD (.shrLoan rfl rfl hcurrent) hwτ) hwτ'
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
                  (hinner.trans_raw hD (.shrLoan rfl rfl hcurrent) hwτ) hwτ'
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
        | box hsource htarget hcurrent ihCurrent =>
            intro Γ hΓ h
            replace hcurrent := hcurrent.mono hΓ
            subst hsource
            subst htarget
            rename_i τ_inner τ'_inner
            have hstep := BC.SharedSubtype.box rfl rfl hcurrent
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
            cases h with
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD hstep hwτ)
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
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
            | resBorrowDeadRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | box hv hτ hinner =>
                injection hτ
                subst_vars
                rename_i v_inner τ_source
                change v_inner.WellFormed D Δ Γwf S Αwf allowDead at hwf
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
                change v_inner.WellFormed D Δ Γwf S Αwf allowDead at hwf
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
            | lit hv hτ => simp at hτ
            | tuple hv hτ hlen hcomponents => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (hinner.trans_raw hD (.box rfl rfl hcurrent) hwτ) hwτ'
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (hinner.trans_raw hD (.box rfl rfl hcurrent) hwτ) hwτ'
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
                  (hinner.trans_raw hD (.box rfl rfl hcurrent) hwτ) hwτ'
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
        | @tuple Γbase src tgt τs τs' hsource htarget hlen hcomponents ihComponents =>
            intro Γ hΓ h
            replace hcomponents := fun i hi => (hcomponents i hi).mono hΓ
            subst hsource
            subst htarget
            have htuple : BC.SharedSubtype D Δ.toBC Γ (.tuple τs) (.tuple τs') :=
              .tuple rfl rfl hlen hcomponents
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (htuple.wellFormed_iff hD).mp hwτ
            cases h with
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi htuple (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi htuple (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD htuple hwτ)
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD htuple hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD htuple hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD htuple hwτ) hwτ'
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
            | resBorrowDeadRight ht => simp at ht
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
                change v_inner.WellFormed D Δ Γwf S Αwf allowDead at hwf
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
            | lit hv hτ => simp at hτ
            | mutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | deadMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
            | shrBorrow hv hτ hα₀ hinner => simp at hτ
            | deadShrBorrow hv hτ hα₀ hinner => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (hinner.trans_raw hD htuple hwτ) hwτ'
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (hinner.trans_raw hD htuple hwτ) hwτ'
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
                  (hinner.trans_raw hD htuple hwτ) hwτ'
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
        | @mutLoanDeadLeft Γbase src tgt α_lft τ_source τ_target hsource htarget hdead hcurrent ihCurrent =>
            intro Γ hΓ h
            replace hdead := hΓ.lftDead hdead
            replace hcurrent := hcurrent.mono hΓ
            subst hsource
            subst htarget
            have houter := BC.SharedSubtype.mutLoanDeadLeft rfl rfl hdead hcurrent
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (houter.wellFormed_iff hD).mp hwτ
            cases h with
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi houter (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi houter (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD houter hwτ)
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD houter hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD houter hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD houter hwτ) hwτ'
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi houter
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi houter
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowDeadRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (hinner.trans_raw hD houter hwτ) hwτ'
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (hinner.trans_raw hD houter hwτ) hwτ'
            | fakeMutLoan hv hτ hα₀ hinner =>
                injection hτ
                subst_vars
                rename_i α₀ v_inner τ_source
                change v_inner.WellFormed D Δ Γwf S Αwf allowDead at hwf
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
                    exact ihCurrent hΓ hinner
                | some α₀ =>
                    have hkill := BC.Ctx.Le.kill_self Γ (some α₀)
                    have hback := BC.Ctx.Le.kill_dead_reverse hdead
                    exact (ihCurrent (hΓ.trans hkill) hinner).mono hback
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
                change v_inner.WellFormed D Δ Γwf S Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner houter (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner houter (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner houter (by
                    simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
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
            | shrLoanRight hτ hinner => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (hinner.trans_raw hD houter hwτ) hwτ'
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
        | @shrLoanLeft Γbase src tgt α_lft τ_source τ_target hsource htarget hcurrent ihCurrent =>
            intro Γ hΓ h
            replace hcurrent := hcurrent.mono hΓ
            subst hsource
            subst htarget
            have houter := BC.SharedSubtype.shrLoanLeft (α := α_lft) rfl rfl hcurrent
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (houter.wellFormed_iff hD).mp hwτ
            cases h with
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi houter (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi houter (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD houter hwτ)
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD houter hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD houter hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD houter hwτ) hwτ'
            | cyclicResBorrow hv ht => simp at ht
            | activatedResLoan hv ht => simp at ht
            | activatedResBorrow hv ht => simp at ht
            | activatedResLoanSkip hv hi =>
                subst hv
                exact .activatedResLoanSkip rfl (ihv hwf.2.2.1 hi houter
                  (by simp only [Value.activatedResLoan.sizeOf_spec]; omega))
            | activatedResBorrowSkip hv hi =>
                subst hv
                exact .activatedResBorrowSkip rfl (ihv hwf.2.1 hi houter
                  (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega))
            | resLoanDeadRight ht => simp at ht
            | resBorrowDeadRight ht => simp at ht
            | var hv hτ hcontains => simp at hτ
            | mutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .mutLoan rfl hα₀ hmem
                  (hinner.trans_raw hD houter hwτ) hwτ'
            | virtualMutLoan hv hα₀ hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl hα₀ hmem
                  (hinner.trans_raw hD houter hwτ) hwτ'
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
                exact ihCurrent hΓ hinner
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
                change v_inner.WellFormed D Δ Γwf S Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner houter (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i ℓ α₀ v_inner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner houter (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner houter (by
                    simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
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
            | mutLoanRight hτ hinner => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat => simp at hτ
            | adt hv hτ => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (hinner.trans_raw hD houter hwτ) hwτ'
            | cyclicMutBorrow hv hτ hα₀ hpromise hinner => simp at hτ
        | adt hsource htarget hdB hlenα hlft hlenτ hargs ihArgs =>
            intro Γ hΓ h
            replace hlft := fun i hi => (hlft i hi).mono hΓ
            replace hargs := fun i hi => (hargs i hi).mono hΓ
            subst hsource
            subst htarget
            have hstep := BC.SharedSubtype.adt rfl rfl hdB hlenα hlft hlenτ hargs
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
            cases h with
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD hstep hwτ)
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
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
            | resBorrowDeadRight ht => simp at ht
            | adt hv hτ hdV hlenαV hlenτV hcompat hm hfieldTypes hlen hfields =>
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
                have hwfCur := SharedSubtypeVT.wellFormed hD hwf
                  (.adt rfl rfl hdV hlenαV hlenτV hcompat hm rfl hlen hfields)
                obtain rfl := hdB.unique hdV
                have hstep := BC.SharedSubtype.adt rfl rfl hdB hlenα hlft hlenτ hargs
                have hwfTgt := (hstep.wellFormed_iff hD).mp hwfCur
                obtain ⟨⟨_, hdCur, _, hlenTVcur⟩, hargsCur⟩ :=
                  BC.Value.WellFormed.adt_iff.mp hwfCur
                obtain rfl := hdB.unique hdCur
                obtain ⟨⟨_, hdTgt, hlenLftTgt, hlenTVtgt⟩, hargsTgt⟩ :=
                  BC.Value.WellFormed.adt_iff.mp hwfTgt
                obtain rfl := hdB.unique hdTgt
                have hok : BC.SubstWfOk D _ Δ.toBC _ _ :=
                  ⟨hD, hlenTVcur, hlenTVtgt, hargsCur, hargsTgt, by
                    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
                    simp only [List.getElem_map]
                    exact (hargs j (by simpa using hj)).toShape⟩
                refine .adt rfl rfl hdB hlenLftTgt.symm (hlenτV.trans hlenτ)
                  (fun j hj => (hcompat j hj).trans
                    (BC.Compat.ofShape (hargsCur _ (List.getElem_mem (by omega)))
                      (hargsTgt _ (List.getElem_mem (by omega)))
                      (hargs j (by omega)).toShape))
                  hm rfl (by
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
                change vinner.WellFormed D Δ Γwf S Αwf allowDead at hwf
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
                  (hinner.trans_raw hD (.adt rfl rfl hdB hlenα hlft hlenτ hargs) hwτ) hwτ'
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (hinner.trans_raw hD (.adt rfl rfl hdB hlenα hlft hlenτ hargs) hwτ) hwτ'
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
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat => simp at hτ
            | cons hv hτ hcompat hlen hfields => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (hinner.trans_raw hD (.adt rfl rfl hdB hlenα hlft hlenτ hargs) hwτ) hwτ'
            | cyclicMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
        | cons hsource htarget hlenτ hargs hlenυ hfields ihFields =>
            intro Γ hΓ h
            replace hfields := fun i hi => (hfields i hi).mono hΓ
            subst hsource
            subst htarget
            rename_i T m τs τs' υs υs'
            have hstep := BC.SharedSubtype.cons (T := T) (n := m)
              rfl rfl hlenτ hargs hlenυ hfields
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
            cases h with
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD hstep hwτ)
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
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
            | resBorrowDeadRight ht => simp at ht
            | cons hv hτ hlenτV hcompat hlenv hfieldsv =>
                injection hτ
                subst_vars
                refine .cons rfl rfl (hlenτV.trans hlenτ)
                  (fun j hj => (hcompat j hj).trans (hargs j (by omega)))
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
                  (ihv hwf.2.2.2.2.1 hinner (.cons rfl rfl hlenτ hargs hlenυ hfields) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ihv hwf.2.2.2.1 hinner (.cons rfl rfl hlenτ hargs hlenυ hfields) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (.cons rfl rfl hlenτ hargs hlenυ hfields) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf S Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (.cons rfl rfl hlenτ hargs hlenυ hfields) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (.cons rfl rfl hlenτ hargs hlenυ hfields) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (.cons rfl rfl hlenτ hargs hlenυ hfields) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem
                  (hinner.trans_raw hD (.cons rfl rfl hlenτ hargs hlenυ hfields) hwτ) hwτ'
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (hinner.trans_raw hD (.cons rfl rfl hlenτ hargs hlenυ hfields) hwτ) hwτ'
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
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat => simp at hτ
            | adt hv hτ => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (hinner.trans_raw hD (.cons rfl rfl hlenτ hargs hlenυ hfields) hwτ) hwτ'
            | cyclicMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
        | consAdt hsource htarget hdB hlenα hlenτ hargs hnidx hfieldTypes hlenυ hfields ihFields =>
            intro Γ hΓ h
            replace hfields := fun i hi => (hfields i hi).mono hΓ
            subst hsource
            subst htarget
            have hstep := BC.SharedSubtype.consAdt rfl rfl hdB hlenα hlenτ hargs
              hnidx hfieldTypes hlenυ hfields
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
            cases h with
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD hstep hwτ)
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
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
            | resBorrowDeadRight ht => simp at ht
            | cons hv hτ hlenτV hcompat hlenv hfieldsv =>
                /- Compose the field steps via `ihv` on strictly smaller values;
                   compose annotation compatibility separately. -/
                injection hτ
                subst_vars
                refine .adt rfl rfl hdB hlenα (hlenτV.trans hlenτ)
                  (fun j hj => (hcompat j hj).trans (hargs j (by omega)))
                  hnidx rfl (by omega) (fun k hk hk' => ?_)
                refine ihv (Values.WellFormed.get hwf.2.1 k hk)
                  (hfieldsv k hk) (hfields k (by omega)) ?_
                have hvlt := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.adt.sizeOf_spec]
                omega
            | deadMutBorrowSkip hv hinner =>
                subst_vars
                exact .deadMutBorrowSkip rfl
                  (ihv hwf.2.2.2.2.1 hinner (.consAdt rfl rfl hdB hlenα hlenτ hargs hnidx rfl hlenυ hfields) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ihv hwf.2.2.2.1 hinner (.consAdt rfl rfl hdB hlenα hlenτ hargs hnidx rfl hlenυ hfields) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (.consAdt rfl rfl hdB hlenα hlenτ hargs hnidx rfl hlenυ hfields) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf S Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (.consAdt rfl rfl hdB hlenα hlenτ hargs hnidx rfl hlenυ hfields) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (.consAdt rfl rfl hdB hlenα hlenτ hargs hnidx rfl hlenυ hfields) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (.consAdt rfl rfl hdB hlenα hlenτ hargs hnidx rfl hlenυ hfields) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem
                  (hinner.trans_raw hD
                    (.consAdt rfl rfl hdB hlenα hlenτ hargs hnidx hfieldTypes hlenυ hfields)
                    hwτ) hwτ'
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (hinner.trans_raw hD
                    (.consAdt rfl rfl hdB hlenα hlenτ hargs hnidx hfieldTypes hlenυ hfields)
                    hwτ) hwτ'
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
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat => simp at hτ
            | adt hv hτ => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (hinner.trans_raw hD
                    (.consAdt rfl rfl hdB hlenα hlenτ hargs hnidx hfieldTypes hlenυ hfields)
                    hwτ) hwτ'
            | cyclicMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
        | adtStruct hsource htarget hdB hlenα hone hlenτ hargs hfieldTypes hlenυ hfields ihFields =>
            intro Γ hΓ h
            replace hfields := fun i hi => (hfields i hi).mono hΓ
            subst hsource
            subst htarget
            have hstep := BC.SharedSubtype.adtStruct rfl rfl hdB hlenα hone hlenτ
              hargs hfieldTypes hlenυ hfields
            have hwτ := h.wellFormed hD hwf
            have hwτ' := (hstep.wellFormed_iff hD).mp hwτ
            cases h with
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
            | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
                cases ht
            | ifThenElseKnownElim hv hg hi =>
                subst v
                exact .ifThenElseKnownElim rfl hg
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
            | ifThenElseElim hv hi ht =>
                subst v
                exact .ifThenElseElim rfl
                  (ihv hwf.1 hi hstep (by simp only [Value.ifThenElse.sizeOf_spec]; omega))
                  (ht.trans_raw hD hstep hwτ)
            | resLoan hv ha hb hp hc hm hs =>
                exact .resLoan hv ha hb hp hc hm (hs.trans_raw hD hstep hwτ) hwτ'
            | resBorrow hv ha hb hm hf hs =>
                exact .resBorrow hv ha hb hm hf (hs.trans_raw hD hstep hwτ) hwτ'
            | cyclicResLoan hv hb hm hs =>
                exact .cyclicResLoan hv hb hm (hs.trans_raw hD hstep hwτ) hwτ'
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
            | resBorrowDeadRight ht => simp at ht
            | adt hv hτ hdV hlenαV hlenτV hcompatv hmv hfieldTypesv hlenv hfieldsv =>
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
                refine .cons rfl rfl (hlenτV.trans hlenτ)
                  (fun j hj => (hcompatv j hj).trans (hargs j (by omega)))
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
                  (ihv hwf.2.2.2.2.1 hinner (.adtStruct rfl rfl hdB hlenα hone hlenτ hargs rfl hlenυ hfields) (by
                      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | deadShrBorrowSkip hv hinner =>
                subst_vars
                exact .deadShrBorrowSkip rfl
                  (ihv hwf.2.2.2.1 hinner (.adtStruct rfl rfl hdB hlenα hone hlenτ hargs rfl hlenυ hfields) (by
                      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | virtualMutLoanSkip hv hinner =>
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (ihv hwf.1 hinner (.adtStruct rfl rfl hdB hlenα hone hlenτ hargs rfl hlenυ hfields) (by
                      simp only [Value.virtualMutLoan.sizeOf_spec]
                      omega))
            | fakeMutLoanSkip hv hinner =>
                subst_vars
                rename_i a0 tsrc vinner
                change vinner.WellFormed D Δ Γwf S Αwf allowDead at hwf
                exact .fakeMutLoanSkip rfl
                  (ihv hwf hinner (.adtStruct rfl rfl hdB hlenα hone hlenτ hargs rfl hlenυ hfields) (by
                      simp only [Value.fakeMutLoan.sizeOf_spec]
                      omega))
            | shrLoanLeft hv hinner =>
                subst_vars
                rename_i l0 a0 vinner
                obtain ⟨-, hwf⟩ := hwf
                exact .shrLoanLeft rfl
                  (ihv hwf hinner (.adtStruct rfl rfl hdB hlenα hone hlenτ hargs rfl hlenυ hfields) (by
                      simp only [Value.shrLoan.sizeOf_spec]
                      omega))
            | botEnter hv hinner =>
                subst_vars
                exact .botEnter rfl
                  (ihv hwf.2.2.1 hinner (.adtStruct rfl rfl hdB hlenα hone hlenτ hargs rfl hlenυ hfields) (by
                      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
                      omega))
            | mutLoan hv ha0 hmem hinner =>
                subst hv
                exact .mutLoan rfl ha0 hmem
                  (hinner.trans_raw hD
                    (.adtStruct rfl rfl hdB hlenα hone hlenτ hargs hfieldTypes hlenυ hfields)
                    hwτ) hwτ'
            | virtualMutLoan hv ha0 hmem hinner =>
                subst hv
                exact .virtualMutLoan rfl ha0 hmem
                  (hinner.trans_raw hD
                    (.adtStruct rfl rfl hdB hlenα hone hlenτ hargs hfieldTypes hlenυ hfields)
                    hwτ) hwτ'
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
            | mutLoanRight hτ hinner => simp at hτ
            | shrLoanRight hτ hinner => simp at hτ
            | mutBorrowDeadRight hτ hdead hcompat => simp at hτ
            | shrBorrowDeadRight hτ hdead hcompat => simp at hτ
            | cons hv hτ hcompat hlen hfieldsv => simp at hτ
            | cyclicMutLoan hv hmem hinner =>
                subst hv
                exact .cyclicMutLoan rfl hmem
                  (hinner.trans_raw hD
                    (.adtStruct rfl rfl hdB hlenα hone hlenτ hargs hfieldTypes hlenυ hfields)
                    hwτ) hwτ'
            | cyclicMutBorrow hv hτ ha0 hpromise hinner => simp at hτ
  have key : ∀ N, ∀ {Γ Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
      {v : Value} {τ τ' : BC.Value},
      v.WellFormed D Δ Γwf S Αwf allowDead →
      SharedSubtypeVT D Δ Γ S v τ →
      BC.SharedSubtype D Δ.toBC Γ τ τ' →
      sizeOf v < N →
      SharedSubtypeVT D Δ Γ S v τ' := by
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
theorem Value.WellFormed.shared_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ Γ S Α allowDead) :
    SharedSubtypeVT D Δ Γ S v v.toBC := by
  have key : ∀ n, ∀ {Α : BC.LftSet} {v : Value}, v.WellFormed D Δ Γ S Α allowDead →
      sizeOf v < n → SharedSubtypeVT D Δ Γ S v v.toBC := by
    intro n
    induction n with
    | zero =>
        intro Α v hwf hsize
        omega
    | succ n ih =>
        intro Α v hwf hsize
        have hwτ := hwf.toBC
        cases v with
        | lit q lv =>
            have hscalar : BC.SharedSubtype D Δ.toBC Γ
                (.lit (.val lv.lit)) (.lit lv.toBC) := by
              obtain ⟨transparent, lit⟩ := lv
              cases transparent with
              | false => exact .literalValue rfl rfl
              | true => exact .refl rfl
            cases q with
            | none => exact .lit rfl (by simp only [Value.toBC]) (.of_lit hscalar)
            | some tag =>
                obtain ⟨s, visible⟩ := tag
                cases visible with
                | false =>
                    exact .symbolicElim rfl (by simp only [Value.toBC])
                      (.lit rfl rfl (.of_lit hscalar))
                | true =>
                    exact .symbolicSubtype rfl (by simp only [Value.toBC])
                      (.lit rfl rfl (.of_lit hscalar))
        | ifThenElse s b v τ =>
            have hinner := ih hwf.1 (by simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega)
            cases b with
            | false =>
                exact .ifThenElseFalse rfl (by simp [Value.toBC]) (.refl rfl) hinner
                  (by simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte] using hwτ)
            | true =>
                exact .ifThenElseTrue rfl (by simp [Value.toBC]) hinner (.refl rfl)
                  (by simpa only [Value.toBC, ↓reduceIte] using hwτ)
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
                  (.of_sharedSubtype_target hD
                    (.mutLoanDeadLeft rfl (by simp only [Value.toBC])
                      (hwf.2.1 rfl)
                      (BC.SharedSubtype.refl (Δ := Δ.toBC) rfl))
                    (by simpa only [Value.toBC] using hwτ))
                  (by simpa only [Value.toBC] using hwτ)
            | true =>
                exact .mutLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                  (.refl (by simp only [Value.toBC]))
                  (by simpa only [Value.toBC] using hwτ)
        | mutBorrow ℓ α₀ α τ_p v =>
            exact .mutBorrow rfl (by simp only [Value.toBC])
              hwf.1 (BC.Compat.refl rfl)
              (ih hwf.2.2.1 (by simp_all; omega))
        | deadMutBorrow α τ_p τ_c v_inner =>
            exact .deadMutBorrow rfl (by simp only [Value.toBC])
              (BC.LftLe.refl rfl)
              (BC.Compat.refl rfl) (.refl rfl)
                  (by simpa only [Value.toBC] using hwτ)
        | cyclicMutBorrow ℓ β τ_p τ_c v =>
            /- A cyclic mutable borrow is a dead borrow, so the shared view is
               reflexive on its stored lifetime and its two stored types. -/
            exact .cyclicMutBorrow rfl (by simp only [Value.toBC])
              (BC.LftLe.refl rfl)
              (BC.Compat.refl rfl) (.refl rfl)
                  (by simpa only [Value.toBC] using hwτ)
        | cyclicMutLoan vis ℓ α τ_f τs =>
            cases vis with
            | false =>
                exact .cyclicMutLoan rfl
                  (latestFuture_mem τ_f τs)
                  (.of_sharedSubtype_target hD
                    (.mutLoanDeadLeft rfl (by simp only [Value.toBC])
                      (hwf.1 rfl)
                      (BC.SharedSubtype.refl (Δ := Δ.toBC) rfl))
                    (by simpa only [Value.toBC] using hwτ))
                  (by simpa only [Value.toBC] using hwτ)
            | true =>
                exact .cyclicMutLoan (β := α) rfl
                  (latestFuture_mem τ_f τs) (.refl (by simp only [Value.toBC]))
                  (by simpa only [Value.toBC] using hwτ)
        | virtualMutLoan α₀ α v τ_f τs =>
            exact .virtualMutLoan rfl hwf.2.1
              (latestFuture_mem τ_f τs) (.refl (by simp only [Value.toBC]))
                  (by simpa only [Value.toBC] using hwτ)
        | fakeMutLoan α v =>
            exact .fakeMutLoan rfl (by simp only [Value.toBC])
              (BC.LftLe.refl rfl)
              (ih hwf (by
                simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                omega))
        | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
            have hsource := hwf
            obtain ⟨hα, hβ, hab, hc, hcp, hpf, hs, hh, hvis, hwp, hwf, hts⟩ := hwf
            have hview := ih hc (by
              simp only [Value.resLoan.sizeOf_spec] at hsize
              omega)
            have hwlatest : (latestFuture τ_f τs).WellFormed D Δ.toBC := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
              · rw [he]
                exact hwf
              · exact hts _ hm
            cases res with
            | true =>
                exact .resLoan rfl hα hβ (.refl rfl) hview
                  (latestFuture_mem τ_f τs) (.refl (by simp only [Value.toBC]))
                  (by simpa only [Value.toBC] using hwτ)
            | false =>
                cases vis with
                | false =>
                    simpa only [Value.toBC] using
                      SharedSubtypeVT.resLoan_hidden_future hD hsource (hvis rfl)
                        (latestFuture_mem τ_f τs) (BC.SharedSubtype.refl rfl)
                | true =>
                    have hcf := BC.Compat.ofShape hc.toBC hwlatest
                      (hcp.toShape.trans (hpf.toShape.trans hs.latestFuture_shape.symm))
                    exact .resLoan rfl hα hβ (.refl rfl) hview
                      (latestFuture_mem τ_f τs)
                      (.of_sharedSubtype_target hD
                        (.resLoanActivate rfl (by simp only [Value.toBC])
                          (hh rfl).1 hcp.symm hcf) (by simpa only [Value.toBC] using hwτ))
                      (by simpa only [Value.toBC] using hwτ)
        | resBorrow res_b ℓ α₀ α τ_p τs β₀ β τ_f =>
            cases res_b with
            | false =>
                simpa only [Value.toBC] using SharedSubtypeVT.resBorrow_mutable_view hwf
            | true =>
                exact .resBorrow rfl hwf.1 hwf.2.1 (latestFuture_mem τ_p τs)
                  (.refl rfl) (.refl (by simp only [Value.toBC]))
                  (by simpa only [Value.toBC] using hwτ)
        | cyclicResLoan vis ℓ β₀ β τ_f τs v_c =>
            cases vis with
            | true =>
                exact .cyclicResLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                  (.refl (by simp only [Value.toBC]))
                  (by simpa only [Value.toBC] using hwτ)
            | false =>
                exact .cyclicResLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                  (.of_sharedSubtype_target hD
                    (.mutLoanDeadLeft rfl (by simp only [Value.toBC])
                      (hwf.2.1 rfl) (.refl rfl)) (by simpa only [Value.toBC] using hwτ))
                  (by simpa only [Value.toBC] using hwτ)
        | cyclicResBorrow ℓ β₀ β τ_f τ_p τs =>
            exact .cyclicResBorrow rfl (by simp only [Value.toBC]) hwf.1
              (latestFuture_mem τ_p τs) (.refl rfl) (.refl rfl)
              (by simpa only [Value.toBC] using hwτ)
        | activatedResLoan α τ_p τ_c β τ_f v_l =>
            have hi := ih hwf.2.2.1 (by
              simp only [Value.activatedResLoan.sizeOf_spec] at hsize
              omega)
            exact .activatedResLoan rfl (by simp only [Value.toBC]) hwf.1
              (.refl rfl) (.refl rfl)
              (by simpa only [Value.toBC] using hwτ)
              (SharedSubtypeVT.trans hD hwf.2.2.1 hi
                (hwf.2.2.2.toShared hD hwf.2.2.1.toBC))
        | activatedResBorrow α τ_p β τ_f v_b =>
            have hi := ih hwf.2.1 (by
              simp only [Value.activatedResBorrow.sizeOf_spec] at hsize
              omega)
            exact .activatedResBorrow (α' := α) rfl (by simp only [Value.toBC])
              (SharedSubtypeVT.trans hD hwf.2.1 hi
                (hwf.2.2.toShared hD hwf.2.1.toBC))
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
        | shrBorrow ℓ P α₀ τ₀ α τ =>
            exact .shrBorrow rfl (by simp only [Value.toBC]) hwf.1 hwf.2.1
              (by simpa only [Value.toBC] using hwτ)
        | deadShrBorrow α τ v_inner =>
            exact .deadShrBorrow rfl (by simp only [Value.toBC])
              (BC.LftLe.refl rfl) (.refl rfl)
              (by simpa only [Value.toBC] using hwτ)
        | box v =>
            exact .box rfl (by simp only [Value.toBC]) (ih hwf (by
              simp only [Value.box.sizeOf_spec] at hsize
              omega))
        | bot v τ =>
            exact .botBot rfl (by simp only [Value.toBC]) (BC.Compat.refl rfl)
        | adt T m cons αs τs vs =>
            obtain ⟨⟨T_d, hd, hshape, hlenα, _, hnlt, hfield_clause⟩, hvs, hwfa⟩ := hwf
            have hfields : ∀ k (hk : k < vs.length),
                SharedSubtypeVT D Δ Γ S vs[k] vs[k].toBC := by
              intro k hk
              refine ih (Values.WellFormed.get hvs k hk) ?_
              have hcomponent := Values.getElem_sizeOf_lt vs k hk
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            cases cons with
            | true =>
                refine .cons (μs := vs.map Value.toBC)
                  rfl (by simp only [Value.toBC]) rfl (fun _ _ => BC.Compat.refl rfl)
                  (by simp) (fun k hk => ?_)
                simpa only [List.getElem_map] using hfields k hk
            | false =>
                have hsome : ∃ lfts, αs = some lfts := by
                  cases αs with
                  | none => simp at hshape
                  | some lfts => exact ⟨lfts, rfl⟩
                obtain ⟨lfts, rfl⟩ := hsome
                simp only [Option.getD_some] at hfield_clause
                obtain ⟨hlen, _, hhas⟩ := hfield_clause _ rfl
                refine .adt rfl (by simp only [Value.toBC]) hd
                  (hlenα lfts rfl) rfl (fun _ _ => BC.Compat.refl rfl)
                  hnlt rfl hlen (fun k hk hk' => ?_)
                /- `SharedSubtype-Adt`'s field premise `vs[k] ≤ˢ (fieldTypes m ᾱ τ̄)[k]`
                   follows by `SharedSubtypeVT.trans`: `ih` gives `vs[k] ≤ˢ vs[k].toBC`,
                   and `Value.WellFormed`'s `HasType` (`¬cons`) clause gives
                   `vs[k].toBC ≤ (fieldTypes m ᾱ τ̄)[k]` (`BC.Subtype`), which
                   `BC.Subtype.toShared` turns into a `BC.SharedSubtype` step. -/
                have hwfk := Values.WellFormed.get hvs k hk
                have hsub' : BC.Subtype D Δ.toBC Γ Α vs[k].toBC
                    (T_d.fieldTypes m lfts τs)[k] :=
                  hhas trivial k hk hk'
                exact SharedSubtypeVT.trans hD hwfk (hfields k hk)
                  (hsub'.toShared hD hwfk.toBC)
  exact key (sizeOf v + 1) hwf (Nat.lt_succ_self _)


/-- Proof-only: every conditional physically inside `v` records the branch that
    the symbol facts `S` select. For an environment value this follows from
    `Env.WellFormed.guardFacts` along `EnvRead.append`. -/
def Value.GuardsKnown (S : SymbolFacts) (v : Value) : Prop :=
  ∀ {π : PathElems} {s : SymbolId} {b : Bool} {v' : Value} {τ : BC.Value},
    Read v π (.ifThenElse s b v' τ) → S.guard s = some b

end BorrowCheck.LLBCA

end
