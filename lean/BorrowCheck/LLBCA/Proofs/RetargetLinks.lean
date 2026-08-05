import BorrowCheck.LLBCA.Proofs.RetargetComplete

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

def Value.MutLoanUnique (v : Value) : Prop :=
  ∀ {Q Q' : BC.PathElems} {ℓ : LoanId}
    {α_s α α'_s α' : Lifetime} {τ_s τ_f τ'_s τ'_f : BC.Value},
    Read v Q (.mutLoan ℓ α_s α τ_s τ_f) →
    Read v Q' (.mutLoan ℓ α'_s α' τ'_s τ'_f) →
    Q' = Q

def Value.MutBorrowUnique (v : Value) : Prop :=
  ∀ {Q Q' : BC.PathElems} {ℓ : LoanId}
    {α α' : Lifetime} {τ_p τ'_p : BC.Value} {v_c v'_c : Value},
    Read v Q (.mutBorrow ℓ α τ_p v_c) →
    Read v Q' (.mutBorrow ℓ α' τ'_p v'_c) →
    Q' = Q

def Value.SharedLoanUnique (v : Value) : Prop :=
  ∀ {Q Q' : BC.PathElems} {ℓ : LoanId}
    {α α' : Lifetime} {v_inner v'_inner : Value},
    Read v Q (.shrLoan ℓ α v_inner) →
    Read v Q' (.shrLoan ℓ α' v'_inner) →
    Q' = Q

theorem Subtype.mutLoanOrigin {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {α_s β : Lifetime}
    {τ'_s τ'_f : BC.Value}
    (hread : Read v' Q (.mutLoan ℓ α_s β τ'_s τ'_f)) :
    ∃ Q₀ α τ_s τ_f,
      Read v Q₀ (.mutLoan ℓ α_s α τ_s τ_f) ∧
      BC.LftLe Γ α β ∧
      EqSharedSubtype Γ τ_s τ'_s ∧
      BC.Subtype Γ τ_f τ'_f := by
  -- TEMPORARY BLOCKER: recursive reads below a VML carry evidence in `Γ.kill β`,
  -- while this legacy interface requires outer-context evidence.
  sorry
/-
  revert Q α_s β τ'_s τ'_f
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below Q α_s β τ'_s τ'_f hread
  cases below with
  | refl hv =>
      subst hv
      exact ⟨Q, β, τ'_s, τ'_f, hread, BC.LftLe.refl rfl,
        EqSharedSubtype.refl rfl, BC.Subtype.refl rfl⟩
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefMutBorrow _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ_s0, τ_f0, hr₀, hle₀, heq₀, hfuture₀⟩ :=
            ih hr
          exact ⟨.deref :: Q₀, α₀, τ_s0, τ_f0,
            Read.derefMutBorrow rfl rfl hr₀, hle₀, heq₀, hfuture₀⟩
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      cases hread with
      | base hQ he =>
          subst hQ
          injection he with hℓ hαs hβ hτs hτf
          subst_vars
          exact ⟨[], _, _, _, Read.base rfl rfl, hle, heq, hfuture⟩
      | _ => simp_all
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ_s0, τ_f0, hr₀, hle₀, heq₀, hfuture₀⟩ :=
            ih hr
          exact ⟨.loan :: Q₀, α₀, τ_s0, τ_f0,
            Read.virtualMutLoan rfl rfl hr₀, hle₀, heq₀, hfuture₀⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ_s0, τ_f0, hr₀, hle₀, heq₀, hfuture₀⟩ :=
            ih hr
          exact ⟨.loan :: Q₀, α₀, τ_s0, τ_f0,
            Read.shrLoan rfl rfl hr₀, hle₀, heq₀, hfuture₀⟩
      | _ => simp_all
  | box hv hv' hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ_s0, τ_f0, hr₀, hle₀, heq₀, hfuture₀⟩ :=
            ih hr
          exact ⟨.deref :: Q₀, α₀, τ_s0, τ_f0,
            Read.derefBox rfl rfl hr₀, hle₀, heq₀, hfuture₀⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      cases hread with
      | fieldFst _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ_s0, τ_f0, hr₀, hle₀, heq₀, hfuture₀⟩ :=
            ih₁ hr
          exact ⟨.fst :: Q₀, α₀, τ_s0, τ_f0,
            Read.fieldFst rfl rfl hr₀, hle₀, heq₀, hfuture₀⟩
      | fieldSnd _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ_s0, τ_f0, hr₀, hle₀, heq₀, hfuture₀⟩ :=
            ih₂ hr
          exact ⟨.snd :: Q₀, α₀, τ_s0, τ_f0,
            Read.fieldSnd rfl rfl hr₀, hle₀, heq₀, hfuture₀⟩
      | _ => simp_all
  | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotSameValue hv hv' hc hto hcompat =>
      subst v; subst v'
      cases hread with
      | bot _ _ hr =>
          simp_all
          exact ⟨_, β, τ'_s, τ'_f, Read.bot rfl rfl hr,
            BC.LftLe.refl rfl, EqSharedSubtype.refl rfl,
            BC.Subtype.refl rfl⟩
      | _ => simp_all
  | botBotValue hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ_s0, τ_f0, hr₀, hle₀, heq₀, hfuture₀⟩ :=
            ih hr
          exact ⟨.bot :: Q₀, α₀, τ_s0, τ_f0,
            Read.bot rfl rfl hr₀, hle₀, heq₀, hfuture₀⟩
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | shrLoanRight hv hv' hfresh hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
-/

theorem Subtype.mutBorrowOrigin {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {β : Lifetime}
    {τ'_p : BC.Value} {v'_c : Value}
    (hread : Read v' Q (.mutBorrow ℓ β τ'_p v'_c)) :
    ∃ Q₀ α τ_p v_c,
      Read v Q₀ (.mutBorrow ℓ α τ_p v_c) ∧
      BC.LftGe Γ α β ∧ BC.Subtype Γ τ'_p τ_p ∧
      Subtype Γ Ω Λ v_c v'_c := by
  -- TEMPORARY BLOCKER: nested mutable-borrow origins need the active killed context.
  sorry
/-
  revert Q β τ'_p v'_c
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below Q β τ'_p v'_c hread
  cases below with
  | refl hv =>
      subst hv
      exact ⟨Q, β, τ'_p, v'_c, hread, BC.LftLe.refl rfl,
        BC.Subtype.refl rfl, Subtype.refl rfl⟩
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      cases hread with
      | base hQ he =>
          subst hQ
          injection he with hℓ hβ hp' hc'
          subst hℓ; subst hβ; subst hp'; subst hc'
          exact ⟨[], _, _, _, Read.base rfl rfl, hle, hp, hcur⟩
      | derefMutBorrow _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih hr
          exact ⟨.deref :: Q₀, α₀, τ₀, v₀,
            Read.derefMutBorrow rfl rfl hr₀, hle₀, hp₀, hs₀⟩
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih hr
          exact ⟨.loan :: Q₀, α₀, τ₀, v₀,
            Read.virtualMutLoan rfl rfl hr₀, hle₀, hp₀, hs₀⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih hr
          exact ⟨.loan :: Q₀, α₀, τ₀, v₀,
            Read.shrLoan rfl rfl hr₀, hle₀, hp₀, hs₀⟩
      | _ => simp_all
  | box hv hv' hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih hr
          exact ⟨.deref :: Q₀, α₀, τ₀, v₀,
            Read.derefBox rfl rfl hr₀, hle₀, hp₀, hs₀⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      cases hread with
      | fieldFst _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih₁ hr
          exact ⟨.fst :: Q₀, α₀, τ₀, v₀,
            Read.fieldFst rfl rfl hr₀, hle₀, hp₀, hs₀⟩
      | fieldSnd _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih₂ hr
          exact ⟨.snd :: Q₀, α₀, τ₀, v₀,
            Read.fieldSnd rfl rfl hr₀, hle₀, hp₀,
            hs₀.anti Finset.subset_union_left⟩
      | _ => simp_all
  | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotSameValue hv hv' hc hto hcompat =>
      subst v; subst v'
      cases hread with
      | bot _ _ hr =>
          simp_all
          exact ⟨_, β, τ'_p, v'_c, Read.bot rfl rfl hr,
            BC.LftLe.refl rfl, BC.Subtype.refl rfl,
            Subtype.refl rfl⟩
      | _ => simp_all
  | botBotValue hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih hr
          exact ⟨.bot :: Q₀, α₀, τ₀, v₀,
            Read.bot rfl rfl hr₀, hle₀, hp₀, hs₀⟩
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | shrLoanRight hv hv' hfresh hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih hr
          exact ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀,
            hs₀.anti (Finset.subset_insert _ _)⟩
      | _ => simp_all
-/

theorem Subtype.mutLoanTarget {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {α_s α : Lifetime}
    {τ_s τ_f : BC.Value}
    (hread : Read v Q (.mutLoan ℓ α_s α τ_s τ_f)) :
    ∃ Q' β τ'_s τ'_f,
      Read v' Q' (.mutLoan ℓ α_s β τ'_s τ'_f) ∧
      BC.LftLe Γ α β ∧
      EqSharedSubtype Γ τ_s τ'_s ∧
      BC.Subtype Γ τ_f τ'_f := by
  -- TEMPORARY BLOCKER: nested mutable-loan targets need the active killed context.
  sorry
/-
  revert Q α_s α τ_s τ_f
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below Q α_s α τ_s τ_f hread
  cases below with
  | refl hv =>
      subst hv
      exact ⟨Q, α, τ_s, τ_f, hread, BC.LftLe.refl rfl,
        EqSharedSubtype.refl rfl, BC.Subtype.refl rfl⟩
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefMutBorrow _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hr
          exact ⟨.deref :: Q', β', τ'_s, τ'_f,
            Read.derefMutBorrow rfl rfl hr', hle', heq', hfuture'⟩
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      cases hread with
      | base hQ he =>
          subst hQ
          injection he with hℓ hαs hα hτs hτf
          subst_vars
          exact ⟨[], _, _, _, Read.base rfl rfl, hle, heq, hfuture⟩
      | _ => simp_all
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hr
          exact ⟨.loan :: Q', β', τ'_s, τ'_f,
            Read.virtualMutLoan rfl rfl hr', hle', heq', hfuture'⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hr
          exact ⟨.loan :: Q', β', τ'_s, τ'_f,
            Read.shrLoan rfl rfl hr', hle', heq', hfuture'⟩
      | _ => simp_all
  | box hv hv' hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hr
          exact ⟨.deref :: Q', β', τ'_s, τ'_f,
            Read.derefBox rfl rfl hr', hle', heq', hfuture'⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      cases hread with
      | fieldFst _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih₁ hr
          exact ⟨.fst :: Q', β', τ'_s, τ'_f,
            Read.fieldFst rfl rfl hr', hle', heq', hfuture'⟩
      | fieldSnd _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih₂ hr
          exact ⟨.snd :: Q', β', τ'_s, τ'_f,
            Read.fieldSnd rfl rfl hr', hle', heq', hfuture'⟩
      | _ => simp_all
  | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hread
      exact ⟨.bot :: Q', β', τ'_s, τ'_f, Read.bot rfl rfl hr',
        hle', heq', hfuture'⟩
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotSameValue hv hv' hc hto hcompat =>
      subst v; subst v'
      cases hread with
      | bot he _ hr =>
          injection he with hopt _
          injection hopt
          subst_vars
          exact ⟨_, α, τ_s, τ_f, Read.bot rfl rfl hr,
            BC.LftLe.refl rfl, EqSharedSubtype.refl rfl,
            BC.Subtype.refl rfl⟩
      | _ => simp_all
  | botBotValue hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hr
          exact ⟨.bot :: Q', β', τ'_s, τ'_f,
            Read.bot rfl rfl hr', hle', heq', hfuture'⟩
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hread
      exact ⟨.loan :: Q', β', τ'_s, τ'_f,
        Read.virtualMutLoan rfl rfl hr', hle', heq', hfuture'⟩
  | shrLoanRight hv hv' hfresh hinner _ ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hread
      exact ⟨.loan :: Q', β', τ'_s, τ'_f,
        Read.shrLoan rfl rfl hr', hle', heq', hfuture'⟩
-/

theorem Subtype.sharedLoanTarget {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {α : Lifetime}
    {v_inner : Value}
    (hread : Read v Q (.shrLoan ℓ α v_inner)) :
    ∃ Q' β v'_inner,
      Read v' Q' (.shrLoan ℓ β v'_inner) ∧
      BC.LftLe Γ α β ∧
      ∃ Λ', Subtype Γ Ω Λ' v_inner v'_inner := by
  -- TEMPORARY BLOCKER: nested shared-loan targets need an active-context-indexed
  -- recursive subtype witness.
  sorry
/-
  revert Q α v_inner
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below Q α v_inner hread
  cases below with
  | refl hv =>
      subst hv
      exact ⟨Q, α, v_inner, hread, BC.LftLe.refl rfl,
        Λ, Subtype.refl rfl⟩
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefMutBorrow _ _ hr =>
          simp_all
          obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hr
          exact ⟨.deref :: Q', β', u',
            Read.derefMutBorrow rfl rfl hr', hle', Λ', hs'⟩
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hr
          exact ⟨.loan :: Q', β', u',
            Read.virtualMutLoan rfl rfl hr', hle', Λ', hs'⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | base hQ he =>
          subst hQ
          injection he with hℓ hα hu
          subst_vars
          exact ⟨[], _, _, Read.base rfl rfl, hle, _, hinner⟩
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hr
          exact ⟨.loan :: Q', β', u',
            Read.shrLoan rfl rfl hr', hle', Λ', hs'⟩
      | _ => simp_all
  | box hv hv' hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hr
          exact ⟨.deref :: Q', β', u',
            Read.derefBox rfl rfl hr', hle', Λ', hs'⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      cases hread with
      | fieldFst _ _ hr =>
          simp_all
          obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih₁ hr
          exact ⟨.fst :: Q', β', u',
            Read.fieldFst rfl rfl hr', hle', Λ', hs'⟩
      | fieldSnd _ _ hr =>
          simp_all
          obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih₂ hr
          exact ⟨.snd :: Q', β', u',
            Read.fieldSnd rfl rfl hr', hle', Λ', hs'⟩
      | _ => simp_all
  | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hread
      exact ⟨.bot :: Q', β', u',
        Read.bot rfl rfl hr', hle', Λ', hs'⟩
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotSameValue hv hv' hc hto hcompat =>
      subst v; subst v'
      cases hread with
      | bot he _ hr =>
          injection he with hopt _
          injection hopt
          subst_vars
          exact ⟨_, α, v_inner, Read.bot rfl rfl hr,
            BC.LftLe.refl rfl, Λ, Subtype.refl rfl⟩
      | _ => simp_all
  | botBotValue hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hr
          exact ⟨.bot :: Q', β', u',
            Read.bot rfl rfl hr', hle', Λ', hs'⟩
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
      subst hv; subst hv'
      obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hread
      exact ⟨.loan :: Q', β', u',
        Read.virtualMutLoan rfl rfl hr', hle', Λ', hs'⟩
  | shrLoanRight hv hv' hfresh hinner _ ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hread
      exact ⟨.loan :: Q', β', u',
        Read.shrLoan rfl rfl hr', hle', Λ', hs'⟩
-/

theorem Subtype.mutBorrowTarget {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {α : Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hread : Read v Q (.mutBorrow ℓ α τ_p v_c)) :
    ∃ Q' β τ'_p v'_c,
      Read v' Q' (.mutBorrow ℓ β τ'_p v'_c) ∧
      BC.LftGe Γ α β ∧ BC.Subtype Γ τ'_p τ_p ∧
      ∃ Λ' : Finset LoanId, Subtype Γ Ω Λ' v_c v'_c := by
  -- TEMPORARY BLOCKER: nested mutable-borrow targets need the active killed context.
  sorry
/-
  revert Q α τ_p v_c
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below Q α τ_p v_c hread
  cases below with
  | refl hv =>
      subst hv
      exact ⟨Q, α, τ_p, v_c, hread, BC.LftLe.refl rfl,
        BC.Subtype.refl rfl, Λ, Subtype.refl rfl⟩
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      cases hread with
      | base hQ he =>
          subst hQ
          injection he with hℓ hα hp' hc'
          subst hℓ; subst hα; subst hp'; subst hc'
          exact ⟨[], _, _, _, Read.base rfl rfl, hle, hp, _, hcur⟩
      | derefMutBorrow _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hr
          exact ⟨.deref :: Q', β', τ', v',
            Read.derefMutBorrow rfl rfl hr', hle', hp', Λ', hs'⟩
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hr
          exact ⟨.loan :: Q', β', τ', v',
            Read.virtualMutLoan rfl rfl hr', hle', hp', Λ', hs'⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hr
          exact ⟨.loan :: Q', β', τ', v',
            Read.shrLoan rfl rfl hr', hle', hp', Λ', hs'⟩
      | _ => simp_all
  | box hv hv' hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hr
          exact ⟨.deref :: Q', β', τ', v',
            Read.derefBox rfl rfl hr', hle', hp', Λ', hs'⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      cases hread with
      | fieldFst _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih₁ hr
          exact ⟨.fst :: Q', β', τ', v',
            Read.fieldFst rfl rfl hr', hle', hp', Λ', hs'⟩
      | fieldSnd _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih₂ hr
          exact ⟨.snd :: Q', β', τ', v',
            Read.fieldSnd rfl rfl hr', hle', hp', Λ', hs'⟩
      | _ => simp_all
  | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hread
      exact ⟨.bot :: Q', β', τ', v',
        Read.bot rfl rfl hr', hle', hp', Λ', hs'⟩
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotSameValue hv hv' hc hto hcompat =>
      subst v; subst v'
      cases hread with
      | bot he _ hr =>
          injection he with hopt _
          injection hopt
          subst_vars
          exact ⟨_, α, τ_p, v_c, Read.bot rfl rfl hr,
            BC.LftLe.refl rfl, BC.Subtype.refl rfl,
            Λ, Subtype.refl rfl⟩
      | _ => simp_all
  | botBotValue hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hr
          exact ⟨.bot :: Q', β', τ', v',
            Read.bot rfl rfl hr', hle', hp', Λ', hs'⟩
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hread
      exact ⟨.loan :: Q', β', τ', v',
        Read.virtualMutLoan rfl rfl hr', hle', hp', Λ', hs'⟩
  | shrLoanRight hv hv' hfresh hinner _ ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hread
      exact ⟨.loan :: Q', β', τ', v',
        Read.shrLoan rfl rfl hr', hle', hp', Λ', hs'⟩
-/

set_option maxHeartbeats 1000000 in
theorem Subtype.mutLoanUnique {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    (huniq : v.MutLoanUnique) :
    v'.MutLoanUnique := by
  -- MIGRATION: structural uniqueness proof over the redesigned recursor.
  sorry
/-
  revert huniq
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below huniq
  cases below with
  | refl hv =>
      subst hv
      exact huniq
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | derefMutBorrow _ _ hr =>
          cases hr' with
          | derefMutBorrow _ _ hr' =>
              simp_all
              exact ih (fun h₀ h₁ =>
                (List.cons.inj (huniq
                  (Read.derefMutBorrow rfl rfl h₀)
                  (Read.derefMutBorrow rfl rfl h₁))).2) hr hr'
          | _ => simp_all
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr
      cases hr <;> simp_all
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr <;> cases hr' <;> simp_all
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hinner hty _ ih _ _ =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | virtualMutLoan _ _ hr =>
          cases hr' with
          | virtualMutLoan _ _ hr' =>
              simp_all
              exact ih (fun h₀ h₁ =>
                (List.cons.inj (huniq
                  (Read.virtualMutLoan rfl rfl h₀)
                  (Read.virtualMutLoan rfl rfl h₁))).2) hr hr'
          | _ => simp_all
      | _ => simp_all
  | shrLoan hv hv' hle hinner _ ih =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | shrLoan _ _ hr =>
          cases hr' with
          | shrLoan _ _ hr' =>
              simp_all
              exact ih (fun h₀ h₁ =>
                (List.cons.inj (huniq
                  (Read.shrLoan rfl rfl h₀)
                  (Read.shrLoan rfl rfl h₁))).2) hr hr'
          | _ => simp_all
      | _ => simp_all
  | box hv hv' hinner _ ih =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | derefBox _ _ hr =>
          cases hr' with
          | derefBox _ _ hr' =>
              simp_all
              exact ih (fun h₀ h₁ =>
                (List.cons.inj (huniq
                  (Read.derefBox rfl rfl h₀)
                  (Read.derefBox rfl rfl h₁))).2) hr hr'
          | _ => simp_all
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | fieldFst hpair _ hr =>
          injection hpair with e₁ e₂
          subst e₁; subst e₂
          cases hr' with
          | fieldFst hpair' _ hr' =>
              injection hpair' with e₁ e₂
              subst e₁; subst e₂
              simp_all
              exact ih₁ (fun h₀ h₁ =>
                (List.cons.inj (huniq
                  (Read.fieldFst rfl rfl h₀)
                  (Read.fieldFst rfl rfl h₁))).2) hr hr'
          | fieldSnd hpair' _ hr' =>
              injection hpair' with e₁ e₂
              subst e₁; subst e₂
              obtain ⟨Q₀, δ, ρ_s, ρ_f, hr₀, hle, heq, hs⟩ :=
                h₁.mutLoanOrigin (α_s := α_s) (β := γ)
                  (τ'_s := τ_s) (τ'_f := τ_f) hr
              obtain ⟨Q₁, δ', ρ'_s, ρ'_f, hr₁, hle', heq', hs'⟩ :=
                h₂.mutLoanOrigin (α_s := α'_s) (β := γ')
                  (τ'_s := τ'_s) (τ'_f := τ'_f) hr'
              exact absurd (huniq
                (Read.fieldFst rfl rfl hr₀)
                (Read.fieldSnd rfl rfl hr₁)) (by simp)
          | _ => simp_all
      | fieldSnd hpair _ hr =>
          injection hpair with e₁ e₂
          subst e₁; subst e₂
          cases hr' with
          | fieldFst hpair' _ hr' =>
              injection hpair' with e₁ e₂
              subst e₁; subst e₂
              obtain ⟨Q₀, δ, ρ_s, ρ_f, hr₀, hle, heq, hs⟩ :=
                h₂.mutLoanOrigin (α_s := α_s) (β := γ)
                  (τ'_s := τ_s) (τ'_f := τ_f) hr
              obtain ⟨Q₁, δ', ρ'_s, ρ'_f, hr₁, hle', heq', hs'⟩ :=
                h₁.mutLoanOrigin (α_s := α'_s) (β := γ')
                  (τ'_s := τ'_s) (τ'_f := τ'_f) hr'
              exact absurd (huniq
                (Read.fieldSnd rfl rfl hr₀)
                (Read.fieldFst rfl rfl hr₁)) (by simp)
          | fieldSnd hpair' _ hr' =>
              injection hpair' with e₁ e₂
              subst e₁; subst e₂
              simp_all
              exact ih₂ (fun h₀ h₁ =>
                (List.cons.inj (huniq
                  (Read.fieldSnd rfl rfl h₀)
                  (Read.fieldSnd rfl rfl h₁))).2) hr hr'
          | _ => simp_all
      | _ => simp_all
  | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | bot _ _ hr =>
          cases hr' with
          | bot _ _ hr' =>
              simp_all
              exact ih hr hr'
          | _ => simp_all
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr
      cases hr <;> simp_all
  | botBotSameValue hv hv' hc hto hcompat =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | bot _ _ hr =>
          cases hr' with
          | bot _ _ hr' =>
              simp_all
              exact (List.cons.inj
                (huniq (Read.bot rfl rfl hr)
                  (Read.bot rfl rfl hr'))).2
          | _ => simp_all
      | _ => simp_all
  | botBotValue hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | bot _ _ hr =>
          cases hr' with
          | bot _ _ hr' =>
              simp_all
              exact ih (fun h₀ h₁ =>
                (List.cons.inj (huniq
                  (Read.bot rfl rfl h₀)
                  (Read.bot rfl rfl h₁))).2) hr hr'
          | _ => simp_all
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | virtualMutLoan _ _ hr =>
          cases hr' with
          | virtualMutLoan _ _ hr' =>
              simp_all
              exact ih hr hr'
          | _ => simp_all
      | _ => simp_all
  | shrLoanRight hv hv' hfresh hinner _ ih =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | shrLoan _ _ hr =>
          cases hr' with
          | shrLoan _ _ hr' =>
              simp_all
              exact ih hr hr'
          | _ => simp_all
      | _ => simp_all
-/

theorem Read.shrBorrow_ne_shrLoan {Q : BC.PathElems} {ℓ k : LoanId}
    {P : Projs} {α β : Lifetime} {τ : BC.Value} {v : Value}
    (h : Read (.shrBorrow ℓ P α τ) Q (.shrLoan k β v)) : False := by
  cases h with
  | base hQ he => simp_all
  | derefBox hv hP hr => simp_all
  | derefMutBorrow hv hP hr => simp_all
  | virtualMutLoan hv hP hr => simp_all
  | bot hv hP hr => simp_all
  | shrLoan hv hP hr => simp_all
  | fieldFst hv hP hr => simp_all
  | fieldSnd hv hP hr => simp_all

theorem Read.mutLoan_ne_shrLoan {Q : BC.PathElems} {ℓ k : LoanId}
    {α_s α β : Lifetime} {τ_s τ_f : BC.Value} {v : Value}
    (h : Read (.mutLoan ℓ α_s α τ_s τ_f) Q (.shrLoan k β v)) : False := by
  cases h with
  | base hQ he => simp_all
  | derefBox hv hP hr => simp_all
  | derefMutBorrow hv hP hr => simp_all
  | virtualMutLoan hv hP hr => simp_all
  | bot hv hP hr => simp_all
  | shrLoan hv hP hr => simp_all
  | fieldFst hv hP hr => simp_all
  | fieldSnd hv hP hr => simp_all

theorem Read.emptyBot_ne_shrLoan {Q : BC.PathElems} {k : LoanId}
    {β : Lifetime} {τ : BC.Value} {v : Value}
    (h : Read (.bot none τ) Q (.shrLoan k β v)) : False := by
  cases h with
  | base hQ he => simp_all
  | derefBox hv hP hr => simp_all
  | derefMutBorrow hv hP hr => simp_all
  | virtualMutLoan hv hP hr => simp_all
  | bot hv hP hr => simp_all
  | shrLoan hv hP hr => simp_all
  | fieldFst hv hP hr => simp_all
  | fieldSnd hv hP hr => simp_all

set_option maxHeartbeats 1000000 in
theorem Subtype.sharedLoanOriginOrFresh {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {β : Lifetime} {v_inner : Value}
    (hread : Read v' Q (.shrLoan ℓ β v_inner)) :
    (∃ Q₀ α v₀, Read v Q₀ (.shrLoan ℓ α v₀)) ∨ ℓ ∉ Λ := by
  -- MIGRATION: structural origin/freshness proof over the redesigned recursor.
  sorry
/-
  revert Q β v_inner
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below Q β v_inner hread
  cases below with
  | refl hv =>
      subst hv
      exact Or.inl ⟨Q, β, v_inner, hread⟩
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefMutBorrow _ _ hr =>
          simp_all
          rcases ih hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh
          · exact Or.inl ⟨.deref :: Q₀, α, v₀,
              Read.derefMutBorrow rfl rfl hr₀⟩
          · exact Or.inr hfresh
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      exact (Read.shrBorrow_ne_shrLoan hread).elim
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      exact (Read.mutLoan_ne_shrLoan hread).elim
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          rcases ih hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh
          · exact Or.inl ⟨.loan :: Q₀, α, v₀,
              Read.virtualMutLoan rfl rfl hr₀⟩
          · exact Or.inr hfresh
      | _ => simp_all
  | shrLoan hv hv' hle hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | base hQ he =>
          subst hQ
          injection he with hℓ hβ hv
          subst hℓ; subst hβ; subst hv
          exact Or.inl ⟨[], _, _, Read.base rfl rfl⟩
      | shrLoan _ _ hr =>
          simp_all
          rcases ih hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh
          · exact Or.inl ⟨.loan :: Q₀, α, v₀,
              Read.shrLoan rfl rfl hr₀⟩
          · exact Or.inr hfresh
      | _ => simp_all
  | box hv hv' hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          rcases ih hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh
          · exact Or.inl ⟨.deref :: Q₀, α, v₀,
              Read.derefBox rfl rfl hr₀⟩
          · exact Or.inr hfresh
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      cases hread with
      | fieldFst _ _ hr =>
          simp_all
          rcases ih₁ hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh
          · exact Or.inl ⟨.fst :: Q₀, α, v₀,
              Read.fieldFst rfl rfl hr₀⟩
          · exact Or.inr hfresh
      | fieldSnd _ _ hr =>
          simp_all
          rcases ih₂ hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh
          · exact Or.inl ⟨.snd :: Q₀, α, v₀,
              Read.fieldSnd rfl rfl hr₀⟩
          · exact Or.inr hfresh.1
      | _ => simp_all
  | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      exact (Read.emptyBot_ne_shrLoan hread).elim
  | botBotSameValue hv hv' hc hto hcompat =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          exact Or.inl ⟨_, _, _, Read.bot rfl rfl hr⟩
      | _ => simp_all
  | botBotValue hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          rcases ih hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh
          · exact Or.inl ⟨.bot :: Q₀, α, v₀,
              Read.bot rfl rfl hr₀⟩
          · exact Or.inr hfresh
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | shrLoanRight hv hv' hfresh hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | base hQ he =>
          subst hQ
          injection he with hℓ hβ hv
          subst hℓ; subst hβ; subst hv
          exact Or.inr hfresh
      | shrLoan _ _ hr =>
          simp_all
          rcases ih hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh'
          · exact Or.inl ⟨Q₀, α, v₀, hr₀⟩
          · exact Or.inr hfresh'.2
      | _ => simp_all
-/

theorem Read.sharedLoan_mem_loanSet {v : Value} {Q : BC.PathElems}
    {ℓ : LoanId} {α : Lifetime} {v_inner : Value}
    (hread : Read v Q (.shrLoan ℓ α v_inner)) :
    ℓ ∈ v.loanSet := by
  have hmem := hread.loans_subset ℓ (by simp [Value.loans])
  simpa [Value.loanSet] using hmem

set_option maxHeartbeats 1000000 in
theorem Subtype.sharedLoanUnique {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    (huniq : v.SharedLoanUnique) (hvalid : v.loanSet ⊆ Λ) :
    v'.SharedLoanUnique := by
  -- MIGRATION: structural shared-loan uniqueness proof.
  sorry
/-
  revert huniq hvalid
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below huniq hvalid
  cases below with
  | refl hv =>
      subst hv
      exact huniq
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      cases hr with
      | derefMutBorrow _ _ hr =>
          cases hr' with
          | derefMutBorrow _ _ hr' =>
              simp_all
              exact ih
                (fun h₀ h₁ =>
                  (List.cons.inj (huniq
                    (Read.derefMutBorrow rfl rfl h₀)
                    (Read.derefMutBorrow rfl rfl h₁))).2)
                (by
                  intro j hj
                  apply hvalid
                  exact Finset.mem_insert_of_mem hj)
                hr hr'
          | _ => simp_all
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr
      exact (Read.shrBorrow_ne_shrLoan hr).elim
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr
      exact (Read.mutLoan_ne_shrLoan hr).elim
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hinner hty _ ih _ _ =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      cases hr with
      | virtualMutLoan _ _ hr =>
          cases hr' with
          | virtualMutLoan _ _ hr' =>
              simp_all
              exact ih
                (fun h₀ h₁ =>
                  (List.cons.inj (huniq
                    (Read.virtualMutLoan rfl rfl h₀)
                    (Read.virtualMutLoan rfl rfl h₁))).2)
                hr hr'
          | _ => simp_all
      | _ => simp_all
  | @shrLoan Λ v v' v_inner v'_inner k α β
      hv hv' hle hinner _ ih =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      have huniqInner : v_inner.SharedLoanUnique := by
        intro R R' j δ δ' w w' h₀ h₁
        exact (List.cons.inj (huniq
          (Read.shrLoan rfl rfl h₀)
          (Read.shrLoan rfl rfl h₁))).2
      have hvalidInner : v_inner.loanSet ⊆ Λ := by
        intro j hj
        exact hvalid (by
          rw [Value.loanSet_shrLoan]
          exact Finset.mem_insert.mpr (Or.inr hj))
      cases hr with
      | base hQ he =>
          subst hQ
          cases hr' with
          | base hQ' he' =>
              subst hQ'
              rfl
          | shrLoan hwrap _ hr' =>
              injection hwrap with _ _ ec
              subst ec
              injection he with eℓ eγ eu
              subst eℓ
              rcases hinner.sharedLoanOriginOrFresh hr' with
                ⟨Q₀, δ, w, hr₀⟩ | hfresh
              · exact absurd
                  (huniq (Read.base rfl rfl)
                    (Read.shrLoan rfl rfl hr₀))
                  (by simp)
              · exact absurd
                  (hvalid (by
                    rw [Value.loanSet_shrLoan]
                    simp)) hfresh
          | _ => simp_all
      | shrLoan hwrap hP hr =>
          injection hwrap with _ _ ec
          subst ec
          cases hr' with
          | base hQ' he' =>
              subst hQ'
              injection he' with eℓ eγ eu
              subst eℓ
              rcases hinner.sharedLoanOriginOrFresh hr with
                ⟨Q₀, δ, w, hr₀⟩ | hfresh
              · exact absurd
                  (huniq (Read.shrLoan rfl rfl hr₀)
                    (Read.base rfl rfl))
                  (by simp)
              · exact absurd
                  (hvalid (by
                    rw [Value.loanSet_shrLoan]
                    simp)) hfresh
          | shrLoan hwrap' hP' hr' =>
              injection hwrap' with _ _ ec
              subst ec
              have heq := (ih huniqInner hvalidInner) hr hr'
              rw [hP, hP', heq]
          | _ => simp_all
      | _ => simp_all
  | @box Λ v v' v_inner v'_inner hv hv' hinner _ ih =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      have huniqInner : v_inner.SharedLoanUnique := by
        intro R R' j δ δ' w w' h₀ h₁
        exact (List.cons.inj (huniq
          (Read.derefBox rfl rfl h₀)
          (Read.derefBox rfl rfl h₁))).2
      have hvalidInner : v_inner.loanSet ⊆ Λ := by
        simpa [Value.loanSet_box] using hvalid
      cases hr with
      | derefBox hbox hP hr =>
          injection hbox with e
          subst e
          cases hr' with
          | derefBox hbox' hP' hr' =>
              injection hbox' with e
              subst e
              have heq := (ih huniqInner hvalidInner) hr hr'
              rw [hP, hP', heq]
          | _ => simp_all
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      cases hr with
      | fieldFst hpair _ hr =>
          injection hpair with e₁ e₂
          subst e₁; subst e₂
          cases hr' with
          | fieldFst hpair' _ hr' =>
              injection hpair' with e₁ e₂
              subst e₁; subst e₂
              simp_all
              exact ih₁
                (fun h₀ h₁ =>
                  (List.cons.inj (huniq
                    (Read.fieldFst rfl rfl h₀)
                    (Read.fieldFst rfl rfl h₁))).2)
                (fun j hj => hvalid (Finset.mem_union_left _ hj))
                hr hr'
          | fieldSnd hpair' _ hr' =>
              injection hpair' with e₁ e₂
              subst e₁; subst e₂
              rcases h₂.sharedLoanOriginOrFresh hr' with
                ⟨Q₂, δ₂, w₂, hr₂⟩ | hfresh₂
              · rcases h₁.sharedLoanOriginOrFresh hr with
                  ⟨Q₁, δ₁, w₁, hr₁⟩ | hfresh₁
                · exact absurd
                    (huniq (Read.fieldFst rfl rfl hr₁)
                      (Read.fieldSnd rfl rfl hr₂))
                    (by simp)
                · exact absurd
                    (hvalid (by
                      rw [Value.loanSet_pair]
                      exact Finset.mem_union_right _
                        (Read.sharedLoan_mem_loanSet hr₂)))
                    hfresh₁
              · exact absurd
                  (Finset.mem_union_right Λ
                    (Read.sharedLoan_mem_loanSet hr))
                  hfresh₂
          | _ => simp_all
      | fieldSnd hpair _ hr =>
          injection hpair with e₁ e₂
          subst e₁; subst e₂
          cases hr' with
          | fieldFst hpair' _ hr' =>
              injection hpair' with e₁ e₂
              subst e₁; subst e₂
              rcases h₂.sharedLoanOriginOrFresh hr with
                ⟨Q₂, δ₂, w₂, hr₂⟩ | hfresh₂
              · rcases h₁.sharedLoanOriginOrFresh hr' with
                  ⟨Q₁, δ₁, w₁, hr₁⟩ | hfresh₁
                · exact absurd
                    (huniq (Read.fieldSnd rfl rfl hr₂)
                      (Read.fieldFst rfl rfl hr₁))
                    (by simp)
                · exact absurd
                    (hvalid (by
                      rw [Value.loanSet_pair]
                      exact Finset.mem_union_right _
                        (Read.sharedLoan_mem_loanSet hr₂)))
                    hfresh₁
              · exact absurd
                  (Finset.mem_union_right Λ
                    (Read.sharedLoan_mem_loanSet hr'))
                  hfresh₂
          | fieldSnd hpair' _ hr' =>
              injection hpair' with e₁ e₂
              subst e₁; subst e₂
              simp_all
              exact ih₂
                (fun h₀ h₁ =>
                  (List.cons.inj (huniq
                    (Read.fieldSnd rfl rfl h₀)
                    (Read.fieldSnd rfl rfl h₁))).2)
                (fun j hj => Finset.mem_union_left _
                  (hvalid (by
                    exact Finset.mem_union_right _ hj)))
                hr hr'
          | _ => simp_all
      | _ => simp_all
  | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      cases hr with
      | bot hbot hP hr =>
          injection hbot with e _
          injection e with e
          subst e
          cases hr' with
          | bot hbot' hP' hr' =>
              injection hbot' with e _
              injection e with e
              subst e
              have heq := (ih huniq hvalid) hr hr'
              rw [hP, hP', heq]
          | _ => simp_all
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr
      exact (Read.emptyBot_ne_shrLoan hr).elim
  | botBotSameValue hv hv' hc hto hcompat =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      cases hr with
      | bot _ _ hr =>
          cases hr' with
          | bot _ _ hr' =>
              simp_all
              exact (List.cons.inj
                (huniq (Read.bot rfl rfl hr)
                  (Read.bot rfl rfl hr'))).2
          | _ => simp_all
      | _ => simp_all
  | @botBotValue Λ v v' v_inner w_inner τ τ_b τ_w
      hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      have huniqInner : v_inner.SharedLoanUnique := by
        intro R R' j δ δ' w w' h₀ h₁
        exact (List.cons.inj (huniq
          (Read.bot rfl rfl h₀)
          (Read.bot rfl rfl h₁))).2
      have hvalidInner : v_inner.loanSet ⊆ Λ := by
        simpa [Value.loanSet_bot_some] using hvalid
      cases hr with
      | bot hbot hP hr =>
          injection hbot with e _
          injection e with e
          subst e
          cases hr' with
          | bot hbot' hP' hr' =>
              injection hbot' with e _
              injection e with e
              subst e
              have heq := (ih huniqInner hvalidInner) hr hr'
              rw [hP, hP', heq]
          | _ => simp_all
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      cases hr with
      | virtualMutLoan hwrap hP hr =>
          injection hwrap with _ _ ec _ _
          subst ec
          cases hr' with
          | virtualMutLoan hwrap' hP' hr' =>
              injection hwrap' with _ _ ec _ _
              subst ec
              have heq := (ih huniq hvalid) hr hr'
              rw [hP, hP', heq]
          | _ => simp_all
      | _ => simp_all
  | shrLoanRight hv hv' hfresh hinner _ ih =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      cases hr with
      | base hQ he =>
          subst hQ
          injection he with eℓ eγ eu
          subst eℓ
          cases hr' with
          | base hQ' he' =>
              subst hQ'
              rfl
          | shrLoan hwrap _ hr' =>
              injection hwrap with _ _ ec
              subst ec
              rcases hinner.sharedLoanOriginOrFresh hr' with
                ⟨Q₀, δ, w, hr₀⟩ | hfresh'
              · exact absurd
                  (hvalid (Read.sharedLoan_mem_loanSet hr₀)) hfresh
              · exact absurd (Finset.mem_insert_self _ _) hfresh'
          | _ => simp_all
      | shrLoan hwrap hP hr =>
          injection hwrap with _ _ ec
          subst ec
          cases hr' with
          | base hQ' he' =>
              subst hQ'
              injection he' with eℓ eγ eu
              subst eℓ
              rcases hinner.sharedLoanOriginOrFresh hr with
                ⟨Q₀, δ, w, hr₀⟩ | hfresh'
              · exact absurd
                  (hvalid (Read.sharedLoan_mem_loanSet hr₀)) hfresh
              · exact absurd (Finset.mem_insert_self _ _) hfresh'
          | shrLoan hwrap' hP' hr' =>
              injection hwrap' with _ _ ec
              subst ec
              have heq := (ih huniq
                (fun j hj => Finset.mem_insert_of_mem (hvalid hj)))
                hr hr'
              rw [hP, hP', heq]
          | _ => simp_all
      | _ => simp_all
-/

set_option maxHeartbeats 1000000 in
theorem Subtype.mutBorrowUnique {Γ : LftCtx} {Ω : Env}
   {Λ : Finset LoanId} {v v' : Value}
   (hsub : Subtype Γ Ω Λ v v')
   (huniq : v.MutBorrowUnique) :
   v'.MutBorrowUnique := by
 -- MIGRATION: structural mutable-borrow uniqueness proof.
 sorry
/-
 revert huniq
 apply hsub.brecOnly
 intro Γ Ω Λ v v' hsub below huniq
 cases below with
 | refl hv =>
     subst hv
     exact huniq
 | mutBorrow hv hv' hloan hle hp hcur _ ih =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | base hQ he =>
         subst hQ
         cases hr' with
         | base hQ' he' =>
             subst hQ'
             rfl
         | derefMutBorrow hmb _ hr' =>
             injection hmb with _ _ _ ec
             subst ec
             injection he with eℓ eγ ep ec'
             subst eℓ
             obtain ⟨Q₀, δ, ρ_p, d, hr₀, hδ, hp₀, hs₀⟩ :=
               hcur.mutBorrowOrigin (β := γ') (τ'_p := σ'_p)
                 (v'_c := c') hr'
             have heq := huniq
               (Read.base rfl rfl)
               (Read.derefMutBorrow rfl rfl hr₀)
             exact absurd heq (by simp)
         | _ => simp_all
     | derefMutBorrow hmb _ hr =>
         injection hmb with _ _ _ ec
         subst ec
         cases hr' with
         | base hQ' he' =>
             subst hQ'
             injection he' with eℓ eγ ep ec'
             subst eℓ
             simp_all
             obtain ⟨Q₀, δ, ρ_p, d, hr₀, hδ, hp₀, hs₀⟩ :=
               hcur.mutBorrowOrigin (β := γ) (τ'_p := σ_p)
                 (v'_c := c) hr
             have heq := huniq
               (Read.derefMutBorrow rfl rfl hr₀)
               (Read.base rfl rfl)
             exact absurd heq (by simp)
         | derefMutBorrow _ _ hr' =>
             simp_all
             exact ih (fun h₀ h₁ =>
               (List.cons.inj (huniq
                 (Read.derefMutBorrow rfl rfl h₀)
                 (Read.derefMutBorrow rfl rfl h₁))).2) hr hr'
         | _ => simp_all
     | _ => simp_all
 | shrBorrow hv hv' hle hss =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr
     cases hr <;> simp_all
 | mutLoan hv hv' hle hs =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr
     cases hr <;> simp_all
 | virtualMutLoan hv hv' hle heq htarget hshared hfuture
     hinner hty _ ih _ _ =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | virtualMutLoan _ _ hr =>
         cases hr' with
         | virtualMutLoan _ _ hr' =>
             simp_all
             exact ih (fun h₀ h₁ =>
               (List.cons.inj (huniq
                 (Read.virtualMutLoan rfl rfl h₀)
                 (Read.virtualMutLoan rfl rfl h₁))).2) hr hr'
         | _ => simp_all
     | _ => simp_all
 | shrLoan hv hv' hle hinner _ ih =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | shrLoan _ _ hr =>
         cases hr' with
         | shrLoan _ _ hr' =>
             simp_all
             exact ih (fun h₀ h₁ =>
               (List.cons.inj (huniq
                 (Read.shrLoan rfl rfl h₀)
                 (Read.shrLoan rfl rfl h₁))).2) hr hr'
         | _ => simp_all
     | _ => simp_all
 | box hv hv' hinner _ ih =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | derefBox _ _ hr =>
         cases hr' with
         | derefBox _ _ hr' =>
             simp_all
             exact ih (fun h₀ h₁ =>
               (List.cons.inj (huniq
                 (Read.derefBox rfl rfl h₀)
                 (Read.derefBox rfl rfl h₁))).2) hr hr'
         | _ => simp_all
     | _ => simp_all
 | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | fieldFst hpair _ hr =>
         injection hpair with e₁ e₂
         subst e₁; subst e₂
         cases hr' with
         | fieldFst hpair' _ hr' =>
             injection hpair' with e₁ e₂
             subst e₁; subst e₂
             simp_all
             exact ih₁ (fun h₀ h₁ =>
               (List.cons.inj (huniq
                 (Read.fieldFst rfl rfl h₀)
                 (Read.fieldFst rfl rfl h₁))).2) hr hr'
         | fieldSnd hpair' _ hr' =>
             injection hpair' with e₁ e₂
             subst e₁; subst e₂
             obtain ⟨Q₀, δ, ρ_p, d, hr₀, hδ, hp₀, hs₀⟩ :=
               h₁.mutBorrowOrigin (β := γ) (τ'_p := σ_p)
                 (v'_c := c) hr
             obtain ⟨Q₁, δ', ρ'_p, d', hr₁, hδ', hp₁, hs₁⟩ :=
               h₂.mutBorrowOrigin (β := γ') (τ'_p := σ'_p)
                 (v'_c := c') hr'
             exact absurd (huniq
               (Read.fieldFst rfl rfl hr₀)
               (Read.fieldSnd rfl rfl hr₁)) (by simp)
         | _ => simp_all
     | fieldSnd hpair _ hr =>
         injection hpair with e₁ e₂
         subst e₁; subst e₂
         cases hr' with
         | fieldFst hpair' _ hr' =>
             injection hpair' with e₁ e₂
             subst e₁; subst e₂
             obtain ⟨Q₀, δ, ρ_p, d, hr₀, hδ, hp₀, hs₀⟩ :=
               h₂.mutBorrowOrigin (β := γ) (τ'_p := σ_p)
                 (v'_c := c) hr
             obtain ⟨Q₁, δ', ρ'_p, d', hr₁, hδ', hp₁, hs₁⟩ :=
               h₁.mutBorrowOrigin (β := γ') (τ'_p := σ'_p)
                 (v'_c := c') hr'
             exact absurd (huniq
               (Read.fieldSnd rfl rfl hr₀)
               (Read.fieldFst rfl rfl hr₁)) (by simp)
         | fieldSnd hpair' _ hr' =>
             injection hpair' with e₁ e₂
             subst e₁; subst e₂
             simp_all
             exact ih₂ (fun h₀ h₁ =>
               (List.cons.inj (huniq
                 (Read.fieldSnd rfl rfl h₀)
                 (Read.fieldSnd rfl rfl h₁))).2) hr hr'
         | _ => simp_all
     | _ => simp_all
 | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | bot _ _ hr =>
         cases hr' with
         | bot _ _ hr' =>
             simp_all
             exact ih hr hr'
         | _ => simp_all
     | _ => simp_all
 | botBotEmpty hv hv' hc =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr
     cases hr <;> simp_all
 | botBotSameValue hv hv' hc hto hcompat =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | bot _ _ hr =>
         cases hr' with
         | bot _ _ hr' =>
             simp_all
             exact (List.cons.inj
               (huniq (Read.bot rfl rfl hr)
                 (Read.bot rfl rfl hr'))).2
         | _ => simp_all
     | _ => simp_all
 | botBotValue hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | bot _ _ hr =>
         cases hr' with
         | bot _ _ hr' =>
             simp_all
             exact ih (fun h₀ h₁ =>
               (List.cons.inj (huniq
                 (Read.bot rfl rfl h₀)
                 (Read.bot rfl rfl h₁))).2) hr hr'
         | _ => simp_all
     | _ => simp_all
 | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | virtualMutLoan _ _ hr =>
         cases hr' with
         | virtualMutLoan _ _ hr' =>
             simp_all
             exact ih hr hr'
         | _ => simp_all
     | _ => simp_all
 | shrLoanRight hv hv' hfresh hinner _ ih =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | shrLoan _ _ hr =>
         cases hr' with
         | shrLoan _ _ hr' =>
             simp_all
             exact ih hr hr'
         | _ => simp_all
     | _ => simp_all
-/

theorem Subtype.sharedBorrowOrigin {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {P : Projs} {α : Lifetime} {τ : BC.Value}
    (hread : Read v' Q (.shrBorrow ℓ P α τ)) :
    ∃ Q₀ α₀ τ₀,
      Read v Q₀ (.shrBorrow ℓ P α₀ τ₀) ∧
      BC.LftLe Γ α α₀ ∧
      BC.SharedSubtype Γ τ₀ τ := by
  -- TEMPORARY BLOCKER: nested shared-borrow origins need the active killed context.
  sorry
/-
  revert Q α τ
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below Q α τ hread
  cases below with
  | refl hv =>
      subst hv
      exact ⟨Q, α, τ, hread, BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl⟩
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefMutBorrow _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih hr
          exact ⟨.deref :: Q₀, α₀, τ₀,
            Read.derefMutBorrow rfl rfl hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      cases hread with
      | base hQ he =>
          subst hQ
          injection he with eℓ eP eα eτ
          subst eℓ; subst eP; subst eα; subst eτ
          exact ⟨[], _, _, Read.base rfl rfl, hle, hss⟩
      | _ => simp_all
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih hr
          exact ⟨.loan :: Q₀, α₀, τ₀,
            Read.virtualMutLoan rfl rfl hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih hr
          exact ⟨.loan :: Q₀, α₀, τ₀,
            Read.shrLoan rfl rfl hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | box hv hv' hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih hr
          exact ⟨.deref :: Q₀, α₀, τ₀,
            Read.derefBox rfl rfl hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      cases hread with
      | fieldFst _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih₁ hr
          exact ⟨.fst :: Q₀, α₀, τ₀,
            Read.fieldFst rfl rfl hr₀, hle₀, hss₀⟩
      | fieldSnd _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih₂ hr
          exact ⟨.snd :: Q₀, α₀, τ₀,
            Read.fieldSnd rfl rfl hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih hr
          exact ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotSameValue hv hv' hc hto hcompat =>
      subst v; subst v'
      cases hread with
      | bot he _ hr =>
          injection he with hopt _
          injection hopt
          subst_vars
          exact ⟨_, α, τ, Read.bot rfl rfl hr,
            BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl⟩
      | _ => simp_all
  | botBotValue hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih hr
          exact ⟨.bot :: Q₀, α₀, τ₀,
            Read.bot rfl rfl hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | shrLoanRight hv hv' hfresh hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
-/

theorem Subtype.sharedBorrowLinked {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    (hlinked : v.SharedBorrowLinked Γ Ω) :
    v'.SharedBorrowLinked Γ Ω := by
  intro Q ℓ P α τ hread
  obtain ⟨Q₀, α₀, τ₀, hread₀, hle, hss⟩ :=
    hsub.sharedBorrowOrigin hread
  obtain ⟨π_l, π', β, v_l, v_a, hEl, hle₀, hpe, hrel⟩ :=
    hlinked hread₀
  exact ⟨π_l, π', β, v_l, v_a, hEl, BC.LftLe.trans hle hle₀,
    hpe.deref_mono hle,
    SharedSubtypeVT.trans hrel hss⟩

theorem Env.WellFormedAndLive.sharedBorrowLinked_of_envRead {Γ : LftCtx} {Ω : Env}
    {π : BC.Path} {v : Value}
    (hwf : Env.WellFormedAndLive Γ Ω) (hread : EnvRead Ω π v) :
    v.SharedBorrowLinked Γ Ω := by
  intro Q ℓ P α τ hr
  obtain ⟨π_l, π', β, v_l, v_a, hEl, hdisj, hle, hpe, hrel⟩ :=
    hwf.sbToSl (hread.append hr)
  exact ⟨π_l, π', β, v_l, v_a, hEl, hle, hpe, hrel.1⟩

end BorrowCheck.LLBCA
