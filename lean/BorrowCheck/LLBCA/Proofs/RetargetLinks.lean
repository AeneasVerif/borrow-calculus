import BorrowCheck.LLBCA.Proofs.RetargetComplete
import BorrowCheck.LLBCA.Proofs.Sim.Operand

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

theorem Subtype.mutLoanOrigin {Γ : LftCtx} {Λ : Finset LoanId}
    {v v' : Value} (hsub : Subtype Γ Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {α_s β : Lifetime}
    {τ'_s τ'_f : BC.Value}
    (hread : Read v' Q (.mutLoan ℓ α_s β τ'_s τ'_f)) :
    ∃ Q₀ α τ_s τ_f,
      Read v Q₀ (.mutLoan ℓ α_s α τ_s τ_f) ∧
      BC.LftLe Γ α β ∧
      EqSharedSubtype Γ τ_s τ'_s ∧
      BC.Subtype Γ τ_f τ'_f := by
  induction hsub generalizing Q α_s β τ'_s τ'_f with
  | refl hv =>
      subst hv
      exact ⟨Q, β, τ'_s, τ'_f, hread, BC.LftLe.refl rfl,
        EqSharedSubtype.refl rfl, BC.Subtype.refl rfl⟩
  | mutBorrow hv hv' hle hp hcur ih =>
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
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ_s0, τ_f0, hr₀, hle₀, heq₀, hfuture₀⟩ :=
            ih hr
          exact ⟨.loan :: Q₀, α₀, τ_s0, τ_f0,
            Read.virtualMutLoan rfl rfl hr₀, hle₀, heq₀, hfuture₀⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ_s0, τ_f0, hr₀, hle₀, heq₀, hfuture₀⟩ :=
            ih hr
          exact ⟨.loan :: Q₀, α₀, τ_s0, τ_f0,
            Read.shrLoan rfl rfl hr₀, hle₀, heq₀, hfuture₀⟩
      | _ => simp_all
  | box hv hv' hinner ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ_s0, τ_f0, hr₀, hle₀, heq₀, hfuture₀⟩ :=
            ih hr
          exact ⟨.deref :: Q₀, α₀, τ_s0, τ_f0,
            Read.derefBox rfl rfl hr₀, hle₀, heq₀, hfuture₀⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ ih₁ ih₂ =>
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
  | bot hv hv' hinner _ _ _ ih =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotValue hv hv' hc hinner _ _ _ ih =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ_s0, τ_f0, hr₀, hle₀, heq₀, hfuture₀⟩ :=
            ih hr
          exact ⟨.bot :: Q₀, α₀, τ_s0, τ_f0,
            Read.bot rfl rfl hr₀, hle₀, heq₀, hfuture₀⟩
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | shrLoanRight hv hv' hfresh hinner ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all

theorem Subtype.mutBorrowOrigin {Γ : LftCtx} {Λ : Finset LoanId}
    {v v' : Value} (hsub : Subtype Γ Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {β : Lifetime}
    {τ'_p : BC.Value} {v'_c : Value}
    (hread : Read v' Q (.mutBorrow ℓ β τ'_p v'_c)) :
    ∃ Q₀ α τ_p v_c,
      Read v Q₀ (.mutBorrow ℓ α τ_p v_c) ∧
      BC.LftGe Γ α β ∧ BC.Subtype Γ τ'_p τ_p ∧
      Subtype Γ Λ v_c v'_c := by
  induction hsub generalizing Q β τ'_p v'_c with
  | refl hv =>
      subst hv
      exact ⟨Q, β, τ'_p, v'_c, hread, BC.LftLe.refl rfl,
        BC.Subtype.refl rfl, Subtype.refl rfl⟩
  | mutBorrow hv hv' hle hp hcur ih =>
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
  | mutLoan hv hv' hle hs =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih hr
          exact ⟨.loan :: Q₀, α₀, τ₀, v₀,
            Read.virtualMutLoan rfl rfl hr₀, hle₀, hp₀, hs₀⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih hr
          exact ⟨.loan :: Q₀, α₀, τ₀, v₀,
            Read.shrLoan rfl rfl hr₀, hle₀, hp₀, hs₀⟩
      | _ => simp_all
  | box hv hv' hinner ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih hr
          exact ⟨.deref :: Q₀, α₀, τ₀, v₀,
            Read.derefBox rfl rfl hr₀, hle₀, hp₀, hs₀⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ ih₁ ih₂ =>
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
  | bot hv hv' hinner _ _ _ ih =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotValue hv hv' hc hinner _ _ _ ih =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih hr
          exact ⟨.bot :: Q₀, α₀, τ₀, v₀,
            Read.bot rfl rfl hr₀, hle₀, hp₀, hs₀⟩
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | shrLoanRight hv hv' hfresh hinner ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih hr
          exact ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀,
            hs₀.anti (Finset.subset_insert _ _)⟩
      | _ => simp_all

theorem Subtype.mutLoanTarget {Γ : LftCtx} {Λ : Finset LoanId}
    {v v' : Value} (hsub : Subtype Γ Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {α_s α : Lifetime}
    {τ_s τ_f : BC.Value}
    (hread : Read v Q (.mutLoan ℓ α_s α τ_s τ_f)) :
    ∃ Q' β τ'_s τ'_f,
      Read v' Q' (.mutLoan ℓ α_s β τ'_s τ'_f) ∧
      BC.LftLe Γ α β ∧
      EqSharedSubtype Γ τ_s τ'_s ∧
      BC.Subtype Γ τ_f τ'_f := by
  induction hsub generalizing Q α_s α τ_s τ_f with
  | refl hv =>
      subst hv
      exact ⟨Q, α, τ_s, τ_f, hread, BC.LftLe.refl rfl,
        EqSharedSubtype.refl rfl, BC.Subtype.refl rfl⟩
  | mutBorrow hv hv' hle hp hcur ih =>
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
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hr
          exact ⟨.loan :: Q', β', τ'_s, τ'_f,
            Read.virtualMutLoan rfl rfl hr', hle', heq', hfuture'⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hr
          exact ⟨.loan :: Q', β', τ'_s, τ'_f,
            Read.shrLoan rfl rfl hr', hle', heq', hfuture'⟩
      | _ => simp_all
  | box hv hv' hinner ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hr
          exact ⟨.deref :: Q', β', τ'_s, τ'_f,
            Read.derefBox rfl rfl hr', hle', heq', hfuture'⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ ih₁ ih₂ =>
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
  | bot hv hv' hinner _ _ _ ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hread
      exact ⟨.bot :: Q', β', τ'_s, τ'_f, Read.bot rfl rfl hr',
        hle', heq', hfuture'⟩
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotValue hv hv' hc hinner _ _ _ ih =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hr
          exact ⟨.bot :: Q', β', τ'_s, τ'_f,
            Read.bot rfl rfl hr', hle', heq', hfuture'⟩
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hread
      exact ⟨.loan :: Q', β', τ'_s, τ'_f,
        Read.virtualMutLoan rfl rfl hr', hle', heq', hfuture'⟩
  | shrLoanRight hv hv' hfresh hinner ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hread
      exact ⟨.loan :: Q', β', τ'_s, τ'_f,
        Read.shrLoan rfl rfl hr', hle', heq', hfuture'⟩

theorem Subtype.sharedLoanTarget {Γ : LftCtx} {Λ : Finset LoanId}
    {v v' : Value} (hsub : Subtype Γ Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {α : Lifetime}
    {v_inner : Value}
    (hread : Read v Q (.shrLoan ℓ α v_inner)) :
    ∃ Q' β v'_inner,
      Read v' Q' (.shrLoan ℓ β v'_inner) ∧
      BC.LftLe Γ α β ∧
      ∃ Λ', Subtype Γ Λ' v_inner v'_inner := by
  induction hsub generalizing Q α v_inner with
  | refl hv =>
      subst hv
      exact ⟨Q, α, v_inner, hread, BC.LftLe.refl rfl,
        Λ, Subtype.refl rfl⟩
  | mutBorrow hv hv' hle hp hcur ih =>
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
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hr
          exact ⟨.loan :: Q', β', u',
            Read.virtualMutLoan rfl rfl hr', hle', Λ', hs'⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner ih =>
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
  | box hv hv' hinner ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hr
          exact ⟨.deref :: Q', β', u',
            Read.derefBox rfl rfl hr', hle', Λ', hs'⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ ih₁ ih₂ =>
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
  | bot hv hv' hinner _ _ _ ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hread
      exact ⟨.bot :: Q', β', u',
        Read.bot rfl rfl hr', hle', Λ', hs'⟩
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotValue hv hv' hc hinner _ _ _ ih =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hr
          exact ⟨.bot :: Q', β', u',
            Read.bot rfl rfl hr', hle', Λ', hs'⟩
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hread
      exact ⟨.loan :: Q', β', u',
        Read.virtualMutLoan rfl rfl hr', hle', Λ', hs'⟩
  | shrLoanRight hv hv' hfresh hinner ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hread
      exact ⟨.loan :: Q', β', u',
        Read.shrLoan rfl rfl hr', hle', Λ', hs'⟩

theorem Subtype.mutBorrowTarget {Γ : LftCtx} {Λ : Finset LoanId}
    {v v' : Value} (hsub : Subtype Γ Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {α : Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hread : Read v Q (.mutBorrow ℓ α τ_p v_c)) :
    ∃ Q' β τ'_p v'_c,
      Read v' Q' (.mutBorrow ℓ β τ'_p v'_c) ∧
      BC.LftGe Γ α β ∧ BC.Subtype Γ τ'_p τ_p ∧
      ∃ Λ' : Finset LoanId, Subtype Γ Λ' v_c v'_c := by
  induction hsub generalizing Q α τ_p v_c with
  | refl hv =>
      subst hv
      exact ⟨Q, α, τ_p, v_c, hread, BC.LftLe.refl rfl,
        BC.Subtype.refl rfl, Λ, Subtype.refl rfl⟩
  | mutBorrow hv hv' hle hp hcur ih =>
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
  | mutLoan hv hv' hle hs =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hr
          exact ⟨.loan :: Q', β', τ', v',
            Read.virtualMutLoan rfl rfl hr', hle', hp', Λ', hs'⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hr
          exact ⟨.loan :: Q', β', τ', v',
            Read.shrLoan rfl rfl hr', hle', hp', Λ', hs'⟩
      | _ => simp_all
  | box hv hv' hinner ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hr
          exact ⟨.deref :: Q', β', τ', v',
            Read.derefBox rfl rfl hr', hle', hp', Λ', hs'⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ ih₁ ih₂ =>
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
  | bot hv hv' hinner _ _ _ ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hread
      exact ⟨.bot :: Q', β', τ', v',
        Read.bot rfl rfl hr', hle', hp', Λ', hs'⟩
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotValue hv hv' hc hinner _ _ _ ih =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hr
          exact ⟨.bot :: Q', β', τ', v',
            Read.bot rfl rfl hr', hle', hp', Λ', hs'⟩
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hread
      exact ⟨.loan :: Q', β', τ', v',
        Read.virtualMutLoan rfl rfl hr', hle', hp', Λ', hs'⟩
  | shrLoanRight hv hv' hfresh hinner ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hread
      exact ⟨.loan :: Q', β', τ', v',
        Read.shrLoan rfl rfl hr', hle', hp', Λ', hs'⟩

set_option maxHeartbeats 1000000 in
theorem Subtype.mutLoanUnique {Γ : LftCtx} {Λ : Finset LoanId}
    {v v' : Value} (hsub : Subtype Γ Λ v v')
    (huniq : v.MutLoanUnique) :
    v'.MutLoanUnique := by
  induction hsub with
  | refl hv =>
      subst hv
      exact huniq
  | @mutBorrow Λ₀ v₀ v₁ k α β τ_p τ'_p v_c v'_c
      hv hv' hle hp hcur ih =>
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
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture hinner hty ih =>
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
  | shrLoan hv hv' hle hinner ih =>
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
  | box hv hv' hinner ih =>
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
  | pair hv hv' h₁ h₂ ih₁ ih₂ =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | fieldFst _ _ hr =>
          cases hr' with
          | fieldFst _ _ hr' =>
              simp_all
              exact ih₁ (fun h₀ h₁ =>
                (List.cons.inj (huniq
                  (Read.fieldFst rfl rfl h₀)
                  (Read.fieldFst rfl rfl h₁))).2) hr hr'
          | fieldSnd _ _ hr' =>
              simp_all
              obtain ⟨Q₀, δ, ρ_s, ρ_f, hr₀, hle, heq, hs⟩ :=
                h₁.mutLoanOrigin hr
              obtain ⟨Q₁, δ', ρ'_s, ρ'_f, hr₁, hle', heq', hs'⟩ :=
                h₂.mutLoanOrigin hr'
              exact absurd (huniq
                (Read.fieldFst rfl rfl hr₀)
                (Read.fieldSnd rfl rfl hr₁)) (by simp)
          | _ => simp_all
      | fieldSnd _ _ hr =>
          cases hr' with
          | fieldFst _ _ hr' =>
              simp_all
              obtain ⟨Q₀, δ, ρ_s, ρ_f, hr₀, hle, heq, hs⟩ :=
                h₂.mutLoanOrigin hr
              obtain ⟨Q₁, δ', ρ'_s, ρ'_f, hr₁, hle', heq', hs'⟩ :=
                h₁.mutLoanOrigin hr'
              exact absurd (huniq
                (Read.fieldSnd rfl rfl hr₀)
                (Read.fieldFst rfl rfl hr₁)) (by simp)
          | fieldSnd _ _ hr' =>
              simp_all
              exact ih₂ (fun h₀ h₁ =>
                (List.cons.inj (huniq
                  (Read.fieldSnd rfl rfl h₀)
                  (Read.fieldSnd rfl rfl h₁))).2) hr hr'
          | _ => simp_all
      | _ => simp_all
  | bot hv hv' hinner _ _ _ ih =>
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
  | botBotValue hv hv' hc hinner _ _ _ ih =>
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
  | mutLoanRight hv hv' hle hreg hshared hinner hty ih =>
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
  | shrLoanRight hv hv' hfresh hinner ih =>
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
theorem Subtype.sharedLoanOriginOrFresh {Γ : LftCtx} {Λ : Finset LoanId}
    {v v' : Value} (hsub : Subtype Γ Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {β : Lifetime} {v_inner : Value}
    (hread : Read v' Q (.shrLoan ℓ β v_inner)) :
    (∃ Q₀ α v₀, Read v Q₀ (.shrLoan ℓ α v₀)) ∨ ℓ ∉ Λ := by
  induction hsub generalizing Q β v_inner with
  | refl hv =>
      subst hv
      exact Or.inl ⟨Q, β, v_inner, hread⟩
  | mutBorrow hv hv' hle hp hcur ih =>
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
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          rcases ih hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh
          · exact Or.inl ⟨.loan :: Q₀, α, v₀,
              Read.virtualMutLoan rfl rfl hr₀⟩
          · exact Or.inr hfresh
      | _ => simp_all
  | shrLoan hv hv' hle hinner ih =>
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
  | box hv hv' hinner ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          rcases ih hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh
          · exact Or.inl ⟨.deref :: Q₀, α, v₀,
              Read.derefBox rfl rfl hr₀⟩
          · exact Or.inr hfresh
      | _ => simp_all
  | pair hv hv' h₁ h₂ ih₁ ih₂ =>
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
  | bot hv hv' hinner _ _ _ ih =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      exact (Read.emptyBot_ne_shrLoan hread).elim
  | botBotValue hv hv' hc hinner _ _ _ ih =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          rcases ih hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh
          · exact Or.inl ⟨.bot :: Q₀, α, v₀,
              Read.bot rfl rfl hr₀⟩
          · exact Or.inr hfresh
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | shrLoanRight hv hv' hfresh hinner ih =>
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

theorem Read.sharedLoan_mem_loanSet {v : Value} {Q : BC.PathElems}
    {ℓ : LoanId} {α : Lifetime} {v_inner : Value}
    (hread : Read v Q (.shrLoan ℓ α v_inner)) :
    ℓ ∈ v.loanSet := by
  have hmem := hread.loans_subset ℓ (by simp [Value.loans])
  simpa [Value.loanSet] using hmem

set_option maxHeartbeats 1000000 in
theorem Subtype.sharedLoanUnique {Γ : LftCtx} {Λ : Finset LoanId}
    {v v' : Value} (hsub : Subtype Γ Λ v v')
    (huniq : v.SharedLoanUnique) (hvalid : v.loanSet ⊆ Λ) :
    v'.SharedLoanUnique := by
  induction hsub with
  | refl hv =>
      subst hv
      exact huniq
  | @mutBorrow Λ₀ v₀ v₁ k α β τ_p τ'_p v_c v'_c
      hv hv' hle hp hcur ih =>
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
  | mutLoan hv hv' hle hs =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr
      exact (Read.mutLoan_ne_shrLoan hr).elim
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture hinner hty ih =>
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
      hv hv' hle hinner ih =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      have hvalidInner : v_inner.loanSet ⊆ Λ := by
        intro j hj
        exact hvalid (by
          simp only [Value.loanSet, Value.loans, List.toFinset_cons,
            Finset.mem_insert]
          exact Or.inr hj)
      cases hr with
      | base hQ he =>
          subst hQ
          cases hr' with
          | base hQ' he' =>
              subst hQ'
              rfl
          | shrLoan _ _ hr' =>
              simp_all
              rcases hinner.sharedLoanOriginOrFresh hr' with
                ⟨Q₀, δ, w, hr₀⟩ | hfresh
              · exact absurd
                  (huniq (Read.base rfl rfl)
                    (Read.shrLoan rfl rfl hr₀))
                  (by simp)
              · exact absurd
                  (hvalid (by simp [Value.loanSet])) hfresh
          | _ => simp_all
      | shrLoan _ _ hr =>
          cases hr' with
          | base hQ' he' =>
              subst hQ'
              simp_all
              rcases hinner.sharedLoanOriginOrFresh hr with
                ⟨Q₀, δ, w, hr₀⟩ | hfresh
              · exact absurd
                  (huniq (Read.shrLoan rfl rfl hr₀)
                    (Read.base rfl rfl))
                  (by simp)
              · exact absurd
                  (hvalid (by simp [Value.loanSet])) hfresh
          | shrLoan _ _ hr' =>
              simp_all
              exact ih
                (fun h₀ h₁ =>
                  (List.cons.inj (huniq
                    (Read.shrLoan rfl rfl h₀)
                    (Read.shrLoan rfl rfl h₁))).2)
                hr hr'
          | _ => simp_all
      | _ => simp_all
  | box hv hv' hinner ih =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      cases hr with
      | derefBox _ _ hr =>
          cases hr' with
          | derefBox _ _ hr' =>
              simp_all
              exact ih
                (fun h₀ h₁ =>
                  (List.cons.inj (huniq
                    (Read.derefBox rfl rfl h₀)
                    (Read.derefBox rfl rfl h₁))).2)
                hr hr'
          | _ => simp_all
      | _ => simp_all
  | @pair Λ v v' v₁ v₂ v'₁ v'₂ hv hv' h₁ h₂ ih₁ ih₂ =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      cases hr with
      | fieldFst _ _ hr =>
          cases hr' with
          | fieldFst _ _ hr' =>
              simp_all
              exact ih₁
                (fun h₀ h₁ =>
                  (List.cons.inj (huniq
                    (Read.fieldFst rfl rfl h₀)
                    (Read.fieldFst rfl rfl h₁))).2)
                (fun j hj => hvalid (Finset.mem_union_left _ hj))
                hr hr'
          | fieldSnd _ _ hr' =>
              simp_all
              rcases h₂.sharedLoanOriginOrFresh hr' with
                ⟨Q₂, δ₂, w₂, hr₂⟩ | hfresh₂
              · rcases h₁.sharedLoanOriginOrFresh hr with
                  ⟨Q₁, δ₁, w₁, hr₁⟩ | hfresh₁
                · exact absurd
                    (huniq (Read.fieldFst rfl rfl hr₁)
                      (Read.fieldSnd rfl rfl hr₂))
                    (by simp)
                · exact absurd
                    (hvalid (Finset.mem_union_right _
                      (Read.sharedLoan_mem_loanSet hr₂)))
                    hfresh₁
              · exact absurd
                  (Finset.mem_union_right Λ
                    (Read.sharedLoan_mem_loanSet hr))
                  hfresh₂
          | _ => simp_all
      | fieldSnd _ _ hr =>
          cases hr' with
          | fieldFst _ _ hr' =>
              simp_all
              rcases h₂.sharedLoanOriginOrFresh hr with
                ⟨Q₂, δ₂, w₂, hr₂⟩ | hfresh₂
              · rcases h₁.sharedLoanOriginOrFresh hr' with
                  ⟨Q₁, δ₁, w₁, hr₁⟩ | hfresh₁
                · exact absurd
                    (huniq (Read.fieldSnd rfl rfl hr₂)
                      (Read.fieldFst rfl rfl hr₁))
                    (by simp)
                · exact absurd
                    (hvalid (Finset.mem_union_right _
                      (Read.sharedLoan_mem_loanSet hr₂)))
                    hfresh₁
              · exact absurd
                  (Finset.mem_union_right Λ
                    (Read.sharedLoan_mem_loanSet hr'))
                  hfresh₂
          | fieldSnd _ _ hr' =>
              simp_all
              exact ih₂
                (fun h₀ h₁ =>
                  (List.cons.inj (huniq
                    (Read.fieldSnd rfl rfl h₀)
                    (Read.fieldSnd rfl rfl h₁))).2)
                (fun j hj => Finset.mem_union_left _
                  (hvalid (Finset.mem_union_right _ hj)))
                hr hr'
          | _ => simp_all
      | _ => simp_all
  | bot hv hv' hinner _ _ _ ih =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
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
      intro Q Q' ℓ γ γ' u u' hr
      exact (Read.emptyBot_ne_shrLoan hr).elim
  | botBotValue hv hv' hc hinner _ _ _ ih =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      cases hr with
      | bot _ _ hr =>
          cases hr' with
          | bot _ _ hr' =>
              simp_all
              exact ih
                (fun h₀ h₁ =>
                  (List.cons.inj (huniq
                    (Read.bot rfl rfl h₀)
                    (Read.bot rfl rfl h₁))).2)
                hr hr'
          | _ => simp_all
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty ih =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      cases hr with
      | virtualMutLoan _ _ hr =>
          cases hr' with
          | virtualMutLoan _ _ hr' =>
              simp_all
              exact ih hr hr'
          | _ => simp_all
      | _ => simp_all
  | @shrLoanRight Λ v v' v_inner v'_inner k α
      hv hv' hfresh hinner ih =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      cases hr with
      | base hQ he =>
          subst hQ
          cases hr' with
          | base hQ' he' =>
              subst hQ'
              rfl
          | shrLoan _ _ hr' =>
              simp_all
              rcases hinner.sharedLoanOriginOrFresh hr' with
                ⟨Q₀, δ, w, hr₀⟩ | hfresh'
              · exact absurd
                  (hvalid (Read.sharedLoan_mem_loanSet hr₀)) hfresh
              · exact absurd (Finset.mem_insert_self _ _) hfresh'
          | _ => simp_all
      | shrLoan _ _ hr =>
          cases hr' with
          | base hQ' he' =>
              subst hQ'
              simp_all
              rcases hinner.sharedLoanOriginOrFresh hr with
                ⟨Q₀, δ, w, hr₀⟩ | hfresh'
              · exact absurd
                  (hvalid (Read.sharedLoan_mem_loanSet hr₀)) hfresh
              · exact absurd (Finset.mem_insert_self _ _) hfresh'
          | shrLoan _ _ hr' =>
              simp_all
              exact ih
                (fun j hj => Finset.mem_insert_of_mem (hvalid hj))
                hr hr'
          | _ => simp_all
      | _ => simp_all

set_option maxHeartbeats 1000000 in
theorem Subtype.mutBorrowUnique {Γ : LftCtx} {Λ : Finset LoanId}
   {v v' : Value} (hsub : Subtype Γ Λ v v')
   (huniq : v.MutBorrowUnique) :
   v'.MutBorrowUnique := by
 induction hsub with
 | refl hv =>
     subst hv
     exact huniq
 | @mutBorrow Λ₀ v₀ v₁ k α β τ_p τ'_p v_c v'_c
     hv hv' hle hp hcur ih =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | base hQ he =>
         subst hQ
         cases hr' with
         | base hQ' he' =>
             subst hQ'
             rfl
         | derefMutBorrow _ _ hr' =>
             simp_all
             obtain ⟨Q₀, δ, ρ_p, d, hr₀, hδ, hp₀, hs₀⟩ :=
               hcur.mutBorrowOrigin hr'
             have heq := huniq
               (Read.base rfl rfl)
               (Read.derefMutBorrow rfl rfl hr₀)
             exact absurd heq (by simp)
         | _ => simp_all
     | derefMutBorrow _ _ hr =>
         cases hr' with
         | base hQ' he' =>
             subst hQ'
             simp_all
             obtain ⟨Q₀, δ, ρ_p, d, hr₀, hδ, hp₀, hs₀⟩ :=
               hcur.mutBorrowOrigin hr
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
 | virtualMutLoan hv hv' hle heq htarget hshared hfuture hinner hty ih =>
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
 | shrLoan hv hv' hle hinner ih =>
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
 | box hv hv' hinner ih =>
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
 | pair hv hv' h₁ h₂ ih₁ ih₂ =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | fieldFst _ _ hr =>
         cases hr' with
         | fieldFst _ _ hr' =>
             simp_all
             exact ih₁ (fun h₀ h₁ =>
               (List.cons.inj (huniq
                 (Read.fieldFst rfl rfl h₀)
                 (Read.fieldFst rfl rfl h₁))).2) hr hr'
         | fieldSnd _ _ hr' =>
             simp_all
             obtain ⟨Q₀, δ, ρ_p, d, hr₀, hδ, hp₀, hs₀⟩ :=
               h₁.mutBorrowOrigin hr
             obtain ⟨Q₁, δ', ρ'_p, d', hr₁, hδ', hp₁, hs₁⟩ :=
               h₂.mutBorrowOrigin hr'
             exact absurd (huniq
               (Read.fieldFst rfl rfl hr₀)
               (Read.fieldSnd rfl rfl hr₁)) (by simp)
         | _ => simp_all
     | fieldSnd _ _ hr =>
         cases hr' with
         | fieldFst _ _ hr' =>
             simp_all
             obtain ⟨Q₀, δ, ρ_p, d, hr₀, hδ, hp₀, hs₀⟩ :=
               h₂.mutBorrowOrigin hr
             obtain ⟨Q₁, δ', ρ'_p, d', hr₁, hδ', hp₁, hs₁⟩ :=
               h₁.mutBorrowOrigin hr'
             exact absurd (huniq
               (Read.fieldSnd rfl rfl hr₀)
               (Read.fieldFst rfl rfl hr₁)) (by simp)
         | fieldSnd _ _ hr' =>
             simp_all
             exact ih₂ (fun h₀ h₁ =>
               (List.cons.inj (huniq
                 (Read.fieldSnd rfl rfl h₀)
                 (Read.fieldSnd rfl rfl h₁))).2) hr hr'
         | _ => simp_all
     | _ => simp_all
 | bot hv hv' hinner _ _ _ ih =>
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
 | botBotValue hv hv' hc hinner _ _ _ ih =>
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
 | mutLoanRight hv hv' hle hreg hshared hinner hty ih =>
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
 | shrLoanRight hv hv' hfresh hinner ih =>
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

theorem Subtype.sharedBorrowOrigin {Γ : LftCtx} {Λ : Finset LoanId}
    {v v' : Value} (hsub : Subtype Γ Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {P : Projs} {α : Lifetime} {τ : BC.Value}
    (hread : Read v' Q (.shrBorrow ℓ P α τ)) :
    ∃ Q₀ α₀ τ₀,
      Read v Q₀ (.shrBorrow ℓ P α₀ τ₀) ∧
      BC.LftLe Γ α α₀ ∧
      BC.SharedSubtype Γ τ₀ τ := by
  induction hsub generalizing Q α τ with
  | refl hv =>
      subst hv
      exact ⟨Q, α, τ, hread, BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl⟩
  | mutBorrow hv hv' hle hp hcur ih =>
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
  | mutLoan hv hv' hle hs =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih hr
          exact ⟨.loan :: Q₀, α₀, τ₀,
            Read.virtualMutLoan rfl rfl hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih hr
          exact ⟨.loan :: Q₀, α₀, τ₀,
            Read.shrLoan rfl rfl hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | box hv hv' hinner ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih hr
          exact ⟨.deref :: Q₀, α₀, τ₀,
            Read.derefBox rfl rfl hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ ih₁ ih₂ =>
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
  | bot hv hv' hinner _ _ _ ih =>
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
  | botBotValue hv hv' hc hinner _ _ _ ih =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih hr
          exact ⟨.bot :: Q₀, α₀, τ₀,
            Read.bot rfl rfl hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | shrLoanRight hv hv' hfresh hinner ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all

theorem Subtype.sharedBorrowLinked {Γ : LftCtx} {Λ : Finset LoanId}
    {Ω : Env} {v v' : Value}
    (hsub : Subtype Γ Λ v v')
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

theorem Env.WellFormed.sharedBorrowLinked_of_envRead {Γ : LftCtx} {Ω : Env}
    {π : BC.Path} {v : Value}
    (hwf : Env.WellFormed Γ Ω) (hread : EnvRead Ω π v) :
    v.SharedBorrowLinked Γ Ω := by
  intro Q ℓ P α τ hr
  obtain ⟨π_l, π', β, v_l, v_a, hEl, hdisj, hle, hpe, hrel⟩ :=
    hwf.sbToSl (hread.append hr)
  exact ⟨π_l, π', β, v_l, v_a, hEl, hle, hpe, hrel.1⟩

/-- Retarget to the shared type while retaining its shared view; after killing `α`, the same
    witness has the future type. -/
theorem retargetFutureShared {Γ : LftCtx} {Ω : Env} {ρ : BC.Path}
    {v : Value} {α : Lifetime} {τ_p τ_s τ_f : BC.Value}
    (hwf : Env.WellFormed Γ Ω) (hlink : Env.VmlLinked Γ Ω)
    (hvml : Env.VmlTyped Γ Ω)
    (hread : EnvRead Ω ρ v) (_hal_f : BC.Value.AllLive Γ τ_f)
    (hty : HasType Γ v τ_p)
    (hps : BC.Subtype Γ τ_p τ_s)
    (hreg : BC.Subtype (Γ.kill α) τ_s τ_f)
    (_hshared : BC.SharedSubtype (Γ.kill α) τ_s τ_f) :
    ∃ v' : Value,
      Subtype Γ Ω.loanSet v v' ∧
      HasType (Γ.kill α) v' τ_f ∧
      SharedSubtypeVT (Γ.kill α) Ω v' τ_s := by
  obtain ⟨τ_v, hto, hvp⟩ := hty
  have hv_s : BC.Subtype Γ τ_v τ_s := BC.Subtype.trans hvp hps
  have hal_v : Value.AllLive Γ v := hwf.allLive_read hread
  have hwt_v : WellTyped Γ v := hwf.wellTyped_of_envRead hread
  have hlink_v : v.VmlLinked Γ := by
    intro P α_s β w σ_s σ_f hr
    exact hlink (hread.append hr)
  have hvml_v : v.VmlTyped Γ := Env.VmlTyped.value_of_envRead hvml hread
  have hmut_v : v.MutLoanLinked Γ := hwf.mutLoanLinked_of_envRead hread
  have hborrow_v : v.MutBorrowLinked Γ Ω :=
    hwf.mutBorrowLinked_of_envRead hread
  obtain ⟨τ_m, heq, hreg_m, hshared_m, hal_m, hfields_m⟩ :=
    factorSharedSubtype hwf.lftWf.2 hv_s
  have hτ_m : BCValueFieldsLive Γ τ_m :=
    hfields_m (hto.fieldsLive hal_v.fieldsLive)
  obtain ⟨v', hsub, hto_m, hfields', hwt_s, hlink_s, hvml_s,
      hmut_s⟩ :=
    BC.Subtype.retargetValueCore hwf.lftWf
      heq.toSubtype hto hal_v.fieldsLive hwt_v
      hlink_v hvml_v hmut_v hread.loanSet_subset hτ_m
  have hctx : BC.Ctx.Le Γ (Γ.kill α) := BC.Ctx.Le.kill_self Γ α
  have hfuture : HasType (Γ.kill α) v' τ_f :=
    ⟨τ_m, hto_m,
      BC.Subtype.trans (hreg_m.mono hctx) hreg⟩
  have hlinked_v : v.SharedBorrowLinked Γ Ω :=
    hwf.sharedBorrowLinked_of_envRead hread
  have hlinked_s : v'.SharedBorrowLinked Γ Ω :=
    hsub.sharedBorrowLinked hlinked_v
  have hborrow_s : v'.MutBorrowLinked Γ Ω :=
    hsub.mutBorrowLinked hborrow_v
  have hshared_s : SharedSubtypeVT (Γ.kill α) Ω v' τ_s :=
    (hto_m.sharedSubtype_refl (hlinked_s.mono hctx)
      (hlink_s.mono hctx) (hmut_s.mono hctx)
      (by
        intro Q ℓ β τ_p v_c hr
        obtain ⟨π_l, α_s, γ, τ_s, τ_f, hEl, hle⟩ := hborrow_s hr
        exact ⟨π_l, α_s, γ, τ_s, τ_f, hEl,
          hctx.lftLe hle⟩)).trans (hshared_m.mono hctx)
  exact ⟨v', hsub, hfuture, hshared_s⟩

end BorrowCheck.LLBCA
