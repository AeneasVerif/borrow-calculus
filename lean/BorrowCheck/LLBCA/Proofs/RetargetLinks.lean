import BorrowCheck.LLBCA.Proofs.RetargetComplete
import BorrowCheck.LLBCA.Proofs.Sim.Operand.Exact

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

def Value.MutLoanUnique (v : Value) : Prop :=
  ∀ {Q Q' : BC.PathElems} {ℓ : LoanId}
    {α α' : Lifetime} {τ τ' : BC.Value},
    Read v Q (.mutLoan ℓ α τ) →
    Read v Q' (.mutLoan ℓ α' τ') →
    Q' = Q

def Value.MutBorrowUnique (v : Value) : Prop :=
  ∀ {Q Q' : BC.PathElems} {ℓ : LoanId}
    {α α' : Lifetime} {τ_p τ'_p : BC.Value} {v_c v'_c : Value},
    Read v Q (.mutBorrow ℓ α τ_p v_c) →
    Read v Q' (.mutBorrow ℓ α' τ'_p v'_c) →
    Q' = Q

theorem Subtype.mutLoanOrigin {Γ : LftCtx} {Λ : Finset LoanId}
    {v v' : Value} (hsub : Subtype Γ Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {β : Lifetime} {τ' : BC.Value}
    (hread : Read v' Q (.mutLoan ℓ β τ')) :
    ∃ Q₀ α τ,
      Read v Q₀ (.mutLoan ℓ α τ) ∧
      BC.LftLe Γ α β ∧ BC.Subtype (Γ.kill β) τ τ' := by
  induction hsub generalizing Q β τ' with
  | refl hv =>
      subst hv
      exact ⟨Q, β, τ', hread, BC.LftLe.refl rfl, BC.Subtype.refl rfl⟩
  | mutBorrow hv hv' hle hp hcur ih =>
      subst hv; subst hv'
      cases hread with
      | derefMutBorrow _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hs₀⟩ := ih hr
          exact ⟨.deref :: Q₀, α₀, τ₀,
            Read.derefMutBorrow rfl rfl hr₀, hle₀, hs₀⟩
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | mutLoan hv hv' hle hs =>
      subst hv; subst hv'
      cases hread with
      | base hQ he =>
          subst hQ
          injection he with hℓ hβ hτ
          subst hℓ; subst hβ; subst hτ
          exact ⟨[], _, _, Read.base rfl rfl, hle, hs⟩
      | _ => simp_all
  | virtualMutLoan hv hv' hle hs hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hs₀⟩ := ih hr
          exact ⟨.loan :: Q₀, α₀, τ₀,
            Read.virtualMutLoan rfl rfl hr₀, hle₀, hs₀⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hs₀⟩ := ih hr
          exact ⟨.loan :: Q₀, α₀, τ₀,
            Read.shrLoan rfl rfl hr₀, hle₀, hs₀⟩
      | _ => simp_all
  | box hv hv' hinner ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hs₀⟩ := ih hr
          exact ⟨.deref :: Q₀, α₀, τ₀,
            Read.derefBox rfl rfl hr₀, hle₀, hs₀⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ ih₁ ih₂ =>
      subst hv; subst hv'
      cases hread with
      | fieldFst _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hs₀⟩ := ih₁ hr
          exact ⟨.fst :: Q₀, α₀, τ₀,
            Read.fieldFst rfl rfl hr₀, hle₀, hs₀⟩
      | fieldSnd _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hs₀⟩ := ih₂ hr
          exact ⟨.snd :: Q₀, α₀, τ₀,
            Read.fieldSnd rfl rfl hr₀, hle₀, hs₀⟩
      | _ => simp_all
  | bot hv hv' hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotValue hv hv' hc hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hs₀⟩ := ih hr
          exact ⟨.loan :: Q₀, α₀, τ₀,
            Read.bot rfl rfl hr₀, hle₀, hs₀⟩
      | _ => simp_all
  | mutLoanRight hv hv' hinner hty ih =>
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
  | virtualMutLoan hv hv' hle hs hinner hty ih =>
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
  | bot hv hv' hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotValue hv hv' hc hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih hr
          exact ⟨.loan :: Q₀, α₀, τ₀, v₀,
            Read.bot rfl rfl hr₀, hle₀, hp₀, hs₀⟩
      | _ => simp_all
  | mutLoanRight hv hv' hinner hty ih =>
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
    {Q : BC.PathElems} {ℓ : LoanId} {α : Lifetime} {τ : BC.Value}
    (hread : Read v Q (.mutLoan ℓ α τ)) :
    ∃ Q' β τ',
      Read v' Q' (.mutLoan ℓ β τ') ∧
      BC.LftLe Γ α β ∧ BC.Subtype (Γ.kill β) τ τ' := by
  induction hsub generalizing Q α τ with
  | refl hv =>
      subst hv
      exact ⟨Q, α, τ, hread, BC.LftLe.refl rfl, BC.Subtype.refl rfl⟩
  | mutBorrow hv hv' hle hp hcur ih =>
      subst hv; subst hv'
      cases hread with
      | derefMutBorrow _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', hr', hle', hs'⟩ := ih hr
          exact ⟨.deref :: Q', β', τ',
            Read.derefMutBorrow rfl rfl hr', hle', hs'⟩
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | mutLoan hv hv' hle hs =>
      subst hv; subst hv'
      cases hread with
      | base hQ he =>
          subst hQ
          injection he with hℓ hα hτ
          subst hℓ; subst hα; subst hτ
          exact ⟨[], _, _, Read.base rfl rfl, hle, hs⟩
      | _ => simp_all
  | virtualMutLoan hv hv' hle hs hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', hr', hle', hs'⟩ := ih hr
          exact ⟨.loan :: Q', β', τ',
            Read.virtualMutLoan rfl rfl hr', hle', hs'⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', hr', hle', hs'⟩ := ih hr
          exact ⟨.loan :: Q', β', τ',
            Read.shrLoan rfl rfl hr', hle', hs'⟩
      | _ => simp_all
  | box hv hv' hinner ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', hr', hle', hs'⟩ := ih hr
          exact ⟨.deref :: Q', β', τ',
            Read.derefBox rfl rfl hr', hle', hs'⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ ih₁ ih₂ =>
      subst hv; subst hv'
      cases hread with
      | fieldFst _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', hr', hle', hs'⟩ := ih₁ hr
          exact ⟨.fst :: Q', β', τ',
            Read.fieldFst rfl rfl hr', hle', hs'⟩
      | fieldSnd _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', hr', hle', hs'⟩ := ih₂ hr
          exact ⟨.snd :: Q', β', τ',
            Read.fieldSnd rfl rfl hr', hle', hs'⟩
      | _ => simp_all
  | bot hv hv' hinner hty ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ', hr', hle', hs'⟩ := ih hread
      exact ⟨.loan :: Q', β', τ', Read.bot rfl rfl hr', hle', hs'⟩
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotValue hv hv' hc hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', hr', hle', hs'⟩ := ih hr
          exact ⟨.loan :: Q', β', τ',
            Read.bot rfl rfl hr', hle', hs'⟩
      | _ => simp_all
  | mutLoanRight hv hv' hinner hty ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ', hr', hle', hs'⟩ := ih hread
      exact ⟨.loan :: Q', β', τ',
        Read.virtualMutLoan rfl rfl hr', hle', hs'⟩
  | shrLoanRight hv hv' hfresh hinner ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ', hr', hle', hs'⟩ := ih hread
      exact ⟨.loan :: Q', β', τ',
        Read.shrLoan rfl rfl hr', hle', hs'⟩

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
  | virtualMutLoan hv hv' hle hs hinner hty ih =>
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
  | bot hv hv' hinner hty ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hread
      exact ⟨.loan :: Q', β', τ', v',
        Read.bot rfl rfl hr', hle', hp', Λ', hs'⟩
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotValue hv hv' hc hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hr
          exact ⟨.loan :: Q', β', τ', v',
            Read.bot rfl rfl hr', hle', hp', Λ', hs'⟩
      | _ => simp_all
  | mutLoanRight hv hv' hinner hty ih =>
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
      intro Q Q' k γ γ' σ σ' hr hr'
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
      intro Q Q' k γ γ' σ σ' hr
      cases hr <;> simp_all
  | mutLoan hv hv' hle hs =>
      subst hv; subst hv'
      intro Q Q' k γ γ' σ σ' hr hr'
      cases hr <;> cases hr' <;> simp_all
  | virtualMutLoan hv hv' hle hs hinner hty ih =>
      subst hv; subst hv'
      intro Q Q' k γ γ' σ σ' hr hr'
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
      intro Q Q' k γ γ' σ σ' hr hr'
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
      intro Q Q' k γ γ' σ σ' hr hr'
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
      intro Q Q' k γ γ' σ σ' hr hr'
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
              obtain ⟨Q₀, δ, ρ, hr₀, hle, hs⟩ := h₁.mutLoanOrigin hr
              obtain ⟨Q₁, δ', ρ', hr₁, hle', hs'⟩ := h₂.mutLoanOrigin hr'
              exact absurd (huniq
                (Read.fieldFst rfl rfl hr₀)
                (Read.fieldSnd rfl rfl hr₁)) (by simp)
          | _ => simp_all
      | fieldSnd _ _ hr =>
          cases hr' with
          | fieldFst _ _ hr' =>
              simp_all
              obtain ⟨Q₀, δ, ρ, hr₀, hle, hs⟩ := h₂.mutLoanOrigin hr
              obtain ⟨Q₁, δ', ρ', hr₁, hle', hs'⟩ := h₁.mutLoanOrigin hr'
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
  | bot hv hv' hinner hty ih =>
      subst hv; subst hv'
      intro Q Q' k γ γ' σ σ' hr hr'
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
      intro Q Q' k γ γ' σ σ' hr
      cases hr <;> simp_all
  | botBotValue hv hv' hc hinner hty ih =>
      subst hv; subst hv'
      intro Q Q' k γ γ' σ σ' hr hr'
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
  | mutLoanRight hv hv' hinner hty ih =>
      subst hv; subst hv'
      intro Q Q' k γ γ' σ σ' hr hr'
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
      intro Q Q' k γ γ' σ σ' hr hr'
      cases hr with
      | shrLoan _ _ hr =>
          cases hr' with
          | shrLoan _ _ hr' =>
              simp_all
              exact ih hr hr'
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
 | virtualMutLoan hv hv' hle hs hinner hty ih =>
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
 | bot hv hv' hinner hty ih =>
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
 | botBotValue hv hv' hc hinner hty ih =>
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
 | mutLoanRight hv hv' hinner hty ih =>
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
  | virtualMutLoan hv hv' hle hs hinner hty ih =>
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
  | bot hv hv' hinner hty ih =>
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
  | botBotValue hv hv' hc hinner hty ih =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih hr
          exact ⟨.loan :: Q₀, α₀, τ₀,
            Read.bot rfl rfl hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | mutLoanRight hv hv' hinner hty ih =>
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
  exact ⟨π_l, π', β, v_l, v_a, hEl, BC.LftLe.trans hle hle₀, hpe,
    SharedSubtypeVT.trans hrel hss⟩

theorem Env.WellFormed.sharedBorrowLinked_of_envRead {Γ : LftCtx} {Ω : Env}
    {π : BC.Path} {v : Value}
    (hwf : Env.WellFormed Γ Ω) (hread : EnvRead Ω π v) :
    v.SharedBorrowLinked Γ Ω := by
  intro Q ℓ P α τ hr
  obtain ⟨π_l, π', β, v_l, v_a, hEl, hdisj, hle, hpe, hrel⟩ :=
    hwf.sbToSl (hread.append hr)
  exact ⟨π_l, π', β, v_l, v_a, hEl, hle, hpe, hrel⟩

end BorrowCheck.LLBCA
