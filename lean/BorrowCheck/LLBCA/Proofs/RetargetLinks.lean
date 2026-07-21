import BorrowCheck.LLBCA.Proofs.RetargetComplete
import BorrowCheck.LLBCA.Proofs.Sim.Operand.Exact

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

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
  obtain ⟨π_l, β, v_l, v_a, hEl, hle₀, hr, hrel⟩ :=
    hlinked hread₀
  exact ⟨π_l, β, v_l, v_a, hEl, BC.LftLe.trans hle hle₀, hr,
    SharedSubtypeVT.trans hrel hss⟩

theorem Env.WellFormed.sharedBorrowLinked_of_envRead {Γ : LftCtx} {Ω : Env}
    {π : BC.Path} {v : Value}
    (hwf : Env.WellFormed Γ Ω) (hread : EnvRead Ω π v) :
    v.SharedBorrowLinked Γ Ω := by
  intro Q ℓ P α τ hr
  obtain ⟨π_l, β, v_l, v_a, hEl, hdisj, hle, hread_a, hrel⟩ :=
    hwf.sbToSl (hread.append hr)
  exact ⟨π_l, β, v_l, v_a, hEl, hle, hread_a, hrel⟩

end BorrowCheck.LLBCA
