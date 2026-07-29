import BorrowCheck.LLBCA.Proofs.RetargetLinks
import BorrowCheck.LLBCA.Proofs.Sim.Operand

namespace BorrowCheck.LLBCA

theorem BC.Subtype.partiallyRestorable
    {Γ : BC.LftCtx} {Ω : Env} {ρ : BC.Path}
    {Λ : Finset LoanId} {α : Lifetime}
    {v : Value} {τ_c τ_s τ_f : BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hsub : BC.Subtype Γ τ_c τ_s)
    (hwf : Env.WellFormed Γ Ω)
    (hread : EnvRead Ω ρ v)
    (hto : ToBC v τ_c)
    (hfields : Value.FieldsLive Γ v)
    (hwt : WellTyped Γ Ω v)
    (hvmlLinked : v.VmlLinked Γ)
    (hvmlTyped : v.VmlTyped Γ Ω)
    (hmut : v.MutLoanLinked Γ)
    (hborrow : v.MutBorrowLinked Γ Ω)
    (hvalid : v.loanSet ⊆ Λ)
    (hfields_s : BCValueFieldsLive Γ τ_s)
    (hfuture : BC.PartialSubtype (Γ.kill α) τ_s τ_f) :
    PartiallyRestorable Γ Ω Λ α v τ_s τ_f := by
  obtain ⟨v_r, hsub_r, hto_r, hfields_r, hwt_r,
      hvmlLinked_r, hvmlTyped_r, hmut_r⟩ :=
    BC.Subtype.retargetValueCore hΓ hsub hwf hread hto hfields hwt
      hvmlLinked hvmlTyped hmut hborrow hvalid hfields_s
  have hctx : BC.Ctx.Le Γ (Γ.kill α) :=
    BC.Ctx.Le.kill_self Γ α
  have hborrow_r : v_r.MutBorrowLinked (Γ.kill α) Ω :=
    Value.PartialMutBorrowLinked.mono hctx
      (hsub_r.mutBorrowLinked hborrow)
  have hshared_r : v_r.SharedBorrowLinked (Γ.kill α) Ω :=
    Value.SharedBorrowLinked.mono hctx
      (hsub_r.sharedBorrowLinked
        (Env.WellFormed.sharedBorrowLinked_of_envRead hwf hread))
  have hshared_ty :
      SharedSubtypeVT (Γ.kill α) Ω v_r τ_s := by
    rw [← hto_r.toBC_eq]
    exact v_r.sharedSubtypeVT_toBC
      (hvmlLinked_r.mono hctx)
      (hmut_r.mono hctx)
      hborrow_r hshared_r
  have hfuture_ty :
      PartialSubtypeVT (Γ.kill α) Ω v_r τ_f :=
    .typed hto_r hfuture hborrow_r
  exact ⟨v_r, hsub_r, hshared_ty, hfuture_ty⟩

end BorrowCheck.LLBCA
