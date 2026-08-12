import BorrowCheck.LLBCA.Proofs.RetargetLinks
import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique

namespace BorrowCheck.LLBCA

structure SequenceLinks
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Λ : Finset LoanId)
    (source target : Value) : Prop where
  mutLoanTargets : source.MutLoanTargets D Δ Γ target
  mutLoanOrigins : source.MutLoanOrigins D Δ Γ target
  mutBorrowTargets : source.MutBorrowTargets D Δ Γ target
  mutBorrowOrigins : source.MutBorrowOrigins target
  sharedLoanTargets : source.SharedLoanTargets D Δ Γ target
  sharedLoanOriginsOrFresh :
    source.SharedLoanOriginsOrFresh Λ target
  sharedBorrowOrigins : source.SharedBorrowOrigins D Δ Γ target

end BorrowCheck.LLBCA
