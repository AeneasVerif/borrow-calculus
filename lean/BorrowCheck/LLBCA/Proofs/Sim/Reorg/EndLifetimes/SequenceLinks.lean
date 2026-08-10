import BorrowCheck.LLBCA.Proofs.RetargetLinks
import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique

namespace BorrowCheck.LLBCA

structure SequenceLinks
    (Δ : TyVarCtx) (Γ : BC.LftCtx) (Λ : Finset LoanId)
    (source target : Value) : Prop where
  mutLoanTargets : source.MutLoanTargets Δ Γ target
  mutLoanOrigins : source.MutLoanOrigins Δ Γ target
  mutBorrowTargets : source.MutBorrowTargets Δ Γ target
  mutBorrowOrigins : source.MutBorrowOrigins target
  sharedLoanTargets : source.SharedLoanTargets Δ Γ target
  sharedLoanOriginsOrFresh :
    source.SharedLoanOriginsOrFresh Λ target
  sharedBorrowOrigins : source.SharedBorrowOrigins Δ Γ target

end BorrowCheck.LLBCA
