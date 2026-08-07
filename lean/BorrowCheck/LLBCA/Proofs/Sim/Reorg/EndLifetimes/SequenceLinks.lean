import BorrowCheck.LLBCA.Proofs.RetargetLinks
import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique

namespace BorrowCheck.LLBCA

structure SequenceLinks
    (Γ : BC.LftCtx) (Λ : Finset LoanId)
    (source target : Value) : Prop where
  mutLoanTargets : source.MutLoanTargets Γ target
  mutLoanOrigins : source.MutLoanOrigins Γ target
  mutBorrowTargets : source.MutBorrowTargets Γ target
  mutBorrowOrigins : source.MutBorrowOrigins target
  sharedLoanTargets : source.SharedLoanTargets Γ target
  sharedLoanOriginsOrFresh :
    source.SharedLoanOriginsOrFresh Λ target
  sharedBorrowOrigins : source.SharedBorrowOrigins Γ target

end BorrowCheck.LLBCA
