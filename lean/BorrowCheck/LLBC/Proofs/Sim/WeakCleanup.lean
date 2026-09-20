module

public import BorrowCheck.LLBC.Proofs.Sim.WeakCycleCreation
public import BorrowCheck.LLBC.Proofs.Sim.WeakRuntimeSequence

@[expose] public section

namespace BorrowCheck.LLBCA

theorem DirectReorgEnd.weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : DirectReorgEnd D Δ Γ Ω Ω')
    (hs : Ω.WeakWellFormed D Δ Γ) : Ω'.WeakWellFormed D Δ Γ := by
  cases h with
  | deadMutBorrow hr hw => exact hw.weak_deadMutBorrow hs hr
  | deadShrBorrow hr hw => exact hw.weak_deadShrBorrow hs hr
  | shrBorrowKeep hr hd hl hw => exact hw.weak_shrBorrow_keep hs hr
  | shrBorrowKill hr hd hw => exact hw.weak_shrBorrow_kill hs hr
  | shrLoan hr hd hw => exact hw.weak_shrLoan_end hs hr
  | mutBorrowKeep hr hd hl hw => exact hw.weak_mutBorrow_keep hs hr
  | mutBorrowKill hb hl hdisj hd hα hwb hsrc houter hseq hwl =>
      exact hs.mutBorrow_giveBack hb hl hdisj hwb hseq hwl
  | mutBorrowCyclic hb hl hd hα hinner hw =>
      exact hs.create_cyclic_pair hb hl hinner hw
  | cyclicMutBorrow hb hl hdisj hwb hsrc houter hseq hwl =>
      exact hs.cyclicBorrow_giveBack hb hl hdisj hwb hseq hwl
  | cyclicMutBorrowKeep hr hw => exact hw.weak_cyclicMutBorrow_keep hs hr
  | cyclicMutLoan hr hd hw => exact hw.weak_cyclicMutLoan_end hs hr
  | virtualMutLoan hr hd hα hsrc houter hseq hw =>
      exact hs.virtual_giveBack hr hseq hw
  | fakeMutLoan hr hd hw => exact hw.weak_fakeMutLoan_end hs hr

theorem ReorgEnd.weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : ReorgEnd D Δ Γ Ω Ω')
    (hs : Ω.WeakWellFormed D Δ Γ) : Ω'.WeakWellFormed D Δ Γ := by
  induction h with
  | refl => exact hs
  | tail hprefix hlast ih => exact hlast.weak_preservation ih

end BorrowCheck.LLBCA

end
