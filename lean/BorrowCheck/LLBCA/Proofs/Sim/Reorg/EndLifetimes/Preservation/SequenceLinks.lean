module

public import BorrowCheck.LLBCA.Proofs.RetargetLinks
public import BorrowCheck.LLBCA.Proofs.RetargetPinnedLinks
public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedTransport

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

@[expose] public section

namespace BorrowCheck.LLBCA

theorem subtypedValSequence.reservedRecords {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} {views : List BC.Value}
    (hseq : subtypedValSequence D Δ Γ Α Λ source views target) :
    List.Forall₂ (ReservedRecord.Rel D Δ Γ) source.reservedRecords target.reservedRecords := by
  induction views generalizing Λ source with
  | nil =>
      simp only [subtypedValSequence] at hseq
      subst target
      exact ReservedRecords.rel_refl _
  | cons τ views ih =>
      simp only [subtypedValSequence] at hseq
      obtain ⟨next, hsub, hto, hrest⟩ := hseq
      exact ReservedRecords.rel_trans hsub.reservedRecords (ih hrest.2)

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
  /-- The cyclic pair transports both ways across the sequence, exactly as it
      does across a single `Subtype` step: `Subtype-CyclicMutableLoan` fixes the
      base future type and `Subtype-CyclicMutableBorrow` fixes the retained
      value, so only the *position* of the read has to be tracked. -/
  cyclicLinks : source.CyclicLinks target
  /-- Ordered reserved occurrences transport through the actual subtype
      sequence; retained RL/CRL nodes cannot be treated as leaf endpoints. -/
  reservedRecords :
    List.Forall₂ (ReservedRecord.Rel D Δ Γ) source.reservedRecords target.reservedRecords
  pinnedMutBorrowTargets : source.PinnedMutBorrowTargets D Δ Γ target
  pinnedMutBorrowOrigins : source.PinnedMutBorrowOrigins target

theorem SequenceLinks.cyclicResLoanTarget
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value} (h : SequenceLinks D Δ Γ Λ source target)
    {P : PathElems} {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime}
    {f : BC.Value} {ts : List BC.Value} {current : Value}
    (hr : Read source P (.cyclicResLoan vis ℓ Α_c β₀ β f ts current)) :
    ∃ Q vis' β' ts', Read target Q (.cyclicResLoan vis' ℓ Α_c β₀ β' f ts' current) := by
  obtain ⟨Q, out, d, hout, hd, hrel, htrace⟩ :=
    Value.reservedRecords_target h.reservedRecords hr rfl
  have hk : d.key = (2, ℓ, [β₀], f, some current, Α_c) := hrel.1.symm
  rw [d.eq_of_key hk] at hd
  obtain ⟨vis', β', ts', rfl, hβ⟩ := Value.reservedDescriptor_cyclicResLoan hd
  exact ⟨Q, vis', β', ts', hout⟩

end BorrowCheck.LLBCA

end
