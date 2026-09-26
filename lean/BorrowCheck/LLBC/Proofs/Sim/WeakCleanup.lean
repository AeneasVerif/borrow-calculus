module

public import BorrowCheck.LLBC.Proofs.Sim.WeakCycleCreation
public import BorrowCheck.LLBC.Proofs.Sim.WeakRuntimeSequence
public import BorrowCheck.LLBC.Proofs.Sim.WeakReservedCyclicActivation
public import BorrowCheck.LLBC.Proofs.Sim.WeakReservedActivation
public import BorrowCheck.LLBC.Proofs.Sim.WeakReservedReturn

@[expose] public section

namespace BorrowCheck.LLBCA

theorem DirectReorgEnd.weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : DirectReorgEnd D Δ Γ Ω Ω')
    (hs : Ω.WeakWellFormed D Δ Γ) : Ω'.WeakWellFormed D Δ Γ := by
  cases h with
  | resBorrowKeep hr hd hl hw =>
      have hsource := hs.read hr
      have hnew := hsource
      simp only [Value.WeakWellFormed] at hnew
      apply hw.weak_runtime_metadata hr hs hnew
      · simp only [Value.toBC]
        exact (BC.Compat.resBorrow rfl
          (.mutBorrow rfl rfl (.refl rfl) (.refl rfl))).trans
          (BC.Compat.resBorrow rfl (.refl rfl)).symm
      · intro e
        cases e with
        | var | deref | loan | bot | cycle | field => rfl
      · exact ⟨rfl, rfl⟩
  | cyclicResBorrowKeep hr hd hl hw =>
      have hnew := hs.read hr
      simp only [Value.WeakWellFormed] at hnew
      apply hw.weak_runtime_metadata hr hs hnew
      · simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
      · intro e
        cases e with
        | var | deref | loan | bot | cycle | field => rfl
      · exact ⟨rfl, rfl⟩
  | activatedResBorrow hr hα hβ hw =>
      rename_i π α α' β β' p f vb
      have hsource := hs.read hr
      have hnew : (Value.activatedResBorrow α' p β' f vb).WeakWellFormed D Δ := by
        refine ⟨?_, hsource.2.1, ?_⟩
        · simpa only [BC.Value.WellFormed] using hsource.1
        · exact hsource.2.2.trans (.mutBorrow rfl rfl (.refl rfl) (.refl rfl))
      apply hw.weak_runtime_metadata hr hs hnew
      · simp only [Value.toBC]
        exact (BC.Compat.resBorrow rfl
          (.mutBorrow rfl rfl (.refl rfl) (.refl rfl))).trans
          (BC.Compat.resBorrow rfl (.refl rfl)).symm
      · intro e
        cases e with
        | var | deref | loan | bot | cycle | field => rfl
      · exact ⟨rfl, rfl⟩
  | resLoanKeep hr hd hl hw =>
      rename_i π vis ℓ α₀ β₀ β α p f ts vc
      have hsource := hs.read hr
      have hnew : (Value.resLoan vis ℓ α₀ none p vc β₀ β f ts).WeakWellFormed D Δ := by
        simpa only [Value.WeakWellFormed] using hsource
      apply hw.weak_runtime_metadata hr hs hnew
      · apply BC.Compat.ofShape hsource.toBC hnew.toBC
        cases vis with
        | false => simp [Value.toBC]
        | true => simp [Value.toBC, BC.Value.shape]
      · intro e
        cases e with
        | var | deref | loan | bot | cycle | field => rfl
      · exact ⟨rfl, rfl⟩
  | activatedResLoan hr hα hβ hw =>
      rename_i π α α' β β' p c f vl
      have hsource := hs.read hr
      have hnew : (Value.activatedResLoan α' p c β' f vl).WeakWellFormed D Δ := by
        refine ⟨?_, hsource.2.1, ?_⟩
        · simpa only [BC.Value.WellFormed] using hsource.1
        · exact hsource.2.2.trans
            ((BC.Compat.mutLoan rfl (.refl rfl)).trans (BC.Compat.mutLoan rfl (.refl rfl)).symm)
      apply hw.weak_runtime_metadata hr hs hnew
      · apply BC.Compat.ofShape hsource.toBC hnew.toBC
        simp [Value.toBC, BC.Value.shape]
      · intro e
        cases e with
        | var | deref | loan | bot | cycle | field => rfl
      · exact ⟨rfl, rfl⟩
  | cyclicResBorrow hl hb hdisj hseq hwl hwb =>
      /- TODO(reserved-weak-resolution-pairing): WeakWellFormed has no CRL/CRB
      future agreement. CRL(unit, true) with disjoint CRB(bool, bool) is weak-WF
      and resolves to ML(unit)/MB(bool, true), which violates mlToMb.
      ReservedWeakResolution.disjoint_reserved_resolution_not_weak proves the
      obstruction independently. Its source cycle is broken; this is not a
      counterexample to the closed statement/block entry invariant. -/
      sorry
  | resBorrowCyclic hl hb hd hborrowEq hcut hloanEq hwrapEq hwrite =>
      subst hborrowEq
      subst hloanEq
      subst hwrapEq
      exact Env.activateCyclic_weak hs hl hb hcut hwrite
  | resBorrowActivate hl hb hd hdisj hseq hborrowEq hloanEq hwrapEq hwl hwb =>
      subst hborrowEq
      subst hloanEq
      subst hwrapEq
      exact Env.activateReserved_weak hs hl hb hdisj hseq hwl hwb
  | cyclicResBorrowMutReturn hl hb hd hcut hsp hsrc houter hsf hβ hv hw =>
      subst hv
      exact Env.reservedReturn_weak hs hl hb hcut hsp hsf hw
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
