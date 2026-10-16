module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.CycleCreation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.RuntimeSequence
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.ReservedCyclicActivation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.ReservedActivation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.ReservedReturn
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.EnlargeCycle
@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Env.resolveReserved_identity_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value}
    {current : Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hto : current.toBC = latestFuture p ts_b)
    (hwl : EnvWrite Ω π_l (.mutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b_0 f_b current) Ω₂) :
    Ω₂.WeakWellFormed D Δ Γ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem DirectReorgEnd.weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : DirectReorgEnd D Δ Γ Ω Ω')
    (hs : Ω.WeakWellFormed D Δ Γ) : Ω'.WeakWellFormed D Δ Γ := by
  cases h with
  | resBorrowKeep hr hd hl hw =>
      rename_i π res_b ℓ α₀ α β₀ β p f₀ f ts
      have hsource := hs.read hr
      have hnew := hsource
      simp only [Value.WeakWellFormed] at hnew
      apply hw.weak_runtime_metadata hr hs hnew
      · cases res_b with
        | false =>
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
        | true =>
            simp only [Value.toBC]
            exact (BC.Compat.resBorrow rfl
              (.mutBorrow rfl rfl (.refl rfl) (.refl rfl))).trans
              (BC.Compat.resBorrow rfl (.refl rfl)).symm
      · intro e
        cases e with
        | var | deref | loan | bot | cycle | field | ifThenElse => rfl
      · exact ⟨rfl, rfl⟩
  | cyclicResBorrowKeep hr hd hl hw =>
      have hnew := hs.read hr
      simp only [Value.WeakWellFormed] at hnew
      apply hw.weak_runtime_metadata hr hs hnew
      · simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
      · intro e
        cases e with
        | var | deref | loan | bot | cycle | field | ifThenElse => rfl
      · exact ⟨rfl, rfl⟩
  | activatedResBorrow hr hα hβ hw =>
      rename_i π α α' β β' p f vb
      have hsource := hs.read hr
      have hnew : (Value.activatedResBorrow α' p β' f vb).WeakWellFormed D Δ := by
        refine ⟨?_, hsource.2.1, ?_⟩
        · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        · exact hsource.2.2.trans (.mutBorrow rfl rfl (.refl rfl) (.refl rfl))
      apply hw.weak_runtime_metadata hr hs hnew
      · simp only [Value.toBC]
        exact (BC.Compat.resBorrow rfl
          (.mutBorrow rfl rfl (.refl rfl) (.refl rfl))).trans
          (BC.Compat.resBorrow rfl (.refl rfl)).symm
      · intro e
        cases e with
        | var | deref | loan | bot | cycle | field | ifThenElse => rfl
      · exact ⟨rfl, rfl⟩
  | resLoanKeep hr hd hl hw =>
      rename_i π res vis ℓ α₀ β₀ α β p f ts vc
      have hsource := hs.read hr
      have hnew : (Value.resLoan res ℓ α₀ none p vc vis β₀ β f ts).WeakWellFormed D Δ := by
        simpa only [Value.WeakWellFormed] using hsource
      apply hw.weak_runtime_metadata hr hs hnew
      · apply BC.Compat.ofShapeRec hsource.toBC hnew.toBC
        cases res with
        | false =>
            cases vis with
            | false => simp [Value.toBC]
            | true => simp [Value.toBC]
        | true => simp [Value.toBC, BC.Value.shape]
      · intro e
        cases e with
        | var | deref | loan | bot | cycle | field | ifThenElse => rfl
      · exact ⟨rfl, rfl⟩
  | activatedResLoan hr hα hβ hw =>
      rename_i π α α' β β' p c f vl
      have hsource := hs.read hr
      have hnew : (Value.activatedResLoan α' p c β' f vl).WeakWellFormed D Δ := by
        refine ⟨?_, hsource.2.1, ?_⟩
        · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        · exact hsource.2.2.trans
            ((BC.Compat.mutLoan rfl (.refl rfl)).trans (BC.Compat.mutLoan rfl (.refl rfl)).symm)
      apply hw.weak_runtime_metadata hr hs hnew
      · apply BC.Compat.ofShapeRec hsource.toBC hnew.toBC
        simp [Value.toBC, BC.Value.shape]
      · intro e
        cases e with
        | var | deref | loan | bot | cycle | field | ifThenElse => rfl
      · exact ⟨rfl, rfl⟩
  | cyclicResBorrow hl hb hdisj hsrc houter hseq hwl hwb =>
      rename_i π_l π_b π_src vis ℓ Α_c β₀ β_l β_b f_l f_b_0 f_b p ts_l ts_b current returned v_src
        Ω₁ P_src Α_b
      obtain ⟨Ωprep, hparent⟩ := hl.write_exists
        (new := .cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l returned)
      have hinner : Write (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current) [.loan] returned
          (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l returned) :=
        .cyclicResLoan rfl rfl rfl (.base rfl rfl)
      have hread := hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))
      have hwrite := EnvWrite.append hl hinner hparent
      have hprep := hseq.write_weak (Finset.Subset.refl _) hs hread hwrite
      exact Env.resolveReserved_identity_weak hprep hparent.readback
        ((hparent.read_disjoint hdisj).mpr hb) hdisj hseq.latest_toBC
        (hparent.replace hwl) hwb
  | resBorrowCyclic hl hb hd hbareEq hborrowEq hcut hβEq hVisEq hloanEq hfutureEq hwrapEq hwrite =>
      subst hbareEq
      subst hborrowEq
      subst hβEq
      subst hVisEq
      subst hloanEq
      subst hfutureEq
      subst hwrapEq
      exact Env.activateCyclic_weak hs hl hb hcut hwrite
  | resBorrowActivate hl hb hd hdisj hsrc houter hseq hbareEq hborrowEq hβEq hVisEq hloanEq hfutureEq hwrapEq hwl hwb =>
      subst hbareEq
      subst hborrowEq
      subst hβEq
      subst hVisEq
      subst hloanEq
      subst hfutureEq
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
  | enlargeCyclicSets he => exact hs.enlargeCyclicSets he

theorem ReorgEnd.weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : ReorgEnd D Δ Γ Ω Ω')
    (hs : Ω.WeakWellFormed D Δ Γ) : Ω'.WeakWellFormed D Δ Γ := by
  induction h with
  | refl => exact hs
  | tail hprefix hlast ih => exact hlast.weak_preservation ih

end BorrowCheck.LLBCA

end
