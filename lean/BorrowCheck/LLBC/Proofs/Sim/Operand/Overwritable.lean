module

public import BorrowCheck.LLBC.Subtyping
public import BorrowCheck.LLBCA.Overwritable
public import BorrowCheck.LLBC.Proofs.Sim.Operand.Moveable
@[expose] public section

namespace BorrowCheck.LLBCA

theorem Env.NoSharedBorrowFor.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω : Env} {Ω_l : LLBC.Env} {ℓ : LoanId}
    (h : Ω.NoSharedBorrowFor ℓ) (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    Ω_l.NoSharedBorrowFor ℓ := by
  intro π τ hr
  obtain ⟨π_r, α₀, τ₀, α, τ_r, hs⟩ := hEnv.sharedBorrow_origin hr
  exact h π_r α₀ τ₀ α τ_r hs

/-- Overwritability follows concrete erasure without a typing or lifetime invariant. -/
theorem Overwritable.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω : Env} {Ω_l : LLBC.Env} {v : Value} {w : LLBC.Value}
    (h : Overwritable Ω v) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (he : ToLLBC D Δ v w) : LLBC.Overwritable Ω_l w := by
  induction h generalizing w with
  | ifThenElse hv h ih =>
      subst hv
      exact ih (ToLLBC.cases_iff.mp he)
  | lit hv =>
      subst hv
      rw [ToLLBC.cases_iff] at he
      exact .lit he
  | fnPtr hv =>
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', hτs, rfl⟩ := he
      exact .fnPtr rfl
  | var hv h ih =>
      subst hv
      rw [ToLLBC.cases_iff] at he
      exact ih he
  | tuple hv h ih =>
      rename_i vs
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨ws, rfl, he⟩ := he
      refine .tuple rfl ?_
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi' : i < vs.length := by simpa only [he.length_eq] using hi
      exact ih _ (List.getElem_mem hi') (he.get hi' hi)
  | box hv =>
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨id_box, w, rfl, he⟩ := he
      exact .box rfl
  | adt hv h ih =>
      rename_i Τ n cons αs τs υs _ _ _
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', ws, rfl, hAnn, he⟩ := he
      refine .adt rfl ?_
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi' : i < υs.length := by simpa only [he.length_eq] using hi
      exact ih _ (List.getElem_mem hi') (he.get hi' hi)
  | variants hv h ih =>
      rename_i Τ n τs υs V
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', ws, rfl, hAnn, he⟩ := he
      refine .adt rfl ?_
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi' : i < υs.length := by simpa only [he.length_eq] using hi
      exact ih _ (List.getElem_mem hi') (he.get hi' hi)
  | mutBorrow hv =>
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨w, rfl, he⟩ := he
      exact .mutBorrow rfl
  | pinnedMutBorrow hv =>
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨w, rfl, he⟩ := he
      exact .mutBorrow rfl
  | shrBorrow hv =>
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ, rfl, he⟩ := he
      exact .shrBorrow rfl
  | cyclicMutBorrow hv =>
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ, w, rfl, hAnn, he⟩ := he
      exact .cyclicMutBorrow rfl
  | resBorrow hv =>
      subst hv
      obtain ⟨τ, rfl, hc⟩ := ToLLBC.cases_iff.mp he
      exact .resBorrow rfl
  | cyclicResBorrow hv =>
      subst hv
      obtain ⟨τ, rfl, hc⟩ := ToLLBC.cases_iff.mp he
      exact .cyclicResBorrow rfl
  | activatedResBorrow hv h ih | activatedResLoan hv h ih =>
      subst hv
      exact ih (ToLLBC.cases_iff.mp he)
  | deadMutBorrowNone hv | deadShrBorrowNone hv =>
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ, rfl, he⟩ := he
      exact .bot rfl
  | deadMutBorrowSome hv h ih | deadShrBorrowSome hv h ih =>
      subst hv
      rw [ToLLBC.cases_iff] at he
      exact ih he
  | botNone hv =>
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ, rfl, he⟩ := he
      exact .bot rfl
  | botSome hv h ih =>
      subst hv
      rw [ToLLBC.cases_iff] at he
      exact ih he
  | virtualMutLoan hv h ih =>
      subst hv
      rw [ToLLBC.cases_iff] at he
      exact ih he
  | fakeMutLoan hv h ih =>
      subst hv
      rw [ToLLBC.cases_iff] at he
      exact ih he
  | shrLoan hv hn h ih =>
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨w, rfl, he⟩ := he
      exact .shrLoan rfl (hn.toLLBC hEnv) (ih he)

end BorrowCheck.LLBCA

end
