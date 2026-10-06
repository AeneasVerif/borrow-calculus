module

public import BorrowCheck.LLBC.Proofs.Lemmas.StatePreservation
public import BorrowCheck.LLBC.Proofs.Lemmas.Assignments
@[expose] public section

namespace BorrowCheck.LLBC

theorem Read.bot_inv {τ : BC.Value} {P : PathElems} {v : Value}
    (h : Read (.bot τ) P v) : P = [] ∧ v = .bot τ := by
  cases h with
  | base hp hv => exact ⟨hp, hv⟩
  | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv
  | fieldTuple hv | fieldAdt hv | resLoan hv | cyclicResLoan hv => cases hv

theorem Read.cyclicMutLoan_inv {ℓ : LoanId} {τ : BC.Value} {P : PathElems} {v : Value}
    (h : Read (.cyclicMutLoan ℓ τ) P v) : P = [] ∧ v = .cyclicMutLoan ℓ τ := by
  cases h with
  | base hp hv => exact ⟨hp, hv⟩
  | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv
  | fieldTuple hv | fieldAdt hv | resLoan hv | cyclicResLoan hv => cases hv

theorem Read.box_cyclicMutLoan {ℓ : LoanId} {τ : BC.Value} {P : PathElems} {v : Value}
    {id_box id'_box : BoxId}
    (h : Read (.box id_box (.cyclicMutLoan ℓ τ)) P (.box id'_box v)) :
    v = .cyclicMutLoan ℓ τ := by
  cases h with
  | base hp hv => exact (Value.box.inj hv).2
  | derefBox hv hp hr =>
      cases hv
      have he := hr.cyclicMutLoan_inv.2
      cases he
  | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | fieldTuple hv | fieldAdt hv
  | resLoan hv | cyclicResLoan hv => cases hv

theorem PlaceEval.box_nil_inv {Ω : Env} {π π' : Path} {k : Capa} {v w : Value}
    {id_box : BoxId}
    (h : PlaceEval Ω π (.box id_box v) [] k w π') :
    w = .box id_box v ∧ π' = π := by
  cases h with
  | base hp hw hπ => exact ⟨hw, hπ⟩
  | derefBox hv hp h => cases hp
  | derefMutBorrow hv | derefShrBorrow hv | enterSharedLoan hv | cyclicMutLoan hv
  | fieldTuple hv | fieldAdt hv | cyclicResBorrow hv | enterReservedLoan hv => cases hv

theorem Place.box_nil_inv {Ω : Env} {x : String} {i : Nat} {k : Capa}
    {v w : Value} {id_box : BoxId} {π : Path} (h : Place Ω ⟨x, []⟩ k w π)
    (hf : Ω.findVarPos x = some i) (hl : Ω.lookup i = some (.box id_box v)) :
    w = .box id_box v ∧ π = ⟨i, []⟩ := by
  cases h with
  | @base j root hj hr hp =>
      have hij : j = i := Option.some.inj (hj.symm.trans hf)
      subst j
      have he : root = .box id_box v := Option.some.inj (hr.symm.trans hl)
      subst root
      exact hp.box_nil_inv

theorem Reorg.stripSharedLoans_of_zero {D : BC.DeclCtx} {Ω Ω' : Env}
    (h : Reorg D Ω Ω') (hzero : Ω.borrowWeight = 0) :
    Ω'.stripSharedLoans = Ω.stripSharedLoans := by
  have hle := h.borrowWeight_le
  exact h.stripSharedLoans_of_weight_eq (by omega)

end BorrowCheck.LLBC

end
