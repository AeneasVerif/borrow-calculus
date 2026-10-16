module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeEndLifetimes
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBCA.Proofs.Frozen

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
theorem Value.WeakWellFormed.bcWellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) : v.BCWellFormed D Δ := by
  cases v with
  | ifThenElse s b v τ_i_0 τ =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | lit => trivial
  | fnPtr =>
    -- TODO(fnptr): function-pointer case not yet ported to the open-binders rules.
    sorry
  | var name v =>
      obtain ⟨τ, hl, hw, hc, hv⟩ := h
      exact ⟨⟨τ, hl, hw⟩, Value.WeakWellFormed.bcWellFormed hv⟩
  | tuple vs => exact Values.WeakWellFormed.bcWellFormed h
  | box v | fakeMutLoan α v | shrLoan vis ℓ α v =>
      exact Value.WeakWellFormed.bcWellFormed (v := v) h
  | mutLoan | cyclicMutLoan =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | mutBorrow =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | deadMutBorrow α τ_p_0 p τ_c_0 c =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cyclicMutBorrow =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | virtualMutLoan =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | shrBorrow =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | deadShrBorrow α τ₀ p =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resLoan =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resBorrow =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | activatedResLoan | activatedResBorrow =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cyclicResLoan =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cyclicResBorrow =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | adt =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | bot inner τ =>
      cases inner with
      | none =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | some v =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
termination_by sizeOf v

theorem Values.WeakWellFormed.bcWellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value}
    (h : Values.WeakWellFormed D Δ vs) : Values.BCWellFormed D Δ vs := by
  cases vs with
  | nil => trivial
  | cons v vs =>
      exact ⟨Value.WeakWellFormed.bcWellFormed h.1, Values.WeakWellFormed.bcWellFormed h.2⟩
termination_by sizeOf vs
end

/-- A normalizer whose live support contains the checking context only
    removes already-dead names. It may therefore normalize intermediate views
    without changing the checking context. -/
theorem SharedEndCtx.of_liveSubset {Γ Ξ : BC.LftCtx} (hlive : Γ.live ⊆ Ξ.live) :
    SharedEndCtx Γ Γ Ξ := by
  classical
  have hdead : ∀ {α}, BC.LftDead Ξ α → BC.LftDead Γ α := by
    intro α hd
    cases hd with
    | empty => exact .empty
    | mem hnot => exact .mem (fun hl => hnot (hlive hl))
  refine ⟨⟨?_, ?_⟩, hdead⟩
  · intro α β hle
    by_cases ha : BC.LftDead Ξ α
    · simpa only [BC.LftCtx.endLft, if_pos ha] using
        (BC.LftLe.deadLe (β := BC.LftCtx.endLft Ξ β) BC.LftDead.empty)
    · by_cases hb : BC.LftDead Ξ β
      · simpa only [BC.LftCtx.endLft, if_neg ha, if_pos hb] using
          (BC.LftLe.deadLe (β := none) (BC.LftDead.leDead (hdead hb) hle))
      · simpa only [BC.LftCtx.endLft, if_neg ha, if_neg hb] using hle
  · intro α hd
    by_cases ha : BC.LftDead Ξ α
    · simpa only [BC.LftCtx.endLft, if_pos ha] using (BC.LftDead.empty (Γ := Γ))
    · simpa only [BC.LftCtx.endLft, if_neg ha] using hd


theorem BC.Value.AllValidLifetimes.noLifetimeFor {Γ : BC.LftCtx} {v : BC.Value}
    (h : BC.Value.AllValidLifetimes Γ v) : v.noLifetimeFor Γ := by
  induction v using BC.Value.induct with
  | symbolic => simp only [BC.Value.noLifetimeFor]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | lit | var | bot => simp only [BC.Value.noLifetimeFor]
  | tuple vs ih | cons T n ts vs iht ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | mutBorrow α p c ihp ihc =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | shrBorrow α p ih | mutLoan α p ih | shrLoan α p ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resLoan α p c β f ihp ihc ihf =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resBorrow α p β f ihp ihf =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | box p ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | fnPtr n C ts t ihs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | adt T αs ts ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

private theorem bc_end_self {D : BC.DeclCtx} {Ξ : BC.LftCtx} {τ : BC.Value}
    (h : BC.Value.AllValidLifetimes Ξ τ) : τ.EndLifetimes D Ξ τ :=
  BC.Value.EndLifetimes.refl_of_noLifetime (BC.Value.AllValidLifetimes.noLifetimeFor h)

mutual
theorem Value.EndLifetimes.refl_of_valid {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {v : Value} (hw : v.WeakWellFormed D Δ) (hl : v.AllValidLifetimes Ξ) :
    v.EndLifetimes D Ξ v := by
  cases v with
  | ifThenElse s b v τ_i_0 τ =>
      exact .ifThenElse rfl rfl (Value.EndLifetimes.refl_of_valid hw.1 hl.1)
        (bc_end_self hl.2.1) (bc_end_self hl.2.2)
  | lit => exact .lit rfl rfl
  | fnPtr f τs τ_fn τ_fn_0 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | var name v =>
      obtain ⟨τ, ht, hτ, hc, hv⟩ := hw
      exact .var rfl rfl (Value.EndLifetimes.refl_of_valid hv hl)
  | tuple vs =>
      have hs := Values.EndLifetimes.refl_of_valid hw hl
      exact .tuple rfl rfl rfl (fun i hi => hs.get hi hi)
  | box v => exact .box rfl rfl (Value.EndLifetimes.refl_of_valid hw hl)
  | mutLoan =>
      exact .mutLoan rfl rfl (bc_end_self hl.2.2.1) rfl
        (fun i hi => bc_end_self (hl.2.2.2 _ (List.getElem_mem hi)))
  | mutBorrow =>
      exact .mutBorrow rfl rfl (bc_end_self hl.2.2.1) (bc_end_self hl.2.2.2.1)
        (Value.EndLifetimes.refl_of_valid hw.2.1 hl.2.2.2.2)
  | deadMutBorrow α τ_p_0 p τ_c_0 c =>
      exact .deadMutBorrow rfl rfl (bc_end_self hl.2.1) (bc_end_self hl.2.2.1)
        (bc_end_self hl.2.2.2.1) (bc_end_self hl.2.2.2.2)
  | cyclicMutLoan =>
      exact .cyclicMutLoan rfl (by rw [BC.LftSet.validIn_eq_self hl.2.1])
        (bc_end_self hl.2.2.1) rfl
        (fun i hi => bc_end_self (hl.2.2.2 _ (List.getElem_mem hi)))
  | cyclicMutBorrow =>
      exact .cyclicMutBorrow rfl (by rw [BC.LftSet.validIn_eq_self hl.2.1])
        (bc_end_self hl.2.2.1) (bc_end_self hl.2.2.2.1) (bc_end_self hl.2.2.2.2.1)
        (bc_end_self hl.2.2.2.2.2.1)
        (Value.EndLifetimes.refl_of_valid hw.2.2.1 hl.2.2.2.2.2.2)
  | virtualMutLoan =>
      exact .virtualMutLoan rfl rfl (Value.EndLifetimes.refl_of_valid hw.1 hl.2.2.1)
        (bc_end_self hl.2.2.2.1) rfl (fun i hi => bc_end_self (hl.2.2.2.2 _ (List.getElem_mem hi)))
  | fakeMutLoan => exact .fakeMutLoan rfl rfl (Value.EndLifetimes.refl_of_valid hw hl.2)
  | shrLoan => exact .shrLoan rfl rfl (Value.EndLifetimes.refl_of_valid hw hl.2)
  | shrBorrow => exact .shrBorrow rfl rfl (bc_end_self hl.2.1) (bc_end_self hl.2.2.2)
  | deadShrBorrow α τ₀ p => exact .deadShrBorrow rfl rfl (bc_end_self hl.2.1) (bc_end_self hl.2.2)
  | resLoan =>
      exact .resLoan rfl rfl (bc_end_self hl.2.2.2.2.2.1)
        (Value.EndLifetimes.refl_of_valid hw.1 hl.2.2.2.2.1) (bc_end_self hl.2.2.2.2.2.2.1) rfl
        (fun i hi => bc_end_self (hl.2.2.2.2.2.2.2 _ (List.getElem_mem hi)))
  | resBorrow =>
      exact .resBorrow rfl rfl (bc_end_self hl.2.2.2.2.1) rfl
        (fun i hi => bc_end_self (hl.2.2.2.2.2.2.2 _ (List.getElem_mem hi)))
        (bc_end_self hl.2.2.2.2.2.1) (bc_end_self hl.2.2.2.2.2.2.1)
  | activatedResLoan =>
      exact .activatedResLoan rfl rfl (bc_end_self hl.2.2.2.1) (bc_end_self hl.2.2.2.2.1)
        (bc_end_self hl.2.2.2.2.2) (Value.EndLifetimes.refl_of_valid hw.2.1 hl.2.2.1)
  | activatedResBorrow =>
      exact .activatedResBorrow rfl rfl (bc_end_self hl.2.2.2.1) (bc_end_self hl.2.2.2.2)
        (Value.EndLifetimes.refl_of_valid hw.2.1 hl.2.2.1)
  | cyclicResLoan =>
      exact .cyclicResLoan rfl (by rw [BC.LftSet.validIn_eq_self hl.2.2.1])
        (bc_end_self hl.2.2.2.2.1) rfl
        (fun i hi => bc_end_self (hl.2.2.2.2.2 _ (List.getElem_mem hi)))
        (Value.EndLifetimes.refl_of_valid hw.1 hl.2.2.2.1)
  | cyclicResBorrow =>
      exact .cyclicResBorrow rfl (by rw [BC.LftSet.validIn_eq_self hl.2.2.1])
        (bc_end_self hl.2.2.2.2.2.1) rfl
        (fun i hi => bc_end_self (hl.2.2.2.2.2.2 _ (List.getElem_mem hi)))
        (bc_end_self hl.2.2.2.1) (bc_end_self hl.2.2.2.2.1)
  | adt T n cons αs ts vs =>
      cases cons with
      | true =>
          have he := hw.1.choose_spec.2.1.mp rfl
          subst αs
          have hs := Values.EndLifetimes.refl_of_valid hw.2.1 hl
          exact .cons rfl rfl rfl (fun _ _ => .refl rfl) rfl (fun i hi => hs.get hi hi)
      | false =>
          cases αs with
          | none =>
              have he := hw.1.choose_spec.2.1.mpr rfl
              cases he
          | some αs =>
            -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
            sorry
  | bot inner τ =>
      cases inner with
      | none => exact .botNone rfl rfl (.refl rfl)
      | some v => exact .botSome rfl rfl (Value.EndLifetimes.refl_of_valid hw.2.1 hl) (.refl rfl)
termination_by sizeOf v

theorem Values.EndLifetimes.refl_of_valid {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {vs : List Value} (hw : Values.WeakWellFormed D Δ vs) (hl : Values.AllValidLifetimes Ξ vs) :
    List.Forall₂ (Value.EndLifetimes D Ξ) vs vs := by
  cases vs with
  | nil => exact .nil
  | cons v vs =>
      exact .cons (Value.EndLifetimes.refl_of_valid hw.1 hl.1)
        (Values.EndLifetimes.refl_of_valid hw.2 hl.2)
termination_by sizeOf vs
end

end BorrowCheck.LLBCA

end
