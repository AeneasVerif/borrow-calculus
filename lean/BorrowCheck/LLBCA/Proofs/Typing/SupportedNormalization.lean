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
      exact ⟨Value.WeakWellFormed.bcWellFormed h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  | lit => trivial
  | fnPtr => exact ⟨h.2.1, h.1⟩
  | var name v =>
      obtain ⟨τ, hl, hw, hc, hv⟩ := h
      exact ⟨⟨τ, hl, hw⟩, Value.WeakWellFormed.bcWellFormed hv⟩
  | tuple vs => exact Values.WeakWellFormed.bcWellFormed h
  | box v | fakeMutLoan α v | shrLoan vis ℓ α v =>
      exact Value.WeakWellFormed.bcWellFormed (v := v) h
  | mutLoan | cyclicMutLoan => exact ⟨h.1, fun t ht => (h.2 t ht).1⟩
  | mutBorrow => exact ⟨h.1, h.2.2.1, Value.WeakWellFormed.bcWellFormed h.2.1⟩
  | deadMutBorrow α τ_p_0 p τ_c_0 c => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2⟩
  | cyclicMutBorrow =>
      exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, Value.WeakWellFormed.bcWellFormed h.2.2.1,
        h.2.2.2.2.2.2.2.2⟩
  | virtualMutLoan =>
      exact ⟨Value.WeakWellFormed.bcWellFormed h.1, h.2.2.1, fun t ht => (h.2.2.2 t ht).1⟩
  | shrBorrow => exact ⟨h.2.1, h.2.2⟩
  | deadShrBorrow α τ₀ p => exact ⟨h.1, h.2.2⟩
  | resLoan =>
      exact ⟨h.toBC, Value.WeakWellFormed.bcWellFormed h.1, h.2.1, h.2.2.1,
        h.2.2.2.1, h.2.2.2.2.1, fun t ht => (h.2.2.2.2.2 t ht).1⟩
  | resBorrow => exact ⟨h.toBC, h.2.1, h.2.2.1, fun t ht => (h.2.2.2.2.2 t ht).1⟩
  | activatedResLoan | activatedResBorrow =>
      exact ⟨h.toBC, Value.WeakWellFormed.bcWellFormed h.2.1⟩
  | cyclicResLoan =>
      exact ⟨h.toBC, Value.WeakWellFormed.bcWellFormed h.1, h.2.1, fun t ht => (h.2.2 t ht).1⟩
  | cyclicResBorrow =>
      exact ⟨h.toBC, h.2.1, h.2.2.2.2.1, fun t ht => (h.2.2.2.2.2 t ht).1⟩
  | adt => exact ⟨h.1, h.2.2, Values.WeakWellFormed.bcWellFormed h.2.1⟩
  | bot inner τ =>
      cases inner with
      | none => exact h
      | some v => exact ⟨h.2.2, Value.WeakWellFormed.bcWellFormed h.2.1⟩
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
    cases α with
    | none => exact .empty
    | some α => exact .mem (fun hl => hd.not_live (hlive hl))
  refine ⟨⟨?_, ?_⟩, hdead⟩
  · intro α β hle
    by_cases ha : BC.LftDead Ξ α
    · simpa only [BC.endLifetime, if_pos ha] using
        (BC.LftLe.deadLe (β := BC.endLifetime Ξ β) BC.LftDead.empty)
    · by_cases hb : BC.LftDead Ξ β
      · simpa only [BC.endLifetime, if_neg ha, if_pos hb] using
          (BC.LftLe.deadLe (β := none) (BC.LftDead.leDead (hdead hb) hle))
      · simpa only [BC.endLifetime, if_neg ha, if_neg hb] using hle
  · intro α hd
    by_cases ha : BC.LftDead Ξ α
    · simpa only [BC.endLifetime, if_pos ha] using (BC.LftDead.empty (Γ := Γ))
    · simpa only [BC.endLifetime, if_neg ha] using hd

private theorem bc_valid_mem {Γ : BC.LftCtx} {vs : List BC.Value}
    (h : BC.Values.AllValidLifetimes Γ vs) {v : BC.Value} (hv : v ∈ vs) :
    BC.Value.AllValidLifetimes Γ v := by
  induction vs with
  | nil => cases hv
  | cons a vs ih =>
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h.1
      · exact ih h.2 hv

theorem BC.Value.AllValidLifetimes.noLifetimeFor {Γ : BC.LftCtx} {v : BC.Value}
    (h : BC.Value.AllValidLifetimes Γ v) : v.noLifetimeFor Γ := by
  induction v using BC.Value.induct with
  | symbolic => simp only [BC.Value.noLifetimeFor]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.noLifetimeFor]
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | lit | var | bot => simp only [BC.Value.noLifetimeFor]
  | tuple vs ih | cons T n ts vs iht ih =>
      simp only [BC.Value.noLifetimeFor]
      intro v hv
      exact ih v hv (bc_valid_mem h hv)
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Value.noLifetimeFor]
      exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α p ih | mutLoan α p ih | shrLoan α p ih =>
      simp only [BC.Value.noLifetimeFor]
      exact ⟨h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.noLifetimeFor]
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.noLifetimeFor]
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box p ih => simpa only [BC.Value.noLifetimeFor] using ih h
  | fnPtr ts t ihs ih =>
      simp only [BC.Value.noLifetimeFor]
      exact ⟨fun v hv => ihs v hv (bc_valid_mem h.1 hv), ih h.2⟩
  | adt T αs ts ih =>
      simp only [BC.Value.noLifetimeFor]
      exact ⟨h.1, fun t ht => ih t ht (bc_valid_mem h.2 ht)⟩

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
  | fnPtr f αs τs τ_fn =>
      have hargs : BC.endLftArgs Ξ αs = αs := by
        unfold BC.endLftArgs
        conv_rhs => rw [← List.map_id αs]
        apply List.map_congr_left
        intro α hα
        cases α with
        | none => simp
        | some a =>
            have hlive : BC.LftLiveNonempty Ξ (some a) :=
              (BC.LftLiveOpt.iff_none_or_liveNonempty.mp (hl.1 _ hα)).resolve_left (by simp)
            rw [if_neg hlive.not_dead]
            rfl
      have hτs := fnPtrArgs_endDead_self hl.2.1
      exact .fnPtr rfl (by rw [hargs]) hτs.symm (bc_end_self hl.2.2)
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
              have hargs : BC.endLftArgs Ξ αs = αs := by
                apply List.ext_getElem (by simp [BC.endLftArgs])
                intro i hi hi'
                simp only [BC.endLftArgs, List.getElem_map]
                change BC.endLifetime Ξ αs[i] = αs[i]
                exact BC.endLifetime_eq_self (hl.1 _ (List.getElem_mem hi'))
              have hs := Values.EndLifetimes.refl_of_valid hw.2.1 hl.2.2
              exact .adt rfl (by rw [hargs]) rfl
                (fun i hi => bc_end_self (hl.2.1 _ (List.getElem_mem hi))) rfl
                (fun i hi => hs.get hi hi)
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
