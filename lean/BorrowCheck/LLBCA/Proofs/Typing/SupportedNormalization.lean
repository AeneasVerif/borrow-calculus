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
      exact ⟨Value.WeakWellFormed.bcWellFormed h.1, h.2.1.toL, h.2.2.1, h.2.2.2.2.toL⟩
  | lit => trivial
  | fnPtr => exact ⟨h.2.1.toL, h.1⟩
  | var name v =>
      obtain ⟨τ, hl, hw, hc, hv⟩ := h
      exact ⟨⟨τ, hl, hw⟩, Value.WeakWellFormed.bcWellFormed hv⟩
  | tuple vs => exact Values.WeakWellFormed.bcWellFormed h
  | box v | fakeMutLoan α v | shrLoan vis ℓ α v =>
      exact Value.WeakWellFormed.bcWellFormed (v := v) h
  | mutLoan | cyclicMutLoan => exact ⟨h.1.toL, fun t ht => ((h.2 t ht).1).toL⟩
  | mutBorrow => exact ⟨h.1, h.2.2.1.toL, Value.WeakWellFormed.bcWellFormed h.2.1⟩
  | deadMutBorrow α τ_p_0 p τ_c_0 c => exact ⟨h.1, h.2.1.toL, h.2.2.1.toL, h.2.2.2.2.2.2.toL⟩
  | cyclicMutBorrow =>
      exact ⟨h.1, h.2.2.2.1.toL, h.2.2.2.2.1.toL, Value.WeakWellFormed.bcWellFormed h.2.2.1,
        h.2.2.2.2.2.2.2.2.toL⟩
  | virtualMutLoan =>
      exact ⟨Value.WeakWellFormed.bcWellFormed h.1, h.2.2.1.toL, fun t ht => ((h.2.2.2 t ht).1).toL⟩
  | shrBorrow => exact ⟨h.2.1.toL, h.2.2.toL⟩
  | deadShrBorrow α τ₀ p => exact ⟨h.1.toL, h.2.2.toL⟩
  | resLoan =>
      exact ⟨h.toBC, Value.WeakWellFormed.bcWellFormed h.1, h.2.1, h.2.2.1,
        h.2.2.2.1.toL, h.2.2.2.2.1.toL, fun t ht => ((h.2.2.2.2.2 t ht).1).toL⟩
  | resBorrow => exact ⟨h.toBC, h.2.1.toL, h.2.2.1.toL, fun t ht => ((h.2.2.2.2.2 t ht).1).toL⟩
  | activatedResLoan | activatedResBorrow =>
      exact ⟨h.toBC, Value.WeakWellFormed.bcWellFormed h.2.1⟩
  | cyclicResLoan =>
      exact ⟨h.toBC, Value.WeakWellFormed.bcWellFormed h.1, h.2.1.toL, fun t ht => ((h.2.2 t ht).1).toL⟩
  | cyclicResBorrow =>
      exact ⟨h.toBC, h.2.1.toL, h.2.2.2.2.1.toL, fun t ht => ((h.2.2.2.2.2 t ht).1).toL⟩
  | adt => exact ⟨h.1, (fun _x _hx => (h.2.2 _x _hx).toL), Values.WeakWellFormed.bcWellFormed h.2.1⟩
  | bot inner τ =>
      cases inner with
      | none => exact (show BC.Value.WellFormed D Δ.toBC τ from h).toL
      | some v => exact ⟨h.2.2.toL, Value.WeakWellFormed.bcWellFormed h.2.1⟩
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
  induction v using BC.Value.induct_open generalizing Γ with
  | symbolic => simp only [BC.Value.noLifetimeFor]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      rw [BC.Value.AllValidLifetimes] at h
      simp only [BC.Value.noLifetimeFor]
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | lit | var | bot => simp only [BC.Value.noLifetimeFor]
  | tuple vs ih =>
      rw [BC.Value.AllValidLifetimes, BC.Values.allValid_iff] at h
      simp only [BC.Value.noLifetimeFor]
      exact fun v hv => ih v hv (h v hv)
  | cons T n ts vs _ ih =>
      rw [BC.Value.AllValidLifetimes, BC.Values.allValid_iff] at h
      simp only [BC.Value.noLifetimeFor]
      exact fun v hv => ih v hv (h v hv)
  | mutBorrow α p c ihp ihc =>
      rw [BC.Value.AllValidLifetimes] at h
      simp only [BC.Value.noLifetimeFor]
      exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α p ih =>
      rw [BC.Value.AllValidLifetimes] at h
      simp only [BC.Value.noLifetimeFor]
      exact ⟨h.1, ih h.2⟩
  | mutLoan α p ih =>
      rw [BC.Value.AllValidLifetimes] at h
      simp only [BC.Value.noLifetimeFor]
      exact ⟨h.1, ih h.2⟩
  | shrLoan α p ih =>
      rw [BC.Value.AllValidLifetimes] at h
      simp only [BC.Value.noLifetimeFor]
      exact ⟨h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      rw [BC.Value.AllValidLifetimes] at h
      simp only [BC.Value.noLifetimeFor]
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      rw [BC.Value.AllValidLifetimes] at h
      simp only [BC.Value.noLifetimeFor]
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box p ih =>
      rw [BC.Value.AllValidLifetimes] at h
      simpa only [BC.Value.noLifetimeFor] using ih h
  | fnPtr n C ts t _ _ ihopen =>
      rw [BC.Value.AllValidLifetimes] at h
      obtain ⟨βs, hfresh, hC, hts, ht⟩ := h
      rw [BC.Value.noLifetimeFor]
      rw [BC.Values.allValid_iff] at hts
      refine ⟨βs, hfresh, hC, fun v hv => ?_, (ihopen 0 (βs.map some)).2 ht⟩
      exact (ihopen 0 (βs.map some)).1 v hv (hts _ (List.mem_map_of_mem hv))
  | adt T αs ts ih =>
      rw [BC.Value.AllValidLifetimes, BC.Values.allValid_iff] at h
      simp only [BC.Value.noLifetimeFor]
      exact ⟨h.1, fun t ht => ih t ht (h.2 t ht)⟩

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
      have hτs := fnPtrArgs_endDead_self hl.1
      refine .fnPtr rfl rfl rfl (fun j hj => ?_) (bc_end_self hl.2.1) (bc_end_self hl.2.2)
      have h := congrArg (fun l => l[j]?) hτs
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
        Option.some.injEq] at h
      exact h.symm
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
              have hargs : ∀ i (hi : i < αs.length), αs[i] = Ξ.endLftFree αs[i] := by
                intro i hi
                have hlive := hl.1 αs[i] (List.getElem_mem hi)
                unfold BC.LftCtx.endLftFree
                cases hα : αs[i] with
                | none => exact (ite_self none).symm
                | some a =>
                    rw [hα] at hlive
                    exact (if_neg (fun hd => hd.not_live hlive)).symm
              have hs := Values.EndLifetimes.refl_of_valid hw.2.1 hl.2.2
              exact .adt rfl rfl rfl hargs rfl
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
