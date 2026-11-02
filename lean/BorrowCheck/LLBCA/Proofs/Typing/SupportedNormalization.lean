module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeEndLifetimes
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBCA.Proofs.Frozen

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A normalizer whose live support contains the checking context only
    removes already-dead names. It may therefore normalize intermediate views
    without changing the checking context. -/
theorem SharedEndCtx.of_liveSubset {Γ Ξ : LftCtx} (hlive : Γ.live ⊆ Ξ.live) :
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
  induction h with
  | lit he => exact .lit he
  | var he => exact .var he
  | tuple he _ ih => exact .tuple he ih
  | mutBorrow he hl _ _ ihp ihc => exact .mutBorrow he hl ihp ihc
  | shrBorrow he hl _ ih => exact .shrBorrow he hl ih
  | mutLoan he hl _ ih => exact .mutLoan he hl ih
  | shrLoan he hl _ ih => exact .shrLoan he hl ih
  | resBorrow he hl hl' _ _ ihp ihf => exact .resBorrow he hl hl' ihp ihf
  | resLoan he hl hl' _ _ _ ihp ihc ihf => exact .resLoan he hl hl' ihp ihc ihf
  | box he _ ih => exact .box he ih
  | adt he hαs _ ih => exact .adt he hαs ih
  | cons he _ ih => exact .cons he ih
  | bot he => exact .bot he
  | symbolic he => exact .symbolic he
  | ifThenElse he _ _ ih₀ ih₁ => exact .ifThenElse he ih₀ ih₁
  | fnPtr he hfr hC _ _ ihs ih => exact .fnPtr he hfr hC ihs ih

private theorem bc_end_self {D : BC.DeclCtx} {Δb : BC.TyVarCtx} (hD : D.WellFormed)
    {Ξ : BC.LftCtx} {τ : BC.Value}
    (h : BC.Value.AllValidLifetimes Ξ τ) (hw : τ.WellFormed D Δb) : τ.EndLifetimes D Ξ τ :=
  BC.Value.EndLifetimes.refl_of_noLifetime hD (BC.Value.AllValidLifetimes.noLifetimeFor h) hw

mutual
theorem Value.EndLifetimes.refl_of_valid {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : LftCtx}
    {v : Value} (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ) (hl : v.AllValidLifetimes Ξ) :
    v.EndLifetimes D Ξ v := by
  cases v with
  | ifThenElse s b v τ_i_0 τ =>
      exact .ifThenElse rfl rfl (Value.EndLifetimes.refl_of_valid hD hw.1 hl.1)
        (bc_end_self hD hl.2.1 hw.2.2.2.2) (bc_end_self hD hl.2.2 hw.2.1)
  | lit => exact .lit rfl rfl
  | fnPtr f τs τ_fn τ_fn_0 =>
      have hτs := fnPtrArgs_endDead_self hl.1
      obtain ⟨_, _, _, _, _, hw₀⟩ := hw.2.2
      refine .fnPtr rfl rfl rfl (fun j hj => ?_) (bc_end_self hD hl.2.1 hw.2.1)
        (bc_end_self hD hl.2.2 hw₀)
      have h := congrArg (fun l => l[j]?) hτs
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
        Option.some.injEq] at h
      exact h.symm
  | var name v =>
      obtain ⟨τ, ht, hτ, hc, hv⟩ := hw
      exact .var rfl rfl (Value.EndLifetimes.refl_of_valid hD hv hl)
  | tuple vs =>
      have hs := Values.EndLifetimes.refl_of_valid hD hw hl
      exact .tuple rfl rfl rfl (fun i hi => hs.get hi hi)
  | box v => exact .box rfl rfl (Value.EndLifetimes.refl_of_valid hD hw hl)
  | mutLoan =>
      exact .mutLoan rfl rfl (bc_end_self hD hl.2.2.1 hw.1) rfl
        (fun i hi => bc_end_self hD (hl.2.2.2 _ (List.getElem_mem hi))
          (hw.2 _ (List.getElem_mem hi)).1)
  | mutBorrow =>
      exact .mutBorrow rfl rfl (bc_end_self hD hl.2.2.1 hw.2.2.2.2)
        (bc_end_self hD hl.2.2.2.1 hw.2.2.1)
        (Value.EndLifetimes.refl_of_valid hD hw.2.1 hl.2.2.2.2)
  | deadMutBorrow α τ_p_0 p τ_c_0 c =>
      exact .deadMutBorrow rfl rfl (bc_end_self hD hl.2.1 hw.2.2.2.2.1)
        (bc_end_self hD hl.2.2.1 hw.2.1)
        (bc_end_self hD hl.2.2.2.1 hw.2.2.2.2.2.2) (bc_end_self hD hl.2.2.2.2 hw.2.2.1)
  | cyclicMutLoan =>
      exact .cyclicMutLoan rfl (by rw [BC.LftSet.validIn_eq_self hl.2.1])
        (bc_end_self hD hl.2.2.1 hw.1) rfl
        (fun i hi => bc_end_self hD (hl.2.2.2 _ (List.getElem_mem hi))
          (hw.2 _ (List.getElem_mem hi)).1)
  | cyclicMutBorrow =>
      exact .cyclicMutBorrow rfl (by rw [BC.LftSet.validIn_eq_self hl.2.1])
        (bc_end_self hD hl.2.2.1 hw.2.2.2.2.2.2.1) (bc_end_self hD hl.2.2.2.1 hw.2.2.2.1)
        (bc_end_self hD hl.2.2.2.2.1 hw.2.2.2.2.2.2.2.2)
        (bc_end_self hD hl.2.2.2.2.2.1 hw.2.2.2.2.1)
        (Value.EndLifetimes.refl_of_valid hD hw.2.2.1 hl.2.2.2.2.2.2)
  | virtualMutLoan =>
      exact .virtualMutLoan rfl rfl (Value.EndLifetimes.refl_of_valid hD hw.1 hl.2.2.1)
        (bc_end_self hD hl.2.2.2.1 hw.2.2.1) rfl
        (fun i hi => bc_end_self hD (hl.2.2.2.2 _ (List.getElem_mem hi))
          (hw.2.2.2 _ (List.getElem_mem hi)).1)
  | fakeMutLoan => exact .fakeMutLoan rfl rfl (Value.EndLifetimes.refl_of_valid hD hw hl.2)
  | shrLoan => exact .shrLoan rfl rfl (Value.EndLifetimes.refl_of_valid hD hw hl.2)
  | shrBorrow =>
      exact .shrBorrow rfl rfl (bc_end_self hD hl.2.1 hw.2.1) (bc_end_self hD hl.2.2.2 hw.2.2)
  | deadShrBorrow α τ₀ p =>
      exact .deadShrBorrow rfl rfl (bc_end_self hD hl.2.1 hw.2.2) (bc_end_self hD hl.2.2 hw.1)
  | resLoan =>
      exact .resLoan rfl rfl (bc_end_self hD hl.2.2.2.2.2.1 hw.2.2.2.1)
        (Value.EndLifetimes.refl_of_valid hD hw.1 hl.2.2.2.2.1)
        (bc_end_self hD hl.2.2.2.2.2.2.1 hw.2.2.2.2.1) rfl
        (fun i hi => bc_end_self hD (hl.2.2.2.2.2.2.2 _ (List.getElem_mem hi))
          (hw.2.2.2.2.2 _ (List.getElem_mem hi)).1)
  | resBorrow =>
      exact .resBorrow rfl rfl (bc_end_self hD hl.2.2.2.2.1 hw.2.1) rfl
        (fun i hi => bc_end_self hD (hl.2.2.2.2.2.2.2 _ (List.getElem_mem hi))
          (hw.2.2.2.2.2 _ (List.getElem_mem hi)).1)
        (bc_end_self hD hl.2.2.2.2.2.1 hw.2.2.2.2.1) (bc_end_self hD hl.2.2.2.2.2.2.1 hw.2.2.1)
  | activatedResLoan =>
      have hr := BC.Value.WellFormed.resLoan_iff.mp hw.1
      exact .activatedResLoan rfl rfl (bc_end_self hD hl.2.2.2.1 hr.2.2.1)
        (bc_end_self hD hl.2.2.2.2.1 hr.2.2.2.1)
        (bc_end_self hD hl.2.2.2.2.2 hr.2.2.2.2.1)
        (Value.EndLifetimes.refl_of_valid hD hw.2.1 hl.2.2.1)
  | activatedResBorrow =>
      have hr := BC.Value.WellFormed.resBorrow_iff.mp hw.1
      exact .activatedResBorrow rfl rfl (bc_end_self hD hl.2.2.2.1 hr.2.1)
        (bc_end_self hD hl.2.2.2.2 hr.2.2.1)
        (Value.EndLifetimes.refl_of_valid hD hw.2.1 hl.2.2.1)
  | cyclicResLoan =>
      exact .cyclicResLoan rfl (by rw [BC.LftSet.validIn_eq_self hl.2.2.1])
        (bc_end_self hD hl.2.2.2.2.1 hw.2.1) rfl
        (fun i hi => bc_end_self hD (hl.2.2.2.2.2 _ (List.getElem_mem hi))
          (hw.2.2 _ (List.getElem_mem hi)).1)
        (Value.EndLifetimes.refl_of_valid hD hw.1 hl.2.2.2.1)
  | cyclicResBorrow =>
      exact .cyclicResBorrow rfl (by rw [BC.LftSet.validIn_eq_self hl.2.2.1])
        (bc_end_self hD hl.2.2.2.2.2.1 hw.2.2.2.2.1) rfl
        (fun i hi => bc_end_self hD (hl.2.2.2.2.2.2 _ (List.getElem_mem hi))
          (hw.2.2.2.2.2 _ (List.getElem_mem hi)).1)
        (bc_end_self hD hl.2.2.2.1 hw.2.2.2.1) (bc_end_self hD hl.2.2.2.2.1 hw.2.1)
  | adt T n cons αs ts vs ηs τ_h_0? =>
      cases cons with
      | true =>
          have he := hw.1.choose_spec.2.1.mp rfl
          subst αs
          have hs := Values.EndLifetimes.refl_of_valid hD hw.2.1 hl.1
          exact .cons rfl rfl rfl (fun _ _ => .refl rfl) rfl (fun i hi => hs.get hi hi)
      | false =>
          cases αs with
          | none =>
              have he := hw.1.choose_spec.2.1.mpr rfl
              cases he
          | some αs =>
              have hargs : ∀ i (hi : i < αs.length), αs[i] = Ξ.endLft αs[i] := by
                intro i hi
                have hlive := hl.1 αs[i] (List.getElem_mem hi)
                unfold BC.LftCtx.endLft
                cases hα : αs[i] with
                | none => exact (ite_self none).symm
                | some a =>
                    rw [hα] at hlive
                    exact (if_neg (fun hd => hd.not_live hlive)).symm
              have hs := Values.EndLifetimes.refl_of_valid hD hw.2.1 hl.2.2.1
              have hpin : τ_h_0? = none ∧ τ_h_0? = none ∨
                  ∃ τ_h_0 τ'_h_0, τ_h_0? = some τ_h_0 ∧ τ_h_0? = some τ'_h_0 ∧
                    BC.Value.EndLifetimes D Ξ τ_h_0 τ'_h_0 := by
                rcases τ_h_0? with _ | τ_h_0
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨τ_h_0, τ_h_0, rfl, rfl,
                    bc_end_self hD (hl.2.2.2.2 τ_h_0 rfl) (Value.WeakWellFormed.pin_wf hw)⟩
              exact .adt rfl rfl rfl hargs rfl
                (fun i hi => bc_end_self hD (hl.2.1 _ (List.getElem_mem hi))
                  (hw.2.2.1 _ (List.getElem_mem hi))) rfl
                (fun i hi => hs.get hi hi) hpin
  | bot inner τ =>
      cases inner with
      | none => exact .botNone rfl rfl (.refl rfl)
      | some v =>
          exact .botSome rfl rfl (Value.EndLifetimes.refl_of_valid hD hw.2.1 hl) (.refl rfl)
termination_by sizeOf v

theorem Values.EndLifetimes.refl_of_valid {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : LftCtx}
    {vs : List Value} (hD : D.WellFormed) (hw : Values.WeakWellFormed D Δ vs)
    (hl : Values.AllValidLifetimes Ξ vs) :
    List.Forall₂ (Value.EndLifetimes D Ξ) vs vs := by
  cases vs with
  | nil => exact .nil
  | cons v vs =>
      exact .cons (Value.EndLifetimes.refl_of_valid hD hw.1 hl.1)
        (Values.EndLifetimes.refl_of_valid hD hw.2 hl.2)
termination_by sizeOf vs
end

end BorrowCheck.LLBCA

end
