module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeEndLifetimes
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBCA.Proofs.Frozen
public import BorrowCheck.LLBCA.Proofs.NoLifetimeValid
public import BorrowCheck.BC.Proofs.Basic
public import BorrowCheck.LLBCA.Proofs.Typing.VariantsTransport

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
theorem Value.WeakWellFormed.bcWellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hD : D.WellFormed)
    (h : v.WeakWellFormed D Δ) : v.BCWellFormed D Δ := by
  cases v with
  | ifThenElse s b v τ_i_0 τ =>
      exact ⟨Value.WeakWellFormed.bcWellFormed hD h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  | lit => trivial
  | fnPtr => exact ⟨h.2.1, h.1⟩
  | var name v =>
      obtain ⟨τ, hl, hw, hc, hv⟩ := h
      exact ⟨⟨τ, hl, hw⟩, Value.WeakWellFormed.bcWellFormed hD hv⟩
  | tuple vs => exact Values.WeakWellFormed.bcWellFormed hD h
  | box v | fakeMutLoan α v | shrLoan vis ℓ α v =>
      exact Value.WeakWellFormed.bcWellFormed (v := v) hD h
  | mutLoan | cyclicMutLoan => exact ⟨h.1, fun t ht => ((h.2 t ht).1)⟩
  | mutBorrow => exact ⟨h.1, h.2.2.1, Value.WeakWellFormed.bcWellFormed hD h.2.1⟩
  | deadMutBorrow α τ_p_0 p τ_c_0 c ov =>
      cases ov with
      | none => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2⟩
      | some w =>
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.1,
            Value.WeakWellFormed.bcWellFormed hD h.2.2.2.2.2.2.2.2⟩
  | cyclicMutBorrow =>
      exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, Value.WeakWellFormed.bcWellFormed hD h.2.2.1,
        h.2.2.2.2.2.2.2.2⟩
  | pinnedMutBorrow =>
      exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, Value.WeakWellFormed.bcWellFormed hD h.2.2.1⟩
  | virtualMutLoan =>
      exact ⟨Value.WeakWellFormed.bcWellFormed hD h.1, h.2.2.1, fun t ht => ((h.2.2.2 t ht).1)⟩
  | shrBorrow => exact ⟨h.2.1, h.2.2⟩
  | deadShrBorrow α τ₀ p ov =>
      cases ov with
      | none => exact ⟨h.1, h.2.2⟩
      | some w => exact ⟨h.1, h.2.2.1, Value.WeakWellFormed.bcWellFormed hD h.2.2.2.2⟩
  | resLoan =>
      exact ⟨BC.Ty.WellFormedL.toLayout h.toBC h.toBC_closed, Value.WeakWellFormed.bcWellFormed hD h.1, h.2.1, h.2.2.1,
        h.2.2.2.1, h.2.2.2.2.1, fun t ht => ((h.2.2.2.2.2 t ht).1)⟩
  | resBorrow => exact ⟨BC.Ty.WellFormedL.toLayout h.toBC h.toBC_closed, h.2.1, h.2.2.1, fun t ht => ((h.2.2.2.2.2 t ht).1)⟩
  | activatedResLoan | activatedResBorrow =>
      exact ⟨BC.Ty.WellFormedL.toLayout h.toBC h.toBC_closed, Value.WeakWellFormed.bcWellFormed hD h.2.1⟩
  | cyclicResLoan =>
      exact ⟨BC.Ty.WellFormedL.toLayout h.toBC h.toBC_closed, Value.WeakWellFormed.bcWellFormed hD h.1, h.2.1, fun t ht => ((h.2.2 t ht).1)⟩
  | cyclicResBorrow =>
      exact ⟨BC.Ty.WellFormedL.toLayout h.toBC h.toBC_closed, h.2.1, h.2.2.2.2.1, fun t ht => ((h.2.2.2.2.2 t ht).1)⟩
  | adt T n cons αs? τs vs ηs ζ φ =>
      obtain ⟨⟨T_d, hd, hs, hα, hτ, hn, hcons, hfield⟩, hvs, hargs⟩ := h
      refine ⟨⟨T_d, hd, hs, fun a t h => let x := hα a t h; ⟨x.1, x.2.1, x.2.2.1⟩, hτ, hn, ?_⟩,
        hargs, Values.WeakWellFormed.bcWellFormed hD hvs⟩
      have hargsL : ∀ τ ∈ τs, BC.Ty.WellFormedL D Δ.toBC τ := fun τ hτ => (hargs τ hτ).toL
      have hc : ∀ τ ∈ τs, τ.Closed := fun τ hτ => (hargs τ hτ).closed
      cases cons with
      | true =>
          obtain ⟨rfl, rfl, rfl⟩ := hcons rfl
          have hnone := hs.mp rfl
          subst hnone
          obtain ⟨hlen, hcomp⟩ := hfield _ rfl
          simp only [↓reduceIte, Option.map_none, Option.getD_none] at hlen hcomp ⊢
          simp only [BC.TypeDecl.fieldTypesExists_replicate_none]
          exact ⟨hlen, hcomp⟩
      | false =>
          obtain ⟨⟨αs, θ₀⟩, rfl⟩ : ∃ h, αs? = some h := by
            cases αs? with
            | none => simp at hs
            | some αs => exact ⟨αs, rfl⟩
          obtain ⟨hlen, hcomp⟩ := hfield _ rfl
          simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
            at hlen hcomp ⊢
          have hadt : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ.toBC :=
            BC.Ty.WellFormedL.adt_iff.mpr
              ⟨⟨T_d, hd, by simpa using (hα αs θ₀ rfl).1.symm, hτ.symm⟩, hargsL⟩
          refine ⟨by rw [hlen]; simp [BC.TypeDecl.fieldTypes, BC.TypeDecl.length_fieldTypesExists],
            fun k hk hk' => ?_⟩
          have hk₀ : k < (T_d.fieldTypes n αs τs).length := by
            simp only [BC.TypeDecl.fieldTypes, BC.TypeDecl.length_fieldTypesExists,
              List.length_map] at hk' ⊢
            exact hk'
          exact (hcomp k hk hk₀).trans
            (BC.TypeDecl.fieldTypesExists_compat_fieldTypes hD hd hτ.symm
              (fun v hv => (hargs v hv).toLayout) k hk' hk₀).symm
  | variants =>
      exact ⟨h.1, h.2.1, Values.WeakWellFormed.bcWellFormed hD h.2.2⟩
  | bot inner τ =>
      cases inner with
      | none => exact (show BC.Ty.WellFormed D Δ.toBC τ from h)
      | some v => exact ⟨h.2.2, Value.WeakWellFormed.bcWellFormed hD h.2.1⟩
termination_by sizeOf v

theorem Values.WeakWellFormed.bcWellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value}
    (hD : D.WellFormed)
    (h : Values.WeakWellFormed D Δ vs) : Values.BCWellFormed D Δ vs := by
  cases vs with
  | nil => trivial
  | cons v vs =>
      exact ⟨Value.WeakWellFormed.bcWellFormed hD h.1, Values.WeakWellFormed.bcWellFormed hD h.2⟩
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
    | emptyDead hempty₀ =>
        subst hempty₀
        exact (.emptyDead rfl)
    | dead hdeq hnot =>
        cases hdeq
        exact .dead rfl (fun hl => hnot (hlive hl))
  refine ⟨⟨?_, ?_⟩, hdead⟩
  · intro α β hle
    by_cases ha : BC.LftDead Ξ α
    · simpa only [BC.LftCtx.endLft, if_pos ha] using
        (BC.LftLe.deadLe (β := BC.LftCtx.endLft Ξ β) (BC.LftDead.emptyDead rfl))
    · by_cases hb : BC.LftDead Ξ β
      · simpa only [BC.LftCtx.endLft, if_neg ha, if_pos hb] using
          (BC.LftLe.deadLe (β := none) (BC.LftDead.leDead (hdead hb) hle))
      · simpa only [BC.LftCtx.endLft, if_neg ha, if_neg hb] using hle
  · intro α hd
    by_cases ha : BC.LftDead Ξ α
    · simpa only [BC.LftCtx.endLft, if_pos ha] using (BC.LftDead.emptyDead (Γ := Γ) rfl)
    · simpa only [BC.LftCtx.endLft, if_neg ha] using hd

private theorem bc_end_self {D : BC.DeclCtx} {Δb : BC.TyVarCtx} (hD : D.WellFormed)
    {Ξ : BC.LftCtx} {τ : BC.Ty}
    (h : BC.Ty.ValidLifetimes Ξ τ) (hw : τ.WellFormed D Δb) : τ.EndLifetimes D Ξ τ :=
  BC.Ty.EndLifetimes.refl_of_noLifetime hD
    (BC.Ty.ValidLifetimes.noLifetimeFor_of_closed τ h (hw.closed τ)) hw

mutual
theorem Value.EndLifetimes.refl_of_valid {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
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
  | deadMutBorrow α τ_p_0 p τ_c_0 c ov =>
      cases ov with
      | none =>
          exact .deadMutBorrowNone rfl rfl (bc_end_self hD hl.2.1 hw.2.2.2.2.1)
            (bc_end_self hD hl.2.2.1 hw.2.1)
            (bc_end_self hD hl.2.2.2.1 hw.2.2.2.2.2.2) (bc_end_self hD hl.2.2.2.2 hw.2.2.1)
      | some w =>
          exact .deadMutBorrowSome rfl rfl (bc_end_self hD hl.2.1 hw.2.2.2.2.1)
            (bc_end_self hD hl.2.2.1 hw.2.1)
            (bc_end_self hD hl.2.2.2.1 hw.2.2.2.2.2.2.1) (bc_end_self hD hl.2.2.2.2.1 hw.2.2.1)
            (Value.EndLifetimes.refl_of_valid hD hw.2.2.2.2.2.2.2.2 hl.2.2.2.2.2)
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
  | pinnedMutBorrow =>
      exact .pinnedMutBorrow rfl rfl
        (bc_end_self hD hl.2.2.1 hw.2.2.2.2.2.2) (bc_end_self hD hl.2.2.2.1 hw.2.2.2.1)
        (bc_end_self hD hl.2.2.2.2.1 hw.2.2.2.2.1)
        (Value.EndLifetimes.refl_of_valid hD hw.2.2.1 hl.2.2.2.2.2)
  | virtualMutLoan =>
      exact .virtualMutLoan rfl rfl (Value.EndLifetimes.refl_of_valid hD hw.1 hl.2.2.1)
        (bc_end_self hD hl.2.2.2.1 hw.2.2.1) rfl
        (fun i hi => bc_end_self hD (hl.2.2.2.2 _ (List.getElem_mem hi))
          (hw.2.2.2 _ (List.getElem_mem hi)).1)
  | fakeMutLoan => exact .fakeMutLoan rfl rfl (Value.EndLifetimes.refl_of_valid hD hw hl.2)
  | shrLoan => exact .shrLoan rfl rfl (Value.EndLifetimes.refl_of_valid hD hw hl.2)
  | shrBorrow =>
      exact .shrBorrow rfl rfl (bc_end_self hD hl.2.1 hw.2.1) (bc_end_self hD hl.2.2.2 hw.2.2)
  | deadShrBorrow α τ₀ p ov =>
      cases ov with
      | none =>
          exact .deadShrBorrowNone rfl rfl (bc_end_self hD hl.2.1 hw.2.2)
            (bc_end_self hD hl.2.2 hw.1)
      | some w =>
          exact .deadShrBorrowSome rfl rfl (bc_end_self hD hl.2.1 hw.2.2.1)
            (bc_end_self hD hl.2.2.1 hw.1)
            (Value.EndLifetimes.refl_of_valid hD hw.2.2.2.2 hl.2.2.2)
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
      have hr := BC.Ty.WellFormed.resLoan_iff.mp hw.1
      exact .activatedResLoan rfl rfl (bc_end_self hD hl.2.2.2.1 hr.2.2.1)
        (bc_end_self hD hl.2.2.2.2.1 hr.2.2.2.1)
        (bc_end_self hD hl.2.2.2.2.2 hr.2.2.2.2.1)
        (Value.EndLifetimes.refl_of_valid hD hw.2.1 hl.2.2.1)
  | activatedResBorrow =>
      have hr := BC.Ty.WellFormed.resBorrow_iff.mp hw.1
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
  | adt T n cons αs ts vs ηs ζ φ =>
      cases cons with
      | true =>
          have he := hw.1.choose_spec.2.1.mp rfl
          subst αs
          obtain ⟨rfl, rfl, rfl⟩ := hw.1.choose_spec.2.2.2.2.2.1 rfl
          have hs := Values.EndLifetimes.refl_of_valid hD hw.2.1 hl.2
          exact .cons rfl rfl rfl (fun _ _ => .refl) rfl (fun i hi => hs.get hi hi)
      | false =>
          cases αs with
          | none =>
              have he := hw.1.choose_spec.2.1.mpr rfl
              cases he
          | some hdr =>
              obtain ⟨αs, θ₀⟩ := hdr
              have hargs : ∀ i (hi : i < αs.length), αs[i] = Ξ.endLft αs[i] := by
                intro i hi
                have hlive := hl.1 αs[i] (List.getElem_mem hi)
                unfold BC.LftCtx.endLft
                cases hα : αs[i] with
                | none => exact (ite_self none).symm
                | some a =>
                    rw [hα] at hlive
                    exact (if_neg (fun hd => hd.not_live (BC.LftValid_some.mp hlive))).symm
              have hs := Values.EndLifetimes.refl_of_valid hD hw.2.1 hl.2.2.2.2
              exact .adt rfl rfl rfl hargs rfl
                (fun i hi => bc_end_self hD (hl.2.1 _ (List.getElem_mem hi))
                  (hw.2.2 _ (List.getElem_mem hi)))
                (bc_end_self hD hl.2.2.1 (hw.1.choose_spec.2.2.1 αs θ₀ rfl).2.2.1) rfl
                (fun i hi => hs.get hi hi) (BC.LftCtx.endLft_eq_self hl.2.2.2.1).symm
  | variants T n ts vs V =>
      have hs := Values.EndLifetimes.refl_of_valid hD hw.2.2 hl.1
      obtain ⟨hnone, ⟨T_d, -, -, hV, -⟩, -⟩ := hw
      have hend : (BC.Ty.variants T ts V).EndLifetimes D Ξ (.variants T ts V) := by
        exact bc_end_self hD hl.2 (hV.variants_phantom hnone)
      exact .variants rfl rfl rfl (fun i hi => hs.get hi hi) hend
  | bot inner τ =>
      cases inner with
      | none => exact .botNone rfl rfl (.refl)
      | some v =>
          exact .botSome rfl rfl (Value.EndLifetimes.refl_of_valid hD hw.2.1 hl) (.refl)
termination_by sizeOf v

theorem Values.EndLifetimes.refl_of_valid {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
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
