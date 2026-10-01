module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsOrdinary

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem latestFuture_shared
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {old new : BC.Value} {olds news : List BC.Value}
    (h : BC.SharedSubtype D Δ.toBC Γ new old)
    (hs : List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) news olds) :
    BC.SharedSubtype D Δ.toBC Γ (latestFuture new news) (latestFuture old olds) := by
  induction hs generalizing old new with
  | nil => exact h
  | cons hh hs ih => exact ih hh

/-- Checked cyclic representation lowers local BC images in SHARED subtyping.
    Unlike ordinary image transport, this accepts arbitrary pointwise future
    lowering. Source field typing and recursive shared decreases support newly
    exposed constructors; target WF alone would give only compatibility. -/
theorem CyclicRepr.toBC_shared
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α Α' : BC.LftSet} {allow allow' : Bool} {v w : Value}
    (hD : D.WellFormed) (h : CyclicRepr D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α allow) (hw : w.WellFormed D Δ Γ Α' allow') :
    BC.SharedSubtype D Δ.toBC Γ w.toBC v.toBC := by
  cases v with
  | symbolic s l =>
      rw [h.invert]
      exact .refl rfl
  | ifThenElse s b c τ =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hc := hr.toBC_shared hD hv.1 hw.1
      simp only [Value.toBC]
      cases b with
      | false => exact .ifThenElse rfl rfl (.refl rfl) hc
      | true => exact .ifThenElse rfl rfl hc (.refl rfl)
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      cases res with
      | false =>
          cases vis with
          | false => exact .refl (by simp only [Value.toBC])
          | true => exact .refl (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
            (hr.toBC_shared hD hv.2.2.2.1 hw.2.2.2.1) (.refl rfl)
  | resBorrow res_b =>
      obtain ⟨ts', rfl, hts, hviews⟩ := h.invert
      cases res_b with
      | false =>
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
            (latestFuture_shared (.refl rfl) hviews)
      | true =>
          simp only [Value.toBC]
          exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
            (latestFuture_shared (.refl rfl) hviews) (.refl rfl)
  | cyclicResBorrow ℓ b₀ β f p ts =>
      obtain ⟨p', ts', rfl, hp, hts, hviews⟩ := h.invert
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
        (latestFuture_shared (hp.toShared hD hw.2.2.2.2.1) hviews)
  | activatedResLoan α p c β f v =>
      obtain ⟨d, f', rfl, hf, hr⟩ := h.invert
      rcases hf with rfl | ⟨rfl, rfl⟩
      · exact .refl (by simp only [Value.toBC])
      · have hchild := hr.toBC_shared hD hv.2.2.1 hw.2.2.1
        have htyped := hv.2.2.2.toShared hD hv.2.2.1.toBC
        have hfuture : BC.SharedSubtype D Δ.toBC Γ d.toBC f :=
          .transRule (.transRule hchild htyped)
            (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
        simp only [Value.toBC]
        exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl) hfuture
  | activatedResBorrow α p β f v =>
      obtain ⟨d, p', rfl, hp, hr⟩ := h.invert
      have hwp : p'.WellFormed D Δ.toBC := by
        have hh := hw.toBC
        simp only [Value.toBC, BC.Value.WellFormed] at hh
        exact hh.2.1
      simp only [Value.toBC]
      exact .resBorrow rfl rfl (.refl rfl) (.refl rfl) (hp.toShared hD hwp) (.refl rfl)
  | cyclicResLoan vis ℓ β₀ β f ts v =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      cases vis with
      | false => exact .refl (by simp only [Value.toBC])
      | true => exact .refl (by simp only [Value.toBC])
  | lit l | mutLoan vis ℓ α₀ α τ_f τs =>
      rw [h.invert]
      exact .refl rfl
  | var name c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .refl rfl
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      obtain ⟨σ, rfl, hs⟩ := h.invert
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.refl rfl) hs
  | cyclicMutBorrow ℓ α τ_p τ_c c | virtualMutLoan α₀ α c τ_f τs =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .refl rfl
  | deadMutBorrow α τ_p τ_c c | deadShrBorrow α τ c | bot c τ =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .refl rfl
  | box c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .box rfl rfl (hr.toBC_shared hD hv hw)
  | mutBorrow ℓ α₀ α τ c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
        (hr.toBC_shared hD hv.2.2.1 hw.2.2.1)
  | fakeMutLoan α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.refl rfl) (hr.toBC_shared hD hv hw)
  | shrLoan vis ℓ α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      cases vis with
      | false => simpa only [Value.toBC] using hr.toBC_shared hD hv.2 hw.2
      | true =>
          simp only [Value.toBC]
          exact .shrLoan rfl rfl (hr.toBC_shared hD hv.2 hw.2)
  | cyclicMutLoan vis ℓ α τ_f τs =>
      obtain ⟨σ, σs, rfl, hb, hs⟩ := h.invert
      have hlatest := latestFuture_shared hb hs
      cases vis with
      | false => simpa only [Value.toBC] using hlatest
      | true =>
          simp only [Value.toBC]
          exact .mutLoan rfl rfl (.refl rfl) hlatest
  | tuple cs =>
      obtain ⟨ds, rfl, hr⟩ := h.invert
      have hlen := hr.forall₂.length_eq
      simp only [Value.toBC]
      refine .tuple rfl rfl (by simp [hlen]) ?_
      intro i hi
      have hi' : i < ds.length := by simpa using hi
      have hi₀ : i < cs.length := by omega
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
      simpa only [List.getElem_map, List.get_eq_getElem] using
        (hr.forall₂.get hi₀ hi').toBC_shared hD
          (Values.WellFormed.get hv i hi₀) (Values.WellFormed.get hw i hi')
  | adt T c cons αs τs cs =>
      obtain ⟨cons', αs', ds, rfl, hflag, hr⟩ := h.invert
      obtain ⟨⟨T_d, hT, hshape, hαs, hτs, hc, hfields⟩, hcs, hhead⟩ := hv
      have hlen := hr.forall₂.length_eq
      have hsubfields : ∀ i (hi : i < ds.length) (hi₀ : i < cs.length),
          BC.SharedSubtype D Δ.toBC Γ ds[i].toBC cs[i].toBC := by
        intro i hi hi₀
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
        simpa only [List.get_eq_getElem] using
          (hr.forall₂.get hi₀ hi).toBC_shared hD
            (Values.WellFormed.get hcs i hi₀) (Values.WellFormed.get hw.2.1 i hi)
      cases cons with
      | true =>
          have hflag' : cons' = true := by
            rcases hflag with ⟨he, _⟩ | ⟨he, _⟩
            · exact he
            · cases he
          subst cons'
          simp only [Value.toBC]
          refine .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp [hlen]) ?_
          intro i hi
          have hi' : i < ds.length := by simpa using hi
          have hi₀ : i < cs.length := by omega
          simpa only [List.getElem_map] using
            hsubfields i hi' hi₀
      | false =>
          cases cons' with
          | false =>
              have he : αs' = αs := by
                rcases hflag with ⟨_, he⟩ | ⟨_, he, _⟩
                · exact he
                · cases he
              subst αs'
              cases αs with
              | none => exact .refl (by simp only [Value.toBC])
              | some αs => exact .refl (by simp only [Value.toBC])
          | true =>
              have hnone : αs' = none := by
                rcases hflag with ⟨he, _⟩ | ⟨_, _, he⟩
                · cases he
                · exact he
              subst αs'
              cases αs with
              | none => have he := hshape.mpr rfl; cases he
              | some αs =>
                  simp only [Option.getD_some] at hfields
                  obtain ⟨hl, hcompat, htyped⟩ := hfields (T_d.fieldTypes c αs τs) rfl
                  simp only [Value.toBC]
                  refine .consAdt rfl rfl hT (hαs αs rfl) rfl
                    (fun _ _ => .refl rfl) hc rfl (by simp [← hlen, hl]) ?_
                  intro i hi
                  have hi' : i < ds.length := by simpa using hi
                  have hi₀ : i < cs.length := by omega
                  simpa only [List.getElem_map] using
                    BC.SharedSubtype.trans hD (Values.WellFormed.get hw.2.1 i hi').toBC
                      (hsubfields i hi' hi₀)
                      (BC.Subtype.toShared hD (htyped trivial i hi₀ (by omega))
                        (Values.WellFormed.get hcs i hi₀).toBC)
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

end BorrowCheck.LLBCA

end
