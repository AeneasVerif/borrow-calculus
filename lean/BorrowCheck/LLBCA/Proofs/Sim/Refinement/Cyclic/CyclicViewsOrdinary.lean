module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsTyping
public import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The preparatory subset in which each new cyclic base ordinarily refines
    the old base at the empty index, and every new suffix entry is that base.
    The operational representation relation itself requires only shared bounds. -/
def CyclicRepr.OrdinaryBases (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (v w : Value) : Prop :=
  ∀ P vis ℓ α τ_f τs, Read v P (.cyclicMutLoan vis ℓ α τ_f τs) →
    ∃ σ, Read w P (.cyclicMutLoan vis ℓ α σ (List.replicate τs.length σ)) ∧
      BC.Subtype D Δ.toBC Γ ∅ σ τ_f

theorem CyclicRepr.OrdinaryBases.subread
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w c d : Value} {P : PathElems}
    (h : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hc : Read v P c) (hd : Read w P d) :
    CyclicRepr.OrdinaryBases D Δ Γ c d := by
  intro Q vis ℓ α τ_f τs hr
  obtain ⟨σ, hs, hb⟩ := h _ _ _ _ _ _ (hc.append hr)
  obtain ⟨mid, hm, ht⟩ := hs.split
  have heq := hd.det hm
  subst mid
  exact ⟨σ, ht, hb⟩

private theorem latest_repeat (τ : BC.Value) (n : Nat) :
    latestFuture τ (List.replicate n τ) = τ := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- Ordinary decrease for the uniform-base preparatory subset. In particular,
    lowering a shared borrow's current annotation uses Subtype-SharedBorrow,
    whose inner premise is shared subtyping, not ordinary subtyping. -/
theorem CyclicRepr.toBC_subtype
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v w : Value}
    (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α allow)
    (hw : w.WellFormed D Δ Γ Α allow) :
    BC.Subtype D Δ.toBC Γ Α w.toBC v.toBC := by
  cases v with
  | symbolic s l =>
      rw [h.invert]
      exact .refl rfl
  | ifThenElse s b c τ =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (.ifThenElse rfl rfl (.base rfl rfl))
        (.ifThenElse rfl rfl (.base rfl rfl))
      have hc := hr.toBC_subtype hb' hv.1 hw.1
      simp only [Value.toBC]
      cases b with
      | false => exact .ifThenElse rfl rfl (.refl rfl) hc
      | true => exact .ifThenElse rfl rfl hc (.refl rfl)
  | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      cases res with
      | false =>
          cases vis with
          | false => exact .refl (by simp only [Value.toBC])
          | true => exact .refl (by simp only [Value.toBC])
      | true =>
          have hb' := hb.subread (.resLoan rfl rfl (.base rfl rfl))
            (.resLoan rfl rfl (.base rfl rfl))
          simpa only [Value.toBC] using BC.Subtype.resLoan rfl rfl (.refl rfl) (.refl rfl)
            (.refl rfl) (hr.toBC_subtype hb' hv.2.2.2.1 hw.2.2.2.1) (.refl rfl)
  | resBorrow res_b =>
      obtain ⟨ts', rfl, hts, hviews⟩ := h.invert
      rcases hts with rfl | rfl
      · exact .refl rfl
      · cases res_b with
        | false =>
            simp only [Value.toBC, latest_repeat]
            exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
              (hv.2.2.2.2.1.mem_subtype (latestFuture_mem _ _))
        | true =>
            simp only [Value.toBC, latest_repeat]
            exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
              (hv.2.2.2.2.1.mem_subtype (latestFuture_mem _ _)) (.refl rfl)
  | cyclicResBorrow ℓ b₀ β f p ts =>
      obtain ⟨p', ts', rfl, hp, hts, hviews⟩ := h.invert
      rcases hts with rfl | rfl
      · cases ts' with
        | nil =>
            simp only [Value.toBC, latestFuture]
            exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hp
        | cons τ ts => exact .refl (by simp only [Value.toBC, latestFuture])
      · simp only [Value.toBC]
        have hbase : BC.Subtype D Δ.toBC Γ ∅ (latestFuture p' (List.replicate ts.length p)) p := by
          cases ts with
          | nil => exact hp
          | cons τ ts => simpa only [List.length_cons, List.replicate_succ, latestFuture, latest_repeat] using
              (BC.Subtype.refl (D := D) (Δ := Δ.toBC) (Γ := Γ) (Α := ∅) (v₀ := p) rfl)
        exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
          (.trans hbase (hv.2.2.1.mem_subtype (latestFuture_mem p ts)))
  | activatedResLoan α p c β f v =>
      obtain ⟨d, f', rfl, hf, hr⟩ := h.invert
      rcases hf with rfl | ⟨rfl, rfl⟩
      · exact .refl (by simp only [Value.toBC])
      · have hb' := hb.subread (.activatedResLoan rfl rfl (.base rfl rfl))
          (.activatedResLoan rfl rfl (.base rfl rfl))
        have hchild := hr.toBC_subtype hb' hv.2.2.1 hw.2.2.1
        have hfuture : BC.Subtype D Δ.toBC Γ Α d.toBC f :=
          .transRule (.transRule hchild hv.2.2.2)
            (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
        simp only [Value.toBC]
        exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl) hfuture
  | activatedResBorrow =>
      obtain ⟨d, p', rfl, hp, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .resBorrow rfl rfl (.refl rfl) (.refl rfl) hp (.refl rfl)
  | cyclicResLoan vis =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      cases vis with
      | false | true => exact .refl (by simp only [Value.toBC])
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
      have hb' := hb.subread (Read.derefBox rfl rfl (.base rfl rfl))
        (Read.derefBox rfl rfl (.base rfl rfl))
      simp only [Value.toBC]
      exact .box rfl rfl (hr.toBC_subtype hb' hv hw)
  | mutBorrow ℓ α₀ α τ c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl))
        (Read.derefMutBorrow rfl rfl (.base rfl rfl))
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
        (hr.toBC_subtype hb' hv.2.2.1 hw.2.2.1)
  | fakeMutLoan α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl))
        (Read.fakeMutLoan rfl rfl (.base rfl rfl))
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.refl rfl) (hr.toBC_subtype hb' hv hw)
  | shrLoan vis ℓ α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (Read.shrLoan rfl rfl (.base rfl rfl))
        (Read.shrLoan rfl rfl (.base rfl rfl))
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact hr.toBC_subtype hb' hv.2 hw.2
      | true =>
          simp only [Value.toBC]
          exact .shrLoan rfl rfl (.refl rfl) (hr.toBC_subtype hb' hv.2 hw.2)
  | cyclicMutLoan vis ℓ α τ_f τs =>
      obtain ⟨σ, hs, hsub⟩ := hb [] vis ℓ α τ_f τs (.base rfl rfl)
      have heq := Read.det hs (.base rfl rfl)
      subst w
      have hlatest := hv.2.1.mem_subtype (latestFuture_mem τ_f τs)
      have hsub' : BC.Subtype D Δ.toBC Γ Α σ τ_f :=
        hsub.mono_alpha (Finset.empty_subset Α)
      have hs' := BC.Subtype.trans hsub' hlatest
      cases vis with
      | false => simpa only [Value.toBC, latest_repeat] using hs'
      | true =>
          simpa only [Value.toBC, latest_repeat] using
            (BC.Subtype.mutLoan rfl rfl (.refl rfl) hs')
  | tuple cs =>
      obtain ⟨ds, rfl, hr⟩ := h.invert
      have hlen := hr.forall₂.length_eq
      simp only [Value.toBC]
      refine .tuple rfl rfl (by simp [hlen]) ?_
      intro i hi
      have hi' : i < ds.length := by simpa using hi
      have hi₀ : i < cs.length := by omega
      have hb' := hb.subread
        (Read.fieldTuple rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
        (Read.fieldTuple rfl (List.getElem?_eq_getElem hi') rfl (.base rfl rfl))
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
      simpa only [List.getElem_map, List.get_eq_getElem] using
        (hr.forall₂.get hi₀ hi').toBC_subtype hb'
          (Values.WellFormed.get hv i hi₀) (Values.WellFormed.get hw i hi')
  | adt T c cons αs τs cs =>
      obtain ⟨cons', αs', ds, rfl, hflag, hr⟩ := h.invert
      obtain ⟨⟨T_d, hT, hshape, hαs, hτs, hc, hfields⟩, hcs, hhead⟩ := hv
      have hlen := hr.forall₂.length_eq
      have hsubfields : ∀ i (hi : i < ds.length) (hi₀ : i < cs.length),
          BC.Subtype D Δ.toBC Γ Α ds[i].toBC cs[i].toBC := by
        intro i hi hi₀
        have hb' := hb.subread
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
        exact (hr.forall₂.get hi₀ hi).toBC_subtype hb'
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
          simpa only [List.getElem_map] using hsubfields i (by simpa using hi) (by simpa [hlen] using hi)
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
                    BC.Subtype.trans (hsubfields i hi' hi₀) (htyped trivial i hi₀ (by omega))
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

end BorrowCheck.LLBCA

end
