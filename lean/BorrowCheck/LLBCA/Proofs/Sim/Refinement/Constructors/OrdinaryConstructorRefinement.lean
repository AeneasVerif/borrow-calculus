module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.OrdinaryObservation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorPullback
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.BC


@[simp] private theorem map_toFree?_map_ofOpt (αs : List (Option Lifetime)) :
    (αs.map LftVar.ofOpt).map LftVar.toFree? = αs := by
  simp only [List.map_map, Function.comp_def, LftVar.toFree?_ofOpt, List.map_id']

theorem SourceConstructorRefines.reverse_subtype
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {old new : Ty}
    (hD : D.WellFormed) (hw : old.WellFormed D Δ) (hl : old.ValidLifetimes Γ)
    (h : SourceConstructorRefines D Γ old new) (hs : SharedSubtype D Δ Γ old new)
    (hg : ConstructorRefines D old new ∨ AccessCoherent D Δ Γ old) :
    Subtype D Δ Γ Α old new := by
  classical
  by_cases he : new = old
  · exact .reflOld he.symm
  have hnw := h.wellFormed hD hw
  cases old with
  | symbolic | ifThenElse =>
      obtain ⟨n, hn⟩ := h.sourceDepth_of_ne he
      simp only [Ty.sourceDepth, reduceCtorEq] at hn
  | lit | var | bot | fnPtr => exact (he (h.eq_of_opaque trivial)).elim
  | box c =>
      obtain ⟨d, rfl, hc⟩ := h.box_inv
      obtain ⟨c', heq, hs'⟩ := hs.box_source (by intros; simp) (by intros; simp) (by intros; simp)
      cases heq
      have hguard : ConstructorRefines D c d ∨ AccessCoherent D Δ Γ c := by
        rcases hg with hg | hg
        · left
          simpa only [ConstructorRefines] using hg
        · exact .inr hg.box
      exact .box rfl rfl (hc.reverse_subtype hD (Ty.WellFormed.box_iff.mp hw) hl.unfoldStep hs' hguard)
  | mutBorrow a p c =>
      cases a with
      | none => exact (he (h.eq_of_opaque trivial)).elim
      | some a =>
          obtain ⟨a, rfl⟩ := LftVar.free_of_LC_nil (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.2
          obtain ⟨d, rfl, hc⟩ := h.mutBorrow_inv
          obtain ⟨current, heq, hs'⟩ := hs.borrowCurrent (LftValidV_free.mp hl.unfoldStep.1)
          simp only [Ty.borrowCurrent] at heq
          cases Option.some.inj heq
          have hguard : ConstructorRefines D c d ∨ AccessCoherent D Δ Γ c := by
            rcases hg with hg | hg
            · rw [ConstructorRefines] at hg
              exact .inl hg.2.2
            · exact .inr (hg.mutBorrow hl)
          exact .mutBorrow (α := some a) (β := some a) rfl rfl (.refl) (.refl)
            (hc.reverse_subtype hD (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 hl.unfoldStep.2.2
                hs' hguard)
  | shrBorrow a c =>
      cases a with
      | none => exact (he (h.eq_of_opaque trivial)).elim
      | some a =>
          obtain ⟨a, rfl⟩ := LftVar.free_of_LC_nil (Ty.WellFormed.shrBorrow_iff.mp hw).2
          obtain ⟨d, rfl, hc⟩ := h.shrBorrow_inv
          obtain ⟨a', c', heq, hα, hs'⟩ := hs.shrBorrow_source (LftValid.not_dead (BC.LftValid_some.mpr ((LftValidV_free.mp hl.unfoldStep.1))))
            (by intros; simp) (by intros; simp) (by intros; simp)
          cases heq
          exact .shrBorrow (α := some a) (β := some a) rfl rfl (.refl) hs'
  | mutLoan a c =>
      cases a with
      | some a => exact (he (h.eq_of_opaque trivial)).elim
      | none =>
          obtain ⟨d, rfl, hc⟩ := h.mutLoan_none_inv
          have hs' : SharedSubtype D Δ Γ c d :=
            SubtypeM.trans (.sharedMutLoanRightOld (α := none) rfl rfl rfl .refl)
              (SubtypeM.trans hs (.mutLoanDeadLeftOld (α := none) rfl rfl (by decide) (.emptyDead rfl) .refl))
          have hguard : ConstructorRefines D c d ∨ AccessCoherent D Δ Γ c := by
            rcases hg with hg | hg
            · left
              simpa only [ConstructorRefines] using hg
            · exact .inr (hg.mono (.mutLoanDeadLeftOld (α := none) rfl rfl (by decide) (.emptyDead rfl) .refl))
          exact .mutLoan (α := none) (β := none) rfl rfl (.refl)
            (hc.reverse_subtype hD (Ty.WellFormed.mutLoan_iff.mp hw).1 hl.unfoldStep.2 hs' hguard)
  | shrLoan a c =>
      obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hw.closed.1
      obtain ⟨d, rfl, hc⟩ := h.shrLoan_inv
      have hs' : SharedSubtype D Δ Γ c d :=
        SubtypeM.trans (.shrLoanRightOld rfl rfl (.refl))
          (SubtypeM.trans hs (.sharedShrLoanLeftOld rfl rfl rfl (.refl)))
      have hguard : ConstructorRefines D c d ∨ AccessCoherent D Δ Γ c := by
        rcases hg with hg | hg
        · rw [ConstructorRefines] at hg
          exact .inl hg.2
        · exact .inr (hg.mono (.sharedShrLoanLeftOld rfl rfl rfl (.refl)))
      exact .shrLoan rfl rfl (.refl)
        (hc.reverse_subtype hD (Ty.WellFormed.shrLoan_iff.mp hw).1 hl.unfoldStep.2 hs' hguard)
  | resLoan a p c b f =>
      cases b with
      | some b =>
          cases a with
          | none => exact (he (h.eq_of_opaque trivial)).elim
          | some a =>
              obtain ⟨a, rfl⟩ :=
                LftVar.free_of_LC_nil (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.2.2.1
              obtain ⟨b, rfl⟩ :=
                LftVar.free_of_LC_nil (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.2.2.2
              obtain ⟨d, rfl, hc⟩ := h.resLoan_some_inv
              rcases hg with hg | hg
              · exact (he (hg.eq_of_not_head (by
                  simp only [Ty.ConstructorHead, Ty.ObservationHead, not_false_eq_true]))).elim
              · obtain ⟨ha, hb, hp, hcurrent, hf⟩ :=
                  hs.live_reserved_current hD (α := some a) (β := some b) (β' := some b)
                    (LftValidV_free.mp hl.unfoldStep.1)
                    (fun hd => hd.not_live (LftValidV_free.mp hl.unfoldStep.2.1))
                exact .resLoan (α := some a) (α' := some a) (β := some b) (β' := some b) rfl rfl
                  (.refl) (.refl) (.refl)
                  (hc.reverse_subtype hD (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.1
                    hl.unfoldStep.2.2.2.1 hcurrent (.inr (hg.resLoan_current (β := some _) hl)))
                  (.refl)
      | none =>
          obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hw.closed.1
          obtain ⟨d, rfl, hc⟩ := h.resLoan_none_inv
          have hp : InitialLoanPath Γ (.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none f) f :=
            .resLoan (β := none) rfl (.emptyDead rfl) (.refl rfl)
          have hn : SharedSubtype D Δ Γ (.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none f) d :=
            SubtypeM.trans hs ((InitialLoanPath.resLoan (β := none) rfl (.emptyDead rfl) (.refl rfl)).toShared hnw)
          have hfw := (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.2.1
          have hchild : SharedSubtype D Δ Γ f d ∧
              (ConstructorRefines D f d ∨ AccessCoherent D Δ Γ f) := by
            rcases hg with hg | hg
            · rw [ConstructorRefines] at hg
              have hlegacy := hg.2.2.2
              exact ⟨hlegacy.project_loan_path hD hfw hl.unfoldStep.2.2.2.2 hp hw (.refl) hn,
                .inl hlegacy⟩
            · exact ⟨hp.project_coherent_view hw hl hg hn, .inr (hg.mono (hp.toShared hw))⟩
          exact .resLoan (β := none) (β' := none) rfl rfl (.refl) (.refl) (.refl)
            (.refl) (hc.reverse_subtype hD hfw hl.unfoldStep.2.2.2.2 hchild.1 hchild.2)
  | resBorrow a p b f =>
      cases b with
      | none => exact (he (h.eq_of_opaque trivial)).elim
      | some b =>
          obtain ⟨b, rfl⟩ :=
            LftVar.free_of_LC_nil (Ty.WellFormed.resBorrow_iff.mp hw).2.2.2.2
          obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hw.closed.1
          obtain ⟨q, rfl, hc⟩ := h.resBorrow_some_inv
          obtain ⟨ha, hb, hf, hs'⟩ := hs.resBorrow_components (β := some b)
            (LftValidV_free.mp hl.unfoldStep.2.1)
          have hguard : ConstructorRefines D p q ∨ AccessCoherent D Δ Γ p := by
            rcases hg with hg | hg
            · rw [ConstructorRefines] at hg
              exact .inl hg.2.2.2
            · cases a₀ with
              | some a =>
                  have hlegacy := h.resBorrow_live_legacy
                  rw [ConstructorRefines] at hlegacy
                  exact .inl hlegacy.2.2.2
              | none =>
                  have hmb : AccessCoherent D Δ Γ (.mutBorrow (some b) f p) :=
                    hg.mono (.resBorrowActivate (α := none) (β := some b) rfl rfl (by decide)
                        (.emptyDead rfl))
                  exact .inr (hmb.mutBorrow (BC.Ty.ValidLifetimes.ofUnfoldStep
                    ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩))
          exact .resBorrow (α := a₀) (α' := a₀) (β := some b) (β' := some b) rfl rfl (.refl)
            (.refl)
            (hc.reverse_subtype hD (Ty.WellFormed.resBorrow_iff.mp hw).2.1 hl.unfoldStep.2.2.1 hs' hguard)
            (.refl)
  | tuple vs =>
      obtain ⟨ws, rfl, hlen, hfields⟩ := h.tuple_inv
      obtain ⟨vs', heq, hlen', hsubs⟩ := hs.tuple_source (by intros; simp) (by intros; simp) (by intros; simp)
      cases heq
      refine .tuple rfl rfl hlen ?_
      intro i hi
      have hi' : i < ws.length := by omega
      have hguard : ConstructorRefines D vs[i] ws[i] ∨ AccessCoherent D Δ Γ vs[i] := by
        rcases hg with hg | hg
        · rw [ConstructorRefines] at hg
          exact .inl (hg.2 i hi' hi)
        · exact .inr (hg.tuple_field hi hl.unfoldStep)
      exact (hfields i hi hi').reverse_subtype hD
        ((Ty.WellFormed.tuple_iff.mp hw) _ (List.getElem_mem hi))
        (Tys.ValidLifetimes.getElem hl.unfoldStep i hi) (hsubs i hi) hguard
  | cons T n args vs =>
      obtain ⟨ws, rfl, hlen, hfields⟩ := h.cons_inv
      obtain ⟨_, _, hargs, hsubs⟩ := hs.cons_components hD hw
      refine .cons rfl rfl rfl (fun _ _ => .refl)
        hlen ?_
      intro i hi
      have hi' : i < ws.length := by omega
      have hguard : ConstructorRefines D vs[i] ws[i] ∨ AccessCoherent D Δ Γ vs[i] := by
        rcases hg with hg | hg
        · rw [ConstructorRefines] at hg
          exact .inl (hg.2.2.2.2 i hi' hi)
        · exact .inr (hg.cons_field hi hl.unfoldStep)
      exact (hfields i hi hi').reverse_subtype hD
        ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hi))
        (Tys.ValidLifetimes.getElem hl.unfoldStep i hi) (hsubs.get hi hi') hguard
  | adt T as args =>
      obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hw.closed.1
      rcases h.adt_inv with heq | ⟨n, fields, Td, heq, hT, hn, hex, hlen, hfields⟩
      · exact (he heq).elim
      · subst new
        simp only [map_toFree?_map_ofOpt] at hlen hfields
        obtain ⟨_, Td', hT', hone, hn0, -, hargs, hsubs⟩ :=
          hs.folded_cons_components hD hw
        cases hT.unique hT'
        subst n
        obtain ⟨⟨Td'', hT'', hα', hτ⟩, -⟩ := Ty.WellFormed.adt_iff.mp hw
        cases hT.unique hT''
        have hα : as.length = Td.lifetimes.length := by
          simpa only [List.length_map] using hα'.symm
        have hnorm : SharedSubtype D Δ Γ (.adt T (as.map LftVar.ofOpt) args)
            (.cons T 0 args (Td.fieldTypes 0 as args)) :=
          .adtStructOld rfl rfl hT hα hone rfl
            (fun _ _ => .refl) rfl rfl (fun _ _ => .refl)
            hτ.symm hex
        have hnormLive :=
          ((ConstructorRefines.fold (c := 0) hT (by omega) hex).initial_support hD hw).1 Γ hl
        refine .adtStructOld rfl rfl hT hα hone rfl
          (fun _ _ => .refl) rfl hlen ?_ hτ.symm hex
        intro i hi
        have hi' : i < fields.length := by omega
        have hguard : ConstructorRefines D (Td.fieldTypes 0 as args)[i] fields[i] ∨
            AccessCoherent D Δ Γ (Td.fieldTypes 0 as args)[i] := by
          rcases hg with hg | hg
          · rw [ConstructorRefines] at hg
            obtain ⟨_, _, Td', hT', hn', -, hlen', hf⟩ := hg
            cases hT.unique hT'
            simp only [map_toFree?_map_ofOpt] at hf
            exact .inl (hf i hi' hi)
          · exact .inr (AccessCoherent.cons_field hi (hg.mono hnorm) hnormLive.unfoldStep)
        exact (hfields i hi hi').reverse_subtype hD
          (TypeDecl.fieldTypes_wellFormed hD hT hw i hi)
          (Tys.ValidLifetimes.getElem hnormLive.unfoldStep i hi) (hsubs.get hi hi') hguard
  | variants T args V =>
      rcases h.variants_inv with heq | ⟨n, σs, fields, heq, hσ, hlen, hfields⟩
      · exact (he heq).elim
      · subst new
        obtain ⟨-, hcargs, hsingle, hsubs⟩ := hs.variants_cons_components hD hw
        have hsubs' := hsubs σs hσ
        obtain ⟨-, ⟨Td, hT, -, hlenV, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hw.toL
        have hfw := (Ty.WellFormed.variants_inv hw).2 n σs hσ
        have hfl : Tys.ValidLifetimes Γ σs :=
          (Ty.ValidLifetimes_variants.mp hl) σs (Variants.lookup_mem hσ)
        have hnorm : SharedSubtype D Δ Γ (.variants T args V) (.cons T n args σs) :=
          .variantsCons rfl rfl hT hlenV.symm hcargs.length_eq
            (fun j hj => hcargs.get hj (by simpa only [hcargs.length_eq] using hj)) hσ hsingle
            rfl (fun _ _ => .refl)
        refine .variantsCons rfl rfl hT hlenV.symm hcargs.length_eq
          (fun j hj => hcargs.get hj (by simpa only [hcargs.length_eq] using hj)) hσ hsingle
          hlen ?_
        intro i hi
        have hi' : i < fields.length := by omega
        have hguard : ConstructorRefines D σs[i] fields[i] ∨ AccessCoherent D Δ Γ σs[i] := by
          rcases hg with hg | hg
          · rw [ConstructorRefines] at hg
            obtain ⟨_, _, σs', hσ', hlen', hf⟩ := hg
            rw [hσ] at hσ'
            cases hσ'
            exact .inl (hf i hi' hi)
          · exact .inr (AccessCoherent.cons_field hi (hg.mono hnorm) hfl)
        exact (hfields i hi hi').reverse_subtype hD (hfw i hi)
          (Tys.ValidLifetimes.getElem hfl i hi) (hsubs'.get hi hi') hguard
termination_by sizeOf new
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi')
      omega

end BorrowCheck.BC

end
