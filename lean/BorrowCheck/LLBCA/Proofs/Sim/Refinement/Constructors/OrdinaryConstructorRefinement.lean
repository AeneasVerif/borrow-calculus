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
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {old new : Value}
    (hD : D.WellFormed) (hw : old.WellFormed D Δ) (hl : old.AllValidLifetimes Γ)
    (h : SourceConstructorRefines D Γ old new) (hs : SharedSubtype D Δ Γ old new)
    (hg : ConstructorRefines D old new ∨ AccessCoherent D Δ Γ old) :
    Subtype D Δ Γ Α old new := by
  classical
  by_cases he : new = old
  · exact .refl he.symm
  have hnw := h.wellFormed hD hw
  cases old with
  | symbolic | ifThenElse =>
      obtain ⟨n, hn⟩ := h.sourceDepth_of_ne he
      simp only [Value.sourceDepth, reduceCtorEq] at hn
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
      exact .box rfl rfl (hc.reverse_subtype hD (Value.WellFormed.box_iff.mp hw) hl.unfoldStep hs' hguard)
  | mutBorrow a p c =>
      cases a with
      | none => exact (he (h.eq_of_opaque trivial)).elim
      | some a =>
          obtain ⟨a, rfl⟩ := LftVar.free_of_LC_nil (Value.WellFormed.mutBorrow_iff.mp hw).2.2.2
          obtain ⟨d, rfl, hc⟩ := h.mutBorrow_inv
          obtain ⟨current, heq, hs'⟩ := hs.borrowCurrent (LftLiveOptV_free.mp hl.unfoldStep.1)
          simp only [Value.borrowCurrent] at heq
          cases Option.some.inj heq
          have hguard : ConstructorRefines D c d ∨ AccessCoherent D Δ Γ c := by
            rcases hg with hg | hg
            · rw [ConstructorRefines] at hg
              exact .inl hg.2.2
            · exact .inr (hg.mutBorrow hl)
          exact .mutBorrow (α := some a) (β := some a) rfl rfl (.refl rfl) (.refl rfl)
            (hc.reverse_subtype hD (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1 hl.unfoldStep.2.2
                hs' hguard)
  | shrBorrow a c =>
      cases a with
      | none => exact (he (h.eq_of_opaque trivial)).elim
      | some a =>
          obtain ⟨a, rfl⟩ := LftVar.free_of_LC_nil (Value.WellFormed.shrBorrow_iff.mp hw).2
          obtain ⟨d, rfl, hc⟩ := h.shrBorrow_inv
          obtain ⟨a', c', heq, hα, hs'⟩ := hs.shrBorrow_source (LftLiveOpt.not_dead (LftLiveOptV_free.mp hl.unfoldStep.1))
            (by intros; simp) (by intros; simp) (by intros; simp)
          cases heq
          exact .shrBorrow (α := some a) (β := some a) rfl rfl (.refl rfl) hs'
  | mutLoan a c =>
      cases a with
      | some a => exact (he (h.eq_of_opaque trivial)).elim
      | none =>
          obtain ⟨d, rfl, hc⟩ := h.mutLoan_none_inv
          have hs' : SharedSubtype D Δ Γ c d :=
            .transRule (.sharedMutLoanRight rfl (α := none) rfl rfl (.refl rfl))
              (.transRule hs (.mutLoanDeadLeft (α := none) rfl rfl (by decide) .empty (.refl rfl)))
          have hguard : ConstructorRefines D c d ∨ AccessCoherent D Δ Γ c := by
            rcases hg with hg | hg
            · left
              simpa only [ConstructorRefines] using hg
            · exact .inr (hg.mono (.mutLoanDeadLeft (α := none) rfl rfl (by decide) .empty (.refl
                rfl)))
          exact .mutLoan (α := none) (β := none) rfl rfl (.refl rfl)
            (hc.reverse_subtype hD (Value.WellFormed.mutLoan_iff.mp hw).1 hl.unfoldStep.2 hs' hguard)
  | shrLoan a c =>
      obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hw.closed.1
      obtain ⟨d, rfl, hc⟩ := h.shrLoan_inv
      have hs' : SharedSubtype D Δ Γ c d :=
        .transRule (.shrLoanRight rfl rfl (.refl rfl))
          (.transRule hs (.sharedShrLoanLeft rfl rfl rfl (.refl rfl)))
      have hguard : ConstructorRefines D c d ∨ AccessCoherent D Δ Γ c := by
        rcases hg with hg | hg
        · rw [ConstructorRefines] at hg
          exact .inl hg.2
        · exact .inr (hg.mono (.sharedShrLoanLeft rfl rfl rfl (.refl rfl)))
      exact .shrLoan rfl rfl (.refl rfl)
        (hc.reverse_subtype hD (Value.WellFormed.shrLoan_iff.mp hw).1 hl.unfoldStep.2 hs' hguard)
  | resLoan a p c b f =>
      cases b with
      | some b =>
          cases a with
          | none => exact (he (h.eq_of_opaque trivial)).elim
          | some a =>
              obtain ⟨a, rfl⟩ :=
                LftVar.free_of_LC_nil (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.2.1
              obtain ⟨b, rfl⟩ :=
                LftVar.free_of_LC_nil (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.2.2
              obtain ⟨d, rfl, hc⟩ := h.resLoan_some_inv
              rcases hg with hg | hg
              · exact (he (hg.eq_of_not_head (by
                  simp only [Value.ConstructorHead, Value.ObservationHead, not_false_eq_true]))).elim
              · obtain ⟨ha, hb, hp, hcurrent, hf⟩ :=
                  hs.live_reserved_current hD (α := some a) (β := some b) (β' := some b)
                    (LftLiveOptV_free.mp hl.unfoldStep.1)
                    (fun hd => hd.not_live (LftLiveOptV_free.mp hl.unfoldStep.2.1))
                exact .resLoan (α := some a) (α' := some a) (β := some b) (β' := some b) rfl rfl
                  (.refl rfl) (.refl rfl) (.refl rfl)
                  (hc.reverse_subtype hD (Value.WellFormed.resLoan_iff.mp hw).2.2.2.1
                    hl.unfoldStep.2.2.2.1 hcurrent (.inr (hg.resLoan_current (β := some _) hl)))
                  (.refl rfl)
      | none =>
          obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hw.closed.1
          obtain ⟨d, rfl, hc⟩ := h.resLoan_none_inv
          have hp : InitialLoanPath Γ (.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none f) f :=
            .resLoan (β := none) rfl .empty (.refl rfl)
          have hn : SharedSubtype D Δ Γ (.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none f) d :=
            .transRule hs ((InitialLoanPath.resLoan (β := none) rfl .empty (.refl rfl)).toShared hnw)
          have hfw := (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1
          have hchild : SharedSubtype D Δ Γ f d ∧
              (ConstructorRefines D f d ∨ AccessCoherent D Δ Γ f) := by
            rcases hg with hg | hg
            · rw [ConstructorRefines] at hg
              have hlegacy := hg.2.2.2
              exact ⟨hlegacy.project_loan_path hD hfw hl.unfoldStep.2.2.2.2 hp hw (.refl rfl) hn,
                .inl hlegacy⟩
            · exact ⟨hp.project_coherent_view hw hl hg hn, .inr (hg.mono (hp.toShared hw))⟩
          exact .resLoan (β := none) (β' := none) rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
            (.refl rfl) (hc.reverse_subtype hD hfw hl.unfoldStep.2.2.2.2 hchild.1 hchild.2)
  | resBorrow a p b f =>
      cases b with
      | none => exact (he (h.eq_of_opaque trivial)).elim
      | some b =>
          obtain ⟨b, rfl⟩ :=
            LftVar.free_of_LC_nil (Value.WellFormed.resBorrow_iff.mp hw).2.2.2.2
          obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hw.closed.1
          obtain ⟨q, rfl, hc⟩ := h.resBorrow_some_inv
          obtain ⟨ha, hb, hf, hs'⟩ := hs.resBorrow_components (β := some b)
            (LftLiveOptV_free.mp hl.unfoldStep.2.1)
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
                        .empty)
                  exact .inr (hmb.mutBorrow (BC.Value.AllValidLifetimes.ofUnfoldStep
                    ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩))
          exact .resBorrow (α := a₀) (α' := a₀) (β := some b) (β' := some b) rfl rfl (.refl rfl)
            (.refl rfl)
            (hc.reverse_subtype hD (Value.WellFormed.resBorrow_iff.mp hw).2.1 hl.unfoldStep.2.2.1 hs' hguard)
            (.refl rfl)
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
        ((Value.WellFormed.tuple_iff.mp hw) _ (List.getElem_mem hi))
        (Values.AllValidLifetimes.getElem hl.unfoldStep i hi) (hsubs i hi) hguard
  | cons T n args vs =>
      obtain ⟨ws, rfl, hlen, hfields⟩ := h.cons_inv
      obtain ⟨_, _, hargs, hsubs⟩ := hs.cons_components hD hw
      refine .cons rfl rfl rfl (fun _ _ => .refl rfl)
        hlen ?_
      intro i hi
      have hi' : i < ws.length := by omega
      have hguard : ConstructorRefines D vs[i] ws[i] ∨ AccessCoherent D Δ Γ vs[i] := by
        rcases hg with hg | hg
        · rw [ConstructorRefines] at hg
          exact .inl (hg.2.2.2.2 i hi' hi)
        · exact .inr (hg.cons_field hi hl.unfoldStep)
      exact (hfields i hi hi').reverse_subtype hD
        ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hi))
        (Values.AllValidLifetimes.getElem hl.unfoldStep i hi) (hsubs.get hi hi') hguard
  | adt T as args =>
      obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hw.closed.1
      rcases h.adt_inv with heq | ⟨n, fields, Td, γs, heq, hT, hn, hlen₀, hfields₀⟩
      · exact (he heq).elim
      · subst new
        simp only [map_toFree?_map_ofOpt] at hlen₀ hfields₀
        obtain ⟨_, Td', hT', hone, hn0, hex, hargs, hsubs⟩ :=
          hs.folded_cons_components hD hw
        cases hT.unique hT'
        subst n
        have hγ : ∀ γs' : List (Option Lifetime),
            Td.fieldTypes 0 as args γs' = Td.fieldTypes 0 as args [] := fun γs' => by
          rw [TypeDecl.fieldTypes_of_ctorExists_nil hex, TypeDecl.fieldTypes_of_ctorExists_nil hex]
        have hlen : (Td.fieldTypes 0 as args []).length = fields.length := hγ γs ▸ hlen₀
        have hfields : ∀ i (hi : i < (Td.fieldTypes 0 as args []).length)
            (hi' : i < fields.length),
            SourceConstructorRefines D Γ (Td.fieldTypes 0 as args [])[i] fields[i] := by
          intro i hi hi'
          have hγi : i < (Td.fieldTypes 0 as args γs).length := by rw [hγ]; exact hi
          rw [← List.getElem_of_eq (hγ γs) hγi]
          exact hfields₀ i hγi hi'
        have hα : as.length = Td.lifetimes.length := by
          obtain ⟨⟨Td', hT', hα, hτ⟩, hargs⟩ := Value.WellFormed.adt_iff.mp hw
          cases hT.unique hT'
          simpa only [List.length_map] using hα.symm
        have hnorm : SharedSubtype D Δ Γ (.adt T (as.map LftVar.ofOpt) args)
            (.cons T 0 args (Td.fieldTypes 0 as args [])) :=
          .adtStruct rfl rfl hT hα hone hex rfl (fun _ _ => .refl rfl) rfl rfl
            (fun _ _ => .refl rfl)
        have hnormLive :=
          ((ConstructorRefines.fold (c := 0) (γs := []) hT (by omega)).initial_support hD hw).1 Γ hl
        refine .adtStruct rfl rfl hT hα hone hex rfl (fun _ _ => .refl rfl) rfl hlen ?_
        intro i hi
        have hi' : i < fields.length := by omega
        have hguard : ConstructorRefines D (Td.fieldTypes 0 as args [])[i] fields[i] ∨
            AccessCoherent D Δ Γ (Td.fieldTypes 0 as args [])[i] := by
          rcases hg with hg | hg
          · rw [ConstructorRefines] at hg
            obtain ⟨_, _, Td', hT', hn', γs', hlen', hf⟩ := hg
            cases hT.unique hT'
            simp only [map_toFree?_map_ofOpt] at hf
            have hγi : i < (Td.fieldTypes 0 as args γs').length := by rw [hγ]; exact hi
            rw [← List.getElem_of_eq (hγ γs') hγi]
            exact .inl (hf i hi' hγi)
          · exact .inr (AccessCoherent.cons_field hi (hg.mono hnorm) hnormLive.unfoldStep)
        exact (hfields i hi hi').reverse_subtype hD
          (TypeDecl.fieldTypes_wellFormed hD hT hw i hi)
          (Values.AllValidLifetimes.getElem hnormLive.unfoldStep i hi) (hsubs.get hi hi') hguard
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
