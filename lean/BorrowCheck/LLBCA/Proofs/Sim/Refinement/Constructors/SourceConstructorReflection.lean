module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorPullback
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorInversion
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorReflection
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportGrow

@[expose] public section

namespace BorrowCheck.LLBCA

@[simp] private theorem map_toFree?_map_ofOpt (αs : List (Option Lifetime)) :
    (αs.map BC.LftVar.ofOpt).map BC.LftVar.toFree? = αs := by
  simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id']

private theorem source_refines_symbolic_or_conditional_eq
    {D : BC.DeclCtx} {Γ : BC.LftCtx} {old new : BC.Value}
    (h : BC.SourceConstructorRefines D Γ old new)
    (hf : (∃ s l, old = .symbolic s l) ∨ (∃ s a b, old = .ifThenElse s a b)) :
    new = old := by
  induction h using BC.SourceConstructorRefines.shapeRec with
  | legacy h =>
      apply h.eq_of_not_head
      rcases hf with ⟨s, l, rfl⟩ | ⟨s, a, b, rfl⟩
      · simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead, not_false_eq_true]
      · simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead, not_false_eq_true]
  | resLoanCurrent | box | mutBorrow | shrBorrow | mutLoan | shrLoan
  | tuple_at | cons_at | resLoanFuture | resBorrowCurrent =>
      rcases hf with ⟨s, l, he⟩ | ⟨s, a, b, he⟩
      · cases he
      · cases he
  | trans h₀ h₁ ih₀ ih₁ =>
      have he := ih₀ hf
      subst he
      exact ih₁ hf

private theorem SharedSubtypeVT.tuple_views
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {values : List Value} {types : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ (.tuple values) (.tuple types)) :
    ∃ hlen : values.length = types.length,
      ∀ i (hi : i < values.length), SharedSubtypeVT D Δ Γ values[i] types[i] := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow
  | activatedResLoanSkip | activatedResBorrowSkip | resLoanDeadRight | resBorrowRight =>
      simp_all only [reduceCtorEq]
  | tuple hv ht hlen hs => cases hv; cases ht; exact ⟨hlen, hs⟩
  | lit | var | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan
  | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan
  | box | botBot | botEnter | adt | cons | bot | shrLoanLeft | mutLoanRight
  | shrLoanRight | fnPtr => simp_all only [reduceCtorEq]

/-- A constructor view of an ADT value names the value's constructor, and its fields are views
    of the value's fields. -/
private theorem SharedSubtypeVT.adt_cons_views
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {T T' : String} {n c : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs σs types : List BC.Value} {values : List Value}
    (h : SharedSubtypeVT D Δ Γ (.adt T n cons αs τs values) (.cons T' c σs types)) :
    c = n ∧ ∃ hlen : values.length = types.length,
      ∀ i (hi : i < values.length), SharedSubtypeVT D Δ Γ values[i] types[i] := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow
  | activatedResLoanSkip | activatedResBorrowSkip | resLoanDeadRight | resBorrowRight =>
      simp_all only [reduceCtorEq]
  | cons hv ht hlenτ hh hlen hs =>
      cases hv
      cases ht
      exact ⟨rfl, hlen, hs⟩
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan
  | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan
  | box | botBot | botEnter | adt | bot | shrLoanLeft | mutLoanRight
  | shrLoanRight | fnPtr => simp_all only [reduceCtorEq]

private theorem snapshot_source_bound
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {bases : SnapTable} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α allow)
    (hv : v.AllValidLifetimes Γ) (hb : v.SnapshotBounds D Δ Γ Α bases) :
    SharedSubtypeGhostPol D Δ Γ (.pm Γ) (v.cyclicSnapshot bases true Α).toBC v.toBC :=
  Value.cyclicSnapshot_constructor_reflection hD hw hv (toBC_allLive (hw.weak hD) hv rfl)
    (hw.toBC_V).1 hb (.refl rfl) (hw.shared_toBC hD) (.refl D _)

/-- The base future of a cyclic mutable loan (its shared core) lies below every shared view of
    the loan at `±Γ_b`, read in a context `Γ` obtained from the protection context `Γ_b` by killing
    lifetimes (RC-18). -/
private theorem SharedSubtypeVTP.cml_core_le_pm {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_b Γ : LLBCA.LftCtx} {v : Value} {τ : BC.Value} (h : SharedSubtypeVTP Γ_b D Δ Γ v τ)
    (hD : D.WellFormed) :
    ∀ {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {f : BC.Value}
      {ts : List BC.Value} {Α : BC.LftSet} {allow : Bool},
      v = .cyclicMutLoan vis ℓ Α_c α f ts → v.WellFormed D Δ Γ_b Α allow →
      BC.Ctx.Le Γ_b.toLftCtx Γ.toLftCtx → GhostsShrink Γ_b Γ →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) f τ := by
  induction h with
  | cyclicMutLoan hv hm hs =>
      intro vis ℓ Α_c α f ts Α allow he hw hΓ hK
      cases hv
      cases he
      have hf := (hw.2.2.1.mem_subtypePm hm).toSharedRecPol hD hw.2.2.2.1.toL
      have hf' : SharedSubtypeGhostPol D Δ _ (.pm Γ_b) _ _ :=
        SharedSubtypeGhostPol.transport_pm hf hΓ hK.2 hK.1 ProtT.refl_sub
      exact .transRule (.mutLoanRight rfl rfl (hf'.kill_mono_pm _)) hs
  | mutLoanRight ht hs ih =>
      intro vis ℓ Α_c α f ts Α allow he hw hΓ hK
      cases ht
      exact .mutLoanRight rfl rfl (SharedSubtypeMixed.transport_polG (ih he hw (by
          rw [LftCtx.toLftCtx_kill]; exact hΓ.trans (BC.Ctx.Le.kill_self _ _)) (hK.kill _))
        (BC.Ctx.Le.refl _) (KillSub.of_le_sub (BC.Ctx.Le.refl _) (LftCtx.ghosts_kill_sub _ _))
        ⟨Γ_b, rfl, ProtT.refl_sub, fun x hx => Finset.mem_union_right _
          (BC.LftCtx.live_sub_lifetimes _ _ (Γ_b.ghostsLive (hK.1 hx)))⟩)
  | shrLoanRight ht hs ih =>
      intro vis ℓ Α_c α f ts Α allow he hw hΓ hK
      cases ht
      exact .shrLoanRight rfl rfl (ih he hw hΓ hK)
  | resLoanDeadRight ht hd hp hf hi ih =>
      intro vis ℓ Α_c α f ts Α allow he hw hΓ hK
      cases ht
      exact .transRule (ih he hw hΓ hK) (.resLoanDeadRight rfl rfl hd hp hf)
  | resBorrowRight ht hi ih =>
      intro vis ℓ Α_c α f ts Α allow he hw hΓ hK
      cases ht
      exact .transRule (ih he hw hΓ hK)
        (.transRule (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | bot ht hc =>
      intro vis ℓ Α_c α f ts Α allow he hw hΓ hK
      cases ht
      subst he
      have hcore := Value.sharedCore_compat_toBC hD hw
      simp only [Value.sharedCore] at hcore
      exact .bot rfl rfl (hcore.trans hc)
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv =>
      intro vis ℓ Α_c α f ts Α allow he
      subst he
      cases hv
  | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv
  | shrBorrow hv | deadShrBorrow hv | mutLoan hv | virtualMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | box hv | botBot hv | botEnter hv
  | adt hv | cons hv | shrLoanLeft hv | fnPtr hv | resLoan hv | resBorrow hv | cyclicResLoan hv
  | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv =>
      intro vis ℓ Α_c α f ts Α allow he
      subst he
      cases hv

set_option maxRecDepth 4096

mutual
theorem Value.source_constructor_reflection
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    {bases : SnapTable} {pre : Path} {v : Value} {τ₀ η : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) (hl : τ₀.AllValidLifetimes Γ)
    (htable : Ω.SnapshotTable D Δ Γ bases)
    (himage : SharedSubtypeGhostPol D Δ Γ (.pm Γ) v.toBC τ₀)
    (hs : SharedSubtypeVT D Δ Γ v η) (hcf : BC.SourceConstructorRefines D Γ τ₀ η) :
    SharedSubtypeGhostPol D Δ Γ (.pm Γ) (v.cyclicSnapshot bases true (Ω.alphaAt Γ pre)).toBC η := by
  have hctx := htable.ctx
  obtain ⟨Γ, g, hg, anc, hanc⟩ := Γ
  simp only at hctx
  subst hctx
  have hw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hv := hwf.allLive_of_envRead hr
  have hlc : τ₀.Closed := (himage.pkill.closed_iff hwf.declsWf).mp (hw.weak hwf.declsWf).toBC_closed
  obtain ⟨ζ, hc, hnew, ht⟩ := SharedSubtypeVT.source_constructor_pullback_mixed hwf hacyc hr
    (Finset.Subset.refl _) (hw.toBC_V) (toBC_allLive (hw.weak hwf.declsWf) hv rfl) hl hlc himage hcf
    (hw.shared_toBC hwf.declsWf) hs (fun _ h => nomatch h) id
  exact .transRule (source_constructor_reflection_exact hwf hacyc hr htable hnew hc) ht
termination_by (sizeOf v, 1)
decreasing_by
  remove_invImage_assumptions
  exact Prod.Lex.right _ (by omega)

private theorem source_constructor_reflection_exact
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    {bases : SnapTable} {pre : Path} {v : Value} {η : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) (htable : Ω.SnapshotTable D Δ Γ bases)
    (hs : SharedSubtypeVT D Δ Γ v η) (hcf : BC.SourceConstructorRefines D Γ v.toBC η) :
    SharedSubtypeGhostPol D Δ Γ (.pm Γ) (v.cyclicSnapshot bases true (Ω.alphaAt Γ pre)).toBC η := by
  have hctx := htable.ctx
  obtain ⟨Γ, g, hg, anc, hanc⟩ := Γ
  simp only at hctx
  subst hctx
  have hw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hv := hwf.allLive_of_envRead hr
  have hb := hwf.toWellFormed.snapshot_bounds_read htable hr hv hwf.allLive
  have hD := hwf.declsWf
  have htov := toBC_allLive (hw.weak hwf.declsWf) hv rfl
  have keep (ho : v.toBC.CurrentRefinementOpaque) :
      SharedSubtypeGhostPol D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (.pm ⟨bases.ctx, g, hg, anc, hanc⟩)
        (v.cyclicSnapshot bases true (Ω.alphaAt bases.ctx pre)).toBC η := by
    have he := hcf.eq_of_opaque ho
    rw [he]
    exact snapshot_source_bound hwf.declsWf hw hv hb
  cases v with
  | lit tag l =>
      cases tag with
      | none => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
      | some tag =>
          obtain ⟨s, visible⟩ := tag
          cases visible with
          | false => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
          | true =>
              have he := source_refines_symbolic_or_conditional_eq hcf
                (.inl ⟨s, l.toBC, by simp only [Value.toBC]⟩)
              rw [he]
              exact snapshot_source_bound hwf.declsWf hw hv hb
  | ifThenElse s b child τ_i_0 other =>
      have he := source_refines_symbolic_or_conditional_eq hcf (by
        cases b with
        | false => exact .inr ⟨s, other, child.toBC, by simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]⟩
        | true => exact .inr ⟨s, child.toBC, other, by simp only [Value.toBC, ↓reduceIte]⟩)
      rw [he]
      exact snapshot_source_bound hwf.declsWf hw hv hb
  | var a child => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
  | bot child τ => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
  | fnPtr f τs τ_fn =>
      cases τ_fn with
      | fnPtr | bot | var =>
          exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
      | lit | symbolic | ifThenElse | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan
      | resBorrow | resLoan | box | adt | cons =>
          exact (hw.visibleFnPtr_foreign_absurd rfl).elim
  | box child =>
      simp only [Value.toBC] at hcf
      obtain ⟨new, rfl, hc⟩ := hcf.box_inv
      have hchild := hs.box_components
      have hread : Read (.box child) [PathElem.deref] child := .derefBox rfl rfl (.base rfl rfl)
      have hbound := source_constructor_reflection_exact hwf hacyc (hr.append hread)
        htable hchild hc
      rw [Env.alphaAt_append' hr] at hbound
      simp only [Value.alphaAt] at hbound
      simp only [Value.cyclicSnapshot, Value.toBC]
      exact .box rfl rfl hbound
  | mutBorrow ℓ a₀ α p₀ p child =>
      cases α with
      | none => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            Option.pure_def, Option.bind_eq_bind, Option.bind_none])
      | some a =>
          simp only [Value.toBC] at hcf
          obtain ⟨new, rfl, hc⟩ := hcf.mutBorrow_inv
          obtain ⟨-, -, hchild⟩ := hs.mutBorrow_components
          have hread : Read (.mutBorrow ℓ a₀ (some a) p₀ p child) [PathElem.deref] child :=
            .derefMutBorrow rfl rfl (.base rfl rfl)
          have hbound := source_constructor_reflection_exact hwf hacyc (hr.append hread)
            htable hchild hc
          rw [Env.alphaAt_append' hr] at hbound
          simp only [Value.alphaAt] at hbound
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hbound
  | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c child =>
      cases α with
      | none => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            Option.pure_def, Option.bind_eq_bind, Option.bind_none])
      | some a => exact (hw.2.1.not_live hv.1).elim
  | shrBorrow ℓ a₀ initial α current =>
      cases α with
      | none => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            Option.pure_def, Option.bind_eq_bind, Option.bind_none])
      | some a =>
          simp only [Value.toBC] at hcf
          obtain ⟨new, rfl, hc⟩ := hcf.shrBorrow_inv
          obtain ⟨-, hcurrent⟩ := hs.shrBorrow_components
          simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte]
          exact .shrBorrow rfl rfl (.refl rfl) hcurrent
  | mutLoan vis ℓ a₀ a f ts =>
      cases vis with
      | false => exact ((hw.2.1 rfl).not_live hv.2.1).elim
      | true => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            BC.LftVar.ofOpt_some])
  | cyclicResLoan vis ℓ Α_c b₀ β f ts child =>
      cases vis with
      | false => exact ((hw.2.1 rfl).not_live hv.2.1).elim
      | true => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
  | virtualMutLoan a₀ a child f ts =>
      exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
  | deadMutBorrow α τ_p_0 p τ_c_0 c =>
      have hd : BC.LftDead bases.ctx α := hw.2.1
      have hα : BC.LftLiveOpt bases.ctx α := hv.1
      cases α with
      | some α => exact (hd.not_live hα).elim
      | none => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            Option.pure_def, Option.bind_eq_bind, Option.bind_none])
  | deadShrBorrow α τ₀ τ =>
      have hd : BC.LftDead bases.ctx α := hw.1
      have hα : BC.LftLiveOpt bases.ctx α := hv.1
      cases α with
      | some α => exact (hd.not_live hα).elim
      | none => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            Option.pure_def, Option.bind_eq_bind, Option.bind_none])
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      obtain ⟨β, rfl, hβ⟩ := LLBCA.LftLe.live_right_coe hw.2.1 b₀ rfl hv.2.2.1
      have hvis : vis = true := by
        cases vis with
        | true => rfl
        | false => exact ((hw.2.2.2.2.2.2.2.2.1 rfl).not_live hβ).elim
      subst vis
      cases res with
      | false => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            Option.pure_def, Option.bind_eq_bind, Option.bind_some])
      | true =>
          cases α with
          | none => exact keep (by
              simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
                Option.pure_def, Option.bind_eq_bind, Option.bind_none, Option.bind_some])
          | some α =>
              simp only [Value.toBC] at hcf
              obtain ⟨new, rfl, hc⟩ := hcf.resLoan_some_inv
              obtain ⟨-, -, -, -, -, hchild, -⟩ := SharedSubtypeVT.pending_current (b := some β)
                hD hw hv hv.2.1
                (by simpa only [Option.pure_def, Option.bind_eq_bind, Option.bind_some] using hs)
              have hread : Read (.resLoan true ℓ a₀ (some α) p child true b₀ β f ts) [PathElem.loan] child :=
                .resLoan rfl rfl (.base rfl rfl)
              have hbound := source_constructor_reflection_exact hwf hacyc (hr.append hread)
                htable hchild hc
              rw [Env.alphaAt_append' hr] at hbound
              simp only [Value.alphaAt] at hbound
              simp only [Value.cyclicSnapshot, Value.toBC]
              exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) hbound (.refl rfl)
  | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
      cases res_b with
      | false => exact ((hw.2.2.2.1 rfl).not_live hv.2.1).elim
      | true =>
          cases β with
          | none => exact keep (by
              simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
                Option.pure_def, Option.bind_eq_bind, Option.bind_none])
          | some β =>
              simp only [Value.toBC] at hcf
              obtain ⟨new, rfl, hc⟩ := hcf.resBorrow_some_inv
              have hcurrent := hs.pendingBorrow_initial_currentSim (reservation := some a) hD hw hv hv.2.2.2.1
              simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte]
              exact .resBorrow (α' := some a) (β' := some β) rfl rfl (.refl rfl) (.refl rfl)
                (latestFuture_replicate_sharedM _
                  (.of_bc_pm ((hb.rb (.base rfl rfl)).1.shared bases.ctx)) hcurrent)
                (.refl rfl)
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      cases β with
      | none => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            Option.pure_def, Option.bind_eq_bind, Option.bind_none])
      | some β =>
          simp only [Value.toBC] at hcf
          obtain ⟨new, rfl, hc⟩ := hcf.mutBorrow_inv
          have hcurrent := hs.cyclicBorrow_live_currentSim hD hw
          simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte]
          exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
            (latestFuture_replicate_sharedM _ (.of_bc_pm ((hb.crb (.base rfl rfl)).1.shared bases.ctx)) hcurrent)
  | cyclicMutLoan vis ℓ Α_c α f ts =>
      obtain ⟨hbw, -⟩ := hb [] vis ℓ Α_c α f ts (.base rfl rfl)
      have hbase := hb.cmlPm (.base rfl rfl)
      have hfc : f.Closed := BC.Value.WellFormed.closed f hw.2.2.2.1
      have hbc := (hbase.pkill.closed_iff hwf.declsWf).mpr hfc
      have hbs := hbase.toSharedRecPol hwf.declsWf hbw
      have hview : SharedSubtypeGhostPol D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) _ _ :=
        .of_bc_pm ((hb.cmlView (.base rfl rfl)).1.shared (Δ := Δ.toBC) bases.ctx)
      cases vis with
      | false =>
          have hmax := hs.cml_core_le_pm hD rfl hw (.refl _) ⟨subset_rfl, GhostsDropDead.of_sub subset_rfl⟩
          simpa only [Value.cyclicSnapshot, Value.toBC] using
            latestFuture_replicate_sharedM ts.length hview (SharedSubtypeMixed.transRule hbs hmax)
      | true =>
          cases α with
          | some α => exact keep (by
              simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
                Option.pure_def, Option.bind_eq_bind, Option.bind_some])
          | none =>
              simp only [Value.toBC] at hcf
              obtain ⟨new, rfl, hc⟩ := hcf.mutLoan_none_inv
              have hmax := hs.cml_core_le_pm hD rfl hw (.refl _) ⟨subset_rfl, GhostsDropDead.of_sub subset_rfl⟩
              have hn := SharedSubtypeMixed.transRule hmax
                (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              simp only [Value.cyclicSnapshot, Value.toBC]
              exact .mutLoan rfl rfl (.refl rfl)
                (latestFuture_replicate_sharedM _ hview (.transRule hbs hn))
  | fakeMutLoan α child =>
      cases α with
      | some α => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            Option.pure_def, Option.bind_eq_bind, Option.bind_some])
      | none =>
          simp only [Value.toBC] at hcf
          obtain ⟨new, rfl, hc⟩ := hcf.mutLoan_none_inv
          have hchild := SharedSubtypeVT.coreChild_skip hD rfl hw
            (hs.transGhost hD hw (.mutLoanDeadLeft rfl rfl .empty (.refl rfl)))
          have hread : Read (.fakeMutLoan none child) [PathElem.loan] child :=
            .fakeMutLoan rfl rfl (.base rfl rfl)
          have hbound := source_constructor_reflection_exact hwf hacyc (hr.append hread)
            htable hchild hc
          rw [Env.alphaAt_append' hr] at hbound
          simp only [Value.alphaAt] at hbound
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .mutLoan rfl rfl (.refl rfl) hbound
  | shrLoan vis ℓ α child =>
      have hread : Read (.shrLoan vis ℓ α child) [PathElem.loan] child :=
        .shrLoan rfl rfl (.base rfl rfl)
      cases vis with
      | false =>
          simp only [Value.toBC] at hcf
          have hchild := hs.coreChild_skip hD rfl hw
          have hbound := source_constructor_reflection_exact hwf hacyc (hr.append hread)
            htable hchild hcf
          rw [Env.alphaAt_append' hr] at hbound
          simp only [Value.alphaAt] at hbound
          simpa only [Value.cyclicSnapshot, Value.toBC] using hbound
      | true =>
          simp only [Value.toBC] at hcf
          obtain ⟨new, rfl, hc⟩ := hcf.shrLoan_inv
          have hchild := SharedSubtypeVT.coreChild_skip hD rfl hw
            (hs.transGhost hD hw (.shrLoanLeft rfl rfl (.refl rfl)))
          have hbound := source_constructor_reflection_exact hwf hacyc (hr.append hread)
            htable hchild hc
          rw [Env.alphaAt_append' hr] at hbound
          simp only [Value.alphaAt] at hbound
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .shrLoan rfl rfl hbound
  | activatedResLoan α p c β f child =>
      cases α with
      | some α => exact (hw.1.not_live hv.1).elim
      | none =>
          cases β with
          | some β => exact keep (by
              simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
                Option.pure_def, Option.bind_eq_bind, Option.bind_none,
                Option.bind_some])
          | none =>
              simp only [Value.toBC] at hcf
              obtain ⟨new, rfl, hc⟩ := hcf.resLoan_none_inv
              have htarget := hs.wellFormed hwf.declsWf hw
              have hchild := SharedSubtypeVT.coreChild_skip hD rfl hw (hs.transGhost hD hw
                (.of_bc_pm ((BC.InitialLoanPath.resLoan rfl .empty (.refl rfl)).toSharedRec htarget)))
              have hold : SharedSubtypeGhostPol D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) child.toBC f :=
                .transRule (hw.2.2.2.toSharedRecPol hwf.declsWf hw.2.2.1.toBC)
                  (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              have hread : Read (.activatedResLoan none p c none f child) [PathElem.loan] child :=
                .activatedResLoan rfl rfl (.base rfl rfl)
              have hbound := Value.source_constructor_reflection hwf hacyc (hr.append hread)
                hv.2.2.2.2.2 htable hold hchild hc
              rw [Env.alphaAt_append' hr] at hbound
              simp only [Value.alphaAt] at hbound
              simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isNone_none, ↓reduceIte]
              exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl)
                (.transRule (.of_bc_pm ((htable.erase _ _ _).shared (Δ := Δ.toBC) _)) hbound)
  | activatedResBorrow α p β f child =>
      cases β with
      | none => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            Option.pure_def, Option.bind_eq_bind,
            BC.LftVar.bind_free_eq_ofOpt, Option.bind_none])
      | some β =>
          simp only [Value.toBC] at hcf
          obtain ⟨new, rfl, hc⟩ := hcf.resBorrow_some_inv
          have htargetLive := (hcf.initial_supportRec hwf.declsWf
            (by
              have h := hw.toBC
              have hc := (hw.weak hwf.declsWf).toBC_closed
              simp only [Value.toBC] at h hc
              exact ⟨hc, h⟩)).1 bases.ctx
            (toBC_allLive (hw.weak hwf.declsWf) hv (by simp only [Value.toBC]))
          have htyped := hw.2.2.toSharedRecPol hwf.declsWf hw.2.1.toBC
          have hhold := (hw.2.1.shared_toBC hwf.declsWf).transGhost hwf.declsWf hw.2.1
            (hw.2.2.toSharedRecPol hwf.declsWf hw.2.1.toBC)
          have hchildRB := hs.coreChild_skip hD rfl hw
          have hlold : (BC.Value.mutBorrow (some β) f p).AllValidLifetimes bases.ctx :=
            (BC.Value.AllValidLifetimes.ofUnfoldStep
              ⟨BC.LftLiveOptV_free.mpr hv.2.1, hv.2.2.2.2, hv.2.2.2.1⟩)
          have hchild := SharedSubtypeVT.resBorrow_to_mutBorrow_of_live
            hwf.declsWf hw.2.1 hv.2.2.1 hhold hlold htargetLive hchildRB
          have hread : Read (.activatedResBorrow α p (some β) f child) [PathElem.loan] child :=
            .activatedResBorrow rfl rfl (.base rfl rfl)
          have hbound := Value.source_constructor_reflection hwf hacyc (hr.append hread)
            hlold htable htyped hchild (.mutBorrow hc)
          rw [Env.alphaAt_append' hr] at hbound
          simp only [Value.alphaAt] at hbound
          obtain ⟨current, he, hcurrent⟩ := hbound.borrowCurrent hv.2.1
          simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isSome_some,
            ↓reduceIte, he, Option.map_some, Option.getD_some]
          exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
            (.transRule (.of_bc_pm ((htable.erase _ _ _).shared (Δ := Δ.toBC) _)) hcurrent) (.refl rfl)
  | tuple vs =>
      simp only [Value.toBC] at hcf
      obtain ⟨fields, rfl, hlen, hc⟩ := hcf.tuple_inv
      obtain ⟨hlenT, hfieldsT⟩ := hs.tuple_views
      have hn : vs.length = fields.length := by simpa only [List.length_map] using hlen
      simp only [Value.cyclicSnapshot, Value.toBC]
      refine .tuple rfl rfl (by simpa only [List.length_map, Values.cyclicSnapshot_length] using hn) ?_
      intro i hi
      have hiv : i < vs.length := by simpa only [List.length_map, Values.cyclicSnapshot_length] using hi
      have hif : i < fields.length := by omega
      have hchild := hfieldsT i hiv
      have hcfchild : BC.SourceConstructorRefines D bases.ctx vs[i].toBC fields[i] := by
        have hh := hc i (by simpa only [List.length_map] using hiv) hif
        simp only [List.getElem_map] at hh
        exact hh
      have hread : Read (.tuple vs) [PathElem.field i] vs[i] :=
        .fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl)
      have hbound := source_constructor_reflection_exact hwf hacyc (hr.append hread)
        htable hchild hcfchild
      rw [Env.alphaAt_append' hr, Value.alphaAt_fieldTuple hiv] at hbound
      simp only [List.getElem_map]
      rw [Values.cyclicSnapshot_get bases true _ vs i hiv]
      exact hbound
  | adt T n cons as args vs =>
      cases cons with
      | true =>
          simp only [Value.toBC] at hcf
          obtain ⟨fields, rfl, hlen, hc⟩ := hcf.cons_inv
          obtain ⟨-, hlenT, hfieldsT⟩ := hs.adt_cons_views
          have hn : vs.length = fields.length := by simpa only [List.length_map] using hlen
          simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_or, Bool.not_true, Bool.false_and,
            SnapTable.realizeFields_of_not bases _ (.inl rfl)]
          refine .cons rfl rfl rfl (fun _ _ => .refl rfl)
            (by simpa only [List.length_map, Values.cyclicSnapshot_length] using hn) ?_
          intro i hi
          have hiv : i < vs.length := by simpa only [List.length_map, Values.cyclicSnapshot_length] using hi
          have hif : i < fields.length := by omega
          have hchild := hfieldsT i hiv
          have hcfchild : BC.SourceConstructorRefines D bases.ctx vs[i].toBC fields[i] := by
            have hh := hc i (by simpa only [List.length_map] using hiv) hif
            simp only [List.getElem_map] at hh
            exact hh
          have hread : Read (.adt T n true as args vs) [PathElem.field i] vs[i] :=
            .fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl)
          have hbound := source_constructor_reflection_exact hwf hacyc (hr.append hread)
            htable hchild hcfchild
          rw [Env.alphaAt_append' hr, Value.alphaAt_fieldAdt hiv] at hbound
          simp only [List.getElem_map]
          rw [Values.cyclicSnapshot_get bases true _ vs i hiv]
          exact hbound
      | false =>
          cases as with
          | none =>
              obtain ⟨⟨Td, hT, hshape, hrest⟩, htail⟩ := hw
              cases hshape.mpr rfl
          | some as =>
              simp only [Value.toBC, coeLft_eq_map] at hcf
              simp only [Value.toBC, coeLft_eq_map] at htov
              rcases hcf.adt_inv with he | ⟨c, fields, Td, he, hT, hidx, hlen, hc⟩
              · rw [he]
                simpa only [Value.toBC, coeLft_eq_map] using snapshot_source_bound hwf.declsWf hw hv hb
              · subst η
                obtain ⟨hn, hlenT, hfieldsT⟩ := hs.adt_cons_views
                subst c
                simp only [map_toFree?_map_ofOpt] at hlen hc
                obtain ⟨⟨Td', hT', hshape, hαs, hτs, hidx', htyped⟩, hvalues, hhead⟩ := hw
                cases hT.unique hT'
                obtain ⟨hlenV, hcompat, htypes⟩ := htyped (Td.fieldTypes n as args) rfl
                have hn : vs.length = fields.length := hlenV.trans hlen
                simp only [Value.cyclicSnapshot, Value.toBC, Bool.false_or, Bool.not_false, Bool.true_and, ↓reduceIte]
                refine .cons rfl rfl rfl (fun _ _ => .refl rfl)
                  (by simpa only [List.length_map, SnapTable.realizeFields_length,
                    Values.cyclicSnapshot_length] using hn) ?_
                intro i hi
                have hiv : i < vs.length := by simpa only [List.length_map,
                  SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
                have hib : i < (Td.fieldTypes n as args).length := by omega
                have hif : i < fields.length := by omega
                have hchild := hfieldsT i hiv
                have hold := (htypes rfl i hiv hib).toSharedRecPol hwf.declsWf
                  (Values.WellFormed.get hvalues i hiv).toBC
                have htov' := BC.Value.AllValidLifetimes_adt.mp htov
                have hlfield := BC.TypeDecl.fieldTypes_allLive hwf.declsWf hT
                  (fun α hα => BC.LftLiveOptV_ofOpt.mp (htov'.1 _ (List.mem_map_of_mem hα)))
                  htov'.2 _ (List.getElem_mem hib)
                have hread : Read (.adt T n false (some as) args vs) [PathElem.field i] vs[i] :=
                  .fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl)
                have hbound := Value.source_constructor_reflection hwf hacyc (hr.append hread)
                  hlfield htable hold hchild (hc i hib hif)
                rw [Env.alphaAt_append' hr, Value.alphaAt_fieldAdt hiv] at hbound
                have hreal := bases.realizeAt_realized true (Ω.alphaAt bases.ctx pre) T n false
                  (some as) args i (vs[i].cyclicSnapshot bases true (Ω.alphaAt bases.ctx pre))
                rw [hb.decls] at hreal
                rw [List.getElem_map, SnapTable.realizeFields_getElem,
                  Values.cyclicSnapshot_get bases true _ vs i hiv]
                exact .transRule (.of_bc_pm (hreal.toBC_shared Δ.toBC bases.ctx)) hbound
termination_by (sizeOf v, 0)
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiv)
      omega
end

end BorrowCheck.LLBCA

end
