module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.RuntimePreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ObservationImage
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.AccessPullback
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.InitialProjectionStable
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.InitialBorrowObservation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The constructor image of an actual ADT is below its old image. This is a
    type bound only, not permission to expose it by an operational step. -/
private theorem toFree?_some_free (a : Lifetime) :
    BC.LftVar.toFree? (some (.free a)) = some a := rfl

@[simp] private theorem map_toFree?_map_ofOpt (αs : List (Option Lifetime)) :
    (αs.map BC.LftVar.ofOpt).map BC.LftVar.toFree? = αs := by
  simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id']

theorem Value.adt_constructor_image_shared
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {values : List Value}
    (hD : D.WellFormed)
    (hw : (Value.adt T n cons αs τs values).WellFormed D Δ Γ Α allow) :
    SharedSubtypeGhostPol D Δ Γ (.pm Γ)
      (.cons T n τs (values.map Value.toBC))
      (Value.adt T n cons αs τs values).toBC := by
  cases cons with
  | true => simp only [Value.toBC]; exact .refl rfl
  | false =>
      obtain ⟨⟨T_d, hT, hshape, hαs, hτs, hc, hfields⟩, hvalues, hhead⟩ := hw
      cases αs with
      | none => cases hshape.mpr rfl
      | some αs =>
          obtain ⟨hlen, hcompat, htyped⟩ := hfields (T_d.fieldTypes n αs τs) rfl
          simp only [Value.toBC, coeLft_eq_map]
          refine .consAdt rfl rfl hT
            (by simpa using hαs _ rfl) rfl
            (fun j hj => .refl rfl) hc rfl (by simpa using hlen) ?_
          intro i hi
          have hiv : i < values.length := by simpa using hi
          simpa only [List.getElem_map] using
            SubtypeMixed.toSharedRecPol hD (htyped rfl i hiv (by omega))
              (Values.WellFormed.get hvalues i hiv).toBC
              ((Values.WellFormed.get hvalues i hiv).weak hD).toBC_closed

/-- A latest future through a replicated suffix of a view below the base is below
    every shared supertype of the base. -/
theorem latestFuture_replicate_shared {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {b r η : BC.Value} (n : Nat) (hr : BC.SharedSubtype D Δ Γ r b)
    (hb : BC.SharedSubtype D Δ Γ b η) :
    BC.SharedSubtype D Δ Γ (latestFuture b (List.replicate n r)) η := by
  cases n with
  | zero => exact hb
  | succ n =>
      simp only [List.replicate_succ, latestFuture, latestFuture_repeat_eq]
      exact .transRule hr hb

/-- `latestFuture_replicate_shared` under `⊢_G ≤ˢ`. -/
theorem latestFuture_replicate_sharedM {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} {ε : Polarity} {b r η : BC.Value} (n : Nat)
    (hr : SharedSubtypeMixed D Δ Γ G ε r b) (hb : SharedSubtypeMixed D Δ Γ G ε b η) :
    SharedSubtypeMixed D Δ Γ G ε (latestFuture b (List.replicate n r)) η := by
  cases n with
  | zero => exact hb
  | succ n =>
      simp only [List.replicate_succ, latestFuture, latestFuture_repeat_eq]
      exact .transRule hr hb

/-- A dead-current CML's snapshot image recovers any supported future view.
    The base bound and the OLD ordinary chain are used explicitly. -/
theorem Value.cyclicSnapshot_cml_shared
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α A : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {β : Option Lifetime}
    {τ_f τ_view η : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed D Δ Γ Α allow)
    (hb : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).SnapshotBounds D Δ Γ Α bases)
    (hd : BC.LftDead Γ α) (hm : τ_view ∈ τ_f :: τs)
    (hs : SharedSubtypeGhostPol D Δ Γ (.pm Γ) (.mutLoan β τ_view) η) :
    SharedSubtypeGhostPol D Δ Γ (.pm Γ)
      ((Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).cyclicSnapshot bases true A).toBC η := by
  obtain ⟨hbw, -⟩ := hb [] vis ℓ Α_c α τ_f τs (.base rfl rfl)
  have hmember := hw.2.2.1.mem_subtypePm hm
  have hbase' : SubtypeGhostPol D Δ Γ (.pm Γ) Α (bases ℓ) τ_f :=
    (hb.cmlPm (.base rfl rfl)).of_empty_alpha_pm
  have hfcl : τ_f.Closed := hw.2.2.2.1.closed
  have hview := (SubtypeMixed.transRule hbase' hmember).toSharedRecPol hD hbw
    ((hbase'.pkill.closed_iff hD).mpr hfcl)
  have hloan : SharedSubtypeGhostPol D Δ Γ (.pm Γ) (bases ℓ) (.mutLoan β τ_view) :=
    .mutLoanRight rfl rfl (hview.kill_mono_pm β)
  have hresult := latestFuture_replicate_sharedM τs.length
    (SharedSubtypeMixed.of_bc_pm ((hb.cmlView (.base rfl rfl)).1.shared (Δ := Δ.toBC) Γ.toLftCtx))
    (.transRule hloan hs)
  cases vis with
  | false =>
      simpa only [Value.cyclicSnapshot, Value.toBC] using hresult
  | true =>
      simp only [Value.cyclicSnapshot, Value.toBC]
      exact .mutLoanDeadLeft rfl rfl hd hresult

private theorem Value.cyclicSnapshot_cml_observed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α A : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {β : Option Lifetime}
    {τ_f τ_view τ₀ η : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed D Δ Γ Α allow)
    (hb : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).SnapshotBounds D Δ Γ Α bases)
    (ho : τ₀.ObservationHead) (hl : τ₀.AllValidLifetimes Γ)
    (himage : SharedSubtypeGhostPol D Δ Γ (.pm Γ)
      (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).toBC τ₀)
    (hm : τ_view ∈ τ_f :: τs)
    (hs : SharedSubtypeGhostPol D Δ Γ (.pm Γ) (.mutLoan β τ_view) η) :
    SharedSubtypeGhostPol D Δ Γ (.pm Γ)
      ((Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).cyclicSnapshot bases true A).toBC η := by
  have hd : BC.LftDead Γ α := by
    cases vis with
    | false => exact hw.1 rfl
    | true =>
        simp only [Value.toBC] at himage
        have h := himage.observation_source ho hl
        simpa only [BC.LftVar.toFree?_monadLift] using h
  exact Value.cyclicSnapshot_cml_shared hD hw hb hd hm hs

/-- Local copy of the pre-open-binders `SharedSubtypeVT.pendingBorrow_initial_current`
    (removed upstream). -/
private theorem SharedSubtypeVT.pendingBorrow_initial_currentSim
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ γ : Lifetime} {β : Option Lifetime}
    {reservation : Option Lifetime}
    {p f₀ f promise future : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f).WellFormed D Δ Γ Α allow)
    (hv : (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f).AllValidLifetimes Γ)
    (hγ : BC.LftLive Γ γ)
    (h : SharedSubtypeVT D Δ Γ (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f)
      (.resBorrow reservation promise (some γ) future)) :
    SharedSubtypeGhostPol D Δ Γ (.pm Γ) p promise := by
  cases h with
  | resBorrow he hα hβ hm hf hs =>
      cases he
      have hp := (hw.2.2.2.2.1.mem_subtypePm hm).toSharedRecPol hD hw.2.2.2.2.2.2.2.1.toL
      exact .transRule hp (hs.resBorrow_components hγ).2.2.2
  | resBorrowRight he hi =>
      injection he with h₁ h₂ h₃ h₄
      rw [BC.LftVar.some_free_eq_monadLift] at h₃
      subst h₂ h₃ h₄
      exact (hi.pendingBorrow_not_live_mutBorrow hv hγ).elim
  | lit he | var he | mutBorrow he | cyclicMutBorrow he | deadMutBorrow he
  | shrBorrow he | deadShrBorrow he
  | mutLoan he | virtualMutLoan he | cyclicMutLoan he | fakeMutLoan he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | cyclicResBorrow he
  | activatedResBorrow he | activatedResBorrowSkip he
  | resLoan he | cyclicResLoan he | activatedResLoan he | activatedResLoanSkip he
  | resLoanDeadRight he | box he | tuple he | botBot he | botEnter he | bot he
  | shrLoanLeft he | mutLoanRight he | shrLoanRight he
  | adt he | cons he | symbolicElim he | symbolicSubtype he
  | ifThenElseTrue he | ifThenElseFalse he | fnPtr he => cases he

/-- Local copy of the pre-open-binders `SharedSubtypeVT.cyclicBorrow_live_current`
    (removed upstream). -/
private theorem SharedSubtypeVTP.cyclicBorrow_live_currentSim
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ γ : Lifetime} {β : Option Lifetime}
    {p f₀ f promise current : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).WellFormed D Δ Γ Α allow)
    (h : SharedSubtypeVTP Γ D Δ Γ (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts)
      (.mutBorrow (some γ) promise current)) :
    SharedSubtypeGhostPol D Δ Γ (.pm Γ) p current := by
  cases h with
  | cyclicResBorrow he ht hβ hm hf hs =>
      cases he
      injection ht with h₁ h₂ h₃
      rw [BC.LftVar.some_free_eq_monadLift] at h₁
      subst h₁ h₂ h₃
      exact .transRule ((hw.2.2.2.2.1.mem_subtypePm hm).toSharedRecPol hD hw.2.2.2.2.2.2.1.toL) hs
  | lit he | var he | mutBorrow he | cyclicMutBorrow he | deadMutBorrow he
  | shrBorrow he | deadShrBorrow he
  | mutLoan he | virtualMutLoan he | cyclicMutLoan he | fakeMutLoan he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | resBorrow he
  | activatedResBorrow he | activatedResBorrowSkip he | resBorrowRight he
  | resLoan he | cyclicResLoan he | activatedResLoan he | activatedResLoanSkip he
  | resLoanDeadRight he | box he | tuple he | botBot he | botEnter he | bot he
  | shrLoanLeft he | mutLoanRight he | shrLoanRight he
  | adt he | cons he | symbolicElim he | symbolicSubtype he
  | ifThenElseTrue he | ifThenElseFalse he | fnPtr he => cases he

private theorem SharedReservedRoot.not_observation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {observe : Bool} {observer : Option Lifetime} {current τ : BC.Value}
    (hr : SharedReservedRoot D Δ Γ G observe observer current τ)
    (ho : τ.ObservationHead) (hl : τ.AllValidLifetimes Γ) : False := by
  cases τ with
  | symbolic | ifThenElse => cases ho
  | box | tuple | adt | cons =>
      simp only [SharedReservedRoot] at hr
  | mutBorrow α p c | shrBorrow α c =>
      cases α with
      | none => cases ho
      | some α => exact BC.LftLiveOptV.not_dead_toFree hl.unfoldStep.1 (by simp) hr
  | lit | var | mutLoan | shrLoan | resLoan | resBorrow | bot | fnPtr => cases ho

private theorem Value.cyclicSnapshot_arb_shared
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {bases : SnapTable} {A : BC.LftSet} {α β : Option Lifetime} {γ : Lifetime}
    {p f promise old current : BC.Value} {child : Value}
    (herase : ∀ F x y, BC.SnapErasure D Γ.toLftCtx F x (bases.erase F x y))
    (hsource : SharedSubtypeGhostPol D Δ Γ (.pm Γ)
      (Value.activatedResBorrow α p β f child).toBC (.mutBorrow (some γ) promise old))
    (hchild : SharedSubtypeGhostPol D Δ Γ (.pm Γ)
      (child.cyclicSnapshot bases true A).toBC (.mutBorrow (some γ) promise current))
    (hγ : ¬ BC.LftDead Γ (some γ)) :
    SharedSubtypeGhostPol D Δ Γ (.pm Γ)
      ((Value.activatedResBorrow α p β f child).cyclicSnapshot bases true A).toBC
      (.mutBorrow (some γ) promise current) := by
  simp only [Value.toBC] at hsource
  obtain ⟨hα, hβ, hp, hc⟩ := hsource.resBorrow_viewVar hγ
  obtain ⟨c, hcurrent, hbelow⟩ := hchild.borrowCurrentVar hγ
  cases β with
  | none => exact (hγ (BC.LftDead.empty.leDead hβ)).elim
  | some β =>
      simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isSome_some,
        ↓reduceIte, hcurrent, Option.map_some, Option.getD_some]
      exact .transRule (.resBorrowActivate rfl rfl hα)
        (.mutBorrow rfl rfl hβ hp (.transRule (SharedSubtypeMixed.of_bc_pm ((herase _ _ _).shared (Δ := Δ.toBC) Γ.toLftCtx)) hbelow))

private theorem Value.cyclicSnapshot_arb_reserved
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {bases : SnapTable} {A : BC.LftSet} {α β : Option Lifetime}
    {reservation : Option Lifetime} {observer : Lifetime} {p f old future current : BC.Value} {child : Value}
    (herase : ∀ F x y, BC.SnapErasure D Γ.toLftCtx F x (bases.erase F x y))
    (hsource : SharedSubtypeGhostPol D Δ Γ (.pm Γ)
      (Value.activatedResBorrow α p β f child).toBC (.resBorrow reservation old (some observer) future))
    (hchild : SharedSubtypeGhostPol D Δ Γ (.pm Γ)
      (child.cyclicSnapshot bases true A).toBC (.mutBorrow (some observer) future current))
    (hl : BC.LftLive Γ observer) :
    SharedSubtypeGhostPol D Δ Γ (.pm Γ)
      ((Value.activatedResBorrow α p β f child).cyclicSnapshot bases true A).toBC
      (.resBorrow reservation current (some observer) future) := by
  simp only [Value.toBC] at hsource
  obtain ⟨hα, hβ, hf, hp⟩ := hsource.resBorrow_components hl
  obtain ⟨c, hc, hcurrent⟩ := hchild.borrowCurrent hl
  cases β with
  | none => exact ((BC.LftDead.empty.leDead hβ).not_live hl).elim
  | some β =>
      simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isSome_some,
        ↓reduceIte, hc, Option.map_some, Option.getD_some]
      exact .resBorrow rfl rfl hα hβ
        (.transRule (SharedSubtypeMixed.of_bc_pm ((herase _ _ _).shared (Δ := Δ.toBC) Γ.toLftCtx)) hcurrent) hf

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Reflect a supported constructor-only refinement into the retained snapshot
    image. The OLD image bound controls current lifetimes and own header
    arguments; shared support alone would not suffice. -/
theorem Value.cyclicSnapshot_constructor_reflection
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {v : Value} {τ₀ η : BC.Value}
    (hD : D.WellFormed)
    (hw : v.WellFormed D Δ Γ Α allow) (hv : v.AllValidLifetimes Γ)
    (hl : τ₀.AllValidLifetimes Γ) (hlc : τ₀.Closed) (hb : v.SnapshotBounds D Δ Γ Α bases)
    (himage : SharedSubtypeGhostPol D Δ Γ (.pm Γ) v.toBC τ₀)
    (hs : SharedSubtypeVT D Δ Γ v η) (hcf : BC.ConstructorRefines D τ₀ η) :
    SharedSubtypeGhostPol D Δ Γ (.pm Γ) (v.cyclicSnapshot bases true Α).toBC η := by
  have hctx := hb.ctx
  obtain ⟨Γ, g, hg, anc, hanc⟩ := Γ
  simp only at hctx
  subst hctx
  classical
  have hvcl : v.toBC.Closed := (hw.weak hD).toBC_closed
  by_cases heq : η = τ₀
  · subst η
    have hsw := v.cyclicSnapshot_wellFormed true hD hw.to_allowDead hb (fun _ => rfl)
    have hsr := v.cyclicSnapshot_repr true hD hw hb
    exact SharedSubtypeMixed.transRule (hsr.toBC_sharedSubtype hD hw hsw) himage
  · have transparent {e : PathElem} {child : Value}
        (ho : τ₀.ObservationHead) (hr : v.preparationChild = some (e, child))
        (hc : SharedSubtypeVT D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ child η) :
        SharedSubtypeGhostPol D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) (v.cyclicSnapshot bases true Α).toBC η := by
      have hread := Value.preparationChild_read hr
      have hsize := Value.preparationChild_size hr
      have hcw := hw.read_at hread
      obtain ⟨hci, hparent⟩ :=
        Value.preparationChild_imageM hw hv ho hl hr himage
      exact hparent η
        (Value.cyclicSnapshot_constructor_reflection hD hcw (hv.read hread) hl hlc
          (hb.subread hread) hci hc hcf)
    have reflect_arl {α β : Option Lifetime} {p c f : BC.Value} {child : Value}
        (he : v = .activatedResLoan α p c β f child)
        (ho : τ₀.ObservationHead) (hc : SharedSubtypeVT D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ child η) :
        SharedSubtypeGhostPol D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) (v.cyclicSnapshot bases true Α).toBC η := by
      subst v
      simp only [Value.toBC] at himage
      cases β with
      | some β =>
          exact ((SharedReservedRoot.resLoan (fun hd => hd.not_live hv.2.1) himage.pkill).not_observation ho hl).elim
      | none =>
          have hhead := hw.2.1
          rw [BC.Value.WellFormed.resLoan_iff] at hhead
          have hi : SharedSubtypeGhostPol D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) child.toBC τ₀ :=
            .transRule (hw.2.2.2.toSharedRecPol hD hw.2.2.1.toBC)
              (.transRule (.resLoanDeadRight rfl rfl hw.1 hhead.1
                (hhead.1.symm.trans hhead.2.1)) himage)
          have hread : Read (.activatedResLoan α p c none f child) [.loan] child :=
            .activatedResLoan rfl rfl (.base rfl rfl)
          have hchild := Value.cyclicSnapshot_constructor_reflection hD hw.2.2.1 hv.2.2.1
            hl hlc (hb.subread hread) hi hc hcf
          have hw' := Value.cyclicSnapshot_wellFormed
            (.activatedResLoan α p c none f child) true hD hw.to_allowDead hb (fun _ => rfl)
          rw [Value.cyclicSnapshot] at hw'
          have hhead' := hw'.2.1
          simp only [Bool.true_and, Option.isNone, ↓reduceIte] at hhead'
          rw [BC.Value.WellFormed.resLoan_iff] at hhead'
          simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isNone, ↓reduceIte]
          exact .transRule (.resLoanActivate rfl rfl hw.1 hhead'.1
            (hhead'.1.symm.trans hhead'.2.1)) (.mutLoanDeadLeft rfl rfl .empty
              (.transRule (SharedSubtypeMixed.of_bc_pm ((hb.erase _ _ _).shared (Δ := Δ.toBC) bases.ctx)) hchild))
    have reflect_cons {T : String} {n : Nat}
        {τs olds news : List BC.Value}
        (hη : η = .cons T n τs news)
        (ho : τ₀.ObservationHead)
        (hlold : BC.Values.AllValidLifetimes bases.ctx olds)
        (hlcold : ∀ i (hi : i < olds.length), olds[i].Closed)
        (hlen : olds.length = news.length)
        (hfields : ∀ i (hi : i < news.length) (hi' : i < olds.length),
          BC.ConstructorRefines D olds[i] news[i])
        (hbound : ∀ {αv : Option (List (Option Lifetime))} {τv : List BC.Value}
          {values : List Value} {cons : Bool},
          v = .adt T n cons αv τv values →
          SharedSubtypeGhostPol D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) (.cons T n τv (values.map Value.toBC))
            (.cons T n τs olds)) :
        SharedSubtypeGhostPol D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) (v.cyclicSnapshot bases true Α).toBC η := by
      subst η
      cases hs with
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observationM hw hv ho hl himage.pkill).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVTP.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowRight =>
          simp_all only [reduceCtorEq]
      | cons he ht hlenτ hh hlenV hcomponents =>
          subst v
          cases ht
          rename_i flag αv τv values
          have hci := Value.adt_constructor_image_shared hD hw
          have hcicl := (hci.pkill.closed_iff hD).mpr hvcl
          have hciw := (hci.pkill.wellFormedL_iff hD hcicl).mpr hw.toBC
          have hold := hbound rfl
          have holdlive : (BC.Value.cons T n τs olds).AllValidLifetimes bases.ctx :=
            BC.Value.AllValidLifetimes.ofUnfoldStep hlold
          obtain ⟨hname, hindex, hlenArgs, hhead, hlenOld, holdfields⟩ :=
            hold.structural_componentsRec hD hciw hcicl holdlive
          simp only [Value.cyclicSnapshot, Bool.or_true, Value.toBC]
          refine .cons rfl rfl hlenArgs hhead
            (by simp only [List.length_map, SnapTable.realizeFields_length,
              Values.cyclicSnapshot_length, hlenV]) ?_
          intro i hi
          have hiValue : i < values.length := by simpa only [List.length_map,
            SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
          have hiNew : i < news.length := by omega
          have hiOld : i < olds.length := by omega
          have hread : Read (.adt T n flag αv τv values) [.field i] values[i] :=
            .fieldAdt rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl)
          have himg : SharedSubtypeGhostPol D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) values[i].toBC olds[i] := by
            have hfield := holdfields i (by simpa using hiValue)
            rw [List.getElem_map] at hfield
            exact hfield
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiNew)
          have hresult := Value.cyclicSnapshot_constructor_reflection hD
            (hw.read_at hread) (hv.read hread)
            (BC.Values.AllValidLifetimes.getElem hlold i hiOld) (hlcold i hiOld)
            (hb.subread hread) himg (hcomponents i hiValue) (hfields i hiNew hiOld)
          rw [Value.alphaAt_fieldAdt hiValue] at hresult
          have hreal := bases.realizeAt_realized true Α T n flag αv τv i
            (values[i].cyclicSnapshot bases true Α)
          rw [hb.decls] at hreal
          rw [List.getElem_map, SnapTable.realizeFields_getElem,
            Values.cyclicSnapshot_get bases true Α values i hiValue]
          exact .transRule (SharedSubtypeMixed.of_bc_pm (hreal.toBC_shared Δ.toBC bases.ctx)) hresult
      | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc =>
          subst v
          exact (Value.no_opaque_observationM hw hv ho hl himage.pkill).elim
      | lit he ht => cases ht
      | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
      | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | bot
      | mutLoanRight | shrLoanRight =>
          simp_all only [reduceCtorEq]
      | fnPtr he ht => cases ht
    unfold BC.ConstructorRefines at hcf
    split at hcf
    case h_1 =>
      rename_i old new
      have ho : (BC.Value.box old).ObservationHead := trivial
      cases hs with
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observationM hw hv ho hl himage.pkill).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVTP.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowRight =>
          simp_all only [reduceCtorEq]
      | box he ht hc =>
          subst v
          cases ht
          rename_i child
          have hread : Read (.box child) [.deref] child :=
            .derefBox rfl rfl (.base rfl rfl)
          simp only [Value.toBC] at himage
          have hbcwf := hw.toBC
          simp only [Value.toBC] at hbcwf hvcl
          have hchild := himage.structural_componentsRec hD hbcwf hvcl hl
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .box rfl rfl
            (Value.cyclicSnapshot_constructor_reflection (v := child) (τ₀ := old) (η := new)
              hD hw hv hl.unfoldStep hlc
              (hb.subread hread) hchild hc hcf)
      | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc =>
          subst v
          exact (Value.no_opaque_observationM hw hv ho hl himage.pkill).elim
      | lit he ht => cases ht
      | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
      | deadShrBorrow | fakeMutLoan | shrLoan | botBot | adt | cons | bot
      | mutLoanRight | shrLoanRight =>
          simp_all only [reduceCtorEq]
      | fnPtr he ht => cases ht
    case h_2 =>
      obtain ⟨rfl, rfl, hcf⟩ := hcf
      rename_i old α promise new
      obtain ⟨α, rfl⟩ := BC.LftVar.free_of_LC_nil hlc.1
      have ho : (BC.Value.mutBorrow (some α) promise old).ObservationHead := trivial
      have hcfWhole : BC.ConstructorRefines D (.mutBorrow (some α) promise old)
          (.mutBorrow (some α) promise new) := by
        simp only [BC.ConstructorRefines]
        exact ⟨trivial, trivial, hcf⟩
      cases hs with
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observationM hw hv ho hl himage.pkill).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have himage' := himage
          simp only [Value.toBC] at himage'
          have hi := SharedSubtypeMixed.transRule (hw.2.2.toSharedRecPol hD hw.2.1.toBC)
            (.transRule (.resBorrowRight rfl rfl) himage')
          have hchild := Value.cyclicSnapshot_constructor_reflection hD hw.2.1 hv.2.2.1
            hl hlc (hb.subread (.activatedResBorrow rfl rfl (.base rfl rfl))) hi hc hcfWhole
          exact Value.cyclicSnapshot_arb_shared hb.erase himage hchild
            (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp hl.unfoldStep.1))
      | cyclicResBorrow he ht hge hm hf hc =>
          subst v
          injection ht with h₁ h₂ h₃
          rw [BC.LftVar.some_free_eq_monadLift] at h₁
          subst h₁ h₂ h₃
          have hbcwf := hw.toBC
          simp only [Value.toBC] at himage hbcwf hvcl
          have hcurrent := (himage.structural_componentsRec hD hbcwf hvcl hl).1
          have hpromise := himage.mutBorrow_promise (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp hl.unfoldStep.1))
          have hbase := (hw.2.2.2.2.1.mem_subtypePm hm).toSharedRecPol hD hw.2.2.2.2.2.2.1.toL
          simp only [Value.cyclicSnapshot, ↓reduceIte, Value.toBC]
          exact .mutBorrow (β := some α) rfl rfl (by simpa only [BC.LftVar.toFree?_monadLift, toFree?_some_free] using hcurrent) hpromise
            (latestFuture_replicate_sharedM _ (SharedSubtypeMixed.of_bc_pm ((hb.crb (.base rfl rfl)).1.shared (Δ := Δ.toBC) bases.ctx))
              (.transRule hbase hc))
      | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowRight =>
          simp_all only [reduceCtorEq]
      | mutBorrow he ht hge hp hc =>
          subst v
          injection ht with h₁ h₂ h₃
          rw [BC.LftVar.some_free_eq_monadLift] at h₁
          subst h₁ h₂ h₃
          rename_i ℓ α₀ current promisePin promiseValue child
          have hread : Read (.mutBorrow ℓ α₀ current promisePin promiseValue child) [.deref] child :=
            .derefMutBorrow rfl rfl (.base rfl rfl)
          simp only [Value.toBC] at himage
          have hbcwf := hw.toBC
          simp only [Value.toBC] at hbcwf hvcl
          have hparts := himage.structural_componentsRec hD hbcwf hvcl hl
          have hpromise := himage.mutBorrow_promise (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp hl.unfoldStep.1))
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .mutBorrow (β := some α) rfl rfl (by simpa only [BC.LftVar.toFree?_monadLift, toFree?_some_free] using hparts.1) hpromise
            (Value.cyclicSnapshot_constructor_reflection hD hw.2.2.2.1 hv.2.2.2.2
              hl.unfoldStep.2.2 hlc.2.2 (hb.subread hread) hparts.2.2 hc hcf)
      | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc
      | cyclicMutBorrow he ht hge hp hc | deadMutBorrow he ht hge hp hc =>
          subst v
          exact (Value.no_opaque_observationM hw hv ho hl himage.pkill).elim
      | lit he ht => cases ht
      | var | tuple | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan | box
      | botBot | adt | cons | bot | mutLoanRight | shrLoanRight =>
          simp_all only [reduceCtorEq]
      | fnPtr he ht => cases ht
    case h_3 =>
      obtain ⟨rfl, hcf⟩ := hcf
      rename_i old α new
      obtain ⟨α, rfl⟩ := BC.LftVar.free_of_LC_nil hlc.1
      have ho : (BC.Value.shrBorrow (some α) old).ObservationHead := trivial
      cases hs with
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observationM hw hv ho hl himage.pkill).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVTP.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowRight =>
          simp_all only [reduceCtorEq]
      | shrBorrow he ht hge hc =>
          subst v
          injection ht with h₁ h₂
          rw [BC.LftVar.some_free_eq_monadLift] at h₁
          subst h₁ h₂
          simp only [Value.toBC] at himage
          have hbcwf := hw.toBC
          simp only [Value.toBC] at hbcwf hvcl
          obtain ⟨hcurrent, hchild⟩ := himage.structural_componentsRec hD hbcwf hvcl hl
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .shrBorrow (β := some α) rfl rfl
            (by simpa only [BC.LftVar.toFree?_monadLift, toFree?_some_free] using hcurrent) hc
      | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc | deadShrBorrow he ht hge hc =>
          subst v
          exact (Value.no_opaque_observationM hw hv ho hl himage.pkill).elim
      | lit he ht => cases ht
      | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | fakeMutLoan | shrLoan
      | box | botBot | adt | cons | bot | mutLoanRight | shrLoanRight =>
          simp_all only [reduceCtorEq]
      | fnPtr he ht => cases ht
    case h_4 =>
      rename_i old new
      have hi := SharedSubtypeMixed.transRule himage
        (SharedSubtypeMixed.mutLoanDeadLeft (α := none) rfl rfl (.empty) (.refl rfl))
      have hv' := SharedSubtypeVTP.transGhost hD hw hs
        (SharedSubtypeMixed.mutLoanDeadLeft (α := none) rfl rfl (.empty) (.refl rfl))
      have hr := Value.cyclicSnapshot_constructor_reflection hD hw hv hl.unfoldStep.2 hlc.2 hb hi hv' hcf
      exact .mutLoanRight (α := none) rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact hr)
    case h_5 =>
      obtain ⟨rfl, hcf⟩ := hcf
      rename_i old α new
      obtain ⟨a₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      have hi := SharedSubtypeMixed.transRule himage
        (SharedSubtypeMixed.shrLoanLeft rfl rfl (.refl rfl))
      have hv' := SharedSubtypeVTP.transGhost hD hw hs
        (SharedSubtypeMixed.shrLoanLeft rfl rfl (.refl rfl))
      have hr := Value.cyclicSnapshot_constructor_reflection hD hw hv hl.unfoldStep.2 hlc.2 hb hi hv' hcf
      exact .shrLoanRight rfl rfl hr
    case h_6 =>
      obtain ⟨hlen, hcf⟩ := hcf
      rename_i olds news
      have ho : (BC.Value.tuple olds).ObservationHead := trivial
      cases hs with
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observationM hw hv ho hl himage.pkill).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVTP.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowRight =>
          simp_all only [reduceCtorEq]
      | tuple he ht hlenV hcomponents =>
          subst v
          cases ht
          rename_i values
          simp only [Value.toBC] at himage
          have hbcwf := hw.toBC
          simp only [Value.toBC] at hbcwf hvcl
          obtain ⟨hlenOld, holdfields⟩ := himage.structural_componentsRec hD hbcwf hvcl hl
          simp only [Value.cyclicSnapshot, Value.toBC]
          refine .tuple rfl rfl (by simp [Values.cyclicSnapshot_length, hlenV]) ?_
          intro i hi
          have hiValue : i < values.length := by simpa only
            [List.length_map, Values.cyclicSnapshot_length] using hi
          have hiNew : i < news.length := by omega
          have hiOld : i < olds.length := by omega
          have hread : Read (.tuple values) [.field i] values[i] :=
            .fieldTuple rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl)
          have himg : SharedSubtypeGhostPol D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) values[i].toBC olds[i] := by
            have hfield := holdfields i (by simpa using hiValue)
            rw [List.getElem_map] at hfield
            exact hfield
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiNew)
          have hresult := Value.cyclicSnapshot_constructor_reflection hD
            (hw.read_at hread) (hv.read hread)
            (BC.Values.AllValidLifetimes.getElem hl.unfoldStep i hiOld)
            (BC.Values.LC_iff.mp hlc _ (List.getElem_mem hiOld))
            (hb.subread hread) himg (hcomponents i hiValue) (hcf i hiNew hiOld)
          rw [Value.alphaAt_fieldTuple hiValue,
            ← Values.cyclicSnapshot_get bases true Α values i hiValue] at hresult
          simpa only [List.getElem_map] using hresult
      | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc =>
          subst v
          exact (Value.no_opaque_observationM hw hv ho hl himage.pkill).elim
      | lit he ht => cases ht
      | var | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
      | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | cons | bot
      | mutLoanRight | shrLoanRight =>
          simp_all only [reduceCtorEq]
      | fnPtr he ht => cases ht
    case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlen, hcf⟩ := hcf
      rename_i olds T n τs news
      apply reflect_cons rfl trivial hl.unfoldStep
        (fun i hi => BC.Values.LC_iff.mp hlc.2 _ (List.getElem_mem hi)) hlen hcf
      intro αv τv values flag he
      subst v
      have hci := Value.adt_constructor_image_shared hD hw
      exact .transRule hci himage
    case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hn, hlen, hcf⟩ := hcf
      rename_i αs T n τs news
      obtain ⟨αs, rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hlc.1
      simp only [map_toFree?_map_ofOpt] at hlen hcf
      have holdw := (himage.pkill.wellFormedL_iff hD).mp hw.toBC
      have holdcl := (himage.pkill.closed_iff hD).mp hvcl
      obtain ⟨hbelow, htarget, hlift⟩ :=
        (BC.SharedSubtype.refl rfl).constructor_common_refinement_of_subtype
          (Γ := bases.ctx) (c := n) hD hT hn holdw holdcl
      apply reflect_cons rfl trivial (hlift bases.ctx hl).unfoldStep
        (fun i hi => BC.TypeDecl.fieldTypes_closed_of_wellFormedV hD hT ⟨hlc, holdw⟩ i hi) hlen hcf
      intro αv τv values flag he
      subst v
      have hci := Value.adt_constructor_image_shared hD hw
      have hciw := (hci.pkill.wellFormedL_iff hD ((hci.pkill.closed_iff hD).mpr hvcl)).mpr hw.toBC
      exact (SharedSubtypeMixed.transRule hci himage).constructor_target hD hT hciw
        ((hci.pkill.closed_iff hD).mpr hvcl)
    case h_9 =>
      obtain ⟨rfl, rfl, rfl, hcf⟩ := hcf
      rename_i old α p c new
      obtain ⟨a₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      have hiw : (BC.Value.resLoan (a₀ >>= fun x => pure (BC.LftVar.free x)) p c none
          old).WellFormedV D Δ.toBC :=
        ⟨hlc, (himage.pkill.wellFormedL_iff hD).mp hw.toBC⟩
      have hnw := hs.wellFormed hD hw
      have hOldDrop :=
        (BC.InitialLoanPath.resLoan (Γ := bases.ctx) (β := none) rfl .empty
          (.refl rfl)).toSharedRec hiw.2
      have hNewDrop :=
        (BC.InitialLoanPath.resLoan (Γ := bases.ctx) (β := none) rfl .empty
          (.refl rfl)).toSharedRec hnw
      have hi := SharedSubtypeMixed.transRule himage (SharedSubtypeMixed.of_bc_pm hOldDrop)
      have hv' := SharedSubtypeVTP.trans hD hw hs hNewDrop
      have hnew := Value.cyclicSnapshot_constructor_reflection hD hw hv hl.unfoldStep.2.2.2.2 hlc.2.2.2.2
        hb hi hv' hcf
      have hsw := v.cyclicSnapshot_wellFormed true hD hw.to_allowDead hb (fun _ => rfl)
      have hsr := v.cyclicSnapshot_repr true hD hw hb
      have hdecr := hsr.toBC_sharedSubtype hD hw hsw
      have hold := SharedSubtypeMixed.transRule hdecr himage
      obtain ⟨f, hp, hf, rebuild⟩ := hold.resLoan_future_lensRec hD hsw.toBC hiw hl
        (hk := fun h => h.pkill)
      have hcurrent := hcf.project_loan_pathM hD (BC.Value.WellFormedV.resLoan_iff.mp hiw).2.2.2.2.1
        hl.unfoldStep.2.2.2.2 hp
        ⟨(hsw.weak hD).toBC_closed, hsw.toBC⟩ hf hnew
      exact rebuild new (SharedSubtypeMixed.of_bc_pm
        (hcf.sharedSubtypeRec hD (BC.Value.WellFormedV.resLoan_iff.mp hiw).2.2.2.2.1)) hcurrent
    case h_10 =>
      obtain ⟨rfl, rfl, rfl, hcf⟩ := hcf
      rename_i old α new β f
      obtain ⟨β, rfl⟩ := BC.LftVar.free_of_LC_nil hlc.2.2.1
      obtain ⟨a₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      have hiw : (BC.Value.resBorrow (a₀ >>= fun x => pure (BC.LftVar.free x)) old
          (some (.free β)) f).WellFormedV D Δ.toBC :=
        ⟨hlc, (himage.pkill.wellFormedL_iff hD).mp hw.toBC⟩
      have hcfWhole := hcf.resBorrow_current (α := (a₀ >>= fun x => pure (BC.LftVar.free x)))
        (β := .free β) (f := f)
      have hnewLive := (hcfWhole.initial_supportRec hD hiw).1 bases.ctx hl
      have hαSize : 0 < sizeOf (BC.LftVar.ofOpt a₀) := by
        cases a₀ with
        | none => simp [BC.LftVar.ofOpt]
        | some a => simp only [BC.LftVar.ofOpt, Option.map_some, Option.some.sizeOf_spec]; omega
      by_cases hmutable : SharedSubtypeGhostPol D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) v.toBC (.mutBorrow (some β) f old)
      · have hold := SharedSubtypeVTP.transGhost hD hw (hw.shared_toBC hD) hmutable
        have hlold : (BC.Value.mutBorrow (some β) f old).AllValidLifetimes bases.ctx :=
          (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩)
        have hview := SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hw hv hold hlold hnewLive hs
        have hctor : BC.ConstructorRefines D (.mutBorrow (some β) f old) (.mutBorrow (some β) f new) := by
          rw [BC.ConstructorRefines]
          exact ⟨rfl, rfl, hcf⟩
        have hresult := Value.cyclicSnapshot_constructor_reflection hD hw hv hlold
          ⟨hlc.2.2.1, hlc.2.2.2, hlc.2.1⟩ hb hmutable hview hctor
        exact .transRule hresult (.transRule (.resBorrowRight (α := none) (β := some β) rfl rfl)
          (.resBorrow (α := none) (α' := a₀) (β := some β) (β' := some β) rfl rfl
            (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
      · cases v with
        | ifThenElse s b child τ_i_0 other =>
            apply False.elim
            apply hmutable
            cases b with
            | false | true =>
                exact himage.resBorrow_nonloan_to_mutBorrow (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)
                  (by intros; simp [Value.toBC]) (by intros; simp [Value.toBC])
                  (by intros; simp [Value.toBC]) (by intros; simp [Value.toBC])
        | resBorrow res_b ℓ c₀ a p ts b₀ b future₀ future =>
            have hnew := hs.pendingBorrow_initial_currentSim hD hw hv (BC.LftLiveOptV_free.mp hnewLive.unfoldStep.2.1)
            cases res_b with
            | false => exact ((hw.2.2.2.1 rfl).not_live hv.2.1).elim
            | true =>
                simp only [Value.toBC] at himage
                obtain ⟨hα, hβ, hf, hp⟩ := himage.resBorrow_components (α := some _)
                  (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)
                simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte]
                exact .resBorrow rfl rfl hα hβ
                  (latestFuture_replicate_sharedM _
                    (SharedSubtypeMixed.of_bc_pm ((hb.rb (.base rfl rfl)).1.shared (Δ := Δ.toBC) bases.ctx)) hnew) hf
        | cyclicResBorrow ℓ Α_c b₀ b future₀ future p ts =>
            have hnew : SharedSubtypeGhostPol D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) p new := by
              cases hs with
              | symbolicElim he | symbolicSubtype he | ifThenElseTrue he | ifThenElseFalse he => cases he
              | resBorrowRight ht hi =>
                  injection ht with h₁ h₂ h₃ h₄
                  rw [BC.LftVar.some_free_eq_monadLift] at h₃
                  subst h₂ h₃ h₄
                  exact hi.cyclicBorrow_live_currentSim hD hw
              | lit he ht => cases ht
              | var he ht | mutBorrow he ht | cyclicMutBorrow he ht | deadMutBorrow he ht
              | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | shrLoan he ht
              | cyclicResBorrow he ht | activatedResLoan he ht
              | box he ht | tuple he ht | botBot he ht | adt he ht | cons he ht => cases ht
              | fnPtr he ht => cases he
              | resBorrow he | resLoan he | cyclicResLoan he | cyclicMutLoan he
              | mutLoan he | virtualMutLoan he | activatedResBorrow he
              | activatedResLoanSkip he | activatedResBorrowSkip he
              | virtualMutLoanSkip he
              | fakeMutLoanSkip he | botEnter he | shrLoanLeft he => cases he
              | resLoanDeadRight ht | bot ht | mutLoanRight ht | shrLoanRight ht => cases ht
            simp only [Value.toBC] at himage
            obtain ⟨hβ, hf, hp⟩ := himage.mutBorrow_resBorrow_components (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)
            simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte]
            exact .transRule (.mutBorrow rfl rfl hβ hf
              (latestFuture_replicate_sharedM _ (SharedSubtypeMixed.of_bc_pm ((hb.crb (.base rfl rfl)).1.shared (Δ := Δ.toBC) bases.ctx)) hnew))
              (.transRule (.resBorrowRight (α := none) (β := some β) rfl rfl)
                (.resBorrow (α := none) (α' := a₀) (β := some β) (β' := some β) rfl rfl
                  (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
        | cyclicMutLoan vis ℓ Α_c a future ts =>
            have hnew := hs.cml_constructor_base_pm rfl hw hD hnewLive trivial rfl
            obtain ⟨hbaseW, -⟩ := hb [] vis ℓ Α_c a future ts (.base rfl rfl)
            have hbase := hb.cmlPm (.base rfl rfl)
            have hresult := latestFuture_replicate_sharedM ts.length
              (SharedSubtypeMixed.of_bc_pm ((hb.cmlView (.base rfl rfl)).1.shared (Δ := Δ.toBC) bases.ctx))
              (SharedSubtypeMixed.transRule (hbase.toSharedRecPol hD hbaseW
                ((hbase.pkill.closed_iff hD).mpr hw.2.2.2.1.closed)) hnew)
            cases vis with
            | false =>
                simpa only [Value.cyclicSnapshot, Value.toBC] using hresult
            | true =>
                simp only [Value.toBC] at himage
                have hd := himage.mutLoan_to_resBorrow_dead (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)
                simp only [Value.cyclicSnapshot, Value.toBC]
                exact .mutLoanDeadLeft rfl rfl hd hresult
        | activatedResBorrow a p b future child =>
            have himg := himage
            simp only [Value.toBC] at himg
            obtain ⟨hα, hβ, hf, hp⟩ := himg.resBorrow_components (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)
            have hbLive : BC.LftLiveNonempty bases.ctx b := by
              cases b with
              | none => exact ((BC.LftDead.empty.leDead hβ).not_live (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)).elim
              | some b => exact hv.2.1
            have hchild := hs.activatedBorrow_reserved_current hD hw hv hbLive hnewLive
            have hi : SharedSubtypeGhostPol D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) child.toBC
                (.mutBorrow (some β) f old) :=
              .transRule (hw.2.2.toSharedRecPol hD hw.2.1.toBC) (.mutBorrow rfl rfl hβ hf hp)
            have hctor : BC.ConstructorRefines D (.mutBorrow (some β) f old) (.mutBorrow (some β) f new) := by
              rw [BC.ConstructorRefines]
              exact ⟨rfl, rfl, hcf⟩
            have hresult := Value.cyclicSnapshot_constructor_reflection
              (v := child) (τ₀ := .mutBorrow (some β) f old) (η := .mutBorrow (some β) f new)
              hD hw.2.1 hv.2.2.1
              (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩) ⟨hlc.2.2.1, hlc.2.2.2, hlc.2.1⟩
              (hb.subread (.activatedResBorrow rfl rfl (.base rfl rfl))) hi hchild hctor
            exact Value.cyclicSnapshot_arb_reserved hb.erase himage hresult
              (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)
        | activatedResLoan a p c b future child =>
            have himg := himage
            simp only [Value.toBC] at himg
            have hd := himg.resLoan_to_resBorrow_dead (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)
            cases b with
            | some b => exact (hd.not_live hv.2.1).elim
            | none =>
                have hh := hw.2.1
                rw [BC.Value.WellFormed.resLoan_iff] at hh
                have hi : SharedSubtypeGhostPol D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) child.toBC
                    (.resBorrow (a₀ >>= fun x => pure (BC.LftVar.free x)) old (some β) f) :=
                  .transRule (hw.2.2.2.toSharedRecPol hD hw.2.2.1.toBC)
                    (.transRule (.resLoanDeadRight rfl rfl hw.1 hh.1 (hh.1.symm.trans hh.2.1)) himg)
                have hchild := hs.activatedResLoan_constructor hnewLive trivial (hs.wellFormed hD hw)
                have hresult := Value.cyclicSnapshot_constructor_reflection hD hw.2.2.1 hv.2.2.1
                  hl hlc (hb.subread (.activatedResLoan rfl rfl (.base rfl rfl))) hi hchild hcfWhole
                have hw' := Value.cyclicSnapshot_wellFormed
                  (.activatedResLoan a p c none future child) true hD hw.to_allowDead hb
                  (fun _ => rfl)
                rw [Value.cyclicSnapshot] at hw'
                have hh' := hw'.2.1
                simp only [Bool.true_and, Option.isNone, ↓reduceIte] at hh'
                rw [BC.Value.WellFormed.resLoan_iff] at hh'
                simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isNone, ↓reduceIte]
                exact .transRule (.resLoanActivate rfl rfl hw.1 hh'.1 (hh'.1.symm.trans hh'.2.1))
                  (.mutLoanDeadLeft rfl rfl .empty
                    (.transRule (SharedSubtypeMixed.of_bc_pm ((hb.erase _ _ _).shared (Δ := Δ.toBC) bases.ctx)) hresult))
        | fakeMutLoan a child =>
            have himg := himage
            simp only [Value.toBC] at himg
            have hd := himg.mutLoan_to_resBorrow_dead (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)
            have hi : SharedSubtypeGhostPol D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) child.toBC
                (.resBorrow (a₀ >>= fun x => pure (BC.LftVar.free x)) old (some β) f) :=
              .transRule (.mutLoanRight rfl rfl (.refl rfl)) himg
            have hchild := hs.constructor_child rfl hw hv hnewLive trivial
            have hresult := Value.cyclicSnapshot_constructor_reflection (v := child) hD hw hv.2
              hl hlc (hb.subread (.fakeMutLoan rfl rfl (.base rfl rfl))) hi hchild hcfWhole
            simp only [Value.cyclicSnapshot, Value.toBC]
            exact .mutLoanDeadLeft rfl rfl hd hresult
        | shrLoan vis ℓ a child =>
            have hchild := hs.constructor_child rfl hw hv hnewLive trivial
            have hi : SharedSubtypeGhostPol D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) child.toBC
                (.resBorrow (a₀ >>= fun x => pure (BC.LftVar.free x)) old (some β) f) := by
              cases vis with
              | false => simpa only [Value.toBC] using himage
              | true =>
                  exact .transRule (.shrLoanRight rfl rfl (.refl rfl)) (by simpa only [Value.toBC] using himage)
            have hresult := Value.cyclicSnapshot_constructor_reflection hD hw.2 hv.2 hl hlc
              (hb.subread (.shrLoan rfl rfl (.base rfl rfl))) hi hchild hcfWhole
            cases vis with
            | false => simpa only [Value.cyclicSnapshot, Value.toBC] using hresult
            | true =>
                simp only [Value.cyclicSnapshot, Value.toBC]
                exact .shrLoanLeft rfl rfl hresult
        | mutLoan vis ℓ a₀ a future ts =>
            cases vis with
            | false => exact ((hw.2.1 rfl).not_live hv.2.1).elim
            | true =>
                simp only [Value.toBC] at himage
                exact ((himage.mutLoan_to_resBorrow_dead (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)).not_live hv.2.1).elim
        | virtualMutLoan a₀ a child future ts =>
            simp only [Value.toBC] at himage
            exact ((himage.mutLoan_to_resBorrow_dead (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)).not_live hv.2.1).elim
        | cyclicResLoan vis ℓ Α_c b₀ b future ts child =>
            cases vis with
            | false => exact ((hw.2.1 rfl).not_live hv.2.1).elim
            | true =>
                simp only [Value.toBC] at himage
                exact ((himage.mutLoan_to_resBorrow_dead (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)).not_live hv.2.1).elim
        | resLoan res ℓ a₀ a p child vis b₀ b future ts =>
            cases res with
            | false =>
                cases vis with
                | false => exact (((hw.2.2.2.2.2.2.2.2.1 rfl).leDead hw.2.1).not_live hv.2.2.1).elim
                | true =>
                    simp only [Value.toBC] at himage
                    exact (((himage.mutLoan_to_resBorrow_dead (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)).leDead hw.2.1).not_live hv.2.2.1).elim
            | true =>
                simp only [Value.toBC] at himage
                exact (((himage.resLoan_to_resBorrow_dead (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)).leDead hw.2.1).not_live hv.2.2.1).elim
        | lit tag lv =>
            have hshape := himage.pkill.toShape
            cases tag with
            | none => simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
            | some tag =>
                obtain ⟨s, visible⟩ := tag
                cases visible with
                | false => simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
                | true => simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
        | var | tuple | box | mutBorrow | cyclicMutBorrow | deadMutBorrow
        | shrBorrow | deadShrBorrow | bot =>
            apply False.elim
            apply hmutable
            exact himage.resBorrow_nonloan_to_mutBorrow (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)
              (by intros; simp [Value.toBC]) (by intros; simp [Value.toBC])
              (by intros; simp [Value.toBC]) (by intros; simp [Value.toBC])
        | fnPtr f τs τ_fn =>
            apply False.elim
            apply hmutable
            refine himage.resBorrow_nonloan_to_mutBorrow (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1) ?_ ?_ ?_ ?_
            · intro α c he
              simp only [Value.toBC] at he
              subst he
              exact (hw.visibleFnPtr_foreign_absurd rfl).elim
            · intro α c he
              simp only [Value.toBC] at he
              subst he
              exact (hw.visibleFnPtr_foreign_absurd rfl).elim
            · intro α p c β f he
              simp only [Value.toBC] at he
              subst he
              exact (hw.visibleFnPtr_foreign_absurd rfl).elim
            · intro α p β f he
              simp only [Value.toBC] at he
              subst he
              exact (hw.visibleFnPtr_foreign_absurd rfl).elim
        | adt T n cons αs τs values =>
            have hshape := himage.pkill.toShape
            cases cons with
            | false =>
                cases αs with
                | none => simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
                | some αs => simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
            | true => simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
    case h_11 => exact (heq hcf).elim
termination_by (sizeOf η, sizeOf v)
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

end BorrowCheck.LLBCA

end
