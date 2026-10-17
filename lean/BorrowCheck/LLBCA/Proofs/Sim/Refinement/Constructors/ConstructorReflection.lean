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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {values : List Value}
    (hD : D.WellFormed)
    (hw : (Value.adt T n cons αs τs values).WellFormed D Δ Γ Α allow) :
    BC.SharedSubtype D Δ.toBC Γ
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
            BC.Subtype.toSharedRec hD (htyped rfl i hiv (by omega))
              (Values.WellFormed.get hvalues i hiv).toBC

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

/-- A dead-current CML's snapshot image recovers any supported future view.
    The base bound and the OLD ordinary chain are used explicitly. -/
theorem Value.cyclicSnapshot_cml_shared
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α A : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {β : Option Lifetime}
    {τ_f τ_view η : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed D Δ Γ Α allow)
    (hb : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).SnapshotBounds D Δ Γ Α bases)
    (hd : BC.LftDead Γ α) (hm : τ_view ∈ τ_f :: τs)
    (hs : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) η) :
    BC.SharedSubtype D Δ.toBC Γ
      ((Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).cyclicSnapshot bases true A).toBC η := by
  obtain ⟨hbw, hbase⟩ := hb [] vis ℓ Α_c α τ_f τs (.base rfl rfl)
  have hmember := hw.2.2.1.mem_subtype hm
  have hbase' : BC.Subtype D Δ.toBC Γ Α (bases ℓ) τ_f :=
    hbase.mono_alpha (Finset.empty_subset Α)
  have hview := (hbase'.trans hmember).toSharedRec hD hbw
  have hloan : BC.SharedSubtype D Δ.toBC Γ (bases ℓ) (.mutLoan β τ_view) :=
    .mutLoanRight rfl rfl (hview.mono (BC.Ctx.Le.kill_self Γ β))
  have hresult := latestFuture_replicate_shared τs.length
    ((hb.cmlView (.base rfl rfl)).1.shared Γ) (.transRule hloan hs)
  cases vis with
  | false =>
      simpa only [Value.cyclicSnapshot, Value.toBC] using hresult
  | true =>
      simp only [Value.cyclicSnapshot, Value.toBC]
      exact .mutLoanDeadLeft rfl rfl hd hresult

private theorem Value.cyclicSnapshot_cml_observed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α A : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {β : Option Lifetime}
    {τ_f τ_view τ₀ η : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed D Δ Γ Α allow)
    (hb : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).SnapshotBounds D Δ Γ Α bases)
    (ho : τ₀.ObservationHead) (hl : τ₀.AllValidLifetimes Γ)
    (himage : BC.SharedSubtype D Δ.toBC Γ
      (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).toBC τ₀)
    (hm : τ_view ∈ τ_f :: τs)
    (hs : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) η) :
    BC.SharedSubtype D Δ.toBC Γ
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ γ : Lifetime} {β : Option Lifetime}
    {reservation : Option Lifetime}
    {p f₀ f promise future : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f).WellFormed D Δ Γ Α allow)
    (hv : (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f).AllValidLifetimes Γ)
    (hγ : BC.LftLive Γ γ)
    (h : SharedSubtypeVT D Δ Γ (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f)
      (.resBorrow reservation promise (some γ) future)) :
    BC.SharedSubtype D Δ.toBC Γ p promise := by
  cases h with
  | resBorrow he hα hβ hm hf hs =>
      cases he
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.2.2.1.toL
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
private theorem SharedSubtypeVT.cyclicBorrow_live_currentSim
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ γ : Lifetime} {β : Option Lifetime}
    {p f₀ f promise current : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).WellFormed D Δ Γ Α allow)
    (h : SharedSubtypeVT D Δ Γ (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts)
      (.mutBorrow (some γ) promise current)) :
    BC.SharedSubtype D Δ.toBC Γ p current := by
  cases h with
  | cyclicResBorrow he ht hβ hm hf hs =>
      cases he
      injection ht with h₁ h₂ h₃
      rw [BC.LftVar.some_free_eq_monadLift] at h₁
      subst h₁ h₂ h₃
      exact .transRule ((hw.2.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.2.1.toL) hs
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
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {observe : Bool} {observer : Option Lifetime} {current τ : BC.Value}
    (hr : SharedReservedRoot D Δ Γ observe observer current τ)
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {bases : SnapTable} {A : BC.LftSet} {α β : Option Lifetime} {γ : Lifetime}
    {p f promise old current : BC.Value} {child : Value}
    (herase : ∀ F x y, BC.SnapErasure D Γ F x (bases.erase F x y))
    (hsource : BC.SharedSubtype D Δ.toBC Γ
      (Value.activatedResBorrow α p β f child).toBC (.mutBorrow (some γ) promise old))
    (hchild : BC.SharedSubtype D Δ.toBC Γ
      (child.cyclicSnapshot bases true A).toBC (.mutBorrow (some γ) promise current))
    (hγ : ¬ BC.LftDead Γ (some γ)) :
    BC.SharedSubtype D Δ.toBC Γ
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
        (.mutBorrow rfl rfl hβ hp (.transRule ((herase _ _ _).shared (Δ := Δ.toBC) Γ) hbelow))

private theorem Value.cyclicSnapshot_arb_reserved
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {bases : SnapTable} {A : BC.LftSet} {α β : Option Lifetime}
    {reservation : Option Lifetime} {observer : Lifetime} {p f old future current : BC.Value} {child : Value}
    (herase : ∀ F x y, BC.SnapErasure D Γ F x (bases.erase F x y))
    (hsource : BC.SharedSubtype D Δ.toBC Γ
      (Value.activatedResBorrow α p β f child).toBC (.resBorrow reservation old (some observer) future))
    (hchild : BC.SharedSubtype D Δ.toBC Γ
      (child.cyclicSnapshot bases true A).toBC (.mutBorrow (some observer) future current))
    (hl : BC.LftLive Γ observer) :
    BC.SharedSubtype D Δ.toBC Γ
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
        (.transRule ((herase _ _ _).shared (Δ := Δ.toBC) Γ) hcurrent) hf

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Reflect a supported constructor-only refinement into the retained snapshot
    image. The OLD image bound controls current lifetimes and own header
    arguments; shared support alone would not suffice. -/
theorem Value.cyclicSnapshot_constructor_reflection
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {v : Value} {τ₀ η : BC.Value}
    (hD : D.WellFormed)
    (hw : v.WellFormed D Δ Γ Α allow) (hv : v.AllValidLifetimes Γ)
    (hl : τ₀.AllValidLifetimes Γ) (hlc : τ₀.LCv []) (hb : v.SnapshotBounds D Δ Γ Α bases)
    (himage : BC.SharedSubtype D Δ.toBC Γ v.toBC τ₀)
    (hs : SharedSubtypeVT D Δ Γ v η) (hcf : BC.ConstructorRefines D τ₀ η) :
    BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true Α).toBC η := by
  /- TODO(closed-world, Addendum 4 A): proof quarantined in session 5 — it relied on
     lemmas that are false for non-closed values (`Subtype/Compat.wellFormedL_iff`,
     `WellFormedL.fnPtr_open`, `openLft_congr`, `LayoutEquivalent.subtypeRecV` over
     `LCv`, …), now restated over closed values. Thread `Closed` (instead of `LCv []`
     or nothing) into this statement's callers and restore the proof (git history:
     commit ee33eda2). -/
  sorry

end BorrowCheck.LLBCA

end
