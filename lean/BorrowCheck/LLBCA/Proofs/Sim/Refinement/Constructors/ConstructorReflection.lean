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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allow : Bool} {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {values : List Value}
    {ηs : List Lifetime}
    (hw : (Value.adt T n cons αs τs values ηs).WellFormed D Δ Γ Α allow)
    (hex : ∀ T_d, D.HasTypeDecl T T_d → T_d.ctorExists n = []) :
    BC.SharedSubtype D Δ.toBC Γ
      (.cons T n τs (values.map Value.toBC))
      (Value.adt T n cons αs τs values ηs).toBC := by
  cases cons with
  | true => simp only [Value.toBC]; exact .refl rfl
  | false =>
      obtain ⟨⟨T_d, hT, hshape, hαs, hτs, hc, -, hfields⟩, hvalues, hhead⟩ := hw
      cases αs with
      | none => cases hshape.mpr rfl
      | some αs =>
          have hex := hex T_d hT
          obtain ⟨hlen, hcompat, htyped⟩ := hfields (T_d.fieldTypes n αs τs (ηs.map some)) rfl
          obtain ⟨-, hηs, htyped⟩ := htyped rfl
          have hηs : ηs = [] := by
            rw [hex] at hηs
            exact List.length_eq_zero_iff.mp hηs
          subst hηs
          simp only [List.map_nil] at htyped hlen
          simp only [Value.toBC, coeLft_eq_map]
          refine .consAdt rfl rfl hT
            (by simpa using hαs _ rfl) rfl
            (fun j hj => .refl rfl) hc hex rfl (by simpa using hlen) ?_
          intro i hi
          -- TODO(exadt-w3): the field typings are extended (option (A′)), while the shared
          -- constructor image is plain shared subtyping (Subtype-Cons-Adt fields); restate
          -- `adt_constructor_image_shared` with an extended view in a mode.
          exact sorry

/-- A latest future through a replicated suffix of a view below the base is below
    every shared supertype of the base. -/
theorem latestFuture_replicate_shared {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {Α A : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {β : Option Lifetime}
    {τ_f τ_view η : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed D Δ Γ Α allow)
    (hb : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).SnapshotBounds D Δ Γ Α bases)
    (hd : BC.LftDead Γ α) (hm : τ_view ∈ τ_f :: τs)
    (hsx : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) η) :
    BC.SharedSubtype D Δ.toBC Γ
      ((Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).cyclicSnapshot bases true A).toBC η := by
  have hs : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) η := by
    -- TODO(exadt-w3): snapshot reflection (pending main-agent decision on the snapshot
    -- typing question): the view of the loan is now an extended subtyping in `ext(Γ)`
    -- (SharedSubtype-CyclicMutableLoan), while the snapshot image is compared by PLAIN
    -- shared subtyping.
    sorry
  obtain ⟨hbw, hbase⟩ := hb [] vis ℓ Α_c α τ_f τs (.base rfl rfl)
  have hmember : BC.Subtype D Δ.toBC Γ Α τ_f τ_view := by
    -- TODO(exadt-w3): snapshot reflection (pending main-agent decision on the snapshot
    -- typing question): the subtyped sequence of a cyclic mutable loan is now an
    -- extended subtyping chain in `ext(Γ)` (`hw.2.2.1.mem_subtype hm`), while the
    -- snapshot image is compared by PLAIN shared subtyping; plain from extended holds
    -- only when no step binds existential lifetimes of a constructor.
    sorry
  have hbase' : BC.Subtype D Δ.toBC Γ Α (bases ℓ) τ_f :=
    hbase.mono_alpha (Finset.empty_subset Α)
  have hview := (hbase'.trans hmember).toSharedRec
  have hloan : BC.SharedSubtype D Δ.toBC Γ (bases ℓ) (.mutLoan β τ_view) :=
    .sharedMutLoanRight rfl rfl rfl (hview.mono (BC.Ctx.Le.kill_self Γ β))
  have hresult := latestFuture_replicate_shared τs.length
    ((hb.cmlView (.base rfl rfl)).1.shared hD hbw Γ) (.transRule hloan hs)
  cases vis with
  | false =>
      simpa only [Value.cyclicSnapshot, Value.toBC] using hresult
  | true =>
      simp only [Value.cyclicSnapshot, Value.toBC]
      exact .mutLoanDeadLeft rfl rfl (by decide) hd hresult

private theorem Value.cyclicSnapshot_cml_observed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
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
    (hs : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) η) :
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Α : BC.LftSet}
    {allow : Bool}
    {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ γ : Lifetime} {β : Option Lifetime}
    {reservation : Option Lifetime}
    {p f₀ f promise future : BC.Value} {ts : List BC.Value}
    (hw : (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f).WellFormed D Δ Γ Α allow)
    (hv : (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f).AllValidLifetimes Γ)
    (hγ : BC.LftLive Γ γ) (hm : ExtModeLive Γ m)
    (h : SharedSubtypeVT D Δ Γ m (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f)
      (.resBorrow reservation promise (some γ) future)) :
    BC.SharedSubtype D Δ.toBC Γ p promise := by
  generalize hv₀ : Value.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f = v at h
  generalize ht₀ : BC.Value.resBorrow reservation promise (some γ) future = τ at h
  induction h with
  | resBorrow he hα hβ hmem hf hs =>
      -- TODO(exadt-w3): snapshot reflection (pending main-agent decision on the snapshot
      -- typing question): the promise `p ≤ τ_view` (subtyped sequence) and the view
      -- step `τ_view ≤ promise` are now extended subtypings in `ext(Γ)` (mode `m`),
      -- while this lemma concludes PLAIN shared subtyping.
      sorry
  | resBorrowExists he hρ hα hβ hmem hf hs =>
      -- TODO(exadt-w3): as for SharedSubtype-ReservedBorrow (extended view step in
      -- `shared-exists(ρ^?)`, plain conclusion).
      sorry
  | resBorrowRight he hi =>
      subst hv₀ ht₀
      injection he with h₁ h₂ h₃ h₄
      rw [BC.LftVar.some_free_eq_monadLift] at h₃
      subst h₂ h₃ h₄
      exact (hi.pendingBorrow_not_live_mutBorrow hm.1 hm.2 hv).elim
  | existsSubsume hρ hi hs₁ =>
      -- TODO(exadt-w3): SharedSubtype-Exists-Subsume: the reserved borrow is seen at
      -- `τ₁`, related to the reserved-borrow target only by an extended subtyping in
      -- `shared-exists(ρ)`; as for SharedSubtype-ReservedBorrow-Exists (extended view step,
      -- plain conclusion).
      sorry
  | lower hρ hle _ ih =>
      have hmρ : ExtModeLive _ (.sharedExists _) :=
        ⟨BC.ExtSubtypeMode.isShared_sharedExists _,
          fun _ h hd => by cases h; exact hm.2 _ hρ (hd.leDead hle)⟩
      exact ih hw hv hγ hmρ hv₀ ht₀
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he
  | shrBorrow he | deadShrBorrow he
  | mutLoan he | mutLoanExists he | virtualMutLoan he | virtualMutLoanExists he
  | cyclicMutLoan he | fakeMutLoan he | fakeMutLoanExists he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | cyclicResBorrow he
  | cyclicResBorrowExists he
  | activatedResBorrow he | activatedResBorrowSkip he
  | resLoan he | resLoanExists he | cyclicResLoan he | cyclicResLoanExists he
  | activatedResLoan he | activatedResLoanSkip he
  | box he | tuple he | botBot he | botEnter he
  | shrLoanLeft he
  | adt he | adtView he | cons he | symbolicElim he | symbolicSubtype he
  | ifThenElseTrue he | ifThenElseFalse he | fnPtr he | ghost he =>
      subst hv₀
      cases he
  | resLoanDeadRight he | bot he | mutLoanRight he | shrLoanRight he =>
      subst ht₀
      cases he

/-- Local copy of the pre-open-binders `SharedSubtypeVT.cyclicBorrow_live_current`
    (removed upstream). -/
private theorem SharedSubtypeVT.cyclicBorrow_live_currentSim
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Α : BC.LftSet}
    {allow : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ γ : Lifetime} {β : Option Lifetime}
    {p f₀ f promise current : BC.Value} {ts : List BC.Value}
    (hw : (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).WellFormed D Δ Γ Α allow)
    (h : SharedSubtypeVT D Δ Γ m (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts)
      (.mutBorrow (some γ) promise current)) :
    BC.SharedSubtype D Δ.toBC Γ p current := by
  generalize hv₀ : Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts = v at h
  generalize ht₀ : BC.Value.mutBorrow (some γ) promise current = τ at h
  induction h with
  | cyclicResBorrow he ht hβ hmem hf hs =>
      -- TODO(exadt-w3): snapshot reflection (pending main-agent decision on the snapshot
      -- typing question): `p ≤ τ_view` (subtyped sequence) and `τ_view ≤ current` are
      -- now extended subtypings in `ext(Γ)`, while this lemma concludes PLAIN shared
      -- subtyping.
      sorry
  | cyclicResBorrowExists he ht hρ hβ hmem hf hs =>
      -- TODO(exadt-w3): as for SharedSubtype-CyclicReservedBorrow (extended view step
      -- in `shared-exists(ρ^?)`, plain conclusion).
      sorry
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he
  | shrBorrow he | deadShrBorrow he
  | mutLoan he | mutLoanExists he | virtualMutLoan he | virtualMutLoanExists he
  | cyclicMutLoan he | fakeMutLoan he | fakeMutLoanExists he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | resBorrow he
  | resBorrowExists he
  | activatedResBorrow he | activatedResBorrowSkip he
  | resLoan he | resLoanExists he | cyclicResLoan he | cyclicResLoanExists he
  | activatedResLoan he | activatedResLoanSkip he
  | box he | tuple he | botBot he | botEnter he
  | shrLoanLeft he
  | adt he | adtView he | cons he | symbolicElim he | symbolicSubtype he
  | ifThenElseTrue he | ifThenElseFalse he | fnPtr he | ghost he =>
      subst hv₀
      cases he
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
         `shared-exists(ρ^?)`, `τ` a mutable or reserved borrow type. Needs the statement
         generalised to a view followed by a BC chain (modes decreasing outwards through the
         SharedSubtype-Lower nodes) and the head inversion of that chain
         (`ExtSubtype.mutBorrow_target_chain`), with mode liveness (`ExtModeLive`); at a mutable
         borrow the content steps are in `cross(Γ, m, β^?)` (pre-existing open configuration
         `ρ ≤ γ`, `β ≤ γ`, `β ∦ ρ`). -/
      sorry
  | resBorrowRight he | resLoanDeadRight he | bot he | mutLoanRight he
  | shrLoanRight he =>
      subst ht₀
      cases he
  | lower _ _ _ ih => exact ih hw hv₀ ht₀

/-- The promise of a cyclic reserved borrow seen at a reserved-borrow target with a live
    future lifetime is below the target's promise. -/
private theorem SharedSubtypeVT.cyclicBorrow_resBorrow_currentSim
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Α : BC.LftSet}
    {allow : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
    {p f₀ f new fut : BC.Value} {ts : List BC.Value} {a : Option BC.LftVar} {γ : Lifetime}
    (hw : (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).WellFormed D Δ Γ Α allow)
    (h : SharedSubtypeVT D Δ Γ m (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts)
      (.resBorrow a new (some (.free γ)) fut)) :
    BC.SharedSubtype D Δ.toBC Γ p new := by
  generalize hv₀ : Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts = v at h
  generalize ht₀ : BC.Value.resBorrow a new (some (.free γ)) fut = τ at h
  induction h with
  | symbolicElim he | symbolicSubtype he | ifThenElseTrue he | ifThenElseFalse he =>
      subst hv₀
      cases he
  | resBorrowRight ht hi =>
      subst hv₀ ht₀
      injection ht with h₁ h₂ h₃ h₄
      rw [BC.LftVar.some_free_eq_monadLift] at h₃
      subst h₂ h₃ h₄
      exact hi.cyclicBorrow_live_currentSim hw
  | existsSubsume hρ hi hs₁ =>
      /- TODO(exadt-w3): SharedSubtype-Exists-Subsume (as for
         MutableLoan-Right-Exists): the cyclic reserved borrow is seen at `τ₁`, related to
         the reserved-borrow target only by extended subtyping in `shared-exists(ρ)`;
         needs "an extended subtype of a mutable-borrow view in a live shared mode keeps
         its current component" to extract `p ≤ new`. -/
      sorry
  | lower _ _ _ ih => exact ih hw hv₀ ht₀
  | lit he ht | var he ht | mutBorrow he ht | mutBorrowExists he ht | cyclicMutBorrow he ht
  | cyclicMutBorrowExists he ht | deadMutBorrow he ht | deadMutBorrowExists he ht
  | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | fakeMutLoanExists he ht
  | shrLoan he ht
  | cyclicResBorrow he ht | cyclicResBorrowExists he ht | activatedResLoan he ht
  | box he ht | tuple he ht | botBot he ht | adt he ht | adtView he ht
  | cons he ht | fnPtr he ht =>
      subst ht₀
      cases ht
  | resBorrow he | resBorrowExists he | resLoan he | resLoanExists he | cyclicResLoan he
  | cyclicResLoanExists he | cyclicMutLoan he
  | mutLoan he | mutLoanExists he | virtualMutLoan he | virtualMutLoanExists he
  | activatedResBorrow he
  | activatedResLoanSkip he | activatedResBorrowSkip he
  | virtualMutLoanSkip he
  | fakeMutLoanSkip he | botEnter he | shrLoanLeft he | ghost he =>
      subst hv₀
      cases he
  | resLoanDeadRight ht | bot ht | mutLoanRight ht
  | shrLoanRight ht =>
      subst ht₀
      cases ht

private theorem SharedReservedRoot.not_observation
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {bases : SnapTable} {A : BC.LftSet} {α β : Option Lifetime} {γ : Lifetime}
    {p f promise old current : BC.Value} {child : Value}
    (herase : ∀ F x y, BC.SnapErasure D Γ F x (bases.erase F x y))
    (hsource : BC.SharedSubtype D Δ.toBC Γ
      (Value.activatedResBorrow α p β f child).toBC (.mutBorrow (some γ) promise old))
    (hchild : BC.SharedSubtype D Δ.toBC Γ
      (child.cyclicSnapshot bases true A).toBC (.mutBorrow (some γ) promise current))
    (hγ : ¬ BC.LftDead Γ (some γ)) (hD : D.WellFormed)
    (hcw : (child.cyclicSnapshot bases true A).toBC.WellFormed D Δ.toBC) :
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
      exact .transRule (.resBorrowActivate rfl rfl (by decide) hα)
        (.mutBorrow rfl rfl hβ hp (.transRule ((herase _ _ _).shared hD
          (BC.Value.borrowCurrent_wellFormed hcw hcurrent) Γ).of_empty_alpha hbelow.of_empty_alpha))

private theorem Value.cyclicSnapshot_arb_reserved
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {bases : SnapTable} {A : BC.LftSet} {α β : Option Lifetime}
    {reservation : Option Lifetime} {observer : Lifetime} {p f old future current : BC.Value} {child : Value}
    (herase : ∀ F x y, BC.SnapErasure D Γ F x (bases.erase F x y))
    (hsource : BC.SharedSubtype D Δ.toBC Γ
      (Value.activatedResBorrow α p β f child).toBC (.resBorrow reservation old (some observer) future))
    (hchild : BC.SharedSubtype D Δ.toBC Γ
      (child.cyclicSnapshot bases true A).toBC (.mutBorrow (some observer) future current))
    (hl : BC.LftLive Γ observer) (hD : D.WellFormed)
    (hcw : (child.cyclicSnapshot bases true A).toBC.WellFormed D Δ.toBC) :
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
        (.transRule ((herase _ _ _).shared hD (BC.Value.borrowCurrent_wellFormed hcw hc)
            Γ).of_empty_alpha
          hcurrent.of_empty_alpha) hf

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Reflect a supported constructor-only refinement into the retained snapshot
    image. The OLD image bound controls current lifetimes and own header
    arguments; shared support alone would not suffice. -/
theorem Value.cyclicSnapshot_constructor_reflection
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {v : Value} {τ₀ η : BC.Value}
    (hD : D.WellFormed) {Ω : Env} (hm : ExtModeLive Γ m) (hprov : Value.ShcProv Γ Ω m v)
    (hw : v.WellFormed D Δ Γ Α allow) (hv : v.AllValidLifetimes Γ)
    (hl : τ₀.AllValidLifetimes Γ) (hlc : τ₀.Closed) (hb : v.SnapshotBounds D Δ Γ Α bases)
    (himage : BC.SharedSubtype D Δ.toBC Γ v.toBC τ₀)
    (hs : SharedSubtypeVT D Δ Γ m v η) (hcf : BC.ConstructorRefines D τ₀ η) :
    BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true Α).toBC η := by
  have hctx := hb.ctx
  subst hctx
  classical
  have hvcl : v.toBC.Closed := (hw.weak hD).toBC_closed
  have hvF : v.toBC.WellFormed D Δ.toBC := (hw.weak hD).toBCWF
  have hτ₀F : τ₀.WellFormed D Δ.toBC := himage.wf_fwd hD hvF
  have hηF : η.WellFormed D Δ.toBC := hs.wellFormedWF hD hw
  by_cases heq : η = τ₀
  · subst η
    have hsw := v.cyclicSnapshot_wellFormed true hD hw.to_allowDead hb (fun _ => rfl)
    have hsr := v.cyclicSnapshot_repr true hD hw hb
    exact BC.SubtypeM.transRule (hsr.toBC_sharedSubtype hD hw hsw) himage
  · have transparent {e : PathElem} {child : Value}
        (ho : τ₀.ObservationHead) (hr : v.preparationChild = some (e, child))
        (hc : SharedSubtypeVT D Δ bases.ctx m child η) :
        BC.SharedSubtype D Δ.toBC bases.ctx (v.cyclicSnapshot bases true Α).toBC η := by
      have hread := Value.preparationChild_read hr
      have hsize := Value.preparationChild_size hr
      have hcw := hw.read_at hread
      obtain ⟨hci, hparent⟩ :=
        Value.preparationChild_image hw hv ho hl hr himage
      exact hparent η
        (Value.cyclicSnapshot_constructor_reflection hD hm (hprov.ofRead1 hread
            (fun _ _ _ _ _ _ _ _ _ hv => by rw [hv] at hr; simp [Value.preparationChild] at hr)
            (fun _ _ _ _ _ _ _ _ _ hv => by rw [hv] at hr; simp [Value.preparationChild] at hr)
            (fun _ _ _ _ _ _ _ hv => by rw [hv] at hr; simp [Value.preparationChild] at hr)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by rw [hv] at hr; simp [Value.preparationChild] at hr)) hcw (hv.read hread) hl hlc
          (hb.subread hread) hci hc hcf)
    have reflect_ghost {child : Value} {ηs : List Lifetime}
        (he : v = .ghost child ηs) (hc : SharedSubtypeVT D Δ bases.ctx m child η) :
        BC.SharedSubtype D Δ.toBC bases.ctx (v.cyclicSnapshot bases true Α).toBC η := by
      subst v
      have hread : Read (.ghost child ηs) [.loan] child := .ghost rfl rfl (.base rfl rfl)
      simp only [Value.toBC] at himage
      simp only [Value.cyclicSnapshot, Value.toBC]
      exact Value.cyclicSnapshot_constructor_reflection hD hm (hprov.ofRead1 hread (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv)) (hw.read_at hread) (hv.read hread)
        hl hlc (hb.subread hread) himage hc hcf
    have reflect_arl {α β : Option Lifetime} {p c f : BC.Value} {child : Value} {ηs : List Lifetime}
        (he : v = .activatedResLoan α p c β f child ηs)
        (ho : τ₀.ObservationHead) (hc : SharedSubtypeVT D Δ bases.ctx m child η) :
        BC.SharedSubtype D Δ.toBC bases.ctx (v.cyclicSnapshot bases true Α).toBC η := by
      subst v
      simp only [Value.toBC] at himage
      cases β with
      | some β =>
          exact ((SharedReservedRoot.resLoan (fun hd => hd.not_live hv.2.1) himage).not_observation ho hl).elim
      | none =>
          have hhead := hw.2.1
          rw [BC.Value.WellFormed.resLoan_iff] at hhead
          have hi : BC.SharedSubtype D Δ.toBC bases.ctx child.toBC τ₀ :=
            .transRule (by
              -- TODO(exadt-w3): the typing of the child is extended (option (A′)); the
              -- snapshot reflection still consumes plain shared views: migrate
              -- `cyclicSnapshot_constructor_reflection` to extended views in a mode.
              exact sorry)
              (.transRule (.resLoanDeadRight rfl rfl (by decide) hw.1 hhead.1
                (hhead.1.symm.trans hhead.2.1)) himage)
          have hread : Read (.activatedResLoan α p c none f child ηs) [.loan] child :=
            .activatedResLoan rfl rfl (.base rfl rfl)
          have hchild := Value.cyclicSnapshot_constructor_reflection hD hm (hprov.ofRead1 hread (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv)) hw.2.2.1 hv.2.2.1
            hl hlc (hb.subread hread) hi hc hcf
          have hw' := Value.cyclicSnapshot_wellFormed
            (.activatedResLoan α p c none f child ηs) true hD hw.to_allowDead hb (fun _ => rfl)
          rw [Value.cyclicSnapshot] at hw'
          have hhead' := hw'.2.1
          simp only [Bool.true_and, Option.isNone, ↓reduceIte] at hhead'
          rw [BC.Value.WellFormed.resLoan_iff] at hhead'
          simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isNone, ↓reduceIte]
          exact .transRule (.sharedResLoanActivate rfl rfl rfl hw.1 hhead'.1
            (hhead'.1.symm.trans hhead'.2.1)) (.mutLoanDeadLeft rfl rfl (by decide) .empty
              (.transRule ((hb.erase _ _ _).shared hD (hw'.2.2.1.weak hD).toBCWF _) hchild))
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
          {values : List Value} {cons : Bool} {ηs : List Lifetime},
          v = .adt T n cons αv τv values ηs →
          (∀ T_d, D.HasTypeDecl T T_d → T_d.ctorExists n = []) →
          BC.SharedSubtype D Δ.toBC bases.ctx (.cons T n τv (values.map Value.toBC))
            (.cons T n τs olds)) :
        BC.SharedSubtype D Δ.toBC bases.ctx (v.cyclicSnapshot bases true Α).toBC η := by
      subst η
      cases hs with
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resLoanExists he | resBorrow he | resBorrowExists he | cyclicResLoan he
      | cyclicResLoanExists he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVT.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
      | cyclicResBorrow he ht | cyclicResBorrowExists he ht | activatedResLoan he ht
      | activatedResBorrow he ht | resLoanDeadRight ht | resBorrowRight ht =>
          cases ht
      | cons he ht hlenτ hh hlenV hcomponents =>
          subst v
          cases ht
          rename_i flag αv τv values ηs
          by_cases hex : ∀ T_d, D.HasTypeDecl T T_d → T_d.ctorExists n = []
          case neg =>
            -- TODO(exadt-w3): snapshot reflection at a constructor with existential
            -- lifetimes (pending main-agent decision on the snapshot typing question): the
            -- constructor image of the ADT value folds back into the ADT only by extended
            -- subtyping (ExtSubtype-Cons-Adt binds `η⃗`), while the snapshot image is
            -- compared by PLAIN shared subtyping.
            sorry
          have hci := Value.adt_constructor_image_shared hw hex
          have hciw := hci.wf_bwd hD hvF
          have hcicl := (hci.closed_iff hD).mpr hvcl
          have hold := hbound rfl hex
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
          have hread : Read (.adt T n flag αv τv values ηs) [.field i] values[i] :=
            .fieldAdt rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl)
          have himg : BC.SharedSubtype D Δ.toBC bases.ctx values[i].toBC olds[i] := by
            have hfield := holdfields i (by simpa using hiValue)
            rw [List.getElem_map] at hfield
            exact hfield
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiNew)
          have hresult := Value.cyclicSnapshot_constructor_reflection hD hm (hprov.ofRead1 hread (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv))
            (hw.read_at hread) (hv.read hread)
            (BC.Values.AllValidLifetimes.getElem hlold i hiOld) (hlcold i hiOld)
            (hb.subread hread) himg (hcomponents i hiValue) (hfields i hiNew hiOld)
          have hsW := ((values[i].cyclicSnapshot_wellFormed true hD (hw.read_at hread).to_allowDead
            (hb.subread hread) (fun _ => rfl)).weak hD).toBCWF
          rw [Value.alphaAt_fieldAdt hiValue] at hresult hsW
          have hreal := bases.realizeAt_realized true Α T n flag αv τv ηs i
            (values[i].cyclicSnapshot bases true Α)
          rw [hb.decls] at hreal
          rw [List.getElem_map, SnapTable.realizeFields_getElem,
            Values.cyclicSnapshot_get bases true Α values i hiValue]
          exact .transRule (hreal.toBC_shared Δ.toBC hD hsW bases.ctx) hresult
      | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | ghost he hc => exact reflect_ghost he hc
      | cyclicMutLoan he hmem hc =>
          subst v
          -- TODO(exadt-w3): SharedSubtype-CyclicMutableLoan now relates the view through the pinned
          -- relation `pn` (reference 30384077). Missing: `Value.cyclicSnapshot_cml_observed` for a `Pin`.
          have hc := (sorry : ∀ {Γ' : BC.LftCtx} {m' : BC.ExtSubtypeMode} {a b : BC.Value},
            Pin D Δ (.ext Γ') ∅ m' a b → BC.ExtSubtype D Δ.toBC (.ext Γ') ∅ m' a b) hc
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hmem hc
      | mutLoan he | virtualMutLoan he | mutLoanExists he | virtualMutLoanExists he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | lit he ht => cases ht
      | var he ht | tuple he ht | mutBorrow he ht | mutBorrowExists he ht
      | cyclicMutBorrow he ht | cyclicMutBorrowExists he ht | deadMutBorrow he ht
      | deadMutBorrowExists he ht | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht
      | fakeMutLoanExists he ht | shrLoan he ht | box he ht | botBot he ht | adt he ht
      | adtView he ht =>
          cases ht
      | existsSubsume =>
          /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
             `shared-exists(ρ^?)`, `τ` an ADT or constructor type. Needs the statement
             generalised to a view followed by a BC chain (modes decreasing outwards through the
             SharedSubtype-Lower nodes) and the ADT head inversion of that chain (the
             `adt`/`cons` steps of Cons-Adt, Adt-Struct and the `-View` rules, below loans),
             with mode liveness (`ExtModeLive`). -/
          sorry
      | bot ht | mutLoanRight ht | shrLoanRight ht => cases ht
      | lower hρ hle hc =>
          -- TODO(exadt-w3): SharedSubtype-Lower case: the inner view of the same `v` and `η` in `shared-exists(ρ)` decreases neither `(sizeOf η, sizeOf v)` nor gives `ShcProv Γ Ω (shared-exists(ρ)) v` (only `ρ' ≤ ρ` is saturated).
          sorry
      | fnPtr he ht => cases ht
    unfold BC.ConstructorRefines at hcf
    split at hcf
    case h_1 =>
      rename_i old new
      have ho : (BC.Value.box old).ObservationHead := trivial
      cases hs with
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resLoanExists he | resBorrow he | resBorrowExists he | cyclicResLoan he
      | cyclicResLoanExists he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVT.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | cyclicResBorrowExists | activatedResLoan | activatedResBorrow
      | resLoanDeadRight | resBorrowRight =>
          simp_all only [reduceCtorEq]
      | box he ht hc =>
          subst v
          cases ht
          rename_i child
          have hread : Read (.box child) [.deref] child :=
            .derefBox rfl rfl (.base rfl rfl)
          simp only [Value.toBC] at himage
          have hbcwf := hvF
          simp only [Value.toBC] at hbcwf hvcl
          have hchild := himage.structural_componentsRec hD hbcwf hvcl hl
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .box rfl rfl
            (Value.cyclicSnapshot_constructor_reflection (v := child) (τ₀ := old) (η := new)
              hD hm (hprov.ofRead1 hread (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv)) hw hv hl.unfoldStep hlc
              (hb.subread hread) hchild hc hcf)
      | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | ghost he hc => exact reflect_ghost he hc
      | cyclicMutLoan he hmem hc =>
          subst v
          -- TODO(exadt-w3): SharedSubtype-CyclicMutableLoan now relates the view through the pinned
          -- relation `pn` (reference 30384077). Missing: `Value.cyclicSnapshot_cml_observed` for a `Pin`.
          have hc := (sorry : ∀ {Γ' : BC.LftCtx} {m' : BC.ExtSubtypeMode} {a b : BC.Value},
            Pin D Δ (.ext Γ') ∅ m' a b → BC.ExtSubtype D Δ.toBC (.ext Γ') ∅ m' a b) hc
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hmem hc
      | mutLoan he | virtualMutLoan he | mutLoanExists he | virtualMutLoanExists he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | lit he ht => cases ht
      | existsSubsume =>
          /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
             `shared-exists(ρ^?)`, `τ` an ADT or constructor type. Needs the statement
             generalised to a view followed by a BC chain (modes decreasing outwards through the
             SharedSubtype-Lower nodes) and the ADT head inversion of that chain (the
             `adt`/`cons` steps of Cons-Adt, Adt-Struct and the `-View` rules, below loans),
             with mode liveness (`ExtModeLive`). -/
          sorry
      | var | tuple | mutBorrow | mutBorrowExists | cyclicMutBorrow | cyclicMutBorrowExists
      | deadMutBorrow | deadMutBorrowExists | shrBorrow
      | deadShrBorrow | fakeMutLoan | fakeMutLoanExists | shrLoan | botBot | adt | adtView | cons
      | bot | mutLoanRight | shrLoanRight =>
          simp_all only [reduceCtorEq]
      | lower hρ hle hc =>
          -- TODO(exadt-w3): SharedSubtype-Lower case: the inner view of the same `v` and `η` in `shared-exists(ρ)` decreases neither `(sizeOf η, sizeOf v)` nor gives `ShcProv Γ Ω (shared-exists(ρ)) v` (only `ρ' ≤ ρ` is saturated).
          sorry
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
      | resLoan he | resLoanExists he | resBorrow he | resBorrowExists he | cyclicResLoan he
      | cyclicResLoanExists he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have himage' := himage
          simp only [Value.toBC] at himage'
          have hchild := Value.cyclicSnapshot_constructor_reflection hD hm (hprov.ofRead1 (.activatedResBorrow rfl rfl (.base rfl rfl)) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv)) hw.2.1 hv.2.2.1
            hl hlc (hb.subread (.activatedResBorrow rfl rfl (.base rfl rfl)))
            (BC.SubtypeM.transRule (by
              -- TODO(exadt-w3): the typing of the child is extended (option (A′)); the
              -- snapshot reflection still consumes plain shared views: migrate
              -- `cyclicSnapshot_constructor_reflection` to extended views in a mode.
              exact sorry)
              (.transRule (.resBorrowRight rfl rfl) himage')) hc hcfWhole
          exact Value.cyclicSnapshot_arb_shared hb.erase himage hchild
            (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp hl.unfoldStep.1)) hD
            ((Value.cyclicSnapshot_wellFormed _ true hD hw.2.1.to_allowDead
              (hb.subread (.activatedResBorrow rfl rfl (.base rfl rfl)))
              (fun _ => rfl)).weak hD).toBCWF
      | cyclicResBorrow he ht hge hmem hf hc =>
          subst v
          injection ht with h₁ h₂ h₃
          rw [BC.LftVar.some_free_eq_monadLift] at h₁
          subst h₁ h₂ h₃
          have hbcwf := hvF
          simp only [Value.toBC] at himage hbcwf hvcl
          have hcurrent := (himage.structural_componentsRec hD hbcwf hvcl hl).1
          have hpromise := himage.mutBorrow_promise (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp hl.unfoldStep.1))
          simp only [Value.cyclicSnapshot, ↓reduceIte, Value.toBC]
          exact .mutBorrow (β := some α) rfl rfl (by simpa only [BC.LftVar.toFree?_monadLift, toFree?_some_free] using hcurrent) hpromise
            (latestFuture_replicate_shared _
              ((hb.crb (.base rfl rfl)).1.shared hD hw.2.2.2.2.2.2.1 bases.ctx)
              (by
                -- TODO(exadt-w3): snapshot reflection (pending main-agent decision on the
                -- snapshot typing question): the stored promise `τ_p ≤ τ_view` (subtyped
                -- sequence) and the view `τ_view ≤ τ'_c`
                -- (SharedSubtype-CyclicReservedBorrow) are now extended subtypings in
                -- `ext(Γ)`, while the snapshot image is compared by PLAIN shared subtyping.
                exact sorry)).of_empty_alpha
      | cyclicResBorrowExists he ht hρ hge hmem hf hc =>
          -- TODO(exadt-w3): SharedSubtype-CyclicReservedBorrow-Exists (snapshot reflection,
          -- pending main-agent decision): the view is an extended step in
          -- `shared-exists(ρ^?)` from the stored borrow type, not a plain one.
          sorry
      | mutBorrowExists he ht hρ hgeγ hge hc hs hb' =>
          -- TODO(exadt-w3): SharedSubtype-MutableBorrow-Exists (snapshot reflection, pending
          -- main-agent decision): the child is viewed in `cross(Γ, m, γ)` at an intermediate
          -- type related to the target only by an extended step; needs the inversion of
          -- that step and an extended reflection.
          sorry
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
          have hbcwf := hvF
          simp only [Value.toBC] at hbcwf hvcl
          have hparts := himage.structural_componentsRec hD hbcwf hvcl hl
          have hpromise := himage.mutBorrow_promise (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp hl.unfoldStep.1))
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .mutBorrow (β := some α) rfl rfl (by simpa only [BC.LftVar.toFree?_monadLift, toFree?_some_free] using hparts.1) hpromise
            (Value.cyclicSnapshot_constructor_reflection hD (Ω := ⟨[]⟩) hm.strict Value.ShcProv.modeStrict hw.2.2.2.1 hv.2.2.2.2
              hl.unfoldStep.2.2 hlc.2.2 (hb.subread hread) hparts.2.2 hc hcf).of_empty_alpha
      | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | ghost he hc => exact reflect_ghost he hc
      | cyclicMutLoan he hmem hc =>
          subst v
          -- TODO(exadt-w3): SharedSubtype-CyclicMutableLoan now relates the view through the pinned
          -- relation `pn` (reference 30384077). Missing: `Value.cyclicSnapshot_cml_observed` for a `Pin`.
          have hc := (sorry : ∀ {Γ' : BC.LftCtx} {m' : BC.ExtSubtypeMode} {a b : BC.Value},
            Pin D Δ (.ext Γ') ∅ m' a b → BC.ExtSubtype D Δ.toBC (.ext Γ') ∅ m' a b) hc
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hmem hc
      | mutLoan he | virtualMutLoan he | mutLoanExists he | virtualMutLoanExists he
      | cyclicMutBorrow he | cyclicMutBorrowExists he | deadMutBorrow he
      | deadMutBorrowExists he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | lit he ht => cases ht
      | existsSubsume =>
          /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
             `shared-exists(ρ^?)`, `τ` an ADT or constructor type. Needs the statement
             generalised to a view followed by a BC chain (modes decreasing outwards through the
             SharedSubtype-Lower nodes) and the ADT head inversion of that chain (the
             `adt`/`cons` steps of Cons-Adt, Adt-Struct and the `-View` rules, below loans),
             with mode liveness (`ExtModeLive`). -/
          sorry
      | var | tuple | shrBorrow | deadShrBorrow | fakeMutLoan | fakeMutLoanExists | shrLoan | box
      | botBot | adt | adtView | cons | bot | mutLoanRight | shrLoanRight =>
          simp_all only [reduceCtorEq]
      | lower hρ hle hc =>
          -- TODO(exadt-w3): SharedSubtype-Lower case: the inner view of the same `v` and `η` in `shared-exists(ρ)` decreases neither `(sizeOf η, sizeOf v)` nor gives `ShcProv Γ Ω (shared-exists(ρ)) v` (only `ρ' ≤ ρ` is saturated).
          sorry
      | fnPtr he ht => cases ht
    case h_3 =>
      obtain ⟨rfl, hcf⟩ := hcf
      rename_i old α new
      obtain ⟨α, rfl⟩ := BC.LftVar.free_of_LC_nil hlc.1
      have ho : (BC.Value.shrBorrow (some α) old).ObservationHead := trivial
      cases hs with
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resLoanExists he | resBorrow he | resBorrowExists he | cyclicResLoan he
      | cyclicResLoanExists he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVT.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | cyclicResBorrowExists | activatedResLoan | activatedResBorrow
      | resLoanDeadRight | resBorrowRight =>
          simp_all only [reduceCtorEq]
      | shrBorrow he ht hge hc =>
          subst v
          injection ht with h₁ h₂
          rw [BC.LftVar.some_free_eq_monadLift] at h₁
          subst h₁ h₂
          simp only [Value.toBC] at himage
          have hbcwf := hvF
          simp only [Value.toBC] at hbcwf hvcl
          obtain ⟨hcurrent, hchild⟩ := himage.structural_componentsRec hD hbcwf hvcl hl
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .shrBorrow (β := some α) rfl rfl
            (by simpa only [BC.LftVar.toFree?_monadLift, toFree?_some_free] using hcurrent)
            (by
              -- TODO(exadt-w3): snapshot reflection (pending main-agent decision on the
              -- snapshot typing question): the view of a live shared borrow is now the
              -- extended step `&α₀ τ₀ ≤ &β τ'` in `ext(Γ)` (mode `m`), while the snapshot
              -- image is compared by PLAIN shared subtyping.
              exact sorry)
      | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | ghost he hc => exact reflect_ghost he hc
      | cyclicMutLoan he hmem hc =>
          subst v
          -- TODO(exadt-w3): SharedSubtype-CyclicMutableLoan now relates the view through the pinned
          -- relation `pn` (reference 30384077). Missing: `Value.cyclicSnapshot_cml_observed` for a `Pin`.
          have hc := (sorry : ∀ {Γ' : BC.LftCtx} {m' : BC.ExtSubtypeMode} {a b : BC.Value},
            Pin D Δ (.ext Γ') ∅ m' a b → BC.ExtSubtype D Δ.toBC (.ext Γ') ∅ m' a b) hc
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hmem hc
      | mutLoan he | virtualMutLoan he | mutLoanExists he | virtualMutLoanExists he
      | deadShrBorrow he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | lit he ht => cases ht
      | existsSubsume =>
          /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
             `shared-exists(ρ^?)`, `τ` an ADT or constructor type. Needs the statement
             generalised to a view followed by a BC chain (modes decreasing outwards through the
             SharedSubtype-Lower nodes) and the ADT head inversion of that chain (the
             `adt`/`cons` steps of Cons-Adt, Adt-Struct and the `-View` rules, below loans),
             with mode liveness (`ExtModeLive`). -/
          sorry
      | var | tuple | mutBorrow | mutBorrowExists | cyclicMutBorrow | cyclicMutBorrowExists
      | deadMutBorrow | deadMutBorrowExists | fakeMutLoan | fakeMutLoanExists | shrLoan
      | box | botBot | adt | adtView | cons | bot | mutLoanRight
      | shrLoanRight =>
          simp_all only [reduceCtorEq]
      | lower hρ hle hc =>
          -- TODO(exadt-w3): SharedSubtype-Lower case: the inner view of the same `v` and `η` in `shared-exists(ρ)` decreases neither `(sizeOf η, sizeOf v)` nor gives `ShcProv Γ Ω (shared-exists(ρ)) v` (only `ρ' ≤ ρ` is saturated).
          sorry
      | fnPtr he ht => cases ht
    case h_4 =>
      rename_i old new
      have hi := BC.SubtypeM.transRule himage
        (BC.SubtypeM.mutLoanDeadLeft (α := none) rfl rfl (by decide) .empty (.refl rfl))
      have hv' := SharedSubtypeVT.trans hm.1 hD hw
          hprov.satBelowMode
          hs (BC.SharedSubtype.toExt hm.1
        (BC.SubtypeM.mutLoanDeadLeft (α := none) rfl rfl (by decide) .empty (.refl rfl)))
      have hr := Value.cyclicSnapshot_constructor_reflection hD hm hprov hw hv hl.unfoldStep.2 hlc.2 hb hi hv' hcf
      exact .sharedMutLoanRight rfl (α := none) rfl rfl (hr.mono (BC.Ctx.Le.kill_self bases.ctx
          none))
    case h_5 =>
      obtain ⟨rfl, hcf⟩ := hcf
      rename_i old α new
      obtain ⟨a₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      have hi := BC.SubtypeM.transRule himage
        (BC.SubtypeM.sharedShrLoanLeft rfl rfl rfl (.refl rfl))
      have hv' := SharedSubtypeVT.trans hm.1 hD hw
          hprov.satBelowMode
          hs (BC.SharedSubtype.toExt hm.1
        (BC.SubtypeM.sharedShrLoanLeft rfl rfl rfl (.refl rfl)))
      have hr := Value.cyclicSnapshot_constructor_reflection hD hm hprov hw hv hl.unfoldStep.2 hlc.2 hb hi hv' hcf
      exact .shrLoanRight rfl rfl hr.of_empty_alpha
    case h_6 =>
      obtain ⟨hlen, hcf⟩ := hcf
      rename_i olds news
      have ho : (BC.Value.tuple olds).ObservationHead := trivial
      cases hs with
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resLoanExists he | resBorrow he | resBorrowExists he | cyclicResLoan he
      | cyclicResLoanExists he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVT.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | cyclicResBorrowExists | activatedResLoan | activatedResBorrow
      | resLoanDeadRight | resBorrowRight =>
          simp_all only [reduceCtorEq]
      | tuple he ht hlenV hcomponents =>
          subst v
          cases ht
          rename_i values
          simp only [Value.toBC] at himage
          have hbcwf := hvF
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
          have himg : BC.SharedSubtype D Δ.toBC bases.ctx values[i].toBC olds[i] := by
            have hfield := holdfields i (by simpa using hiValue)
            rw [List.getElem_map] at hfield
            exact hfield
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiNew)
          have hresult := Value.cyclicSnapshot_constructor_reflection hD hm (hprov.ofRead1 hread (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv))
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
      | ghost he hc => exact reflect_ghost he hc
      | cyclicMutLoan he hmem hc =>
          subst v
          -- TODO(exadt-w3): SharedSubtype-CyclicMutableLoan now relates the view through the pinned
          -- relation `pn` (reference 30384077). Missing: `Value.cyclicSnapshot_cml_observed` for a `Pin`.
          have hc := (sorry : ∀ {Γ' : BC.LftCtx} {m' : BC.ExtSubtypeMode} {a b : BC.Value},
            Pin D Δ (.ext Γ') ∅ m' a b → BC.ExtSubtype D Δ.toBC (.ext Γ') ∅ m' a b) hc
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hmem hc
      | mutLoan he | virtualMutLoan he | mutLoanExists he | virtualMutLoanExists he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | lit he ht => cases ht
      | existsSubsume =>
          /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
             `shared-exists(ρ^?)`, `τ` an ADT or constructor type. Needs the statement
             generalised to a view followed by a BC chain (modes decreasing outwards through the
             SharedSubtype-Lower nodes) and the ADT head inversion of that chain (the
             `adt`/`cons` steps of Cons-Adt, Adt-Struct and the `-View` rules, below loans),
             with mode liveness (`ExtModeLive`). -/
          sorry
      | var | mutBorrow | mutBorrowExists | cyclicMutBorrow | cyclicMutBorrowExists
      | deadMutBorrow | deadMutBorrowExists | shrBorrow
      | deadShrBorrow | fakeMutLoan | fakeMutLoanExists | shrLoan | box | botBot | adt | adtView
      | cons | bot | mutLoanRight | shrLoanRight =>
          simp_all only [reduceCtorEq]
      | lower hρ hle hc =>
          -- TODO(exadt-w3): SharedSubtype-Lower case: the inner view of the same `v` and `η` in `shared-exists(ρ)` decreases neither `(sizeOf η, sizeOf v)` nor gives `ShcProv Γ Ω (shared-exists(ρ)) v` (only `ρ' ≤ ρ` is saturated).
          sorry
      | fnPtr he ht => cases ht
    case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlen, hcf⟩ := hcf
      rename_i olds T n τs news
      apply reflect_cons rfl trivial hl.unfoldStep
        (fun i hi => BC.Values.LC_iff.mp hlc.2 _ (List.getElem_mem hi)) hlen hcf
      intro αv τv values flag ηs he hex
      subst v
      have hci := Value.adt_constructor_image_shared hw hex
      exact .transRule hci himage
    case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hn, γs, hlen, hcf⟩ := hcf
      rename_i αs T n τs news
      obtain ⟨αs, rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hlc.1
      simp only [map_toFree?_map_ofOpt] at hlen hcf
      by_cases hex : T_d.ctorExists n = []
      case neg =>
        -- TODO(exadt-w3): snapshot reflection at a constructor with existential lifetimes
        -- (pending main-agent decision on the snapshot typing question): unfolding the
        -- old ADT type at the instantiation `γs` is not a PLAIN shared subtyping
        -- (`constructor_common_refinement_of_subtype` needs `ctorExists n = []`).
        sorry
      have hγ : T_d.fieldTypes n αs τs γs = T_d.fieldTypes n αs τs [] := by
        rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex,
          BC.TypeDecl.fieldTypes_of_ctorExists_nil hex]
      have hlen' : (T_d.fieldTypes n αs τs []).length = news.length := hγ ▸ hlen
      have hcf' : ∀ i (hi : i < news.length) (hi' : i < (T_d.fieldTypes n αs τs []).length),
          BC.ConstructorRefines D (T_d.fieldTypes n αs τs [])[i] news[i] := by
        intro i hi hi'
        have hγi : i < (T_d.fieldTypes n αs τs γs).length := by rw [hγ]; exact hi'
        rw [← List.getElem_of_eq hγ hγi]
        exact hcf i hi hγi
      have holdw := (himage.wellFormedL_iff hD).mp hw.toBC
      have holdcl := (himage.closed_iff hD).mp hvcl
      obtain ⟨hbelow, htarget, hlift⟩ :=
        BC.SharedSubtype.constructor_common_refinement_of_subtype (.refl rfl)
          (Γ := bases.ctx) (c := n) hD hT hn hex hτ₀F
      apply reflect_cons rfl trivial (hlift bases.ctx hl).unfoldStep
        (fun i hi => BC.TypeDecl.fieldTypes_closed_of_wellFormedV hD hT
          (himage.wf_fwd hD hw.toBC_V.toWF).toV i hi) hlen' hcf'
      intro αv τv values flag ηs he hex'
      subst v
      have hci := Value.adt_constructor_image_shared hw hex'
      exact BC.SharedSubtype.constructor_target (BC.SubtypeM.transRule hci himage) hD hT
        (hci.wf_bwd hD hvF)
    case h_9 =>
      obtain ⟨rfl, rfl, rfl, hcf⟩ := hcf
      rename_i old α p c new
      obtain ⟨a₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      have hiw : (BC.Value.resLoan (a₀ >>= fun x => pure (BC.LftVar.free x)) p c none
          old).WellFormedV D Δ.toBC :=
        (himage.wf_fwd hD hw.toBC_V.toWF).toV
      have hnw := hs.wellFormed hD hw
      have hOldDrop :=
        (BC.InitialLoanPath.resLoan (Γ := bases.ctx) (β := none) rfl .empty
          (.refl rfl)).toShared hτ₀F
      have hNewDrop :=
        (BC.InitialLoanPath.resLoan (Γ := bases.ctx) (β := none) rfl .empty
          (.refl rfl)).toShared hηF
      have hi := BC.SubtypeM.transRule himage hOldDrop
      have hv' := SharedSubtypeVT.trans hm.1 hD hw
          hprov.satBelowMode
          hs (BC.SharedSubtype.toExt hm.1 hNewDrop)
      have hnew := Value.cyclicSnapshot_constructor_reflection hD hm hprov hw hv hl.unfoldStep.2.2.2.2 hlc.2.2.2.2
        hb hi hv' hcf
      have hsw := v.cyclicSnapshot_wellFormed true hD hw.to_allowDead hb (fun _ => rfl)
      have hsr := v.cyclicSnapshot_repr true hD hw hb
      have hdecr := hsr.toBC_sharedSubtype hD hw hsw
      have hold : BC.SharedSubtype _ _ _ _ _ := BC.SubtypeM.transRule hdecr himage
      obtain ⟨f, hp, hf, rebuild⟩ := hold.resLoan_future_lens hD (hsw.weak hD).toBCWF hτ₀F hl
      have hcurrent := hcf.project_loan_pathRec hD (BC.Value.WellFormed.resLoan_iff.mp hτ₀F).2.2.2.2.1
        hl.unfoldStep.2.2.2.2 hp (hsw.weak hD).toBCWF hf hnew
      exact rebuild new (hcf.sharedSubtypeRec hD (BC.Value.WellFormed.resLoan_iff.mp hτ₀F).2.2.2.2.1)
        hcurrent
    case h_10 =>
      obtain ⟨rfl, rfl, rfl, hcf⟩ := hcf
      rename_i old α new β f
      obtain ⟨β, rfl⟩ := BC.LftVar.free_of_LC_nil hlc.2.2.1
      obtain ⟨a₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      have hiw : (BC.Value.resBorrow (a₀ >>= fun x => pure (BC.LftVar.free x)) old
          (some (.free β)) f).WellFormedV D Δ.toBC :=
        (himage.wf_fwd hD hw.toBC_V.toWF).toV
      have hcfWhole := hcf.resBorrow_current (α := (a₀ >>= fun x => pure (BC.LftVar.free x)))
        (β := .free β) (f := f)
      have hnewLive := (hcfWhole.initial_supportRec hD hiw).1 bases.ctx hl
      have hαSize : 0 < sizeOf (BC.LftVar.ofOpt a₀) := by
        cases a₀ with
        | none => simp [BC.LftVar.ofOpt]
        | some a => simp only [BC.LftVar.ofOpt, Option.map_some, Option.some.sizeOf_spec]; omega
      by_cases hmutable : BC.SharedSubtype D Δ.toBC bases.ctx v.toBC (.mutBorrow (some β) f old)
      · have hshc : Value.SatBelowMode bases.ctx ∅ m v := hprov.satBelowMode
        have hold := SharedSubtypeVT.trans hm.1 hD hw hshc (hw.shared_toBC hm.1 hD hshc)
          (BC.SharedSubtype.toExt hm.1 hmutable)
        have hlold : (BC.Value.mutBorrow (some β) f old).AllValidLifetimes bases.ctx :=
          (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩)
        have hview := SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hm hw hv hold hlold hnewLive hs
        have hctor : BC.ConstructorRefines D (.mutBorrow (some β) f old) (.mutBorrow (some β) f new) := by
          rw [BC.ConstructorRefines]
          exact ⟨rfl, rfl, hcf⟩
        have hresult := Value.cyclicSnapshot_constructor_reflection hD hm hprov hw hv hlold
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
                exact himage.resBorrow_nonloan_to_mutBorrow (BC.LftLiveOptV_free.mp
                    hl.unfoldStep.2.1)
                  (by intros; simp [Value.toBC]) (by intros; simp [Value.toBC])
                  (by intros; simp [Value.toBC]) (by intros; simp [Value.toBC])
        | resBorrow res_b ℓ c₀ a p ts b₀ b future₀ future =>
            have hnew := hs.pendingBorrow_initial_currentSim hw hv (BC.LftLiveOptV_free.mp
                hnewLive.unfoldStep.2.1) hm
            cases res_b with
            | false => exact ((hw.2.2.2.1 rfl).not_live hv.2.1).elim
            | true =>
                simp only [Value.toBC] at himage
                obtain ⟨hα, hβ, hf, hp⟩ := himage.resBorrow_components (α := some _)
                  (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)
                simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte]
                exact .resBorrow rfl rfl hα hβ
                  (latestFuture_replicate_shared _
                    ((hb.rb (.base rfl rfl)).1.shared hD hw.2.2.2.2.2.2.2.1 bases.ctx)
                        hnew).of_empty_alpha hf
        | cyclicResBorrow ℓ Α_c b₀ b future₀ future p ts =>
            have hnew : BC.SharedSubtype D Δ.toBC bases.ctx p new :=
              hs.cyclicBorrow_resBorrow_currentSim hw
            simp only [Value.toBC] at himage
            obtain ⟨hβ, hf, hp⟩ := himage.mutBorrow_resBorrow_components (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)
            simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte]
            exact .transRule (.mutBorrow rfl rfl hβ hf
              (latestFuture_replicate_shared _
                ((hb.crb (.base rfl rfl)).1.shared hD hw.2.2.2.2.2.2.1 bases.ctx)
                    hnew).of_empty_alpha)
              (.transRule (.resBorrowRight (α := none) (β := some β) rfl rfl)
                (.resBorrow (α := none) (α' := a₀) (β := some β) (β' := some β) rfl rfl
                  (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
        | cyclicMutLoan vis ℓ Α_c a future ts =>
            obtain ⟨hbaseW, hbase⟩ := hb [] vis ℓ Α_c a future ts (.base rfl rfl)
            have hnew : BC.SharedSubtype D Δ.toBC bases.ctx future
                (.resBorrow (a₀ >>= fun x => pure (BC.LftVar.free x)) new (some (.free β)) f) := by
              -- TODO(exadt-w3): snapshot reflection (pending main-agent decision on the
              -- snapshot typing question): the cyclic-loan base view now yields the extended
              -- view of the loan's future in `ext(Γ)` (mode `m`), while the snapshot image is
              -- compared by PLAIN shared subtyping.
              exact sorry
            have hresult := latestFuture_replicate_shared ts.length
              ((hb.cmlView (.base rfl rfl)).1.shared hD hbaseW bases.ctx)
              (BC.SubtypeM.transRule (hbase.toSharedRec) hnew)
            cases vis with
            | false =>
                simpa only [Value.cyclicSnapshot, Value.toBC] using hresult
            | true =>
                simp only [Value.toBC] at himage
                have hd := himage.mutLoan_to_resBorrow_dead (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)
                simp only [Value.cyclicSnapshot, Value.toBC]
                exact .mutLoanDeadLeft rfl rfl (by decide) hd hresult
        | activatedResBorrow a p b future child =>
            have himg := himage
            simp only [Value.toBC] at himg
            obtain ⟨hα, hβ, hf, hp⟩ := himg.resBorrow_components (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)
            have hbLive : BC.LftLiveNonempty bases.ctx b := by
              cases b with
              | none => exact ((BC.LftDead.empty.leDead hβ).not_live (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)).elim
              | some b => exact hv.2.1
            have hchild := hs.activatedBorrow_reserved_current hD hm hw hv hbLive hnewLive
            have hi : BC.SharedSubtype D Δ.toBC bases.ctx child.toBC
                (.mutBorrow (some β) f old) :=
              .transRule (by
                -- TODO(exadt-w3): the typing of the child is extended (option (A′)); the
                -- snapshot reflection still consumes plain shared views: migrate
                -- `cyclicSnapshot_constructor_reflection` to extended views in a mode.
                exact sorry) (.mutBorrow rfl rfl hβ hf hp.of_empty_alpha)
            have hctor : BC.ConstructorRefines D (.mutBorrow (some β) f old) (.mutBorrow (some β) f new) := by
              rw [BC.ConstructorRefines]
              exact ⟨rfl, rfl, hcf⟩
            have hresult := Value.cyclicSnapshot_constructor_reflection
              (v := child) (τ₀ := .mutBorrow (some β) f old) (η := .mutBorrow (some β) f new)
              hD hm (hprov.ofRead1 (.activatedResBorrow rfl rfl (.base rfl rfl)) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv)) hw.2.1 hv.2.2.1
              (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩) ⟨hlc.2.2.1, hlc.2.2.2, hlc.2.1⟩
              (hb.subread (.activatedResBorrow rfl rfl (.base rfl rfl))) hi hchild hctor
            exact Value.cyclicSnapshot_arb_reserved hb.erase himage hresult
              (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1) hD
              ((Value.cyclicSnapshot_wellFormed _ true hD hw.2.1.to_allowDead
              (hb.subread (.activatedResBorrow rfl rfl (.base rfl rfl)))
              (fun _ => rfl)).weak hD).toBCWF
        | activatedResLoan a p c b future child ηs =>
            have himg := himage
            simp only [Value.toBC] at himg
            have hd := himg.resLoan_to_resBorrow_dead (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)
            cases b with
            | some b => exact (hd.not_live hv.2.1).elim
            | none =>
                have hh := hw.2.1
                rw [BC.Value.WellFormed.resLoan_iff] at hh
                have hi : BC.SharedSubtype D Δ.toBC bases.ctx child.toBC
                    (.resBorrow (a₀ >>= fun x => pure (BC.LftVar.free x)) old (some β) f) :=
                  .transRule (by
                    -- TODO(exadt-w3): the typing of the child is extended (option (A′)); the
                    -- snapshot reflection still consumes plain shared views: migrate
                    -- `cyclicSnapshot_constructor_reflection` to extended views in a mode.
                    exact sorry)
                    (.transRule (.resLoanDeadRight rfl rfl (by decide) hw.1 hh.1
                      (hh.1.symm.trans hh.2.1)) himg)
                have hchild := hs.activatedResLoan_constructor hnewLive trivial (hs.wellFormedWF hD hw)
                have hresult := Value.cyclicSnapshot_constructor_reflection hD hm (hprov.ofRead1 (.activatedResLoan rfl rfl (.base rfl rfl)) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv)) hw.2.2.1 hv.2.2.1
                  hl hlc (hb.subread (.activatedResLoan rfl rfl (.base rfl rfl))) hi hchild hcfWhole
                have hw' := Value.cyclicSnapshot_wellFormed
                  (.activatedResLoan a p c none future child ηs) true hD hw.to_allowDead hb
                  (fun _ => rfl)
                rw [Value.cyclicSnapshot] at hw'
                have hh' := hw'.2.1
                simp only [Bool.true_and, Option.isNone, ↓reduceIte] at hh'
                rw [BC.Value.WellFormed.resLoan_iff] at hh'
                simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isNone, ↓reduceIte]
                exact .transRule (.sharedResLoanActivate rfl rfl rfl hw.1 hh'.1 (hh'.1.symm.trans
                    hh'.2.1))
                  (.mutLoanDeadLeft rfl rfl (by decide) .empty
                    (.transRule ((hb.erase _ _ _).shared hD (hw'.2.2.1.weak hD).toBCWF _)
                      hresult))
        | ghost child ηs =>
            exact reflect_ghost rfl
              (hs.conditional_constructor_child (.inr ⟨_, rfl⟩) hnewLive trivial)
        | fakeMutLoan a child =>
            have himg := himage
            simp only [Value.toBC] at himg
            have hd := himg.mutLoan_to_resBorrow_dead (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)
            have hi : BC.SharedSubtype D Δ.toBC bases.ctx child.toBC
                (.resBorrow (a₀ >>= fun x => pure (BC.LftVar.free x)) old (some β) f) :=
              .transRule (.sharedMutLoanRight rfl rfl rfl (.refl rfl)) himg
            have hchild := hs.constructor_child hm rfl hw hv hnewLive trivial
            have hresult := Value.cyclicSnapshot_constructor_reflection (v := child) hD hm (hprov.ofRead1 (.fakeMutLoan rfl rfl (.base rfl rfl)) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv)) hw hv.2
              hl hlc (hb.subread (.fakeMutLoan rfl rfl (.base rfl rfl))) hi hchild hcfWhole
            simp only [Value.cyclicSnapshot, Value.toBC]
            exact .mutLoanDeadLeft rfl rfl (by decide) hd hresult
        | shrLoan vis ℓ a child =>
            have hchild := hs.constructor_child hm rfl hw hv hnewLive trivial
            have hi : BC.SharedSubtype D Δ.toBC bases.ctx child.toBC
                (.resBorrow (a₀ >>= fun x => pure (BC.LftVar.free x)) old (some β) f) := by
              cases vis with
              | false => simpa only [Value.toBC] using himage
              | true =>
                  exact .transRule (.shrLoanRight rfl rfl (.refl rfl)) (by simpa only [Value.toBC] using himage)
            have hresult := Value.cyclicSnapshot_constructor_reflection hD hm (hprov.ofRead1 (.shrLoan rfl rfl (.base rfl rfl)) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv)) hw.2 hv.2 hl hlc
              (hb.subread (.shrLoan rfl rfl (.base rfl rfl))) hi hchild hcfWhole
            cases vis with
            | false => simpa only [Value.cyclicSnapshot, Value.toBC] using hresult
            | true =>
                simp only [Value.cyclicSnapshot, Value.toBC]
                exact .sharedShrLoanLeft rfl rfl rfl hresult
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
            have hshape := himage.toShape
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
            refine himage.resBorrow_nonloan_to_mutBorrow (BC.LftLiveOptV_free.mp hl.unfoldStep.2.1)
                ?_ ?_ ?_ ?_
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
            have hshape := himage.toShape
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
