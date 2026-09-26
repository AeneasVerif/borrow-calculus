module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.RuntimePreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ObservationImage
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.AccessPullback

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The constructor image of an actual ADT is below its old image. This is a
    type bound only, not permission to expose it by an operational step. -/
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
          simp only [Value.toBC]
          refine .consAdt rfl rfl hT (hαs _ rfl) rfl
            (fun j hj => .refl rfl) hc rfl (by simpa using hlen) ?_
          intro i hi
          have hiv : i < values.length := by simpa using hi
          simpa only [List.getElem_map] using
            BC.Subtype.toShared hD (htyped rfl i hiv (by omega))
              (Values.WellFormed.get hvalues i hiv).toBC

private theorem latestFuture_replicate (τ : BC.Value) (n : Nat) :
    latestFuture τ (List.replicate n τ) = τ := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- A dead-current CML's snapshot image recovers any supported future view.
    The base bound and the OLD ordinary chain are used explicitly. -/
theorem Value.cyclicSnapshot_cml_shared
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : LoanId → BC.Value}
    {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {τ_f τ_view η : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicMutLoan vis ℓ α τ_f τs).WellFormed D Δ Γ Α allow)
    (hb : (Value.cyclicMutLoan vis ℓ α τ_f τs).SnapshotBounds D Δ Γ bases)
    (hd : BC.LftDead Γ α) (hm : τ_view ∈ τ_f :: τs)
    (hs : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) η) :
    BC.SharedSubtype D Δ.toBC Γ
      ((Value.cyclicMutLoan vis ℓ α τ_f τs).cyclicSnapshot bases true).toBC η := by
  obtain ⟨hbw, hbase⟩ := hb [] vis ℓ α τ_f τs (.base rfl rfl)
  have hmember := hw.2.1.mem_subtype hm
  have hbase' : BC.Subtype D Δ.toBC Γ Α (bases ℓ) τ_f :=
    hbase.mono_alpha (Finset.empty_subset Α)
  have hview := (hbase'.trans hmember).toShared hD hbw
  have hloan : BC.SharedSubtype D Δ.toBC Γ (bases ℓ) (.mutLoan β τ_view) :=
    .mutLoanRight rfl rfl (hview.mono (BC.Ctx.Le.kill_self Γ β))
  have hresult := BC.SharedSubtype.trans hD hbw hloan hs
  cases vis with
  | false =>
      simpa only [Value.cyclicSnapshot, Value.toBC, latestFuture_replicate] using hresult
  | true =>
      simp only [Value.cyclicSnapshot, Value.toBC, latestFuture_replicate]
      exact .mutLoanDeadLeft rfl rfl hd hresult

private theorem Value.cyclicSnapshot_cml_observed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : LoanId → BC.Value}
    {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {τ_f τ_view τ₀ η : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicMutLoan vis ℓ α τ_f τs).WellFormed D Δ Γ Α allow)
    (hb : (Value.cyclicMutLoan vis ℓ α τ_f τs).SnapshotBounds D Δ Γ bases)
    (ho : τ₀.ObservationHead) (hl : τ₀.AllValidLifetimes Γ)
    (himage : BC.SharedSubtype D Δ.toBC Γ
      (Value.cyclicMutLoan vis ℓ α τ_f τs).toBC τ₀)
    (hm : τ_view ∈ τ_f :: τs)
    (hs : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) η) :
    BC.SharedSubtype D Δ.toBC Γ
      ((Value.cyclicMutLoan vis ℓ α τ_f τs).cyclicSnapshot bases true).toBC η := by
  have hd : BC.LftDead Γ α := by
    cases vis with
    | false => exact hw.1 rfl
    | true =>
        simp only [Value.toBC] at himage
        exact (himage.observation_source ho hl).1
  exact Value.cyclicSnapshot_cml_shared hD hw hb hd hm hs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The unresolved fixed-metadata reserved fragment of constructor reflection. -/
private theorem Value.reserved_snapshot_reflection
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {bases : LoanId → BC.Value} {v : Value} {old new : BC.Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α allow)
    (hv : v.AllValidLifetimes Γ) (hl : old.AllValidLifetimes Γ)
    (hb : v.SnapshotBounds D Δ Γ bases)
    (hi : BC.SharedSubtype D Δ.toBC Γ v.toBC old)
    (hs : SharedSubtypeVT D Δ Γ v new) (hc : BC.ConstructorRefines D old new)
    (hreserved :
      (∃ α p c β f child, v = .activatedResLoan α p c β f child) ∨
      (∃ α p β f child, v = .activatedResBorrow α p β f child) ∨
      (∃ ℓ β₀ β f p ts, v = .cyclicResBorrow ℓ β₀ β f p ts)) :
    BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true).toBC new := by
  /- TODO(reserved-snapshot-image-reflection): the independent
     activated_reserved_single_snapshot_reflection_blocker supplies declaration
     WF, value WF/live, actual snapshot bounds, old BC-image bound, supported
     constructor view and ConstructorRefines, while refuting this conclusion.
     Fixed reserved metadata cannot reflect all transparent payload views.
     An actual materializing refinement must replace this snapshot-only
     interface; no broader checked cyclic rule is assumed. -/
  sorry

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Reflect a supported constructor-only refinement into the retained snapshot
    image. The OLD image bound controls current lifetimes and own header
    arguments; shared support alone would not suffice. -/
theorem Value.cyclicSnapshot_constructor_reflection
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : LoanId → BC.Value}
    {v : Value} {τ₀ η : BC.Value}
    (hD : D.WellFormed)
    (hw : v.WellFormed D Δ Γ Α allow) (hv : v.AllValidLifetimes Γ)
    (hl : τ₀.AllValidLifetimes Γ) (hb : v.SnapshotBounds D Δ Γ bases)
    (himage : BC.SharedSubtype D Δ.toBC Γ v.toBC τ₀)
    (hs : SharedSubtypeVT D Δ Γ v η) (hcf : BC.ConstructorRefines D τ₀ η) :
    BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true).toBC η := by
  classical
  by_cases heq : η = τ₀
  · subst η
    have hsw := v.cyclicSnapshot_wellFormed true hD hw hb
    have hsr := v.cyclicSnapshot_repr true hD hw hb
    have hsub := hsr.toBC_subtype (Value.cyclicSnapshot_ordinaryBases true hb) hw hsw
    exact BC.SharedSubtype.trans hD hsw.toBC (hsub.toShared hD hsw.toBC) himage
  · have transparent {e : PathElem} {child : Value}
        (ho : τ₀.ObservationHead) (hr : v.preparationChild = some (e, child))
        (hc : SharedSubtypeVT D Δ Γ child η) :
        BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true).toBC η := by
      have hread := Value.preparationChild_read hr
      have hsize := Value.preparationChild_size hr
      have hcw := hw.read_at hread
      obtain ⟨hci, hparent⟩ :=
        Value.preparationChild_image hD hw hv ho hl hr himage
      exact hparent η
        (Value.cyclicSnapshot_constructor_reflection hD hcw (hv.read hread) hl
          (hb.subread hread) hci hc hcf)
    have reflect_cons {T : String} {n : Nat}
        {τs olds news : List BC.Value}
        (hη : η = .cons T n τs news)
        (ho : τ₀.ObservationHead)
        (hlold : BC.Values.AllValidLifetimes Γ olds)
        (hlen : olds.length = news.length)
        (hfields : ∀ i (hi : i < news.length) (hi' : i < olds.length),
          BC.ConstructorRefines D olds[i] news[i])
        (hbound : ∀ {αv : Option (List (Option Lifetime))} {τv : List BC.Value}
          {values : List Value} {cons : Bool},
          v = .adt T n cons αv τv values →
          BC.SharedSubtype D Δ.toBC Γ (.cons T n τv (values.map Value.toBC))
            (.cons T n τs olds)) :
        BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true).toBC η := by
      subst η
      cases hs with
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact Value.reserved_snapshot_reflection hD hw hv hl hb himage
            (.activatedResLoanSkip he hc) hcf (.inl ⟨_, _, _, _, _, _, he⟩)
      | activatedResBorrowSkip he hc =>
          exact Value.reserved_snapshot_reflection hD hw hv hl hb himage
            (.activatedResBorrowSkip he hc) hcf (.inr (.inl ⟨_, _, _, _, _, he⟩))
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | cons he ht hlenτ hh hlenV hcomponents =>
          subst v
          cases ht
          rename_i flag αv τv values
          have hci := Value.adt_constructor_image_shared hD hw
          have hciw := (hci.wellFormed_iff hD).mpr hw.toBC
          have hold := hbound rfl
          have holdlive : (BC.Value.cons T n τs olds).AllValidLifetimes Γ := hlold
          obtain ⟨hname, hindex, hlenArgs, hhead, hlenOld, holdfields⟩ :=
            hold.structural_components hD hciw holdlive
          simp only [Value.cyclicSnapshot, Bool.or_true, Value.toBC]
          refine .cons rfl rfl hlenArgs hhead (by simp [Values.cyclicSnapshot_length, hlenV]) ?_
          intro i hi
          have hiValue : i < values.length := by simpa only
            [List.length_map, Values.cyclicSnapshot_length] using hi
          have hiNew : i < news.length := by omega
          have hiOld : i < olds.length := by omega
          have hread : Read (.adt T n flag αv τv values) [.field i] values[i] :=
            .fieldAdt rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl)
          have himg : BC.SharedSubtype D Δ.toBC Γ values[i].toBC olds[i] := by
            have hfield := holdfields i (by simpa using hiValue)
            rw [List.getElem_map] at hfield
            exact hfield
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiNew)
          have hresult := Value.cyclicSnapshot_constructor_reflection hD
            (hw.read_at hread) (hv.read hread)
            (BC.Values.AllValidLifetimes.getElem hlold i hiOld)
            (hb.subread hread) himg (hcomponents i hiValue) (hfields i hiNew hiOld)
          rw [← Values.cyclicSnapshot_get bases true values i hiValue] at hresult
          simpa only [List.getElem_map] using hresult
      | deadMutBorrowSkip he hc | deadShrBorrowSkip he hc | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | lit he ht => simp only [BC.Literal.Val.toType, reduceCtorEq] at ht
      | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
      | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | bot
      | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
          simp_all only [reduceCtorEq]
    unfold BC.ConstructorRefines at hcf
    split at hcf
    case h_1 =>
      rename_i old new
      have ho : (BC.Value.box old).ObservationHead := trivial
      have hcfWhole : BC.ConstructorRefines D (.box old) (.box new) := by
        simpa only [BC.ConstructorRefines] using hcf
      cases hs with
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact Value.reserved_snapshot_reflection hD hw hv hl hb himage
            (.activatedResLoanSkip he hc) hcfWhole (.inl ⟨_, _, _, _, _, _, he⟩)
      | activatedResBorrowSkip he hc =>
          exact Value.reserved_snapshot_reflection hD hw hv hl hb himage
            (.activatedResBorrowSkip he hc) hcfWhole (.inr (.inl ⟨_, _, _, _, _, he⟩))
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | box he ht hc =>
          subst v
          cases ht
          rename_i child
          have hread : Read (.box child) [.deref] child :=
            .derefBox rfl rfl (.base rfl rfl)
          simp only [Value.toBC] at himage
          have hbcwf := hw.toBC
          simp only [Value.toBC] at hbcwf
          have hchild := himage.structural_components hD hbcwf hl
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .box rfl rfl
            (Value.cyclicSnapshot_constructor_reflection (v := child) (τ₀ := old) (η := new)
              hD hw hv hl
              (hb.subread hread) hchild hc hcf)
      | deadMutBorrowSkip he hc | deadShrBorrowSkip he hc | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | lit he ht => simp only [BC.Literal.Val.toType, reduceCtorEq] at ht
      | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
      | deadShrBorrow | fakeMutLoan | shrLoan | botBot | adt | cons | bot
      | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
          simp_all only [reduceCtorEq]
    case h_2 =>
      obtain ⟨rfl, rfl, hcf⟩ := hcf
      rename_i old α promise new
      have ho : (BC.Value.mutBorrow (some α) promise old).ObservationHead := trivial
      have hcfWhole : BC.ConstructorRefines D (.mutBorrow (some α) promise old)
          (.mutBorrow (some α) promise new) := by
        simp only [BC.ConstructorRefines]
        exact ⟨trivial, trivial, hcf⟩
      cases hs with
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact Value.reserved_snapshot_reflection hD hw hv hl hb himage
            (.activatedResLoanSkip he hc) hcfWhole (.inl ⟨_, _, _, _, _, _, he⟩)
      | activatedResBorrowSkip he hc =>
          exact Value.reserved_snapshot_reflection hD hw hv hl hb himage
            (.activatedResBorrowSkip he hc) hcfWhole (.inr (.inl ⟨_, _, _, _, _, he⟩))
      | cyclicResBorrow he ht hge hm hf hc =>
          apply Value.reserved_snapshot_reflection hD hw hv hl hb himage
            (.cyclicResBorrow he ht hge hm hf hc) hcfWhole
          exact .inr (.inr ⟨_, _, _, _, _, _, he⟩)
      | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | mutBorrow he ht hge hp hc =>
          subst v
          cases ht
          rename_i ℓ α₀ current promiseValue child
          have hread : Read (.mutBorrow ℓ α₀ current promiseValue child) [.deref] child :=
            .derefMutBorrow rfl rfl (.base rfl rfl)
          simp only [Value.toBC] at himage
          have hbcwf := hw.toBC
          simp only [Value.toBC] at hbcwf
          obtain ⟨hcurrent, hpromise, hchild⟩ := himage.structural_components hD hbcwf hl
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .mutBorrow rfl rfl hcurrent hpromise
            (Value.cyclicSnapshot_constructor_reflection hD hw.2.2.1 hv.2.2.2
              hl.2.2 (hb.subread hread) hchild hc hcf)
      | deadMutBorrowSkip he hc | deadShrBorrowSkip he hc | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc
      | cyclicMutBorrow he ht hge hp hc | deadMutBorrow he ht hge hp hc =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | mutBorrowDeadRight ht hd hc =>
          cases ht
          exact (hd.not_live hl.1).elim
      | lit he ht => simp only [BC.Literal.Val.toType, reduceCtorEq] at ht
      | var | tuple | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan | box
      | botBot | adt | cons | bot | mutLoanRight | shrLoanRight | shrBorrowDeadRight =>
          simp_all only [reduceCtorEq]
    case h_3 =>
      obtain ⟨rfl, hcf⟩ := hcf
      rename_i old α new
      have ho : (BC.Value.shrBorrow (some α) old).ObservationHead := trivial
      have hcfWhole : BC.ConstructorRefines D (.shrBorrow (some α) old) (.shrBorrow (some α) new) := by
        simp only [BC.ConstructorRefines]
        exact ⟨trivial, hcf⟩
      cases hs with
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact Value.reserved_snapshot_reflection hD hw hv hl hb himage
            (.activatedResLoanSkip he hc) hcfWhole (.inl ⟨_, _, _, _, _, _, he⟩)
      | activatedResBorrowSkip he hc =>
          exact Value.reserved_snapshot_reflection hD hw hv hl hb himage
            (.activatedResBorrowSkip he hc) hcfWhole (.inr (.inl ⟨_, _, _, _, _, he⟩))
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | shrBorrow he ht hge hc =>
          subst v
          cases ht
          simp only [Value.toBC] at himage
          have hbcwf := hw.toBC
          simp only [Value.toBC] at hbcwf
          obtain ⟨hcurrent, hchild⟩ := himage.structural_components hD hbcwf hl
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .shrBorrow rfl rfl hcurrent hc
      | deadMutBorrowSkip he hc | deadShrBorrowSkip he hc | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc | deadShrBorrow he ht hge hc =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | shrBorrowDeadRight ht hd hc =>
          cases ht
          exact (hd.not_live hl.1).elim
      | lit he ht => simp only [BC.Literal.Val.toType, reduceCtorEq] at ht
      | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | fakeMutLoan | shrLoan
      | box | botBot | adt | cons | bot | mutLoanRight | shrLoanRight | mutBorrowDeadRight =>
          simp_all only [reduceCtorEq]
    case h_4 =>
      rename_i old new
      have hi := BC.SharedSubtype.trans hD hw.toBC himage
        (BC.SharedSubtype.mutLoanDeadLeft rfl rfl (.empty) (.refl rfl))
      have hv' := SharedSubtypeVT.trans hD hw hs
        (BC.SharedSubtype.mutLoanDeadLeft rfl rfl (.empty) (.refl rfl))
      have hr := Value.cyclicSnapshot_constructor_reflection hD hw hv hl.2 hb hi hv' hcf
      exact .mutLoanRight rfl rfl (hr.mono (BC.Ctx.Le.kill_self Γ none))
    case h_5 =>
      obtain ⟨rfl, hcf⟩ := hcf
      rename_i old α new
      have hi := BC.SharedSubtype.trans hD hw.toBC himage
        (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
      have hv' := SharedSubtypeVT.trans hD hw hs
        (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
      have hr := Value.cyclicSnapshot_constructor_reflection hD hw hv hl.2 hb hi hv' hcf
      exact .shrLoanRight rfl rfl hr
    case h_6 =>
      obtain ⟨hlen, hcf⟩ := hcf
      rename_i olds news
      have ho : (BC.Value.tuple olds).ObservationHead := trivial
      have hcfWhole : BC.ConstructorRefines D (.tuple olds) (.tuple news) := by
        simp only [BC.ConstructorRefines]
        exact ⟨hlen, hcf⟩
      cases hs with
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact Value.reserved_snapshot_reflection hD hw hv hl hb himage
            (.activatedResLoanSkip he hc) hcfWhole (.inl ⟨_, _, _, _, _, _, he⟩)
      | activatedResBorrowSkip he hc =>
          exact Value.reserved_snapshot_reflection hD hw hv hl hb himage
            (.activatedResBorrowSkip he hc) hcfWhole (.inr (.inl ⟨_, _, _, _, _, he⟩))
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | tuple he ht hlenV hcomponents =>
          subst v
          cases ht
          rename_i values
          simp only [Value.toBC] at himage
          have hbcwf := hw.toBC
          simp only [Value.toBC] at hbcwf
          obtain ⟨hlenOld, holdfields⟩ := himage.structural_components hD hbcwf hl
          simp only [Value.cyclicSnapshot, Value.toBC]
          refine .tuple rfl rfl (by simp [Values.cyclicSnapshot_length, hlenV]) ?_
          intro i hi
          have hiValue : i < values.length := by simpa only
            [List.length_map, Values.cyclicSnapshot_length] using hi
          have hiNew : i < news.length := by omega
          have hiOld : i < olds.length := by omega
          have hread : Read (.tuple values) [.field i] values[i] :=
            .fieldTuple rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl)
          have himg : BC.SharedSubtype D Δ.toBC Γ values[i].toBC olds[i] := by
            have hfield := holdfields i (by simpa using hiValue)
            rw [List.getElem_map] at hfield
            exact hfield
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiNew)
          have hresult := Value.cyclicSnapshot_constructor_reflection hD
            (hw.read_at hread) (hv.read hread)
            (BC.Values.AllValidLifetimes.getElem hl i hiOld)
            (hb.subread hread) himg (hcomponents i hiValue) (hcf i hiNew hiOld)
          rw [← Values.cyclicSnapshot_get bases true values i hiValue] at hresult
          simpa only [List.getElem_map] using hresult
      | deadMutBorrowSkip he hc | deadShrBorrowSkip he hc | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | lit he ht => simp only [BC.Literal.Val.toType, reduceCtorEq] at ht
      | var | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
      | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | cons | bot
      | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
          simp_all only [reduceCtorEq]
    case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlen, hcf⟩ := hcf
      rename_i olds T n τs news
      apply reflect_cons rfl trivial hl hlen hcf
      intro αv τv values flag he
      subst v
      have hci := Value.adt_constructor_image_shared hD hw
      have hciw := (hci.wellFormed_iff hD).mpr hw.toBC
      exact BC.SharedSubtype.trans hD hciw hci himage
    case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hn, hlen, hcf⟩ := hcf
      rename_i αs T n τs news
      have holdw := (himage.wellFormed_iff hD).mp hw.toBC
      obtain ⟨hbelow, htarget, hlift⟩ :=
        (BC.SharedSubtype.refl rfl).constructor_common_refinement_of_subtype
          (Γ := Γ) (c := n) hD hT hn holdw
      apply reflect_cons rfl trivial (hlift Γ hl) hlen hcf
      intro αv τv values flag he
      subst v
      have hci := Value.adt_constructor_image_shared hD hw
      have hciw := (hci.wellFormed_iff hD).mpr hw.toBC
      exact (BC.SharedSubtype.trans hD hciw hci himage).constructor_target hD hT hciw
    case h_9 => exact (heq hcf).elim
termination_by (sizeOf η, sizeOf v)
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

end BorrowCheck.LLBCA

end
