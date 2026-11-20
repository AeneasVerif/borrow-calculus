module

public import BorrowCheck.LLBCA.Proofs.Typing.RealizedCases266E

/-!
# The realized transport core, case group F: structure fold / unfold comparisons (round m266A)

`reports/bc3-wA-m266.md`. Twins of the cases `consAdt`, `adtStructAdt`, `adtStruct` of the step part
of `key` in `transportSubtypeBackwardCoreHKeptF`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck
open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- Case `consAdt` (twin of `:4824`). -/
theorem KeyStepR_m265A.consAdtCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    {T : String} {T_d0 : BC.TypeDecl} {m : Nat}
    {βs' : List (Option Lifetime)} {τs' τs'' μs τf : List BC.Ty}
    (harity : τs''.length = T_d0.typeVars.length)
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .cons T m τs' μs) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.adt T (βs'.map BC.LftVar.ofOpt) τs''))
    (hdB : D.HasTypeDecl T T_d0)
    (hlenβ' : βs'.length = T_d0.lifetimes.length)
    (hlenτ : τs'.length = τs''.length)
    (hargs : ∀ j (hj : j < τs'.length), BC.Compat D τs'[j] τs''[j])
    (hwfArgs : ∀ j (hj : j < τs''.length), BC.Ty.WellFormed D Δ.toBC τs''[j])
    (hnidx : m < T_d0.constructors.length)
    (hex : T_d0.ctorExists m = [])
    (hfieldTypes : T_d0.fieldTypes m βs' τs'' = τf)
    (hlenυ : μs.length = τf.length)
    (hfields : ∀ k (hk : k < μs.length), BC.SubtypeTF D Δ.toBC Γ Α μs[k] τf[k])
    (hsize : v.workR_m265A + twR_m265A (.adt T (βs'.map BC.LftVar.ofOpt) τs'') < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.adt T (βs'.map BC.LftVar.ofOpt) τs'') := by
  have hsubTF : BC.SubtypeTF D Δ.toBC Γ Α (.cons T m τs' μs)
      (.adt T (βs'.map BC.LftVar.ofOpt) τs'') :=
    .consAdt harity rfl rfl hdB hlenβ' hlenτ hargs hwfArgs hnidx hex hfieldTypes hlenυ hfields
  have hwfτ'C : BC.Ty.WellFormed D Δ.toBC (.adt T (βs'.map BC.LftVar.ofOpt) τs'') :=
    hsubTF.toSubtype.wf_fwd hD (hto ▸ (hwf.weak hD).toBCWF)
  subst hfieldTypes
  apply ih.cases_m266A hD hΛ hto hwf hHL hAD hvalid hallτ' hsubTF hsize hk hR id
  case fnPtr =>
    intro _ _ _ _ hv he
    subst hv
    exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
  case litVisible | ifThenElseTrue | ifThenElseFalse =>
    intros
    rename_i he
    cases he
  case resBorrowMutable =>
    intros
    subst_vars
    simp only [reduceCtorEq] at *
  case cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow =>
    intros
    rename_i hv htype
    simp at htype
  case cons =>
    intros
    rename_i _ _ αs τs vs ηs ζ φ _ hv hlenv htos hτ
    injection hτ with hT hn hτs hμ
    subst hT; subst hn; subst hτs; subst hμ
    subst hv
    have hRvs := Value.ActRealized0_m257I.adt_mem_m266A hR
    obtain ⟨T_d, hd, hshape, hlenβ, hlenτs, hnnlt, hcons, -, -, -, -, hwfvs₁, -⟩ := hwf
    have hnone := hshape.mp rfl
    subst αs
    obtain ⟨rfl, rfl, rfl⟩ := hcons rfl
    obtain rfl := hd.unique hdB
    have hlenβ'' : βs'.length = T_d.lifetimes.length := hlenβ'
    have e : T_d.fieldTypesExists m βs' τs'' [] = T_d.fieldTypes m βs' τs'' :=
      BC.TypeDecl.fieldTypesExists_replicate_none T_d m βs' τs'' 0
    have hhasType : ∀ k (hk : k < vs.length)
        (hk' : k < (T_d.fieldTypesExists m βs' τs'' ([].map some)).length),
        HasType D Δ ((Γ.killOpt none)) Α vs[k]
          (T_d.fieldTypesExists m βs' τs'' ([].map some))[k] :=
      fun k hk hk' => by
        simp only [List.map_nil, e] at hk' ⊢
        simpa only [HasType, htos k hk, BC.LftCtx.killOpt] using (hfields k (by omega)).toSubtype
    obtain ⟨⟨Td', hd', -, -⟩, -, -⟩ := BC.Ty.WellFormed.adt_iff.mp hwfτ'C
    obtain rfl := hd.unique hd'
    refine ⟨.adt T m false (some (βs', .adt T (βs'.map BC.LftVar.ofOpt) τs'')) τs''
        vs [] none false,
      .adt rfl rfl (by simp) (by simp) hlenτ hargs (by simp)
        (fun h => (h rfl).elim) (by simp) (by simp)
        (fun _ => ⟨T_d, hd, hex⟩)
        rfl (fun k _ => .refl rfl)
        (fun _ => by
          exact ⟨T_d, βs', _, rfl, fun _ => rfl, hd, hlenβ'', hnnlt, by simp [hex],
            fun τf hτf k hk hk' => by
              subst hτf
              simpa only [BC.TypeDecl.fieldTypesExists, BC.Constructor.types,
                List.getElem_map, HasType] using
                hhasType k (by simpa using hk) (by
                  simpa only [BC.TypeDecl.length_fieldTypesExists,
                    BC.Constructor.types, List.length_map] using hk')⟩),
      (by simp only [Value.toBC, coeLfts_eq_map_m266A]), ?_, ?_, ?_,
      fun _ _ => Nat.le_refl _, Nat.le_refl _,
        ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_adt_plain (.inl rfl) (.inr rfl)⟩,
        .adt_m266A hRvs⟩
    · refine ⟨T_d, hd, by simp,
        (by
          intro xs θ hx
          simp only [Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          have hlenτ'' : τs''.length = T_d.typeVars.length := by omega
          exact ⟨hlenβ'', ⟨βs', τs'', rfl, hlenβ'', hlenτ''⟩,
            adtHeader_wellFormed hd hlenβ'' hlenτ''
              (BC.Ty.WellFormed.adt_iff.mp hwfτ'C).2.1,
            BC.SubtypeM.reflOld rfl⟩), by omega,
        hnnlt, by simp, fun _ => ⟨by simp [hex], List.nodup_nil, fun h => (h rfl).elim⟩,
        ?_, ?_, ?_, hwfvs₁, (BC.Ty.WellFormed.adt_iff.mp hwfτ'C).2.1⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some,
          List.map_nil, e]
        omega
      · intro k hk hk'
        exact BC.Subtype.toCompatRec hD (hhasType k hk hk')
          (Values.WellFormed.get hwfvs₁ k hk).toBC
      · intro _ k hk hk'
        exact hhasType k hk hk'
    · have h₁ := twListR_adt_m266A T (βs'.map BC.LftVar.ofOpt) τs''
      have h₂ := sizeOf_le_map_ofOpt_m266A βs'
      simp only [Value.workR_m265A, Option.map_some, Option.map_none,
        Option.some.sizeOf_spec, Option.none.sizeOf_spec]
      omega
    · simp only [Value.AllValidLifetimesH] at hvalid ⊢
      have hθ := hallτ'
      rw [BC.Ty.ValidLifetimes_adt] at hallτ'
      refine ⟨liveLfts_of_validOrBound_m266A hallτ'.1, ?_, ?_, hvalid⟩
      rotate_left
      · simpa only [coeLfts_eq_map_m266A] using hθ
      intro τ hτ
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
      exact hallτ'.2 _ (List.getElem_mem hj)
  case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | deadMutBorrow
      | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *
  case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
      | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
    intros
    rename_i htype
    cases htype

/-- Case `adtStructAdt` (twin of `:4685`). -/
theorem KeyStepR_m265A.adtStructAdtCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    {T : String} {T_d : BC.TypeDecl}
    {βs βs' : List (Option Lifetime)} {τs' τs'' : List BC.Ty}
    (harity : τs''.length = T_d.typeVars.length)
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .adt T (βs.map BC.LftVar.ofOpt) τs')
    (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.adt T (βs'.map BC.LftVar.ofOpt) τs''))
    (hdB : D.HasTypeDecl T T_d)
    (hone : T_d.constructors.length = 1)
    (hexS : T_d.ctorExists 0 = [])
    (hlenβ : βs.length = T_d.lifetimes.length)
    (hlenβ' : βs'.length = T_d.lifetimes.length)
    (hlenτ : τs'.length = τs''.length)
    (hcompArgs : ∀ j (hj : j < τs'.length), BC.Compat D τs'[j] τs''[j])
    (hwfArgs : ∀ j (hj : j < τs''.length), BC.Ty.WellFormed D Δ.toBC τs''[j])
    (hfields : ∀ k (hk : k < (T_d.fieldTypes 0 βs τs').length),
      BC.SubtypeTF D Δ.toBC Γ Α (T_d.fieldTypes 0 βs τs')[k]
        ((T_d.fieldTypes 0 βs' τs'')[k]'(by
          simpa only [BC.TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk)))
    (hwSR : ∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ.toBC τs'[j])
    (hsize : v.workR_m265A + twR_m265A (.adt T (βs'.map BC.LftVar.ofOpt) τs'') < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.adt T (βs'.map BC.LftVar.ofOpt) τs'') := by
  have hsubTF : BC.SubtypeTF D Δ.toBC Γ Α (.adt T (βs.map BC.LftVar.ofOpt) τs')
      (.adt T (βs'.map BC.LftVar.ofOpt) τs'') :=
    .adtStructAdt harity rfl rfl hdB hone hexS hlenβ hlenβ' hlenτ hcompArgs hwfArgs hfields hwSR
  have hsubBC := hsubTF.toSubtype
  have hwfτ'C : BC.Ty.WellFormed D Δ.toBC (.adt T (βs'.map BC.LftVar.ofOpt) τs'') :=
    hsubBC.wf_fwd hD (hto ▸ (hwf.weak hD).toBCWF)
  apply ih.cases_m266A hD hΛ hto hwf hHL hAD hvalid hallτ' hsubTF hsize hk hR id
  case fnPtr =>
    intro _ _ _ _ hv he
    subst hv
    exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
  case litVisible | ifThenElseTrue | ifThenElseFalse =>
    intros
    rename_i he
    cases he
  case resBorrowMutable =>
    intros
    subst_vars
    simp only [reduceCtorEq] at *
  case adt =>
    intros
    rename_i Tv nn αs τs vs ηs ζ φ hv hτ
    subst hv
    have hsome : ∃ lfts, αs = some lfts := by
      cases αs with
      | none =>
          obtain ⟨Td, hd, hshape, _⟩ := hwf
          simp at hshape
      | some lfts => exact ⟨lfts, rfl⟩
    obtain ⟨⟨lfts, θ₀⟩, rfl⟩ := hsome
    simp only [Option.map_some, Option.getD_some] at hτ
    injection hτ with hT hβ hτs
    subst Tv; subst τs
    rw [coeLfts_eq_map_m266A, BC.LftVar.map_ofOpt_inj] at hβ
    subst βs
    have hRvs := Value.ActRealized0_m257I.adt_mem_m266A hR
    have hwfSource := hwf
    obtain ⟨Td, hd, hshape, hlenα, hlenτs, hnnlt, -, hnc, hlenvf, -, hhas, -, -⟩ := hwf
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
      at hlenvf hhas
    obtain rfl := hd.unique hdB
    have hn0 : nn = 0 := by omega
    subst nn
    obtain ⟨hηlen, -⟩ := hnc rfl
    obtain rfl : ηs = [] := List.eq_nil_of_length_eq_zero (by simpa [hexS] using hηlen)
    have e0 : ∀ αs τs, Td.fieldTypesExists 0 αs τs [] = Td.fieldTypes 0 αs τs :=
      fun αs τs => BC.TypeDecl.fieldTypesExists_replicate_none Td 0 αs τs 0
    simp only [List.map_nil, e0] at hlenvf hhas
    have hlenβ'' : βs'.length = Td.lifetimes.length := by omega
    have hhasType : ∀ k (hk : k < vs.length)
        (hk' : k < (Td.fieldTypes 0 βs' τs'').length),
        HasType D Δ (Γ.killOpt ζ) Α vs[k] (Td.fieldTypes 0 βs' τs'')[k] := by
      intro k hk hk'
      exact BC.Subtype.trans (hhas trivial k hk (by simpa [BC.TypeDecl.fieldTypes] using hk'))
        ((hfields k (by simpa [BC.TypeDecl.fieldTypes] using hk')).toSubtype.mono
          (BC.Ctx.Le.kill_self Γ ζ))
    obtain ⟨⟨Td', hd', -, -⟩, -, -⟩ := BC.Ty.WellFormed.adt_iff.mp hwfτ'C
    obtain rfl := hd.unique hd'
    have hsubV : Subtype D Δ Γ Α Λ
        (.adt T 0 false (some (lfts, θ₀)) τs' vs [] ζ φ)
        (.adt T 0 false (some (βs', θ₀)) τs'' vs [] ζ φ) :=
      .adt rfl rfl (by simp) (by simp) hlenτ hcompArgs
        (fun xs θ ys θ' hx hy => by
          simp only [Option.some.injEq, Prod.mk.injEq] at hx hy
          obtain ⟨rfl, rfl⟩ := hx
          obtain ⟨rfl, rfl⟩ := hy
          rw [coeLfts_eq_map_m266A, coeLfts_eq_map_m266A]
          exact ⟨rfl, hsubBC⟩)
        (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (fun h => (h rfl).elim)
        rfl (fun k _ => .refl rfl)
        (fun _ => ⟨Td, βs', θ₀, rfl, fun h => absurd h (by decide), hd, hlenβ'', hnnlt,
          by simp [hexS],
          fun τf hτf k hk hk' => by
            subst hτf
            rw [show (List.map some ([] : List Lifetime)) = List.replicate 0 none from rfl,
              BC.TypeDecl.substParamsExists_replicate_none]
            simpa only [BC.TypeDecl.subst_field_getElem, HasType] using
              hhasType k hk (by grind)⟩)
    refine ⟨.adt T 0 false (some (βs', θ₀)) τs'' vs [] ζ φ, hsubV,
      (by simp only [Value.toBC, coeLfts_eq_map_m266A]),
      (hwfSource.subtype hD hsubV hHL), ?_, ?_,
      fun _ _ => Nat.le_refl _, Nat.le_refl _,
        ⟨.refl _, fun _ h => h, Value.ACKept.refl _, .of_adt_header⟩, .adt_m266A hRvs⟩
    · have h₁ := twListR_adt_m266A T (βs'.map BC.LftVar.ofOpt) τs''
      have h₂ := sizeOf_le_map_ofOpt_m266A βs'
      simp only [Value.workR_m265A, Option.map_some, Option.some.sizeOf_spec]
      omega
    · have hallA := hallτ'
      rw [BC.Ty.ValidLifetimes_adt] at hallA
      refine ⟨liveLfts_of_validOrBound_m266A hallA.1, ?_, hvalid.2.2⟩
      intro τ hτ
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
      exact hallA.2 _ (List.getElem_mem hj)
  case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | cons | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan
      | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *
  case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
      | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
    intros
    rename_i htype
    cases htype

/-- Case `adtStruct` (twin of `:5311`). -/
theorem KeyStepR_m265A.adtStructCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    {T : String} {T_d0 : BC.TypeDecl}
    {βs : List (Option Lifetime)} {τs' τs'' υs τf : List BC.Ty}
    (harity : τs''.length = T_d0.typeVars.length)
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .adt T (βs.map BC.LftVar.ofOpt) τs')
    (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.cons T 0 τs'' υs))
    (hdB : D.HasTypeDecl T T_d0)
    (hlenαB : βs.length = T_d0.lifetimes.length)
    (hlen1 : T_d0.constructors.length = 1)
    (hex : T_d0.ctorExists 0 = [])
    (hlenτsτs'' : τs'.length = τs''.length)
    (hhdr : ∀ j (hj : j < τs'.length), BC.Compat D τs'[j] τs''[j])
    (hftypes : T_d0.fieldTypes 0 βs τs' = τf)
    (hlenυ : τf.length = υs.length)
    (hfields : ∀ k (hk : k < τf.length), BC.SubtypeTF D Δ.toBC Γ Α τf[k] υs[k])
    (hwSR : ∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ.toBC τs'[j])
    (hwTR : ∀ j (hj : j < τs''.length), BC.Ty.WellFormed D Δ.toBC τs''[j])
    (hsize : v.workR_m265A + twR_m265A (.cons T 0 τs'' υs) < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.cons T 0 τs'' υs) := by
  have hsubTF : BC.SubtypeTF D Δ.toBC Γ Α (.adt T (βs.map BC.LftVar.ofOpt) τs')
      (.cons T 0 τs'' υs) :=
    .adtStruct harity rfl rfl hdB hlenαB hlen1 hex hlenτsτs'' hhdr hftypes hlenυ hfields hwSR
      hwTR
  have hsubBC := hsubTF.toSubtype
  have hwfτ0 : BC.Ty.WellFormedL D Δ.toBC v.toBC := hwf.toBC
  rw [hto] at hwfτ0
  have hwfτ' : BC.Ty.WellFormedL D Δ.toBC (.cons T 0 τs'' υs) :=
    (BC.Subtype.wellFormedL_compat hD hsubBC (hto ▸ (hwf.weak hD).toBC_closed)).1.mp hwfτ0
  have hwfτ'C : BC.Ty.WellFormed D Δ.toBC (.cons T 0 τs'' υs) :=
    hsubBC.wf_fwd hD (hto ▸ (hwf.weak hD).toBCWF)
  subst hftypes
  apply ih.cases_m266A hD hΛ hto hwf hHL hAD hvalid hallτ' hsubTF hsize hk hR id
  case fnPtr =>
    intro _ _ _ _ hv he
    subst hv
    exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
  case litVisible | ifThenElseTrue | ifThenElseFalse =>
    intros
    rename_i he
    cases he
  case resBorrowMutable =>
    intros
    subst_vars
    simp only [reduceCtorEq] at *
  case cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow =>
    intros
    rename_i hv htype
    simp at htype
  case adt =>
    intros
    rename_i _ nn αs τs vs ηs ζ φ hv hτ
    subst hv
    have hsome : ∃ lfts, αs = some lfts := by
      cases αs with
      | none =>
          obtain ⟨Td, hd, hshape, _⟩ := hwf
          simp at hshape
      | some lfts => exact ⟨lfts, rfl⟩
    obtain ⟨⟨lfts, θ₀⟩, rfl⟩ := hsome
    simp only [Option.map_some, Option.getD_some] at hτ
    injection hτ with hT hβ hτs'
    subst hT; subst hτs'
    rw [coeLfts_eq_map_m266A, BC.LftVar.map_ofOpt_inj] at hβ
    subst βs
    classical
    obtain ⟨T_d, hd, hshape, hlenβ, hlenτs, hnnlt, -, hnc, hlenvf, -, hhasvs, hwfvs, -⟩ := hwf
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
      at hlenvf hhasvs
    obtain rfl := hd.unique hdB
    obtain rfl : nn = 0 := by rw [hlen1] at hnnlt; omega
    obtain ⟨hηlen, -⟩ := hnc rfl
    obtain rfl : ηs = [] := List.eq_nil_of_length_eq_zero (by simpa [hex] using hηlen)
    have e0 : T_d.fieldTypesExists 0 lfts τs' [] = T_d.fieldTypes 0 lfts τs' :=
      BC.TypeDecl.fieldTypesExists_replicate_none T_d 0 lfts τs' 0
    simp only [List.map_nil, e0] at hlenvf hhasvs
    have hhasΓ : ∀ k (hk : k < vs.length)
        (hk' : k < (T_d.fieldTypes 0 lfts τs').length),
        HasType D Δ Γ Α vs[k] (T_d.fieldTypes 0 lfts τs')[k] := by
      intro k hk hk'
      have h := hhasvs trivial k hk hk'
      cases ζ with
      | none => exact h
      | some β => exact absurd rfl ((hnc rfl).2.2 (by simp))
    have hvalidvs : Values.AllValidLifetimesH Γ' Γh vs := hvalid.2.2.2.2
    have hallυs : BC.Tys.ValidLifetimes Γ' υs := by
      avl_simp_m266A at hallτ'
      exact hallτ'
    have hfieldSub : ∀ i (hi : i < vs.length),
        BC.Subtype D Δ.toBC Γ Α vs[i].toBC (υs[i]'(by rw [← hlenυ, ← hlenvf]; exact hi)) := by
      intro i hi
      have hiField : i < (T_d.fieldTypes 0 lfts τs').length := by rw [← hlenvf]; exact hi
      exact BC.Subtype.trans (hhasΓ i hi hiField) (hfields i hiField).toSubtype
    have build : ∀ i, (hi : i ≤ vs.length) →
        ∃ outs : List Value,
          outs.length = i ∧
          (∀ j (hj : j < i) (hjOut : j < outs.length),
            Subtype D Δ Γ Α (Λ ∪ (Value.tuple (outs.take j)).loanSet)
              (vs.get ⟨j, by omega⟩) (outs.get ⟨j, hjOut⟩)) ∧
          (∀ j (hj : j < i) (hjOut : j < outs.length),
            ((outs.get ⟨j, hjOut⟩).toBC =
              (υs.get ⟨j, by rw [← hlenυ, ← hlenvf]; omega⟩))) ∧
          Values.WellFormed D Δ Γ Α outs true ∧
          Values.workR_m265A outs ≤ Values.workR_m265A (vs.take i) + twListR_m265A (υs.take i) ∧
          Values.AllValidLifetimesH Γ' Γh outs ∧
          (∀ (Alpha : Finset Lifetime), (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
            Values.hardCount Alpha outs ≤ Values.hardCount Alpha (vs.take i)) ∧
          Values.resTrueCount outs ≤ Values.resTrueCount (vs.take i) ∧
          (∀ j (hj : j < i) (hjOut : j < outs.length),
            (vs.get ⟨j, by omega⟩).TransportKeptF D Δ Γ Α (outs.get ⟨j, hjOut⟩)) ∧
          (∀ w ∈ outs, w.ActRealized0_m257I) := by
      intro i hi
      induction i with
      | zero =>
          exact ⟨[], rfl, (fun _ hj _ => by omega), (fun _ hj _ => by omega), trivial,
            by simp [Values.workR_m265A, twListR_m265A], trivial,
            (fun _ _ => Nat.zero_le _), Nat.zero_le _, (fun _ hj _ => by omega),
            fun _ h => by simp at h⟩
      | succ i ihi =>
          have hiElem : i < vs.length := by omega
          have hiυ : i < υs.length := by rw [← hlenυ, ← hlenvf]; exact hiElem
          obtain ⟨outs, hlenOut, hsubsOut, htosOut, hwfOut, hworkOut, hvalidOut,
              hcleanOut, hrcOut, hkeptsOut, hROut⟩ := ihi (by omega)
          have hΛi : vs[i].loanSet ⊆ Λ ∪ (Value.tuple outs).loanSet := by
            intro ℓ hℓ
            exact Finset.mem_union_left _ (hΛ (loanSet_get_subset_tuple_m266A vs i hiElem hℓ))
          have hσsub := hfieldSub i hiElem
          obtain ⟨out, hsubOut, htoOut, hwfOne, hworkOne, hvalidOne, hcleanOne, hrcOne,
              hkeptOne, hROne⟩ :=
            ih hΛi rfl
              (Values.WellFormed.get hwfvs i hiElem)
              (fun η hη => hHL η (by
                simp only [Value.hidden, List.mem_append]
                exact Or.inr (Values.mem_hidden_of_getElem hiElem hη)))
              (Values.anchorsDead_get_m266A hAD.2 i hiElem)
              (Values.AllValidLifetimesH.get hvalidvs i hiElem)
              (BC.Tys.ValidLifetimes.get hallυs i hiυ)
              (hσsub.toTransFreeRec hD ((Values.WellFormed.get hwfvs i hiElem).weak hD).toBCWF
                ((Values.WellFormed.get hwfvs i hiElem).weak hD).toBC_closed
                ((hσsub.closed_iff hD).mp
                  ((Values.WellFormed.get hwfvs i hiElem).weak hD).toBC_closed)) (by
                have hvWork := Values.workR_get_le_m266A vs i hiElem
                have hτ := twR_cons_get_m266A T 0 τs'' υs i hiυ
                simp only [Value.workR_m265A] at hsize
                omega)
              (le_trans (Values.resTrueCount_get_le_m266A vs i hiElem)
                (by simpa only [Value.resTrueCount] using hk))
              (hR.adt_get_m266A i hiElem)
          refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
            Values.WellFormed.append_one_m266A hwfOut hwfOne, ?_,
            Values.AllValidLifetimesH.append_one hvalidOut hvalidOne, ?_, ?_, ?_, ?_⟩
          · intro j hj hjOut
            by_cases hji : j < i
            · convert hsubsOut j hji (by omega) using 1
              · rw [List.take_append_of_le_length (by omega)]
              · simp only [List.get_eq_getElem]
                exact List.getElem_append_left (by omega)
            · have hjiEq : j = i := by omega
              subst j
              have htakeOut : outs.take i = outs := (List.take_eq_self_iff outs).mpr (by omega)
              simpa [hlenOut, htakeOut,
                List.take_append_of_le_length (show i ≤ outs.length by omega)] using hsubOut
          · intro j hj hjOut
            by_cases hji : j < i
            · convert htosOut j hji (by omega) using 1
              simp only [List.get_eq_getElem]
              exact congrArg Value.toBC (List.getElem_append_left (by omega))
            · have hjiEq : j = i := by omega
              subst j
              simpa [hlenOut] using htoOut
          · have htakeVs : vs.take (i + 1) = vs.take i ++ [vs[i]] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hiElem]
              rfl
            have htakeTargets : υs.take (i + 1) = υs.take i ++ [υs[i]] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hiυ]
              rfl
            rw [Values.workR_append_one_m266A, htakeVs, htakeTargets,
              Values.workR_append_one_m266A, twListR_append_one_m265A]
            omega
          · intro Alpha hdead
            have h1 := hcleanOut Alpha hdead
            have h2 := hcleanOne Alpha hdead
            have htakeVs : vs.take (i + 1) = vs.take i ++ [vs[i]] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hiElem]
              rfl
            rw [htakeVs, Values.hardCount_append_one, Values.hardCount_append_one]
            omega
          · have htakeVs : vs.take (i + 1) = vs.take i ++ [vs[i]] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hiElem]
              rfl
            rw [htakeVs, Values.resTrueCount_append_one_m266A,
              Values.resTrueCount_append_one_m266A]
            omega
          · intro j hj hjOut
            by_cases hji : j < i
            · have h := hkeptsOut j hji (by omega)
              simp only [List.get_eq_getElem] at h ⊢
              rwa [List.getElem_append_left (by omega)]
            · have hjiEq : j = i := by omega
              subst j
              simp only [List.get_eq_getElem]
              have hlast : (outs ++ [out])[i]'hjOut = out := by simp [hlenOut]
              rw [hlast]
              exact hkeptOne
          · intro w hw
            rcases List.mem_append.mp hw with hw | hw
            · exact hROut w hw
            · rw [List.mem_singleton.mp hw]
              exact hROne
    obtain ⟨outs, hlenOut, hsubsOut, htosOut, hwfOut, hworkOut, hvalidOut,
        hcleanOut, hrcOut, hkeptsOut, hROut⟩ := build vs.length (by omega)
    have htakeVs : vs.take vs.length = vs := (List.take_eq_self_iff vs).mpr (by omega)
    have htakeTargets : υs.take vs.length = υs :=
      (List.take_eq_self_iff υs).mpr (by rw [← hlenυ, ← hlenvf])
    rw [htakeVs, htakeTargets] at hworkOut
    rw [htakeVs] at hrcOut
    have hsubs : ∀ k (hk : k < vs.length),
        Subtype D Δ Γ Α
          ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
            (Value.tuple (outs.take k)).loanSet)
          vs[k] (outs[k]'(by omega)) := by
      intro k hk
      refine Subtype.narrowLoans (hsubsOut k hk (by omega)) ?_
      intro ℓ hℓ
      simp only [Finset.mem_union] at hℓ ⊢
      rcases hℓ with (hbase | hprefix)
      · rcases hbase with hbase | hother
        · exact Or.inl hbase
        · exact Or.inl (hΛ (tupleLoanSet_mono_m266A
            (fun w hw => by
              simp only [List.mem_append] at hw
              rcases hw with hw | hw
              · exact List.mem_of_mem_take hw
              · exact List.mem_of_mem_drop hw)
            hother))
      · exact Or.inr hprefix
    have hcompatOut : ∀ k (hk : k < outs.length)
        (hk' : k < (T_d.fieldTypes 0 (List.replicate T_d.lifetimes.length none) τs'').length),
        CompatType D outs[k]
          (T_d.fieldTypes 0 (List.replicate T_d.lifetimes.length none) τs'')[k] := by
      intro k hk hk'
      obtain ⟨_, ⟨_, hd', _, _, hlenμ, hcμ⟩, _⟩ := BC.Ty.WellFormedL.cons_iff.mp hwfτ'
      obtain rfl := hd.unique hd'
      have hto' : outs[k].toBC = υs[k]'(by rw [← hlenυ, ← hlenvf]; omega) :=
        htosOut k (by omega) (by omega)
      simpa only [CompatType, hto'] using (hcμ k hk' (by omega)).symm
    have htw := twListR_cons_m266A T 0 τs'' υs
    refine ⟨.adt T 0 true none τs'' outs [] none false,
      .adt rfl rfl (by simp) (by simp) hlenτsτs'' hhdr
        (by simp) (fun h => (h rfl).elim) (by simp) (by simp)
        (fun _ => ⟨T_d, hd, hex⟩)
        (by omega) (fun k hk => hsubs k hk)
        (by simp),
      (by
        simp only [Value.toBC]
        exact congrArg (BC.Ty.cons T 0 τs'')
          (Values.toBC_map_eq (by omega) (fun k hk => htosOut k (by omega) (by omega)))),
      ?_, ?_, ?_, ?_, ?_, ?_, .adt_m266A hROut⟩
    · refine ⟨T_d, hd, by simp, by simp, by omega, by omega,
        fun _ => ⟨rfl, rfl, rfl⟩, by simp, ?_, ?_, by simp, hwfOut,
        (BC.Ty.WellFormed.cons_iff.mp hwfτ'C).1⟩
      · simp only [↓reduceIte, BC.TypeDecl.fieldTypesExists_replicate_none]
        rw [hlenOut, hlenvf]
        simp [BC.TypeDecl.fieldTypes]
      · simp only [↓reduceIte, BC.TypeDecl.fieldTypesExists_replicate_none]
        exact hcompatOut
    · simp only [Value.workR_m265A, Option.map_some, Option.map_none,
        Option.none.sizeOf_spec, Option.some.sizeOf_spec]
      omega
    · exact ⟨by simp [BC.LftValid], hvalidOut⟩
    · intro Alpha hdead
      have h := hcleanOut Alpha hdead
      simpa only [Value.hardCount, List.take_length] using h
    · simpa only [Value.resTrueCount] using hrcOut
    · refine ⟨?_, fun r hr => Values.resKept_of_get (by simp [hlenOut]) (fun j _ hj' => by
          simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.1) r hr,
        fun hd => by
          simp only [Value.AnchorsDead, Value.AnchorsContained] at hd ⊢
          have hk := Values.acKept_of_get (outs := outs) (by simp [hlenOut])
            (fun j _ hj' {_} hdj => by
              simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.1
                (by simpa only [List.get_eq_getElem] using hdj)) hd.2
          exact ⟨⟨.emptyDead rfl, hk.1⟩, hk.2⟩,
        Value.FoldFieldsKeptV.of_fields_plain rfl rfl
          (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h; rfl)
          (by simp [hlenOut]) (fun j _ hj' => by
            simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj').2.2.2)⟩
      intro _ _ _ hle hl hΑ hv
      refine ⟨Or.inl (.emptyDead rfl), Values.FoldsOk.of_get fun j hj => ?_⟩
      have hfo := Values.FoldsOk.get hv.2 j (by omega)
      have hnil : ∀ z : Option Lifetime, (z.toList.flatMap fun ζ =>
          ([] : List Lifetime).map fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint)) =
          [] := fun _ => List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
      simp only [Option.toList_none, List.flatMap_nil, hnil,
        BC.LftCtx.extend_nil_nil] at hfo ⊢
      simpa only [List.get_eq_getElem] using (hkeptsOut j (by omega) hj).1 hle hl hΑ hfo
  case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | cons | deadMutBorrow
      | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *
  case resLoanReserved | resLoanVisible | resBorrowReserved | activatedResLoan
      | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
    intros
    rename_i htype
    cases htype

end BorrowCheck.LLBCA
