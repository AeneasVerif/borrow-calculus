module

public import BorrowCheck.BL.Typing.RuleOpI
public import BorrowCheck.BL.Typing.RuleAssignI
public import BorrowCheck.BL.Spec.InterpSubst
public import BorrowCheck.BL.Spec.FromBCV
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: the constructor operand. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS stateInterp curEnv)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {op : Operand}

/-- Under the agreement, the shape `ι` gives a well-formed type is that of its instance in PL. -/
theorem shapeOf_agree {ι : Interp CAtom} {σ : Subst} {F : Iface} (hA : AgreeI D Δ ι σ F) {τ : Ty}
    (hw : τ.WellFormed D Δ) : ι.shapeOf τ = (τ.subst σ).shape := by
  rw [Interp.shapeOf, Ty.shape_subst]
  exact shapeSubst_shape_congr τ fun a ha =>
    hA.shape a (allTypeVars_of_wellFormed hw a ha)

private theorem ctor_vars {T : String} {T_d : TypeDecl} (hT : D.HasTypeDecl T T_d) (n : Nat) {τ : Ty}
    (hτ : τ ∈ (T_d.ctor n).types) : τ.allTypeVars ⊆ T_d.boundTypeVars := by
  refine (((PLDecls.wf (D := D)).typeDecl hT).1.1 (T_d.ctor n) ?_ τ hτ).2
  simp only [TypeDecl.ctor] at hτ ⊢
  cases hn : T_d.constructors[n]? with
  | none => rw [hn] at hτ; simp at hτ
  | some C => simpa using List.mem_of_getElem? hn

private theorem substParams_map {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} {σ : Subst}
    (hlen : T_d.typeVars.length = τs.length) {a : String} (ha : a ∈ T_d.boundTypeVars) :
    (T_d.substParams αs (τs.map (Ty.subst σ))).tyVars a = ((T_d.substParams αs τs).tyVars a).subst σ := by
  simp only [TypeDecl.boundTypeVars, List.mem_toFinset] at ha
  simp only [TypeDecl.substParams, Subst.ofParams]
  cases h : (T_d.typeVars.map TyVarBinder.name).findIdx? (fun b => decide (b = a)) with
  | none =>
    exact absurd (List.findIdx?_eq_none_iff.mp h a ha) (by simp)
  | some j =>
    obtain ⟨hj, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    simp only [List.length_map] at hj
    simp [List.getElem?_map, List.getElem?_eq_getElem (show j < τs.length by omega)]

private theorem field_shape {T : String} {T_d : TypeDecl} (hT : D.HasTypeDecl T T_d) {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty} {σ : Subst} (hlen : T_d.typeVars.length = τs.length) {f : Ty}
    (hf : f ∈ (T_d.ctor n).types) :
    (f.subst (T_d.substParams αs (τs.map (Ty.subst σ)))).shape =
      ((f.subst (T_d.substParams αs τs)).subst σ).shape := by
  rw [Ty.shape_subst, Ty.shape_subst, Ty.shape_subst, shapeSubst_comp]
  refine shapeSubst_shape_congr f fun a ha => ?_
  rw [substParams_map hlen (ctor_vars hT n hf ha), Ty.shape_subst]

/-- The head of a constructor of a declared type, at well-formed type arguments. -/
theorem isConOf_ofI {T : String} {n : Nat} {τs : List Ty} {T_d : TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hlen : T_d.typeVars.length = τs.length) (hwf : ∀ τ ∈ τs, τ.WellFormed D .empty) :
    IsConOf D (.adt T (τs.map Ty.shape)) n T τs := by
  refine ⟨.adt T ((List.replicate T_d.lifetimes.length (none : Option Lifetime)).map LftVar.ofOpt) τs,
    ⟨_, ?_, .refl⟩, .adt rfl hT (by simp) hlen fun j hj => hwf _ (List.getElem_mem hj), ?_⟩
  · simp only [PL.Value.HasLayout, PL.Value.layout]
    rw [show D.types.find? (·.name = T) = some T_d from hT]
    simp [LftVar.ofOpt]
  · simp [layoutOf, Ty.shape, Layout.ofShape]

/-- The values of the operands fit the layouts of their shares. -/
theorem ownVsI_fits {σs : List (Share CAtom BCK BC.Shape)} {vs : List PL.Value} :
    ownVsI (GF := GF) σs vs ⊢ ⌜List.Forall₂ (Fits D) vs (σs.map Share.layout)⌝ := by
  unfold RulesI.ownVsI RawI.ownVsI
  iintro ⟨%σs', HS, HV⟩
  ihave %hl := satVs_layout (GF := GF) (Loc := PLoc) (ρs := σs') (τs := σs) $$ HS
  ihave %hv := valsI_fits (GF := GF) (Loc := PLoc) σs' vs $$ HV
  ipureintro
  exact hl ▸ hv

/-- A field's value, fitting the layout of its type, is compatible with PL's instance of the field. -/
theorem field_compat {ι : Interp CAtom} {σ : Subst} {F : Iface} (hA : AgreeI D Δ ι σ F) {T : String}
    {T_d : TypeDecl} (hT : D.HasTypeDecl T T_d) {n : Nat} {τs : List Ty} (hlen : T_d.typeVars.length = τs.length)
    (hwf : ∀ τ ∈ τs, τ.WellFormed D Δ) {k : Nat} (hk : k < (T_d.ctor n).fields.length) {υ : Ty}
    (hc : Compat D (Ty.subst (T_d.substParams T_d.emptyLftArgs τs) (T_d.ctor n).fields[k]) υ) {v : PL.Value}
    (hv : Fits D v (ι.layoutOf υ)) :
    v.Compatible D (Ty.subst (T_d.substParams T_d.emptyLftArgs (τs.map (Ty.subst σ))) (T_d.ctor n).fields[k]) := by
  have hD := PLDecls.wf (D := D)
  have hf : ((T_d.ctor n).fields[k] : Ty) ∈ (T_d.ctor n).types :=
    List.mem_map_of_mem (List.getElem_mem hk)
  have hk₁ : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length := by rw [TypeDecl.length_fieldTypes]; exact hk
  have hk₂ : k < (T_d.fieldTypes n T_d.emptyLftArgs (τs.map (Ty.subst σ))).length := by
    rw [TypeDecl.length_fieldTypes]; exact hk
  have hwa := TypeDecl.fieldTypes_wellFormed_of_args hD hT hlen hwf k hk₁
  rw [getElem_fieldTypes hk₁ hk] at hwa
  have hτw : ∀ t ∈ τs.map (Ty.subst σ), t.WellFormed D .empty := fun t ht => by
    obtain ⟨t₀, h₀, rfl⟩ := List.mem_map.1 ht
    exact (hwf t₀ h₀).subst_ground hD hA.ground
  have hwb := TypeDecl.fieldTypes_wellFormed_of_args hD hT (by simpa using hlen) hτw k hk₂
  rw [getElem_fieldTypes hk₂ hk] at hwb
  refine hv.compatible hwb ?_
  rw [Interp.layoutOf, layoutOf, shapeOf_eq (layoutOf_eq_iff.1 (layoutOf_eq_of_compat hc)).symm,
    shapeOf_agree hA hwa, field_shape hT hlen hf]

/-- Op-Cons. -/
theorem opI_cons {τ : Ty} {Ω' : Env} {T : String} {n m : Nat} {τs : List Ty} {ops : List Operand} {υs : List Ty}
    {Ωs : List Env} {T_d : TypeDecl} {σc : Subst}
    (h₁ : op = .cons T n τs ops) (h₂ : τ = .cons T n τs υs) (hT : D.HasTypeDecl T T_d)
    (hn : n < T_d.constructors.length) (htv : T_d.typeVars.length = τs.length)
    (hwf : ∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j]) (hm : m = (T_d.ctor n).fields.length)
    (hops : ops.length = m) (hυs : υs.length = m) (hΩs : Ωs.length = m + 1) (h0 : Ωs[0] = Ω) (hΩ' : Ωs[m] = Ω')
    (hev : ∀ k (hk : k < m), EvalOp D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1])
    (hσ : σc = T_d.substParams T_d.emptyLftArgs τs)
    (hc : ∀ k (hk : k < m), Compat D (Ty.subst σc (T_d.ctor n).fields[k]) υs[k])
    (hsem : ∀ k (hk : k < m), SemOpI GF D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1]) : SemOpI GF D Δ Γ Ω op τ Ω' := by
  subst h₁ h₂ hσ hops h0 hΩ'
  intro E σ ι F J hA hok hnm S
  have hwf' : ∀ t ∈ τs, t.WellFormed D Δ := fun t ht => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    exact hwf j hj
  have hτw : ∀ t ∈ τs.map (Ty.subst σ), t.WellFormed D .empty := fun t ht => by
    obtain ⟨t₀, h₀, rfl⟩ := List.mem_map.1 ht
    exact (hwf' t₀ h₀).subst_ground PLDecls.wf hA.ground
  have htv' : T_d.typeVars.length = (τs.map (Ty.subst σ)).length := by simp [htv]
  have hsh : (τs.map (Ty.subst σ)).map Ty.shape = τs.map ι.shapeOf := by
    simp only [List.map_map]
    exact List.map_congr_left fun t ht => (shapeOf_agree hA (hwf' t ht)).symm
  iintro H
  imod (opsI_chain (GF := GF) hυs hΩs hev hsem E σ ι F J hA hok hnm S) $$ H with ⟨%vs, %hvs, HS, Hc, HCl⟩
  icases clG_pure (P := iprop(ownVsI (GF := GF) (υs.map (shareIn ι)) vs ∗
      envOwnI GF D (envLoc E) ι Ωs[ops.length] ∗ J))
    ((sep_mono_left (ownVsI_fits (GF := GF) (D := D))).trans sep_elim_left) $$ HCl with ⟨%hfit, HCl⟩
  have hlv := hvs.length_eq
  simp only [List.length_map] at hlv
  have hcon : Mem.IsCon (GF := GF) (Loc := PLoc) (PL.Value.adt T n (τs.map (Ty.subst σ)) vs)
      (.adt T (τs.map ι.shapeOf)) n vs :=
    ⟨T, τs.map (Ty.subst σ), rfl, hsh ▸ isConOf_ofI hT htv' hτw⟩
  have hevc : PL.EvalOp D S ((Operand.cons T n τs ops).subst σ) (.adt T n (τs.map (Ty.subst σ)) vs) := by
    refine .cons (T := T) (n := n) (T_d := T_d) (τs := τs.map (Ty.subst σ)) (ops := ops.map (Operand.subst σ))
      (vs := vs) (m := ops.length) (by simp [Operand.subst]) hT hn htv'.symm (by simp) (by simp [hlv])
      (by omega) (fun k hk => ?_) rfl (fun k hk => ?_) rfl
    · have e := (List.forall₂_iff_get.1 hvs).2 k (by simpa using hk) (by omega)
      simpa using e
    · have hF := (List.forall₂_iff_get.1 hfit).2 k (by omega) (by simp; omega)
      simp only [List.get_eq_getElem, List.getElem_map, layout_shareIn] at hF
      exact field_compat hA hT htv hwf' (by omega) (hc k (by omega)) hF
  have hk : ownVsI (GF := GF) (υs.map (shareIn ι)) vs ⊢ RawI.ownVI (GF := GF)
      (.con (.adt T (τs.map ι.shapeOf)) n (υs.map (shareIn ι))) (PL.Value.adt T n (τs.map (Ty.subst σ)) vs) := by
    unfold ownVsI RawI.ownVsI RawI.ownVI
    iintro ⟨%σs', Hl, HV⟩
    iexists .variant (.adt T (τs.map ι.shapeOf)) [(n, σs')]
    isplitl [Hl]
    · iapply (satV_con (GF := GF) (Loc := PLoc) (b := .adt T (τs.map ι.shapeOf)) (n := n)
        (τs := υs.map (shareIn ι)) (σs := σs') (alts := [(n, υs.map (shareIn ι))]) (List.mem_singleton_self _))
      iexact Hl
    · rw [valI]
      iapply (valAltsI_intro (GF := GF) (Loc := PLoc) (σs := σs') hcon)
      iexact HV
  imodintro
  iexists PL.Value.adt T n (τs.map (Ty.subst σ)) vs
  isplitr
  · ipureintro; exact hevc
  iframe HS Hc
  rw [shareIn_cons]
  iapply (clG_mono (sep_mono_left hk))
  iexact HCl

end BorrowCheck.BL.RulesI
