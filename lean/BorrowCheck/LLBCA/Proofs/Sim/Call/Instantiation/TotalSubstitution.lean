module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyEndContext
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.BC.Proofs.HR.WellFormedVOps

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private noncomputable def finiteDecl (F : Finset Lifetime) (B : Finset String) : BC.TypeDecl :=
  { lifetimes := F.toList.map (fun α => ⟨α, .invariant⟩)
    typeVars := B.toList.map (fun a => ⟨a, .invariant⟩)
    constructors := []
    move := none
    hasCallable := false
    forget := B.toList.map (fun _ => false)
    lifetimeConstraints := ∅ }

/-- The argument list of `finiteDecl F B` that renames along `σ`. -/
private noncomputable def finiteArgs (F : Finset Lifetime) (σ : BC.Subst) : List (Option BC.LftVar) :=
  F.toList.map (fun β => some (.free (σ.applyLft β)))

private theorem finiteDecl_lftArg {F : Finset Lifetime} {B : Finset String} {σ : BC.Subst}
    {α : Lifetime} (ha : α ∈ F) :
    (finiteDecl F B).lftArg (finiteArgs F σ) α = some (.free (σ.applyLft α)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha)
  have hn : ((finiteDecl F B).lifetimes.map BC.LftBinder.name).Nodup := by
    simpa [finiteDecl, Function.comp_def] using Finset.nodup_toList F
  have hi' : i < (finiteDecl F B).lifetimes.length := by simpa [finiteDecl] using hi
  have hl := BC.TypeDecl.lftArg_getElem (αs := finiteArgs F σ) hn hi'
  simpa [finiteDecl, finiteArgs, List.getElem?_eq_getElem hi] using hl

private theorem finiteDecl_lftArg_none {L : Type} {F : Finset Lifetime} {B : Finset String}
    {αs : List (Option L)} {α : Lifetime} (ha : α ∉ F) :
    (finiteDecl F B).lftArg αs α = none := by
  cases hfind : (finiteDecl F B).lifetimes.findIdx? (fun b => b.name = α) with
  | none => simp [BC.TypeDecl.lftArg, hfind]
  | some i =>
      obtain ⟨hi, hn, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
      have he : ((finiteDecl F B).lifetimes[i]).name = α := by simpa using hn
      obtain ⟨β, hb, hβ⟩ := List.mem_map.mp
        (show (finiteDecl F B).lifetimes[i] ∈
          F.toList.map (fun β => (⟨β, .invariant⟩ : BC.LftBinder)) from List.getElem_mem hi)
      have hβα : β = α := (congrArg BC.LftBinder.name hβ).trans he
      exact (ha (hβα ▸ Finset.mem_toList.mp hb)).elim

private theorem finiteArgs_lc {F : Finset Lifetime} {σ : BC.Subst} :
    ∀ α ∈ finiteArgs F σ, BC.LftVar.LC [] α := by
  intro α hα
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hα
  trivial

/-- On a lifetime of a type whose free part is in `F`, the declaration
    substitution of `finiteDecl F B` is the renaming along `σ`. -/
private theorem finiteDecl_substLftVar {F : Finset Lifetime} {B : Finset String}
    {σ : BC.Subst} {α : Option BC.LftVar} (ha : BC.LftVar.freeLifetimes α ⊆ F) :
    (finiteDecl F B).substLftVar (finiteArgs F σ) α = α.map (BC.LftVar.rename σ.lft) := by
  rcases α with _ | (a | b)
  · rfl
  · exact finiteDecl_lftArg (ha (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))
  · rfl

private theorem finiteDecl_tyArg {F : Finset Lifetime} {B : Finset String} {σ : BC.Subst}
    {a : String} (ha : a ∈ B) :
    (finiteDecl F B).tyArg (B.toList.map σ.applyTy) a = some (σ.applyTy a) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha)
  have hn : ((finiteDecl F B).typeVars.map BC.TyVarBinder.name).Nodup := by
    simpa [finiteDecl, Function.comp_def] using Finset.nodup_toList B
  have hi' : i < (finiteDecl F B).typeVars.length := by simpa [finiteDecl] using hi
  have ht := BC.TypeDecl.tyArg_getElem (τs := B.toList.map σ.applyTy) hn hi'
  simpa [finiteDecl, List.getElem?_eq_getElem hi] using ht

private theorem finiteDecl_lftSubstOk {F : Finset Lifetime} {B : Finset String}
    {σ : BC.Subst} {Ξ Γ : BC.LftCtx}
    (hsupport : Ξ.live ⊆ F)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ) :
    BC.LftSubstOk (finiteDecl F B) (finiteArgs F σ) Ξ Γ := by
  have hd : ∀ {α}, BC.LftDead Ξ α →
      BC.LftDead Γ ((finiteDecl F B).substLftVar (finiteArgs F σ) α) := by
    intro α ha
    cases ha with
    | empty => exact .empty
    | @mem α hn =>
        simp only [BC.TypeDecl.substLftVar]
        by_cases ha : α ∈ F
        · rw [finiteDecl_lftArg ha]
          exact hm.dead (.mem hn)
        · rw [finiteDecl_lftArg_none ha]
          exact .empty
  refine ⟨?_, hd, BC.TypeDecl.lftArg_ne_bound finiteArgs_lc⟩
  intro α β hl
  induction hl with
  | refl he =>
      exact .refl (congrArg ((finiteDecl F B).substLftVar (finiteArgs F σ)) he)
  | @assum α β hc =>
      simp only [BC.TypeDecl.substLftVar,
        finiteDecl_lftArg (hsupport (Ξ.liveValid ⟨α, β⟩ hc).1),
        finiteDecl_lftArg (hsupport (Ξ.liveValid ⟨α, β⟩ hc).2)]
      exact hm.le (.assum hc)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe ha => exact .deadLe (hd ha)

/- The adapter covers every source-live name and every literal endpoint/index
name. Erasure outside it is confined to the auxiliary substitution derivation;
the observable values and index are exactly the total substitution. -/
private theorem exists_exact_adapter {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx}
    {Ξ Γ : BC.LftCtx} {σ : BC.Subst} (hD : D.WellFormed) (B : Finset String) (Α : BC.LftSet)
    (vs : List BC.Value)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hbound : ∀ a, BC.TyVarForget Δ_d a → a ∈ B)
    (hvars : ∀ a, BC.TyVarForget Δ_d a →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy a))
    (hwf : ∀ a, BC.TyVarForget Δ_d a → (σ.applyTy a).WellFormed D Δ) :
    ∃ T_d αs τs,
      BC.SubstOk D Δ Δ_d T_d αs τs Ξ Γ ∧
      (∀ v ∈ vs, v.subst σ = v.substDecl T_d αs τs) ∧
      Α.image (T_d.substLftVar αs) = Α.image (Option.map (BC.LftVar.rename σ.lft)) := by
  classical
  let F := Ξ.live ∪ Α.biUnion BC.LftVar.freeLifetimes ∪
    vs.toFinset.biUnion BC.Value.allLifetimes
  let B' := B ∪ vs.toFinset.biUnion BC.Value.typeVars
  have hsupport : Ξ.live ⊆ F :=
    fun _ ha => Finset.mem_union_left _ (Finset.mem_union_left _ ha)
  have hFV : ∀ v ∈ vs, v.allLifetimes ⊆ F := by
    intro v hv α ha
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, ha⟩)
  have hBV : ∀ v ∈ vs, v.typeVars ⊆ B' := by
    intro v hv a ha
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, ha⟩)
  refine ⟨finiteDecl F B', finiteArgs F σ, B'.toList.map σ.applyTy, ?_, ?_, ?_⟩
  · refine ⟨finiteDecl_lftSubstOk hsupport hm, fun a ha => ?_, fun a ha => ?_,
      fun a ha => ?_⟩
    · rw [finiteDecl_tyArg (Finset.mem_union_left _ (hbound a ha))]
      exact hvars a ha
    · rw [finiteDecl_tyArg (Finset.mem_union_left _ (hbound a ha))]
      exact (hwf a ha).1
    · rw [finiteDecl_tyArg (Finset.mem_union_left _ (hbound a ha))]
      exact BC.Value.forgetExtStable hD (hwf a ha).2.arityOk
  · intro v hv
    exact subst_eq_substDecl_of_support v
      (fun _ ha => finiteDecl_lftArg (hFV v hv ha))
      (fun _ ha => finiteDecl_tyArg (hBV v hv ha))
  · apply Finset.image_congr
    intro α ha
    exact finiteDecl_substLftVar (fun _ hb => Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨α, ha, hb⟩)))

/-- Reuse declaration substitution without erasing any lifetime or type
variable in either actual endpoint, including bottom metadata. -/
theorem subtype_subst {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {Α : BC.LftSet} {a b : BC.Value}
    (hD : D.WellFormed) (B : Finset String)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hbound : ∀ x, BC.TyVarForget Δ_d x → x ∈ B)
    (hvars : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy x))
    (hwf : ∀ x, BC.TyVarForget Δ_d x → (σ.applyTy x).WellFormed D Δ)
    (ha : a.ArityOk D) (hb : b.ArityOk D) (h : BC.Subtype D Δ_d Ξ Α a b) :
    BC.Subtype D Δ Γ (Α.image (Option.map (BC.LftVar.rename σ.lft))) (a.subst σ)
      (b.subst σ) := by
  obtain ⟨T_d, αs, τs, hok, he, hi⟩ :=
    exists_exact_adapter hD B Α [a, b] hm hbound hvars hwf
  have hs := BC.Subtype.substDecl (T_d := T_d) (αs := αs) (ρs := τs) hD h Γ hok ha hb
  rw [hi, ← he a (by simp), ← he b (by simp)] at hs
  exact hs

theorem forgettable_subst {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {Α : BC.LftSet} {inside : Bool} {a : BC.Value}
    (hD : D.WellFormed) (B : Finset String)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hbound : ∀ x, BC.TyVarForget Δ_d x → x ∈ B)
    (hvars : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy x))
    (hwf : ∀ x, BC.TyVarForget Δ_d x → (σ.applyTy x).WellFormed D Δ)
    (ha : a.ArityOk D) (h : BC.Forgettable D Δ_d Ξ Α inside a) :
    BC.Forgettable D Δ Γ (Α.image (Option.map (BC.LftVar.rename σ.lft))) inside
      (a.subst σ) := by
  obtain ⟨T_d, αs, τs, hok, he, hi⟩ :=
    exists_exact_adapter hD B Α [a] hm hbound hvars hwf
  have hs := BC.Forgettable.substDecl (T_d := T_d) (αs := αs) (ρs := τs) hD h Γ hok ha
  rw [hi, ← he a (by simp)] at hs
  exact hs

theorem compat_subst {D : BC.DeclCtx} {σ : BC.Subst} {a b : BC.Value}
    (hD : D.WellFormed) (ha : a.ArityOk D) (h : BC.Compat D a b) :
    BC.Compat D (a.subst σ) (b.subst σ) := by
  let F := a.allLifetimes ∪ b.allLifetimes
  let B := a.typeVars ∪ b.typeVars
  have he₀ : a.subst σ = a.substDecl (finiteDecl F B) (finiteArgs F σ)
      (B.toList.map σ.applyTy) :=
    subst_eq_substDecl_of_support a
      (fun _ ha => finiteDecl_lftArg (Finset.mem_union_left _ ha))
      (fun _ ha => finiteDecl_tyArg (Finset.mem_union_left _ ha))
  have he₁ : b.subst σ = b.substDecl (finiteDecl F B) (finiteArgs F σ)
      (B.toList.map σ.applyTy) :=
    subst_eq_substDecl_of_support b
      (fun _ hb => finiteDecl_lftArg (Finset.mem_union_right _ hb))
      (fun _ hb => finiteDecl_tyArg (Finset.mem_union_right _ hb))
  rw [he₀, he₁]
  exact BC.Compat.substDecl hD h ha

/-- Shared subtyping transports along a total substitution. It is stated with
the same hypotheses as `subtype_subst`. -/
theorem sharedSubtype_subst {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {a b : BC.Value}
    (hD : D.WellFormed) (B : Finset String)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hbound : ∀ x, BC.TyVarForget Δ_d x → x ∈ B)
    (hvars : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy x))
    (hwf : ∀ x, BC.TyVarForget Δ_d x → (σ.applyTy x).WellFormed D Δ)
    (ha : a.ArityOk D) (hb : b.ArityOk D) (h : BC.SharedSubtype D Δ_d Ξ a b) :
    BC.SharedSubtype D Δ Γ (a.subst σ) (b.subst σ) := by
  obtain ⟨T_d, αs, τs, hok, he, _⟩ :=
    exists_exact_adapter hD B ∅ [a, b] hm hbound hvars hwf
  have hs := BC.SharedSubtype.substDecl (T_d := T_d) (αs := αs) (ρs := τs) hD h Γ hok ha hb
  rw [← he a (by simp), ← he b (by simp)] at hs
  exact hs

private theorem exists_value_adapter (σ : BC.Subst) (vs : List BC.Value)
    (αs : List (Option BC.LftVar)) :
    ∃ S βs υs,
      (∀ v ∈ vs, v.subst σ = v.substDecl S βs υs) ∧
      αs.map (S.substLftVar βs) = αs.map (Option.map (BC.LftVar.rename σ.lft)) := by
  classical
  let F := vs.toFinset.biUnion BC.Value.allLifetimes ∪
    αs.toFinset.biUnion BC.LftVar.freeLifetimes
  let B := vs.toFinset.biUnion BC.Value.typeVars
  let βs := finiteArgs F σ
  let υs := B.toList.map σ.applyTy
  have he : ∀ v ∈ vs, v.subst σ = v.substDecl (finiteDecl F B) βs υs := by
    intro v hv
    exact subst_eq_substDecl_of_support v
      (fun _ ha => finiteDecl_lftArg (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, ha⟩)))
      (fun _ ha => finiteDecl_tyArg
        (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, ha⟩))
  refine ⟨finiteDecl F B, βs, υs, he, ?_⟩
  apply List.map_congr_left
  intro α ha
  exact finiteDecl_substLftVar (fun _ hb => Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨α, List.mem_toFinset.mpr ha, hb⟩))

/-- Constructor instantiation commutes exactly with total body substitution,
including field bottom metadata and actual type arguments. -/
theorem fieldTypes_subst {D : BC.DeclCtx} {σ : BC.Subst} {T : String}
    {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hlen : T_d.typeVars.length ≤ τs.length) :
    (T_d.fieldTypes n αs τs).map (BC.Value.subst σ) =
      T_d.fieldTypes n (αs.map (Option.map (BC.LftVar.rename σ.lft)))
        (τs.map (BC.Value.subst σ)) := by
  obtain ⟨S, βs, υs, he, hl⟩ := exists_value_adapter σ (T_d.fieldTypes n αs τs ++ τs) αs
  have hv : τs.map (BC.Value.subst σ) = τs.map (BC.Value.substDecl S βs υs) :=
    List.map_congr_left (fun v hv => he v (List.mem_append_right _ hv))
  have hf : (T_d.fieldTypes n αs τs).map (BC.Value.subst σ) =
      (T_d.fieldTypes n αs τs).map (BC.Value.substDecl S βs υs) :=
    List.map_congr_left (fun v hv => he v (List.mem_append_left _ hv))
  rw [hf, BC.TypeDecl.fieldTypes_substDecl hD hd hlen, hl, ← hv]

theorem substDecl_subst {σ : BC.Subst} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value} {τ : BC.Value}
    (hlen : T_d.typeVars.length ≤ τs.length) (hscope : τ.typeVars ⊆ T_d.boundTypeVars) :
    (τ.substDecl T_d αs τs).subst σ =
      τ.substDecl T_d (αs.map (Option.map (BC.LftVar.rename σ.lft)))
        (τs.map (BC.Value.subst σ)) := by
  obtain ⟨S, βs, υs, he, hl⟩ := exists_value_adapter σ (τ.substDecl T_d αs τs :: τs) αs
  have hv : τs.map (BC.Value.subst σ) = τs.map (BC.Value.substDecl S βs υs) :=
    List.map_congr_left (fun v hv => he v (List.mem_cons_of_mem _ hv))
  rw [he _ (List.mem_cons_self ..), BC.Value.substituteDecl_comp hlen hscope, hl, ← hv]

/-- A substitution only depends on its lifetime renaming and on the types it
    assigns to the type variables of the substituted type. -/
theorem subst_congr_ty {σ σ' : BC.Subst} (hl : σ.lft = σ'.lft) {v : BC.Value}
    (ht : ∀ a ∈ v.typeVars, σ.ty a = σ'.ty a) : v.subst σ = v.subst σ' := by
  have hσ := subst_eq_substDecl_of_support (σ := σ)
    (T_d := finiteDecl v.allLifetimes v.typeVars) (αs := finiteArgs v.allLifetimes σ)
    (τs := v.typeVars.toList.map σ.applyTy) v (fun _ ha => finiteDecl_lftArg ha)
    (fun _ ha => finiteDecl_tyArg ha)
  have hσ' := subst_eq_substDecl_of_support (σ := σ')
    (T_d := finiteDecl v.allLifetimes v.typeVars) (αs := finiteArgs v.allLifetimes σ')
    (τs := v.typeVars.toList.map σ'.applyTy) v (fun _ ha => finiteDecl_lftArg ha)
    (fun _ ha => finiteDecl_tyArg ha)
  have hargs : finiteArgs v.allLifetimes σ = finiteArgs v.allLifetimes σ' := by
    simp only [finiteArgs, BC.Subst.applyLft, hl]
  have htys : v.typeVars.toList.map σ.applyTy = v.typeVars.toList.map σ'.applyTy :=
    List.map_congr_left (fun a ha => ht a (Finset.mem_toList.mp ha))
  rw [hσ, hσ', hargs, htys]

private theorem typeVars_mem_names {D : BC.DeclCtx} {δ : BC.TyVarCtx} {τ : BC.Value}
    (hw : τ.WellFormedRec D δ) : ∀ a ∈ τ.typeVars, a ∈ δ.names := by
  induction τ using BC.Value.induct with
  | lit l => simp [BC.Value.typeVars]
  | symbolic s l => simp [BC.Value.typeVars]
  | var a =>
      intro b hb
      rw [BC.Value.typeVars, Finset.mem_singleton] at hb
      subst hb
      exact BC.Value.WellFormedRec.var_iff.mp hw
  | tuple ts ih =>
      rw [BC.Value.typeVars]
      exact (forall_foldl_union _ _ _ _).mpr ⟨by simp, fun x hx => ih x hx
        (BC.Value.WellFormedRec.tuple_iff.mp hw x hx)⟩
  | ifThenElse s l r ihl ihr =>
      obtain ⟨-, hl, hr⟩ := BC.Value.WellFormedRec.ifThenElse_iff.mp hw
      intro a ha
      rw [BC.Value.typeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact ihl hl a ha
      · exact ihr hr a ha
  | mutBorrow α p c ihp ihc =>
      obtain ⟨-, hp, hc⟩ := BC.Value.WellFormedRec.mutBorrow_iff.mp hw
      intro a ha
      rw [BC.Value.typeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact ihp hp a ha
      · exact ihc hc a ha
  | resLoan α p c β f ihp ihc ihf =>
      obtain ⟨-, -, hp, hc, hf⟩ := BC.Value.WellFormedRec.resLoan_iff.mp hw
      intro a ha
      rw [BC.Value.typeVars, Finset.mem_union, Finset.mem_union] at ha
      rcases ha with (ha | ha) | ha
      · exact ihp hp a ha
      · exact ihc hc a ha
      · exact ihf hf a ha
  | resBorrow α p β f ihp ihf =>
      obtain ⟨-, hp, hf⟩ := BC.Value.WellFormedRec.resBorrow_iff.mp hw
      intro a ha
      rw [BC.Value.typeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact ihp hp a ha
      · exact ihf hf a ha
  | shrBorrow α t ih | mutLoan α t ih | shrLoan α t ih | box t ih | bot t ih =>
      rw [BC.Value.typeVars]
      rw [BC.Value.WellFormedRec] at hw
      exact ih hw
  | adt T αs ts ih =>
      obtain ⟨-, hargs⟩ := BC.Value.WellFormedRec.adt_iff.mp hw
      rw [BC.Value.typeVars]
      exact (forall_foldl_union _ _ _ _).mpr ⟨by simp, fun x hx => ih x hx (hargs x hx)⟩
  | cons T n ts vs iht ihv =>
      obtain ⟨hwargs, -, hwfields⟩ := BC.Value.WellFormedRec.cons_iff.mp hw
      intro a ha
      rw [BC.Value.typeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact (forall_foldl_union _ _ _ _).mpr
          ⟨by simp, fun x hx => iht x hx (hwargs x hx)⟩ a ha
      · exact (forall_foldl_union _ _ _ _).mpr
          ⟨by simp, fun x hx => ihv x hx (hwfields x hx)⟩ a ha
  | fnPtr n C ts t ihs ih =>
      obtain ⟨hts, ht⟩ := BC.Value.WellFormedRec.fnPtr_iff.mp hw
      intro a ha
      rw [BC.Value.typeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact (forall_foldl_union _ _ _ _).mpr
          ⟨by simp, fun x hx => ihs x hx (hts x hx)⟩ a ha
      · exact ih ht a ha

theorem value_subst_wellFormedRec {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : BC.Subst)
    (hσ : ∀ a ∈ δ.names, (σ.applyTy a).WellFormedRec D δ')
    {τ : BC.Value} (hw : τ.WellFormedRec D δ) : (τ.subst σ).WellFormedRec D δ' := by
  induction τ using BC.Value.induct generalizing σ with
  | symbolic s l => simp [BC.Value.subst]
  | ifThenElse s left right ihl ihr =>
      obtain ⟨hc, hl, hr⟩ := BC.Value.WellFormedRec.ifThenElse_iff.mp hw
      rw [BC.Value.subst]
      exact BC.Value.WellFormedRec.ifThenElse_iff.mpr
        ⟨compat_subst hD hl.arityOk hc, ihl σ hσ hl, ihr σ hσ hr⟩
  | lit l => simp [BC.Value.subst]
  | var a =>
      rw [BC.Value.subst]
      exact hσ a (BC.Value.WellFormedRec.var_iff.mp hw)
  | fnPtr n C ts t ihs ih =>
      obtain ⟨hts, ht⟩ := BC.Value.WellFormedRec.fnPtr_iff.mp hw
      have hσ' : ∀ a ∈ δ.names, (σ.shift.applyTy a).WellFormedRec D δ' :=
        fun a ha => BC.Value.WellFormedRec.shiftLft hD (σ.applyTy a) 0 (hσ a ha)
      rw [BC.Value.subst]
      refine BC.Value.WellFormedRec.fnPtr_iff.mpr ⟨fun u hu => ?_, ih σ.shift hσ' ht⟩
      obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hu
      exact ihs w hw' σ.shift hσ' (hts w hw')
  | tuple ts ih =>
      simp only [BC.Value.subst, BC.Value.WellFormedRec.tuple_iff]
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact ih u hu σ hσ ((BC.Value.WellFormedRec.tuple_iff.mp hw) u hu)
  | mutBorrow α p c ihp ihc =>
      obtain ⟨hc, hp, hwc⟩ := BC.Value.WellFormedRec.mutBorrow_iff.mp hw
      rw [BC.Value.subst]
      exact BC.Value.WellFormedRec.mutBorrow_iff.mpr
        ⟨compat_subst hD hp.arityOk hc, ihp σ hσ hp, ihc σ hσ hwc⟩
  | resLoan α p c β f ihp ihc ihf =>
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := BC.Value.WellFormedRec.resLoan_iff.mp hw
      rw [BC.Value.subst]
      exact BC.Value.WellFormedRec.resLoan_iff.mpr
        ⟨compat_subst hD hp.arityOk hpc, compat_subst hD hp.arityOk hpf,
          ihp σ hσ hp, ihc σ hσ hc, ihf σ hσ hf⟩
  | resBorrow α p β f ihp ihf =>
      obtain ⟨hpf, hp, hf⟩ := BC.Value.WellFormedRec.resBorrow_iff.mp hw
      rw [BC.Value.subst]
      exact BC.Value.WellFormedRec.resBorrow_iff.mpr
        ⟨compat_subst hD hp.arityOk hpf, ihp σ hσ hp, ihf σ hσ hf⟩
  | shrBorrow α t ih | mutLoan α t ih | shrLoan α t ih | box t ih | bot t ih =>
      rw [BC.Value.subst, BC.Value.WellFormedRec]
      rw [BC.Value.WellFormedRec] at hw
      exact ih σ hσ hw
  | adt T αs ts ih =>
      obtain ⟨⟨Td, hd, hα, hτ⟩, hargs⟩ := BC.Value.WellFormedRec.adt_iff.mp hw
      rw [BC.Value.subst]
      refine BC.Value.WellFormedRec.adt_iff.mpr
        ⟨⟨Td, hd, by simpa only [List.length_map] using hα,
          by simpa only [List.length_map] using hτ⟩, ?_⟩
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact ih u hu σ hσ (hargs u hu)
  | cons T n ts vs iht ihv =>
      obtain ⟨hwargs, ⟨Td, hd, hτ, hn, hlen, hfields⟩, hwfields⟩ :=
        BC.Value.WellFormedRec.cons_iff.mp hw
      have hwargs' : ∀ t ∈ ts.map (BC.Value.subst σ), t.WellFormedRec D δ' := by
        intro t ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact iht u hu σ hσ (hwargs u hu)
      have he := fieldTypes_subst (σ := σ) (n := n)
        (αs := List.replicate Td.lifetimes.length none) (τs := ts)
        hD hd (Nat.le_of_eq hτ)
      simp only [List.map_replicate, Option.map_none] at he
      rw [BC.Value.subst]
      refine BC.Value.WellFormedRec.cons_iff.mpr
        ⟨hwargs', ⟨Td, hd, by simpa only [List.length_map] using hτ, hn, ?_, ?_⟩, ?_⟩
      · rw [← he, List.length_map, List.length_map]
        exact hlen
      · rw [← he]
        intro i hi hi'
        simp only [List.length_map] at hi hi'
        simp only [List.getElem_map]
        have hc := hfields i hi hi'
        have hf := (BC.Compat.wellFormedRec_iff hD hc).mpr (hwfields _ (List.getElem_mem hi'))
        exact compat_subst hD hf.arityOk hc
      · intro t ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact ihv u hu σ hσ (hwfields u hu)

theorem value_subst_wellFormed {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : BC.Subst)
    (hσ : ∀ a ∈ δ.names, (σ.applyTy a).WellFormed D δ')
    {τ : BC.Value} (hw : τ.WellFormed D δ) : (τ.subst σ).WellFormed D δ' := by
  classical
  refine ⟨?_, value_subst_wellFormedRec hD σ (fun a ha => (hσ a ha).2) hw.2⟩
  rw [subst_eq_substDecl_of_support (T_d := finiteDecl τ.allLifetimes τ.typeVars)
    (αs := finiteArgs τ.allLifetimes σ) (τs := τ.typeVars.toList.map σ.applyTy) τ
    (fun _ ha => finiteDecl_lftArg ha) (fun _ ha => finiteDecl_tyArg ha)]
  refine BC.Value.LC_substDecl τ [] _ _ hw.1 finiteArgs_lc ?_
  refine BC.Values.LC_iff.mpr ?_
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  exact (hσ a (typeVars_mem_names hw.2 a (Finset.mem_toList.mp ha))).1

/-- `value_subst_wellFormed` outside the layout annotations. -/
theorem value_subst_wellFormedV {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : BC.Subst)
    (hσ : ∀ a ∈ δ.names, (σ.applyTy a).WellFormedV D δ')
    {τ : BC.Value} (hw : τ.WellFormedV D δ) : (τ.subst σ).WellFormedV D δ' := by
  classical
  refine ⟨?_, value_subst_wellFormedRec hD σ (fun a ha => (hσ a ha).2) hw.2⟩
  rw [subst_eq_substDecl_of_support (T_d := finiteDecl τ.allLifetimes τ.typeVars)
    (αs := finiteArgs τ.allLifetimes σ) (τs := τ.typeVars.toList.map σ.applyTy) τ
    (fun _ ha => finiteDecl_lftArg ha) (fun _ ha => finiteDecl_tyArg ha)]
  refine BC.Value.LCv_substDecl τ [] _ _ hw.1 finiteArgs_lc ?_
  refine BC.Values.LCv_iff.mpr ?_
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  exact (hσ a (typeVars_mem_names hw.2 a (Finset.mem_toList.mp ha))).1

/-- A substitution preserving full well-formedness preserves it outside the
    layout annotations too: it is determined by its images of type variables. -/
theorem subst_wellFormedV_of_full {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx}
    (hD : D.WellFormed) {σ : BC.Subst}
    (hwf : ∀ υ : BC.Value, υ.WellFormed D δ → (υ.subst σ).WellFormed D δ')
    (υ : BC.Value) (hw : υ.WellFormedV D δ) : (υ.subst σ).WellFormedV D δ' := by
  refine value_subst_wellFormedV hD σ (fun a ha => ?_) hw
  have h := hwf (.var a) ⟨trivial, BC.Value.WellFormedRec.var_iff.mpr ha⟩
  simpa only [BC.Value.subst, BC.Subst.applyTy] using h.toV

/-- A substitution preserving full well-formedness preserves recursive
    well-formedness: it is determined by its images of type variables. -/
theorem subst_wellFormedRec_of_full {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx}
    (hD : D.WellFormed) {σ : BC.Subst}
    (hwf : ∀ υ : BC.Value, υ.WellFormed D δ → (υ.subst σ).WellFormed D δ')
    (υ : BC.Value) (hw : υ.WellFormedRec D δ) : (υ.subst σ).WellFormedRec D δ' := by
  refine value_subst_wellFormedRec hD σ (fun a ha => ?_) hw
  have h := hwf (.var a) ⟨trivial, BC.Value.WellFormedRec.var_iff.mpr ha⟩
  simpa only [BC.Value.subst, BC.Subst.applyTy] using h.toRec

end BorrowCheck.LLBCA.Call

end
