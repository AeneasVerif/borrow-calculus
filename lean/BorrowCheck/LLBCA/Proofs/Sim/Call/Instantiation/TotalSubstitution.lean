module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyEndContext
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.BC.Proofs.HR.WellFormedVOps
public import BorrowCheck.Tactics.TypesClosed
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- On a renaming substitution, `σ(ℓ^?)` renames the free lifetime (unapplied form, for
    rewriting under `List.map`). -/
theorem _root_.BorrowCheck.BC.RenSubst.lftVar_subst_eq (σ : BC.RenSubst) :
    BC.LftVar.subst (σ : BC.Subst) = Option.map (BC.LftVar.rename σ.lft) :=
  funext fun α => by rw [BC.RenSubst.lftVar_subst]; rfl

private noncomputable def finiteDecl (F : Finset Lifetime) (B : Finset String) : BC.TypeDecl :=
  { name := ""
    lifetimes := F.toList.map (fun α => ⟨α, .invariant⟩)
    typeVars := B.toList.map (fun a => ⟨a, .invariant⟩)
    constructors := []
    move := none
    copy := none
    forget := []
    call := []
    lifetimeConstraints := ∅ }

/-- The lifetime arguments of `finiteDecl F B` that rename along `σ`. -/
private noncomputable def finiteArgsL (F : Finset Lifetime) (σ : BC.RenSubst) :
    List (Option Lifetime) :=
  F.toList.map (fun β => some (σ.applyLft β))

/-- `finiteArgsL`, as lifetimes of types. -/
private noncomputable abbrev finiteArgs (F : Finset Lifetime) (σ : BC.RenSubst) :
    List (Option BC.LftVar) :=
  (finiteArgsL F σ).map BC.LftVar.ofOpt

/-- Instantiating at mapped arguments maps the instantiated argument. -/
private theorem lftArg_map {L L' : Type} {T_d : BC.TypeDecl} {f : Option L → Option L'}
    (hf : f none = none) (αs : List (Option L)) (α : Lifetime) :
    T_d.lftArg (αs.map f) α = f (T_d.lftArg αs α) := by
  unfold BC.TypeDecl.lftArg
  cases T_d.lifetimes.findIdx? (fun b => b.name = α) with
  | none => exact hf.symm
  | some i =>
      simp only [List.getElem?_map]
      cases αs[i]? with
      | none => exact hf.symm
      | some a => rfl

private theorem finiteDecl_lftArgL {F : Finset Lifetime} {B : Finset String} {σ : BC.RenSubst}
    {α : Lifetime} (ha : α ∈ F) :
    (finiteDecl F B).lftArg (finiteArgsL F σ) α = some (σ.applyLft α) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha)
  have hn : ((finiteDecl F B).lifetimes.map BC.LftBinder.name).Nodup := by
    simpa [finiteDecl, Function.comp_def] using Finset.nodup_toList F
  have hi' : i < (finiteDecl F B).lifetimes.length := by simpa [finiteDecl] using hi
  have hl := BC.TypeDecl.lftArg_getElem (αs := finiteArgsL F σ) hn hi'
  simpa [finiteDecl, finiteArgsL, List.getElem?_eq_getElem hi] using hl

private theorem finiteDecl_lftArg {F : Finset Lifetime} {B : Finset String} {σ : BC.RenSubst}
    {α : Lifetime} (ha : α ∈ F) :
    (finiteDecl F B).lftArg (finiteArgs F σ) α = some (.free (σ.applyLft α)) := by
  rw [lftArg_map rfl, finiteDecl_lftArgL ha]
  rfl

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

private theorem finiteArgs_lc {F : Finset Lifetime} {σ : BC.RenSubst} :
    ∀ α ∈ finiteArgs F σ, BC.LftVar.ClosedIn [] α := by
  intro α hα
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hα
  exact BC.LftVar.LC_ofOpt _ _

/-- On a lifetime of a type whose free part is in `F`, the declaration
    substitution of `finiteDecl F B` is the renaming along `σ`. -/
private theorem finiteDecl_substLftVar {F : Finset Lifetime} {B : Finset String}
    {σ : BC.RenSubst} {α : Option BC.LftVar} (ha : BC.LftVar.freeLifetimes α ⊆ F) :
    (finiteDecl F B).substLftVar (finiteArgs F σ) α = α.map (BC.LftVar.rename σ.lft) := by
  rcases α with _ | (a | b)
  · rfl
  · exact finiteDecl_lftArg (ha (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))
  · rfl

private theorem finiteDecl_tyArg {F : Finset Lifetime} {B : Finset String} {σ : BC.RenSubst}
    {a : String} (ha : a ∈ B) :
    (finiteDecl F B).tyArg (B.toList.map σ.applyTy) a = some (σ.applyTy a) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha)
  have hn : ((finiteDecl F B).typeVars.map BC.TyVarBinder.name).Nodup := by
    simpa [finiteDecl, Function.comp_def] using Finset.nodup_toList B
  have hi' : i < (finiteDecl F B).typeVars.length := by simpa [finiteDecl] using hi
  have ht := BC.TypeDecl.tyArg_getElem (τs := B.toList.map σ.applyTy) hn hi'
  simpa [finiteDecl, List.getElem?_eq_getElem hi] using ht

private theorem finiteDecl_lftSubstOk {F : Finset Lifetime} {B : Finset String}
    {σ : BC.RenSubst} {Ξ Γ : BC.LftCtx}
    (hsupport : Ξ.live ⊆ F)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ) :
    BC.LftSubstOk (finiteDecl F B) (finiteArgsL F σ) Ξ Γ := by
  have hd : ∀ {α : Option Lifetime}, BC.LftDead Ξ α →
      BC.LftDead Γ (α.bind ((finiteDecl F B).lftArg (finiteArgsL F σ))) := by
    intro α ha
    cases ha with
    | emptyDead hα =>
        subst hα
        exact .emptyDead rfl
    | @dead α hα hn =>
        subst hα
        simp only [Option.bind_some]
        by_cases ha : α ∈ F
        · rw [finiteDecl_lftArgL ha]
          exact hm.dead (.dead rfl hn)
        · rw [finiteDecl_lftArg_none ha]
          exact .emptyDead rfl
  refine ⟨?_, hd⟩
  intro α β hl
  induction hl with
  | refl he =>
      exact .reflOld (congrArg (·.bind ((finiteDecl F B).lftArg (finiteArgsL F σ))) he)
  | @assum α β hc =>
      simp only [Option.bind_some,
        finiteDecl_lftArgL (hsupport (Ξ.liveValid ⟨α, β⟩ hc).1),
        finiteDecl_lftArgL (hsupport (Ξ.liveValid ⟨α, β⟩ hc).2)]
      exact hm.le (.assum hc)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe ha => exact .deadLe (hd ha)

private theorem exists_value_adapter (σ : BC.RenSubst) (vs : List BC.Ty)
    (αs : List (Option BC.LftVar)) :
    ∃ S, ∃ βs : List (Option Lifetime), ∃ υs,
      (∀ v ∈ vs, v.subst σ = v.substDecl S (βs.map BC.LftVar.ofOpt) υs) ∧
      αs.map (S.substLftVar (βs.map BC.LftVar.ofOpt)) =
        αs.map (Option.map (BC.LftVar.rename σ.lft)) := by
  classical
  let F := vs.toFinset.biUnion BC.Ty.fullLifetimes ∪
    αs.toFinset.biUnion BC.LftVar.freeLifetimes
  let B := vs.toFinset.biUnion BC.Ty.allTypeVars
  let βs := finiteArgsL F σ
  let υs := B.toList.map σ.applyTy
  have he : ∀ v ∈ vs, v.subst σ = v.substDecl (finiteDecl F B) (βs.map BC.LftVar.ofOpt) υs := by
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
theorem fieldTypes_subst {D : BC.DeclCtx} {σ : BC.RenSubst} {T : String}
    {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hlen : T_d.typeVars.length ≤ τs.length) :
    (T_d.fieldTypes n αs τs).map (BC.Ty.subst σ) =
      T_d.fieldTypes n (αs.map (Option.map σ.lft)) (τs.map (BC.Ty.subst σ)) := by
  obtain ⟨S, βs, υs, he, hl⟩ :=
    exists_value_adapter σ (T_d.fieldTypes n αs τs ++ τs) (αs.map BC.LftVar.ofOpt)
  have hv : τs.map (BC.Ty.subst σ) = τs.map (BC.Ty.substDecl S (βs.map BC.LftVar.ofOpt) υs) :=
    List.map_congr_left (fun v hv => he v (List.mem_append_right _ hv))
  have hf : (T_d.fieldTypes n αs τs).map (BC.Ty.subst σ) =
      (T_d.fieldTypes n αs τs).map (BC.Ty.substDecl S (βs.map BC.LftVar.ofOpt) υs) :=
    List.map_congr_left (fun v hv => he v (List.mem_append_left _ hv))
  have hlL : αs.map (fun b => b.bind (S.lftArg βs)) = αs.map (Option.map σ.lft) := by
    rw [BC.TypeDecl.map_substLftVar_ofOpt] at hl
    have hl' : (αs.map (fun b => b.bind (S.lftArg βs))).map BC.LftVar.ofOpt =
        (αs.map (Option.map σ.lft)).map BC.LftVar.ofOpt := by
      rw [hl, List.map_map, List.map_map]
      exact List.map_congr_left fun a _ => BC.LftVar.map_rename_ofOpt σ.lft a
    exact List.map_injective_iff.mpr (fun _ _ h => BC.LftVar.ofOpt_inj.mp h) hl'
  rw [hf, BC.TypeDecl.fieldTypes_substDecl hD hd hlen, hlL, ← hv]

theorem substDecl_subst {σ : BC.RenSubst} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {τs : List BC.Ty} {τ : BC.Ty}
    (hlen : T_d.typeVars.length ≤ τs.length) (hscope : τ.allTypeVars ⊆ T_d.boundTypeVars) :
    (τ.substDecl T_d αs τs).subst σ =
      τ.substDecl T_d (αs.map (Option.map (BC.LftVar.rename σ.lft)))
        (τs.map (BC.Ty.subst σ)) := by
  obtain ⟨S, βs, υs, he, hl⟩ := exists_value_adapter σ (τ.substDecl T_d αs τs :: τs) αs
  have hv : τs.map (BC.Ty.subst σ) =
      τs.map (BC.Ty.substDecl S (βs.map BC.LftVar.ofOpt) υs) :=
    List.map_congr_left (fun v hv => he v (List.mem_cons_of_mem _ hv))
  rw [he _ (List.mem_cons_self ..), BC.Ty.substituteDecl_comp hlen hscope, hl, ← hv]

/-- A substitution only depends on its lifetime renaming and on the types it
    assigns to the type variables of the substituted type. -/
theorem subst_congr_ty {σ σ' : BC.RenSubst} (hl : σ.lft = σ'.lft) {v : BC.Ty}
    (ht : ∀ a ∈ v.allTypeVars, σ.ty a = σ'.ty a) : v.subst σ = v.subst σ' := by
  have hσ := subst_eq_substDecl_of_support (σ := σ)
    (T_d := finiteDecl v.fullLifetimes v.allTypeVars) (αs := finiteArgs v.fullLifetimes σ)
    (τs := v.allTypeVars.toList.map σ.applyTy) v (fun _ ha => finiteDecl_lftArg ha)
    (fun _ ha => finiteDecl_tyArg ha)
  have hσ' := subst_eq_substDecl_of_support (σ := σ')
    (T_d := finiteDecl v.fullLifetimes v.allTypeVars) (αs := finiteArgs v.fullLifetimes σ')
    (τs := v.allTypeVars.toList.map σ'.applyTy) v (fun _ ha => finiteDecl_lftArg ha)
    (fun _ ha => finiteDecl_tyArg ha)
  have hargs : finiteArgs v.fullLifetimes σ = finiteArgs v.fullLifetimes σ' := by
    simp only [finiteArgs, finiteArgsL, BC.RenSubst.applyLft, hl]
  have htys : v.allTypeVars.toList.map σ.applyTy = v.allTypeVars.toList.map σ'.applyTy :=
    List.map_congr_left (fun a ha => ht a (Finset.mem_toList.mp ha))
  rw [hσ, hσ', hargs, htys]

/-- A substitution only depends on its renaming of the lifetimes of the
    substituted type and on the types it assigns to its type variables. -/
theorem subst_congr {σ σ' : BC.RenSubst} {v : BC.Ty}
    (hl : ∀ x ∈ v.fullLifetimes, σ.lft x = σ'.lft x)
    (ht : ∀ a ∈ v.allTypeVars, σ.ty a = σ'.ty a) : v.subst σ = v.subst σ' := by
  have hσ := subst_eq_substDecl_of_support (σ := σ)
    (T_d := finiteDecl v.fullLifetimes v.allTypeVars) (αs := finiteArgs v.fullLifetimes σ)
    (τs := v.allTypeVars.toList.map σ.applyTy) v (fun _ ha => finiteDecl_lftArg ha)
    (fun _ ha => finiteDecl_tyArg ha)
  have hσ' := subst_eq_substDecl_of_support (σ := σ')
    (T_d := finiteDecl v.fullLifetimes v.allTypeVars) (αs := finiteArgs v.fullLifetimes σ')
    (τs := v.allTypeVars.toList.map σ'.applyTy) v (fun _ ha => finiteDecl_lftArg ha)
    (fun _ ha => finiteDecl_tyArg ha)
  have hargs : finiteArgs v.fullLifetimes σ = finiteArgs v.fullLifetimes σ' := by
    simp only [finiteArgs, finiteArgsL, BC.RenSubst.applyLft]
    congr 1
    exact List.map_congr_left fun x hx => by rw [hl x (Finset.mem_toList.mp hx)]
  have htys : v.allTypeVars.toList.map σ.applyTy = v.allTypeVars.toList.map σ'.applyTy :=
    List.map_congr_left (fun a ha => ht a (Finset.mem_toList.mp ha))
  rw [hσ, hσ', hargs, htys]

theorem typeVars_mem_names {D : BC.DeclCtx} {δ : BC.TyVarCtx} {τ : BC.Ty}
    (hw : τ.WellFormedL D δ) : ∀ a ∈ τ.allTypeVars, a ∈ δ.names := by
  induction τ using BC.Ty.induct_open with
  | lit l => simp [BC.Ty.allTypeVars]
  | symbolic s l => simp [BC.Ty.allTypeVars]
  | var a =>
      intro b hb
      rw [BC.Ty.allTypeVars, Finset.mem_singleton] at hb
      subst hb
      exact BC.Ty.WellFormedL.var_iff.mp hw
  | tuple ts ih =>
      rw [BC.Ty.allTypeVars]
      exact (forall_foldl_union _ _ _ _).mpr ⟨by simp, fun x hx => ih x hx
        (BC.Ty.WellFormedL.tuple_iff.mp hw x hx)⟩
  | ifThenElse s l r ihl ihr =>
      obtain ⟨-, hl, hr⟩ := BC.Ty.WellFormedL.ifThenElse_iff.mp hw
      intro a ha
      rw [BC.Ty.allTypeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact ihl hl a ha
      · exact ihr hr a ha
  | mutBorrow α p c ihp ihc =>
      obtain ⟨-, hp, hc⟩ := BC.Ty.WellFormedL.mutBorrow_iff.mp hw
      intro a ha
      rw [BC.Ty.allTypeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact ihp hp a ha
      · exact ihc hc a ha
  | resLoan α p c β f ihp ihc ihf =>
      obtain ⟨-, -, hp, hc, hf⟩ := BC.Ty.WellFormedL.resLoan_iff.mp hw
      intro a ha
      rw [BC.Ty.allTypeVars, Finset.mem_union, Finset.mem_union] at ha
      rcases ha with (ha | ha) | ha
      · exact ihp hp a ha
      · exact ihc hc a ha
      · exact ihf hf a ha
  | resBorrow α p β f ihp ihf =>
      obtain ⟨-, hp, hf⟩ := BC.Ty.WellFormedL.resBorrow_iff.mp hw
      intro a ha
      rw [BC.Ty.allTypeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact ihp hp a ha
      · exact ihf hf a ha
  | shrBorrow α t ih | mutLoan α t ih | shrLoan α t ih | box t ih | bot t ih =>
      rw [BC.Ty.allTypeVars]
      rw [BC.Ty.WellFormedL] at hw
      exact ih hw
  | adt T αs ts ih =>
      obtain ⟨-, hargs⟩ := BC.Ty.WellFormedL.adt_iff.mp hw
      rw [BC.Ty.allTypeVars]
      exact (forall_foldl_union _ _ _ _).mpr ⟨by simp, fun x hx => ih x hx (hargs x hx)⟩
  | cons T n ts vs iht ihv =>
      obtain ⟨hwargs, -, hwfields⟩ := BC.Ty.WellFormedL.cons_iff.mp hw
      intro a ha
      rw [BC.Ty.allTypeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact (forall_foldl_union _ _ _ _).mpr
          ⟨by simp, fun x hx => iht x hx (hwargs x hx)⟩ a ha
      · exact (forall_foldl_union _ _ _ _).mpr
          ⟨by simp, fun x hx => ihv x hx (hwfields x hx)⟩ a ha
  | variants T ts V iht ihV =>
      obtain ⟨hwargs, -, hwfields⟩ := BC.Ty.WellFormedL.variants_iff.mp hw
      intro a ha
      rcases BC.Ty.mem_allTypeVars_variants.mp ha with ha | ⟨υs, hυs, υ, hυ, ha⟩
      · exact (forall_foldl_union _ _ _ _).mpr
          ⟨by simp, fun x hx => iht x hx (hwargs x hx)⟩ a ha
      · exact ihV υs hυs υ hυ (hwfields υs hυs υ hυ) a ha
  | fnPtr n C ts t _ _ ihopen =>
      obtain ⟨βs, -, -, hts, ht⟩ := BC.Ty.WellFormedL.fnPtr_iff.mp hw
      obtain ⟨ihs, ih⟩ := ihopen 0 (βs.map some)
      intro a ha
      rw [BC.Ty.allTypeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · refine (forall_foldl_union _ _ _ _).mpr ⟨by simp, fun x hx => ?_⟩ a ha
        rw [← BC.Ty.allTypeVars_openLft (βs.map some) x 0]
        exact ihs x hx (hts x hx)
      · rw [← BC.Ty.allTypeVars_openLft (βs.map some) t 0] at ha
        exact ih ht a ha

/- The adapter covers every source-live name and every literal endpoint/index
name. Erasure outside it is confined to the auxiliary substitution derivation;
the observable values and index are exactly the total substitution. Its type
arguments are the images of the forgettable variables and of the variables of
the given values, all well formed in the target context. -/
private theorem exists_exact_adapter {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx}
    {Ξ Γ : BC.LftCtx} {σ : BC.RenSubst} (B : Finset String) (Α : BC.LftSet)
    (vs : List BC.Ty)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hbound : ∀ a, BC.TyVarForget Δ_d a → a ∈ B)
    (hnamesB : ∀ a ∈ Δ_d.names, a ∈ B)
    (hvars : ∀ a, BC.TyVarForget Δ_d a →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy a))
    (hwf : ∀ a, BC.TyVarForget Δ_d a → (σ.applyTy a).WellFormed D Δ)
    (hσ : ∀ a ∈ Δ_d.names, (σ.applyTy a).WellFormed D Δ)
    (hwV : ∀ v ∈ vs, ∀ a ∈ v.allTypeVars, (σ.applyTy a).WellFormed D Δ) :
    ∃ T_d αs τs,
      BC.SubstOk D Δ Δ_d T_d αs τs Ξ Γ ∧
      (∀ v ∈ vs, v.subst σ = v.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) ∧
      Α.image (·.bind (T_d.lftArg αs)) = Α.image (Option.map σ.applyLft) := by
  classical
  let F := Ξ.live ∪ Α.biUnion (fun γ => γ.toList.toFinset) ∪
    vs.toFinset.biUnion BC.Ty.fullLifetimes
  let B' := B.filter (fun a => BC.TyVarForget Δ_d a ∨ a ∈ Δ_d.names) ∪
    vs.toFinset.biUnion BC.Ty.allTypeVars
  have hsupport : Ξ.live ⊆ F :=
    fun _ ha => Finset.mem_union_left _ (Finset.mem_union_left _ ha)
  have hFV : ∀ v ∈ vs, v.fullLifetimes ⊆ F := by
    intro v hv α ha
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, ha⟩)
  have hBV : ∀ v ∈ vs, v.allTypeVars ⊆ B' := by
    intro v hv a ha
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, ha⟩)
  refine ⟨finiteDecl F B', finiteArgsL F σ, B'.toList.map σ.applyTy, ?_, ?_, ?_⟩
  · refine ⟨finiteDecl_lftSubstOk hsupport hm, fun a ha => ?_, ?_, ?_, fun a ha => ?_⟩
    · rw [finiteDecl_tyArg (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hbound a ha, Or.inl ha⟩))]
      exact hvars a ha
    · simp [finiteDecl]
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      rcases Finset.mem_union.mp (Finset.mem_toList.mp hx) with hx | hx
      · rcases (Finset.mem_filter.mp hx).2 with hxf | hxn
        · exact hwf x hxf
        · exact hσ x hxn
      · obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.mp hx
        exact hwV w (List.mem_toFinset.mp hw) x hxw
    · left
      have hmem : a ∈ B' := Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hnamesB a ha, Or.inr ha⟩)
      simpa [finiteDecl, BC.TypeDecl.boundTypeVars, Function.comp_def] using hmem
  · intro v hv
    exact subst_eq_substDecl_of_support v
      (fun _ ha => finiteDecl_lftArg (hFV v hv ha))
      (fun _ ha => finiteDecl_tyArg (hBV v hv ha))
  · apply Finset.image_congr
    intro γ hγ
    cases γ with
    | none => rfl
    | some a =>
        exact finiteDecl_lftArgL (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨some a, hγ, by simp⟩)))

/-- The image of every variable of a value well formed in `Δ_d` is well formed,
    when `σ` maps the names of `Δ_d` to well-formed types. -/
private theorem pair_typeVars_wellFormed {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx}
    {σ : BC.RenSubst} {a b : BC.Ty}
    (hσ : ∀ x ∈ Δ_d.names, (σ.applyTy x).WellFormed D Δ)
    (ha : a.WellFormedLayout D Δ_d) (hb : b.WellFormedLayout D Δ_d) :
    ∀ v ∈ [a, b], ∀ x ∈ v.allTypeVars, (σ.applyTy x).WellFormed D Δ := by
  intro v hv x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact hσ x (typeVars_mem_names ha.toL x hx)
  · exact hσ x (typeVars_mem_names hb.toL x hx)

/-- Reuse declaration substitution without erasing any lifetime or type
variable in either actual endpoint, including bottom metadata. The endpoints
are well formed in the source context, whose names `σ` maps to well-formed
types. -/
theorem subtype_subst {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.RenSubst} {Α : BC.LftSet} {a b : BC.Ty}
    (hD : D.WellFormed) (B : Finset String)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hbound : ∀ x, BC.TyVarForget Δ_d x → x ∈ B)
    (hnamesB : ∀ x ∈ Δ_d.names, x ∈ B)
    (hvars : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy x))
    (hwf : ∀ x, BC.TyVarForget Δ_d x → (σ.applyTy x).WellFormed D Δ)
    (hσ : ∀ x ∈ Δ_d.names, (σ.applyTy x).WellFormed D Δ)
    (ha : a.WellFormedLayout D Δ_d)
    (h : BC.Subtype D Δ_d Ξ Α a b) :
    BC.Subtype D Δ Γ (Α.image (Option.map σ.applyLft)) (a.subst σ)
      (b.subst σ) := by
  have hb := (h.wellFormedLayout_iff hD).mp ha
  obtain ⟨T_d, αs, τs, hok, he, hi⟩ :=
    exists_exact_adapter (Δ := Δ) (D := D) B Α [a, b] hm hbound hnamesB hvars hwf hσ
      (pair_typeVars_wellFormed hσ ha hb)
  have hs := BC.Subtype.substDeclCS (T_d := T_d) (αs := αs) (ρs := τs) hD h Γ hok
    ha.toWF (h.wf_fwd hD ha.toWF)
  rw [hi, ← he a (by simp), ← he b (by simp)] at hs
  exact hs

theorem forgettable_subst {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.RenSubst} {Α : BC.LftSet} {inside : Bool} {a : BC.Ty}
    (hD : D.WellFormed) (B : Finset String)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hbound : ∀ x, BC.TyVarForget Δ_d x → x ∈ B)
    (hnamesB : ∀ x ∈ Δ_d.names, x ∈ B)
    (hvars : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy x))
    (hwf : ∀ x, BC.TyVarForget Δ_d x → (σ.applyTy x).WellFormed D Δ)
    (hσ : ∀ x ∈ Δ_d.names, (σ.applyTy x).WellFormed D Δ)
    (ha : a.WellFormedLayout D Δ_d)
    (h : BC.Forgettable D Δ_d Ξ Α inside a) :
    BC.Forgettable D Δ Γ (Α.image (Option.map σ.applyLft)) inside
      (a.subst σ) := by
  obtain ⟨T_d, αs, τs, hok, he, hi⟩ :=
    exists_exact_adapter (Δ := Δ) (D := D) B Α [a, a] hm hbound hnamesB hvars hwf hσ
      (pair_typeVars_wellFormed hσ ha ha)
  have hs := BC.Forgettable.substDeclCS (T_d := T_d) (αs := αs) (ρs := τs) hD h Γ hok
    ha.toWF
  rw [hi, ← he a (by simp)] at hs
  exact hs

/-- Shared subtyping transports along a total substitution. It is stated with
the same hypotheses as `subtype_subst`. -/
theorem sharedSubtype_subst {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.RenSubst} {a b : BC.Ty}
    (hD : D.WellFormed) (B : Finset String)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hbound : ∀ x, BC.TyVarForget Δ_d x → x ∈ B)
    (hnamesB : ∀ x ∈ Δ_d.names, x ∈ B)
    (hvars : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy x))
    (hwf : ∀ x, BC.TyVarForget Δ_d x → (σ.applyTy x).WellFormed D Δ)
    (hσ : ∀ x ∈ Δ_d.names, (σ.applyTy x).WellFormed D Δ)
    (ha : a.WellFormedLayout D Δ_d) (h : BC.SharedSubtype D Δ_d Ξ a b) :
    BC.SharedSubtype D Δ Γ (a.subst σ) (b.subst σ) := by
  have hb := (h.wellFormedLayout_iff hD).mp ha
  obtain ⟨T_d, αs, τs, hok, he, _⟩ :=
    exists_exact_adapter (Δ := Δ) (D := D) B ∅ [a, b] hm hbound hnamesB hvars hwf hσ
      (pair_typeVars_wellFormed hσ ha hb)
  have hs := BC.SharedSubtype.substDecl (T_d := T_d) (αs := αs) (ρs := τs) hD h Γ hok ha hb
  rw [← he a (by simp), ← he b (by simp)] at hs
  exact hs


/-- A substitution whose types are closed is unchanged under a binder. -/
theorem _root_.BorrowCheck.BC.RenSubst.shift_eq_of_LC {σ : BC.RenSubst}
    (hσ : ∀ a, (σ.ty a).ClosedIn []) : σ.shift = σ := by
  rcases σ with ⟨l, t⟩
  simp only [BC.RenSubst.shift, BC.RenSubst.mk.injEq, true_and]
  funext a
  exact BC.Ty.shiftLft_of_LC (t a) [] 0 (hσ a) (Nat.zero_le _)

/-- Opening a binder commutes with a substitution whose types are closed. -/
theorem _root_.BorrowCheck.BC.Ty.subst_openLft {σ : BC.RenSubst}
    (hσ : ∀ a, (σ.ty a).ClosedIn []) (βs : List (Option Lifetime)) (τ : BC.Ty) :
    ∀ k, (τ.open βs k).subst σ = (τ.subst σ).open (βs.map (·.map σ.lft)) k := by
  have hsh := BC.RenSubst.shift_eq_of_LC hσ
  have happ : σ.applyLft = σ.lft := rfl
  apply BC.Ty.rec
    (motive_1 := fun τ => ∀ k,
      (τ.open βs k).subst σ = (τ.subst σ).open (βs.map (·.map σ.lft)) k)
    (motive_2 := fun τs => ∀ k,
      (τs.map (BC.Ty.open βs k)).map (BC.Ty.subst σ) =
        (τs.map (BC.Ty.subst σ)).map (BC.Ty.open (βs.map (·.map σ.lft)) k))
    (motive_3 := fun V => ∀ k,
      (V.map (Option.map (List.map (BC.Ty.open βs k)))).map
          (Option.map (List.map (BC.Ty.subst σ))) =
        (V.map (Option.map (List.map (BC.Ty.subst σ)))).map
          (Option.map (List.map (BC.Ty.open (βs.map (·.map σ.lft)) k))))
    (motive_4 := fun υs? => ∀ k,
      (υs?.map (List.map (BC.Ty.open βs k))).map (List.map (BC.Ty.subst σ)) =
        (υs?.map (List.map (BC.Ty.subst σ))).map
          (List.map (BC.Ty.open (βs.map (·.map σ.lft)) k)))
    (t := τ)
  case lit | symbolic => intros; simp only [BC.Ty.open, BC.Ty.subst]
  case var =>
    intro a k
    simp only [BC.Ty.open, BC.Ty.subst]
    exact (BC.Ty.openLft_of_LC _ _ [] k (hσ a) (Nat.zero_le _)).symm
  case tuple =>
    intro τs ih k
    simp only [BC.Ty.open, BC.Ty.subst, ih k]
  case mutBorrow =>
    intro α p q ihp ihq k
    simp only [BC.Ty.open, BC.Ty.subst, ihp k, ihq k, BC.RenSubst.lftVar_subst, happ,
      BC.LftVar.openLft_rename]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih k
    simp only [BC.Ty.open, BC.Ty.subst, ih k, BC.RenSubst.lftVar_subst, happ,
      BC.LftVar.openLft_rename]
  case box | bot =>
    intros
    rename_i ih k
    simp only [BC.Ty.open, BC.Ty.subst, ih k]
  case resBorrow =>
    intro α p β f ihp ihf k
    simp only [BC.Ty.open, BC.Ty.subst, ihp k, ihf k, BC.RenSubst.lftVar_subst, happ,
      BC.LftVar.openLft_rename]
  case resLoan =>
    intro α p q β f ihp ihq ihf k
    simp only [BC.Ty.open, BC.Ty.subst, ihp k, ihq k, ihf k,
      BC.RenSubst.lftVar_subst, happ,
      BC.LftVar.openLft_rename]
  case adt =>
    intro T αs τs ih k
    simp only [BC.Ty.open, BC.Ty.subst, ih k, List.map_map, Function.comp_def,
      BC.RenSubst.lftVar_subst, happ,
      BC.LftVar.openLft_rename]
  case cons =>
    intro T n τs υs ih ihυ k
    simp only [BC.Ty.open, BC.Ty.subst, ih k, ihυ k]
  case fnPtr =>
    intro n C τs τ ihs ih k
    simp only [BC.Ty.open, BC.Ty.subst, BC.RenSubst.coe_shift, hsh, ihs (k + 1), ih (k + 1),
      BC.RenSubst.lftVar_subst, happ,
      BC.LftVarConstraint.openLft_rename]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ k
    simp only [BC.Ty.open, BC.Ty.subst, ih₀ k, ih₁ k]
  case variants =>
    intro T τs V ih ihV k
    simp only [BC.Ty.open_variants, BC.Ty.subst_variants, ih k, ihV k]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs k
    simp only [List.map_cons, ih k, ihs k]
  case nil => intros; rfl
  case cons =>
    intro υs? V ih ihs k
    simp only [List.map_cons, ih k, ihs k]
  case none => intros; rfl
  case some =>
    intro υs ih k
    simp only [Option.map_some, ih k]

end BorrowCheck.LLBCA.Call

namespace BorrowCheck.BC

/-- A substitution renames the lifetimes, then instantiates the type variables. -/
theorem Ty.subst_eq_substLifetimes_ty (τ : Ty) :
    ∀ σ : RenSubst, τ.subst σ = (τ.substLifetimes σ.lft).subst (⟨id, σ.ty⟩ : RenSubst) := by
  have happ : ∀ σ : RenSubst, σ.applyLft = σ.lft := fun _ => rfl
  induction τ using Ty.induct with
  | lit => intro σ; simp only [Ty.subst, Ty.substLifetimes]
  | var => intro σ; simp only [Ty.subst, Ty.substLifetimes]; rfl
  | symbolic => intro σ; simp only [Ty.subst, Ty.substLifetimes]
  | tuple τs ih =>
      intro σ
      simp only [Ty.subst, Ty.substLifetimes, List.map_map]
      congr 1
      exact List.map_congr_left (fun τ hτ => ih τ hτ σ)
  | mutBorrow α p c ihp ihc =>
      intro σ
      simp only [Ty.subst, Ty.substLifetimes, ihp σ, ihc σ, RenSubst.lftVar_subst, happ,
        Option.map_map, LftVar.rename_id_fun, Function.id_comp]
  | shrBorrow α τ ih =>
      intro σ
      simp only [Ty.subst, Ty.substLifetimes, ih σ, RenSubst.lftVar_subst, happ,
        Option.map_map, LftVar.rename_id_fun, Function.id_comp]
  | mutLoan α τ ih =>
      intro σ
      simp only [Ty.subst, Ty.substLifetimes, ih σ, RenSubst.lftVar_subst, happ,
        Option.map_map, LftVar.rename_id_fun, Function.id_comp]
  | shrLoan α τ ih =>
      intro σ
      simp only [Ty.subst, Ty.substLifetimes, ih σ, RenSubst.lftVar_subst, happ,
        Option.map_map, LftVar.rename_id_fun, Function.id_comp]
  | resLoan α p c β f ihp ihc ihf =>
      intro σ
      simp only [Ty.subst, Ty.substLifetimes, ihp σ, ihc σ, ihf σ, RenSubst.lftVar_subst,
        happ, Option.map_map, LftVar.rename_id_fun, Function.id_comp]
  | resBorrow α p β f ihp ihf =>
      intro σ
      simp only [Ty.subst, Ty.substLifetimes, ihp σ, ihf σ, RenSubst.lftVar_subst, happ,
        Option.map_map, LftVar.rename_id_fun, Function.id_comp]
  | box τ ih => intro σ; simp only [Ty.subst, Ty.substLifetimes, ih σ]
  | bot τ ih => intro σ; simp only [Ty.subst, Ty.substLifetimes, ih σ]
  | adt T αs τs ih =>
      intro σ
      simp only [Ty.subst, Ty.substLifetimes, List.map_map, Function.comp_def,
        RenSubst.lftVar_subst, happ, Option.map_map, LftVar.rename_id_fun]
      congr 1
      · exact List.map_congr_left (fun α _ => by rw [RenSubst.lftVar_subst, happ]; rfl)
      · exact List.map_congr_left (fun τ hτ => ih τ hτ σ)
  | cons T n τs υs iht ihυ =>
      intro σ
      simp only [Ty.subst, Ty.substLifetimes, List.map_map]
      congr 1
      · exact List.map_congr_left (fun τ hτ => iht τ hτ σ)
      · exact List.map_congr_left (fun υ hυ => ihυ υ hυ σ)
  | fnPtr n C τs τ ihs ih =>
      intro σ
      simp only [Ty.subst, Ty.substLifetimes, List.map_map, Function.comp_def,
        RenSubst.coe_shift, RenSubst.lftVar_subst, happ, Option.map_map, LftVar.rename_id_fun]
      congr 1
      · exact List.map_congr_left (fun τ' hτ' => ihs τ' hτ' σ.shift)
      · exact ih σ.shift
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro σ
      simp only [Ty.subst, Ty.substLifetimes, ih₀ σ, ih₁ σ]
  | variants T τs V ihτ ihV =>
      intro σ
      rw [Ty.subst_variants, Ty.substLifetimes_variants, Ty.subst_variants,
        Variants.map_optMap_map]
      simp only [List.map_map, Ty.variants.injEq, true_and]
      constructor
      · exact List.map_congr_left (fun τ hτ => ihτ τ hτ σ)
      · apply Variants.map_optMap_congr
        intro υs hυs
        exact List.map_congr_left (fun υ hυ => ihV υs hυs υ hυ σ)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA.Call

/-- Renaming lifetimes keeps optional lifetime variables closed. -/
private theorem lftVar_closedIn_rename (f : Lifetime → Lifetime) {A : List Nat}
    {a : Option BC.LftVar} (h : BC.LftVar.ClosedIn A a) :
    BC.LftVar.ClosedIn A (a.map (BC.LftVar.rename f)) := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · exact h
  · exact h
  · exact h

private theorem map_ofOpt_rename' (f : Lifetime → Lifetime) (αs : List (Option Lifetime)) :
    (αs.map BC.LftVar.ofOpt).map (fun α => α.map (BC.LftVar.rename f)) =
      (αs.map (Option.map f)).map BC.LftVar.ofOpt := by
  simp only [List.map_map]
  exact List.map_congr_left fun a _ => BC.LftVar.map_rename_ofOpt f a

/-- `compat_subst` for a substitution whose types are all closed: opening a
    function-pointer binder then commutes with the substitution. -/
private theorem compat_subst_closed {D : BC.DeclCtx} {σ : BC.RenSubst}
    (hD : D.WellFormed) (hσc : ∀ x, (σ.ty x).ClosedIn [])
    {a b : BC.Ty} (h : BC.Compat D a b) (ha : a.ArityOk D) :
    BC.Compat D (a.subst σ) (b.subst σ) := by
  have hsh := BC.RenSubst.shift_eq_of_LC hσc
  have hfun : BC.LftVar.subst (σ : BC.Subst) = Option.map (BC.LftVar.rename σ.lft) :=
    funext fun α => by rw [BC.RenSubst.lftVar_subst]; rfl
  have hopen : ∀ (γs : List Lifetime) (t : BC.Ty),
      (t.subst σ).open ((γs.map σ.lft).map some) = (t.open (γs.map some)).subst σ := by
    intro γs t
    have hβ : (γs.map some).map (·.map σ.lft) = (γs.map σ.lft).map some := by
      simp only [List.map_map, Function.comp_def, Option.map_some]
    rw [BC.Ty.subst_openLft hσc (γs.map some) t 0, hβ]
  have hCl : ∀ (γs : List Lifetime) (C : List BC.LftVarConstraint),
      BC.LftVarConstraint.Closed (BC.LftVarConstraint.open (γs.map some) 0 C) →
      BC.LftVarConstraint.Closed (BC.LftVarConstraint.open ((γs.map σ.lft).map some) 0
        (C.map (fun c => ⟨c.shorter.map (BC.LftVar.rename σ.lft),
          c.longer.map (BC.LftVar.rename σ.lft)⟩))) := by
    intro γs C hC
    have hβ : (γs.map some).map (·.map σ.lft) = (γs.map σ.lft).map some := by
      simp only [List.map_map, Function.comp_def, Option.map_some]
    have hmap := BC.LftVarConstraint.openLft_rename σ.lft 0 (γs.map some) C
    rw [hβ] at hmap
    rw [← hmap]
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact ⟨lftVar_closedIn_rename _ (hC c₀ hc₀).1, lftVar_closedIn_rename _ (hC c₀ hc₀).2⟩
  have hl : ∀ α : Option Lifetime,
      (α >>= fun x => pure (BC.LftVar.free x)).map (BC.LftVar.rename σ.lft) =
        (α.map σ.lft >>= fun x => pure (BC.LftVar.free x)) := by
    intro α
    cases α with
    | none => rfl
    | some α => rfl
  revert ha
  induction h with
  | refl hv => subst hv; intro _; exact .refl
  | literalValue hv₀ hv₁ =>
      subst hv₀; subst hv₁
      intro _
      simp only [BC.Ty.subst, BC.Literal.Val.toType]
      exact .literalValue rfl rfl
  | symbolic hv _ ih =>
      subst hv
      intro ha
      simp only [BC.Ty.subst]
      exact .symbolic rfl (by simpa only [BC.Ty.subst] using ih ha)
  | ifThenElse hv _ _ ih₀ ih₁ =>
      subst hv
      intro ha
      simp only [BC.Ty.subst]
      exact .ifThenElse rfl (ih₀ ha.1) (ih₁ ha.2)
  | symm hsym ih => intro ha; exact .symm (ih ((BC.Compat.arityOk_iff hD hsym).mpr ha))
  | trans h₀ _ ih₀ ih₁ =>
      intro ha
      exact .trans (ih₀ ha) (ih₁ ((BC.Compat.arityOk_iff hD h₀).mp ha))
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [BC.Ty.subst]
      exact .tuple rfl rfl (by simpa using hlen)
        (fun i hi => by
          simp only [List.getElem_map]
          exact ih i (by simpa using hi) (ha.get i (by simpa using hi)))
  | mutBorrow hv₀ hv₁ _ _ ihp ihc =>
      subst hv₀; subst hv₁; intro ha
      simp only [BC.Ty.subst, hfun, hl]
      exact .mutBorrow rfl rfl (ihp ha.1) (ihc ha.2)
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [BC.Ty.subst, hfun, hl]
      exact .shrBorrow rfl rfl (ih ha)
  | box hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [BC.Ty.subst]
      exact .box rfl rfl (ih ha)
  | mutLoan hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [BC.Ty.subst, hfun, hl]
      exact .mutLoan rfl (ih ha)
  | shrLoan hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [BC.Ty.subst, hfun, hl]
      exact .shrLoan rfl (ih ha)
  | resLoan hv₀ _ _ _ ihpc ihcf ih =>
      subst hv₀
      intro ha
      simp only [BC.Ty.subst, hfun, hl]
      exact .resLoan rfl (ihpc ha.1) (ihcf ha.2.1) (ih ha.2.1)
  | resBorrow hv₀ _ ih =>
      subst hv₀
      intro ha
      simp only [BC.Ty.subst, hfun, hl]
      exact .resBorrow rfl (by simpa only [BC.Ty.subst, hfun, hl] using ih ⟨ha.2, ha.1⟩)
  | bot hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [BC.Ty.subst]
      exact .bot rfl (ih ha)
  | @adt _ _ T αs αs' _ _ hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [BC.Ty.subst, hfun, map_ofOpt_rename']
      obtain ⟨_, _, _, hargs⟩ := ha
      exact .adt rfl rfl (by simpa using hlenα) (by simpa using hlen)
        (fun j hj => by
          simp only [List.getElem_map]
          exact ih j (by simpa using hj) (hargs.get j (by simpa using hj)))
  | @consAdt _ _ T U_d n as' ts ts' υs τf
      hv₀ hv₁ hd hlenα hlenArgs hargs hn hf hlenυ _ ihargs ih harity =>
      subst hv₀; subst hv₁; subst hf
      intro ha
      simp only [BC.Ty.subst, hfun, map_ofOpt_rename']
      obtain ⟨U_d', hd', hlenSource, hargsSource, hfieldsSource⟩ := ha
      have heq := hd.unique hd'
      subst U_d'
      have hlenτ : U_d.typeVars.length ≤ ts'.length := by omega
      refine .consAdtOld (τf := (U_d.fieldTypes n as' ts').map (BC.Ty.subst σ)) rfl rfl hd
        (by simpa using hlenα) (by simpa using hlenArgs) ?_ hn ?_ ?_ ?_ (by simpa using harity)
      · intro j hj
        simp only [List.getElem_map]
        exact ihargs j (by simpa using hj) (hargsSource.get j (by simpa using hj))
      · exact (fieldTypes_subst hD hd hlenτ).symm
      · simpa using hlenυ
      · intro k hk
        simp only [List.getElem_map]
        exact ih k (by simpa using hk) (hfieldsSource.get k (by simpa using hk))
  | @variantsAdt _ _ T U_d as' ts ts' V σ' hv₀ hv₁ hd hlenα hlenτ harity _ hV hne hf hlenυ _ ihargs
      ih =>
      subst hv₀; subst hv₁; subst hf
      intro ha
      rw [BC.Ty.subst_variants]
      simp only [BC.Ty.subst, hfun, map_ofOpt_rename']
      obtain ⟨U_d', hd', -, hargsSource, hVSource⟩ := ha
      obtain rfl := hd.unique hd'
      have hlenτ' : U_d.typeVars.length ≤ ts'.length := by omega
      refine .variantsAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
        (by simpa using harity) ?_ (by simpa using hV)
        (BC.Variants.exists_ne_none_map_optMap hne) rfl ?_ ?_
      · intro j hj
        simp only [List.getElem_map]
        exact ihargs j (by simpa using hj) (hargsSource.get j (by simpa using hj))
      · intro n υs h
        obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlenυ n υs₀ h₀
      · intro n υs h k hk hk'
        obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h
        simp only [List.getElem_map]
        have hfield : (BC.Ty.subst (U_d.substParams as' ts') (U_d.ctor n).fields[k]).subst σ =
            BC.Ty.subst (U_d.substParams (as'.map (Option.map σ.lft)) (ts'.map (BC.Ty.subst σ)))
              (U_d.ctor n).fields[k] := by
          have hft := congrArg (fun l => l[k]?)
            (fieldTypes_subst (σ := σ) (n := n) (αs := as') hD hd hlenτ')
          simpa [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.getElem?_map, hk'] using hft
        rw [← hfield]
        exact ih n υs₀ h₀ k (by simpa using hk) hk'
          ((BC.Variants.ArityOk_iff.mp hVSource υs₀ (BC.Variants.lookup_mem h₀)).get k
            (by simpa using hk))
  | @fnPtr _ _ n n' C C' τs₀ τs₀' τ₀ τ₀' γs γs' hv₀ hv₁ hγ hγ' hlen hC hC' _ _ ihs ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [BC.Ty.subst, hfun, BC.RenSubst.coe_shift, hsh]
      refine .fnPtr (γs := γs.map σ.lft) (γs' := γs'.map σ.lft) rfl rfl (by simpa using hγ)
        (by simpa using hγ') (by simpa using hlen) (hCl γs C hC) (hCl γs' C' hC')
        (fun k hk => ?_) ?_
      · simp only [List.getElem_map]
        rw [hopen, hopen]
        exact ihs k (by simpa using hk)
          ((BC.Ty.ArityOk.openLft_iff _ _ 0).mpr (ha.1.get k (by simpa using hk)))
      · rw [hopen, hopen]
        exact ih ((BC.Ty.ArityOk.openLft_iff _ _ 0).mpr ha.2)

/-- `σ` restricted to the names `N`: the identity on every other type variable. -/
noncomputable def restrictSubst (σ : BC.RenSubst) (N : Set String) : BC.RenSubst := by
  classical
  exact { lft := σ.lft, ty := fun x => if x ∈ N then σ.ty x else .var x }

theorem restrictSubst_closed {σ : BC.RenSubst} {N : Set String}
    (hσ : ∀ x ∈ N, (σ.ty x).ClosedIn []) : ∀ x, ((restrictSubst σ N).ty x).ClosedIn [] := by
  classical
  intro x
  by_cases hx : x ∈ N
  · simp only [restrictSubst, if_pos hx]; exact hσ x hx
  · simp only [restrictSubst, if_neg hx, BC.Ty.ClosedIn]

theorem subst_restrictSubst {σ : BC.RenSubst} {N : Set String} {v : BC.Ty}
    (hv : ∀ x ∈ v.allTypeVars, x ∈ N) : v.subst (restrictSubst σ N) = v.subst σ := by
  classical
  refine subst_congr_ty (σ := restrictSubst σ N) (σ' := σ) rfl fun x hx => ?_
  simp only [restrictSubst, if_pos (hv x hx)]

/-- Compatibility transports along a total substitution whose types at the
    variables of both endpoints are closed. (Without closedness the statement
    fails: opening a function-pointer binder also opens the dangling indices
    of a substituted type.) -/
theorem compat_subst {D : BC.DeclCtx} {σ : BC.RenSubst} {a b : BC.Ty}
    (hD : D.WellFormed) (hσ : ∀ x ∈ a.allTypeVars ∪ b.allTypeVars, (σ.ty x).ClosedIn [])
    (ha : a.ArityOk D) (h : BC.Compat D a b) :
    BC.Compat D (a.subst σ) (b.subst σ) := by
  let N : Set String := {x | x ∈ a.allTypeVars ∪ b.allTypeVars}
  rw [← subst_restrictSubst (σ := σ) (N := N) (v := a)
      (fun x hx => Finset.mem_union_left _ hx),
    ← subst_restrictSubst (σ := σ) (N := N) (v := b)
      (fun x hx => Finset.mem_union_right _ hx)]
  exact compat_subst_closed hD (restrictSubst_closed hσ) h ha

/-- `compat_subst` between values well formed in `δ`, for a substitution
    closed on the names of `δ`. -/
theorem compat_subst_wfl {D : BC.DeclCtx} {δ : BC.TyVarCtx} {σ : BC.RenSubst} {a b : BC.Ty}
    (hD : D.WellFormed) (hσ : ∀ x ∈ δ.names, (σ.ty x).ClosedIn [])
    (ha : a.WellFormedL D δ) (hb : b.WellFormedL D δ) (h : BC.Compat D a b) :
    BC.Compat D (a.subst σ) (b.subst σ) := by
  refine compat_subst hD (fun x hx => hσ x ?_) ha.arityOk h
  rcases Finset.mem_union.mp hx with hx | hx
  · exact typeVars_mem_names ha x hx
  · exact typeVars_mem_names hb x hx

/-- A substitution mapping every well-formed type of `δ` to a well-formed type
    is closed on the names of `δ`. -/
theorem substClosed_of_wellFormed {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx} {σ : BC.RenSubst}
    (hσ : ∀ τ : BC.Ty, τ.WellFormed D δ → (τ.subst σ).WellFormed D δ') :
    ∀ x ∈ δ.names, (σ.ty x).ClosedIn [] :=
  fun x hx => by
    have h := (hσ (.var x) (BC.Ty.WellFormed.var_iff.mpr hx)).closed
    simpa only [BC.Ty.subst, BC.Ty.Closed, BC.RenSubst.toSubst_ty,
      BC.RenSubst.applyTy] using h

/-- `compat_subst` for a substitution whose types are all closed. -/
theorem compat_subst_of_closed {D : BC.DeclCtx} {σ : BC.RenSubst} {a b : BC.Ty}
    (hD : D.WellFormed) (hσ : ∀ x, (σ.ty x).ClosedIn [])
    (ha : a.ArityOk D) (h : BC.Compat D a b) :
    BC.Compat D (a.subst σ) (b.subst σ) :=
  compat_subst_closed hD hσ h ha

/-- `value_subst_wellFormedLayout` for a substitution whose types are all closed. -/
private theorem value_subst_wellFormedLayout_closed {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : BC.RenSubst) (hσc : ∀ a, (σ.ty a).ClosedIn [])
    (hσ : ∀ a ∈ δ.names, (σ.applyTy a).WellFormedLayout D δ')
    {τ : BC.Ty} (hw : τ.WellFormedLayout D δ) :
    (τ.subst σ).WellFormedLayout D δ' := by
  have hsh := BC.RenSubst.shift_eq_of_LC hσc
  have hopt : ∀ α : Option Lifetime,
      (BC.LftVar.ofOpt α).map (BC.LftVar.rename σ.lft) = BC.LftVar.ofOpt (α.map σ.lft) := by
    intro α
    cases α with
    | none => rfl
    | some a => rfl
  induction hw with
  | lit he => subst he; rw [BC.Ty.subst]; exact .lit rfl
  | var he ha => subst he; rw [BC.Ty.subst]; exact hσ _ ha
  | tuple he _ ih =>
      subst he
      rw [BC.Ty.subst]
      exact .tuple rfl fun t ht => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact ih u hu
  | @adt _ T αs τs T_d he hd hα hτ _ ih =>
      subst he
      rw [BC.Ty.subst]
      refine .adt (αs := αs.map (Option.map σ.lft)) (τs := τs.map (BC.Ty.subst σ)) (T_d := T_d) ?_ hd (by simpa using hα)
        (by simpa using hτ) fun t ht => ?_
      · simp only [BC.RenSubst.lftVar_subst_eq, List.map_map, Function.comp_def, hopt]
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact ih u hu
  | @cons _ T n τs υs T_d he hargs hd hτ hn hlen hcompat hfields iha ihf =>
      subst he
      rw [BC.Ty.subst]
      have hfe := fieldTypes_subst (σ := σ) (n := n) (αs := T_d.emptyLftArgs) (τs := τs)
        hD hd (Nat.le_of_eq hτ)
      have hempty : T_d.emptyLftArgs.map (Option.map σ.lft) = T_d.emptyLftArgs := by
        simp [BC.TypeDecl.emptyLftArgs]
      rw [hempty] at hfe
      refine .cons rfl (fun t ht => ?_) hd (by simpa using hτ) hn (by simpa using hlen) ?_
        (fun t ht => ?_)
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact iha u hu
      · intro k hk hk'
        have hk₀ : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length := by
          rw [← hfe] at hk; simpa using hk
        have hk₁ : k < υs.length := by simpa using hk'
        have hget : (T_d.fieldTypes n T_d.emptyLftArgs (τs.map (BC.Ty.subst σ)))[k] =
            ((T_d.fieldTypes n T_d.emptyLftArgs τs)[k]).subst σ := by
          simp only [← hfe, List.getElem_map]
        rw [hget, List.getElem_map]
        have hc := hcompat k hk₀ hk₁
        have hfc : (T_d.fieldTypes n T_d.emptyLftArgs τs)[k].Closed :=
          (hc.closed_iff hD).mpr ((hfields _ (List.getElem_mem hk₁)).closed _)
        exact compat_subst_of_closed hD hσc ((BC.Compat.wellFormedL_iff hD hc hfc).mpr
          (hfields _ (List.getElem_mem hk₁)).toL).arityOk hc
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact ihf u hu
  | @variants _ T τs V T_d he _ hd hτ hV hne hlenF hfields hus iha ihV =>
      subst he
      rw [BC.Ty.subst_variants]
      have hempty : T_d.emptyLftArgs.map (Option.map σ.lft) = T_d.emptyLftArgs := by
        simp [BC.TypeDecl.emptyLftArgs]
      refine .variants rfl (fun t ht => ?_) hd (by simpa using hτ) (by simpa using hV)
        (BC.Variants.exists_ne_none_map_optMap hne) ?_ ?_ ?_
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact iha u hu
      · intro n υs hn
        obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hn
        simpa using hlenF n υs₀ h₀
      · intro n υs hn k hk hk'
        obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hn
        simp only [List.getElem_map]
        have hfield : (BC.Ty.subst (T_d.substParams T_d.emptyLftArgs τs)
              (T_d.ctor n).fields[k]).subst σ =
            BC.Ty.subst (T_d.substParams T_d.emptyLftArgs (τs.map (BC.Ty.subst σ)))
              (T_d.ctor n).fields[k] := by
          have hft := congrArg (fun l => l[k]?)
            (fieldTypes_subst (σ := σ) (n := n) (αs := T_d.emptyLftArgs) (τs := τs) hD hd
              (Nat.le_of_eq hτ))
          rw [hempty] at hft
          simpa [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.getElem?_map, hk'] using hft
        rw [← hfield]
        have hk₁ : k < υs₀.length := by simpa using hk
        have hc := hfields n υs₀ h₀ k hk₁ hk'
        have hlay := hus υs₀ (BC.Variants.lookup_mem h₀) _ (List.getElem_mem hk₁)
        have hfc : (BC.Ty.subst (T_d.substParams T_d.emptyLftArgs τs)
            (T_d.ctor n).fields[k]).Closed := (hc.closed_iff hD).mpr (hlay.closed _)
        exact compat_subst_of_closed hD hσc ((BC.Compat.wellFormedL_iff hD hc hfc).mpr
          hlay.toL).arityOk hc
      · intro υs hυs υ hυ'
        obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.some_mem_map_optMap.mp hυs
        obtain ⟨υ₀, hυ₀, rfl⟩ := List.mem_map.mp hυ'
        exact ihV υs₀ h₀ υ₀ hυ₀
  | box he _ ih => subst he; rw [BC.Ty.subst]; exact .box rfl ih
  | @mutBorrow _ α τ_p τ_c he hc hp _ ihp ihc =>
      subst he
      rw [BC.Ty.subst]
      refine .mutBorrow (α := α.map σ.lft) ?_ (compat_subst_of_closed hD hσc hp.arityOk hc) ihp ihc
      simp only [BC.RenSubst.lftVar_subst_eq, BC.LftVar.monadLift_eq_ofOpt, hopt]
  | @shrBorrow _ α τ he _ ih =>
      subst he
      rw [BC.Ty.subst]
      refine .shrBorrow (α := α.map σ.lft) ?_ ih
      simp only [BC.RenSubst.lftVar_subst_eq, BC.LftVar.monadLift_eq_ofOpt, hopt]
  | @mutLoan _ α τ he _ ih =>
      subst he
      rw [BC.Ty.subst]
      refine .mutLoan (α := α.map σ.lft) ?_ ih
      simp only [BC.RenSubst.lftVar_subst_eq, BC.LftVar.monadLift_eq_ofOpt, hopt]
  | @shrLoan _ α τ he _ ih =>
      subst he
      rw [BC.Ty.subst]
      refine .shrLoan (α := α.map σ.lft) ?_ ih
      simp only [BC.RenSubst.lftVar_subst_eq, BC.LftVar.monadLift_eq_ofOpt, hopt]
  | @resBorrow _ α β τ_p τ_f he hc hp _ ihp ihf =>
      subst he
      rw [BC.Ty.subst]
      refine .resBorrow (α := α.map σ.lft) (β := β.map σ.lft) ?_
        (compat_subst_of_closed hD hσc hp.arityOk hc) ihp ihf
      simp only [BC.RenSubst.lftVar_subst_eq, BC.LftVar.monadLift_eq_ofOpt, hopt]
  | @resLoan _ α β τ_p τ_c τ_f he hpc hpf hp _ _ ihp ihc ihf =>
      subst he
      rw [BC.Ty.subst]
      refine .resLoan (α := α.map σ.lft) (β := β.map σ.lft) ?_
        (compat_subst_of_closed hD hσc hp.arityOk hpc) (compat_subst_of_closed hD hσc hp.arityOk hpf) ihp ihc ihf
      simp only [BC.RenSubst.lftVar_subst_eq, BC.LftVar.monadLift_eq_ofOpt, hopt]
  | bot he _ ih => subst he; rw [BC.Ty.subst]; exact .bot rfl ih
  | symbolic he => subst he; rw [BC.Ty.subst]; exact .symbolic rfl
  | ifThenElse he hc h₀ _ ih₀ ih₁ =>
      subst he
      rw [BC.Ty.subst]
      exact .ifThenElse rfl (compat_subst_of_closed hD hσc h₀.arityOk hc) ih₀ ih₁
  | @fnPtr _ n C τs τ βs he hlen hC _ _ ihs ih =>
      subst he
      rw [BC.Ty.subst]
      have hβ : (βs.map some).map (·.map σ.lft) = (βs.map σ.lft).map some := by
        simp only [List.map_map, Function.comp_def, Option.map_some]
      have hopen : ∀ t : BC.Ty, (t.subst σ).open ((βs.map σ.lft).map some) =
          (t.open (βs.map some)).subst σ := by
        intro t
        rw [BC.Ty.subst_openLft hσc (βs.map some) t 0, hβ]
      simp only [BC.RenSubst.lftVar_subst_eq, BC.RenSubst.coe_shift, hsh]
      refine .fnPtr (C := C.map (fun c => ⟨c.shorter.map (BC.LftVar.rename σ.lft),
          c.longer.map (BC.LftVar.rename σ.lft)⟩)) (τs := τs.map (BC.Ty.subst σ))
        (τ := τ.subst σ) (βs := βs.map σ.lft) rfl (by simpa using hlen) ?_ (fun t ht => ?_) ?_
      · have hmap := BC.LftVarConstraint.openLft_rename σ.lft 0 (βs.map some) C
        rw [hβ] at hmap
        rw [← hmap]
        intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        exact ⟨lftVar_closedIn_rename _ (hC c₀ hc₀).1, lftVar_closedIn_rename _ (hC c₀ hc₀).2⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        rw [hopen]
        exact ihs u hu
      · rw [hopen]
        exact ih

/-- Total substitution preserves well-formed layouts. -/
theorem value_subst_wellFormedLayout {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : BC.RenSubst)
    (hσ : ∀ a ∈ δ.names, (σ.applyTy a).WellFormedLayout D δ')
    {τ : BC.Ty} (hw : τ.WellFormedLayout D δ) : (τ.subst σ).WellFormedLayout D δ' := by
  classical
  -- restrict `σ` to the declared type variables: its types are then all closed
  let σ' : BC.RenSubst := ⟨σ.lft, fun a => if a ∈ δ.names then σ.ty a else .var a⟩
  have hσ'c : ∀ a, (σ'.ty a).ClosedIn [] := by
    intro a
    by_cases ha : a ∈ δ.names
    · simp only [σ', if_pos ha]
      exact (hσ a ha).closed _
    · simp only [σ', if_neg ha]
      simp [BC.Ty.ClosedIn]
  have hσ'w : ∀ a ∈ δ.names, (σ'.applyTy a).WellFormedLayout D δ' := by
    intro a ha
    simp only [BC.RenSubst.applyTy, σ', if_pos ha]
    exact hσ a ha
  have heq : τ.subst σ = τ.subst σ' :=
    subst_congr_ty (σ := σ) (σ' := σ') (v := τ) rfl (fun a ha => by
      show σ.ty a = if a ∈ δ.names then σ.ty a else .var a
      rw [if_pos (typeVars_mem_names hw.toL a ha)])
  rw [heq]
  exact value_subst_wellFormedLayout_closed hD σ' hσ'c hσ'w hw

/-- Total substitution preserves well-formedness. -/
theorem value_subst_wellFormed {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : BC.RenSubst)
    (hσ : ∀ a ∈ δ.names, (σ.applyTy a).WellFormed D δ')
    {τ : BC.Ty} (hw : τ.WellFormed D δ) : (τ.subst σ).WellFormed D δ' :=
  (value_subst_wellFormedLayout hD σ (fun a ha => (hσ a ha).toLayout) hw.toLayout).toWF

/-- A substitution preserving full well-formedness preserves its split form. -/
theorem subst_wellFormedV_of_full {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx}
    {σ : BC.Subst}
    (hwf : ∀ υ : BC.Ty, υ.WellFormed D δ → (υ.subst σ).WellFormed D δ')
    (υ : BC.Ty) (hw : υ.WellFormedV D δ) : (υ.subst σ).WellFormedV D δ' :=
  (hwf υ hw.toWF).toV

/-- A substitution preserving full well-formedness preserves recursive
    well-formedness of closed values. -/
theorem subst_wellFormedL_of_full {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx}
    (hD : D.WellFormed) {σ : BC.RenSubst}
    (hwf : ∀ υ : BC.Ty, υ.WellFormed D δ → (υ.subst σ).WellFormed D δ')
    (υ : BC.Ty) (hw : υ.WellFormedL D δ) (hc : υ.Closed := by lcv_close) :
    (υ.subst σ).WellFormedL D δ' :=
  (value_subst_wellFormedLayout hD σ (fun a ha => by
    simpa only [BC.Ty.subst, BC.RenSubst.toSubst_ty, BC.RenSubst.applyTy] using
      (hwf (.var a) (BC.Ty.WellFormed.var_iff.mpr ha)).toLayout) (hw.toLayout hc)).toL

/-- Instantiation preserves lifetime validity when each occurring binder is
    replaced by an actually live name or an actually valid closed type. -/
theorem subst_allValid_of_support :
    ∀ (τ : BC.Ty) {Γ : BC.LftCtx} {σ : BC.RenSubst}, τ.Closed →
      (∀ α ∈ τ.lifetimes, BC.LftLive Γ (σ.applyLft α)) →
      (∀ a ∈ τ.allTypeVars, (σ.applyTy a).ValidLifetimes Γ ∧ (σ.applyTy a).Closed) →
      (τ.subst σ).ValidLifetimes Γ := by
  have hopt : ∀ {Γ : BC.LftCtx} {σ : BC.RenSubst} {α : Option BC.LftVar},
      BC.LftVar.ClosedIn [] α →
      (∀ x ∈ BC.LftVar.freeLifetimes α, BC.LftLive Γ (σ.applyLft x)) →
      ∃ a : Option Lifetime, α.map (BC.LftVar.rename σ.lft) = BC.LftVar.ofOpt a ∧
        BC.LftValid Γ a := by
    intro Γ σ α hc hl
    rcases α with _ | ⟨x⟩ | ⟨d, i⟩
    · exact ⟨none, rfl, (Or.inl rfl)⟩
    · exact ⟨some (σ.lft x), rfl, (BC.LftValid_some.mpr (hl x (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])))⟩
    · simp [BC.LftVar.ClosedIn] at hc
  have hmemTV : ∀ {xs : List BC.Ty} {x : BC.Ty}, x ∈ xs → ∀ a ∈ x.allTypeVars,
      a ∈ xs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ := by
    intro xs x hx a ha
    exact ((forall_foldl_union (fun b => b ∈ xs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅)
      BC.Ty.allTypeVars xs ∅).mp (fun b hb => hb)).2 x hx a ha
  refine BC.Ty.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case variants =>
    intro T τs V _ ihV Γ σ hc hl ht
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    rw [BC.Ty.subst_variants, BC.Ty.ValidLifetimes_variants]
    intro υs hυs υ hυ
    obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.some_mem_map_optMap.mp hυs
    obtain ⟨υ₀, hυ₀, rfl⟩ := List.mem_map.mp hυ
    exact ihV υs₀ h₀ υ₀ hυ₀ (BC.Variants.LC_iff.mp hc.2 υs₀ h₀ υ₀ hυ₀)
      (fun α hα => hl α (BC.Ty.mem_lifetimes_variants.mpr ⟨υs₀, h₀, υ₀, hυ₀, hα⟩))
      (fun a ha => ht a (BC.Ty.mem_allTypeVars_variants.mpr (Or.inr ⟨υs₀, h₀, υ₀, hυ₀, ha⟩)))
  case lit => intro l Γ σ _ _ _; simp only [BC.Ty.subst]; exact .lit rfl
  case symbolic => intro s l Γ σ _ _ _; simp only [BC.Ty.subst]; exact .symbolic rfl
  case bot => intro τ _ Γ σ _ _ _; simp only [BC.Ty.subst]; exact .bot rfl
  case var =>
    intro a Γ σ _ _ ht
    simpa only [BC.Ty.subst, BC.RenSubst.toSubst_ty, BC.RenSubst.applyTy] using
      (ht a (by simp [BC.Ty.allTypeVars])).1
  case tuple =>
    intro τs ih Γ σ hc hl ht
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Tys.LC_iff] at hc
    simp only [BC.Ty.lifetimes] at hl
    simp only [BC.Ty.subst]
    refine .tuple rfl fun i hi => ?_
    simp only [List.length_map] at hi
    have hm := List.getElem_mem hi
    simp only [List.getElem_map]
    exact ih _ hm (hc _ hm) (lifetimes_support_of_mem hl hm)
      (fun a ha => ht a (by simp only [BC.Ty.allTypeVars]; exact hmemTV hm a ha))
  case box =>
    intro τ ih Γ σ hc hl ht
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.lifetimes] at hl
    simp only [BC.Ty.subst]
    exact .box rfl (ih hc hl (fun a ha => ht a (by simp only [BC.Ty.allTypeVars]; tauto)))
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ σ hc hl ht
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.lifetimes, Finset.mem_union, or_imp, forall_and] at hl
    simp only [BC.Ty.subst]
    exact .ifThenElse rfl (ih₀ hc.1 hl.1 (fun a ha => ht a (by simp only [BC.Ty.allTypeVars, Finset.mem_union]; tauto))) (ih₁ hc.2 hl.2 (fun a ha => ht a (by simp only [BC.Ty.allTypeVars, Finset.mem_union]; tauto)))
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ σ hc hl ht
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.lifetimes, Finset.mem_union, or_imp, forall_and] at hl
    obtain ⟨a, ha, hla⟩ := hopt hc.1 hl.1.1
    simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, ha]
    exact .mutBorrow (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hla
      (ihp hc.2.1 hl.1.2 (fun a ha => ht a (by simp only [BC.Ty.allTypeVars, Finset.mem_union]; tauto))) (ihc hc.2.2 hl.2 (fun a ha => ht a (by simp only [BC.Ty.allTypeVars, Finset.mem_union]; tauto)))
  case shrBorrow =>
    intro α τ ih Γ σ hc hl ht
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.lifetimes, Finset.mem_union, or_imp, forall_and] at hl
    obtain ⟨a, ha, hla⟩ := hopt hc.1 hl.1
    simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, ha]
    exact .shrBorrow (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hla (ih hc.2 hl.2 (fun a ha => ht a (by simp only [BC.Ty.allTypeVars]; tauto)))
  case mutLoan =>
    intro α τ ih Γ σ hc hl ht
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.lifetimes, Finset.mem_union, or_imp, forall_and] at hl
    obtain ⟨a, ha, hla⟩ := hopt hc.1 hl.1
    simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, ha]
    exact .mutLoan (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hla (ih hc.2 hl.2 (fun a ha => ht a (by simp only [BC.Ty.allTypeVars]; tauto)))
  case shrLoan =>
    intro α τ ih Γ σ hc hl ht
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.lifetimes, Finset.mem_union, or_imp, forall_and] at hl
    obtain ⟨a, ha, hla⟩ := hopt hc.1 hl.1
    simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, ha]
    exact .shrLoan (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hla (ih hc.2 hl.2 (fun a ha => ht a (by simp only [BC.Ty.allTypeVars]; tauto)))
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ σ hc hl ht
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.lifetimes, Finset.mem_union, or_imp, forall_and] at hl
    obtain ⟨a, ha, hla⟩ := hopt hc.1 hl.1.1.1
    obtain ⟨b, hb, hlb⟩ := hopt hc.2.2.1 hl.1.2
    simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, ha, hb]
    exact .resBorrow (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hla hlb
      (ihp hc.2.1 hl.1.1.2 (fun a ha => ht a (by simp only [BC.Ty.allTypeVars, Finset.mem_union]; tauto))) (ihf hc.2.2.2 hl.2 (fun a ha => ht a (by simp only [BC.Ty.allTypeVars, Finset.mem_union]; tauto)))
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ σ hc hl ht
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.lifetimes, Finset.mem_union, or_imp, forall_and] at hl
    obtain ⟨a, ha, hla⟩ := hopt hc.1 hl.1.1.1.1
    obtain ⟨b, hb, hlb⟩ := hopt hc.2.2.2.1 hl.1.2
    simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, ha, hb]
    exact .resLoan (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hla hlb
      (ihp hc.2.1 hl.1.1.1.2 (fun a ha => ht a (by simp only [BC.Ty.allTypeVars, Finset.mem_union]; tauto))) (ihc hc.2.2.1 hl.1.1.2 (fun a ha => ht a (by simp only [BC.Ty.allTypeVars, Finset.mem_union]; tauto))) (ihf hc.2.2.2.2 hl.2 (fun a ha => ht a (by simp only [BC.Ty.allTypeVars, Finset.mem_union]; tauto)))
  case adt =>
    intro T αs τs ih Γ σ hc hl ht
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Tys.LC_iff] at hc
    simp only [BC.Ty.lifetimes, Finset.mem_union, or_imp, forall_and] at hl
    have hαs : αs.map (fun α => α.map (BC.LftVar.rename σ.lft)) =
        ((αs.map BC.LftVar.toFree?).map (Option.map σ.lft)).map BC.LftVar.ofOpt := by
      simp only [List.map_map]
      refine List.map_congr_left fun α hα => ?_
      simp only [Function.comp_apply, ← BC.LftVar.map_rename_ofOpt,
        BC.LftVar.Closed.ofOpt_toFree? (hc.1 α hα)]
    simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, hαs]
    refine .adt rfl (fun i hi => ?_) (fun j hj => ?_)
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      have hm := List.getElem_mem hi
      rcases hx : BC.LftVar.toFree? αs[i] with _ | x
      · exact Or.inl rfl
      · simp only [Option.map_some]
        refine BC.LftValid_some.mpr
          (hl.1 _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨αs[i], hm, ?_⟩)))
        simp [hx]
    · simp only [List.length_map] at hj
      have hm := List.getElem_mem hj
      simp only [List.getElem_map]
      exact ih _ hm (hc.2 _ hm) (lifetimes_support_of_mem hl.2 hm)
        (fun a ha => ht a (by simp only [BC.Ty.allTypeVars]; exact hmemTV hm a ha))
  case cons =>
    intro T n τs υs _ ihυ Γ σ hc hl ht
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Tys.LC_iff] at hc
    simp only [BC.Ty.lifetimes] at hl
    simp only [BC.Ty.subst]
    refine .cons rfl fun k hk => ?_
    simp only [List.length_map] at hk
    have hm := List.getElem_mem hk
    simp only [List.getElem_map]
    exact ihυ _ hm (hc.2 _ hm) (lifetimes_support_of_mem hl hm)
      (((forall_foldl_union _ _ _ ∅).mp (fun a ha => ht a (by simp only [BC.Ty.allTypeVars, Finset.mem_union]; tauto))).2 _ hm)
  case fnPtr =>
    intro n C υs υ _ _ ihopen Γ σ hc hl ht
    -- restrict the substitution to the type variables of the pointer: its types are closed
    classical
    let σ₀ : BC.RenSubst := ⟨σ.lft, fun a => if a ∈ (BC.Ty.fnPtr n C υs υ).allTypeVars then σ.ty a
      else .var a⟩
    have hσ₀ : (BC.Ty.fnPtr n C υs υ).subst σ = (BC.Ty.fnPtr n C υs υ).subst σ₀ :=
      subst_congr_ty (σ := σ) (σ' := σ₀) rfl fun a ha => by simp only [σ₀, if_pos ha]
    have hσ₀c : ∀ a, (σ₀.ty a).ClosedIn [] := by
      intro a
      by_cases ha : a ∈ (BC.Ty.fnPtr n C υs υ).allTypeVars
      · simp only [σ₀, if_pos ha]; exact (ht a ha).2
      · simp only [σ₀, if_neg ha]; simp [BC.Ty.ClosedIn]
    obtain ⟨βs, hβ⟩ := BC.Fresh.exists (Γ.lifetimes ∪
      ((BC.Ty.fnPtr n C υs υ).subst σ₀).lifetimes ∪
      (BC.Ty.fnPtr n C υs υ).fullLifetimes) n
    -- the renaming fixing the opening lifetimes
    let σ' : BC.RenSubst := ⟨fun x => if x ∈ βs then x else σ.lft x, σ₀.ty⟩
    have hβυ : ∀ β ∈ βs, β ∉ (BC.Ty.fnPtr n C υs υ).fullLifetimes := fun β hb hm =>
      hβ.not_mem hb (Finset.mem_union_right _ hm)
    obtain ⟨hCv, hυsv, hυv⟩ := BC.Ty.lifetimes_fnPtr_components (n := n) (C := C)
      (τs := υs) (τ := υ)
    obtain ⟨-, hυsvf, hυvf⟩ := BC.Ty.fullLifetimes_fnPtr_components (n := n) (C := C)
      (τs := υs) (τ := υ)
    have hful : ∀ x ∈ (BC.Ty.fnPtr n C υs υ).lifetimes,
        x ∈ (BC.Ty.fnPtr n C υs υ).fullLifetimes :=
      fun x hx => BC.Ty.lifetimes_subset_fullLifetimes _ hx
    have hagree : ∀ w : BC.Ty, (∀ x ∈ w.fullLifetimes,
        x ∈ (BC.Ty.fnPtr n C υs υ).fullLifetimes) → w.subst σ' = w.subst σ₀ := by
      intro w hw
      refine subst_congr (fun x hx => ?_) (fun _ _ => rfl)
      have : x ∉ βs := fun hb => hβυ x hb (hw x hx)
      simp only [σ', σ₀, if_neg this]
    have hβmap : (βs.map some).map (·.map σ'.lft) = βs.map some := by
      simp only [List.map_map]
      conv_rhs => rw [← List.map_id (βs.map some), List.map_map]
      refine List.map_congr_left fun β hb => ?_
      simp only [Function.comp_apply, Option.map_some, σ', if_pos hb, id]
    have hσ'c : ∀ a, (σ'.ty a).ClosedIn [] := hσ₀c
    have hopen : ∀ w : BC.Ty, (∀ x ∈ w.fullLifetimes,
        x ∈ (BC.Ty.fnPtr n C υs υ).fullLifetimes) →
        (w.subst σ₀).open (βs.map some) = (w.open (βs.map some)).subst σ' := by
      intro w hw
      rw [← hagree w hw,
        BC.Ty.subst_openLft hσ'c (βs.map some) w 0, hβmap]
    have hshift : σ₀.shift = σ₀ := BC.RenSubst.shift_eq_of_LC hσ₀c
    have hlenβ : (βs.map some).length = n := by simp [hβ.1]
    -- the hypotheses at the opened components
    have hlive' : ∀ w : BC.Ty, (∀ x ∈ w.lifetimes,
        x ∈ (BC.Ty.fnPtr n C υs υ).lifetimes) →
        ∀ x ∈ (w.open (βs.map some)).lifetimes,
          BC.LftLive (Γ.addLives βs) (σ'.applyLft x) := by
      intro w hw x hx
      rw [BC.LftLive.addLives_iff]
      rcases BC.Ty.mem_lifetimes_openBody hx with hx | hx
      · have hxβ : x ∉ βs := fun hb => hβυ x hb (hful x (hw x hx))
        simp only [BC.RenSubst.applyLft, σ', if_neg hxβ]
        exact Or.inl (hl x (hw x hx))
      · simp only [BC.RenSubst.applyLft, σ', if_pos hx]
        exact Or.inr hx
    have hty' : ∀ w : BC.Ty, (∀ a ∈ w.allTypeVars, a ∈ (BC.Ty.fnPtr n C υs υ).allTypeVars) →
        ∀ a ∈ (w.open (βs.map some)).allTypeVars,
          (σ'.applyTy a).ValidLifetimes (Γ.addLives βs) ∧ (σ'.applyTy a).Closed := by
      intro w hw a ha
      rw [BC.Ty.allTypeVars_openLft] at ha
      have ha' := hw a ha
      simp only [BC.RenSubst.applyTy, σ', σ₀, if_pos ha']
      exact ⟨BC.Ty.ValidLifetimes.monoLive
        (fun x hx => BC.LftLive.addLives_iff.mpr (Or.inl hx)) (ht a ha').1, (ht a ha').2⟩
    rw [hσ₀]
    simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.RenSubst.coe_shift, hshift]
    refine BC.Ty.ValidLifetimes.fnPtr_intro (hβ.mono fun x hx => ?_) ⟨?_, ?_, ?_⟩
    · simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.RenSubst.coe_shift, hshift,
        Finset.mem_union] at hx ⊢
      tauto
    · -- the opened renamed constraints are valid
      have hrn : ∀ c ∈ C, (⟨c.shorter.map (BC.LftVar.rename σ.lft),
          c.longer.map (BC.LftVar.rename σ.lft)⟩ : BC.LftVarConstraint) =
          ⟨c.shorter.map (BC.LftVar.rename σ'.lft), c.longer.map (BC.LftVar.rename σ'.lft)⟩ := by
        intro c hc
        have hx : ∀ a : Option BC.LftVar, (∀ x ∈ BC.LftVar.freeLifetimes a,
            x ∈ BC.LftVarConstraint.lifetimes C) →
            a.map (BC.LftVar.rename σ.lft) = a.map (BC.LftVar.rename σ'.lft) := by
          intro a ha
          rcases a with _ | ⟨x⟩ | ⟨d, i⟩
          · rfl
          · have hxβ : x ∉ βs := fun hb => hβυ x hb (hful x (hCv x (ha x (by
              simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))))
            simp only [Option.map_some, BC.LftVar.rename, σ', if_neg hxβ]
          · rfl
        rw [hx c.shorter fun x hm => BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hm⟩,
          hx c.longer fun x hm => BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hm⟩]
      have hCeq : BC.LftVarConstraint.open (βs.map some) 0
          (C.map fun c => (⟨c.shorter.map (BC.LftVar.rename σ.lft),
            c.longer.map (BC.LftVar.rename σ.lft)⟩ : BC.LftVarConstraint)) =
          (BC.LftVarConstraint.open (βs.map some) 0 C).map fun c =>
            (⟨c.shorter.map (BC.LftVar.rename σ'.lft),
              c.longer.map (BC.LftVar.rename σ'.lft)⟩ : BC.LftVarConstraint) := by
        rw [List.map_congr_left hrn,
          BC.LftVarConstraint.openLft_rename, hβmap]
      have hCcl : BC.LftVarConstraint.Closed (BC.LftVarConstraint.open (βs.map some) 0 C) :=
        BC.LftVarConstraint.closed_openBody_of_closedIn hβ.1
          (show (BC.Ty.fnPtr n C υs υ).ClosedIn [] from hc).1
      intro c hc'
      rw [hCeq] at hc'
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨a, ha⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp (hCcl c₀ hc₀).1
      obtain ⟨b, hb⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp (hCcl c₀ hc₀).2
      have hlv : ∀ (e : Option BC.LftVar) (o : Option Lifetime), e = BC.LftVar.ofOpt o →
          (∀ x, o = some x → x ∈ BC.LftVarConstraint.lifetimes C ∨ x ∈ βs) →
          BC.LftValid (Γ.addLives βs) (o.map σ'.lft) := by
        intro e o _ ho
        rcases o with _ | x
        · exact Or.inl rfl
        · refine BC.LftValid_some.mpr ?_
          show BC.LftLive (Γ.addLives βs) (σ'.lft x)
          rw [BC.LftLive.addLives_iff]
          rcases ho x rfl with hx | hx
          · have hxβ : x ∉ βs := fun hb => hβυ x hb (hful x (hCv x hx))
            simp only [σ', if_neg hxβ]
            exact Or.inl (hl x (hCv x hx))
          · simp only [σ', if_pos hx]
            exact Or.inr hx
      obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hc₀
      have hfree : ∀ (e : Option BC.LftVar) (o : Option Lifetime),
          (∀ x ∈ BC.LftVar.freeLifetimes e, x ∈ BC.LftVarConstraint.lifetimes C) →
          e.bind (BC.LftVar.open (βs.map some) 0) = BC.LftVar.ofOpt o →
          ∀ x, o = some x → x ∈ BC.LftVarConstraint.lifetimes C ∨ x ∈ βs := by
        intro e o he heq x hx
        subst hx
        have hm : x ∈ BC.LftVar.freeLifetimes (e.bind (BC.LftVar.open (βs.map some) 0)) := by
          rw [heq]; simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
        exact (BC.LftVar.mem_freeLifetimes_openLft hm).imp_left (he x)
      refine ⟨a.map σ'.lft, b.map σ'.lft, ?_, hlv _ a ha (hfree _ a (fun x hm =>
        BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₁, hc₁, Or.inl hm⟩) ha),
        hlv _ b hb (hfree _ b (fun x hm =>
        BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₁, hc₁, Or.inr hm⟩) hb)⟩
      simp only at ha hb
      simp only [ha, hb, BC.LftVar.map_rename_ofOpt, BC.LftVar.monadLift_eq_ofOpt]
    · intro x hx
      obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hx
      obtain ⟨u, hm, rfl⟩ := List.mem_map.mp hw'
      have hw := hυsv _ hm
      rw [hopen _ (hυsvf _ hm)]
      refine (ihopen 0 (βs.map some)).1 _ hm ?_ (hlive' _ hw) (hty' _ fun a ha => ?_)
      · exact (BC.Ty.closedIn_iff_openBody hβ.1 _).mp
          ((show (BC.Ty.fnPtr n C υs υ).ClosedIn [] from hc).2.1 |>
            fun h => (BC.Tys.LC_iff.mp h) _ hm)
      · simp only [BC.Ty.allTypeVars]
        exact Finset.mem_union_left _ (hmemTV hm a ha)
    · rw [hopen _ hυvf]
      refine (ihopen 0 (βs.map some)).2 ?_ (hlive' _ hυv) (hty' _ fun a ha => ?_)
      · exact (BC.Ty.closedIn_iff_openBody hβ.1 _).mp
          (show (BC.Ty.fnPtr n C υs υ).ClosedIn [] from hc).2.2
      · simp only [BC.Ty.allTypeVars, Finset.mem_union]
        exact Or.inr ha

theorem signature_subst_allValid {D : BC.DeclCtx} {f_d : BC.FunDecl}
    {Γ : BC.LftCtx} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    (hwf : f_d.WellFormed D)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hαs : ∀ α ∈ αs, BC.LftLive Γ α)
    (hτs : ∀ τ ∈ τs, τ.ValidLifetimes Γ) (hτc : ∀ τ ∈ τs, τ.Closed)
    {τ : BC.Ty} (hτ : τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output]) :
    (τ.subst σ).ValidLifetimes Γ := by
  obtain ⟨hl, ht⟩ := hwf.2.2.2.2.1 τ hτ
  apply subst_allValid_of_support τ
  · exact (BC.FunDecl.WellFormed.typesWf hwf τ (by grind)).closed
  · intro α hα
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hl hα))
    exact hαs _ (List.mem_of_getElem? (hσlft i α
      (heq ▸ List.getElem?_eq_getElem hi)))
  · intro a ha
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (ht ha))
    have hmem := List.mem_of_getElem? (hσty j a (heq ▸ List.getElem?_eq_getElem hj))
    exact ⟨hτs _ hmem, hτc _ hmem⟩

end BorrowCheck.LLBCA.Call

namespace BorrowCheck.LLBCA

/-- Every concretization of `Δ` is closed (proof-only; implied by
    `TyVarCtx.WellFormed`). It makes `σ_Δ` commute with opening binders. -/
def TyVarCtx.TypesClosed (Δ : TyVarCtx) : Prop :=
  ∀ {name : String} {τ : BC.Ty}, Δ.types name = some τ → τ.Closed

theorem TyVarCtx.WellFormed.typesClosed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (h : TyVarCtx.WellFormed D Δ Γ) : Δ.TypesClosed :=
  fun hτ => (h.typesWf hτ).closed

/-- The layout substitution of a context with closed concretizations is closed
    (stated over any support, as `Call.compat_subst` consumes it). -/
theorem TyVarCtx.TypesClosed.substClosed {Δ : TyVarCtx} (h : Δ.TypesClosed)
    {s : Finset String} : ∀ x ∈ s, (Δ.layoutSubst.tyVars x).ClosedIn [] := by
  intro x _
  simp only [TyVarCtx.layoutSubst]
  cases hx : Δ.types x with
  | none => simp only [Option.getD_none, BC.Ty.ClosedIn]
  | some τ => simpa only [Option.getD_some, BC.Ty.Closed] using h hx

/- `types_closed` (`Tactics/TypesClosed`): the predicate itself, or the proof-side
   well-formedness of `Δ`. -/
macro_rules
  | `(tactic| types_closed) =>
    `(tactic| first
      | assumption
      | exact BorrowCheck.LLBCA.TyVarCtx.WellFormed.typesClosed (by assumption))

/-- `Call.compat_subst` along the layout substitution `σ_Δ` of a context with
    closed concretizations. -/
theorem Call.compat_layout {D : BC.DeclCtx} {Δ : TyVarCtx} {a b : BC.Ty}
    (hD : D.WellFormed) (ha : a.ArityOk D) (h : BC.Compat D a b)
    (hΔc : Δ.TypesClosed := by types_closed) :
    BC.Compat D (a.subst Δ.layoutSubst) (b.subst Δ.layoutSubst) :=
  Call.compat_subst (σ := ⟨id, Δ.layoutSubst.tyVars⟩) hD hΔc.substClosed ha h

end BorrowCheck.LLBCA

end
