module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyEndContext
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.BC.Proofs.HR.WellFormedVOps
public import BorrowCheck.Tactics.TypesClosed

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private noncomputable def finiteDecl (F : Finset Lifetime) (B : Finset String) : BC.TypeDecl :=
  { lifetimes := F.toList.map (fun α => ⟨α, .invariant⟩)
    typeVars := B.toList.map (fun a => ⟨a, .invariant⟩)
    constructors := []
    move := none
    hasCallable := false
    forget := B.toList.map (fun _ => false)
    callable := B.toList.map (fun _ => false)
    lifetimeConstraints := ∅ }

/-- The lifetime arguments of `finiteDecl F B` that rename along `σ`. -/
private noncomputable def finiteArgsL (F : Finset Lifetime) (σ : BC.Subst) :
    List (Option Lifetime) :=
  F.toList.map (fun β => some (σ.applyLft β))

/-- `finiteArgsL`, as lifetimes of types. -/
private noncomputable abbrev finiteArgs (F : Finset Lifetime) (σ : BC.Subst) :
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

private theorem finiteDecl_lftArgL {F : Finset Lifetime} {B : Finset String} {σ : BC.Subst}
    {α : Lifetime} (ha : α ∈ F) :
    (finiteDecl F B).lftArg (finiteArgsL F σ) α = some (σ.applyLft α) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha)
  have hn : ((finiteDecl F B).lifetimes.map BC.LftBinder.name).Nodup := by
    simpa [finiteDecl, Function.comp_def] using Finset.nodup_toList F
  have hi' : i < (finiteDecl F B).lifetimes.length := by simpa [finiteDecl] using hi
  have hl := BC.TypeDecl.lftArg_getElem (αs := finiteArgsL F σ) hn hi'
  simpa [finiteDecl, finiteArgsL, List.getElem?_eq_getElem hi] using hl

private theorem finiteDecl_lftArg {F : Finset Lifetime} {B : Finset String} {σ : BC.Subst}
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

private theorem finiteArgs_lc {F : Finset Lifetime} {σ : BC.Subst} :
    ∀ α ∈ finiteArgs F σ, BC.LftVar.ClosedIn [] α := by
  intro α hα
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hα
  exact BC.LftVar.LC_ofOpt _ _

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
    BC.LftSubstOk (finiteDecl F B) (finiteArgsL F σ) Ξ Γ := by
  have hd : ∀ {α : Option Lifetime}, BC.LftDead Ξ α →
      BC.LftDead Γ (α.bind ((finiteDecl F B).lftArg (finiteArgsL F σ))) := by
    intro α ha
    cases ha with
    | empty => exact .empty
    | @mem α hn =>
        simp only [Option.bind_some]
        by_cases ha : α ∈ F
        · rw [finiteDecl_lftArgL ha]
          exact hm.dead (.mem hn)
        · rw [finiteDecl_lftArg_none ha]
          exact .empty
  refine ⟨?_, hd⟩
  intro α β hl
  induction hl with
  | refl he =>
      exact .refl (congrArg (·.bind ((finiteDecl F B).lftArg (finiteArgsL F σ))) he)
  | @assum α β hc =>
      simp only [Option.bind_some,
        finiteDecl_lftArgL (hsupport (Ξ.liveValid ⟨α, β⟩ hc).1),
        finiteDecl_lftArgL (hsupport (Ξ.liveValid ⟨α, β⟩ hc).2)]
      exact hm.le (.assum hc)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe ha => exact .deadLe (hd ha)

private theorem exists_value_adapter (σ : BC.Subst) (vs : List BC.Value)
    (αs : List (Option BC.LftVar)) :
    ∃ S, ∃ βs : List (Option Lifetime), ∃ υs,
      (∀ v ∈ vs, v.subst σ = v.substDecl S (βs.map BC.LftVar.ofOpt) υs) ∧
      αs.map (S.substLftVar (βs.map BC.LftVar.ofOpt)) =
        αs.map (Option.map (BC.LftVar.rename σ.lft)) := by
  classical
  let F := vs.toFinset.biUnion BC.Value.allLifetimes ∪
    αs.toFinset.biUnion BC.LftVar.freeLifetimes
  let B := vs.toFinset.biUnion BC.Value.typeVars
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
theorem fieldTypes_subst {D : BC.DeclCtx} {σ : BC.Subst} {T : String}
    {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hlen : T_d.typeVars.length ≤ τs.length) :
    (T_d.fieldTypes n αs τs).map (BC.Value.subst σ) =
      T_d.fieldTypes n (αs.map (Option.map σ.lft)) (τs.map (BC.Value.subst σ)) := by
  obtain ⟨S, βs, υs, he, hl⟩ :=
    exists_value_adapter σ (T_d.fieldTypes n αs τs ++ τs) (αs.map BC.LftVar.ofOpt)
  have hv : τs.map (BC.Value.subst σ) = τs.map (BC.Value.substDecl S (βs.map BC.LftVar.ofOpt) υs) :=
    List.map_congr_left (fun v hv => he v (List.mem_append_right _ hv))
  have hf : (T_d.fieldTypes n αs τs).map (BC.Value.subst σ) =
      (T_d.fieldTypes n αs τs).map (BC.Value.substDecl S (βs.map BC.LftVar.ofOpt) υs) :=
    List.map_congr_left (fun v hv => he v (List.mem_append_left _ hv))
  have hlL : αs.map (fun b => b.bind (S.lftArg βs)) = αs.map (Option.map σ.lft) := by
    rw [BC.TypeDecl.map_substLftVar_ofOpt] at hl
    have hl' : (αs.map (fun b => b.bind (S.lftArg βs))).map BC.LftVar.ofOpt =
        (αs.map (Option.map σ.lft)).map BC.LftVar.ofOpt := by
      rw [hl, List.map_map, List.map_map]
      exact List.map_congr_left fun a _ => BC.LftVar.map_rename_ofOpt σ.lft a
    exact List.map_injective_iff.mpr (fun _ _ h => BC.LftVar.ofOpt_inj.mp h) hl'
  rw [hf, BC.TypeDecl.fieldTypes_substDecl hD hd hlen, hlL, ← hv]

theorem substDecl_subst {σ : BC.Subst} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value} {τ : BC.Value}
    (hlen : T_d.typeVars.length ≤ τs.length) (hscope : τ.typeVars ⊆ T_d.boundTypeVars) :
    (τ.substDecl T_d αs τs).subst σ =
      τ.substDecl T_d (αs.map (Option.map (BC.LftVar.rename σ.lft)))
        (τs.map (BC.Value.subst σ)) := by
  obtain ⟨S, βs, υs, he, hl⟩ := exists_value_adapter σ (τ.substDecl T_d αs τs :: τs) αs
  have hv : τs.map (BC.Value.subst σ) =
      τs.map (BC.Value.substDecl S (βs.map BC.LftVar.ofOpt) υs) :=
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
    simp only [finiteArgs, finiteArgsL, BC.Subst.applyLft, hl]
  have htys : v.typeVars.toList.map σ.applyTy = v.typeVars.toList.map σ'.applyTy :=
    List.map_congr_left (fun a ha => ht a (Finset.mem_toList.mp ha))
  rw [hσ, hσ', hargs, htys]

/-- A substitution only depends on its renaming of the lifetimes of the
    substituted type and on the types it assigns to its type variables. -/
theorem subst_congr {σ σ' : BC.Subst} {v : BC.Value}
    (hl : ∀ x ∈ v.allLifetimes, σ.lft x = σ'.lft x)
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
    simp only [finiteArgs, finiteArgsL, BC.Subst.applyLft]
    congr 1
    exact List.map_congr_left fun x hx => by rw [hl x (Finset.mem_toList.mp hx)]
  have htys : v.typeVars.toList.map σ.applyTy = v.typeVars.toList.map σ'.applyTy :=
    List.map_congr_left (fun a ha => ht a (Finset.mem_toList.mp ha))
  rw [hσ, hσ', hargs, htys]

theorem typeVars_mem_names {D : BC.DeclCtx} {δ : BC.TyVarCtx} {τ : BC.Value}
    (hw : τ.WellFormedL D δ) : ∀ a ∈ τ.typeVars, a ∈ δ.names := by
  induction τ using BC.Value.induct_open with
  | lit l => simp [BC.Value.typeVars]
  | symbolic s l => simp [BC.Value.typeVars]
  | var a =>
      intro b hb
      rw [BC.Value.typeVars, Finset.mem_singleton] at hb
      subst hb
      exact BC.Value.WellFormedL.var_iff.mp hw
  | tuple ts ih =>
      rw [BC.Value.typeVars]
      exact (forall_foldl_union _ _ _ _).mpr ⟨by simp, fun x hx => ih x hx
        (BC.Value.WellFormedL.tuple_iff.mp hw x hx)⟩
  | ifThenElse s l r ihl ihr =>
      obtain ⟨-, hl, hr⟩ := BC.Value.WellFormedL.ifThenElse_iff.mp hw
      intro a ha
      rw [BC.Value.typeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact ihl hl a ha
      · exact ihr hr a ha
  | mutBorrow α p c ihp ihc =>
      obtain ⟨-, hp, hc⟩ := BC.Value.WellFormedL.mutBorrow_iff.mp hw
      intro a ha
      rw [BC.Value.typeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact ihp hp a ha
      · exact ihc hc a ha
  | resLoan α p c β f ihp ihc ihf =>
      obtain ⟨-, -, hp, hc, hf⟩ := BC.Value.WellFormedL.resLoan_iff.mp hw
      intro a ha
      rw [BC.Value.typeVars, Finset.mem_union, Finset.mem_union] at ha
      rcases ha with (ha | ha) | ha
      · exact ihp hp a ha
      · exact ihc hc a ha
      · exact ihf hf a ha
  | resBorrow α p β f ihp ihf =>
      obtain ⟨-, hp, hf⟩ := BC.Value.WellFormedL.resBorrow_iff.mp hw
      intro a ha
      rw [BC.Value.typeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact ihp hp a ha
      · exact ihf hf a ha
  | shrBorrow α t ih | mutLoan α t ih | shrLoan α t ih | box t ih | bot t ih =>
      rw [BC.Value.typeVars]
      rw [BC.Value.WellFormedL] at hw
      exact ih hw
  | adt T αs ts ih =>
      obtain ⟨-, hargs⟩ := BC.Value.WellFormedL.adt_iff.mp hw
      rw [BC.Value.typeVars]
      exact (forall_foldl_union _ _ _ _).mpr ⟨by simp, fun x hx => ih x hx (hargs x hx)⟩
  | cons T n ts vs iht ihv =>
      obtain ⟨hwargs, -, hwfields⟩ := BC.Value.WellFormedL.cons_iff.mp hw
      intro a ha
      rw [BC.Value.typeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact (forall_foldl_union _ _ _ _).mpr
          ⟨by simp, fun x hx => iht x hx (hwargs x hx)⟩ a ha
      · exact (forall_foldl_union _ _ _ _).mpr
          ⟨by simp, fun x hx => ihv x hx (hwfields x hx)⟩ a ha
  | fnPtr n C ts t _ _ ihopen =>
      obtain ⟨βs, -, -, hts, ht⟩ := BC.Value.WellFormedL.fnPtr_iff.mp hw
      obtain ⟨ihs, ih⟩ := ihopen 0 (βs.map some)
      intro a ha
      rw [BC.Value.typeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · refine (forall_foldl_union _ _ _ _).mpr ⟨by simp, fun x hx => ?_⟩ a ha
        rw [← BC.Value.typeVars_openLft (βs.map some) x 0]
        exact ihs x hx (hts x hx)
      · rw [← BC.Value.typeVars_openLft (βs.map some) t 0] at ha
        exact ih ht a ha

/- The adapter covers every source-live name and every literal endpoint/index
name. Erasure outside it is confined to the auxiliary substitution derivation;
the observable values and index are exactly the total substitution. Its type
arguments are the images of the forgettable variables and of the variables of
the given values, all well formed in the target context. -/
private theorem exists_exact_adapter {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx}
    {Ξ Γ : BC.LftCtx} {σ : BC.Subst} (B : Finset String) (Α : BC.LftSet)
    (vs : List BC.Value)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hbound : ∀ a, BC.TyVarForget Δ_d a → a ∈ B)
    (hnamesB : ∀ a ∈ Δ_d.names, a ∈ B)
    (hvars : ∀ a, BC.TyVarForget Δ_d a →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy a))
    (hwf : ∀ a, BC.TyVarForget Δ_d a → (σ.applyTy a).WellFormed D Δ)
    (hσ : ∀ a ∈ Δ_d.names, (σ.applyTy a).WellFormed D Δ)
    (hcallv : ∀ a, BC.TyVarCallable Δ_d a →
      a ∈ Δ_d.names ∧ (σ.applyTy a).Callable D Δ)
    (hwV : ∀ v ∈ vs, ∀ a ∈ v.typeVars, (σ.applyTy a).WellFormed D Δ) :
    ∃ T_d αs τs,
      BC.SubstOk D Δ Δ_d T_d αs τs Ξ Γ ∧
      (∀ v ∈ vs, v.subst σ = v.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) ∧
      Α.image (·.bind (T_d.lftArg αs)) = Α.image (Option.map σ.applyLft) := by
  classical
  let F := Ξ.live ∪ Α.biUnion (fun γ => γ.toList.toFinset) ∪
    vs.toFinset.biUnion BC.Value.allLifetimes
  let B' := B.filter (fun a => BC.TyVarForget Δ_d a ∨ a ∈ Δ_d.names) ∪
    vs.toFinset.biUnion BC.Value.typeVars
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
  refine ⟨finiteDecl F B', finiteArgsL F σ, B'.toList.map σ.applyTy, ?_, ?_, ?_⟩
  · refine ⟨finiteDecl_lftSubstOk hsupport hm, fun a ha => ?_, ?_, ?_, fun a hca => ?_,
      fun a ha => ?_⟩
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
    · obtain ⟨hn, hcs⟩ := hcallv a hca
      rw [finiteDecl_tyArg (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hnamesB a hn, Or.inr hn⟩))]
      exact hcs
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
    {σ : BC.Subst} {a b : BC.Value}
    (hσ : ∀ x ∈ Δ_d.names, (σ.applyTy x).WellFormed D Δ)
    (ha : a.WellFormedLayout D Δ_d) (hb : b.WellFormedLayout D Δ_d) :
    ∀ v ∈ [a, b], ∀ x ∈ v.typeVars, (σ.applyTy x).WellFormed D Δ := by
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
    {σ : BC.Subst} {Α : BC.LftSet} {a b : BC.Value}
    (hD : D.WellFormed) (B : Finset String)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hbound : ∀ x, BC.TyVarForget Δ_d x → x ∈ B)
    (hnamesB : ∀ x ∈ Δ_d.names, x ∈ B)
    (hvars : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy x))
    (hwf : ∀ x, BC.TyVarForget Δ_d x → (σ.applyTy x).WellFormed D Δ)
    (hσ : ∀ x ∈ Δ_d.names, (σ.applyTy x).WellFormed D Δ)
    (hcallv : ∀ x, BC.TyVarCallable Δ_d x →
      x ∈ Δ_d.names ∧ (σ.applyTy x).Callable D Δ)
    (ha : a.WellFormedLayout D Δ_d) (h : BC.Subtype D Δ_d Ξ Α a b) :
    BC.Subtype D Δ Γ (Α.image (Option.map σ.applyLft)) (a.subst σ)
      (b.subst σ) := by
  have hb := (h.wellFormedLayout_iff hD).mp ha
  obtain ⟨T_d, αs, τs, hok, he, hi⟩ :=
    exists_exact_adapter (Δ := Δ) (D := D) B Α [a, b] hm hbound hnamesB hvars hwf hσ hcallv
      (pair_typeVars_wellFormed hσ ha hb)
  have hs := BC.Subtype.substDecl (T_d := T_d) (αs := αs) (ρs := τs) hD h Γ hok ha hb
  rw [hi, ← he a (by simp), ← he b (by simp)] at hs
  exact hs

theorem forgettable_subst {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {Α : BC.LftSet} {inside : Bool} {a : BC.Value}
    (hD : D.WellFormed) (B : Finset String)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hbound : ∀ x, BC.TyVarForget Δ_d x → x ∈ B)
    (hnamesB : ∀ x ∈ Δ_d.names, x ∈ B)
    (hvars : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy x))
    (hwf : ∀ x, BC.TyVarForget Δ_d x → (σ.applyTy x).WellFormed D Δ)
    (hσ : ∀ x ∈ Δ_d.names, (σ.applyTy x).WellFormed D Δ)
    (hcallv : ∀ x, BC.TyVarCallable Δ_d x →
      x ∈ Δ_d.names ∧ (σ.applyTy x).Callable D Δ)
    (ha : a.WellFormedLayout D Δ_d) (h : BC.Forgettable D Δ_d Ξ Α inside a) :
    BC.Forgettable D Δ Γ (Α.image (Option.map σ.applyLft)) inside
      (a.subst σ) := by
  obtain ⟨T_d, αs, τs, hok, he, hi⟩ :=
    exists_exact_adapter (Δ := Δ) (D := D) B Α [a, a] hm hbound hnamesB hvars hwf hσ hcallv
      (pair_typeVars_wellFormed hσ ha ha)
  have hs := BC.Forgettable.substDecl (T_d := T_d) (αs := αs) (ρs := τs) hD h Γ hok ha
  rw [hi, ← he a (by simp)] at hs
  exact hs

/-- Shared subtyping transports along a total substitution. It is stated with
the same hypotheses as `subtype_subst`. -/
theorem sharedSubtype_subst {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {a b : BC.Value}
    (hD : D.WellFormed) (B : Finset String)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hbound : ∀ x, BC.TyVarForget Δ_d x → x ∈ B)
    (hnamesB : ∀ x ∈ Δ_d.names, x ∈ B)
    (hvars : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy x))
    (hwf : ∀ x, BC.TyVarForget Δ_d x → (σ.applyTy x).WellFormed D Δ)
    (hσ : ∀ x ∈ Δ_d.names, (σ.applyTy x).WellFormed D Δ)
    (hcallv : ∀ x, BC.TyVarCallable Δ_d x →
      x ∈ Δ_d.names ∧ (σ.applyTy x).Callable D Δ)
    (ha : a.WellFormedLayout D Δ_d) (h : BC.SharedSubtype D Δ_d Ξ a b) :
    BC.SharedSubtype D Δ Γ (a.subst σ) (b.subst σ) := by
  have hb := (h.wellFormedLayout_iff hD).mp ha
  obtain ⟨T_d, αs, τs, hok, he, _⟩ :=
    exists_exact_adapter (Δ := Δ) (D := D) B ∅ [a, b] hm hbound hnamesB hvars hwf hσ hcallv
      (pair_typeVars_wellFormed hσ ha hb)
  have hs := BC.SharedSubtype.substDecl (T_d := T_d) (αs := αs) (ρs := τs) hD h Γ hok ha hb
  rw [← he a (by simp), ← he b (by simp)] at hs
  exact hs


/-- A substitution whose types are closed is unchanged under a binder. -/
theorem _root_.BorrowCheck.BC.Subst.shift_eq_of_LC {σ : BC.Subst}
    (hσ : ∀ a, (σ.ty a).ClosedIn []) : σ.shift = σ := by
  rcases σ with ⟨l, t⟩
  simp only [BC.Subst.shift, BC.Subst.mk.injEq, true_and]
  funext a
  exact BC.Value.shiftLft_of_LC (t a) [] 0 (hσ a) (Nat.zero_le _)

/-- Opening a binder commutes with a substitution whose types are closed. -/
theorem _root_.BorrowCheck.BC.Value.subst_openLft {σ : BC.Subst}
    (hσ : ∀ a, (σ.ty a).ClosedIn []) (βs : List (Option Lifetime)) (τ : BC.Value) :
    ∀ k, (τ.openLft k βs).subst σ = (τ.subst σ).openLft k (βs.map (·.map σ.lft)) := by
  have hsh := BC.Subst.shift_eq_of_LC hσ
  apply BC.Value.rec
    (motive_1 := fun τ => ∀ k,
      (τ.openLft k βs).subst σ = (τ.subst σ).openLft k (βs.map (·.map σ.lft)))
    (motive_2 := fun τs => ∀ k,
      (τs.map (BC.Value.openLft k βs)).map (BC.Value.subst σ) =
        (τs.map (BC.Value.subst σ)).map (BC.Value.openLft k (βs.map (·.map σ.lft))))
    (t := τ)
  case lit | symbolic => intros; simp only [BC.Value.openLft, BC.Value.subst]
  case var =>
    intro a k
    simp only [BC.Value.openLft, BC.Value.subst]
    exact (BC.Value.openLft_of_LC _ _ [] k (hσ a) (Nat.zero_le _)).symm
  case tuple =>
    intro τs ih k
    simp only [BC.Value.openLft, BC.Value.subst, ih k]
  case mutBorrow =>
    intro α p q ihp ihq k
    simp only [BC.Value.openLft, BC.Value.subst, ihp k, ihq k, BC.LftVar.openLft_rename]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih k
    simp only [BC.Value.openLft, BC.Value.subst, ih k, BC.LftVar.openLft_rename]
  case box | bot =>
    intros
    rename_i ih k
    simp only [BC.Value.openLft, BC.Value.subst, ih k]
  case resBorrow =>
    intro α p β f ihp ihf k
    simp only [BC.Value.openLft, BC.Value.subst, ihp k, ihf k, BC.LftVar.openLft_rename]
  case resLoan =>
    intro α p q β f ihp ihq ihf k
    simp only [BC.Value.openLft, BC.Value.subst, ihp k, ihq k, ihf k,
      BC.LftVar.openLft_rename]
  case adt =>
    intro T αs τs ih k
    simp only [BC.Value.openLft, BC.Value.subst, ih k, List.map_map, Function.comp_def,
      BC.LftVar.openLft_rename]
  case cons =>
    intro T n τs υs ih ihυ k
    simp only [BC.Value.openLft, BC.Value.subst, ih k, ihυ k]
  case fnPtr =>
    intro n C τs τ ihs ih k
    simp only [BC.Value.openLft, BC.Value.subst, hsh, ihs (k + 1), ih (k + 1),
      BC.LftVarConstraint.openLft_rename]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ k
    simp only [BC.Value.openLft, BC.Value.subst, ih₀ k, ih₁ k]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs k
    simp only [List.map_cons, ih k, ihs k]

end BorrowCheck.LLBCA.Call

namespace BorrowCheck.BC

/-- A substitution renames the lifetimes, then instantiates the type variables. -/
theorem Value.subst_eq_substLifetimes_ty (τ : Value) :
    ∀ σ : Subst, τ.subst σ = (τ.substLifetimes σ.lft).subst ⟨id, σ.ty⟩ := by
  induction τ using Value.induct with
  | lit => intro σ; simp only [Value.subst, Value.substLifetimes]
  | var => intro σ; simp only [Value.subst, Value.substLifetimes]
  | symbolic => intro σ; simp only [Value.subst, Value.substLifetimes]
  | tuple τs ih =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, List.map_map]
      congr 1
      exact List.map_congr_left (fun τ hτ => ih τ hτ σ)
  | mutBorrow α p c ihp ihc =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, ihp σ, ihc σ, Option.map_map,
        LftVar.rename_id_fun, Function.id_comp]
  | shrBorrow α τ ih =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, ih σ, Option.map_map,
        LftVar.rename_id_fun, Function.id_comp]
  | mutLoan α τ ih =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, ih σ, Option.map_map,
        LftVar.rename_id_fun, Function.id_comp]
  | shrLoan α τ ih =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, ih σ, Option.map_map,
        LftVar.rename_id_fun, Function.id_comp]
  | resLoan α p c β f ihp ihc ihf =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, ihp σ, ihc σ, ihf σ, Option.map_map,
        LftVar.rename_id_fun, Function.id_comp]
  | resBorrow α p β f ihp ihf =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, ihp σ, ihf σ, Option.map_map,
        LftVar.rename_id_fun, Function.id_comp]
  | box τ ih => intro σ; simp only [Value.subst, Value.substLifetimes, ih σ]
  | bot τ ih => intro σ; simp only [Value.subst, Value.substLifetimes, ih σ]
  | adt T αs τs ih =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, List.map_map, Function.comp_def,
        Option.map_map, LftVar.rename_id_fun]
      congr 1
      exact List.map_congr_left (fun τ hτ => ih τ hτ σ)
  | cons T n τs υs iht ihυ =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, List.map_map]
      congr 1
      · exact List.map_congr_left (fun τ hτ => iht τ hτ σ)
      · exact List.map_congr_left (fun υ hυ => ihυ υ hυ σ)
  | fnPtr n C τs τ ihs ih =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, List.map_map, Function.comp_def,
        Option.map_map, LftVar.rename_id_fun]
      congr 1
      · exact List.map_congr_left (fun τ' hτ' => ihs τ' hτ' σ.shift)
      · exact ih σ.shift
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, ih₀ σ, ih₁ σ]

/-- `callable` under the instantiation of type variables (lifetimes unchanged) by
    closed types that are `callable` where the type variables are `Callable`. -/
theorem Value.Callable.subst_ty {D : DeclCtx} {Δ Δ' : TyVarCtx} {ty : String → Value}
    (hcl : ∀ a, (ty a).ClosedIn [])
    (hty : ∀ a, TyVarCallable Δ a → (ty a).Callable D Δ')
    {τ : Value} (h : τ.Callable D Δ) :
    (τ.subst ⟨id, ty⟩).Callable D Δ' := by
  have hsh : (⟨id, ty⟩ : Subst).shift = ⟨id, ty⟩ := Subst.shift_eq_of_LC hcl
  have hopen : ∀ (v : Value) (βs : List Lifetime),
      (v.subst ⟨id, ty⟩).openBody (βs.map some) = (v.openBody (βs.map some)).subst ⟨id, ty⟩ := by
    intro v βs
    rw [Value.openBody, Value.openBody, Value.subst_openLft hcl]
    simp [Function.comp_def]
  induction h with
  | lit he => subst he; simp only [Value.subst]; exact .lit rfl
  | var he hv => subst he; simp only [Value.subst]; exact (hty _ hv)
  | tuple he _ ih =>
      subst he
      simp only [Value.subst]
      exact .tuple rfl (fun i hi => by
        simpa only [List.getElem_map] using ih i (by simpa using hi))
  | mutBorrow he _ _ ihp ihc =>
      subst he
      simp only [Value.subst, LftVar.rename_id_fun, Option.map_id, id_eq]
      exact .mutBorrow rfl ihp ihc
  | shrBorrow he _ ih =>
      subst he
      simp only [Value.subst, LftVar.rename_id_fun, Option.map_id, id_eq]
      exact .shrBorrow rfl ih
  | box he _ ih =>
      subst he
      simp only [Value.subst]
      exact .box rfl ih
  | adt he hd hc _ ih =>
      subst he
      simp only [Value.subst, LftVar.rename_id_fun, Option.map_id, id_eq, List.map_id']
      exact .adt rfl hd hc (fun j hj => by
        simpa only [List.getElem_map] using ih j (by simpa using hj))
  | cons he _ ih =>
      subst he
      simp only [Value.subst]
      exact .cons rfl (fun k hk => by
        simpa only [List.getElem_map] using ih k (by simpa using hk))
  | @fnPtr v n C vs τ βs he hfr _ _ ihs ih =>
      subst he
      have hCeq : (C.map fun c => (⟨c.shorter.map (LftVar.rename (⟨id, ty⟩ : Subst).lft),
          c.longer.map (LftVar.rename (⟨id, ty⟩ : Subst).lft)⟩ : LftVarConstraint)) = C := by
        simp [LftVar.rename_id_fun]
      have heq : (Value.fnPtr n C vs τ).subst ⟨id, ty⟩ =
          Value.fnPtr n C (vs.map (Value.subst ⟨id, ty⟩)) (τ.subst ⟨id, ty⟩) := by
        simp only [Value.subst, hsh, hCeq]
      rw [heq]
      apply Value.Callable.fnPtr_of_open
      intro βs' hβs'
      have hlen : βs.length = βs'.length := hfr.1.trans hβs'.symm
      refine ⟨fun k hk => ?_, ?_⟩
      · have h₁ := ihs k (by simpa using hk)
        rw [← hopen] at h₁
        simp only [List.getElem_map]
        exact Value.Callable.reopen hlen h₁
      · have h₁ := ih
        rw [← hopen] at h₁
        exact Value.Callable.reopen hlen h₁

/-- **`callable` under an instantiation** whose types are closed and
    `callable` at the `Callable` type variables. -/
theorem Value.Callable.subst {D : DeclCtx} {Δ Δ' : TyVarCtx} {σ : Subst}
    (hcl : ∀ a, (σ.ty a).ClosedIn [])
    (hty : ∀ a, TyVarCallable Δ a → (σ.ty a).Callable D Δ') {τ : Value}
    (h : τ.Callable D Δ) : (τ.subst σ).Callable D Δ' := by
  rw [Value.subst_eq_substLifetimes_ty]
  exact Value.Callable.subst_ty (ty := σ.ty) hcl hty (h.substLifetimesMap σ.lft)

/-- The `callable` part of well-formedness under the instantiation of type variables
    (lifetimes unchanged) by closed types satisfying it, `callable` where the type
    variables are `Callable`. -/
theorem Value.WellFormedCS.subst_ty {D : DeclCtx} {Δ Δ' : TyVarCtx} {ty : String → Value}
    (hcl : ∀ a, (ty a).ClosedIn []) (hargs : ∀ a, (ty a).WellFormedCS D Δ')
    (hty : ∀ a, TyVarCallable Δ a → (ty a).Callable D Δ') :
    ∀ τ : Value, τ.WellFormedCS D Δ → (τ.subst ⟨id, ty⟩).WellFormedCS D Δ' := by
  have hsh : (⟨id, ty⟩ : Subst).shift = ⟨id, ty⟩ := Subst.shift_eq_of_LC hcl
  have hopen : ∀ (v : Value) (βs : List Lifetime),
      (v.subst ⟨id, ty⟩).openBody (βs.map some) = (v.openBody (βs.map some)).subst ⟨id, ty⟩ := by
    intro v βs
    rw [Value.openBody, Value.openBody, Value.subst_openLft hcl]
    simp [Function.comp_def]
  intro τ
  induction τ using Value.induct_open with
  | lit l => intro _; simp [Value.subst]
  | symbolic s l => intro _; simp [Value.subst]
  | bot τ ih =>
      intro h
      simp only [Value.subst, Value.WellFormedCS.bot_iff] at h ⊢
      exact ih h
  | var a => intro _; simpa only [Value.subst] using hargs a
  | tuple vs ih =>
      intro h
      simp only [Value.subst, Value.WellFormedCS.tuple_iff, List.forall_mem_map] at h ⊢
      exact fun v hv => ih v hv (h v hv)
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Value.subst, Value.WellFormedCS.mutBorrow_iff] at h ⊢
      exact ⟨ihp h.1, ihc h.2⟩
  | shrBorrow α v ih =>
      intro h
      simp only [Value.subst, Value.WellFormedCS.shrBorrow_iff] at h ⊢
      exact ih h
  | mutLoan α v ih =>
      intro h
      simp only [Value.subst, Value.WellFormedCS.mutLoan_iff] at h ⊢
      exact ih h
  | shrLoan α v ih =>
      intro h
      simp only [Value.subst, Value.WellFormedCS.shrLoan_iff] at h ⊢
      exact ih h
  | box v ih =>
      intro h
      simp only [Value.subst, Value.WellFormedCS.box_iff] at h ⊢
      exact ih h
  | resBorrow α p β f ihp ihf =>
      intro h
      simp only [Value.subst, Value.WellFormedCS.resBorrow_iff] at h ⊢
      exact ⟨ihp h.1, ihf h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Value.subst, Value.WellFormedCS.resLoan_iff] at h ⊢
      exact ⟨ihp h.1, ihc h.2.1, ihf h.2.2⟩
  | ifThenElse s a b iha ihb =>
      intro h
      simp only [Value.subst, Value.WellFormedCS.ifThenElse_iff] at h ⊢
      exact ⟨iha h.1, ihb h.2⟩
  | cons U n vs us ihv ihu =>
      intro h
      simp only [Value.subst, Value.WellFormedCS.cons_iff, List.forall_mem_map] at h ⊢
      exact ⟨fun v hv => ihv v hv (h.1 v hv), fun u hu => ihu u hu (h.2 u hu)⟩
  | adt U βs vs ih =>
      intro h
      rw [Value.WellFormedCS.adt_iff] at h
      simp only [Value.subst]
      rw [Value.WellFormedCS.adt_iff]
      refine ⟨fun U_d hd j hj hcj => ?_, ?_⟩
      · have hj' : j < vs.length := by simpa using hj
        simp only [List.getElem_map]
        exact Value.Callable.subst_ty hcl hty (h.1 U_d hd j hj' hcj)
      · simp only [List.forall_mem_map]
        exact fun v hv => ih v hv (h.2 v hv)
  | fnPtr n C vs τ _ _ ihopen =>
      intro h
      have hcs' := Value.Callable.subst_ty hcl hty (Value.WellFormedCS.fnPtr_iff.mp h).1
      obtain ⟨-, hβ⟩ := Value.WellFormedCS.fnPtr_iff.mp h
      have hCeq : (C.map fun c => (⟨c.shorter.map (LftVar.rename (⟨id, ty⟩ : Subst).lft),
          c.longer.map (LftVar.rename (⟨id, ty⟩ : Subst).lft)⟩ : LftVarConstraint)) = C := by
        simp [LftVar.rename_id_fun]
      have heq : (Value.fnPtr n C vs τ).subst ⟨id, ty⟩ =
          Value.fnPtr n C (vs.map (Value.subst ⟨id, ty⟩)) (τ.subst ⟨id, ty⟩) := by
        simp only [Value.subst, hsh, hCeq]
      rw [heq] at hcs' ⊢
      rw [Value.WellFormedCS.fnPtr_iff]
      refine ⟨hcs', fun βs hβlen => ⟨fun v' hv' => ?_, ?_⟩⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
        rw [hopen]
        exact (ihopen 0 (βs.map some)).1 v hv ((hβ βs hβlen).1 v hv)
      · rw [hopen]
        exact (ihopen 0 (βs.map some)).2 (hβ βs hβlen).2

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
private theorem compat_subst_closed {D : BC.DeclCtx} {σ : BC.Subst}
    (hD : D.WellFormed) (hσc : ∀ x, (σ.ty x).ClosedIn [])
    {a b : BC.Value} (h : BC.Compat D a b) (ha : a.ArityOk D) :
    BC.Compat D (a.subst σ) (b.subst σ) := by
  have hsh := BC.Subst.shift_eq_of_LC hσc
  have hopen : ∀ (γs : List Lifetime) (t : BC.Value),
      (t.subst σ).openBody ((γs.map σ.lft).map some) = (t.openBody (γs.map some)).subst σ := by
    intro γs t
    have hβ : (γs.map some).map (·.map σ.lft) = (γs.map σ.lft).map some := by
      simp only [List.map_map, Function.comp_def, Option.map_some]
    simp only [BC.Value.openBody]
    rw [BC.Value.subst_openLft hσc (γs.map some) t 0, hβ]
  have hCl : ∀ (γs : List Lifetime) (C : List BC.LftVarConstraint),
      BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (γs.map some) C) →
      BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody ((γs.map σ.lft).map some)
        (C.map (fun c => ⟨c.shorter.map (BC.LftVar.rename σ.lft),
          c.longer.map (BC.LftVar.rename σ.lft)⟩))) := by
    intro γs C hC
    have hβ : (γs.map some).map (·.map σ.lft) = (γs.map σ.lft).map some := by
      simp only [List.map_map, Function.comp_def, Option.map_some]
    have hmap := BC.LftVarConstraint.openLft_rename σ.lft 0 (γs.map some) C
    rw [hβ] at hmap
    simp only [BC.LftVarConstraint.openBody] at hC ⊢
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
  | refl hv => subst hv; intro _; exact .refl rfl
  | literalValue hv₀ hv₁ =>
      subst hv₀; subst hv₁
      intro _
      simp only [BC.Value.subst, BC.Literal.Val.toType]
      exact .literalValue rfl rfl
  | symbolic hv _ ih =>
      subst hv
      intro ha
      simp only [BC.Value.subst]
      exact .symbolic rfl (by simpa only [BC.Value.subst] using ih ha)
  | ifThenElse hv _ _ ih₀ ih₁ =>
      subst hv
      intro ha
      simp only [BC.Value.subst]
      exact .ifThenElse rfl (ih₀ ha.1) (ih₁ ha.2)
  | symm hsym ih => intro ha; exact .symm (ih ((BC.Compat.arityOk_iff hD hsym).mpr ha))
  | trans h₀ _ ih₀ ih₁ =>
      intro ha
      exact .trans (ih₀ ha) (ih₁ ((BC.Compat.arityOk_iff hD h₀).mp ha))
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [BC.Value.subst]
      exact .tuple rfl rfl (by simpa using hlen)
        (fun i hi => by
          simp only [List.getElem_map]
          exact ih i (by simpa using hi) (ha.get i (by simpa using hi)))
  | mutBorrow hv₀ hv₁ _ _ ihp ihc =>
      subst hv₀; subst hv₁; intro ha
      simp only [BC.Value.subst, hl]
      exact .mutBorrow rfl rfl (ihp ha.1) (ihc ha.2)
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [BC.Value.subst, hl]
      exact .shrBorrow rfl rfl (ih ha)
  | box hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [BC.Value.subst]
      exact .box rfl rfl (ih ha)
  | mutLoan hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [BC.Value.subst, hl]
      exact .mutLoan rfl (ih ha)
  | shrLoan hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [BC.Value.subst, hl]
      exact .shrLoan rfl (ih ha)
  | resLoan hv₀ _ _ _ ihpc ihcf ih =>
      subst hv₀
      intro ha
      simp only [BC.Value.subst, hl]
      exact .resLoan rfl (ihpc ha.1) (ihcf ha.2.1) (ih ha.2.1)
  | resBorrow hv₀ _ ih =>
      subst hv₀
      intro ha
      simp only [BC.Value.subst, hl]
      exact .resBorrow rfl (by simpa only [BC.Value.subst, hl] using ih ⟨ha.2, ha.1⟩)
  | bot hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [BC.Value.subst]
      exact .bot rfl (ih ha)
  | @adt _ _ T αs αs' _ _ hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [BC.Value.subst, map_ofOpt_rename']
      obtain ⟨_, _, _, hargs⟩ := ha
      exact .adt rfl rfl (by simpa using hlenα) (by simpa using hlen)
        (fun j hj => by
          simp only [List.getElem_map]
          exact ih j (by simpa using hj) (hargs.get j (by simpa using hj)))
  | @consAdt _ _ T U_d n as' ts ts' υs τf
      hv₀ hv₁ hd hlenα hlenArgs hargs hn hf hlenυ _ ihargs ih =>
      subst hv₀; subst hv₁; subst hf
      intro ha
      simp only [BC.Value.subst, map_ofOpt_rename']
      obtain ⟨U_d', hd', hlenSource, hargsSource, hfieldsSource⟩ := ha
      have heq := hd.unique hd'
      subst U_d'
      have hlenτ : U_d.typeVars.length ≤ ts'.length := by omega
      refine .consAdt (τf := (U_d.fieldTypes n as' ts').map (BC.Value.subst σ)) rfl rfl hd
        (by simpa using hlenα) (by simpa using hlenArgs) ?_ hn ?_ ?_ ?_
      · intro j hj
        simp only [List.getElem_map]
        exact ihargs j (by simpa using hj) (hargsSource.get j (by simpa using hj))
      · exact (fieldTypes_subst hD hd hlenτ).symm
      · simpa using hlenυ
      · intro k hk
        simp only [List.getElem_map]
        exact ih k (by simpa using hk) (hfieldsSource.get k (by simpa using hk))
  | @fnPtr _ _ n n' C C' τs₀ τs₀' τ₀ τ₀' γs γs' hv₀ hv₁ hγ hγ' hlen hC hC' _ _ ihs ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [BC.Value.subst]
      rw [hsh]
      refine .fnPtr (γs := γs.map σ.lft) (γs' := γs'.map σ.lft) rfl rfl (by simpa using hγ)
        (by simpa using hγ') (by simpa using hlen) (hCl γs C hC) (hCl γs' C' hC')
        (fun k hk => ?_) ?_
      · simp only [List.getElem_map]
        rw [hopen, hopen]
        exact ihs k (by simpa using hk)
          ((BC.Value.ArityOk.openLft_iff _ _ 0).mpr (ha.1.get k (by simpa using hk)))
      · rw [hopen, hopen]
        exact ih ((BC.Value.ArityOk.openLft_iff _ _ 0).mpr ha.2)

/-- `σ` restricted to the names `N`: the identity on every other type variable. -/
noncomputable def restrictSubst (σ : BC.Subst) (N : Set String) : BC.Subst := by
  classical
  exact { lft := σ.lft, ty := fun x => if x ∈ N then σ.ty x else .var x }

theorem restrictSubst_closed {σ : BC.Subst} {N : Set String}
    (hσ : ∀ x ∈ N, (σ.ty x).ClosedIn []) : ∀ x, ((restrictSubst σ N).ty x).ClosedIn [] := by
  classical
  intro x
  by_cases hx : x ∈ N
  · simp only [restrictSubst, if_pos hx]; exact hσ x hx
  · simp only [restrictSubst, if_neg hx, BC.Value.ClosedIn]

theorem subst_restrictSubst {σ : BC.Subst} {N : Set String} {v : BC.Value}
    (hv : ∀ x ∈ v.typeVars, x ∈ N) : v.subst (restrictSubst σ N) = v.subst σ := by
  classical
  refine subst_congr_ty (σ := restrictSubst σ N) (σ' := σ) rfl fun x hx => ?_
  simp only [restrictSubst, if_pos (hv x hx)]

/-- Compatibility transports along a total substitution whose types at the
    variables of both endpoints are closed. (Without closedness the statement
    fails: opening a function-pointer binder also opens the dangling indices
    of a substituted type.) -/
theorem compat_subst {D : BC.DeclCtx} {σ : BC.Subst} {a b : BC.Value}
    (hD : D.WellFormed) (hσ : ∀ x ∈ a.typeVars ∪ b.typeVars, (σ.ty x).ClosedIn [])
    (ha : a.ArityOk D) (h : BC.Compat D a b) :
    BC.Compat D (a.subst σ) (b.subst σ) := by
  let N : Set String := {x | x ∈ a.typeVars ∪ b.typeVars}
  rw [← subst_restrictSubst (σ := σ) (N := N) (v := a)
      (fun x hx => Finset.mem_union_left _ hx),
    ← subst_restrictSubst (σ := σ) (N := N) (v := b)
      (fun x hx => Finset.mem_union_right _ hx)]
  exact compat_subst_closed hD (restrictSubst_closed hσ) h ha

/-- `compat_subst` between values well formed in `δ`, for a substitution
    closed on the names of `δ`. -/
theorem compat_subst_wfl {D : BC.DeclCtx} {δ : BC.TyVarCtx} {σ : BC.Subst} {a b : BC.Value}
    (hD : D.WellFormed) (hσ : ∀ x ∈ δ.names, (σ.ty x).ClosedIn [])
    (ha : a.WellFormedL D δ) (hb : b.WellFormedL D δ) (h : BC.Compat D a b) :
    BC.Compat D (a.subst σ) (b.subst σ) := by
  refine compat_subst hD (fun x hx => hσ x ?_) ha.arityOk h
  rcases Finset.mem_union.mp hx with hx | hx
  · exact typeVars_mem_names ha x hx
  · exact typeVars_mem_names hb x hx

/-- A substitution mapping every well-formed type of `δ` to a well-formed type
    is closed on the names of `δ`. -/
theorem substClosed_of_wellFormed {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx} {σ : BC.Subst}
    (hσ : ∀ τ : BC.Value, τ.WellFormed D δ → (τ.subst σ).WellFormed D δ') :
    ∀ x ∈ δ.names, (σ.ty x).ClosedIn [] :=
  fun x hx => by
    have h := (hσ (.var x) (BC.Value.WellFormed.var_iff.mpr hx)).closed
    simpa only [BC.Value.subst, BC.Value.Closed] using h

/-- `compat_subst` for a substitution whose types are all closed. -/
theorem compat_subst_of_closed {D : BC.DeclCtx} {σ : BC.Subst} {a b : BC.Value}
    (hD : D.WellFormed) (hσ : ∀ x, (σ.ty x).ClosedIn [])
    (ha : a.ArityOk D) (h : BC.Compat D a b) :
    BC.Compat D (a.subst σ) (b.subst σ) :=
  compat_subst_closed hD hσ h ha

/-- `value_subst_wellFormedLayout` for a substitution whose types are all closed. -/
private theorem value_subst_wellFormedLayout_closed {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : BC.Subst) (hσc : ∀ a, (σ.ty a).ClosedIn [])
    (hσ : ∀ a ∈ δ.names, (σ.applyTy a).WellFormedLayout D δ')
    {τ : BC.Value} (hw : τ.WellFormedLayout D δ) :
    (τ.subst σ).WellFormedLayout D δ' := by
  have hsh := BC.Subst.shift_eq_of_LC hσc
  have hopt : ∀ α : Option Lifetime,
      (BC.LftVar.ofOpt α).map (BC.LftVar.rename σ.lft) = BC.LftVar.ofOpt (α.map σ.lft) := by
    intro α
    cases α with
    | none => rfl
    | some a => rfl
  induction hw with
  | lit he => subst he; rw [BC.Value.subst]; exact .lit rfl
  | var he ha => subst he; rw [BC.Value.subst]; exact hσ _ ha
  | tuple he _ ih =>
      subst he
      rw [BC.Value.subst]
      exact .tuple rfl fun t ht => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact ih u hu
  | @adt _ T αs τs T_d he hd hα hτ _ ih =>
      subst he
      rw [BC.Value.subst]
      refine .adt (αs := αs.map (Option.map σ.lft)) (τs := τs.map (BC.Value.subst σ)) (T_d := T_d) ?_ hd (by simpa using hα)
        (by simpa using hτ) fun t ht => ?_
      · simp only [List.map_map, Function.comp_def, hopt]
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact ih u hu
  | @cons _ T n τs υs T_d he hargs hd hτ hn hlen hcompat hfields iha ihf =>
      subst he
      rw [BC.Value.subst]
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
        have hget : (T_d.fieldTypes n T_d.emptyLftArgs (τs.map (BC.Value.subst σ)))[k] =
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
  | box he _ ih => subst he; rw [BC.Value.subst]; exact .box rfl ih
  | @mutBorrow _ α τ_p τ_c he hc hp _ ihp ihc =>
      subst he
      rw [BC.Value.subst]
      refine .mutBorrow (α := α.map σ.lft) ?_ (compat_subst_of_closed hD hσc hp.arityOk hc) ihp ihc
      simp only [BC.LftVar.monadLift_eq_ofOpt, hopt]
  | @shrBorrow _ α τ he _ ih =>
      subst he
      rw [BC.Value.subst]
      refine .shrBorrow (α := α.map σ.lft) ?_ ih
      simp only [BC.LftVar.monadLift_eq_ofOpt, hopt]
  | @mutLoan _ α τ he _ ih =>
      subst he
      rw [BC.Value.subst]
      refine .mutLoan (α := α.map σ.lft) ?_ ih
      simp only [BC.LftVar.monadLift_eq_ofOpt, hopt]
  | @shrLoan _ α τ he _ ih =>
      subst he
      rw [BC.Value.subst]
      refine .shrLoan (α := α.map σ.lft) ?_ ih
      simp only [BC.LftVar.monadLift_eq_ofOpt, hopt]
  | @resBorrow _ α β τ_p τ_f he hc hp _ ihp ihf =>
      subst he
      rw [BC.Value.subst]
      refine .resBorrow (α := α.map σ.lft) (β := β.map σ.lft) ?_
        (compat_subst_of_closed hD hσc hp.arityOk hc) ihp ihf
      simp only [BC.LftVar.monadLift_eq_ofOpt, hopt]
  | @resLoan _ α β τ_p τ_c τ_f he hpc hpf hp _ _ ihp ihc ihf =>
      subst he
      rw [BC.Value.subst]
      refine .resLoan (α := α.map σ.lft) (β := β.map σ.lft) ?_
        (compat_subst_of_closed hD hσc hp.arityOk hpc) (compat_subst_of_closed hD hσc hp.arityOk hpf) ihp ihc ihf
      simp only [BC.LftVar.monadLift_eq_ofOpt, hopt]
  | bot he _ ih => subst he; rw [BC.Value.subst]; exact .bot rfl ih
  | symbolic he => subst he; rw [BC.Value.subst]; exact .symbolic rfl
  | ifThenElse he hc h₀ _ ih₀ ih₁ =>
      subst he
      rw [BC.Value.subst]
      exact .ifThenElse rfl (compat_subst_of_closed hD hσc h₀.arityOk hc) ih₀ ih₁
  | @fnPtr _ n C τs τ βs he hlen hC _ _ ihs ih =>
      subst he
      rw [BC.Value.subst]
      have hβ : (βs.map some).map (·.map σ.lft) = (βs.map σ.lft).map some := by
        simp only [List.map_map, Function.comp_def, Option.map_some]
      have hopen : ∀ t : BC.Value, (t.subst σ).openBody ((βs.map σ.lft).map some) =
          (t.openBody (βs.map some)).subst σ := by
        intro t
        simp only [BC.Value.openBody]
        rw [BC.Value.subst_openLft hσc (βs.map some) t 0, hβ]
      rw [hsh]
      refine .fnPtr (C := C.map (fun c => ⟨c.shorter.map (BC.LftVar.rename σ.lft),
          c.longer.map (BC.LftVar.rename σ.lft)⟩)) (τs := τs.map (BC.Value.subst σ))
        (τ := τ.subst σ) (βs := βs.map σ.lft) rfl (by simpa using hlen) ?_ (fun t ht => ?_) ?_
      · have hmap := BC.LftVarConstraint.openLft_rename σ.lft 0 (βs.map some) C
        rw [hβ] at hmap
        simp only [BC.LftVarConstraint.openBody] at hC ⊢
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
    (hD : D.WellFormed) (σ : BC.Subst)
    (hσ : ∀ a ∈ δ.names, (σ.applyTy a).WellFormedLayout D δ')
    {τ : BC.Value} (hw : τ.WellFormedLayout D δ) : (τ.subst σ).WellFormedLayout D δ' := by
  classical
  -- restrict `σ` to the declared type variables: its types are then all closed
  let σ' : BC.Subst := ⟨σ.lft, fun a => if a ∈ δ.names then σ.ty a else .var a⟩
  have hσ'c : ∀ a, (σ'.ty a).ClosedIn [] := by
    intro a
    by_cases ha : a ∈ δ.names
    · simp only [σ', if_pos ha]
      exact (hσ a ha).closed _
    · simp only [σ', if_neg ha]
      simp [BC.Value.ClosedIn]
  have hσ'w : ∀ a ∈ δ.names, (σ'.applyTy a).WellFormedLayout D δ' := by
    intro a ha
    simp only [BC.Subst.applyTy, σ', if_pos ha]
    exact hσ a ha
  have heq : τ.subst σ = τ.subst σ' :=
    subst_congr_ty (σ := σ) (σ' := σ') (v := τ) rfl (fun a ha => by
      show σ.ty a = if a ∈ δ.names then σ.ty a else .var a
      rw [if_pos (typeVars_mem_names hw.toL a ha)])
  rw [heq]
  exact value_subst_wellFormedLayout_closed hD σ' hσ'c hσ'w hw

/-- Total substitution preserves the `callable` part of well-formedness when the
    images of the `Callable` type variables are `callable`: `τ.subst σ` is a lifetime
    map followed by a type-only instantiation. -/
theorem value_subst_wellFormedCS {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx} (σ : BC.Subst)
    (hσ : ∀ a ∈ δ.names, (σ.applyTy a).WellFormed D δ')
    (hσcall : ∀ a, BC.TyVarCallable δ a → (σ.applyTy a).Callable D δ')
    {τ : BC.Value} (hw : τ.WellFormed D δ) : (τ.subst σ).WellFormedCS D δ' := by
  classical
  /- Restrict `σ` to the declared type variables (the only ones `τ` mentions); the other
     `Callable` variables are sent to a literal, so that every image is closed. -/
  let σ' : BC.Subst := ⟨σ.lft, fun a => if a ∈ δ.names then σ.ty a else
    if BC.TyVarCallable δ a then .lit .u32 else .var a⟩
  have hσ'c : ∀ a, (σ'.ty a).ClosedIn [] := by
    intro a
    by_cases ha : a ∈ δ.names
    · simp only [σ', if_pos ha]
      exact (hσ a ha).closed
    · by_cases hc : BC.TyVarCallable δ a
      · simp only [σ', if_neg ha, if_pos hc]
        simp [BC.Value.ClosedIn]
      · simp only [σ', if_neg ha, if_neg hc]
        simp [BC.Value.ClosedIn]
  have hσ'cs : ∀ a, (σ'.ty a).WellFormedCS D δ' := by
    intro a
    by_cases ha : a ∈ δ.names
    · simp only [σ', if_pos ha]
      exact (hσ a ha).toCS
    · by_cases hc : BC.TyVarCallable δ a
      · simp only [σ', if_neg ha, if_pos hc]
        simp
      · simp only [σ', if_neg ha, if_neg hc]
        simp
  have hσ'call : ∀ a, BC.TyVarCallable δ a →
      (σ'.ty a).Callable D δ' := by
    intro a hc
    by_cases ha : a ∈ δ.names
    · simp only [σ', if_pos ha]
      exact hσcall a hc
    · simp only [σ', if_neg ha, if_pos hc]
      exact .lit rfl
  have heq : τ.subst σ = τ.subst σ' :=
    subst_congr_ty (σ := σ) (σ' := σ') (v := τ) rfl (fun a ha => by
      show σ.ty a = if a ∈ δ.names then σ.ty a else
        if BC.TyVarCallable δ a then .lit .u32 else .var a
      rw [if_pos (typeVars_mem_names hw.toL a ha)])
  rw [heq, BC.Value.subst_eq_substLifetimes_ty, BC.Value.substLifetimes_eq_mapOpt]
  exact BC.Value.WellFormedCS.subst_ty hσ'c hσ'cs hσ'call _ (hw.toCS.mapOpt _ _)

/-- Total substitution preserves well-formedness when the images of the `Callable`
    type variables are `callable`. -/
theorem value_subst_wellFormed {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : BC.Subst)
    (hσ : ∀ a ∈ δ.names, (σ.applyTy a).WellFormed D δ')
    (hσcall : ∀ a, BC.TyVarCallable δ a → (σ.applyTy a).Callable D δ')
    {τ : BC.Value} (hw : τ.WellFormed D δ) : (τ.subst σ).WellFormed D δ' :=
  BC.Value.WellFormed.iff_layout_CS.mpr
    ⟨value_subst_wellFormedLayout hD σ (fun a ha => (hσ a ha).toLayout) hw.toLayout,
      value_subst_wellFormedCS σ hσ hσcall hw⟩

/-- `value_subst_wellFormedLayout`, split form. -/
theorem value_subst_wellFormedV {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : BC.Subst)
    (hσ : ∀ a ∈ δ.names, (σ.applyTy a).WellFormedV D δ')
    {τ : BC.Value} (hw : τ.WellFormedV D δ) : (τ.subst σ).WellFormedV D δ' :=
  (value_subst_wellFormedLayout hD σ (fun a ha => (hσ a ha).toLayout) hw.toLayout).toV

/-- A substitution preserving full well-formedness preserves its split form: it maps
    the declared type variables to well-formed types. -/
theorem subst_wellFormedV_of_full {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx}
    (hD : D.WellFormed) {σ : BC.Subst}
    (hwf : ∀ υ : BC.Value, υ.WellFormed D δ → (υ.subst σ).WellFormed D δ')
    (υ : BC.Value) (hw : υ.WellFormedV D δ) : (υ.subst σ).WellFormedV D δ' :=
  value_subst_wellFormedV hD σ (fun a ha => by
    simpa only [BC.Value.subst, BC.Subst.applyTy] using
      (hwf (.var a) (BC.Value.WellFormed.var_iff.mpr ha)).toV) hw

/-- A substitution preserving full well-formedness preserves recursive
    well-formedness of closed values. -/
theorem subst_wellFormedL_of_full {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx}
    (hD : D.WellFormed) {σ : BC.Subst}
    (hwf : ∀ υ : BC.Value, υ.WellFormed D δ → (υ.subst σ).WellFormed D δ')
    (υ : BC.Value) (hw : υ.WellFormedL D δ) (hc : υ.Closed := by lcv_close) :
    (υ.subst σ).WellFormedL D δ' :=
  (subst_wellFormedV_of_full hD hwf υ ⟨hc, hw⟩).2

/-- Instantiation preserves lifetime validity when each occurring binder is
    replaced by an actually live name or an actually valid closed type. -/
theorem subst_allValid_of_support :
    ∀ (τ : BC.Value) {Γ : BC.LftCtx} {σ : BC.Subst}, τ.Closed →
      (∀ α ∈ τ.allLifetimes, BC.LftLive Γ (σ.applyLft α)) →
      (∀ a ∈ τ.typeVars, (σ.applyTy a).AllValidLifetimes Γ ∧ (σ.applyTy a).Closed) →
      (τ.subst σ).AllValidLifetimes Γ := by
  have hopt : ∀ {Γ : BC.LftCtx} {σ : BC.Subst} {α : Option BC.LftVar},
      BC.LftVar.ClosedIn [] α →
      (∀ x ∈ BC.LftVar.freeLifetimes α, BC.LftLive Γ (σ.applyLft x)) →
      ∃ a : Option Lifetime, α.map (BC.LftVar.rename σ.lft) = BC.LftVar.ofOpt a ∧
        BC.LftLiveOpt Γ a := by
    intro Γ σ α hc hl
    rcases α with _ | ⟨x⟩ | ⟨d, i⟩
    · exact ⟨none, rfl, trivial⟩
    · exact ⟨some (σ.lft x), rfl, hl x (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])⟩
    · simp [BC.LftVar.ClosedIn] at hc
  have hmemTV : ∀ {xs : List BC.Value} {x : BC.Value}, x ∈ xs → ∀ a ∈ x.typeVars,
      a ∈ xs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ := by
    intro xs x hx a ha
    exact ((forall_foldl_union (fun b => b ∈ xs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅)
      BC.Value.typeVars xs ∅).mp (fun b hb => hb)).2 x hx a ha
  refine BC.Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro l Γ σ _ _ _; simp only [BC.Value.subst]; exact .lit rfl
  case symbolic => intro s l Γ σ _ _ _; simp only [BC.Value.subst]; exact .symbolic rfl
  case bot => intro τ _ Γ σ _ _ _; simp only [BC.Value.subst]; exact .bot rfl
  case var =>
    intro a Γ σ _ _ ht
    simpa only [BC.Value.subst, BC.Subst.applyTy] using (ht a (by simp [BC.Value.typeVars])).1
  case tuple =>
    intro τs ih Γ σ hc hl ht
    simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hc
    simp only [BC.Value.allLifetimes] at hl
    simp only [BC.Value.subst]
    refine .tuple rfl fun i hi => ?_
    simp only [List.length_map] at hi
    have hm := List.getElem_mem hi
    simp only [List.getElem_map]
    exact ih _ hm (hc _ hm) (allLifetimes_support_of_mem hl hm)
      (fun a ha => ht a (by simp only [BC.Value.typeVars]; exact hmemTV hm a ha))
  case box =>
    intro τ ih Γ σ hc hl ht
    simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
    simp only [BC.Value.allLifetimes] at hl
    simp only [BC.Value.subst]
    exact .box rfl (ih hc hl (fun a ha => ht a (by simp only [BC.Value.typeVars]; tauto)))
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ σ hc hl ht
    simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
    simp only [BC.Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at hl
    simp only [BC.Value.subst]
    exact .ifThenElse rfl (ih₀ hc.1 hl.1 (fun a ha => ht a (by simp only [BC.Value.typeVars, Finset.mem_union]; tauto))) (ih₁ hc.2 hl.2 (fun a ha => ht a (by simp only [BC.Value.typeVars, Finset.mem_union]; tauto)))
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ σ hc hl ht
    simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
    simp only [BC.Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at hl
    obtain ⟨a, ha, hla⟩ := hopt hc.1 hl.1.1
    simp only [BC.Value.subst, ha]
    exact .mutBorrow (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hla
      (ihp hc.2.1 hl.1.2 (fun a ha => ht a (by simp only [BC.Value.typeVars, Finset.mem_union]; tauto))) (ihc hc.2.2 hl.2 (fun a ha => ht a (by simp only [BC.Value.typeVars, Finset.mem_union]; tauto)))
  case shrBorrow =>
    intro α τ ih Γ σ hc hl ht
    simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
    simp only [BC.Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at hl
    obtain ⟨a, ha, hla⟩ := hopt hc.1 hl.1
    simp only [BC.Value.subst, ha]
    exact .shrBorrow (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hla (ih hc.2 hl.2 (fun a ha => ht a (by simp only [BC.Value.typeVars]; tauto)))
  case mutLoan =>
    intro α τ ih Γ σ hc hl ht
    simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
    simp only [BC.Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at hl
    obtain ⟨a, ha, hla⟩ := hopt hc.1 hl.1
    simp only [BC.Value.subst, ha]
    exact .mutLoan (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hla (ih hc.2 hl.2 (fun a ha => ht a (by simp only [BC.Value.typeVars]; tauto)))
  case shrLoan =>
    intro α τ ih Γ σ hc hl ht
    simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
    simp only [BC.Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at hl
    obtain ⟨a, ha, hla⟩ := hopt hc.1 hl.1
    simp only [BC.Value.subst, ha]
    exact .shrLoan (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hla (ih hc.2 hl.2 (fun a ha => ht a (by simp only [BC.Value.typeVars]; tauto)))
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ σ hc hl ht
    simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
    simp only [BC.Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at hl
    obtain ⟨a, ha, hla⟩ := hopt hc.1 hl.1.1.1
    obtain ⟨b, hb, hlb⟩ := hopt hc.2.2.1 hl.1.2
    simp only [BC.Value.subst, ha, hb]
    exact .resBorrow (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hla hlb
      (ihp hc.2.1 hl.1.1.2 (fun a ha => ht a (by simp only [BC.Value.typeVars, Finset.mem_union]; tauto))) (ihf hc.2.2.2 hl.2 (fun a ha => ht a (by simp only [BC.Value.typeVars, Finset.mem_union]; tauto)))
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ σ hc hl ht
    simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
    simp only [BC.Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at hl
    obtain ⟨a, ha, hla⟩ := hopt hc.1 hl.1.1.1.1
    obtain ⟨b, hb, hlb⟩ := hopt hc.2.2.2.1 hl.1.2
    simp only [BC.Value.subst, ha, hb]
    exact .resLoan (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hla hlb
      (ihp hc.2.1 hl.1.1.1.2 (fun a ha => ht a (by simp only [BC.Value.typeVars, Finset.mem_union]; tauto))) (ihc hc.2.2.1 hl.1.1.2 (fun a ha => ht a (by simp only [BC.Value.typeVars, Finset.mem_union]; tauto))) (ihf hc.2.2.2.2 hl.2 (fun a ha => ht a (by simp only [BC.Value.typeVars, Finset.mem_union]; tauto)))
  case adt =>
    intro T αs τs ih Γ σ hc hl ht
    simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hc
    simp only [BC.Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at hl
    have hαs : αs.map (fun α => α.map (BC.LftVar.rename σ.lft)) =
        ((αs.map BC.LftVar.toFree?).map (Option.map σ.lft)).map BC.LftVar.ofOpt := by
      simp only [List.map_map]
      refine List.map_congr_left fun α hα => ?_
      simp only [Function.comp_apply, ← BC.LftVar.map_rename_ofOpt,
        BC.LftVar.Closed.ofOpt_toFree? (hc.1 α hα)]
    simp only [BC.Value.subst, hαs]
    refine .adt rfl (fun i hi => ?_) (fun j hj => ?_)
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      have hm := List.getElem_mem hi
      rcases hx : BC.LftVar.toFree? αs[i] with _ | x
      · trivial
      · simp only [Option.map_some]
        refine hl.1 _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨αs[i], hm, ?_⟩))
        simp [hx]
    · simp only [List.length_map] at hj
      have hm := List.getElem_mem hj
      simp only [List.getElem_map]
      exact ih _ hm (hc.2 _ hm) (allLifetimes_support_of_mem hl.2 hm)
        (fun a ha => ht a (by simp only [BC.Value.typeVars]; exact hmemTV hm a ha))
  case cons =>
    intro T n τs υs _ ihυ Γ σ hc hl ht
    simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hc
    simp only [BC.Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at hl
    simp only [BC.Value.subst]
    refine .cons rfl fun k hk => ?_
    simp only [List.length_map] at hk
    have hm := List.getElem_mem hk
    simp only [List.getElem_map]
    exact ihυ _ hm (hc.2 _ hm) (allLifetimes_support_of_mem hl.2 hm)
      (((forall_foldl_union _ _ _ ∅).mp (fun a ha => ht a (by simp only [BC.Value.typeVars, Finset.mem_union]; tauto))).2 _ hm)
  case fnPtr =>
    intro n C υs υ _ _ ihopen Γ σ hc hl ht
    -- restrict the substitution to the type variables of the pointer: its types are closed
    classical
    let σ₀ : BC.Subst := ⟨σ.lft, fun a => if a ∈ (BC.Value.fnPtr n C υs υ).typeVars then σ.ty a
      else .var a⟩
    have hσ₀ : (BC.Value.fnPtr n C υs υ).subst σ = (BC.Value.fnPtr n C υs υ).subst σ₀ :=
      subst_congr_ty (σ := σ) (σ' := σ₀) rfl fun a ha => by simp only [σ₀, if_pos ha]
    have hσ₀c : ∀ a, (σ₀.ty a).ClosedIn [] := by
      intro a
      by_cases ha : a ∈ (BC.Value.fnPtr n C υs υ).typeVars
      · simp only [σ₀, if_pos ha]; exact (ht a ha).2
      · simp only [σ₀, if_neg ha]; simp [BC.Value.ClosedIn]
    obtain ⟨βs, hβ⟩ := BC.Fresh.exists (Γ.lifetimes ∪
      ((BC.Value.fnPtr n C υs υ).subst σ₀).allLifetimes ∪
      (BC.Value.fnPtr n C υs υ).allLifetimes) n
    -- the renaming fixing the opening lifetimes
    let σ' : BC.Subst := ⟨fun x => if x ∈ βs then x else σ.lft x, σ₀.ty⟩
    have hβυ : ∀ β ∈ βs, β ∉ (BC.Value.fnPtr n C υs υ).allLifetimes := fun β hb hm =>
      hβ.not_mem hb (Finset.mem_union_right _ hm)
    obtain ⟨hCv, hυsv, hυv⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := υs) (τ := υ)
    have hagree : ∀ w : BC.Value, (∀ x ∈ w.allLifetimes,
        x ∈ (BC.Value.fnPtr n C υs υ).allLifetimes) → w.subst σ' = w.subst σ₀ := by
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
    have hopen : ∀ w : BC.Value, (∀ x ∈ w.allLifetimes,
        x ∈ (BC.Value.fnPtr n C υs υ).allLifetimes) →
        (w.subst σ₀).openBody (βs.map some) = (w.openBody (βs.map some)).subst σ' := by
      intro w hw
      rw [← hagree w hw, BC.Value.openBody, BC.Value.openBody,
        BC.Value.subst_openLft hσ'c (βs.map some) w 0, hβmap]
    have hshift : σ₀.shift = σ₀ := BC.Subst.shift_eq_of_LC hσ₀c
    have hlenβ : (βs.map some).length = n := by simp [hβ.1]
    -- the hypotheses at the opened components
    have hlive' : ∀ w : BC.Value, (∀ x ∈ w.allLifetimes,
        x ∈ (BC.Value.fnPtr n C υs υ).allLifetimes) →
        ∀ x ∈ (w.openBody (βs.map some)).allLifetimes,
          BC.LftLive (Γ.addLives βs) (σ'.applyLft x) := by
      intro w hw x hx
      rw [BC.LftLive.addLives_iff]
      rcases BC.Value.mem_allLifetimes_openBody hx with hx | hx
      · have hxβ : x ∉ βs := fun hb => hβυ x hb (hw x hx)
        simp only [BC.Subst.applyLft, σ', if_neg hxβ]
        exact Or.inl (hl x (hw x hx))
      · simp only [BC.Subst.applyLft, σ', if_pos hx]
        exact Or.inr hx
    have hty' : ∀ w : BC.Value, (∀ a ∈ w.typeVars, a ∈ (BC.Value.fnPtr n C υs υ).typeVars) →
        ∀ a ∈ (w.openBody (βs.map some)).typeVars,
          (σ'.applyTy a).AllValidLifetimes (Γ.addLives βs) ∧ (σ'.applyTy a).Closed := by
      intro w hw a ha
      rw [BC.Value.openBody, BC.Value.typeVars_openLft] at ha
      have ha' := hw a ha
      simp only [BC.Subst.applyTy, σ', σ₀, if_pos ha']
      exact ⟨BC.Value.AllValidLifetimes.monoLive
        (fun x hx => BC.LftLive.addLives_iff.mpr (Or.inl hx)) (ht a ha').1, (ht a ha').2⟩
    rw [hσ₀]
    simp only [BC.Value.subst, hshift]
    refine .fnPtr rfl (hβ.mono fun x hx => ?_) ?_ (fun i hi => ?_) ?_
    · simp only [BC.Value.subst, hshift, Finset.mem_union] at hx ⊢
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
          · have hxβ : x ∉ βs := fun hb => hβυ x hb (hCv x (ha x (by
              simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])))
            simp only [Option.map_some, BC.LftVar.rename, σ', if_neg hxβ]
          · rfl
        rw [hx c.shorter fun x hm => BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hm⟩,
          hx c.longer fun x hm => BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hm⟩]
      have hCeq : BC.LftVarConstraint.openBody (βs.map some)
          (C.map fun c => (⟨c.shorter.map (BC.LftVar.rename σ.lft),
            c.longer.map (BC.LftVar.rename σ.lft)⟩ : BC.LftVarConstraint)) =
          (BC.LftVarConstraint.openBody (βs.map some) C).map fun c =>
            (⟨c.shorter.map (BC.LftVar.rename σ'.lft),
              c.longer.map (BC.LftVar.rename σ'.lft)⟩ : BC.LftVarConstraint) := by
        rw [List.map_congr_left hrn, BC.LftVarConstraint.openBody, BC.LftVarConstraint.openBody,
          BC.LftVarConstraint.openLft_rename, hβmap]
      have hCcl : BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (βs.map some) C) :=
        BC.LftVarConstraint.closed_openBody_of_closedIn hβ.1
          (show (BC.Value.fnPtr n C υs υ).ClosedIn [] from hc).1
      intro c hc'
      rw [hCeq] at hc'
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨a, ha⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp (hCcl c₀ hc₀).1
      obtain ⟨b, hb⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp (hCcl c₀ hc₀).2
      have hlv : ∀ (e : Option BC.LftVar) (o : Option Lifetime), e = BC.LftVar.ofOpt o →
          (∀ x, o = some x → x ∈ BC.LftVarConstraint.lifetimes C ∨ x ∈ βs) →
          BC.LftLiveOpt (Γ.addLives βs) (o.map σ'.lft) := by
        intro e o _ ho
        rcases o with _ | x
        · trivial
        · show BC.LftLive (Γ.addLives βs) (σ'.lft x)
          rw [BC.LftLive.addLives_iff]
          rcases ho x rfl with hx | hx
          · have hxβ : x ∉ βs := fun hb => hβυ x hb (hCv x hx)
            simp only [σ', if_neg hxβ]
            exact Or.inl (hl x (hCv x hx))
          · simp only [σ', if_pos hx]
            exact Or.inr hx
      obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hc₀
      have hfree : ∀ (e : Option BC.LftVar) (o : Option Lifetime),
          (∀ x ∈ BC.LftVar.freeLifetimes e, x ∈ BC.LftVarConstraint.lifetimes C) →
          e.bind (BC.LftVar.openLft 0 (βs.map some)) = BC.LftVar.ofOpt o →
          ∀ x, o = some x → x ∈ BC.LftVarConstraint.lifetimes C ∨ x ∈ βs := by
        intro e o he heq x hx
        subst hx
        have hm : x ∈ BC.LftVar.freeLifetimes (e.bind (BC.LftVar.openLft 0 (βs.map some))) := by
          rw [heq]; simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
        exact (BC.LftVar.mem_freeLifetimes_openLft hm).imp_left (he x)
      refine ⟨a.map σ'.lft, b.map σ'.lft, ?_, hlv _ a ha (hfree _ a (fun x hm =>
        BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₁, hc₁, Or.inl hm⟩) ha),
        hlv _ b hb (hfree _ b (fun x hm =>
        BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₁, hc₁, Or.inr hm⟩) hb)⟩
      simp only at ha hb
      simp only [ha, hb, BC.LftVar.map_rename_ofOpt, BC.LftVar.monadLift_eq_ofOpt]
    · simp only [List.length_map] at hi
      have hm := List.getElem_mem hi
      simp only [List.getElem_map]
      have hw := hυsv _ hm
      rw [hopen _ hw]
      refine (ihopen 0 (βs.map some)).1 _ hm ?_ (hlive' _ hw) (hty' _ fun a ha => ?_)
      · exact (BC.Value.closedIn_iff_openBody hβ.1 _).mp
          ((show (BC.Value.fnPtr n C υs υ).ClosedIn [] from hc).2.1 |>
            fun h => (BC.Values.LC_iff.mp h) _ hm)
      · simp only [BC.Value.typeVars]
        exact Finset.mem_union_left _ (hmemTV hm a ha)
    · rw [hopen _ hυv]
      refine (ihopen 0 (βs.map some)).2 ?_ (hlive' _ hυv) (hty' _ fun a ha => ?_)
      · exact (BC.Value.closedIn_iff_openBody hβ.1 _).mp
          (show (BC.Value.fnPtr n C υs υ).ClosedIn [] from hc).2.2
      · simp only [BC.Value.typeVars, Finset.mem_union]
        exact Or.inr ha

theorem signature_subst_allValid {D : BC.DeclCtx} {f_d : BC.FunDecl}
    {Γ : BC.LftCtx} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    (hwf : f_d.WellFormed D)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hαs : ∀ α ∈ αs, BC.LftLive Γ α)
    (hτs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) (hτc : ∀ τ ∈ τs, τ.Closed)
    {τ : BC.Value} (hτ : τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output]) :
    (τ.subst σ).AllValidLifetimes Γ := by
  obtain ⟨hl, ht⟩ := hwf.2.2.2.2.1 τ hτ
  apply subst_allValid_of_support τ
  · exact (hwf.2.2.2.2.2.2.2.2.2.2.1 τ (by grind)).closed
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
  ∀ {name : String} {τ : BC.Value}, Δ.types name = some τ → τ.Closed

theorem TyVarCtx.WellFormed.typesClosed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (h : TyVarCtx.WellFormed D Δ Γ) : Δ.TypesClosed :=
  fun hτ => (h.typesWf hτ).closed

/-- The layout substitution of a context with closed concretizations is closed
    (stated over any support, as `Call.compat_subst` consumes it). -/
theorem TyVarCtx.TypesClosed.substClosed {Δ : TyVarCtx} (h : Δ.TypesClosed)
    {s : Finset String} : ∀ x ∈ s, (Δ.layoutSubst.ty x).ClosedIn [] := by
  intro x _
  simp only [TyVarCtx.layoutSubst]
  cases hx : Δ.types x with
  | none => simp only [Option.getD_none, BC.Value.ClosedIn]
  | some τ => simpa only [Option.getD_some, BC.Value.Closed] using h hx

/- `types_closed` (`Tactics/TypesClosed`): the predicate itself, or the proof-side
   well-formedness of `Δ`. -/
macro_rules
  | `(tactic| types_closed) =>
    `(tactic| first
      | assumption
      | exact BorrowCheck.LLBCA.TyVarCtx.WellFormed.typesClosed (by assumption))

/-- `Call.compat_subst` along the layout substitution `σ_Δ` of a context with
    closed concretizations. -/
theorem Call.compat_layout {D : BC.DeclCtx} {Δ : TyVarCtx} {a b : BC.Value}
    (hD : D.WellFormed) (ha : a.ArityOk D) (h : BC.Compat D a b)
    (hΔc : Δ.TypesClosed := by types_closed) :
    BC.Compat D (a.subst Δ.layoutSubst) (b.subst Δ.layoutSubst) :=
  Call.compat_subst hD hΔc.substClosed ha h

end BorrowCheck.LLBCA

end
