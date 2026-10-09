module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyEndContext
public import BorrowCheck.BC.Proofs.Substitution

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private noncomputable def finiteDecl (F : Finset Lifetime) (B : Finset String) : BC.TypeDecl :=
  { lifetimes := F.toList.map (fun α => ⟨α, .invariant⟩)
    typeVars := B.toList.map (fun a => ⟨a, .invariant⟩)
    constructors := []
    move := none
    callable := B.toList.map (fun _ => false)
    hasCallable := false
    forget := B.toList.map (fun _ => false)
    lifetimeConstraints := ∅ }

private theorem finiteDecl_lftArg {F : Finset Lifetime} {B : Finset String} {σ : BC.Subst}
    {α : Lifetime} (ha : α ∈ F) :
    (finiteDecl F B).lftArg (F.toList.map (fun β => some (σ.applyLft β))) α =
      some (σ.applyLft α) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha)
  have hn : ((finiteDecl F B).lifetimes.map BC.LftBinder.name).Nodup := by
    simpa [finiteDecl, Function.comp_def] using Finset.nodup_toList F
  have hi' : i < (finiteDecl F B).lifetimes.length := by simpa [finiteDecl] using hi
  have hl := BC.TypeDecl.lftArg_getElem
    (αs := F.toList.map (fun β => some (σ.applyLft β))) hn hi'
  simpa [finiteDecl, List.getElem?_eq_getElem hi] using hl

private theorem finiteDecl_lftArg_none {F : Finset Lifetime} {B : Finset String}
    {αs : List (Option Lifetime)} {α : Lifetime} (ha : α ∉ F) :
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
    BC.LftSubstOk (finiteDecl F B) (F.toList.map (fun β => some (σ.applyLft β))) Ξ Γ := by
  have hd : ∀ {α}, BC.LftDead Ξ α →
      BC.LftDead Γ (α.bind ((finiteDecl F B).lftArg
        (F.toList.map (fun β => some (σ.applyLft β))))) := by
    intro α ha
    cases ha with
    | empty => exact .empty
    | @mem α hn =>
        simp only [Option.bind_some]
        by_cases ha : α ∈ F
        · rw [finiteDecl_lftArg ha]
          exact hm.dead (.mem hn)
        · rw [finiteDecl_lftArg_none ha]
          exact .empty
  refine ⟨?_, hd⟩
  intro α β hl
  induction hl with
  | refl he =>
      exact .refl (congrArg (fun α => α.bind ((finiteDecl F B).lftArg
        (F.toList.map (fun β => some (σ.applyLft β))))) he)
  | @assum α β hc =>
      simp only [Option.bind_some, finiteDecl_lftArg (hsupport (Ξ.liveValid ⟨α, β⟩ hc).1),
        finiteDecl_lftArg (hsupport (Ξ.liveValid ⟨α, β⟩ hc).2)]
      exact hm.le (.assum hc)
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe ha => exact .deadLe (hd ha)

/- The adapter covers every source-live name and every literal endpoint/index
name. Erasure outside it is confined to the auxiliary substitution derivation;
the observable values and index are exactly the total substitution. -/
private theorem exists_exact_adapter {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx}
    {Ξ Γ : BC.LftCtx} {σ : BC.Subst} (B : Finset String) (Α : BC.LftSet)
    (vs : List BC.Value)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hbound : ∀ a, BC.TyVarForget Δ_d a → a ∈ B)
    (hvars : ∀ a, BC.TyVarForget Δ_d a →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy a)) :
    ∃ T_d αs τs,
      BC.SubstOk D Δ Δ_d T_d αs τs Ξ Γ ∧
      (∀ v ∈ vs, v.subst σ = v.substDecl T_d αs τs) ∧
      Α.image (fun α => α.bind (T_d.lftArg αs)) = Α.image (Option.map σ.applyLft) := by
  classical
  let F := Ξ.live ∪ Α.biUnion (fun α => α.toList.toFinset) ∪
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
  refine ⟨finiteDecl F B', F.toList.map (fun α => some (σ.applyLft α)),
    B'.toList.map σ.applyTy, ?_, ?_, ?_⟩
  · refine ⟨finiteDecl_lftSubstOk hsupport hm, ?_⟩
    intro a ha
    rw [finiteDecl_tyArg (Finset.mem_union_left _ (hbound a ha))]
    exact hvars a ha
  · intro v hv
    exact subst_eq_substDecl_of_support v
      (fun _ ha => finiteDecl_lftArg (hFV v hv ha))
      (fun _ ha => finiteDecl_tyArg (hBV v hv ha))
  · apply Finset.image_congr
    intro α ha
    cases α with
    | none => rfl
    | some α =>
        have hf : α ∈ F := Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨some α, ha, by simp⟩))
        exact finiteDecl_lftArg hf

/-- Reuse declaration substitution without erasing any lifetime or type
variable in either actual endpoint, including bottom metadata. -/
theorem subtype_subst {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {Α : BC.LftSet} {a b : BC.Value}
    (hD : D.WellFormed) (B : Finset String)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hbound : ∀ x, BC.TyVarForget Δ_d x → x ∈ B)
    (hvars : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy x))
    (ha : a.ArityOk D) (hb : b.ArityOk D) (h : BC.Subtype D Δ_d Ξ Α a b) :
    BC.Subtype D Δ Γ (Α.image (Option.map σ.applyLft)) (a.subst σ) (b.subst σ) := by
  obtain ⟨T_d, αs, τs, hok, he, hi⟩ :=
    exists_exact_adapter B Α [a, b] hm hbound hvars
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
    (ha : a.ArityOk D) (h : BC.Forgettable D Δ_d Ξ Α inside a) :
    BC.Forgettable D Δ Γ (Α.image (Option.map σ.applyLft)) inside (a.subst σ) := by
  obtain ⟨T_d, αs, τs, hok, he, hi⟩ :=
    exists_exact_adapter B Α [a] hm hbound hvars
  have hs := BC.Forgettable.substDecl (T_d := T_d) (αs := αs) (ρs := τs) hD h Γ hok ha
  rw [hi, ← he a (by simp)] at hs
  exact hs

theorem compat_subst {D : BC.DeclCtx} {σ : BC.Subst} {a b : BC.Value}
    (hD : D.WellFormed) (ha : a.ArityOk D) (h : BC.Compat D a b) :
    BC.Compat D (a.subst σ) (b.subst σ) := by
  let F := a.allLifetimes ∪ b.allLifetimes
  let B := a.typeVars ∪ b.typeVars
  have he₀ : a.subst σ = a.substDecl (finiteDecl F B)
      (F.toList.map (fun α => some (σ.applyLft α))) (B.toList.map σ.applyTy) :=
    subst_eq_substDecl_of_support a
      (fun _ ha => finiteDecl_lftArg (Finset.mem_union_left _ ha))
      (fun _ ha => finiteDecl_tyArg (Finset.mem_union_left _ ha))
  have he₁ : b.subst σ = b.substDecl (finiteDecl F B)
      (F.toList.map (fun α => some (σ.applyLft α))) (B.toList.map σ.applyTy) :=
    subst_eq_substDecl_of_support b
      (fun _ hb => finiteDecl_lftArg (Finset.mem_union_right _ hb))
      (fun _ hb => finiteDecl_tyArg (Finset.mem_union_right _ hb))
  rw [he₀, he₁]
  exact BC.Compat.substDecl hD h ha

/-- Shared subtyping transports along a total substitution. The shared
`FnPtr` rule compares components with regular subtyping, so the selected type
arguments must be forgettable, as for `subtype_subst`. -/
theorem sharedSubtype_subst {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {a b : BC.Value}
    (hD : D.WellFormed) (B : Finset String)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hbound : ∀ x, BC.TyVarForget Δ_d x → x ∈ B)
    (hvars : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy x))
    (ha : a.ArityOk D) (hb : b.ArityOk D) (h : BC.SharedSubtype D Δ_d Ξ a b) :
    BC.SharedSubtype D Δ Γ (a.subst σ) (b.subst σ) := by
  obtain ⟨T_d, αs, τs, hok, he, _⟩ :=
    exists_exact_adapter B ∅ [a, b] hm hbound hvars
  have hs := BC.SharedSubtype.substDecl (T_d := T_d) (αs := αs) (ρs := τs) hD h Γ hok ha hb
  rw [← he a (by simp), ← he b (by simp)] at hs
  exact hs

private theorem exists_value_adapter (σ : BC.Subst) (vs : List BC.Value)
    (αs : List (Option Lifetime)) :
    ∃ S βs υs,
      (∀ v ∈ vs, v.subst σ = v.substDecl S βs υs) ∧
      αs.map (fun α => α.bind (S.lftArg βs)) = αs.map (Option.map σ.applyLft) := by
  classical
  let F := vs.toFinset.biUnion BC.Value.allLifetimes ∪
    αs.toFinset.biUnion (fun α => α.toList.toFinset)
  let B := vs.toFinset.biUnion BC.Value.typeVars
  let βs := F.toList.map (fun β => some (σ.applyLft β))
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
  cases α with
  | none => rfl
  | some α =>
      exact finiteDecl_lftArg (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨some α, List.mem_toFinset.mpr ha, by simp⟩))

/-- Constructor instantiation commutes exactly with total body substitution,
including field bottom metadata and actual type arguments. -/
theorem fieldTypes_subst {D : BC.DeclCtx} {σ : BC.Subst} {T : String}
    {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hlen : T_d.typeVars.length ≤ τs.length) :
    (T_d.fieldTypes n αs τs).map (BC.Value.subst σ) =
      T_d.fieldTypes n (αs.map (Option.map σ.applyLft)) (τs.map (BC.Value.subst σ)) := by
  obtain ⟨S, βs, υs, he, hl⟩ := exists_value_adapter σ (T_d.fieldTypes n αs τs ++ τs) αs
  have hv : τs.map (BC.Value.subst σ) = τs.map (BC.Value.substDecl S βs υs) :=
    List.map_congr_left (fun v hv => he v (List.mem_append_right _ hv))
  have hf : (T_d.fieldTypes n αs τs).map (BC.Value.subst σ) =
      (T_d.fieldTypes n αs τs).map (BC.Value.substDecl S βs υs) :=
    List.map_congr_left (fun v hv => he v (List.mem_append_left _ hv))
  rw [hf, BC.TypeDecl.fieldTypes_substDecl hD hd hlen, hl, ← hv]

theorem substDecl_subst {σ : BC.Subst} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {τ : BC.Value}
    (hlen : T_d.typeVars.length ≤ τs.length) (hscope : τ.typeVars ⊆ T_d.boundTypeVars) :
    (τ.substDecl T_d αs τs).subst σ =
      τ.substDecl T_d (αs.map (Option.map σ.applyLft)) (τs.map (BC.Value.subst σ)) := by
  obtain ⟨S, βs, υs, he, hl⟩ := exists_value_adapter σ (τ.substDecl T_d αs τs :: τs) αs
  have hv : τs.map (BC.Value.subst σ) = τs.map (BC.Value.substDecl S βs υs) :=
    List.map_congr_left (fun v hv => he v (List.mem_cons_of_mem _ hv))
  rw [he _ (List.mem_cons_self ..), BC.Value.substituteDecl_comp hlen hscope, hl, ← hv]

theorem value_subst_wellFormed {D : BC.DeclCtx} {δ δ' : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : BC.Subst)
    (hσ : ∀ a ∈ δ.names, (σ.applyTy a).WellFormed D δ')
    {τ : BC.Value} (hw : τ.WellFormed D δ) : (τ.subst σ).WellFormed D δ' := by
  induction τ using BC.Value.induct with
  | symbolic s l => simp [BC.Value.subst]
  | ifThenElse s left right ihl ihr =>
      obtain ⟨hc, hl, hr⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hw
      rw [BC.Value.subst]
      exact BC.Value.WellFormed.ifThenElse_iff.mpr
        ⟨compat_subst hD hl.arityOk hc, ihl hl, ihr hr⟩
  | lit l => simp [BC.Value.subst]
  | var a =>
      rw [BC.Value.subst]
      exact hσ a (BC.Value.WellFormed.var_iff.mp hw)
  | fnPtr ts t ihs ih =>
      simp only [BC.Value.WellFormed] at hw
      rw [BC.Value.subst, BC.Value.WellFormed]
      refine ⟨fun u hu => ?_, ih hw.2⟩
      obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hu
      exact ihs w hw' (hw.1 w hw')
  | tuple ts ih =>
      simp only [BC.Value.subst, BC.Value.WellFormed.tuple_iff]
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact ih u hu ((BC.Value.WellFormed.tuple_iff.mp hw) u hu)
  | mutBorrow α p c ihp ihc =>
      obtain ⟨hc, hp, hwc⟩ := BC.Value.WellFormed.mutBorrow_iff.mp hw
      rw [BC.Value.subst]
      exact BC.Value.WellFormed.mutBorrow_iff.mpr
        ⟨compat_subst hD hp.arityOk hc, ihp hp, ihc hwc⟩
  | resLoan α p c β f ihp ihc ihf =>
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := BC.Value.WellFormed.resLoan_iff.mp hw
      rw [BC.Value.subst]
      exact BC.Value.WellFormed.resLoan_iff.mpr
        ⟨compat_subst hD hp.arityOk hpc, compat_subst hD hp.arityOk hpf,
          ihp hp, ihc hc, ihf hf⟩
  | resBorrow α p β f ihp ihf =>
      obtain ⟨hpf, hp, hf⟩ := BC.Value.WellFormed.resBorrow_iff.mp hw
      rw [BC.Value.subst]
      exact BC.Value.WellFormed.resBorrow_iff.mpr
        ⟨compat_subst hD hp.arityOk hpf, ihp hp, ihf hf⟩
  | shrBorrow α t ih | mutLoan α t ih | shrLoan α t ih | box t ih | bot t ih =>
      rw [BC.Value.subst, BC.Value.WellFormed]
      rw [BC.Value.WellFormed] at hw
      exact ih hw
  | adt T αs ts ih =>
      obtain ⟨⟨Td, hd, hα, hτ⟩, hargs⟩ := BC.Value.WellFormed.adt_iff.mp hw
      rw [BC.Value.subst]
      refine BC.Value.WellFormed.adt_iff.mpr
        ⟨⟨Td, hd, by simpa only [List.length_map] using hα,
          by simpa only [List.length_map] using hτ⟩, ?_⟩
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact ih u hu (hargs u hu)
  | cons T n ts vs iht ihv =>
      obtain ⟨hwargs, ⟨Td, hd, hτ, hn, hlen, hfields⟩, hwfields⟩ :=
        BC.Value.WellFormed.cons_iff.mp hw
      have hwargs' : ∀ t ∈ ts.map (BC.Value.subst σ), t.WellFormed D δ' := by
        intro t ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact iht u hu (hwargs u hu)
      have he := fieldTypes_subst (σ := σ) (n := n)
        (αs := List.replicate Td.lifetimes.length none) (τs := ts)
        hD hd (Nat.le_of_eq hτ)
      simp only [List.map_replicate, Option.map_none] at he
      rw [BC.Value.subst]
      refine BC.Value.WellFormed.cons_iff.mpr
        ⟨hwargs', ⟨Td, hd, by simpa only [List.length_map] using hτ, hn, ?_, ?_⟩, ?_⟩
      · rw [← he, List.length_map, List.length_map]
        exact hlen
      · rw [← he]
        intro i hi hi'
        simp only [List.length_map] at hi hi'
        simp only [List.getElem_map]
        have hc := hfields i hi hi'
        have hf := (BC.Compat.wellFormed_iff hD hc).mpr (hwfields _ (List.getElem_mem hi'))
        exact compat_subst hD hf.arityOk hc
      · intro t ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact ihv u hu (hwfields u hu)

end BorrowCheck.LLBCA.Call

end
