/-
  BorrowCheck.LLBCA.Proofs.Sim.Call.FieldLive — the instantiated field types of an ADT
  with live lifetime arguments and live type arguments are live
  (`TypeDecl.fieldTypes_allLiveLifetimes`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Signature
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodySubst
public import BorrowCheck.BC.Proofs.AllValidNoEmpty
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open BorrowCheck.BC (LftCtx)

private theorem lftArg_of_mem_bound {T_d : BC.TypeDecl} {αs : List (Option Lifetime)}
    {α : Lifetime} (h : α ∈ T_d.boundLifetimes) (hlen : αs.length = T_d.lifetimes.length) :
    ∃ i, ∃ hi : i < αs.length, T_d.lftArg αs α = αs[i] := by
  simp only [BC.TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map] at h
  obtain ⟨b, hb, hname⟩ := h
  have hsome : (T_d.lifetimes.findIdx? (fun b => b.name = α)).isSome = true := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨b, hb, by simpa using hname⟩
  obtain ⟨i, hfind⟩ := Option.isSome_iff_exists.mp hsome
  have hi : i < T_d.lifetimes.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfind).1
  have hi' : i < αs.length := by omega
  exact ⟨i, hi', by simp [BC.TypeDecl.lftArg, hfind, List.getElem?_eq_getElem hi']⟩

private theorem tyArg_of_mem_bound {T_d : BC.TypeDecl} {τs : List BC.Ty}
    {a : String} (h : a ∈ T_d.boundTypeVars) (hlen : τs.length = T_d.typeVars.length) :
    ∃ j, ∃ hj : j < τs.length, T_d.tyArg τs a = some τs[j] := by
  simp only [BC.TypeDecl.boundTypeVars, List.mem_toFinset, List.mem_map] at h
  obtain ⟨b, hb, hname⟩ := h
  have hsome : (T_d.typeVars.findIdx? (fun b => b.name = a)).isSome = true := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨b, hb, by simpa using hname⟩
  obtain ⟨j, hfind⟩ := Option.isSome_iff_exists.mp hsome
  have hj : j < T_d.typeVars.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfind).1
  have hj' : j < τs.length := by omega
  exact ⟨j, hj', by simp [BC.TypeDecl.tyArg, hfind, List.getElem?_eq_getElem hj']⟩

/-- **The instantiated field types of an ADT with live arguments are live.** -/
theorem TypeDecl.fieldTypes_allLiveLifetimes {D : BC.DeclCtx} (hD : D.WellFormed)
    {T : String} {T_d : BC.TypeDecl} (hd : D.HasTypeDecl T T_d) {Γ : LftCtx}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hlenα : αs.length = T_d.lifetimes.length) (hlenτ : τs.length = T_d.typeVars.length)
    (hαs : ∀ α ∈ αs, BC.LftLiveOpt Γ α) (hτs : ∀ τ ∈ τs, τ.LiveLifetimes Γ)
    (hcl : ∀ τ ∈ τs, τ.ClosedIn []) (n : Nat) (hex : T_d.ctorExists n = []) :
    ∀ τ ∈ T_d.fieldTypes n αs τs, τ.LiveLifetimes Γ := by
  intro τ hτ
  simp only [BC.TypeDecl.fieldTypes] at hτ
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  rw [BC.Ty.subst_substParams]
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [BC.TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some c => simpa using List.mem_of_getElem? hn
  obtain ⟨hfl, hft⟩ := (hD.consistent hd).1 _ hctor f hf
  rw [show (T_d.ctor n).exists = [] from hex, List.toFinset_nil, Finset.union_empty] at hfl
  have hfc : f.ClosedIn [] := BC.TypeDecl.ctor_fields_LC hD hd n hf
  have hne : f.noEmptyLifetime := hD.ctor_noEmptyLifetime hd n hf
  let σ : BC.RenSubst := ⟨fun α => (T_d.lftArg αs α).getD α, fun a => (T_d.tyArg τs a).getD (.var a)⟩
  have hlft : ∀ α ∈ f.lifetimes, T_d.lftArg αs α = some (σ.applyLft α) := by
    intro α hα
    obtain ⟨i, hi, he⟩ := lftArg_of_mem_bound (hfl hα) hlenα
    have hlive := hαs _ (List.getElem_mem hi)
    rcases hai : αs[i] with _ | a
    · rw [hai] at hlive
      exact hlive.elim
    · rw [hai] at he
      simp only [BC.RenSubst.applyLft, σ, he, Option.getD_some]
  -- the lifetimes of the layout annotations of `f` need not be bound by `T_d`
  -- (`TypeDecl.Consistent`), but liveness ignores the annotations
  have heq : (f.subst σ).eraseLayout =
      (f.substDecl T_d (αs.map BC.LftVar.ofOpt) τs).eraseLayout := by
    rw [← eraseLayout_subst_eraseLayout, ← eraseLayout_substDecl_eraseLayout]
    congr 1
    refine subst_eq_substDecl_of_support f.eraseLayout (fun α hα => ?_) (fun a ha => ?_)
    · rw [← BC.TypeDecl.lftArg_map (f := BC.LftVar.ofOpt) rfl,
        hlft α (BC.Ty.fullLifetimes_eraseLayout f α hα)]
      rfl
    · obtain ⟨j, hj, he⟩ := tyArg_of_mem_bound (hft (typeVars_eraseLayout_subset f a ha)) hlenτ
      simp only [BC.RenSubst.applyTy, σ, he, Option.getD_some]
  rw [← BC.Ty.allLive_eraseLayout_iff, ← heq, BC.Ty.allLive_eraseLayout_iff]
  have hown := BC.Ty.ValidLifetimes.allLive_of_noEmpty f (BC.Ty.allValid_own f) hne
  refine BC.Ty.LiveLifetimes.subst (fun a => ?_) (fun α hα => ?_) (fun a => ?_) hown
  · simp only [σ]
    cases h : T_d.tyArg τs a with
    | none => simp [BC.Ty.ClosedIn]
    | some v =>
        obtain ⟨j, -, rfl⟩ := List.getElem_of_mem (BC.TypeDecl.tyArg_mem h)
        exact hcl _ (List.getElem_mem _)
  · have hα' : α ∈ f.lifetimes := hα
    have h := hlft α hα'
    obtain ⟨i, hi, he⟩ := lftArg_of_mem_bound (hfl hα') hlenα
    have hlive := hαs _ (List.getElem_mem hi)
    rw [he] at h
    rw [h] at hlive
    exact hlive
  · simp only [σ]
    cases h : T_d.tyArg τs a with
    | none => simp [BC.Ty.LiveLifetimes_var]
    | some v =>
        obtain ⟨j, -, rfl⟩ := List.getElem_of_mem (BC.TypeDecl.tyArg_mem h)
        exact hτs _ (List.getElem_mem _)

end BorrowCheck.LLBCA.Call

end
