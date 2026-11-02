/-
  BorrowCheck.LLBCA.Proofs.Sim.Call.FieldLive — the instantiated field types of an ADT
  with live lifetime arguments and live type arguments are live
  (`TypeDecl.fieldTypes_allLiveLifetimes`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Signature
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodySubst
public import BorrowCheck.BC.Proofs.AllValidNoEmpty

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

private theorem tyArg_of_mem_bound {T_d : BC.TypeDecl} {τs : List BC.Value}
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
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hlenα : αs.length = T_d.lifetimes.length) (hlenτ : τs.length = T_d.typeVars.length)
    (hαs : ∀ α ∈ αs, BC.LftLiveNonempty Γ α) (hτs : ∀ τ ∈ τs, τ.AllLiveLifetimes Γ)
    (hcl : ∀ τ ∈ τs, τ.ClosedIn []) (n : Nat) (hex : T_d.ctorExists n = []) :
    ∀ τ ∈ T_d.fieldTypes n αs τs [], τ.AllLiveLifetimes Γ := by
  intro τ hτ
  rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] at hτ
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [BC.TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some c => simpa using List.mem_of_getElem? hn
  obtain ⟨hfl₀, hft⟩ := (hD.consistent hd).1 _ hctor f hf
  have hfl : ∀ {α}, α ∈ f.allLifetimes → α ∈ T_d.boundLifetimes := fun hα => by
    have hex' : (T_d.ctor n).exists = [] := hex
    simpa [hex'] using hfl₀ hα
  have hfc : f.ClosedIn [] := BC.TypeDecl.ctor_fields_LC hD hd n hf
  have hne : f.noEmptyLifetime := hD.ctor_noEmptyLifetime hd n hf
  let σ : BC.Subst := ⟨fun α => (T_d.lftArg αs α).getD α, fun a => (T_d.tyArg τs a).getD (.var a)⟩
  have hlft : ∀ α ∈ f.allLifetimes, T_d.lftArg αs α = some (σ.applyLft α) := by
    intro α hα
    obtain ⟨i, hi, he⟩ := lftArg_of_mem_bound (hfl hα) hlenα
    have hlive := hαs _ (List.getElem_mem hi)
    rcases hai : αs[i] with _ | a
    · rw [hai] at hlive
      exact hlive.elim
    · rw [hai] at he
      simp only [BC.Subst.applyLft, σ, he, Option.getD_some]
  have heq : f.subst σ = f.substDecl T_d (αs.map BC.LftVar.ofOpt) τs := by
    refine subst_eq_substDecl_of_support f (fun α hα => ?_) (fun a ha => ?_)
    · rw [← BC.TypeDecl.lftArg_map (f := BC.LftVar.ofOpt) rfl, hlft α hα]
      rfl
    · obtain ⟨j, hj, he⟩ := tyArg_of_mem_bound (hft ha) hlenτ
      simp only [BC.Subst.applyTy, σ, he, Option.getD_some]
  rw [← heq]
  have hown := BC.Value.AllValidLifetimes.allLive_of_noEmpty f (BC.Value.allValid_own hfc) hne
  refine BC.Value.AllLiveLifetimes.subst (fun a => ?_) (fun α hα => ?_) (fun a => ?_) hown
  · simp only [σ]
    cases h : T_d.tyArg τs a with
    | none => simp [BC.Value.ClosedIn]
    | some v =>
        obtain ⟨j, -, rfl⟩ := List.getElem_of_mem (BC.TypeDecl.tyArg_mem h)
        exact hcl _ (List.getElem_mem _)
  · have hα' : α ∈ f.allLifetimes := BC.Value.lifetimes_subset_allLifetimes f hα
    have h := hlft α hα'
    obtain ⟨i, hi, he⟩ := lftArg_of_mem_bound (hfl hα') hlenα
    have hlive := hαs _ (List.getElem_mem hi)
    rw [he] at h
    rw [h] at hlive
    exact hlive
  · simp only [σ]
    cases h : T_d.tyArg τs a with
    | none => simp [BC.Value.AllLiveLifetimes_var]
    | some v =>
        obtain ⟨j, -, rfl⟩ := List.getElem_of_mem (BC.TypeDecl.tyArg_mem h)
        exact hτs _ (List.getElem_mem _)

end BorrowCheck.LLBCA.Call

end
