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
    {αs : List (Option Lifetime)} {τs : List BC.Value} {γs : List (Option Lifetime)}
    (hlenα : αs.length = T_d.lifetimes.length) (hlenτ : τs.length = T_d.typeVars.length)
    (n : Nat) (hlenγ : γs.length = (T_d.ctorExists n).length)
    (hαs : ∀ α ∈ αs, BC.LftLiveNonempty Γ α) (hγs : ∀ γ ∈ γs, BC.LftLiveNonempty Γ γ)
    (hτs : ∀ τ ∈ τs, τ.AllLiveLifetimes Γ)
    (hcl : ∀ τ ∈ τs, τ.ClosedIn []) :
    ∀ τ ∈ T_d.fieldTypes n αs τs γs, τ.AllLiveLifetimes Γ := by
  -- TODO(exadt-w3): field types now substitute the constructor binders
  -- `T_d.ctorBinders n` (the type's lifetimes followed by the constructor's existential
  -- lifetimes, instantiated by `γs`). The former proof (substitution `σ` built from
  -- `T_d.lftArg αs`, `subst_eq_substDecl_of_support`, `AllLiveLifetimes.subst`) must be
  -- redone with the binders `T_d.ctorBinders n` and the arguments `αs ++ γs` (`hγs`,
  -- `hlenγ` for the existential part).
  exact sorry

end BorrowCheck.LLBCA.Call

end
