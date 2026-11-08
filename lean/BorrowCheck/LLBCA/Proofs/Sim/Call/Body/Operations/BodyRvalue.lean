module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyOperand
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyInstantiation
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.BC.Proofs.LftMorph
public import BorrowCheck.BC.Proofs.ReplaceDeadSubst
public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodySubst
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem mapped_getElem {α β : Type} {f : α → β} {xs : List α}
    {i : Nat} {y : β} (h : (xs.map f)[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ f x = y := by
  cases hx : xs[i]? with
  | none => simp only [List.getElem?_map, hx, Option.map_none, reduceCtorEq] at h
  | some x =>
      exact ⟨x, rfl, by simpa only [List.getElem?_map, hx, Option.map_some,
        Option.some.injEq] using h⟩






/-- A substitution whose types are closed on the type variables of a type is
    unchanged on it under a function-pointer binder. -/
theorem subst_shift_of_LC {σ : BC.RenSubst} {τ : BC.Value}
    (hσ : ∀ a ∈ τ.typeVars, (σ.ty a).ClosedIn []) : τ.subst σ.shift = τ.subst σ :=
  subst_congr_ty (σ := σ.shift) (σ' := σ) rfl (fun a ha =>
    BC.Value.shiftLft_of_LC (σ.ty a) [] 0 (hσ a ha) (Nat.zero_le _))


/-- Instantiating the type variables of an instantiated signature by closed types
    not mentioning its bound lifetimes instantiates its type arguments. -/
theorem sig_subst_ty {D : BC.DeclCtx} (hD : D.WellFormed) {f : String} {f_d : BC.FunDecl}
    (hf : D.HasFunDecl f f_d) {ty : String → BC.Value} (hcl : ∀ a, (ty a).ClosedIn [])
    {γs : List Lifetime} (hnd : γs.Nodup) (hfr : ∀ a, ∀ γ ∈ γs, γ ∉ (ty a).fullLifetimes)
    (αs : List (Option Lifetime)) {τs : List BC.Value}
    (hlτ : τs.length = f_d.typeVars.length) :
    (f_d.sig γs αs τs).subst (⟨id, ty⟩ : BC.RenSubst) =
      f_d.sig γs αs (τs.map (BC.Value.subst (⟨id, ty⟩ : BC.RenSubst))) := by
  have hwdecl := BC.FunDecl.WellFormed.typesWf (hD.funDecl hf)
  have hsh : (⟨id, ty⟩ : BC.RenSubst).shift = ⟨id, ty⟩ := BC.RenSubst.shift_eq_of_LC hcl
  have hlen : f_d.binders.typeVars.length ≤ τs.length := by
    simp only [BC.FunDecl.binders, List.length_map, hlτ, Nat.le_refl]
  have hone : ∀ τ : BC.Value, τ.WellFormed D f_d.tyVarCtx →
      ((τ.substDecl f_d.binders (αs.map BC.LftVar.ofOpt) τs).closeBody γs).subst (⟨id, ty⟩ : BC.RenSubst) =
        (τ.substDecl f_d.binders (αs.map BC.LftVar.ofOpt)
          (τs.map (BC.Value.subst (⟨id, ty⟩ : BC.RenSubst)))).closeBody γs := by
    intro τ hτ
    have hscope : τ.typeVars ⊆ f_d.binders.boundTypeVars := by
      intro a ha
      have hmem := wellFormed_typeVars hτ a ha
      simpa [BC.FunDecl.tyVarCtx, BC.TypeDecl.boundTypeVars, BC.FunDecl.binders,
        Function.comp_def] using hmem
    rw [BC.Value.closeBody, closeLft_subst_ty hcl hnd hfr, substDecl_subst hlen hscope,
      BC.LftVar.rename_id_fun, Option.map_id, List.map_id]
    rfl
  simp only [BC.FunDecl.sig_eq, BC.Value.subst, List.map_map, BC.RenSubst.coe_shift, hsh,
    BC.RenSubst.lftVar_subst_eq]
  congr 1
  · exact constraints_rename_id _
  · refine List.map_congr_left (fun p hp => ?_)
    exact hone _ (hwdecl _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨p, List.mem_append_left _ hp, rfl⟩)))
  · exact hone _ (hwdecl _ (List.mem_append_right _ (List.mem_singleton_self _)))

end BorrowCheck.LLBCA.Call

end
