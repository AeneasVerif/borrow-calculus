module

public import BorrowCheck.BL.Spec.FnServeStep
public import BorrowCheck.BC.Proofs.Variance

@[expose] public section

/-! `Subtype-Adt` compares a function-pointer type in a field in the `fnptr` mode (`fnSub_of_adt`): the variance
    point behind the function-pointer nodes of nominal fields. -/

namespace BorrowCheck.BL

open BorrowCheck.BC

/-- **`fnSub_of_adt`**: a function-pointer type in a field of a well-formed declaration, at the variance of its
    position, is a subtype in the `fnptr` mode between the two instances that `Subtype-Adt` relates (whose `Call`
    arguments are compared in the `fnptr` mode). -/
theorem fnSub_of_adt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl} {q : Variance} {m : SubtypeMode}
    {n : Nat} {C : List LftVarConstraint} {fs : List Ty} {f₀ : Ty}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup) (hwv : WfVariance D q T_d (.fnPtr n C fs f₀)) (hfv : Ty.fnVars D (.fnPtr n C fs f₀) ⊆ T_d.callVars)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty} (hs : τs.map Ty.shape = τs'.map Ty.shape)
    (hα : ∀ l (hl : l < T_d.lifetimes.length), LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name) (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτ : VarHyp D Δ Γ T_d m τs τs' (Ty.fnPtr n C fs f₀).typeVars) (hok : SubstWfOkC D T_d Δ τs τs')
    (hw : (Ty.fnPtr n C fs f₀).WellFormed D T_d.tyVarCtx) (ha : (Ty.fnPtr n C fs f₀).ArityOk D)
    (hne : (Ty.fnPtr n C fs f₀).noEmptyLifetime) :
    SubtypeMV D Δ Γ .fnptr q ((Ty.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs)
      ((Ty.fnPtr n C fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs') := by
  refine hwv.substDeclM hfv .fnptr hs hα (fun j hj ha' => ?_) hok hw ha hne
  have hc : T_d.varIsCall j = true := by
    obtain ⟨j', hj', hname, hcall⟩ := hfv (show (T_d.typeVars[j]).name ∈ Ty.fnVars D (.fnPtr n C fs f₀) from
      .fnPtr rfl ha')
    have e : j' = j := (List.Nodup.getElem_inj_iff hnd (i := j') (j := j) (hi := by simpa using hj')
      (hj := by simpa using hj)).1 (by simpa using hname)
    exact e ▸ hcall
  have := hτ j hj ha'
  simp only [TypeDecl.adtMode, hc, ite_true] at this ⊢
  exact this

end BorrowCheck.BL
