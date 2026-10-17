module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyOperand
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyInstantiation
public import BorrowCheck.BC.Proofs.DeepTF.SubstEmpty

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

private theorem orBound_rename {P_d P : Option BC.LftVar → Prop} {g : Lifetime → Lifetime}
    (hn : P_d none → P none) (hf : ∀ a, P_d (some (.free a)) → P (some (.free (g a))))
    {α : Option BC.LftVar} {A : List Nat} (h : BC.LftVar.orBound P_d α A) :
    BC.LftVar.orBound P (α.map (BC.LftVar.rename g)) A := by
  rcases α with _ | (a | b)
  · exact hn h
  · exact hf a h
  · exact h





/-- A substitution whose types are closed on the type variables of a type is
    unchanged on it under a function-pointer binder. -/
theorem subst_shift_of_LC {σ : BC.Subst} {τ : BC.Value}
    (hσ : ∀ a ∈ τ.typeVars, (σ.ty a).ClosedIn []) : τ.subst σ.shift = τ.subst σ :=
  subst_congr_ty (σ := σ.shift) (σ' := σ) rfl (fun a ha =>
    BC.Value.shiftLft_of_LC (σ.ty a) [] 0 (hσ a ha) (Nat.zero_le _))


/-- A type compatible with a well-formed type, whose lifetimes are valid, is
    well formed outside the layout annotations: validity is arity-aware, so it
    gives local closedness outside layout positions. -/
theorem wellFormed_of_compat_valid {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ τ' : BC.Value} (hD : D.WellFormed) (hc : BC.Compat D τ τ')
    (hw : τ'.WellFormedV D Δ) (hv : τ.AllValidLifetimes Γ) : τ.WellFormedV D Δ :=
  BC.Value.WellFormedV.of_valid hv ((hc.wellFormedL_iff hD).mpr hw.2)

end BorrowCheck.LLBCA.Call

end
