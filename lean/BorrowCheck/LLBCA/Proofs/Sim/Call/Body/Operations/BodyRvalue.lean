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





/-- A callee type is callable after instantiation when the caller checked the
    callability clause of every instantiated type parameter. -/
theorem callee_callable_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {τs : List BC.Value} {Ξ Γ Γ' : BC.LftCtx}
    {v : BC.Value}
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hargs : ∀ j τ, τs[j]? = some τ → f_d.callableClause j = true → τ.Callable D Δ Γ)
    (hcaller : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ' (σ.applyLft α))
    (h : v.Callable D f_d.tyVarCtx Ξ) : (v.subst σ).Callable D Δ Γ' := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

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

theorem evalRv_subst {D : BC.DeclCtx} {Δ_d Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {Ω Ω' : BC.Env} {rv : BC.Rvalue} {τ : BC.Value}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hwf : ∀ υ : BC.Value, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hvalid : ∀ υ : BC.Value, υ.AllValidLifetimes Ξ → (υ.subst σ).AllValidLifetimes Γ)
    (hallLive : ∀ υ : BC.Value, υ.AllLiveLifetimes Ξ → (υ.subst σ).AllLiveLifetimes Γ)
    (hmove : ∀ υ : BC.Value, υ.isMoveable D Δ_d → (υ.subst σ).isMoveable D Δ)
    (hcopy : ∀ υ υ', BC.Copy Δ_d υ υ' → BC.Copy Δ (υ.subst σ) (υ'.subst σ))
    (hshared : ∀ υ υ' : BC.Value, υ.ArityOk D → υ'.ArityOk D →
      BC.SharedSubtype D Δ_d Ξ υ υ' → BC.SharedSubtype D Δ Γ (υ.subst σ) (υ'.subst σ))
    (hforget : ∀ (a : BC.Value) inside, a.WellFormed D Δ_d →
      BC.Forgettable D Δ_d Ξ ∅ inside a → BC.Forgettable D Δ Γ ∅ inside (a.subst σ))
    (hcallable : ∀ a : BC.Value, a.WellFormed D Δ_d → a.Callable D Δ_d Ξ →
      (a.subst σ).Callable D Δ Γ)
    (h : BC.EvalRv D Δ_d Ξ Ω rv τ Ω') (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_d) :
    BC.EvalRv D Δ Γ (substEnv σ Ω) (rv.subst σ) (τ.subst σ) (substEnv σ Ω') ∧
      τ.WellFormedV D Δ_d ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_d := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

end BorrowCheck.LLBCA.Call

end
