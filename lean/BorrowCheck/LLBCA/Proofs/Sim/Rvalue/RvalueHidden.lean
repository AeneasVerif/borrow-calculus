module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrReduction
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Access

@[expose] public section

/-!
# Rvalue results mention no hidden lifetime

A BC rvalue evaluated in `toBC(Γ)` from an environment whose lifetimes are valid in `toBC(Γ)`
has a result valid in `toBC(Γ)`; as the live lifetimes of `toBC(Γ)` are not hidden, the BC image
of the corresponding LLBC^α rvalue result mentions no hidden lifetime. This is what
`hidden_wf` (clause 3) needs when the result is written into a named binding.
-/

namespace BorrowCheck.LLBCA

/-- **A BC rvalue evaluated in a valid environment has a valid result.** -/
theorem evalRv_value_allValid {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : BC.Env} {rv : BC.Rvalue} {τ : BC.Value} {Ω' : BC.Env} (hD : D.WellFormed)
    (h : BC.EvalRv D Δ Γ Ω rv τ Ω') (hΩ : BC.Env.AllValidLifetimes Γ Ω) :
    τ.AllValidLifetimes Γ := by
  cases h with
  | op _ hop => exact Call.evalOp_value_allValid hop hΩ
  | mutBorrow _ hacc _ hτp hβ _ _ hτ =>
      subst hτ
      exact .mutBorrow (α := some _) rfl hβ hτp (Call.envAccess_allValid hΩ hacc)
  | resBorrow _ hτ _ hα hβ _ _ _ hτp hτf _ =>
      subst hτ
      exact .resBorrow (α := some _) (β := some _) rfl hα hβ hτp hτf
  | shrBorrowFresh _ _ hβ _ _ hτc _ hτ =>
      subst hτ
      exact .shrBorrow (α := some _) rfl hβ hτc
  | shrBorrowBorrow _ _ hβ _ _ _ hτc hτ _ =>
      subst hτ
      exact .shrBorrow (α := some _) rfl hβ hτc
  | shrBorrowLoan _ _ hβ _ _ _ hτc hτ _ =>
      subst hτ
      exact .shrBorrow (α := some _) rfl hβ hτc
  | boolNot _ _ hτ =>
      subst hτ
      exact .lit rfl
  | binOpArith _ _ _ hτ =>
      subst hτ
      exact .lit rfl
  | binOpCmp _ _ _ hτ =>
      subst hτ
      exact .lit rfl
  | binOpBoolCmp _ _ _ hτ =>
      subst hτ
      exact .lit rfl
  | new _ hop hτ =>
      subst hτ
      exact .box rfl (Call.evalOp_value_allValid hop hΩ)
  | fnPtr _ hf _ _ hfresh hsig _ hαs _ hlive hwf _ _ _ hτ _ =>
      subst hτ
      rw [hsig]
      simp only [BC.DeclCtx.fnSig, show D.funs _ = some _ from hf]
      have hβ : BC.Fresh _ _ Γ.lifetimes :=
        hfresh.mono (Finset.subset_union_left.trans Finset.subset_union_left)
      rw [← hβ.1] at hβ
      refine BC.FunDecl.sig_allValid hD hf hβ (fun κ hκ => ?_)
        (fun τ hτ => BC.Value.AllLiveLifetimes.allValid τ (hlive τ hτ))
        (fun τ hτ => (hwf τ hτ).closed)
      obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hκ
      have hne := hαs α hα
      revert hne
      cases BC.LftVar.openFree _ α with
      | none => intro hne; exact absurd hne id
      | some a => intro hne; exact hne

/-- **The BC image of an rvalue result mentions no hidden lifetime** (approved helper): the
    BC rvalue is evaluated in `toBC(Γ)` from the BC image of an environment satisfying the
    simulation invariant, whose named bindings are valid in `toBC(Γ)` (`hidden_wf`); its result
    is valid in `toBC(Γ)`, whose live lifetimes are not hidden. -/
theorem Env.SimInvariant.evalRv_toBC_hiddenFree {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} {ν : SymbolId → SymbolId} {rv : BC.Rvalue} {τ : BC.Value}
    {Ω_r' : BC.Env} {v : Value} (hi : Env.SimInvariant D Δ Γ held Ω)
    (h : BC.EvalRv D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) rv τ Ω_r')
    (hv : v.toBCWithSymbols ν = τ) :
    v.toBC.lifetimes ∩ Γ.hidden = ∅ := by
  have hτ := evalRv_value_allValid hi.core.wellFormedAndLive.declsWf h
    (hi.image_allValid_toBC_held ν)
  rw [← hv] at hτ
  have hvalid := (allValidLifetimes_substSymbols ν Γ.toBC v.toBC).mp hτ
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨hl, hh⟩ := Finset.mem_inter.mp ha
  exact LftCtx.not_hidden_of_toBC_live (BC.Value.lifetimes_allLive hvalid a hl) hh

/-- `Env.SimInvariant.evalRv_toBC_hiddenFree` in a context with the same BC view (the output
    context of the rvalue). -/
theorem Env.SimInvariant.evalRv_toBC_hiddenFree_of_toBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {held : List Value} {Ω : Env} {ν : SymbolId → SymbolId} {rv : BC.Rvalue}
    {τ : BC.Value} {Ω_r' : BC.Env} {v : Value} (hi : Env.SimInvariant D Δ Γ held Ω)
    (h : BC.EvalRv D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) rv τ Ω_r')
    (hv : v.toBCWithSymbols ν = τ) (hΓ : Γ'.toBC = Γ.toBC) :
    v.toBC.lifetimes ∩ Γ'.hidden = ∅ := by
  have hτ := evalRv_value_allValid hi.core.wellFormedAndLive.declsWf h
    (hi.image_allValid_toBC_held ν)
  rw [← hv, ← hΓ] at hτ
  have hvalid := (allValidLifetimes_substSymbols ν Γ'.toBC v.toBC).mp hτ
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨hl, hh⟩ := Finset.mem_inter.mp ha
  exact LftCtx.not_hidden_of_toBC_live (BC.Value.lifetimes_allLive hvalid a hl) hh

end BorrowCheck.LLBCA

end
