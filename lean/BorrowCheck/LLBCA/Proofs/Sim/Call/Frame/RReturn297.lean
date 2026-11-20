module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarry297
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContextRestoration

/-!
# The return's classes (a) and (a′) from the reach-tracked forms (round m297A)

At the return state `E` (callee context `Γ`, caller context `Γ'`), the subjects of classes (a)
(`Env.RestoreClassA_m209C`) and (a′) (`Env.RestoreClassAH_m287A`) have their initial lifetime
reached from `Γ.frozen \ Γ'.frozen` (`Env.mem_reach_sdiff_m297A`); the reach-tracked forms at
`S = reach_E(Γ.frozen \ Γ'.frozen)`, `H = hidden(E)`, in the caller's context, give:
- class (a): at a non-hidden view the kill-step at `α₀`; at a hidden view the kill-step at the
  view, which is below `α₀` (`viewLe`), hence the one at `α₀` (`Env.estPair_of_killStep_m107B`);
- class (a′): the view is hidden: the kill-step at the view.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **Class (a) at the return from the reach-tracked forms** (round m297A): at a hidden view the
    forms give the kill-step at the view, which is below `α₀` (`viewLe`); otherwise at `α₀`. -/
theorem Env.restoreClassA_of_rForms_m297A {Γ Γ' : LftCtx} {E : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ E allowDead)
    (hle : BC.Ctx.Le (Env.hctx Γ E) (Env.hctx Γ' E))
    (hR : Env.RFormsS_m297A D Δ (E.reach (Γ.frozen \ Γ'.frozen)) E.hidden.toFinset
      (Env.hctx Γ' E) E) :
    Env.RestoreClassA_m209C D Δ Γ Γ' E := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr _ hout hnv _ _ hnf hz
  have hs : α₀ ∈ E.reach (Γ.frozen \ Γ'.frozen) :=
    Env.mem_reach_sdiff_m297A hz fun h => hnf (Finset.mem_union_right _ h)
  have ht := hR π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hs
  by_cases ha : a ∈ E.hidden.toFinset
  · rw [Env.rSel_of_mem_m297A ha] at ht
    exact (Env.estPair_of_killStep_m107B (hle.lftLe (hwf.viewLe_m107B hr)) ht).2
      (Option.some_ne_none _)
  · rwa [Env.rSel_of_not_mem_m297A ha] at ht

/-- **Class (a′) at the return from the reach-tracked forms** (round m297A): the view is hidden,
    and the forms give the kill-step at it. -/
theorem Env.restoreClassAH_of_rForms_m297A {Γ Γ' : LftCtx} {E : Env}
    (hR : Env.RFormsS_m297A D Δ (E.reach (Γ.frozen \ Γ'.frozen)) E.hidden.toFinset
      (Env.hctx Γ' E) E) :
    Env.RestoreClassAH_m287A D Δ Γ Γ' E := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr _ hout hnv _ _ hnf ha _ hz
  have hs : α₀ ∈ E.reach (Γ.frozen \ Γ'.frozen) :=
    Env.mem_reach_sdiff_m297A hz fun h => hnf (Finset.mem_union_right _ h)
  have ht := hR π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hs
  rwa [Env.rSel_of_mem_m297A ha] at ht

end BorrowCheck.LLBCA

end
