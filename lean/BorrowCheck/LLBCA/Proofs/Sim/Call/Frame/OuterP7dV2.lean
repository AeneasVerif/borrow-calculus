module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterP7d
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OuterViewResidual

/-!
# FKS v2, O2: the outer-frame P7d′ step on the v2 body

`Env.SimInvariant.outerSubtypeWalk` keeps `sim_inv` with the FKS v2 field under the alias. Here
the field is made real (`reports/bc3-spec-fks-v2.md` §3.1, O2): the outer-view conjunct of the
result comes from the source's at the kept borrows (`RetargetedBindings.keptFrom_or_residual`: same
signature), from the forgettable context at the borrows a forgettable content covers
(Forgettable-MutableBorrow gives exactly the kill-step at the current lifetime), and from the
step's own obligation at the residual borrows (`hres3`). The revealable live form (R) of the result
is the named hypothesis `hR` (`Env.RetargetRevealLive`): for the kept borrows it is w2's revealable
twin of `Env.FrozenKillStepsV1.of_keptFrom` (FKS v2 R3), for the others the step's obligation.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only: (R) of FKS v2 at `Ω`: a live borrow with a hidden, unprotected initial lifetime at a
    revealable path BC does not see, outside every fold hiding its chain, keeps its live form. -/
def Env.RetargetRevealLive (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    Ω.RevealablePath π_b → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p

/-- **FKS v2 of the outer-frame P7d′ step's result** (O2): from the source's v2 (through the
    alias), its v1 (from `sim_inv` of the result), the outer-view conjunct
    (`RetargetedBindings.outerView_of_residual`) and (R) (`hR`). -/
theorem Env.SimInvariant.outerSubtypeWalk_v2 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {i : Nat} {x : String} {root out : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hsub : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet root out)
    (halOut : Value.AllValidLifetimes (Env.hctx Γ Ω) out)
    (hwfOut : Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ out)
    (hmutOut : out.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hsharedOut : out.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hinv' : Env.SimInvariant D Δ Γ [] (Ω.update i out))
    (hres3 : ∀ (π' : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      EnvRead (Ω.update i out) π' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
      ¬ (Ω.update i out).VisiblePath π' → (Ω.update i out).OutsideCurFrame π' →
      α₀ ∉ (Ω.update i out).hidden.toFinset → a ∉ (Ω.update i out).hidden.toFinset →
      (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
      Env.RetargetResidual D Δ Γ Ω (Ω.update i out) π' ⟨ℓ, α₀, some a, τ_p_0, τ_p, w'.toBC⟩ →
      HasType D Δ ((Env.hctx Γ (Ω.update i out)).killOpt (some a)) ∅ w' τ_p)
    (hR : Env.RetargetRevealLive D Δ Γ (Ω.update i out)) (hac : root.ACKept out) :
    Env.SimInvariant D Δ Γ [] (Ω.update i out) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hbindings := RetargetedBindings.updateNamed hwf hget rfl hsub halOut hwfOut hmutOut
    hsharedOut hac
  have hv2 : Env.FrozenKillStepsV2 D Δ Γ Ω := by
    have h := hinv.frozenKillSteps2.real
    simpa only [Env.consAnonList_nil] using h.1
  have hv1 : Env.FrozenKillStepsV1 D Δ Γ (Ω.update i out) := by
    simpa only [Env.consAnonList_nil] using hinv'.frozenKillSteps.1
  have hO := hbindings.outerView_of_residual hD
    (fun p hp => UnfoldedClean.of_wellFormed hD (hwf.bindingsWf p hp))
    hinv.core.anonDroppable hv2 (Env.curFrame_bindings_length_update _ _ _) hres3
  have hV2 : Env.FrozenKillStepsV2 D Δ Γ (Ω.update i out) :=
    Env.FrozenKillStepsV2.of_v1 hv1 hR hO
  have hheld : Env.FrozenKillStepsHeld2 D Δ Γ ([] : List Value).length
      (Env.consAnonList [] (Ω.update i out)) := by
    simp only [List.length_nil, Env.consAnonList_nil]
    refine ⟨hV2, fun π_b _ _ _ _ _ _ _ _ _ hi => ?_⟩
    rcases hi with hi | ⟨-, ⟨_, hlt, -⟩⟩
    · exact absurd hi Env.not_insideFoldedNotHidingHeld_zero
    · exact absurd hlt (Nat.not_lt_zero _)
  exact { hinv' with frozenKillSteps2 := Env.FrozenKillSteps2W.ofReal hheld }

end BorrowCheck.LLBCA

end
