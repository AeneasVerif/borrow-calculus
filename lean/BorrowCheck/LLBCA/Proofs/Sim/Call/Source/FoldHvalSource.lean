module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldHval
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.RenamedReorganization

/-!
# The source of `hval`: the Reorg-Fold step (ledger #15)

`runtime_fold_framed` destructs a `BCFoldStep` on the BC view `E.toBCWithSymbolicIds ν` of the
simulated environment. Its write at the folded place and its validity premise
`kill(Γ, γ⃗) ⊢ valid(Ω')` are `Env.FoldHval` of `E` (`reports/bc3-inv-crossing.md` §2.3).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The source of `hval`**: a Reorg-Fold step on the BC view of `E` gives the access to the
    folded place, the fold, the hide context, and `hval` for `E`. -/
theorem Call.BCFoldStep.foldHval {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    {E : Env} {ν : SymbolicId → SymbolicId} {γs : List Lifetime} {E_r : BC.Env}
    (hstep : Call.BCFoldStep D Δ Γ (E.toBCWithSymbolicIds ν) γs Γ' E_r) :
    ∃ (p : BC.Place) (π : BC.Path) (τ τ' : BC.Ty),
      BC.Env.PlaceProj Γ (E.toBCWithSymbolicIds ν) p .mut τ π ∧ BC.Fold D Δ Γ γs τ τ' ∧
      HideCtx Γ γs ∧ Env.FoldHval Γ γs π τ' ν E := by
  obtain ⟨p, π, τ, τ', hacc, hfold, hlive, hfrz, hcons, -, hwrite, hΓ, hvalid⟩ := hstep
  subst hΓ
  exact ⟨p, π, τ, τ', hacc, hfold, ⟨hlive, hfrz, fun c hm hne => (hcons c hm hne).2⟩, E_r, hwrite, hvalid⟩

end BorrowCheck.LLBCA

end
