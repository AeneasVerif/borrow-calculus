module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.X12DR565
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.FoldPassBad

/-!
# FILTER-KILL, fold-pass form (round m575A)

`reports/bc3-wA-m575.md`. The pass's HbvNF leftovers (`Env.ActHbvNF_m565B` / `Env.FoldHbvNF_m565B`
with `Hd` the live lifetimes of `Γ^Ω`) are refuted below a crossed mutable borrow whose region is not
hidden after the pass's hiding (`Env.FoldHidden`): a live `γ ≤ a` below the region makes it
`NormBad`, hence hidden after the fold (`Env.foldPass_normBad`). For the pass's dispatcher
(`FoldPassActChain481.lean` / `FoldPassRun.lean`, not edited by this round).

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- **FILTER-KILL, fold-pass form** (round m575A): HbvNF (with `Hd` the live lifetimes of the
    hidden-extended context of the pass) is impossible below a crossed source mutable borrow whose
    region is not hidden after the pass's hiding. -/
theorem Env.HbvNFTr_m565B.not_of_crossPass_m575A {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {γs : List Lifetime} {Ω : Env} (hh : HideCtx Γ γs)
    (hhw : Env.HiddenWf (hideBase Γ γs) Ω)
    (hup : Env.UpWf (hideBase Γ γs) Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    {α₀ a : Lifetime} (hα₀ : Env.FoldHidden γs Ω α₀)
    (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀)) {Α : BC.LftSet}
    {σ τ : BC.Ty} {P : BC.PathElems} {u : BC.Ty}
    (h : Env.HbvNFTr_m565B D Δ (Env.hctx (hideBase Γ γs) Ω)
      (· ∈ (Env.hctx (hideBase Γ γs) Ω).live) Α σ τ P u a)
    {P₁ P₂ : BC.PathElems} {c : Option Lifetime} {τ_p τ_c : BC.Ty}
    (hP : P = P₁ ++ .deref :: P₂)
    (hn : BC.Ty.LoanAtFP σ P₁ (.mutBorrow (BC.LftVar.ofOpt c) τ_p τ_c))
    (hc : ∀ y, c = some y → ¬ Env.FoldHiddenUp Γ γs Ω y) : False := by
  refine h.not_of_cross_m575A hP hn fun γ hγ hγa hγc => ?_
  obtain ⟨y, rfl, hy⟩ := Env.foldPass_normBad hh hhw hup hγ_up hα₀ hnp haα ⟨γ, hγ, hγa, hγc⟩
  exact hc y rfl hy

end BorrowCheck.LLBCA

end
