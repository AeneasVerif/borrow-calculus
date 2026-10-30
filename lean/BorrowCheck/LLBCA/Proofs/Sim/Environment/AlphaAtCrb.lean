module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AlphaAtWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar
@[expose] public section

/-! # The anchor walk at a cyclic reserved borrow

The well-formedness index at a cyclic reserved borrow is realized by an outer-shared-loans walk
from `∅`, whether or not the borrow lies inside a type-variable payload. Outside a payload this
is `Env.outerSharedLoans_alphaAt_of_noVar`. Inside a payload, the pair's cyclic reserved loan
lies inside the same payload (`Env.WellFormed.cyclicResPairsUnderVar_of_closed`), so no second
`var` wrapper separates them (`Env.WellFormed.no_nested_var`), and the walk starting at the
borrow itself (OuterLoans-CyclicReservedBorrow, then down to the borrow) realizes the index,
which the loan's `↓` resets to `Α_c`. -/

namespace BorrowCheck.LLBCA

theorem Env.outerSharedLoans_alphaAt_crb {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {allowDead : Bool} {Ω : Env} (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hc : Ω.ClosedCycles) {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β_b : Option Lifetime} {τ_b_0 τ_b τ_p : BC.Value} {τs : List BC.Value}
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs)) :
    ∃ (π_src : Path) (v_src : Value) (P_src : Projs),
      EnvRead Ω π_src v_src ∧
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src (Ω.alphaAt Γ π_b) π_b := by
  have hD : D.WellFormed := hwf.declsWf
  by_cases hvar : PathElem.var ∈ π_b.projs
  case neg =>
    exact Env.outerSharedLoans_alphaAt_of_noVar hwf.bindingsWf hwf.cmbHasCml hb hvar
  case pos =>
    obtain ⟨π_l, vis, β, τ_f, τs', v_c, hloan, hpre⟩ := hc.2 hb
    have hchild : EnvRead Ω (π_l ++ [PathElem.loan]) v_c :=
      hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl))
    obtain ⟨P, hp, hi⟩ := hchild.read_of_prefix hb hpre
    have hπ : π_b = (π_l ++ [PathElem.loan]) ++ P := by
      obtain ⟨he, -⟩ := hpre
      obtain ⟨i, Q⟩ := π_b
      obtain ⟨j, R⟩ := π_l
      change j = i at he
      subst he
      change Q = (R ++ [PathElem.loan]) ++ P at hp
      subst hp
      rfl
    have hvl : PathElem.var ∈ π_l.projs :=
      (hwf.cyclicResPairsUnderVar_of_closed hc hloan hb).mpr hvar
    have hnv : PathElem.var ∉ P := by
      intro hm
      obtain ⟨Q, R, name, payload, hq, -, -⟩ := hi.var_ancestor hm
      have hn := hwf.no_nested_var (hchild.append hq)
      exact hn (by
        change PathElem.var ∈ (π_l.projs ++ [PathElem.loan]) ++ Q
        exact List.mem_append_left _ (List.mem_append_left _ hvl))
    obtain ⟨Α, hwl⟩ := hwf.wellFormed_read hloan
    have hwc : v_c.WellFormed D Δ Γ Α_c true := by
      simp only [Value.WellFormed] at hwl
      exact hwl.2.2.2.1
    have hα : Ω.alphaAt Γ π_b = Value.alphaAt Γ Α_c v_c P := by
      rw [hπ, path_append_cons, Env.alphaAt_append hloan]
      simp only [Value.alphaAt]
    rw [hα]
    rcases Read.outerSharedLoans_alphaAt (D := D) (Δ := Δ) hwf.cmbHasCml hi hchild hwc with
      ⟨P_src, hwalk⟩ | ⟨π_src, v_src, P_src, hsrc, hwalk⟩ | hfroz
    case inl =>
      refine ⟨π_b, _, BC.Proj.deref :: P_src, hb, ?_⟩
      rw [← hπ] at hwalk
      exact .cyclicResBorrow rfl rfl hloan hwalk
    case inr.inl =>
      rw [← hπ] at hwalk
      exact ⟨π_src, v_src, P_src, hsrc, hwalk⟩
    case inr.inr => exact absurd hfroz.1 hnv

end BorrowCheck.LLBCA

end
