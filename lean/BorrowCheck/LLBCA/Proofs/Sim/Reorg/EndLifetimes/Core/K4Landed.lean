module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.SubjectCover

/-!
# K4 at a structural give-back into an outer mutable loan (round 52)

The K4 leaf of `Env.MovingLanded` (`reports/bc3-w3-r50.md` §2, OUT (i)): a mutable borrow landed at
a structural path of the given-back value `v_f` of a give-back into an outer mutable loan has its
kill-form at its view (`Env.giveBack_landedKillForm`), once the loan is placed below a visible
typed container on a path of BC-transparent nodes. That placement is w2's coverage lemma E1,
stated here as the proof-only proposition `Env.OuterNonFrozenLoanUnderCover` (taken as a
hypothesis until proved on `Environment/**`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round 52): **E1, the coverage of a non-frozen outer loan**
    (`reports/bc3-w3-r50.md` §2, w2's `Env.outerNonFrozenLoan_underCover`, to be proved on
    `Environment/**`): at a phase state, a non-visible outer mutable loan on a source-free path,
    whose initial lifetime is neither frozen nor hidden, lies below a visible typed container
    `y`, read from `y`'s child through nodes whose BC view shows the child. -/
def Env.OuterNonFrozenLoanUnderCover (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω'_r : BC.Env} {s : Env},
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r s → Env.VarPayloadsFrozen Γ s → s.ClosedCycles →
    ∀ {x : String} {root : Value} {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
    (BC.Binder.named x, root) ∈ s.outFrames.bindings →
    Read root Q (.mutLoan vis ℓ α₀ α τ_f τs) → root.ForgetFreeAlong Q →
    α₀ ∉ Γ.frozen → α₀ ∉ s.hidden → ¬ root.VisibleAlong Q →
    ∃ (Q₀ : PathElems) (e : PathElem) (R : PathElems) (y c : Value), Q = Q₀ ++ e :: R ∧
      root.VisibleAlong Q₀ ∧ Read root Q₀ y ∧ y.IsContentContainer ∧ y.childAt e = some c ∧
      Value.BcSeeAt c R (.mutLoan vis ℓ α₀ α τ_f τs)

/-- **K4 at a structural give-back into a non-visible outer mutable loan** (round 52): with E1
    (`hE1`), the loan is below a visible typed container on a BC-transparent path, so
    `outer_revealed_covered` at the step's source (`horc`, `Env.MovingCtx`) makes its latest future
    forgettable and every borrow landed at a structural path of `v_f` has its kill-form at its
    view (`Env.giveBack_landedKillForm`). -/
theorem Env.k4_landedKillForm {D : BC.DeclCtx} {Δ : TyVarCtx} {K Ξ : BC.LftCtx} {s : Env}
    (hE1 : Env.OuterNonFrozenLoanUnderCover D Δ) (hD : D.WellFormed)
    (horc : Env.OuterRevealedCovered D Δ K s) (hW : Env.hctx K s = Ξ)
    (hwfs : Env.WellFormed D Δ Ξ s true) {Γ₀ : BC.LftCtx} {A₀ : Finset Lifetime}
    {Ω_r : BC.Env} (hri : Env.ReorgInvariant D Δ Γ₀ A₀ Ω_r s) (hvf : Env.VarPayloadsFrozen Γ₀ s)
    (hC : s.ClosedCycles) {π_l : Path} {x : String} {root : Value}
    (hb : s.bindings[π_l.pos]? = some (.named x, root)) (hout : s.OutsideCurFrame π_l)
    (hff : root.ForgetFreeAlong π_l.projs) (hnv : ¬ root.VisibleAlong π_l.projs)
    {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hrl : EnvRead s π_l (.mutLoan vis ℓ α₀ α_l τ_f τs)) (hα₀f : α₀ ∉ Γ₀.frozen)
    (hdead : BC.LftDead Ξ (some α₀)) {Γs : BC.LftCtx} {Α_l : BC.LftSet} {Λ : Finset LoanId}
    {v_c v_f : Value} (hseq : subtypedValSequence D Δ Γs Α_l Λ v_c (τ_f :: τs) v_f)
    {RE : PathElems} {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty}
    {w : Value} (hRE : v_f.StructAlong RE) (hrE : Read v_f RE (.mutBorrow ℓ' β₀ β σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β) ∅ w σ := by
  subst hW
  have hmem : (BC.Binder.named x, root) ∈ s.outFrames.bindings := by
    have hget' := hb
    unfold Env.OutsideCurFrame at hout
    rw [s.bindings_eq_curFrame_append, List.getElem?_append_right hout] at hget'
    rw [Env.outFrames_bindings]
    exact List.mem_of_getElem? hget'
  have hr : Read root π_l.projs (.mutLoan vis ℓ α₀ α_l τ_f τs) := by
    cases hrl with
    | base hl hrd =>
        have hlk : s.lookup π_l.pos = some root := by simp [Env.lookup, hb]
        rw [hlk] at hl
        cases hl
        exact hrd
  have hnl : α₀ ∉ (Env.hctx K s).live := by
    cases hdead with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq h => cases hα_eq; exact h
  have hh : α₀ ∉ s.hidden := fun h => hnl ((Env.hctx_live_mem_iff K s α₀).mpr (.inr h))
  obtain ⟨Q₀, e, R, y, c, hQ, hvis, hry, hcont, hc, hsee⟩ :=
    hE1 hri hvf hC hmem hr hff hα₀f hh hnv
  have hwl : (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC.WellFormed D Δ.toBC :=
    hsee.forgetAt.wellFormed (hwfs.childToBCWF_orl hmem hry hc)
  have hwτ : (latestFuture τ_f τs).WellFormed D Δ.toBC := by
    cases vis with
    | true =>
        simp only [Value.toBC] at hwl
        exact (BC.Ty.WellFormed.mutLoan_iff.mp hwl).1
    | false =>
        simp only [Value.toBC] at hwl
        exact hwl
  rw [hQ] at hff
  exact Env.giveBack_landedKillForm hD horc hmem hvis hry hcont hc hsee hff hwfs hdead hwτ hseq
    hRE hrE

end BorrowCheck.LLBCA

end
