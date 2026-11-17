module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ActCongAt

/-!
# The dead-view crossing fact of a NORM (rounds m105A, m115I, m118A)

`reports/bc3-wI-m115.md`, question 1. The activated NORM of the End-exit walk
(`Env.ActNormStep`, produced by `Env.exitLiveWalk_arlNormCore`) owes, in an outer frame, the
crossing fact `Env.NormCrossHAt_m105A` of the crossed dead-view borrows with a hidden initial
lifetime (round m105A: the twin of the activated WRAP's recorded `Env.WrapCrossHAtIn`).

The walk never reaches an ActNORM with a crossed dead borrow that has its full form: such a borrow
is pinned first (PIN-D, round m27, `Env.exitLiveWalk_arlCross_pinD`), so every crossing producer
of an ActNORM holds `¬ Env.ArlCrossPinD D Δ Γ Ω v R`. The crossing fact asks to *keep* a full form
(in `Γ^Ω` thawed, which gives the form in `Γ^Ω`); with no crossed dead borrow having one, it holds
vacuously:

* `Env.NormCrossHAt_m105A` (+ `.of_noCross`, `.of_noCrossLoan_m118A`): the fact (round m105A;
  moved here from `ExitNormKit.lean` in round m118A so that `Env.ActNormStep` records it);
* `Env.NormCrossHAt_m105A.of_notFull_m115I`: the fact for any content `c` and path `P` when no
  crossed dead borrow has its full form;
* `Env.NormCrossHAt_m105A.of_notPinD_m115I` (in `ExitLive.lean`, next to `Env.ArlCrossPinD`): at
  the content `fakeMutLoan γ v`, path `loan :: R` of `Env.exitLiveWalk_arlNormCore`, from
  `¬ Env.ArlCrossPinD D Δ Γ Ω v R`.

So the fact is a recorded clause of `Env.ActNormStep` (as F-H is for the activated WRAP),
supplied by every producer; no reachability argument is involved. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only (round m105A): **the crossing fact of a NORM for the dead borrows whose full form
    is an obligation** (the NORM twin of `Env.WrapCrossHAtIn`, read by the outer forms): a
    mutable borrow of `v` crossed by `P`, with a dead view and a hidden initial lifetime, keeps its
    full form in `G` when the normed borrow `nv` is written below it. Round m118A: moved here from
    `ExitNormKit.lean` (a clause of `Env.ActNormStep`). -/
def Env.NormCrossHAt_m105A (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) (v : Value)
    (P : PathElems) (nv : Value) (G : BC.LftCtx) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
    P = P₁ ++ .deref :: P₂ → Read v P₁ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
    Write w P₂ nv w' → α₀ ∈ Ω.hidden → HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p

/-- No mutable borrow crossed, no crossing obligation. -/
theorem Env.NormCrossHAt_m105A.of_noCross {Ω : Env}
    {v nv : Value} {P : PathElems} {G : BC.LftCtx}
    (h : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
      ¬ Read v P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Env.NormCrossHAt_m105A D Δ Ω v P nv G :=
  fun P₁ P₂ ℓ α₀ τ_p_0 τ_p w _ hP hr => absurd hr (h P₁ P₂ ℓ α₀ none τ_p_0 τ_p w hP)

/-- No mutable borrow crossed on `R` below a fake loan (the no-crossing producers of
    `Env.exitLiveWalk_arlNormCore`), no crossing obligation at `loan :: R` (round m118A; the twin
    of `Env.ActNormCrossImg_m96C.of_noCross`). -/
theorem Env.NormCrossHAt_m105A.of_noCrossLoan_m118A {Ω : Env} {γ : Option Lifetime}
    {v nv : Value} {R : PathElems} {G : BC.LftCtx}
    (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) :
    Env.NormCrossHAt_m105A D Δ Ω (.fakeMutLoan γ v) (.loan :: R) nv G := by
  refine Env.NormCrossHAt_m105A.of_noCross fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP hr => ?_
  cases P₁ with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e P₁ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hR⟩ := hP
      obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc₁
      subst hc₁
      exact absurd hr₁ (hnc P₁ (.deref :: P₂) hR (by simp) ℓ α₀ α τ_p_0 τ_p w)

/-- **The crossing fact of a NORM holds when no crossed dead borrow has its full form** (round
    m115I): if no dead-view mutable borrow of `c` crossed by `P` has its full form in `Γ^Ω`, then
    `Env.NormCrossHAt_m105A` holds at `Γ^Ω` thawed for every written node (its premise, the full
    form in the thawed context, gives the full form in `Γ^Ω`). -/
theorem Env.NormCrossHAt_m105A.of_notFull_m115I {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {c nv : Value} {P : PathElems}
    (hnf : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      P = P₁ ++ .deref :: P₂ → Read c P₁ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) :
    Env.NormCrossHAt_m105A D Δ Ω c P nv (Env.hctx Γ.thaw Ω) := by
  intro P₁ P₂ ℓ α₀ τ_p_0 τ_p w w' hP hr _ _ ht
  have hthaw : BC.Ctx.Le Γ.thaw Γ := ⟨fun _ hc => .assum hc, fun _ hx => .dead rfl hx⟩
  exact absurd (HasType.mono (Env.hctx_le_mono hthaw hhw.not_live hhw.not_live) ht)
    (hnf P₁ P₂ ℓ α₀ τ_p_0 τ_p w hP hr)

end BorrowCheck.LLBCA

end
