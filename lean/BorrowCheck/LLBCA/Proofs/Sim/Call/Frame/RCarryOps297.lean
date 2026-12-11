module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarry297
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.RvalueCarry

/-!
# The reach-tracked carry across the statement steps that touch every frame (round m297A)

Three steps of a callee's statements rewrite frames below the current one without changing the
folds (so the hidden lifetimes and the anchor pairs, hence the subjects): the cyclic-set
enlargement before a shared borrow (`Env.CyclicSetsEq`), the hidden shared-loan wrap of a shared
borrow (in any frame), and the symbolic expansion of a switch. Their outer-view clause transports
(`Call.Env.CallerKillStepsV.of_cyclicSetsEq`, `.wrap`, `.expandFn`) are generic in the pairs and
the typing context, so they carry each component of the reach-tracked forms. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)
open Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **A step keeping the folds (as a set) keeps the subjects**: the clause family moves along a
    transport of the outer-view clauses at every depth and in every typing context. -/
theorem Env.RCarryF_m297A.of_folds_m297A {L : Finset Lifetime} {Ξ : LftCtx} {Ω Ω' : Env}
    (hf : ∀ f, f ∈ Ω'.folds ↔ f ∈ Ω.folds)
    (hK : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hstep : ∀ (k : Nat) (P : Lifetime → Lifetime → Prop) (Θ : LftCtx),
      Call.Env.CallerKillStepsV D Δ P Θ (Env.outFrames^[k] Ω) →
      Call.Env.CallerKillStepsV D Δ P Θ (Env.outFrames^[k] Ω')) :
    Env.RCarryF_m297A D Δ L Ξ Ω Ξ Ω' := by
  intro k F _ h x
  have hanc : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors :=
    Env.anchors_mem_of_folds fun f hf' => (hf f).mp hf'
  have hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden :=
    Env.hidden_mem_of_folds fun f hf' => (hf f).mp hf'
  rw [hK]
  exact (hstep k _ _ (h x)).mono
    (fun α₀ a hP => by
      cases x with
      | none => exact ⟨Env.reach_mono_of_anchors subset_rfl hanc hP.1,
          List.mem_toFinset.mpr (hhid a (List.mem_toFinset.mp hP.2))⟩
      | some y => exact ⟨hP.1, Env.reach_mono_of_anchors subset_rfl hanc hP.2⟩)
    (BC.Ctx.Le.refl _)

/-- **The reach-tracked carry up to the sets of the cyclic values** (`Reorg-EnlargeCyclicSets`). -/
theorem Env.RCarryF_m297A.of_cyclicSetsEq_m297A {L : Finset Lifetime} {Ξ : LftCtx} {Ω Ω' : Env}
    (h : Env.CyclicSetsEq Ω Ω') : Env.RCarryF_m297A D Δ L Ξ Ω Ξ Ω' :=
  Env.RCarryF_m297A.of_folds_m297A (fun f => by rw [h.folds]) (h.hctx Ξ.thaw)
    fun k _ _ hk => hk.of_cyclicSetsEq (Env.CyclicSetsEq.iterate_outFrames h k)

/-- **The reach-tracked carry across a hidden shared-loan wrap** (`Rv-SharedBorrow-Borrow`,
    `Rv-SharedBorrow-Loan`), in any frame. -/
theorem Env.RCarryF_m297A.hiddenWrap_m297A {L : Finset Lifetime} {Ω Ω' : Env} {Ξ : LftCtx}
    {π : Path} {v_a : Value} {ℓ : LoanId} {β : Option Lifetime}
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π (.shrLoan false ℓ β v_a) Ω') :
    Env.RCarryF_m297A D Δ L Ξ Ω Ξ Ω' := by
  have hperm := EnvWrite.folds_perm_of_eq hw hr (by simp only [Value.folds])
  refine Env.RCarryF_m297A.of_folds_m297A (fun f => hperm.mem_iff)
    (EnvWrite.hctx_eq hw hr (by simp only [Value.folds])) fun k _ _ hk => ?_
  rcases EnvWrite.iterate_outFrames hr hw k with heq | ⟨π', hr', hw'⟩
  · rw [heq]
    exact hk
  · refine hk.wrap (e₀ := .loan) hr' hw' ?_ rfl (fun h => by cases h)
      (.inr (by simp [Value.toBC]))
    intro e c
    cases e with
    | loan => simp [Value.childAt, eq_comm]
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt]

/-- **The reach-tracked carry across a symbolic expansion** (`Eval-Switch-Symbolic`). -/
theorem Env.RCarryF_m297A.expandFn_m297A {L : Finset Lifetime} {Ω : Env} {Ξ : LftCtx}
    (hD : D.WellFormed) {s : SymbolicId} {c : Bool} (hg : Ω.GuardsAgree s c)
    (hwk : ∀ {π : Path} {v : Value}, EnvRead Ω π v → v.WeakWellFormed D Δ) :
    Env.RCarryF_m297A D Δ L Ξ Ω Ξ (Ω.expandFn s c) := by
  have hfo : (Ω.expandFn s c).folds = Ω.folds := by
    simp only [Env.folds, Env.expand_bindings, List.flatMap_map, Value.folds_expandFn]
  refine Env.RCarryF_m297A.of_folds_m297A (fun f => by rw [hfo])
    (Env.hctx_eq_of_folds hfo) fun k _ _ hk => ?_
  rw [Env.iterate_outFrames_expandFn]
  obtain ⟨hgk, hwkk⟩ := Env.iterate_outFrames_reads (D := D) (Δ := Δ) k hg hwk
  exact hk.expandFn hD hgk hwkk

end BorrowCheck.LLBCA

end
