module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EntryFresh
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.RestoreFresh

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

/-!
# The depth-0 carry of a callee body, at the caller's bindings

A callee body's carry at depth `0` (`Env.KillCarry` at `k = 0`) gives, for the frames below the
callee's current one, the kill-steps of the mutable borrows and the covers of the other nodes whose
(hard) initial lifetime is tracked. Read at the named bindings of those frames, they are the
container facts `Value.FreshCovered`. Their entry obligation is vacuous for lifetimes no hard head
of the caller carries (`Env.AvoidsHard`), which the evaluation of the arguments keeps. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A named binding of the frames below the current one lies outside the current frame. -/
theorem Env.exists_pos_of_mem_outFrames {Ω : Env} {b : Binder × Value}
    (hmem : b ∈ Ω.outFrames.bindings) :
    ∃ i, Ω.curFrame.bindings.length ≤ i ∧ Ω.bindings[i]? = some b := by
  rw [Env.outFrames_bindings] at hmem
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  refine ⟨Ω.curFrame.bindings.length + j, Nat.le_add_right _ _, ?_⟩
  rw [Env.bindings_eq_curFrame_append, List.getElem?_append_right (Nat.le_add_right _ _)]
  simpa using hj

/-- **The caller kill-steps at a named binding of the frames below**: the container kill-steps,
    for tracked lifetimes neither hidden nor frozen. -/
theorem Env.CallerKillSteps.containerKillSteps {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime} {Ω : Env} (h : Env.CallerKillSteps D Δ G F X Ω)
    (hX' : ∀ a ∈ F, a ∉ Ω.hidden) (hfz : ∀ a ∈ F, a ∉ G.frozen)
    {x : String} {root : Value} (hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings) :
    root.ContainerKillSteps D Δ (G.extend X []) F := by
  intro Q₀ e R y c ℓ α₀ α τ_p_0 τ_p w hvis hy hct hyc hr hF
  obtain ⟨i, hi, hget⟩ := Env.exists_pos_of_mem_outFrames hmem
  have hlook : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hread : EnvRead Ω ⟨i, Q₀ ++ e :: R⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base hlook (hy.append (Read.cons_iff.mpr ⟨c, hyc, hr⟩))
  have hnv : ¬ Ω.VisiblePath ⟨i, Q₀ ++ e :: R⟩ := by
    rintro ⟨x', v, hget', hvis'⟩
    rw [hget] at hget'
    cases hget'
    obtain ⟨c', hc'⟩ := Value.VisibleAlong.visibleChildAt_of_read' hvis' hy
    rw [hct.visibleChildAt] at hc'
    cases hc'
  have hnin : ¬ Ω.InsideFoldedHiding ⟨i, Q₀ ++ e :: R⟩ α₀ := by
    rintro ⟨π_f, e', S, Tau, n, αs, τs, υs, ηs, ζ, φ, -, -, hrf, hη⟩
    exact hX' α₀ hF (hrf.hidden_subset α₀ (by simp [Value.hidden, hη]))
  obtain ⟨h₁, h₂⟩ := h _ ℓ α₀ α τ_p_0 τ_p w hread hnv hi hF (hfz α₀ hF) (.inr hnin)
  cases α with
  | none => exact HasType.mono (BC.Ctx.Le.kill_self _ _) (h₁ (.inl rfl))
  | some a => exact h₂ (by simp)

/-- **The carried covers at a named binding of the frames below.** -/
theorem Env.RevealPayload.revealedCoveredF {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} (h : Env.RevealPayload D Δ G F Ω) {x : String}
    {root : Value} (hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings) :
    root.RevealedCoveredF D Δ G F :=
  fun Q₀ e R y c u => h x root Q₀ e R y c u hmem

/-- **The arguments keep a lifetime avoided**: evaluating the arguments of a call in sequence, the
    evaluated ones held, keeps `Env.AvoidsHard`. -/
theorem EvalOp.chain_avoidsHard {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {a : Lifetime} {ops : List BC.Operand} {Ωs : Nat → Env} {υs : Nat → Value} (h0 : Ωs 0 = Ω)
    (hchain : ∀ k < ops.length, ∀ op_k, ops[k]? = some op_k →
      EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)) op_k (υs k)
        (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1))))
    (hΩ : Ω.AvoidsHard a) :
    ∀ k ≤ ops.length, (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)).AvoidsHard a := by
  intro k
  induction k with
  | zero =>
      intro _
      simpa [Env.consAnonList, h0] using hΩ
  | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      obtain ⟨hv, hΩ'⟩ := EvalOp.avoidsHard (hchain k (by omega) ops[k]
        (List.getElem?_eq_getElem (by omega))) hprev
      obtain ⟨hheld, hrest⟩ := Env.AvoidsHard.consAnonList.mp hΩ'
      refine Env.AvoidsHard.consAnonList.mpr ⟨fun v hm => ?_, hrest⟩
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact hv
      · exact hheld v hm

/-- Proof-only: the container facts, at a named binding `u` of the caller's frame after a call made
    in the context `Γ` from `Ω` (reaching `Ω'`), of every set of the caller's live lifetimes that
    no hard head of `Ω` carries. -/
def CallerFreshFacts (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) (u : Value) :
    Prop :=
  ∀ F : Finset Lifetime, F ⊆ Γ.live → (∀ a ∈ F, Ω.AvoidsHard a) →
    u.FreshCovered D Δ (Γ.extend Ω'.hidden []) F

end BorrowCheck.LLBCA.Call

end
