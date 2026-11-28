module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeExit315
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CarryN258
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalk

/-!
# The tracked-free fact along the fold pass (round m315B, T1 of `reports/bc3-wA-m312.md`)

The `Env.TrackedFree_m312A` twin of `Env.FoldPassMove.tuN_m258B` / `Env.FoldPassReach.tuN_m258B`
(`Call/Frame/CarryN258.lean`): `cur` keeps the frames below, PIN writes a pinned borrow (names
nothing), WRAP / WRAP-Rt / WRAP-LEAF a `⊥`, NORM a mutable borrow's view, DEAD-RIGHT-F a dead
borrow, act-WRAP / act-WRAP-DR the exit pass's twins. The outer RAISE (`Env.RaiseStepOuter_m174C`)
rewrites a header whose new arguments the move relation does not tie to the old or the assigned
ones (`Env.RelaxHeaderData`, the field re-check): it is the explicitly named hypothesis `hraise`
(T3 (iii) of `reports/bc3-wB-m315.md`), discharged at the fold pass's producer by the row
`Env.WalkOpen.walkCarry_m139A` (`Env.RaiseStepOuter_m174C.tfRow_m315B`, shape (b) of
`Env.TFOpenAt_m315B`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- A `⊥` names nothing and is passed by no folded spine. -/
theorem Value.bot_leaf_m315B (o : Option Value) (τ : BC.Ty) :
    (∀ e Y, ¬ (Value.bot o τ).FoldedSpineAlong (e :: Y)) ∧
      ∀ a, ¬ (Value.bot o τ).SpineNames_m312A a :=
  ⟨fun _ _ h => by simp [Value.FoldedSpineAlong] at h,
    fun _ h => by simp [Value.SpineNames_m312A] at h⟩

/-- **The fact across one move of the fold pass**, its RAISE case from `hraise` (twin of
    `Env.FoldPassMove.tuN_m258B`). -/
theorem Env.FoldPassMove.tf_m315B {Γ₀ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FoldPassMove D Δ Γ₀ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hraise : ∀ i, Env.RaiseStepOuter_m174C D Δ Γ₀ i Ω Ω' →
      Env.TrackedFree_m312A D L Φ Ω → Env.TrackedFree_m312A D L Φ Ω')
    (hP : Env.TrackedFree_m312A D L Φ Ω) : Env.TrackedFree_m312A D L Φ Ω' := by
  cases h with
  | cur hout => exact hP.of_outFrames_eq hout
  | pin _ hw =>
      exact hP.envWrite_leaf_m312A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (fun _ h => by simp [Value.SpineNames_m312A] at h)
  | wrap hw =>
      obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
        hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := hw
      obtain ⟨-, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
      exact hP.leafWrite_m315B hget hw (Value.bot_leaf_m315B _ _).1 (Value.bot_leaf_m315B _ _).2
  | norm hn =>
      obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
        f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, rfl⟩ := hn
      obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
      exact hP.mbNone_m315B hget hr hw
  | deadRight hd =>
      obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
        β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrN, hwP, -, -, -, -, -, rfl⟩ := hd
      obtain ⟨-, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrN hwP
      exact hP.leafWrite_m315B hget hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (fun _ h => by simp [Value.SpineNames_m312A] at h)
  | actWrap hA => exact Env.ExitWrapStep.tf_m315B (.inl hA) L Φ hP
  | wrapRt hw =>
      obtain ⟨i, W, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', -, hget,
        -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, -, -, -, -, rfl⟩ := hw
      obtain ⟨-, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
      exact hP.leafWrite_m315B hget hw (Value.bot_leaf_m315B _ _).1 (Value.bot_leaf_m315B _ _).2
  | raise hr => exact hraise _ hr hP
  | actWrapDR hA => exact Env.ExitWrapDRStep.tf_m315B (.inl hA) L Φ hP
  | wrapLeaf hw =>
      obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, W, c, τ_b, f', hget, -, hrK,
        hwK, -, hrc, hwP, -, rfl⟩ := hw
      obtain ⟨-, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
      exact hP.leafWrite_m315B hget hw (Value.bot_leaf_m315B _ _).1 (Value.bot_leaf_m315B _ _).2

/-- **The fact across the states the fold pass reaches**, its RAISE steps from `hraise` (twin of
    `Env.FoldPassReach.tuN_m258B`). -/
theorem Env.FoldPassReach.tf_m315B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {E Ω₁ : Env}
    (h : Env.FoldPassReach D Δ Γ₀ A E Ω₁) (L Φ : Nat → Finset Lifetime)
    (hraise : ∀ i Ω Ω', Env.RaiseStepOuter_m174C D Δ Γ₀ i Ω Ω' →
      Env.TrackedFree_m312A D L Φ Ω → Env.TrackedFree_m312A D L Φ Ω')
    (hP : Env.TrackedFree_m312A D L Φ E) : Env.TrackedFree_m312A D L Φ Ω₁ := by
  induction h with
  | refl => exact hP
  | tail _ hs ih => exact hs.2.tf_m315B L Φ (fun i hr => hraise i _ _ hr) ih

/-- **The fold pass's RAISE from the row** (T3 (iii), shape (b) of `Env.TFOpenAt_m315B`): the
    fact across an outer RAISE is owed by row `Env.WalkOpen.walkCarry_m139A`. -/
theorem Env.RaiseStepOuter_m174C.tfRow_m315B {Γ₀ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.RaiseStepOuter_m174C D Δ Γ₀ i Ω Ω') {L Φ : Nat → Finset Lifetime}
    (hP : Env.TrackedFree_m312A D L Φ Ω) : Env.TrackedFree_m312A D L Φ Ω' :=
  Env.WalkOpen.residue_TODO (.walkCarry_m139A (.inr ⟨Γ₀, i, h, hP⟩))

end BorrowCheck.LLBCA

end
