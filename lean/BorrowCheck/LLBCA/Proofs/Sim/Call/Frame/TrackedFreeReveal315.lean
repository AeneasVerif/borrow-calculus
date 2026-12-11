module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeExit315
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeKit315
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RevealDrf310

/-!
# The tracked-free fact along the reveal's DEAD-RIGHT-F run (round m315B)

Each step of the run (`Env.RevealDrfStepU_m310B`: the strict `Env.FoldDeadRightAt` of round
m306B, or `Env.FoldDeadRightAtFH_m301B`) writes a dead borrow, which names nothing and is passed by
no folded spine (the twin of the P3-N field of `Env.RevealDrfCarryF_m310B`). Round m325B: the
m176C-guarded steps (`Env.RevealDrfStep176_m325B`) likewise. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The fact across one step of the reveal's DEAD-RIGHT-F run** (every family). -/
theorem Env.RevealDrfStepU_m310B.tf_m315B {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} (h : Env.RevealDrfStepU_m310B D Δ Γ Φ Ω Ω') {L Φ' : Nat → Finset Lifetime}
    (hP : Env.TrackedFree_m312A D L Φ' Ω) : Env.TrackedFree_m312A D L Φ' Ω' := by
  rcases h with ⟨i, -, hd, -⟩ | ⟨i, -, hd, -, -⟩ | ⟨i, -, hd, -, -⟩
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
      β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrN, hwP, -, -, -, -, -, rfl⟩ := hd
    obtain ⟨-, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrN hwP
    exact hP.leafWrite_m315B hget hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
      (fun _ h => by simp [Value.SpineNames_m312A] at h)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
      β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrN, hwP, -, -, -, -, -, rfl⟩ := hd
    obtain ⟨-, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrN hwP
    exact hP.leafWrite_m315B hget hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
      (fun _ h => by simp [Value.SpineNames_m312A] at h)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
      β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrN, hwP, -, -, -, -, -, rfl⟩ := hd
    obtain ⟨-, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrN hwP
    exact hP.leafWrite_m315B hget hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
      (fun _ h => by simp [Value.SpineNames_m312A] at h)

/-- **The fact along the reveal's DEAD-RIGHT-F run.** -/
theorem Env.TrackedFree_m312A.revealDrfRun_m315B {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} (h : Relation.ReflTransGen (Env.RevealDrfStepU_m310B D Δ Γ Φ) Ω Ω')
    {L Φ' : Nat → Finset Lifetime} (hP : Env.TrackedFree_m312A D L Φ' Ω) :
    Env.TrackedFree_m312A D L Φ' Ω' := by
  induction h with
  | refl => exact hP
  | tail _ hs ih => exact hs.tf_m315B ih

end BorrowCheck.LLBCA

end
