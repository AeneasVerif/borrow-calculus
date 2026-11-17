module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ActCongAt
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv

/-!
# ACT-TU⁺: its definition, below the P3D residue (round m118A)

`reports/bc3-wI-m115.md` Checkpoint 3 (the threading of ACT-TU⁺). The statement
`Env.TrackedActUnimaged_m96C` (round m96C) is read by the bridging row
`Env.P3DTransportOpen.actTuAtExit_m115I` (`Call/Frame/P3DResidue.lean`), which is upstream of
`ExitWrapStep.lean`, where the definition lived (round m100A). It is moved here, with the
activated node's stored type `Value.actStored` it reads (moved from `ExitActNorm.lean`), names and
statements unchanged. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The stored type an activated reserved node re-checks its content against (`mutBorrow β τ_f
    τ_p` for a borrow, `mutLoan β τ_f` for a loan); `none` for any other node. Round m118A: moved
    here from `ExitActNorm.lean`. -/
def Value.actStored : Value → Option BC.Ty
  | .activatedResBorrow _ τ_p β τ_f _ => some (.mutBorrow β τ_f τ_p)
  | .activatedResLoan _ _ _ β τ_f _ => some (.mutLoan β τ_f)
  | _ => none

/-- Proof-only (round m96C): **the current of the mutable borrow at `S` of `root` has a congruence
    image in the stored type of an activated anchor read at a BC-visible path**. An activated
    reserved node `u` is read at the visible path `Q` of `root` (`Value.VisibleAlong`: the anchors
    of every crossing step of the End-exit walk, `hvis` in `ExitLive.lean`), with stored type `τ_s`
    and content `c`; `S = Q ++ loan :: P₁`; the path `P₁ ++ [deref]` is a loan spine of `c`
    crossing no further activated node, and it has a congruence image in `τ_s`. Round m118A: moved
    here from `ExitWrapStep.lean`. -/
def Value.ActImagedAt_m96C (D : BC.DeclCtx) (root : Value) (S : PathElems) : Prop :=
  ∃ (Q : PathElems) (u : Value) (τ_s : BC.Ty) (c : Value) (P₁ : PathElems) (X : BC.Ty),
    S = Q ++ .loan :: P₁ ∧ root.VisibleAlong Q ∧ Read root Q u ∧
    u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    c.LoanSpineAlong false (P₁ ++ [.deref]) ∧
    Value.CongAt_m80I D c τ_s (P₁ ++ [.deref]) X

/-- Proof-only (round m96C): **ACT-TU⁺**, the binders and the trackedness of
    `Env.TrackedActUncrossable_m80I`: at every depth `k`, the current of a tracked mutable borrow
    of a named binding of the frames below the current one of `outFrames^[k] Ω` has no congruence
    image in the stored type of a visible activated anchor. Round m118A: moved here from
    `ExitWrapStep.lean`. -/
def Env.TrackedActUnimaged_m96C (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) :
    Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) →
    ¬ root.ActImagedAt_m96C D π.projs

end BorrowCheck.LLBCA

end
