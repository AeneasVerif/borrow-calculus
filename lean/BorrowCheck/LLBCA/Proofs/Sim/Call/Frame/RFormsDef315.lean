module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RForms297
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OutOffset

/-!
# The gated reach-tracked forms, low in the import graph (round m315B)

`Env.RFormsGE_m315B` is `Env.RFormsG_m297A` (`Call/Frame/RWalk297.lean`, above the End exit's pass)
verbatim, so that the exit pass's step contract `Env.ExitLiveStepCarryE_m115I` can carry it (R2-rest
of `reports/bc3-wI-m311.md`); the two are definitionally equal (`Env.rFormsG_iff_m315B`,
`Call/Frame/RFormsExit315.lean`). Round m342B: the forms are read at the frames below a depth `k`
(`Call.Env.outOffset (k + 1) E ≤ π_b.pos`; depth `0` is the frames below the current one), the
depth at which a caller carry reads them (`Env.RCarry_m297A`); the unexposedness premise of the
exit pass is P3-N at the selection tracked at that depth only (`Env.exAt_m342`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Proof-only (round m342B): **the exempt family of a selection tracked at depth `k` only**: P3-N
    at `(fun _ => S, Env.exAt_m342 k S)` makes the borrows of the frames below depth `k` whose
    initial lifetime is in `S` unexposed. -/
def Env.exAt_m342 (k : Nat) (S : Finset Lifetime) : Nat → Finset Lifetime :=
  fun j => if j = k then ∅ else S

/-- The current frame lies above the frames below every depth. -/
theorem Env.curFrame_le_outOffset_m342 (k : Nat) (Ω : Env) :
    Ω.curFrame.bindings.length ≤ Call.Env.outOffset (k + 1) Ω := by
  simp only [Call.Env.outOffset]
  omega

/-- The offset of the frames below depth `k + 1` is the offset at depth `k` plus the length of the
    current frame at depth `k`. -/
theorem Env.outOffset_succ_m342 (k : Nat) (Ω : Env) :
    Call.Env.outOffset (k + 1) Ω =
      Call.Env.outOffset k Ω + (Env.outFrames^[k] Ω).curFrame.bindings.length := by
  induction k generalizing Ω with
  | zero => simp [Call.Env.outOffset]
  | succ k ih =>
      rw [show Call.Env.outOffset (k + 1 + 1) Ω =
          Ω.curFrame.bindings.length + Call.Env.outOffset (k + 1) Ω.outFrames from rfl,
        ih Ω.outFrames,
        show Call.Env.outOffset (k + 1) Ω =
          Ω.curFrame.bindings.length + Call.Env.outOffset k Ω.outFrames from rfl,
        Function.iterate_succ_apply]
      omega

/-- Proof-only (round m315B): **the gated reach-tracked forms** (`Env.RFormsG_m297A`, verbatim):
    every non-visible mutable borrow of the frames of `E` below depth `k` (round m342B; depth `0`:
    the frames below the current one) whose initial lifetime is in `S`, off the folds hiding its
    chain, has its content typed at its promise in `Θ` killed at its selected lifetime
    (`Env.rSel_m297A`). -/
def Env.RFormsGE_m315B (D : BC.DeclCtx) (Δ : TyVarCtx) (k : Nat) (S _H : Finset Lifetime)
    (Θ : LftCtx) (E : Env) : Prop :=
  (∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead E π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ E.VisiblePath π_b →
    Call.Env.outOffset (k + 1) E ≤ π_b.pos → α₀ ∈ S → ¬ E.InsideFoldedHidingChain π_b α₀ →
    HasType D Δ (Θ.killOpt (some α₀)) ∅ w τ_p) ∧
  (∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead E π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ E.VisiblePath π_b →
    Call.Env.outOffset (k + 1) E ≤ π_b.pos → a ∈ S →
    HasType D Δ (Θ.killOpt (some a)) ∅ w τ_p)

end BorrowCheck.LLBCA

end
