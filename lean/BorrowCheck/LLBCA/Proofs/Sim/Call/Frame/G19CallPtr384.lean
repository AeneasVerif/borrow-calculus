module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.InitProtCallPtr
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19Land391
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19ViewCallPtr395
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19NoneCallPtr401

/-!
# The G19 forms at the fresh-lifetime End of Eval-CallPtr-Body-Return (round m384A)

`reports/bc3-wA-m384.md`. The TC-K residual of a lifetime-ending phase reads the G19 forms of its
phase start (`ReorgEnd.G19RunIfHard_m384A`, `Core/FksExit.lean`) only when a named current-frame root
is not endable in the phase context — at the relaxed `End {γ}` after a call through a function
pointer. Every other slice of the former residue `ReorgEnd.tckResidual_open_TODO` is proved (round
m384A: the OUT slice, `ReorgEnd.tckOuter_m384A`); at a regular End the G19 forms are vacuous
(`Endable.g19RunIfHard_m384A`). Round m388A: the G19 forms are proved from two facts of the End entry
(`ReorgEnd.g19RunForms_m388A`, `Call/Frame/G19Run388.lean`) — E1 (`ReorgEnd.G19Entry_m388A`, the
P-call / R-e kill-steps at the entry) and DF (`ReorgEnd.G19Land_m388A`, LD′ at the landings of the End
run) — so the call produces them (`Call.callPtr_g19RunForms_m388A`). Round m391A: DF′ is proved
from the landing invariant at `Ωr` (`Call/Frame/G19Land391.lean`), itself from the closed cycles and
the landing cover of the dying caller nodes that `callPtr_frozen_induction_step` derives; what is left
was E1 at the call. Round m395A (`reports/bc3-wA-m395.md`): E1 is split by the subject's view
(`ReorgEnd.G19EntryAt_m395A`); the borrows with a view are proved at the call
(`Call.g19SomeView_m395A`, from the body's depth-0 view-tracked and reach-tracked carries at
`F = {γ}`, `Call.CallerViewKS_m395A`). Round m401B (`reports/bc3-wB-m401.md`): the borrows with no
view are proved at the call (`Call.g19NoneView_m401`, from the body's depth-0 outer-forms carry
read with the escape set `Γ.live`, `Call.CallerLiveForms_m401`); the former residue
`Call.callPtr_g19EntryNone_TODO` is deleted.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Proof-only (round m395A): **E1 at the subjects of view `α`** — the part of
    `ReorgEnd.G19Entry_m388A` whose borrows have the view `α`. -/
def ReorgEnd.G19EntryAt_m395A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) (α : Option Lifetime) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → π.pos < Ω.curFrame.bindings.length →
    (∃ (x : String) (r : Value), Ω.curFrame.bindings[π.pos]? = some (.named x, r) ∧
      ¬ r.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω)) →
    ¬ ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω π →
    α₀ ∈ Ω.hidden → α₀ ∈ Env.prot Γ Ω → α₀ ∉ Env.prot (Γ.kill Alpha) Ω →
    ¬ Ω.InsideFoldedHidingChain π α₀ →
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt α) ∅ w τ_p

/-- E1 is its parts at every view. -/
theorem ReorgEnd.G19Entry_m388A.of_at_m395A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (h : ∀ α, ReorgEnd.G19EntryAt_m395A D Δ Γ Alpha Ω α) :
    ReorgEnd.G19Entry_m388A D Δ Γ Alpha Ω :=
  fun π ℓ α₀ α τ_p_0 τ_p w => h α π ℓ α₀ τ_p_0 τ_p w

/-- **The G19 forms at the CallPtr `End {γ}`** (round m388A; round m391A: DF from the landing
    invariant; round m395A: E1 split by the view; round m401B: the view-less part proved): E1 from
    its part at the borrows with a view (`hsome`, proved at the call by `Call.g19SomeView_m395A`)
    and at the borrows with no view (`hnone`, proved at the call by `Call.g19NoneView_m401` from
    the depth-0 view-less live forms `Call.CallerLiveForms_m401`; formerly the residue
    `Call.callPtr_g19EntryNone_TODO`); DF′ (`ReorgEnd.G19Land_m388A`) from the landing invariant
    at `Ωr` (`ReorgEnd.g19Land_of_landInv_m391A`), itself from the closed cycles at `Ωr` and the
    cover `hcov` of its dying caller nodes (`ReorgEnd.landInv_entry_m391A`), which
    `callPtr_frozen_induction_step` derives from the callee's depth-0 `FreshCovered` carry of
    `{γ}` and the output's endable source at the destination. -/
theorem callPtr_g19RunForms_m388A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_out : BC.LftCtx}
    {γ : Lifetime} {Ωr : Env}
    (hsome : ∀ a, ReorgEnd.G19EntryAt_m395A D Δ Γ_out {γ} Ωr (some a))
    (hnone : ReorgEnd.G19EntryAt_m395A D Δ Γ_out {γ} Ωr none)
    (hview : ReorgEnd.G19ViewEntry D Δ Γ_out {γ} Ωr)
    (hcc : Ωr.ClosedCycles)
    (hcov : ∀ {pos : Nat} {x : String} {u' : Value},
      Ωr.curFrame.bindings[pos]? = some (.named x, u') →
      ¬ u'.Endable D Δ (Env.hctx (Γ_out.kill {γ}) Ωr) →
      ∀ {Pc : PathElems} {c : Value}, Read u' Pc c → u'.ForgetFreeAlong Pc →
      (∃ a, BC.LftDead (Env.hctx (Γ_out.kill {γ}) Ωr) (some a) ∧
        a ∈ c.hardInitLfts ∧ a ∈ c.ownInitLfts) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, c ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ReorgEnd.EntryCovered_m380A D Δ Γ_out {γ} Ωr ⟨pos, Pc⟩ ∨
        ∃ P₁ P₂ d, Pc = P₁ ++ P₂ ∧ Read u' P₁ d ∧
          ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ_out.kill {γ}) Ωr) Α
            inside d.toBC) :
    ReorgEnd.G19RunIfHard_m384A D Δ Γ_out {γ} Ωr := fun _ =>
  let hLand := ReorgEnd.g19Land_of_landInv_m391A (ReorgEnd.landInv_entry_m391A hcc hcov)
  ⟨ReorgEnd.g19RunForms_m388A
      (ReorgEnd.G19Entry_m388A.of_at_m395A fun α => by
        cases α with
        | none => exact hnone
        | some a => exact hsome a)
      hLand,
    ReorgEnd.g19ViewRunForms hview hLand⟩

end BorrowCheck.LLBCA.Call
