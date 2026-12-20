module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewFact107Pre

/-!
# The reach-tracked kill-step forms of a caller (round m297A, RET-KS V2)

The return (`Call.simInvariant_restore_held`) owes, at the caller's context `Γ'`, the kill-step
classes (a) and (a′) (`Env.RestoreClassA_m209C`, `Env.RestoreClassAH_m287A`): F-OUT2 / P2-K-H
subjects outside the caller's frame whose hidden initial lifetime `α₀` the callee froze-reached.
Such an `α₀` is reached, along the anchor pairs, from a lifetime the callee froze and the caller
did not (`F = Γ.frozen \ Γ'.frozen`). This file states their clauses as one predicate on a state,
`Env.RFormsS_m297A`: every live mutable borrow outside the current frame, not visible, whose
initial lifetime is in a set `S` (at a body state: `S = reach_Ω(F)`), is typed at its promise in
the kill-step context at its VIEW when the view is in `H` (at a state: its hidden lifetimes), at
its initial lifetime otherwise. Class (a) asks the kill-step at `α₀` (a non-hidden view can be
frozen, where the kill-step at the view can be false, crate VF2 of `reports/bc3-wB-m88.md`);
class (a′) asks it at a hidden view. No IFHC gate: at a state of the invariant the subjects inside
a fold hiding their chain are below a forgettable blocker (`RFormsEntry297.lean`).

The return's two classes from the forms at `S = reach_E(Γ.frozen \ Γ'.frozen)`, `H = hidden(E)`:
`Env.restoreClassA_of_rForms_m297A`, `Env.restoreClassAH_of_rForms_m297A` (`RReturn297.lean`).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only (round m297A): the lifetime at which a reach-tracked subject's kill-step is read:
    its view `a` when it is in `H`, its initial lifetime `α₀` otherwise. -/
noncomputable def Env.rSel_m297A (H : Finset Lifetime) (α₀ a : Lifetime) : Lifetime :=
  open Classical in if a ∈ H then a else α₀

theorem Env.rSel_of_mem_m297A {H : Finset Lifetime} {α₀ a : Lifetime} (h : a ∈ H) :
    Env.rSel_m297A H α₀ a = a := by
  unfold Env.rSel_m297A
  simp [h]

theorem Env.rSel_of_not_mem_m297A {H : Finset Lifetime} {α₀ a : Lifetime} (h : a ∉ H) :
    Env.rSel_m297A H α₀ a = α₀ := by
  unfold Env.rSel_m297A
  simp [h]

/-- Proof-only (round m297A): **the reach-tracked kill-step forms** of `E`: every live mutable
    borrow outside the current frame of `E`, at a path BC does not see, keeps its kill-step at
    `α₀` when `α₀ ∈ S`, and keeps its kill-step at `a` when `α₀ ∈ H` and `a ∈ S`. -/
def Env.RFormsS_m297A (D : BC.DeclCtx) (Δ : TyVarCtx) (S _H : Finset Lifetime) (Ξ : LftCtx)
    (E : Env) : Prop :=
  (∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead E π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ E.VisiblePath π_b →
    E.OutsideCurFrame π_b → α₀ ∈ S →
    HasType D Δ (Ξ.killOpt (some α₀)) ∅ w τ_p) ∧
  (∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead E π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ E.VisiblePath π_b →
    E.OutsideCurFrame π_b → a ∈ S →
    HasType D Δ (Ξ.killOpt (some a)) ∅ w τ_p)

/-- Fewer subjects and a weaker typing context keep the forms. -/
theorem Env.RFormsS_m297A.mono {S S' H : Finset Lifetime} {Ξ Ξ' : LftCtx} {E : Env}
    (h : Env.RFormsS_m297A D Δ S H Ξ E) (hS : S' ⊆ S) (hle : BC.Ctx.Le Ξ Ξ') :
    Env.RFormsS_m297A D Δ S' H Ξ' E :=
  ⟨fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hs =>
      HasType.mono (hle.kill _) (h.1 π ℓ α₀ a τ_p_0 τ_p w hr hnv hout (hS hs)),
    fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hs =>
      HasType.mono (hle.kill _) (h.2 π ℓ α₀ a τ_p_0 τ_p w hr hnv hout (hS hs))⟩

/-- A lifetime frozen-reached in `Γ` and not in `Γ'` is reached from `Γ.frozen \ Γ'.frozen`. -/
theorem Env.mem_reach_sdiff_m297A {Γ Γ' : LftCtx} {E : Env} {α₀ : Lifetime}
    (hz : α₀ ∈ Env.frz Γ E) (hnf : α₀ ∉ Env.frz Γ' E) :
    α₀ ∈ E.reach (Γ.frozen \ Γ'.frozen) := by
  obtain ⟨ζ, hζ, hp⟩ := Env.mem_reach.mp hz
  refine Env.mem_reach.mpr ⟨ζ, Finset.mem_sdiff.mpr ⟨hζ, fun h' => hnf ?_⟩, hp⟩
  exact Env.mem_reach.mpr ⟨ζ, h', hp⟩

end BorrowCheck.LLBCA

end
