module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit

/-!
# TC-K at a borrow with a hidden initial lifetime (the MB-Keep case of the outer forms)

`reports/bc3-hcs-design-v17.md` R27.32 §2.4, `reports/bc3-assess-typedcontainer.md` §1.1:
**TC-K** is the kill-step at the *current* lifetime `a` of a tracked mutable borrow below a
typed container, `kill(Ξ, a) ⊢ toBC(w) ≤ τ_p`, at a state of the `ReorgEnd` trace of a
lifetime-ending phase (`Ξ = kill(Γ, Α)^Ω`). This file states it for the class used directly in the
`mutBorrowKeep` branch of `Call.Env.OuterFormsCarry` (`OuterFormsTouch.lean`): ReorgEnd-MutableBorrow-Keep
on a caller-frame borrow whose **hidden** initial lifetime `α₀` is unprotected at the phase start,
not inside a folded value hiding `α₀`'s chain. The protected case is the residue constructor
`Call.Env.OuterTouchOpen.mbKeepProt` of `Call.Env.OuterFormsCarry.touchOpen_TODO`. The class condition is the hidden
disjunct of `ReorgEnd.TckResidual`, so the lemma is that residual's instance
(`ReorgEnd.tckResidual_of_trace`, TRUE-argued, its own residue); no new residue here. Frames
play no role in the hidden class: the lemma holds in any frame, the caller ones included.

* `ReorgEnd.tcK_hiddenView`: TC-K at the current lifetime `a`, as the clauses `Env.EstClauses`
  (round m107B: the conclusion of `ReorgEnd.TckResidual`).
* `ReorgEnd.tcK_mbKeep`: at an MB-Keep step (the view `a` dead in the phase context), the
  kill-step is the live form `Ξ ⊢ toBC(w) ≤ τ_p` (`BC.LftCtx.kill_eq_of_dead`), in the phase
  context at the entry or, equivalently, at the step's source (`Env.hctx` is kept along the
  phase).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **TC-K at a hidden initial lifetime** (`reports/bc3-assess-typedcontainer.md` §1.1, the
    current-frame class of TC-K, in any frame): at a state `u` of the checked `ReorgEnd` trace of
    the phase `kill(Γ, Α)` entered at the `sim_inv` state `Ω` (after the batch of hard shared
    borrows `Ω ⇝ Ω_b`, the trace `Ω_b ⇝ u ⇝ Ω_f` ending in the reorganization invariant), a
    non-visible mutable borrow `MB(ℓ, α₀, a, τ_p_0, τ_p, w)` below a typed container, whose initial
    lifetime `α₀` is hidden and unprotected at the phase start and which is not inside a folded
    value hiding `α₀` or a lifetime of its anchor chain, has the kill-step at its current
    lifetime `a`, in the form its consumers read (`Env.EstClauses`, round m107B): the live form
    `Ξ ⊢ toBC(w) ≤ τ_p` when `a` is dead, the kill-step at `α₀`; with `Ξ = kill(Γ, Α)^Ω`.

    The hidden disjunct of `ReorgEnd.TckResidual` (with `X` the hidden lifetimes of the phase
    start and the root condition discharged by `a ≠ ∅`). -/
theorem ReorgEnd.tcK_hiddenView {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b u Ω_f : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hpre : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b u)
    (hpost : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) u Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead u π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hnv : ¬ u.VisiblePath π)
    (hbtc : u.BelowTypedContainer π ℓ α₀ (some a) τ_p_0 τ_p w)
    (hh : α₀ ∈ Ω.hidden) (hp : α₀ ∉ Env.prot Γ Ω)
    (hex : ¬ ∃ η ∈ insert α₀ (Env.chain Ω α₀), u.InsideFoldedHiding π η) :
    Env.EstClauses D Δ (Env.hctx (Γ.kill Alpha) Ω) u π α₀ (some a) τ_p w := by
  have hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f :=
    Relation.ReflTransGen.trans hpre hpost
  have hcls : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω :=
    Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hh, hp⟩
  /- round m309A: the residual concludes `Env.EstClausesV_m303I`; its clauses -/
  exact (ReorgEnd.tckResidual_of_trace hinv hbatch hsteps hinvf
    (Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω)
    (fun hm he => Env.mem_endableRootPos hm he) (fun _ h => h) u Ω.hidden hpre hpost
    (fun _ => Iff.rfl) π ℓ α₀ (some a) τ_p_0 τ_p w hr hnv hbtc (.inr ⟨.inl hcls, .inl hex⟩)
    (fun _ _ _ => .inl ⟨by simp, some α₀, fun hd => by
      cases hd with
      | emptyDead hα_eq => cases hα_eq
      | dead hα_eq hn => cases hα_eq; exact hn ((Env.hctx_live_mem_iff _ _ _).2 (.inr hh)), .reflOld rfl⟩)).1

/-- **TC-K at an MB-Keep step** (the consumer form for `Call.Env.OuterFormsCarry.touch_TODO`'s
    `endStep` (ii)): under the hypotheses of `ReorgEnd.tcK_hiddenView`, when the current lifetime
    `a` is dead in the step's context `Env.hctx (kill(Γ, Α)) u` (ReorgEnd-MutableBorrow-Keep's
    premise), the borrow's content has its live form in that context. -/
theorem ReorgEnd.tcK_mbKeep {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b u Ω_f : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hpre : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b u)
    (hpost : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) u Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead u π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hnv : ¬ u.VisiblePath π)
    (hbtc : u.BelowTypedContainer π ℓ α₀ (some a) τ_p_0 τ_p w)
    (hh : α₀ ∈ Ω.hidden) (hp : α₀ ∉ Env.prot Γ Ω)
    (hex : ¬ ∃ η ∈ insert α₀ (Env.chain Ω α₀), u.InsideFoldedHiding π η)
    (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) u) (some a)) :
    HasType D Δ (Env.hctx (Γ.kill Alpha) u) ∅ w τ_p := by
  have hK : Env.hctx (Γ.kill Alpha) u = Env.hctx (Γ.kill Alpha) Ω :=
    (ReorgEnd.hctx_eq (D := D) (Δ := Δ)
      ((ShrEnvEnd.toReorgEnd' hbatch).trans hpre.toReorgEnd))
  rw [hK] at hd ⊢
  exact (ReorgEnd.tcK_hiddenView hinv hbatch hpre hpost hinvf hr hnv hbtc hh hp hex).1
    (.inr ⟨hd, (Env.hctx_live_mem_iff _ _ _).2 (.inr hh)⟩)

end BorrowCheck.LLBCA
