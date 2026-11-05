module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.EraseCyclicSets
public import BorrowCheck.LLBCA.Proofs.EraseHidden
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place

@[expose] public section

open scoped Classical

namespace BorrowCheck

namespace BC

/-- The premises and conclusion data of one BC `Reorg-EndLifetimes` step. -/
def reorgEndLifetimes (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env)
    (Alpha : Finset Lifetime) (Γ' : LftCtx) (Ω' : Env) : Prop :=
  NoOutliveFrozen Γ Alpha ∧
  Endable D Δ (Γ.killSet Alpha) Ω ∧
  Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω' ∧
  Γ' = Γ.endLifetimes Alpha

end BC

namespace LLBCA

/-- The premises and conclusion data of one LLBCα `Reorg-EndLifetimes` step. -/
def reorgEndLifetimes (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (Alpha : Finset Lifetime) (Γ' : BC.LftCtx) (Ω' : Env) : Prop :=
  BC.NoOutliveFrozen Γ Alpha ∧
  Endable D Δ (Γ.killSet Alpha) Ω ∧
  Γ' = Γ.endLifetimes Alpha ∧
  ∃ Ωe,
    ReorgEnd D Δ (Γ.killSet Alpha) Ω Ωe ∧
    Ωe.noLifetimeFor (Γ.killSet Alpha) ∧
    Env.EndLifetimes D (Γ.killSet Alpha) Ωe Ω'

theorem BC.LftCtx.dead_killSet {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {α : Lifetime} (hα : α ∈ Alpha) :
    BC.LftDead (Γ.killSet Alpha) α := by
  exact BorrowCheck.BC.LftDead.killSet_mem Γ hα

theorem BC.NoOutliveFrozen.predecessor_not_seed
    {Γ : BC.LftCtx} {c : BC.LftConstraint}
    (hfrozen : Γ.frozen = ∅) (hc : c ∈ Γ.constraints)
    (hne : c.shorter ≠ c.longer) :
    BC.NoOutliveFrozen Γ {c.longer} ∧ BC.LftLive Γ c.shorter ∧
      BC.LftDead (Γ.killSet {c.longer}) (some c.shorter) ∧
      c.shorter ∉ ({c.longer} : Finset Lifetime) := by
  refine ⟨?_, (Γ.liveValid c hc).1, ?_, ?_⟩
  · intro α hα
    simp [hfrozen] at hα
  · exact .mem (fun hlive =>
      (Finset.mem_filter.mp hlive).2
        ⟨c.longer, Finset.mem_singleton_self c.longer, .assum hc⟩)
  · simpa only [Finset.mem_singleton] using hne

theorem LftCtxWellFormed.endLifetimesCtx
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    BC.EndCtx (Γ.killSet Alpha)
      (Γ.endLifetimes Alpha) (Γ.killSet Alpha) :=
  BorrowCheck.BC.EndCtx.refl (Γ.killSet Alpha)
/-! ### The frame dichotomy

A binding that is not in the current frame is constrained by the *outer frames
are frozen* invariant (`doc/Proofs/llbca.typ`, § Environments): every lifetime it
mentions is `∅`, in `Γ.frozen`, or hidden. `NoOutliveFrozen Γ Α` keeps every frozen
lifetime live after killing, so a value mentioning a *concrete* dead target
lifetime can only sit in
the current frame — which is exactly where the reference's own `endable(D, Δ, Γ,
Α, Ω)` looks (§ Reorganizations). Nothing outside the current frame ever has to
be given back or modified while `Α` is ended. -/

/-- A binding position that is *not* in the current frame holds a value all of
    whose lifetimes are `∅`, frozen or hidden. -/
theorem Env.frozenLifetimes_of_not_curFrame {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {b : Binder} {v : Value}
    (hfrozen : Env.OuterFramesFrozen Γ Ω)
    (hget : Ω.bindings[i]? = some (b, v))
    (hout : ¬ i < Ω.curFrame.bindings.length) :
    Value.FrozenLifetimesH Γ Ω.hidden v := by
  -- TODO(selfref): Q6. The positive `outer_frozen` only constrains the BC views and
  -- `init_lfts` of *named* outer bindings, not every lifetime of every outer binding
  -- (e.g. pinned contents, anonymous bindings); the callee's end-of-lifetime steps on
  -- outer frames must be re-argued (design §2.5, §6 Q6).
  sorry

/-- The read form of `Env.frozenLifetimes_of_not_curFrame`: frozen-ness travels
    down a read, because `Value.AllValidLifetimes.read` is generic in the
    lifetime context and therefore applies at `Γ.frozenOnly`. -/
theorem Env.frozenLifetimes_of_envRead_not_curFrame {Γ : BC.LftCtx} {Ω : Env}
    {π : Path} {v : Value}
    (hfrozen : Env.OuterFramesFrozen Γ Ω)
    (hread : EnvRead Ω π v)
    (hout : ¬ π.pos < Ω.curFrame.bindings.length) :
    Value.FrozenLifetimesH Γ Ω.hidden v := by
  cases hread with
  | @base root hlook hinner =>
      obtain ⟨⟨b, root'⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hlook
      change root' = root at hroot
      subst root'
      exact Value.AllValidLifetimes.read
        (Env.frozenLifetimes_of_not_curFrame hfrozen hget hout) hinner.eraseHidden.eraseCyclicSets

/-- **A read of a mutable borrow whose initial lifetime is a concrete member of
    `Α` lands in the current frame.** The borrow mentions `α₀ ∈ Α`, which is not hidden, and
    `NoOutliveFrozen` keeps frozen names alive, so the *outer frames are frozen*
    invariant rules the outer frames out. -/
theorem Env.lt_curFrame_of_envRead_mutBorrow {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v : Value}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hfrozen : Env.OuterFramesFrozen Γ Ω)
    (hread : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : α₀ ∈ Alpha) (hα₀h : α₀ ∉ Ω.hidden) :
    π.pos < Ω.curFrame.bindings.length := by
  by_contra hout
  have h :=
    Env.frozenLifetimes_of_envRead_not_curFrame hfrozen hread hout
  simp only [Value.FrozenLifetimesH, Value.eraseHiddenLoanLifetimes] at h
  have hfr : α₀ ∈ Γ.frozen := by
    rcases (BC.LftCtx.extend_nil_live _ Ω.hidden α₀).mp h.1 with h | h
    · exact h
    · exact absurd h hα₀h
  exact (BC.LftCtx.dead_killSet hα₀).not_live (hgroup.frozen_live hfr)

/-- The mutable-loan counterpart of `Env.lt_curFrame_of_envRead_mutBorrow`. -/
theorem Env.lt_curFrame_of_envRead_mutLoan {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {π : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hfrozen : Env.OuterFramesFrozen Γ Ω)
    (hread : EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs))
    (hα₀ : α₀ ∈ Alpha) (hα₀h : α₀ ∉ Ω.hidden) :
    π.pos < Ω.curFrame.bindings.length := by
  by_contra hout
  have h :=
    Env.frozenLifetimes_of_envRead_not_curFrame hfrozen hread hout
  simp only [Value.FrozenLifetimesH, Value.eraseHiddenLoanLifetimes] at h
  have hfr : α₀ ∈ Γ.frozen := by
    rcases (BC.LftCtx.extend_nil_live _ Ω.hidden α₀).mp h.1 with h | h
    · exact h
    · exact absurd h hα₀h
  exact (BC.LftCtx.dead_killSet hα₀).not_live (hgroup.frozen_live hfr)

/-- **A reorganization write inside the current frame cannot disturb the outer
    frames.** The frame dichotomy sends every give-back to the current frame, so
    this is the cheap half of the *outer frames are frozen* obligation: nothing
    has to be proved about the value written back. -/
theorem Env.OuterFramesFrozen.envWrite_of_lt {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {new : Value}
    (h : Env.OuterFramesFrozen Γ Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hlt : π.pos < Ω.curFrame.bindings.length) :
    Env.OuterFramesFrozen Γ Ω' := by
  cases hwrite with
  | base _ _ hΩ =>
      subst hΩ
      exact h.update_of_lt hlt

theorem EnvRead.write_exists
    {Ω : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old) :
    ∃ Ω', EnvWrite Ω π new Ω' := by
  cases hread with
  | base hlook hread =>
      obtain ⟨out, hwrite⟩ := read_write_exists hread new
      exact ⟨Ω.update π.pos out, .base hlook hwrite rfl⟩

/-- TODO(selfref): the runtime cleanup of `Reorg-EndLifetimes`, run in
    `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}`, keeps the hidden lifetimes (as a set) and
    `hidden_wf_end(Γ, Α, Ω)`. Each ReorgEnd step keeps the hidden lists up to their order (it
    only rewrites lifetimes, moves contents and gives values back), adds no lifetime to the BC
    view of a named binding, and creates no fold anchor; a give-back out of a `⊥` content only
    exposes anchors that are dead in `Ξ` (its `dead(α₀)` premise and `β ≤ α₀`). Missing: the
    step-by-step proof. This is the single preservation obligation of the `hiddenWf` field of
    `Env.ReorgInvariant`. -/
theorem Env.HiddenWfEnd.reorgEnd_selfref {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (_hstep : ReorgEnd D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω')
    (_h : Env.HiddenWfEnd Γ Alpha Ω) :
    (∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) ∧ Env.HiddenWfEnd Γ Alpha Ω' := by
  sorry

end LLBCA

end BorrowCheck

end
