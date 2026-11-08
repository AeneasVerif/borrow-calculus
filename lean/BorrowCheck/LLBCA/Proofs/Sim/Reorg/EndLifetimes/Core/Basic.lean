module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.EraseCyclicSets
public import BorrowCheck.LLBCA.Proofs.EraseHidden
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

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
/-- **A reorganization write inside the current frame cannot disturb the outer
    frames.** Nothing has to be proved about the value written. -/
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


end LLBCA

end BorrowCheck

end
