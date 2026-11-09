module

public import BorrowCheck.Sim.WrapperDefs
public import BorrowCheck.PL.Proofs.Erasure
public import BorrowCheck.PL.Proofs.Simulation.Proofs.PLEnv
public import BorrowCheck.PL.EvalProgram

@[expose] public section

namespace BorrowCheck.Sim

/-! ### The wrapper state, with the outer binding erased -/

/-- The wrapper state is the empty state with the outer binding `x ↦ b₀`. -/
theorem wrapperState_eq :
    wrapperState = (⟨∅, []⟩ : PL.State).attach wrapperBlock wrapperBlockValue wrapperVar :=
  rfl

theorem detached_empty : PL.Detached wrapperBlock ⟨∅, []⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [PL.Heap.dom]
  · intro id_block v h
    simp [PL.Heap.lookup] at h
  · intro y h
    cases h

end BorrowCheck.Sim

end
