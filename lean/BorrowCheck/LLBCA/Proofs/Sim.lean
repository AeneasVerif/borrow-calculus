module

public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowDep
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas
public import BorrowCheck.LLBCA.Proofs.Sim.Core.Contracts
public import BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCContext
public import BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCTransportRv
public import BorrowCheck.LLBCA.Proofs.Sim.Core.HiddenWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Core.OfBC
public import BorrowCheck.LLBCA.Proofs.Sim.Core.Fuel
public import BorrowCheck.LLBCA.Proofs.Sim.Core.Helpers
public import BorrowCheck.LLBCA.Proofs.Sim.Core.TypeInversion
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Environment
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Access
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Write
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Operand
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue
public import BorrowCheck.LLBCA.Proofs.Sim.Assign
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.Acyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdate
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.SharedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.MixedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Statement

/-!
Simulation proof layout:

* `Core`, `Environment`, `Paths`, `Move`, and `BorrowGraph` contain shared support.
* `Refinement` groups constructor views, initial/current views, cyclic snapshots
  and observations, preparation, and indexed view updates.
* `Operand`, `Rvalue`, and `Assign` contain their respective simulation proofs.
* `Call` separates entry, body instantiation, source execution, framing, returns,
  and stopping outcomes; `Call.Simulation` is the main call theorem.
* `Reorg.EndLifetimes` separates cleanup, shared borrows, cyclic handling,
  preservation, and structural transforms; `Run` assembles the ending phases.

The top-level `Statement` and `Loop` modules compose these results. Folder
boundaries organize imports, not theorem namespaces.
-/

@[expose] public section

end
