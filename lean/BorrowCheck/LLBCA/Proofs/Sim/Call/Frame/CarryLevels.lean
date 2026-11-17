module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterWalk

/-!
# The depth of a binding position

`Env.frameDepth`: the number of frame markers before a binding position (`0` in the current
frame). Round m83I: the carry levels of KC-3 (`Env.EntryFrozen`, `Env.frozenAtEntry`,
`Env.CarryLevels` and its lemmas) are deleted with their only consumer, the End-exit P3D
threading (`reports/bc3-wI-m80.md` §5): their `Z` had no source (round m9).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The depth of a binding position: the number of frame markers before it (`0` in the current
    frame). -/
def Env.depthAt : List EnvElem → Nat → Nat
  | [], _ => 0
  | .frame :: es, i => Env.depthAt es i + 1
  | .binding _ _ :: _, 0 => 0
  | .binding _ _ :: es, i + 1 => Env.depthAt es i

/-- The depth of the frame of a binding position of `Ω`. -/
def Env.frameDepth (Ω : Env) (i : Nat) : Nat := Env.depthAt Ω.elems i

end BorrowCheck.LLBCA

end
