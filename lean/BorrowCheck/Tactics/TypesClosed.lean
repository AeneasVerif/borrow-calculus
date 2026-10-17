module

public import Lean

/-!
# Discharging `Δ.TypesClosed`

`types_closed` proves `Δ.TypesClosed` (every concretization of an LLBCα
type-variable context is closed) from a hypothesis of the context. Its rules are
declared next to the hypotheses it reads (`LLBCA.TyVarCtx.TypesClosed` and the
LLBC simulation invariant); this file only declares the syntax, so that both can
extend it.
-/

@[expose] public section

/-- Prove `Δ.TypesClosed` from a hypothesis of the context. -/
syntax "types_closed" : tactic

end
