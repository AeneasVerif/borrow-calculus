/-
  BorrowCheck.BC.Tactics.Trace — trace class of the borrow-checking tactics
  (`set_option trace.bc true`), and of the derived rule of `bc_storage_dead`
  (`set_option trace.bc.storageDead true`: why it does not apply), and the
  option `bc.storageDead.lemma` (`false`: `bc_storage_dead` without its derived
  rule, step by step only); the same for `bc_drop_glue` (`trace.bc.dropGlue`,
  `bc.dropGlue.lemma`).
-/
import Lean

initialize Lean.registerTraceClass `bc
initialize Lean.registerTraceClass `bc.storageDead (inherited := true)
initialize Lean.registerTraceClass `bc.dropGlue (inherited := true)

register_option bc.storageDead.lemma : Bool := {
  defValue := true
  descr := "bc_storage_dead: try the derived rule `wpBlock_storageDead` first"
}

register_option bc.dropGlue.lemma : Bool := {
  defValue := true
  descr := "bc_drop_glue: try the derived rule `wpBlock_dropGlue` first"
}

/-! ### Timing of the tactic phases (for performance work) -/

/-- Accumulated time (ns) and number of calls of the timed phases. -/
initialize bcTimings : IO.Ref (Std.HashMap String (Nat × Nat)) ← IO.mkRef {}

/-- Run `k`, adding its duration to the phase `name`. -/
def bcTimed {m : Type → Type} {α : Type} [Monad m] [MonadLiftT BaseIO m] [MonadFinally m]
    (name : String) (k : m α) : m α := do
  let t0 ← (IO.monoNanosNow : BaseIO Nat)
  try k
  finally
    let t1 ← (IO.monoNanosNow : BaseIO Nat)
    (bcTimings.modify fun h =>
      let (a, b) := h.getD name (0, 0)
      h.insert name (a + (t1 - t0), b + 1) : BaseIO Unit)

/-- `#bc_timing`: print and reset the accumulated phase timings. -/
elab "#bc_timing" : command => do
  let h ← bcTimings.get
  bcTimings.set {}
  let arr := h.toArray.qsort (fun a b => a.2.1 > b.2.1)
  let lines := arr.toList.map fun (n, t, c) =>
    s!"{(Float.ofNat t) / 1e9}s  {c}  {n}"
  Lean.logInfo (String.intercalate "\n" lines)

register_option bc.slowGoals : Bool := {
  defValue := false
  descr := "bc_solve: log the side conditions taking more than 60 ms"
}
