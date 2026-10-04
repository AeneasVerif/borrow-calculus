# Symbolic fast program repair

**Status at 2026-10-01 11:10 UTC**

Direct parent authorization received for the two production files below, this
report, and optional removable scratch. No other sources will be edited.

### 1 — Initial diagnostics and original literal domain

**Context:** `lean/BorrowCheck/LLBC/Proofs/Sim/ExecutionPreservation.lean` /
`EvalStmt.free_executionState`; `lean/BorrowCheck/LLBC/Proofs/Sim/Program.lean`.

**Finding:** The missing `switchSymbolic` alternative occurs in a theorem
restricted to `.free`, so syntax discrimination should discharge it rather than
requiring symbolic execution preservation. Program has missing symbolic and
conditional value cases, obsolete operand handling for a switch place, raw
literal alias drift, and an outdated conjunction projection. HEAD confirms
`LLBCA.Literal` was `abbrev Literal := BC.Literal.Val`; explicitly spelling that
original raw branch type preserves the original theorem domain.

**Validation:** MCP Program diagnostics reproduce the parent build errors.
Both production files initially have zero git diff. All four required skills
read. Rules, invariants, and theorem contracts remain frozen.

### Checkpoint 2 — Both files pass full MCP diagnostics

**Status:** proved; no new admissions.

**Context:** `Program.observe_value`, `Program.observe_statement`,
`Program.observe_litBranches`, `Program.call_body_agreement`, and
`EvalStmt.free_executionState`.

**Approach taken:** The new symbolic value case closes with
`simp only [BC.Value.subst]`; MCP multi-attempt reports no goals or diagnostics.
Plain `rfl` failed because substitution does not reduce definitionally here.
The conditional case follows the existing union-support recursion:

```lean
  | ifThenElse s τ₀ τ₁ =>
      simp only [BC.Value.typeVars, Finset.mem_union, or_imp] at ht
      simp only [BC.Value.subst]
      congr 1
      · exact observe_value δ σ ρ τ₀ (fun a ha => (ht a).1 ha)
      · exact observe_value δ σ ρ τ₁ (fun a ha => (ht a).2 ha)
```

Ordinary switch substitution leaves its place unchanged; only branch and
fallback recursion remain. The branch literal annotation now explicitly uses
`BC.Literal.Val`. The well-formedness projection selects `.1` from the existing
tail conjunction, preserving both source-symbol-freedom requirements.
The new `switchSymbolic he` alternative of `free_executionState` closes by
`cases he`, since its syntax equality contradicts `.free`.

**Validation:** Full-file MCP diagnostics return `success: true`, empty items,
and no failed dependencies for both files. Original termination hints remain;
their warnings disappeared after the upstream errors were repaired.

**File saved to disk:** yes. **Next step:** exact-module axiom checks and one
final two-target build; no global build or staging.

### Checkpoint 3 — Final targeted build passed

**Status at 2026-10-01 11:11 UTC**

**Status:** both owned modules compile with genuine proofs; no provisional
admissions required.

**Validation:**

- Full-file MCP diagnostics: both `success: true`, zero diagnostics.
- `lake build BorrowCheck.LLBC.Proofs.Sim.ExecutionPreservation BorrowCheck.LLBC.Proofs.Sim.Program`
  exited 0, 1042 jobs, 4.64 seconds wall-clock. ExecutionPreservation built
  in 2.2 seconds; Program built in 2.9 seconds.
- No warnings originate in either owned module. The build replayed existing
  dependency `sorry` warnings; those sources were not modified.
- MCP `lean_verify` for `EvalStmt.free_executionState`, `Program.observe_value`,
  `Program.observe_statement`, `Program.observe_litBranches`, and
  `Program.call_body_agreement` reports exactly `propext`, `Classical.choice`,
  and `Quot.sound`, with no warnings. All five changed declarations have
  neither direct nor inherited `sorryAx`; new provisional roots/consumers: zero.
- `git diff --check` passed. Final diff inspected directly; rules, invariants,
  theorem hypotheses and conclusions are unchanged. The sole signature
  spelling migration restores the original raw literal domain as documented
  above, rather than using the newly introduced runtime wrapper.
- Scratch was never created; `lean/SymbolicFastProgramScratch.lean` is absent.
  No global build, staging, commit, push, nested agent, or reviewer was run.

**Production LoC delta:** ExecutionPreservation +1/−1; Program +12/−5.
This new report contains the incremental record. Parent owns the next global
build, staging, later sorry campaign, and final independent review.

**File saved to disk:** yes. **Remaining owned work:** none.
