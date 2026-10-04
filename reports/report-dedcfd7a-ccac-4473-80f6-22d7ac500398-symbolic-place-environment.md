# Physical place and environment proof repair

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-30 04:16 UTC

### 1 — Scope and baseline

Own only Sim/Paths/{Place,PlaceAgreement,MutablePaths,WriteReadCases} and
Sim/Environment/{UnderVar,ReadForgettable}. Prior sources/reports, contracts,
and all language/invariant/spec declarations are frozen. No nested agents,
questions, git mutations, or synthetic source-place conditional traversal.

All73 frozen hashes and23 protected declarations match before edits.
Each root's full closure excludes pending namespace/call changes and known
false extraction/shared-view modules. Paths/Place already imports Core/Helpers,
which contains the known false `wf_consAnon_loanFree`; do not consume that
theorem. Final axiom audit must distinguish import presence from actual taint.

Work WriteReadCases→UnderVar→ReadForgettable, and the independent physical
place roots. Report saved before edits.

### Checkpoint 1 — Physical read/write cases and under-variable facts

WriteReadCases passes MCP unchanged, preserving GivenBack and all path-prefix
contracts. UnderVar now passes complete-file MCP without diagnostics/admissions.
`Env.WellFormed.read_emptyWf` descends through the conditional's actual child,
selecting BC WF branch `.2.1` for true and `.2.2` for false after unfolding
the orientation. The physical child read is appended using Read.ifThenElse.

Variable-ancestor inversion rejects a conditional root at the `.var` step;
conditional writes preserve `Call.varPayloads` through the actual-child IH.
Four remaining root-variable read/write inversions get explicit impossible
conditional cases. No UnderVar/cyclic-pair invariant or theorem statement
changed. Source saved.

### Checkpoint 2 — Forgettability along actual physical reads

ReadForgettable passes whole-file MCP, no diagnostics/admissions.
The new conditional Read case inverts the frozen conditional Forgettable
premise, then applies the IH to its actual payload and appended physical read:
```lean
| ifThenElse hv hc ht =>
    cases hv
    exact ih (henv.append (.ifThenElse rfl rfl (.base rfl rfl))) hc
```
The alternative BC annotation is not traversed physically. Existing
single-head inversions gain explicit impossible symbolic/conditional cases,
including BC forgettability inversion at a reserved borrow's mutable view.
All indices, WF premises, and public conclusions stay unchanged. Source saved.

### Checkpoint 3 — Place roots and restricted path relations

Paths/Place passes whole-file MCP after adding only the raw conditional case
to `read_write_exists`, rebuilding Write.ifThenElse around the actual-child
write witness. Its existing WriteRead and PlaceRoot predicates are untouched.
PlaceAgreement and MutablePaths pass MCP unchanged; in particular MutRead is
not extended with a conditional constructor. No source-place traversal was
invented, and no insertion/WF helper was used.

All6 targets now have successful complete-file MCP checks, with no
diagnostics/admissions. No serious failed proof approach or mathematical
blocker arose. Sources saved; final targeted build, timings and complete
axiom/import audit next.

### Checkpoint 4 — Final validation and complete clean taint audit

Targeted6-root build passed **765 jobs in11.384s**. It replayed the known
BC box-peeling and Core.Helpers insertion admission warnings; neither is used
by an owned result. Individual checks exit0 without diagnostics:

| Root | Seconds | Audited constants |
|---|---:|---:|
| Paths/Place | 3.466 | 42 |
| Paths/PlaceAgreement | 3.893 | 7 |
| Paths/MutablePaths | 3.027 | 27 |
| Paths/WriteReadCases | 3.048 | 8 |
| Environment/UnderVar | 3.386 | 66 |
| Environment/ReadForgettable | 3.400 | 3 |

Actual-file MCP scratch traversed every constant defined by the six roots,
including private/compiler companions, and applied `Lean.collectAxioms`:
```text
Audited 153 constants; sorryAx dependents: []
Other nonstandard axioms: []
Excluded imported modules: []
```
All153 constants are standard-only: **zero admissions and zero direct/transitive
taint**. This explicitly discharges the pre-existing Core.Helpers-import risk.
Exclusions cover pending LinkedSubtype/BorrowDep/call-instantiation/Symbols
modules plus the known false extraction/shared-view modules.
`lean_verify` separately confirms read_forgettable and read_write_exists, with
no warnings. Maximum file3.893s.

### Checkpoint 5 — Raw physical versus restricted mutable-path regressions

Two actual-file MCP regressions use only `[propext]`, uniformly for both Bool
orientations and arbitrary alternative metadata:
```lean
theorem conditionalPhysicalNotMutable (s : SymbolId) (b : Bool) (v : Value) (τ : BC.Value) :
    Read (.ifThenElse s b v τ) [.ifThenElse] v ∧
    ¬ MutRead (.ifThenElse s b v τ) [.ifThenElse] v := by
  refine ⟨.ifThenElse rfl rfl (.base rfl rfl), ?_⟩
  intro h
  cases h with
  | base hp hv => cases hp
  | derefBox hv | derefMutBorrow hv | fakeMutLoan hv | resLoan hv
  | virtualBottom hv | fieldTuple hv | fieldAdt hv => cases hv

theorem conditionalWriteRegression (s : SymbolId) (b : Bool)
    (v new : Value) (τ : BC.Value) :
    ∃ out, Write (.ifThenElse s b v τ) [.ifThenElse] new out ∧
      Read out [.ifThenElse] new := by
  obtain ⟨out, hw⟩ := read_write_exists
    (Read.ifThenElse (s := s) (b := b) (τ := τ) (v := v) rfl rfl (.base rfl rfl)) new
  exact ⟨out, hw, hw.readback⟩
```
The first guards against inadvertently extending the frozen restricted path
relation. The second exercises the new raw write-existence case and public
readback. An initial test tried `Write.det`, but that declaration is private
in the reviewed Path module; the test now uses the public readback guarantee
instead, with no out-of-scope helper edit.

### Final handoff — 2026-09-30 04:25 UTC

All6 targets pass; all153 owned constants are standard-only. Three files
changed, three validated unchanged. No admissions, false-target blockers,
or direct/transitive admission dependencies.

| File under Sim | Added | Removed |
|---|---:|---:|
| Paths/Place.lean | 4 | 0 |
| Paths/PlaceAgreement.lean | 0 | 0 |
| Paths/MutablePaths.lean | 0 | 0 |
| Paths/WriteReadCases.lean | 0 | 0 |
| Environment/UnderVar.lean | 17 | 6 |
| Environment/ReadForgettable.lean | 24 | 0 |
| **Total** | **45** | **6** |

Final build765 jobs; maximum file3.893s. Six actual-file MCP passes, complete
constant audit, two restricted/physical-path regressions and separate axiom
verification all pass. The pre-existing Helpers import does not taint any
owned result; its known false insertion helper is not consumed.

All73 current frozen hashes and23 protected declarations match. Source and
compiled pending/admitted-module exclusions pass. Complete changed-file
diffs inspected; scoped whitespace check passes. Every existing theorem
statement, language rule, WriteRead/MutRead/PlaceRoot/GivenBack relation and
environment invariant remains unchanged.

Scratch removed; exact regression code preserved above. No prior source/report,
reference, generator, skill, manifest, index/history, or out-of-scope
Access/WritePullback/shared-preparation/simulation/Retarget family was edited.
No document generation required. Saved and ready for independent review;
no full-repository claim.
