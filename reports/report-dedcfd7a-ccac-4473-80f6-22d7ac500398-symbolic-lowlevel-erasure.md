# Low-level erasure and reserved transport

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-30 02:23 UTC

### 1 — Scope and baseline

Own the five LLBC/Proofs/Sim roots Erasure, Paths, Place, CodeErasure,
Blocks and the three LLBCA/Proofs/Typing roots ReservedTransport,
ReservedEndTransport, TransportMeasures. All prior sources/reports read-only;
no nested agents, git mutations, or rule/invariant changes.

Before edits: all72 frozen whole-byte hashes match approved presentation
exceptions. Prior Invariant SHA remains
`635c7a780c7373628f8fccef656ba6febd7423b949b15cd8136c5c76f860522d`.
The supplied validator confirms all23 protected declarations and the sole
approved zero-pointer-count extension. Complete new source import closure
excludes all10 pending environment/representation roots.

Work topologically, maintaining actual-payload erasure and source-place switch
semantics. ReservedDescriptor/code-erasure contracts remain frozen. Report
saved before proof edits.

### Checkpoint 1 — Runtime erasure

Erasure.lean passes complete-file MCP, no diagnostics/admissions.
`ToLLBC.cases_iff`'s old `.lit lv` RHS was ill-typed because LLBC still takes
the raw concrete literal; migrated it to `.lit lv.lit`. Symbolic has the same
concrete image, and conditional erasure is exactly the actual child's relation.
Forward/backward cases use the frozen `symbolic`/`ifThenElse` rules directly.
`ToLLBC.loans_eq` and existence now follow the same actual-payload semantics.
No main guarantee is weakened; no runtime value is altered. Source saved.

### Checkpoint 2 — Conditional physical-path erasure

Paths.lean passes whole-file MCP without diagnostics/admissions. The proof-only
observer adds exactly:
```lean
| .ifThenElse _ _ v _, .ifThenElse :: P => v.pathToLLBC P
```
Read erasure and branch tracking use the existing virtual-wrapper proof:
unfold `ToLLBC.cases_iff`, then `simpa only [Value.pathToLLBC] using ih ht`.
Write erasure rebuilds only the LLBCα relation (`.ifThenElse rfl hrel`),
not a target path constructor. Disjoint-write framing descends through the
actual child for matching conditional steps; other heads have no such step.
No source-place or frozen Read/Write rule changed. Source saved.

### Checkpoint 3 — Place/code observations

Place.lean needed only the conditional wrapper case in
`Read.pathToLLBC_append`; all operational place proofs validate unchanged.
CodeErasure's lifetime-erasure relation and substitution remain unchanged.
Its auxiliary inversion now explicitly preserves symbolic ID/literal and
both conditional branches. Shape erasure follows the existing first-branch
shape convention; WF erasure transports both branches and reconstructs their
compatibility with `Compat.ofShape`.

`statement_erasure_inv` had an obsolete operand-specific switch arm:
`op.subst eraseLifetimes = op'.subst eraseLifetimes`. The reviewed datatype
uses source places, which have no lifetime substitution. Faithfully migrated
that ill-typed auxiliary equality to `p = p'`, retaining the existential
place, branches, fallback, and both branch/fallback erasure equalities.
The proof remains constructor injection after `simp only [BC.Statement.subst,
BC.Statement.switch.injEq]`; no identity function or new semantic fallback.

Place and CodeErasure pass full-file MCP, no diagnostics/admissions.
Blocks passes unchanged through MCP. All five low-level targets saved/verified.

### Checkpoint 4 — Physical reserved occurrence transport

ReservedTransport.lean passes whole-file MCP, no diagnostics/admissions.
ReservedDescriptor and all key/relation/path-uniqueness contracts are unchanged.
The auxiliary occurrence enumerator gains the faithful physical case:
```lean
| .ifThenElse _ _ c _ => ReservedRecords.prefix .ifThenElse c.reservedRecords
```
This records real occurrences in the actual payload; symbolic is already an
empty leaf under the existing default. It does not select a BC branch or
extract a single-spine logical view.

`Subtype.reservedRecords`: conditional congruence uses `prefix_both`; elimination
uses `prefix_left (e := .ifThenElse) (he := rfl)`, since the step carries no
borrow trace. Literal/symbolic rules have no records. Physical read membership,
its converse, path uniqueness, and root-descriptor inversions cover the new
heads; descriptor inversion correctly rejects the conditional root itself.
`cyclicResLoan_current_eq` remains proved through unchanged stable-key equality.
Source/report saved.

### Checkpoint 5 — Ending correspondence and faithful work classifiers

ReservedEndTransport passes full-file MCP after adding the zero-borrow-trace
conditional path case in `ReservedRecords.relR_prefix`. All descriptors,
stable keys, RelR contracts, and correspondence/uniqueness statements remain
unchanged.

TransportMeasures adds only new datatype cases to the existing proof-only
work/count/classification observers:
```lean
transportWork (.symbolic s lv) = 1 + sizeOf s + sizeOf lv
transportWork (.ifThenElse s b v τ) =
  1 + sizeOf s + sizeOf b + v.transportWork + sizeOf τ
NoHardPending Alpha (.symbolic s lv) = True
NoHardPending Alpha (.ifThenElse s b v τ) = v.NoHardPending Alpha
hardCount Alpha (.symbolic s lv) = 0
hardCount Alpha (.ifThenElse s b v τ) = v.hardCount Alpha
```
Work charges the new syntax, actual recursive work, and stored annotation
size, consistently with existing metadata-bearing wrappers. Hard count/
NoHardPending classify mandatory physical lifetime observers, not BC annotation
contents (as already with mutable-borrow promises and bottom annotations);
the conditional carries no new mandatory lifetime, but all actual-child
obligations remain. `Value.hardCount_eq_zero` descends through that child using
the existing strong-size induction; the symbolic case is zero/True.

Whole-file MCP passes without warnings or admissions. All8 target files have
now received successful complete-file MCP verification. No serious abandoned
proof approach or tactic defect occurred in this batch. Sources saved; final
targeted build/benchmarks and complete axiom/freeze/isolation audits next.

### Checkpoint 6 — Final build and complete standard-only audit

Targeted8-root build succeeded: **764 jobs, 4.323s**. The only warning was the
replayed old private BC `box_right_peel`; the complete audit below proves it
has no effect on any owned constant. Every individual target exits0 without
warnings:

| Root | Seconds | Audited constants |
|---|---:|---:|
| LLBC/Sim/Erasure | 3.972 | 151 |
| LLBC/Sim/Paths | 4.430 | 186 |
| LLBC/Sim/Place | 3.269 | 22 |
| LLBC/Sim/CodeErasure | 3.550 | 99 |
| LLBC/Sim/Blocks | 3.023 | 5 |
| LLBCA/Typing/ReservedTransport | 3.613 | 231 |
| LLBCA/Typing/ReservedEndTransport | 3.161 | 50 |
| LLBCA/Typing/TransportMeasures | 3.716 | 161 |

Actual-file MCP scratch audit traverses all environment constants, filters
by their defining module (`getModuleIdxFor?` / module header), and calls
`Lean.collectAxioms`. Includes all private/generated helpers. Exact results:
```text
Audited 905 constants; sorryAx dependents: []
Other nonstandard axioms: []
Excluded imported modules: []
```
Every owned constant is standard-only; there are **zero direct admissions,
zero transitive admission dependencies, zero false-target blockers**.
Exclusions cover all10 pending environment/representation roots and all four
prior extraction-chain modules in the actual compiled import closure.
No raw inversion or conditional extraction admission is available here.

Explicit checks: erasure existence, write erasure, switch inversion use
`[propext, Quot.sound]`; place erasure, reserved-record transport, and
hard-count characterization use `[propext, Classical.choice, Quot.sound]`.
`lean_verify` separately validates `Subtype.reservedRecords` and code-erasure
WF transport, with no source warnings.

### Checkpoint 7 — Positive regression witnesses

The reserved scratch also checked the following, uniformly for both branch
bits and both transparency flags (axioms `[propext, Quot.sound]`):
```lean
theorem conditionalErasureRegression (D : BC.DeclCtx) (Δ : TyVarCtx)
    (s : SymbolId) (b transparent : Bool) :
    ToLLBC D Δ (.ifThenElse s b (.symbolic s ⟨transparent, .bool true⟩) (.lit .bool))
      (.lit (.bool true)) ∧
    (Value.ifThenElse s b (.symbolic s ⟨transparent, .bool true⟩) (.lit .bool)).pathToLLBC
      [.ifThenElse] = some [] := by
  constructor
  · exact .ifThenElse rfl (.symbolic rfl rfl)
  · simp only [Value.pathToLLBC]

theorem conditionalWorkDecrease (s : SymbolId) (b : Bool) (v : Value) (τ : BC.Value) :
    v.transportWork < (Value.ifThenElse s b v τ).transportWork := by
  simp only [Value.transportWork]
  omega
```
This independently exercises actual-payload erasure without inventing a target
conditional projection, and confirms the new work charge strictly decreases
when descending into the actual child. All sources saved; final integrity/diff
inspection and scratch removal remain.

### Final handoff — 2026-09-30 02:32 UTC

**Result:** all8 bounded targets elaborate and all905 owned constants are
standard-axiom-only. Seven files changed; Blocks validated untouched. No
admissions, blockers, weakened semantic guarantees, or admitted support
dependencies. No advanced Layout/Copy/Move/operand/state-simulation work
was attempted.

| File | Added | Removed |
|---|---:|---:|
| LLBC/Proofs/Sim/Erasure.lean | 13 | 2 |
| LLBC/Proofs/Sim/Paths.lean | 29 | 12 |
| LLBC/Proofs/Sim/Place.lean | 1 | 1 |
| LLBC/Proofs/Sim/CodeErasure.lean | 55 | 19 |
| LLBC/Proofs/Sim/Blocks.lean | 0 | 0 |
| LLBCA/Proofs/Typing/ReservedTransport.lean | 29 | 11 |
| LLBCA/Proofs/Typing/ReservedEndTransport.lean | 1 | 1 |
| LLBCA/Proofs/Typing/TransportMeasures.lean | 8 | 2 |
| **Total** | **136** | **48** |

**Validation:** eight actual-file MCP passes; final targeted build764 jobs in
4.323s; final per-file maximum4.430s. Complete compiled axiom audit and two
positive regression witnesses pass. Both source and compiled import closures
exclude the10 pending roots and four extraction-chain modules.

**Integrity:** all72 frozen whole-byte hashes match, prior Invariant hash
unchanged, and all23 protected declarations still validate. Full owned-file
diffs read; scoped whitespace check passes. ReservedDescriptor, its contracts,
and code-erasure/simulation spec predicates are untouched; only the explicitly
documented faithful auxiliary observer/ill-typed helper migrations were made.
No prior report/source, reference, generator, skill, index/history, or manifest
was edited by this worker. No document generation was needed.

Scratch removed; exact positive regression code is preserved above. All seven
sources and this new incremental report are saved. Ready for the supervisor's
independent review; no whole-repository or review-acceptance claim.
