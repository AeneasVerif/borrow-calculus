# Symbolic LLBCα foundations and BC EndableSubst

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-30 01:00 UTC

Owned: BC `Proofs/EndableSubst.lean`; LLBCα
`Proofs/{Env,Lifetime,Path,Frozen,HasNoVariable,TyVarCtx,WeakWellFormed,WellFormed,Reorganization,ReadWriteSelf}.lean`;
this report; optional reserved scratch. All previous sources/reports read-only.
No formal rule/invariant edits, no nested agent or git mutation.

### 1 — Isolation and baseline

The source import closure contains 66 project/dependency module names and
does not include pending `BC.Proofs.TransFree` or `MoveTransport`.
All 73 frozen source hashes match approved presentation exceptions.
Re-read current proof/MCP instructions. In particular the type-variable and
simulation invariant structures, though under Proofs, must remain unchanged.

Proceed topologically, validating unchanged files without inventing edits.
Physical conditional paths traverse only the actual payload; BC annotations
are not physical children. Any genuine false theorem will be independently
refuted and explicitly TODO-admitted, never weakened.

**Saved:** report only.

### Checkpoint 1 — Env/lifetime/type-context/frozen prerequisites

Env and Lifetime pass actual-file MCP unchanged. TyVarCtx's two empty MCP
replies were UNKNOWN; prescribed definitive per-file check exited 0 in 3.033s,
no diagnostics. Its invariant structure is completely unchanged.

`HasNoVariable.lean`: proof-only BC observer adds True for symbols and
conjunction for both conditional BC branches; MCP verifies it.
`Frozen.lean`: proof-only `MutLoansLive` adds True for symbolic literals and
recurses only into the actual conditional payload (embedded BC annotations
contain no concrete mutable loans). BC validity monotonicity recurses on both
BC branches; LLBCα validity monotonicity recurses on actual payload and invokes
BC monotonicity for its alternative annotation. Full-file MCP passes with no
diagnostics/admissions.

Exact LLBCα conditional case:
```lean
| ifThenElse s b v τ =>
    exact ⟨ih v (by simp at hsize; omega) h.1,
      BC.Value.AllValidLifetimes.monoLive hlive h.2⟩
```
All source edits saved. No formal invariant changed.

### Checkpoint 2 — Physical conditional path core

`Path.lean`: added the actual-payload `ifThenElse` case to read/write append,
split, determinism, and readback. Each matching case injects the source/path
equalities, retaining guard, Boolean, and alternative type while recursing only
into the physical payload. Existing case matrices gain explicit impossible
conditional-projection branches.

`Value.childAt` now selects only the actual payload on `.ifThenElse`;
`UnfoldedPath.write` uses the same existing `.step` rule to propagate the
side condition. No source-place or outer-shared-loan judgement is extended.

Determinism initially tried `simp at hp'`, but the old proof leaves its own
path equality `hp` un-substituted. `simp_all` within each explicit impossible
case sees both equalities and proves projection disjointness. No semantic
goal broadcasting. Current prefix MCP has no diagnostics but success:false
(UNKNOWN), since the later path-observer cases remain unfinished.
Sources saved; no admission.

### Checkpoint 3 — Complete physical path module verified

Full Path MCP now returns `success: true`, no diagnostics/admissions.
Completed `Read.cons_iff`, disjoint-read preservation, branch comparability,
borrow-trace helpers, and loan inclusion. The conditional child is transparent
to branch/borrow trace (not a new borrow or ADT field). Added corresponding
proof-only observer equations and two simp lemmas. All semantic `Read`/`Write`
cases recurse only into actual payload.

**Conditional comparability:** after destructing the second path, only its
`.ifThenElse` head can select a child; child equality identifies the payload,
then `PathElems.comparable_cons (ih hread hbranches)` reconstructs comparison.
Disjoint writes use `ih (PathElems.disjoint_cons hd)`.

**Editing dead end:** context-marker-only patch hints were insufficiently
specific and inserted three path-observer cases into BC injection lemmas and
one inversion case into Read.split. Immediate MCP errors identified the
misplacements; removed them and reapplied with contiguous full declaration
context. The final verified source contains no BC conditional projection case.
All saved. Next: remaining WF/WeakWF and independent BC EndableSubst.

### Checkpoint 4 — WeakWF/self-write and local WF descent

Reorganization validates unchanged. `ReadWriteSelf` adds
`| ifThenElse hv hP hr ih => exact .ifThenElse hv hP hv ih`; full MCP passes.
WeakWellFormed's physical read projects the actual payload's WF.
Its conversion theorem removes obsolete literal enum cases (the wrapper
converts uniformly) and handles conditional Boolean orientation explicitly:
false gives `⟨h.2.2.symm, h.2.1, hw⟩`, true gives `⟨h.2.2, hw, h.2.1⟩`
after unfolding conversion/WF. Full MCP passes without admissions.

WellFormed's proof-only `alphaAt` now follows the actual conditional payload
at unchanged `Α`. Added mode/alpha monotonicity, physical read/WF index,
alphaAt append, frozen/valid read, and forgettability alpha-transport cases.
No Env.WeakWellFormed or TyVarCtx invariant fields were edited.
Current WF prefix MCP remains UNKNOWN-empty while later cases are pending;
all edits saved.

### Checkpoint 5 — LLBCα WellFormed completely verified

Whole WellFormed module now returns MCP `success: true`, no diagnostics.
Completed context/frozen monotonicity, ordinary/shared forgettability,
SharedSubtypeVT monotonicity, concrete-mutable-loan liveness transport, and
BC-view WF/frozenness proofs. `SharedSubtypeVT.lit` now transports its newly
explicit BC shared-subtype premise: `.lit hv hτ (hs.mono hΓΓ')`.

Proof-only `Value.BCWellFormed` gains symbolic True and actual-payload
BCWellFormed plus alternative BC WF and compatibility for conditionals. Its
old cases and all formal invariants remain unchanged. Both conversion WF
proofs use the true/false orientation explicitly; frozen conversion uses
`⟨hfrozen.2, hv⟩` when false and `⟨hv, hfrozen.2⟩` when true.

Removed three stale `BC.Literal.Val.toType` simp arguments reported unused
after literal-wrapper migration. No linter suppression or weakened statements.
Sources saved; every LLBCα target now passes or has a definitive unchanged-file
check. Remaining bounded work: BC EndableSubst and final batch audit.

### Checkpoint 6 — BC EndableSubst verified

BC `EndableSubst.lean` full MCP now passes without diagnostics/admissions.
Extended lifetime-validity equivalence, no-empty-lifetime substitution, and
lifetime-set inclusion structurally over symbols/conditionals.
The forgettability/endability witness theorem combines the two branch
existentials without changing the theorem's assumptions:
```lean
obtain ⟨f₀, he₀, hend₀, hl₀⟩ := ih₀.1 Γ_v htarget hl.1 hn.1
obtain ⟨f₁, he₁, hend₁, hl₁⟩ := ih₁.1 Γ_v htarget hl.2 hn.2
refine ⟨.ifThenElse s f₀ f₁, ?_, ⟨hend₀, hend₁⟩, ⟨hl₀, hl₁⟩⟩
simp only [Value.substDecl]
exact ⟨.ifThenElse rfl rfl he₀.1 he₁.1,
  .ifThenElse rfl rfl he₀.2 he₁.2⟩
```
Symbolic values use their unchanged instantiated self as the witness.
All eleven targets now pass actual-file MCP or the documented definitive
unchanged-file fallback. No new false theorem was encountered.
Sources saved. Final targeted build, complete axiom/import audit, timings,
frozen hashes and diff review next; no further proof family.

### Checkpoint 7 — Eleven-target build and complete axiom/isolation audit

Targeted build passed (753 dependency jobs, 6.497s wall). Only warning is
replayed from the read-only foundation's unused `box_right_peel`; no owned
target emits a warning. Rebuilt WellFormed elaboration was 4.9s, WeakWF 3.4s,
BC EndableSubst 2.6s, LLBCα Reorganization 2.3s, ReadWriteSelf 2.0s.

The reserved scratch imported all eleven target modules and audited every
constant whose defining module is one of those targets using
`Lean.collectAxioms`. Actual-file MCP reports:
```text
Audited 1268 constants across eleven owned modules; sorryAx dependents: []
Pending-review TF modules imported: []
```
Thus there are zero direct or transitive admission dependencies in this batch
and no dependency on pending TransFree/MoveTransport. Individual `lean_verify`
checks confirm standard axioms for `TypeDecl.fieldTypes_endable_equiv`,
`Value.WellFormed.toBC`, and only `propext` for physical `Read.det`.

Scratch is removed now; audit evidence retained here. All sources saved.

### Checkpoint 8 — Final eleven-target handoff

**Status at 2026-09-30 01:17 UTC:** objective complete; no new admission,
false target, or unresolved proof. Ready for independent review.

All paths below are relative to `lean/BorrowCheck/`:

| File | Final wall time | LoC delta |
| --- | ---: | ---: |
| `BC/Proofs/EndableSubst.lean` | 3.462 s | +49/−2 |
| `LLBCA/Proofs/Env.lean` | 3.345 s | unchanged |
| `LLBCA/Proofs/Lifetime.lean` | 3.024 s | unchanged |
| `LLBCA/Proofs/Path.lean` | 4.593 s | +192/−2 |
| `LLBCA/Proofs/Frozen.lean` | 3.387 s | +10/−0 |
| `LLBCA/Proofs/HasNoVariable.lean` | 3.515 s | +2/−0 |
| `LLBCA/Proofs/TyVarCtx.lean` | 3.031 s | unchanged |
| `LLBCA/Proofs/WeakWellFormed.lean` | 4.178 s | +14/−5 |
| `LLBCA/Proofs/WellFormed.lean` | 5.627 s | +106/−6 |
| `LLBCA/Proofs/Reorganization.lean` | 3.243 s | unchanged |
| `LLBCA/Proofs/ReadWriteSelf.lean` | 3.217 s | +1/−0 |

Every final `lake env lean` benchmark exited 0 without diagnostics; all below
60s. All edited files also have successful empty actual-file MCP diagnostics.
The unchanged TyVarCtx was checked definitively after UNKNOWN MCP retries.
The complete **1268-constant** audit has zero `sorryAx` dependents and zero
imports of pending TF modules.

**Closed targets:** physical conditional read/write and trace properties,
WF/WeakWF/frozen/validity descent and context/index transport, exact BC-view
orientation, symbolic literal-wrapper migration, self-write, BC endability
substitution witnesses. No source-place or outer-shared-loan rule was added.
All existing public theorem statements, invariant structures, and old observer
cases are preserved. Only faithful new-datatype cases were added to proof-only
observers.

**Integrity:** complete changed-file diffs reviewed; whitespace check passes;
all 73 frozen hashes match approved presentation exceptions; scratch removed.
No old reports, released source, git index/history, reference, generator,
skills, or frozen formal definitions/invariants modified. No full-repository
build claimed; no later typing/simulation family entered.

**Saved:** seven changed sources and this incremental report.
