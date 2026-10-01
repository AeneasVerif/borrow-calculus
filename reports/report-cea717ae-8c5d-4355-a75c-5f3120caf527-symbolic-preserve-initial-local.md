# End-write preservation and initial-view local transport

**Status at 2026-09-30 10:07 UTC**

**Final outcome:** both assigned files restored; all exact end-write and
initial-view local headlines are standard-only. No new admission. Exactly two
old Preserve consumers retain inherited shared-view taint, explicitly audited.

Worker `cea717ae-8c5d-4355-a75c-5f3120caf527`; sole proof writer.
Owned: `EndLifetimes/Preservation/Preserve.lean`, `Initial/InitialViewsLocal.lean`,
this report and optional `lean/SymbolicPreserveInitialScratch.lean`.
No other edits, aggregator changes, staging/commits, skill edits or reviewers.
All rules and every invariant/support contract remain frozen.

### 1 — Baseline and dependency-closed scope

Read the supervisor's complete definitive baseline log and the initial
inversion/local-transport sources. Preserve's seven direct import oleans are
present; the missing Preserve olean is due to actual proof errors, not missing
dependencies. Work top-down through the shape inversions, physical write
transport, retained/endpoint helpers and final path facts. Existing tainted
general shared-view helpers must be distinguished in the final owning-module
axiom audit.

InitialViewsLocal follows the now-proved exact conditional-header relation:
recursive transport through the ACTUAL child, unchanged guard/bit/alternative;
symbolic literals exactly equal. Preserve all original theorem guarantees and
support/invariant declarations. Do not visit InitialViewsTransport.

**Status:** source/baseline inspection; no proof edits yet.

### Checkpoint 1 — Shape inversions and core conditional end-write transport

Ten fixed-shape Forgettable inversions now exclude Symbolic/IfThenElse
constructors explicitly. Added the precise conditional inversion returning
actual-payload forgettability AND unchanged alternate BC forgettability.
`Value.Frozen.write` recursively transports only the actual conditional child,
retaining alternative frozen metadata.

The main `Value.endWrite_preserves_transport_var` conditional branch is proved:
local WF uses the recursive actual-payload result plus old alternative WF and
compatibility through backward subtyping; endability preserves both old
obligations; BC subtype congruence changes the selected actual branch according
to the stored bit; structural forgettability retains the old alternative.
`ForgetSide` descends via the actual child's Frozen projection, with unchanged
shared-loan index. No predicate/structure or theorem hypothesis was changed.

**Verification:** `lean_verify Value.endWrite_preserves` reports only
`propext`, `Classical.choice`, `Quot.sound`. Earlier range diagnostics became
UNKNOWN once their errors were fixed because later module errors remain;
no clean-file claim is made yet.

**Key proof:**
```lean
obtain ⟨hc, ht⟩ := hf.ifThenElse_inv
exact .ifThenElse rfl
  (hpres.forgettable (hside.descend (fun h => h.1)) hc) ht
```
**Saved:** yes. **Next:** remaining physical-read/endpoint exclusions and final
subtyping/index write lemmas, then module-wide diagnostics and axiom audit.

### Checkpoint 2 — Preserve fully elaborates without new admissions

**Status:** whole4122+ line Preserve actual-file MCP `success:true`, no
diagnostics. No new `sorry`, resource option, predicate or structure changes.

Remaining repairs were faithful physical constructor coverage:
Read/SequenceLinks/dead-borrow wrapper inversions exclude `.ifThenElse`;
symbolic/conditional heads cannot satisfy the loan-kind or variable-payload
recognizers. Dead-mutable-borrow shared-view transport excludes new symbolic/
conditional source constructors without calling a new oracle.

`Value.write_subtype_back` now maps actual conditional-child writes to the
correct BC congruence branch for the saved bit, leaving the alternative intact.
`Value.alphaAt_write` preserves the descent index through the actual conditional
edge and returns the unchanged index on other projections. No BC/source-place
conditional traversal is involved.

**Important:** compiling the complete module does not imply all old
EndTransform guarantees are sound; existing calls into already-documented
shared-view admissions will be enumerated in the final axiom audit.
The previously checked `Value.endWrite_preserves` itself is standard-only.
**Saved:** yes. **Next:** explicit Preserve import refresh, then InitialViewsLocal.

### Checkpoint 3 — InitialViewsLocal repaired without contract changes

Preserve's explicit import refresh passed (3.5s elaboration,5.15s command),
with only replayed inherited warnings from its dependencies.
InitialViewsLocal then reported exactly the five expected missing cases.
They are repaired; actual-file MCP is clean.

`InitialViews.forgettable` preserves symbolic literals by exact inversion and
transports conditional ACTUAL-child forgettability recursively, retaining the
unchanged alternative BC obligation. `InitialViews.trans` composes conditional
payload relations using the final payload's actual local WF; symbolic values
remain exactly equal. `InitialViews.write` replays the same physical conditional
write with fixed guard/bit/alternative and related payload replacements:
```lean
| ifThenElse hv hPi hout hw ih =>
    subst_vars
    obtain ⟨child, rfl, hc⟩ := h.invert
    obtain ⟨out, hw', hr⟩ := ih hc hnew
    exact ⟨_, .ifThenElse rfl rfl rfl hw', rfl, hr⟩
```
All existing statements, auxiliary relations and paired-list guarantees are
unchanged. No source-place conditional projection or new admission.

**Saved:** yes. **Next:** final two-target build, exhaustive owned-constant audit
with exact inherited admission origins, public checks, timings and frozen cleanup.

### Checkpoint 4 — Exact all-owned axiom and admission-origin audit

Final explicit two-target build passed,806 jobs,8.44s wall;
InitialViewsLocal elaborated in6.8s (Preserve had converged/refreshed in3.5s).

Owning-module `Lean.collectAxioms` scan, including private/generated constants:

| Module | Constants | Standard-only | Inherited sorryAx closures |
|---|---:|---:|---:|
| Preserve | 229 | 227 | 2 |
| InitialViewsLocal | 12 | 12 | 0 |
| **Total** | **241** | **239** | **2** |

There are **zero new/direct admissions** in either owned module.
The only two inherited closures are:

1. `BorrowCheck.LLBCA.Subtype.toEndTransform`
2. private `Value.EndTransform.virtualMutLoan_fakeMutLoan` in Preserve.

A complete dependency traversal through constant values AND types found
exactly two direct admitted origins, both previously documented outside scope:

- `_private.BorrowCheck.LLBCA.Proofs.RetargetSharedUnique.0.BorrowCheck.LLBCA.SubtypeSteps.sharedSubtype_true`
- `_private.BorrowCheck.LLBCA.Proofs.Typing.SharedViewPreservation.0.BorrowCheck.LLBCA.SharedSubtypeVT.subtype_structural`

These stronger consumer theorems were not reclassified as false merely because
they depend on false general helpers; they remain honestly unverified/tainted.
No other owned closure uses `sorryAx` or any nonstandard axiom.
In particular all local initial-view transport is clean, as are the exact
value/environment end-write preservation headlines and `Value.write_subtype_back`.
Individual `lean_verify` checks confirmed those public results. InitialViewsLocal
source scanning flags only the inherited word “opaque” in a documentation
comment, not a proof shortcut or linter diagnostic.

**Saved:** yes. **Next:** final per-file benchmarks, readonly consumer references,
freeze/diff validation, scratch removal and handoff.

### Checkpoint 5 — Complete bounded handoff

**Status at 2026-09-30 10:17 UTC**

**Outcome:** both files compile with no errors or actionable warnings.
No new false claim/admission was needed. InitialViewsLocal's entire12-constant
module is standard-only. Preserve's exact local/environment end-write
preservation, physical Frozen/index/subtype transport and shape inversions are
repaired; only the two explicitly listed preexisting consumer closures remain
tainted. The exhaustive result is **239 standard-only / 2 inherited sorryAx
closures out of241 owned constants**, not a claim that the whole repository
or every EndTransform contract is proved.

**Per-file definitive benchmarks:**

| File | Wall | User | System |
|---|---:|---:|---:|
| Preserve.lean | 4.66s | 4.67s | 1.47s |
| InitialViewsLocal.lean | 8.05s | 6.96s | 1.28s |

Both silent checks passed below60s. Explicit target builds were successful
(Preserve prerequisite refresh and one final combined build); no global build
loop or new resource option.

**Inherited consumer impact:** Lean LSP references show `Subtype.toEndTransform`
used by the private `Value.EndTransform.virtualMutLoan_fakeMutLoan` in this
module, and at `Preservation/PreserveSimple.lean:189` inside private
`Env.ReorgInvariant.preserve_simple_write` (starts156). The private
virtual-to-fake helper has no other source references. No outside module was
edited or asserted newly verified; these are inherited dependency records.

**Preservation checks:**

- All **73 frozen byte hashes** and **23 protected invariant declarations**
  still match.
- Additionally extracted every existing non-theorem declaration in the two
  owned files and compared its complete block against HEAD: **all12 Preserve
  support/invariant declarations byte-unchanged**; Local has none.
  This covers ForgetSide, both EndWritePreserves structures, EndTransform/
  RetainedTransform and the endpoint/graph helper contracts.
- Public theorem guarantees and all prior hypotheses remain unchanged.
  The only new auxiliary declaration is the precise private conditional
  Forgettable inversion theorem; no auxiliary predicate was changed.
- `git diff HEAD --check` passes. No staging/commits/pushes, reference,
  aggregator, skills, InitialViewsTransport or other source edits.
- Owner-staged work preserved. No reviewer dispatch/wait. Only the owned
  `lean/SymbolicPreserveInitialScratch.lean` was removed.

**Deltas:** Preserve **+96/−29**; InitialViewsLocal **+18/−1**.
This report is new. All source changes are saved on disk.

**Reproducible admission-origin traversal:** after the standard owning-module
`Lean.collectAxioms` loop records the two nonstandard owned names into
`tainted : Array Lean.Name`, traverse both constant bodies and types:
```lean
let mut pending := tainted
let mut visited : Lean.NameHashSet := {}
while !pending.isEmpty do
  let name := pending.back!
  pending := pending.pop
  if !visited.contains name then
    visited := visited.insert name
    if let some ci := env.find? name then
      let body := (ci.value? true).map Lean.Expr.getUsedConstants |>.getD #[]
      if body.contains `sorryAx then
        logInfo m!"DIRECT_ADMISSION_ORIGIN {name}"
      pending := pending ++ body ++ ci.type.getUsedConstants
```
This ran successfully through actual-file MCP and returned exactly the two
previously documented direct origins named in Checkpoint4. It does not infer
direct admission locations merely from a `sorryAx` headline.

**Saved state / next:** no outstanding compiler goals, new admissions or
scratch. The supervisor may continue the next bounded prerequisite batch.
The two inherited shared-view closures remain explicitly outside this batch's
proved results; no broad simulation or namespace conditional completion claim.
