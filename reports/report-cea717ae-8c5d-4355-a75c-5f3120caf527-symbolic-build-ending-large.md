# Last four large ending roots from the original full-build sweep

**Status at 2026-09-30 11:35 UTC**

Worker `cea717ae-8c5d-4355-a75c-5f3120caf527`; sole proof writer.
Owned: Cleanup/Cleanup, Cyclic/DissolveValue, Transform/TransformGiveBack,
Transform/TransformPair, this report and optional
`lean/SymbolicBuildEndingLargeScratch.lean`.
No other sources/aggregators, global build, staging/commits, skills or reviewers.
All73 frozen hashes and23 protected declarations match at entry.

### 1 — Exact diagnostics and contract boundaries

Read the original full-build diagnostics and source declaration inventory.
Cleanup's NoHard/phase predicates, dissolution data/occurrence/support
contracts, EndWriteData and all endpoint/transform invariants remain fixed.
The pure `Value.dissolveAt` rewriting function is incomplete on the new value
constructors; a faithful executable completion must preserve symbolic ID/full
Literal and conditional guard/bit/alternative while rewriting the actual child.
This is not permission to modify any dissolution support predicate.

Top-down work: structural Cleanup and wrapper/leaf inversion repairs in
TransformGiveBack/TransformPair, then the larger dissolution proof families.
Every newly suspected false guarantee requires independent full-premise proof;
existing taint is inventoried separately. **Status:** no proof edits yet.

### Checkpoint 1 — Cleanup and TransformPair restored

Both complete files have actual-file MCP `success:true`, no diagnostics.
Cleanup's actual conditional child propagates NoHardPendingIn under physical
Read/Write, and its root-only future-valid observer remains trivial on symbolic/
conditional roots. Simple-ending child-equality proofs account for `.ifThenElse`
without changing any phase predicate, operation or theorem premise.

TransformPair's tuple/ADT physical-read inversions exclude `.ifThenElse`;
shared-view wrapper proofs exclude incompatible symbolic/conditional source
constructors. Existing actual field replacement/subtype/link/path witnesses
are retained exactly. No support declaration or new admission.

**Saved:** yes. **Next:** remaining give-back endpoint constructor exclusions,
then real recursive dissolution cases and complete axiom audit.

### Checkpoint 2 — TransformGiveBack restored

The complete2920+ line module has actual-file MCP `success:true`, no diagnostics.
Every changed proof is a precise endpoint/leaf/child incompatibility: a
conditional physical Write cannot have a mutable/cyclic-borrow or loan root
unless its unchanged root constructor agrees; leaf loan reads cannot cross
the new edge. The loan/borrow family classifiers still return their original
values and reject symbolic/conditional non-endpoints.

All real two-write origin/target/linkage/uniqueness/typing proofs remain
intact. `EndWriteData`, `Env.GivenBackTrace` and both numerical head classifiers
are unchanged. No new admission or new global-WF inference.
**Saved:** yes. **Next:** dissolution actual-child transformation and its
frozen/index/forgettable/WF/shared-view proof cases.

### Checkpoint 3 — DissolveValue fully elaborates

The complete dissolution module has actual-file MCP `success:true`, no
diagnostics. No new admission or changed theorem/support contract.
The only definition change is the executable `Value.dissolveAt` completion:
symbolic values are exact identity; conditional guard, Boolean bit and
alternative BC annotation are unchanged while only the actual child recurses.

Actual Read lifting carries DissolveUnique/DissolveOcc/DissolveSide to the
child at the same accumulated shared-loan index. The identity/Frozen proofs
recurse through that physical edge. Forgettability transports the actual
premise and retains the original alternative BC premise:
```lean
exact .ifThenElse rfl
  (ihf (sizeOf inner) (by simp at hsize; omega) hwf.1
    (fun hr => hunique (.ifThenElse rfl rfl hr))
    (hside.step (fun _ _ hr => ⟨_, .ifThenElse rfl rfl hr⟩)) rfl hc) ht
```
WF/BC-back-subtyping rebuilds compatibility from the actual child's recursive
subtype result, then chooses the correct BC conditional branch by the saved
bit. The shared-view induction retains symbolic identity and literal subtype
premises; conditional elimination recurses through the actual physical child,
not through a nonexistent source-place rule.

All dissolution data/occurrence/index-side/result structures remain unchanged.
Existing shared-view admission dependencies are not assumed clean merely
because the file now compiles. **Saved:** yes.
**Next:** final four-target build and exhaustive closure/origin audit,
headlines, per-file timing and definition-preservation checks.

### Checkpoint 4 — Final build and exhaustive admission disposition

The single explicit four-target build passed (809 jobs, 5.89s wall).
No global build was run.

| Owning module | All constants | Standard-only | Inherited sorryAx closures |
|---|---:|---:|---:|
| Cleanup | 69 | 69 | 0 |
| DissolveValue | 181 | 179 | 2 |
| TransformGiveBack | 118 | 118 | 0 |
| TransformPair | 10 | 10 | 0 |
| **Total** | **378** | **376** | **2** |

`Lean.collectAxioms` covered every owning-module public, private and generated
constant; only propext/Classical.choice/Quot.sound are whitelisted.
There are **zero new/direct admissions** in this batch. Exactly two inherited
closures remain: private `Value.dissolveAt_sharedView` and public
`Value.dissolveAt_result`. Both have exactly one direct admission origin:
`_private.BorrowCheck.LLBCA.Proofs.Typing.SharedViewPreservation.0.BorrowCheck.LLBCA.SharedSubtypeVT.subtype_structural`.
The dependency enters the existing cyclic-loan stored-view chain through
`SharedSubtypeVT.subtype_of_le`, not through the new symbolic/conditional arms.
The complete `DissolveResult` headline is therefore **tainted**, not an
admission-free proof or a newly refuted claim. Its independent
WF/back-subtyping/identity/Frozen/forgettable helpers are all standard-only.

**Audit pitfall resolved:** Lean4.33's imported axiom summaries remain available
when an imported theorem body is omitted. An initial body traversal therefore
reported no origin despite a genuine sorryAx closure; this was rejected, not
interpreted as cleanliness. `import all` the four modules and the identified
SharedViewPreservation prerequisite, use the nonexporting checked environment,
and reject unloaded tainted bodies. The resulting actual-file MCP audit has
`success:true`, exactly the two roots/one origin above, no errors or warnings.
Scratch syntax corrections (`module` before `import all`; explicit Nat
counters) affected only the audit, not maintained proofs.

**Saved:** yes. **Next:** exact public headline/source-consumer checks, persist
complete audit evidence, final preservation/delta ledger and scratch removal.

### Checkpoint 5 — Complete bounded four-root handoff

**Status at 2026-09-30 11:46 UTC**

All four original roots compile with no errors or actionable warnings.
Cleanup, TransformGiveBack and TransformPair are entirely standard-axiom-only.
DissolveValue has179 clean constants and exactly the two inherited
shared-view closures listed above. No new counterexample/admission was needed;
no whole-project success is claimed. These complete the20 original failing
roots as individually compiling targets, not as an admission-free campaign.
The supervisor owns the next end-to-end validation of further descendants.

**Final isolated complete-file benchmarks and source deltas against HEAD:**

| File | Wall | User | System | Added | Removed |
|---|---:|---:|---:|---:|---:|
| Cleanup/Cleanup.lean | 3.82s | 1.58s | 1.34s | 11 | 10 |
| Cyclic/DissolveValue.lean | 4.73s | 4.50s | 1.35s | 60 | 5 |
| Transform/TransformGiveBack.lean | 3.54s | 2.89s | 1.47s | 20 | 7 |
| Transform/TransformPair.lean | 3.66s | 2.47s | 1.37s | 6 | 0 |

Every complete file is below60s; isolated checks produced no diagnostics.
This report is new. The sole combined four-target build passed in5.89s.

**Public guarantees:** individual `lean_verify` confirms standard-only
`Env.simpleEndRun`, `Value.EndTransform.adt`, and `Env.giveBack_cmlToCmb`.
The exhaustive audit also checks tuple congruence and all ordinary/cyclic
give-back origin/target/linkage/uniqueness guarantees. Individual checking
confirms `Value.dissolveAt_result` has sorryAx, consistently with the exact
origin audit; it is not presented as clean.

**Source consumer impact:** Lean references locate `Value.dissolveAt_result`
at `Transform/TransformDissolveShared.lean:785`, inside private
`PlaceEval.dissolveReplay` (starts710). That replay is used at1025 inside
public `Env.dissolve_sbToSl` (starts986). This is source dependency evidence,
not an assertion that those unowned descendants have been recompiled or that
their stronger statements are false. No external consumer was edited.

**Auxiliary delta ledger:** only the two executable equations of
`Value.dissolveAt` changed. The symbolic equation preserves both ID and complete
Literal; the conditional equation preserves guard/bit/alternative exactly and
recurses only into the actual physical child. Every prior equation is byte
unchanged. `Values.dissolveAt` is unchanged. No structural support predicate
or read-based invariant was extended, so no mirror-characterization obligation
arose in this batch.

**Frozen checks:** all73 whole-file hashes and23 protected declarations match.
Compared every existing non-theorem declaration block in the four files to
HEAD: Cleanup5, DissolveValue8, GiveBack4, Pair0. The only exemption is precisely
the two executable equations above; removing those two lines reproduces the
original dissolveAt block byte-for-byte. In particular:

- AllNoHard, PendingFutureValid/PendingFuturesValid, DirectSimpleEnd and
  SimpleReorgEnd are unchanged.
- DissolveData, DissolveUnique, DissolveOcc, DissolveAbsent, DissolveSide and
  DissolveResult are unchanged.
- EndWriteData, GivenBackTrace and both endpoint-family classifiers are unchanged.
- All12 support/invariant declarations in readonly Preserve.lean and the
  read-based Env.NoHardShrBorrow declaration are additionally byte-unchanged.

The complete source diff contains no changed theorem signature, added premise,
new admission, new import or global resource setting. No source-place
conditional projection, annotation traversal, whole-WF shortcut or namespace
renaming was introduced.

**Persistent evidence:** under the session `files/` directory:
`symbolic-ending-large-build.log`, `symbolic-ending-large-timings.log`,
`symbolic-ending-large-axioms.log`, and `symbolic-ending-large-audit.lean`.
The latter preserves the reproducible exhaustive checker before scratch removal.
It imports all four modules plus SharedViewPreservation for actual private
body availability, audits every owning-module constant, rejects empty module
counts, traverses both body and type separately for each tainted root, rejects
missing dependency entries/unloaded tainted bodies, and requires an actual
direct admission origin. Final MCP audit succeeds; the persisted compiler log
contains all378 constant records and the exact two origin records.

**Final state:** all maintained source changes saved; no open goals or
temporary admissions. `git diff HEAD --check` passes. Only the assigned scratch
is removed. No staging/commits/pushes, skills/reference/aggregator changes,
reviewer dispatch, global build or next-batch work.
