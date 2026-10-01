# Symbolic build twenty-fourth frontier

**Status at 2026-10-01 09:44 UTC**

Ownership confirmed for the four assigned production files, this report, optional
scratch, and dedicated counterexamples. Sole proof writer; no staging, global
build, nested delegation, independent review, commit, or push.

### 1 — Original contracts and initial diagnostics

Read all four complete production files and actual-file MCP diagnostics. The
baseline is precisely 14 missing symbolic/conditional cases in
`WeakRuntimeMetadata`, one obsolete literal default in `ArgumentsFraming`,
19 literal-wrapper errors in `RvalueFraming`, and three missing source direct
reorganization cases in `SourceReorg`.

The actual `callee_directReorg_realization` premises are local call
instantiation/freshness, type-argument well-formedness/liveness/endability/forget,
source arity, lifted full invariant, exact substituted image, opaque payload
freezing, and saved frame transport. It does not have the universal transport
hypothesis used by `BodyEvaluation`. No derived symbol-freedom consequence from
that other theorem will be assumed here.

`replace_literal_invariant` currently uses the tainted arbitrary loan-free
insertion producer. Literal replacement should use actual literal evaluation,
which supplies both symbol agreement fields, without weakening this theorem's
arbitrary wrapper domain. Precise Boolean/u32 BC images force opaque wrappers.

The prior all-Reorg counterexamples have been read. Reuse in the dedicated tests
requires proving every additional call premise and exact lifted/frame images;
the existential public witness alone does not expose enough fixture facts.
Private test fixtures may be opened using test-only `import all`, never from
production.

**Initial deltas:** all four production files +0/−0. **Saved:** report yes.

### Checkpoint 1 — Weak runtime metadata and arguments repaired

**Status at 2026-10-01 09:45 UTC**

Both complete actual files returned MCP `success: true`, no diagnostics.

`WeakHeads.loan_id`, `borrow_id`, and descriptor inversion gain explicit symbolic
and conditional cases. `Write.weak_heads_ancestor` handles the actual conditional
write with `subst hvEq; subst hout; exact ⟨rfl, rfl⟩`: changing the real child cannot
create a root loan or borrow ID. Seven physical child enumerations now include
`.ifThenElse`, where these nonconditional wrappers still have no such child.
No weak well-formedness/metadata/owner premise or conclusion changed.

`arguments_sim_framed`'s zero-stage total-function default is
`.lit ⟨false, .bool false⟩`, faithfully preserving the prior raw Boolean erasure.
It remains unobserved for the empty prefix and does not alter execution choices
at actual operand indices or any held/frame obligation.

**Saved to disk:** yes. **Next:** rvalue scalar inversion and clean insertion.

### Checkpoint 2 — Rvalue framing repaired without weakening its helper

**Status at 2026-10-01 09:45 UTC**

Complete actual `RvalueFraming` returned MCP `success: true`, no diagnostics.
Opened the existing private `wf_consAnon_scalar` (Operand) and
`literal_bool_of_type` / `literal_u32_of_type` (Rvalue) through `import all`.
The former transports symbolic and symbolic-conditional agreement by actual
physical-read provenance; it does not infer global agreement from loan freedom.

Exact replacement in `replace_literal_invariant`:
```lean
simpa [Env.consAnonList] using
  wf_consAnon_scalar (head := Value.lit lv') hwBase (Or.inl ⟨lv', rfl⟩)
```
The original arbitrary `Literal` input/output domain is preserved. The arithmetic
cases now use wrapper-aware precise-image inversion and return
`.lit ⟨false, .bool (!b)⟩` / `.lit ⟨false, .u32 (n + m)⟩`.
Actual evaluation, caller tail, held invariant, and physical opaque freezing are
unchanged. No new admissions. Shared-copy/access/normalization inheritance remains
to be exhaustively origin-audited, not claimed clean.

**Saved:** yes. **Next:** complete-premise source-call counterexample investigation.

### Checkpoint 3 — All three source-call cases independently refuted

**Status at 2026-10-01 09:45 UTC**

The complete dedicated `Tests/SymbolicTwentyFourthCounterexamples.lean` returns
MCP `success: true`, no diagnostics. Both public negative theorems return exactly
`propext`, `Classical.choice`, `Quot.sound` through `lean_verify`.

`source_call_freshSymbolic_refutes_framed_realization` existentially constructs
**every** original call premise and negates the **entire** `ReorgFrameResult`.
Identity substitution, an empty signature/arguments/caller/source contexts, and
the prior concrete opaque environment satisfy the premises. Source arity is
proved directly (the original theorem does not assume source WF here). Real
BC access/write produce FreshSymbolic. The full framed endpoint projects to the
prior all-finite-Reorg impossibility, not merely a failed one-step freshness test.

`source_call_conditional_refutes_framed_realization (b : Bool)` does the same for
both True/False. The genuine shared lifetime `a` is included in the signature
and actual lifetime arguments; caller and source contexts are the prior frozen
singleton `{a}`. Identity substitution is injective/fresh **off that signature**.
`call_lift_sealed` proves the full lifted context equals the exact frozen context.
The actual flag access retains the parameter `b`, and `hstep` uses its matching
True/False constructor. Both endpoint projections are refuted by the prior
unrestricted all-Reorg theorem. Saved caller data is the actual empty outFrames,
with `FrameTransport.refl`; nothing is replaced by a namespace existential.

Opaque-payload freezing is proved from the **actual** full source invariant:
```lean
intro b hb P name w hr
obtain ⟨Α, hw⟩ := (h.core.wellFormedAndLive.bindingsWf b hb).read hr
obtain ⟨τ, hτ, hw, hs, hf, ht, hforget⟩ := hw
exact hf
```
This gives the requested `Γ₀` because each fixture chooses it to be exactly the
proved lifted context, rather than silently transporting freezing.

The sole failed semantic proof attempt was constructor application before
unfolding the shared-borrow view in `hflag`; `rfl` could not expose `τ.toBC`.
MCP goal/multi-attempt confirmed:
```lean
simp only [source, τ, reflectedFlagBorrow, Value.toBC]
exact .base rfl rfl
  (.derefSharedBorrow rfl rfl rfl (Or.inl rfl) (.base rfl rfl rfl)) rfl
```
One initial multi-attempt omitted indentation on the blank insertion line and
reported `unexpected identifier`; this was an insertion-format error, not a
mathematical failure. Correctly indented trials succeeded. Removed the one
unused simp argument `SubstFresh`.

**Saved to disk:** yes. **Next:** precise three production TODO admissions at
unchanged statement, then final targeted validation/audits.

### Checkpoint 4 — Assigned target build and per-file timing pass

**Status at 2026-10-01 09:47 UTC**

One targeted Lake build of exactly the four production modules plus the dedicated
test passes (4.86s wall); no global build was run. Independent per-file elaboration:

| File | Wall | User | System | Exit |
|---|---:|---:|---:|---:|
| WeakRuntimeMetadata | 3.07s | 1.72s | 1.40s | 0 |
| ArgumentsFraming | 3.13s | 0.92s | 1.27s | 0 |
| RvalueFraming | 3.37s | 1.14s | 1.26s | 0 |
| SourceReorg | 3.04s | 0.85s | 1.24s | 0 |
| SymbolicTwentyFourthCounterexamples | 3.57s | 1.44s | 1.25s | 0 |

The only local diagnostic is the intentional `SourceReorg` admission warning.
Exactly three case bodies are admitted, each referencing its independently
standard-only complete-premise full-conclusion negative theorem. No tests are
imported by production.

Preservation checker confirms all **41 original headers byte-identical**
(33/2/3/3 by production file), all 23 protected invariant/support definitions
unchanged, and frozen sources **72/73**. The only mismatch remains the acknowledged
external `doc/Proofs/llbca.typ` hash pair in the dispatch. No rebaseline.

Deltas: WeakRuntimeMetadata +15/−11; ArgumentsFraming +1/−1;
RvalueFraming +14/−20; SourceReorg +17/−0. The dedicated test is new.

Audit setup imports all 432 modules in the exact five-module dependency closure
to load private bodies. Its first run hit only a checker API error:
`Kernel.Environment.contains` does not exist; corrected to
`(env.checked.get.find? headline).isSome`. This failed run is not an axiom verdict.
MCP separately verifies `replace_literal_invariant` is now standard-only.

**Saved:** all source/checker/validation logs yes. **Next:** exhaustive origin
audit and precise downstream source-consumer ledger.

### Checkpoint 5 — Exhaustive compiled audit passes, taint is fully identified

**Status at 2026-10-01 09:48 UTC**

The exact-module audit enumerates **all 132 constants** (private/generated/public),
using `Lean.collectAxioms`, and traverses every tainted root's loaded **BODY+TYPE**
dependencies. All 432 dependency modules are imported with `import all`.
Missing/unloaded/unidentified origins are rejected; none remain. Audit execution
was 29.88s wall / 26.84s user / 1.42s system. No resource-limit changes.

| Exact module | Total | Standard-only | Tainted |
|---|---:|---:|---:|
| WeakRuntimeMetadata | 82 | 82 | 0 |
| ArgumentsFraming | 16 | 15 | 1 |
| RvalueFraming | 3 | 2 | 1 |
| SourceReorg | 7 | 5 | 2 |
| SymbolicTwentyFourthCounterexamples | 24 | 24 | 0 |

The four tainted public roots and their **complete direct-admission origins**:

- `arguments_sim_framed`: existing `Value.sharedCopy` and private
  `placeEval_shared_subtype_aux` (SharedAccess).
- `rvalue_sim_framed`: those two, private `Place.normalize_sharedBorrow_aux`
  (SharedNormalize), and private `SubtypeSteps.sharedSubtype_true`
  (RetargetSharedUnique). The repaired `replace_literal_invariant` itself is
  standard-only; false generic loan-free insertion is **not** an origin.
- `callee_directReorg_realization`: its three newly documented false cases,
  plus existing private `SubtypeSteps.sharedSubtype_true`,
  private `SharedSubtypeVT.subtype_structural` (SharedViewPreservation),
  `Read.outerSharedLoans_alphaAt` (HardStep),
  `Env.RootEndTransform.wellFormed` (PreserveEnv), and private
  `SubtypeSteps.sharedSubtype_of_le_true` (SubtypeStepsPreservation).
- `callee_reorg_realization`: exactly the same six declaration origins through
  its existing direct-step call. The closure theorem also assumes **source WF**;
  the direct-step counterexamples do **not** automatically refute that stronger
  theorem or its consumers.

There are nine distinct admitted declaration origins across the four roots;
all are body admissions (`bodySorry=true`, `typeSorry=false`). Detailed full names,
module origins, and per-root dependency paths are preserved in
`symbolic-twenty-fourth-axioms.json` and `.log`.

Actual public headlines were also separately looked up in the loaded environment,
including both public counterexamples. They are not prototype-only results.

**Saved:** source and exhaustive audit logs yes. **Next:** final narrow source
consumer/preservation ledger, scratch absence confirmation, handoff only.

### Final handoff — Four assigned outcomes verified; no next-root work

**Status at 2026-10-01 09:50 UTC**

All assigned production modules and the explicitly included new test build.
All five final actual-file MCP checks return `success: true`; only the authorized
documented admission warning remains in `SourceReorg`. All individual wall/user/
system timings are below 60 seconds. No scratch file was created or remains.

**Semantic ledger:**

1. Weak runtime metadata retains actual head IDs, physical owner paths, weak WF,
   compatibility, and arbitrary existing ending/subtyping conclusions. Symbolic
   nodes are ownerless; a conditional write changes only its physical actual
   child and leaves its root ownerless. No symbol-agreement invariant is inferred
   from weak WF.
2. Arguments retain their actual held execution chain and every stage's complete
   caller frame/frozen-payload obligations. Only the irrelevant zero-prefix
   default's literal representation changed.
3. Rvalue results remain exact, opaque for arithmetic, with actual raw Boolean/
   u32 payload computations. Literal replacement preserves **both** agreement
   fields using the already-proved scalar insertion specialization. Its arbitrary
   transparent/opaque literal domain is unchanged. Existing broader shared-copy/
   shared-access/normalization dependencies remain honestly tainted.
4. Source direct reorganization keeps its complete original statement. Three
   independent case admissions are justified by standard-only full-premise
   witnesses negating the entire framed existential. No premise was dropped or
   strengthened; no invariant/rule changed; no contradiction was imported into
   production. Stronger source-WF closure/call consumers are not declared false.

**Precise immediate source consumers** (read-only, not independently built):

- `WeakCleanup.lean:117`, `DirectReorgEnd.weak_preservation`, calls the generic
  metadata lemma at 126/143/157/171/191 and concrete end cases at
  232–237/244–245/248.
- `WeakRuntimeSequence.lean:9`, `Env.WeakWellFormed.virtual_giveBack`, calls
  generic metadata at 32.
- `ExecutionStep.lean:20`, `call_realization_step`, calls arguments at 58.
- `AssignFraming.lean:37`, `assign_sim_framed`, calls rvalue framing at 60.
- `SourceReorg.lean:163`, `callee_reorg_realization`, calls the direct theorem
  at 213 while threading its stronger source-WF hypothesis.
- `SourceTransport.lean:55`, `callee_sourceTransport`, calls the closure theorem
  at 171, again with actual source-WF/call obligations.

**External index observation:** at 09:49 the four production changes were already
staged by an external actor; this worker ran no staging/index-changing command.
Their current bytes still match the validated/audited work. The new dedicated
test and this report remained untracked at that observation. Nothing was reverted
or reset. Parent must retain/include the dedicated test, not merely its production
TODO references. Preservation checks were changed to compare `HEAD` so external
staging cannot hide the actual production diff.

**Final per-file task deltas:** WeakRuntimeMetadata +15/−11;
ArgumentsFraming +1/−1; RvalueFraming +14/−20; SourceReorg +17/−0;
new SymbolicTwentyFourthCounterexamples +212/−0. Report is new.

**Persistent evidence**, under the parent session `files/` directory:

- `symbolic-twenty-fourth-validate.py`, target-build/per-file `.log` files,
  and `symbolic-twenty-fourth-timings.json`;
- `symbolic-twenty-fourth-audit-run.py`, generated `-audit.lean`, exact
  `-audit-imports.json`, complete `-axioms.log` and parsed `-axioms.json`;
- `symbolic-twenty-fourth-check.py`, `-checker.log`, and complete byte-identical
  original `-header-ledger.json`;
- `symbolic-twenty-fourth-mcp-verification.json` and
  `symbolic-twenty-fourth-source-consumers.json`.

**Stop:** no global build/staging/broad-sorry campaign/review/commit/push was
performed. Parent owns the next actual full build and campaign sequencing.
