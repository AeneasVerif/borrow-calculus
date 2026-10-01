# Tenth-checkpoint frontier repair

**Status at 2026-09-30 16:34 UTC**

Sole worker cea717ae-8c5d-4355-a75c-5f3120caf527. Ownership is exactly HardStep,
ViewUpdate, this report and optional SymbolicBuildTenthScratch. All rules,
invariants and existing theorem interfaces are frozen. No global build,
staging, nested agents or intermediate review.

### Checkpoint 0 — Full contracts and actual baselines inspected

All3243 original source lines read. Actual-file MCP reproduces15 HardStep and
13 ViewUpdate diagnostics, plus the reported unused literal simp argument.
No missing/stale imports. Starting source/index snapshots are in session
files/symbolic-tenth-source-start.json and symbolic-tenth-index-start.txt.

Most failures are fixed-head constructor inversions, but two semantic issues
require independent full-premise evidence rather than more grind:

- OuterSharedLoans has no conditional traversal rule. Read.outerSharedLoans_alphaAt
  permits a nonempty incoming index, so restarting at a conditional child
  with empty index is not automatically valid.
- normalize_adt_aux / normalize_cons_aux accept logical conditional elimination
  and demand an unchanged-source physical ADT endpoint. PlaceEval has no
  conditional traversal rule. The actual failed grind goal exposes this
  distinction; it is not itself a counterexample.

Plan: construct complete standard-only counterexamples to the exact helper
contracts if these gaps are real, before any documented local admission.
Preserve all sound branches and do not infer stronger access/ending consumers'
falsehood from inherited helper taint. No tactic-resource changes planned.
Initial per-file delta0/0. **Saved:** yes.

### Checkpoint 1 — Exact outer-loan-walk counterexample proved

Read.outerSharedLoans_conditional_counterexample is formally proved with only
propext/Classical.choice/Quot.sound (actual-file MCP axiom check). For arbitrary
D/Delta/Gamma/s/full Literal, its source is a conditional wrapping
`fakeMutLoan none (lit lv)`, its physical read enters that child, and its
incoming index is `{none}`. It proves the original Read, EnvRead and local-WF
premises, then refutes ALL THREE original alternatives.

The source has no owned loans: any real OuterSharedLoans walk started from an
actual environment read preserves its initial index. Its conditional root can
only produce the unchanged root path. Thus neither the direct path nor an
empty-index restart reaches the required endpoint/index. The child is not
Frozen because the fake-loan lifetime is none.

Retained the original theorem interface with a precise TODO+sorry only where
the conditional child's direct walk has a nonempty incoming index.
The empty-index conditional case is proved by a real restart at the child;
already-restarted and Frozen induction outcomes are also proved. No rule or
invariant changed. Stronger Env/ending consumers inherit this one new direct
obligation; their falsehood is NOT inferred from it.
**Saved:** yes. **New direct admitted original obligations:1.**

### Checkpoint 2 — Full normalization counterexample proved for both contracts

Private normalization_conditional_counterexample is checked standard-only by
actual-file MCP (propext/Classical.choice/Quot.sound). It constructs an explicit
well-formed one-constructor declaration and a loan-free one-binding environment
containing a conditional of that nullary constructor.

The certificate establishes EVERY original normalization premise: full
Env.WellFormedAndLive including both symbol agreements, counted acyclicity,
V=empty and m=0 with the actual loan-set cardinality bound, type-declaration
lookup, immutable capability, physical input EnvRead, actual root PlaceEval,
both ADT and constructor SharedSubtypeVT views, all lifetime validity and
ZeroReach. It then refutes existence of ANY physical ADT endpoint from that
unchanged conditional source. No old constructor/access admission is used.

Kept both normalize_adt_aux and normalize_cons_aux interfaces unchanged with
precise TODO+sorry only in their conditional-elimination cases. All other
cases remain constructive; conditional-producing/symbolic target forms are
excluded by exact target equalities. This is a semantic counterexample, not a
grind-limit failure, and no automation/resource setting was increased.
Stronger access/construction consumers are not labeled false from this taint.
**Saved:** yes. **New direct admitted original obligations total:3**
(one outer-loan-walk claim and these two distinct normalization claims).

### Checkpoint 3 — Both files elaborate with evidence-backed dispositions

HardStep and ViewUpdate now have whole-file MCP success:true with no errors
or actionable linter warnings. The only warnings are the three newly
documented admissions backed by the two standard-only certificates above.

The exact-BC-access update construction handles symbolic/conditional runtime
heads by inverting actual BC.Access, whose target is fixed to an ADT; it does
not use logical subtyping elimination. Literal handling uses the invariant
outer BC literal constructor, retaining transparency/singletons without
assuming a raw Literal wrapper is an enum. New ToBC arms are rejected solely
by their exact nonconditional ADT target equality. All physical/shared result
contracts and existing support definitions are unchanged.

The sound empty-index conditional outer-walk branch restarts at the actual
child and uses `rw [← path_append_cons]` to align the physical path. Existing
restarted/Frozen outcomes are retained even with nonempty indices.
**Saved:** yes. **Next:** final two-target build, timing and loaded exhaustive
audit with separate new/inherited origins, then preservation/consumer handoff.

### Checkpoint 4 — Build, timing and complete loaded-origin audit passed

Single final two-target build passed:8.47s wall/10.28s user/2.95s system,
including exactly the three documented owned admission warnings. Lake's930
jobs include replayed dependencies, not a global proof build.

| File | Standard-only / total constants | Full-file wall/user/sys seconds | LoC + / - |
| --- | ---: | ---: | ---: |
| HardStep | 36/47 | 4.25/2.29/1.51 | 99/0 |
| ViewUpdate | 170/181 | 6.69/6.89/1.54 | 234/3 |
| Total | 206/228 | all below7s wall | 333/3 |

No resource/error limits were changed. The original ViewUpdate maxRecDepth
setting remains as found; no grind bound was raised.

Exhaustive exact owning-module/private/generated audit now exits0. Its two
rejected unloaded tainted bodies, SimpleReorgEnd.checked and
BC.SharedSubtype.mutLoan_adt_inv, were resolved by importing all of their
actual CheckedTrace/CyclicObservation modules. Every tainted root has a
complete loaded body+type origin set; no missing/unidentified origin remains.

The three NEW direct origins are precisely:
Read.outerSharedLoans_alphaAt, PlaceEval.normalize_adt_aux and
PlaceEval.normalize_cons_aux. Both counterexample certificates remain
standard-only, including all their premise-construction helpers.

Of22 tainted owning-module constants,19 depend on a new origin (including the
three direct origins themselves);3 have inherited-only taint. Two roots have
new-only taint;17 mix new and inherited origins. Eight distinct old origins
remain: CyclicRepr.refl._mutual, RootEndTransform.wellFormed, sharedAdtHead_back,
private RetargetSharedUnique.SubtypeSteps.sharedSubtype_true,
ConstructorInitial.shared_constructorFields,
SubtypeStepsPreservation.SubtypeSteps.sharedSubtype_of_le_true,
SharedAccess.placeEval_shared_subtype_aux and
SharedViewPreservation.SharedSubtypeVT.subtype_structural.

Exact-BC-access updateViewPlace_of_access is independently clean, as is
updateViewPlace_construction; they do not acquire either normalization
admission. The physical refinement/preservation consumers retain their old
retargeting taint, not a new normalization dependency. Full per-root
classification is persisted with the audit evidence.
**Saved:** yes. **Remaining:** frozen interfaces/fixtures ledger, exact
consumer impact, final report and scratch cleanup.

### Checkpoint 5 — Frozen preservation and exact new-consumer impact

All57 original theorem interfaces match task-start and HEAD byte-for-byte.
All13 original owned support definitions are unchanged, including every hard
ending result contract, UpdateViewOutcome/PlaceOutcome, BlockedAdtAccess and
PhysicalViewUpdatePlaceResult. The only new definitions are five private,
fixed counterexample data values; fourteen new proof lemmas build/check the
certificates. No rule, invariant, observer semantics or existing support
predicate was changed. All pre-existing resource-option lines match exactly.
Also verified24 unchanged external original support blocks and all23
separately protected declarations.

Whole-file preservation remains **72/73**, every frozen Lean file matching.
Only the already acknowledged staged doc/Proofs/llbca.typ differs:

- expected a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c
- observed dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd

The complete index is unchanged since THIS task started, preserving the
owner's previously staged27 entries. No staging/reset/rebaseline was performed.
The two current source changes remain unstaged.

MCP-disambiguated direct consumers (paths relative to LLBCA/Proofs/Sim):

| New origin or its immediate wrapper | Direct call sites |
| --- | --- |
| Read.outerSharedLoans_alphaAt | HardStep:520 Env.outerSharedLoans_alphaAt |
| Env.outerSharedLoans_alphaAt | HardStep:747 end_virtualMutLoan_dead_checked; :1162 end_mutBorrow_dead_checked_from_restored; Reorg/EndLifetimes/Cyclic/DissolveStep:343 dissolve_checked; Cyclic/ReservedReturn:207 cyclicResBorrow_return_step |
| PlaceEval.normalize_adt_aux | ViewUpdate:655 private Place.normalize_adt_aux; :680 shared_borrow_constructor_link; Call/Framing/Refinement/RefineFraming:195 refinePlace_frameTransport; Refinement/RefinePlace:59 refinePlace_sim; Call/Framing/Statements/MatchFraming:122 refinePlace_caller_image |
| PlaceEval.normalize_cons_aux | ViewUpdate:949 matchPlace_cons |

The owned environment wrapper and named-place normalizer propagate the new
origins to the further owned roots enumerated in audit-summary.json. Broader
source occurrences, public headline callers and documentation mentions are
persisted separately. These are dependencies, not additional refutations or
an end-to-end validation of stronger consumers.

### Final bounded disposition

Both targets compile, but three original helper claims are genuinely false
under the frozen definitions. They remain at their original interfaces with
precise, evidence-backed local admissions; no claim of complete proof closure.
**206/228 owning-module constants are standard-only.** The other22 comprise
19 new-origin-affected constants (3 direct,16 indirect) and3 inherited-only
constants. Both full-hypothesis counterexamples are standard-only.

The sound conditional outer-walk cases (empty-index restart, pre-existing
restart, Frozen outcome) remain constructive. Exact BC access/write
construction and its physical/shared outcome remain independently clean.
The task adds3 documented direct original-claim obligations, not a
whole-repository admission count.

Persistent session files/ evidence uses prefix `symbolic-tenth-`:

- `source-start.json`, `index-start.txt`: exact initial source/index snapshots.
- `build.log`, `timing.log`: single final two-target build and full-file
  wall/user/system checks, all below7s wall.
- `audit.lean`, `axioms.log`, `audit-summary.json`: loaded exhaustive
  private/generated audit and per-root new/inherited origin classifications.
- `preservation.py`, `preservation.log`, `preservation.json`: original
  interfaces/support/resources/frozen checks, exact admission sites and hashes.
- `direct-new-consumers.json`: exact MCP-disambiguated direct dependency map.
- `source-consumers.json`: broader source occurrences for affected public roots.

Assigned scratch removed after preserving its checker. No global build,
next-batch proof work, nested agent, interim reviewer, staging/commit/push,
skills, aggregator, definition-layer or previous-report edits. The parent
owns subsequent validation and the single campaign-end review.
Source delta **+333/-3** (table above); new report:+213/-0.
