# Exact-identity reorganization investigation

**Handoff at 2026-10-01 01:16 UTC:** exact identity realization is proved
for a runtime-fresh ID, and two genuine hidden-collision preparations are
proved with full source/prepared/final invariants. A separate fully
invariant opaque-payload example blocks **all finite subtype-only**
freshening sequences. The original arbitrary-Reorg FreshSymbolic case
remains unproved, not refuted. No new admissions.

**Status at 2026-10-01 01:00 UTC**

Sole writer `cea717ae-8c5d-4355-a75c-5f3120caf527`. Writable production
scope is Step and necessary reusable support in NamespaceFreshSymbolic.
The ordinary-refinement proof and its independent counterexamples are
read-only. No global build, staging, nested agent, reviewer, rule/invariant
change or broad admission cleanup.

### Checkpoint 1 — Exact endpoint and preparation boundary

Saved both owned source/hash baselines to session
`symbolic-identity-reorg-start.json` and index to
`symbolic-identity-reorg-index-start.txt`.

The protected Step case requires actual `Reorg`, full final
`Env.SimInvariant`, and `Ω'.toBC = target`. The existing clean theorem gives
an existential injective *result* correspondence map; specializing only its
source map to identity does not remove that existential. That invalid bridge
will not be attempted.

The existing private mutable-place/write infrastructure has been inspected:
it already constructs the full result invariant for any chosen internal
symbol fresh in the full runtime support. The first intermediate will expose
that exact operational fact with identity conversion, without weakening the
original case. The substantive preparation investigation then concerns
removing hidden conflicts by actual subtyping, not renaming runtime symbols.

`EnvSubtypeAux` traverses all runtime bindings and frames. The real subtype
reorganization only requires result all-valid lifetimes; an outer frozen
frame is not syntactically immutable. Thus a hidden symbolic leaf collision
alone cannot refute a multi-step result. Conditional elimination, however,
requires an ordinary subtype of the actual payload and an ordinary BC
subtype of the alternative to the chosen payload's canonical result.
Neither compatibility alone nor a generic rename supplies those premises.

### Checkpoint 2 — Exact runtime-fresh theorem and two actual preparations

`freshSymbolic_sim_of_runtime_fresh` is added to NamespaceFreshSymbolic.
It reuses the reviewed mutable-place reflection, full invariant write
preservation and exact environment-write conversion. It uses correspondence
`id` on **both** ends, and its actual freshSymbolic operation uses the
original requested ID. Its additional full-runtime freshness premise is
explicit: it is an intermediate, not a solution of the original Step case.
Full actual-file MCP diagnostics are empty.

The dedicated Tests module proves
`hidden_collision_exact_identity_preparation conditional`, for both ordinary
hidden symbolic and hidden conditional collisions. Each source has the full
simulation invariant and a visible false literal, with symbol 0 occurring
only in a saved outer anonymous binding. The hidden symbolic carries true;
the hidden conditional selects true and has a base-bool alternative.

Actual whole-environment subtyping clears the outer collision while leaving
the visible BC environment exactly unchanged. The symbolic case performs
symbolic elimination then literal widening. The conditional case uses
ordinary literal widening on the real payload and an actual BC reflexive
subtype of its alternative to the common base bool; it does not erase the
guard from compatibility alone. The resulting environment's full invariant
is independently proved, and the runtime-fresh theorem produces the requested
symbol 0 with raw false under exact identity conversion.

The theorem includes source/runtime nonfreshness, source visible freshness,
the actual preparation Reorg, full prepared invariant, exact preserved view,
full-runtime freshness after preparation, actual BC access/write, and the
entire final Reorg/invariant/exact-image witness. It has positive MCP
diagnostics and a standard-only `lean_verify` closure. These are positive
operational regressions, **not counterexamples** despite the designated
Tests filename.

Next: investigate the obstruction to extending this preparation through
opaque variable payloads. The existing clean `Call.subtype_varPayloads`
preserves these payloads literally, unlike plain outer symbolic leaves.
No all-Reorg irreversibility or original-case falsity is assumed.

### Checkpoint 3 — Subtype-only preparation has a full-source obstruction

The dedicated Tests module now proves
`opaque_payload_blocks_subtype_only_preparation`, with standard-only MCP
verification and positive full-file diagnostics. The concrete source is:

```text
x      = lit(false)
opaque = var X (symbolic 0 true)
```

The type-variable concretization is base bool, with no constraints. Its full
type-variable WF, both value WFs, all lifetime validity, opaque payload
frozenness, full environment symbol agreements, anonymous-droppability,
outer-frame condition, closed cycles and borrow-graph acyclicity are proved.
The BC view is `x : false, opaque : X`; symbol 0 is visibly fresh and the
actual BC mutable literal access exists.

For **every** actual EnvSubtype result, symbol 0 remains in runtime support.
The proof lifts the reviewed exact `Call.subtype_varPayloads` equality
through every environment binding/frame, locates the preserved symbolic
value under a real variable read, and transports its symbol into full
environment support. It uses no conditional or shared-view extraction
admission. This rules out a whole-environment subtype-only preparation
strategy, even on a fully invariant source with a hidden ordinary symbolic
payload. It is not a refutation of arbitrary Reorg.

The two prior successful preparations show that plain outer hidden leaves
and a conditional with a real common ordinary upper type can be removed.
The new obstruction shows why those proofs cannot simply be generalized by
recursing through every runtime wrapper: operational subtyping deliberately
does not change opaque variable payloads.

Step now proves its runtime-fresh branch with the exact identity theorem.
In the remaining collision branch it explicitly reduces the original result
to the sufficient operational preparation obligation:

```lean
∃ Ω_p, Reorg D Δ Γ Ω Γ Ω_p ∧
  Env.SimInvariant D Δ Γ [] Ω_p ∧
  Ω_p.toBC = Ω.toBC ∧ s ∉ Ω_p.symbols
```

The source assumptions remain exactly the original invariant, visible
freshness and BC access/write. No additional source premise is added.
The next missing result concerns **all permitted preparatory Reorg steps**
on opaque-payload conflicts: either they can clear the conflict while
preserving the visible view/full final invariant, or a proper all-steps
preservation theorem and exact-endpoint exclusion is needed. The proved
EnvSubtype obstruction alone establishes neither. No general freshness
preparation or original-case counterexample is claimed.

### Checkpoint 4 — Finite subtype-only obstruction, not arbitrary-Reorg refutation

The opaque-payload theorem is strengthened from one EnvSubtype to every
finite `Relation.ReflTransGen (EnvSubtype ...)` preparation. Its existential
source package now also includes the genuine BC EnvWrite to the requested
symbolic-false target, alongside full source invariant, visible freshness
and literal access. Exact opaque-payload-list equality composes across the
finite sequence. Full test MCP diagnostics and independent `lean_verify`
remain standard-only.

This is a rigorous obstruction to the attempted subtype-only strategy, not
an admission license for Step. Reorg additionally permits fresh symbol and
conditional introduction, lifetime-context changes, and complete
lifetime-ending phases. Those constructors have not been covered by a
payload-persistence theorem here. Nor has every exact-image invariant
endpoint been excluded.

A concrete next negative-proof target is now identifiable: for the
displayed `opaqueEnv`, prove that **every finite permitted Reorg**, including
its internal ending phase, retains an actual symbolic-true occurrence from
the lifetime-free payload under `var X`. Then separately prove that a full
final invariant with the requested exact BC symbolic-false binding forces
an actual symbolic-false occurrence of the same ID. Only both results,
combined with global symbolic agreement, would refute the whole existential.
These are proposed remaining obligations, **not proved facts**. The positive
alternative is a legal non-subtype-only preparation that changes or removes
that opaque conflict while retaining the visible var and final invariant.

The hidden conditional investigation is similarly scoped: the concrete
scalar example has a verified common ordinary result, but no global
conditional erasure is asserted. Fixed variable payloads, actual shared
views, metadata typing and both global agreements must survive any
generalization; compatibility by itself does not establish this.

### Checkpoint 5 — Exact checks, owning-module audit and preservation

**Status at 2026-10-01 01:16 UTC**

The explicit NamespaceFreshSymbolic and dedicated Tests targets build.
Complete actual-file diagnostics are empty for both. Step's definitive
check has exactly the expected three residual error items: the hidden-ID
preparation existential, and the untouched true/false conditional exact
simulation cases. No Step axiom inventory is claimed from failed elaboration.

| Artifact | Delta from this task's start | Wall s | User s | System s | Standard-only / owned |
| --- | ---: | ---: | ---: | ---: | ---: |
| NamespaceFreshSymbolic | +36/-0 | 3.671 | 2.961 | 1.257 | 50/50 |
| Step | +17/-4 | 3.069 | 0.817 | 1.338 | uncompiled, excluded |
| Dedicated Tests | +493/-0 | 3.729 | 2.428 | 1.316 | 132/132 |
| Loaded audit | session artifact | 9.004 | 6.810 | 1.231 | 182/182 |

The audit enumerates exact owning modules, including private/generated
constants, in a nonexporting checked environment and checks every complete
axiom closure. All are standard-only; missing checked entries, zero
ownership and any nonstandard axiom are rejected. No tainted roots remain
to trace in these two modules.

MCP `lean_verify` confirms the new runtime-fresh identity theorem, the
existing general namespace mutable-place theorem, the existing
non-surjective hidden-collision namespace regression, and both new test
theorems. The scanner's `opaque` warnings on the limited-obstruction test
are matches in names, comments and the binding string `"opaque"`, not opaque
proof declarations. The actual Lean test diagnostics have no warnings.

All **36 original theorem interfaces** in the two owned production modules
are byte-identical. Removing the single newly added identity theorem makes
NamespaceFreshSymbolic byte-identical to its task-start source: every old
proof body, head lemma, private fixture, public guarantee and regression is
preserved. In Step, only the namespace-support import and FreshSymbolic
case changed; every other case, including both AddIfThenElse TODOs, is
byte-identical. No existing formal definition or invariant changed.

All 23 protected declarations, previous external invariant/support blocks,
and frozen Lean source hashes match. Frozen total remains the acknowledged
**72/73**, with only the existing external staged reference mismatch.
OrdinaryConstructorRefinement and its independent refutation module retain
their exact saved hashes. The index is unchanged. No global build,
stage/commit/push, reviewer/nested agent, skill/aggregator edit or broad
admission campaign occurred.

Persistent session `files/` evidence prefix: `symbolic-identity-reorg`.

- `-start.json`, `-index-{start,final}.txt`: production/index baselines.
- `-build.log`: successful explicit support/test target build.
- `-{NamespaceFreshSymbolic,Step,tests}.log`: complete targeted diagnostics
  and timings, including the exact remaining Step goals.
- `-audit.lean`, `-axioms.log`: exact private/generated ownership inventory.
- `-checker.log`, `-validation.json`, `check_identity_reorg.py`: byte-level
  original guarantee preservation, both test classifications, source hashes,
  all axioms/timings, import-DAG separation and frozen/index assertions.
- `-source-consumers.json`: clean support and still-unproved Step source uses.

All new operational fixtures and the restricted negative result live in the
dedicated Tests module; no production-to-test dependency or import cycle
was introduced. Tests do not import unresolved Step.
The assigned scratch is archived and removed. The focused task stops at
this narrower operational boundary: **general exact FreshSymbolic remains
unproved; no all-Reorg counterexample or admission is asserted**.
