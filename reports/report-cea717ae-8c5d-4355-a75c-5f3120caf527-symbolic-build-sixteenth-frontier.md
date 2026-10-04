# Sixteenth-checkpoint frontier repair

**Status at 2026-09-30 19:45 UTC**

Sole worker cea717ae-8c5d-4355-a75c-5f3120caf527. Ownership is exactly the nine
assigned sources, this report and optional SymbolicBuildSixteenthScratch.
Rules, invariant/support contracts and original theorem interfaces remain
protected. No staging, global proof loop, nested writer/reviewer or broad
sorry campaign. Later auxiliary-versus-rule classification belongs to the
parent after the full-build/staging checkpoint; earlier false helpers are
not presumed to require language-rule changes.

### Checkpoint 0 — Baseline saved; first five complete contracts inspected

All nine source/index snapshots are persisted as
symbolic-sixteenth-source-start.json and symbolic-sixteenth-index-start.txt.
Supervisor log: symbolic-full-build-checkpoint-sixteen.log. Initial deltas0/0.
Overwritable, BodyValidity, PlaceNoVar, WeakSubtypeReserve and
InitialBorrowObservation have been read completely with actual-file MCP.

Overwrite erasure follows the actual payload; BC validity/type-variable
support checks both alternatives. Reserved source saturation uses the
actual child's runtime loan set, not alternative metadata.

InitialBorrowObservation has a genuinely nontrivial logical conditional
elimination case. Its original live mutable-borrow observation can be inverted
at the fixed conditional source: the only compatible case supplies actual
payload and BC-alternative observations; dead-right is excluded by the
original live target. Recurse on the actual payload, transport the BC
alternative using the existing same-source reserved-view theorem, and rebuild
logical conditional elimination. No physical head or source-place path is
inferred. The activated-borrow theorem instead has a fixed nonconditional
source and can exclude the new source constructors. **Saved:** yes.

### Checkpoint 1 — First five roots converge, including logical branch replay

All five inspected files now have complete actual-file MCP success:true with
empty diagnostics. No new admission or original-interface/support change.

InitialBorrowObservation's conditional case obtains:

```lean
holdParts :
  SharedSubtypeVT D Δ Γ child (.mutBorrow (some γ) oldPromise oldCurrent) ∧
  BC.SharedSubtype D Δ.toBC Γ other (.mutBorrow (some γ) oldPromise oldCurrent)
```

Direct case analysis of the original conditional-source `hold` supplies the
pair. The only matching dead-right rule is impossible by
`hd.not_live hlold.1`. The result is rebuilt by:

```lean
exact .ifThenElseElim rfl
  (SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hw.1 hv.1
    holdParts.1 hlold hlnew hs)
  (ho.resBorrow_to_mutBorrow hw.2.1 hlnew.2.1 holdParts.2 hlold.1)
```

Both observations remain logical observations of the unchanged conditional
value; no physical constructor/path/flag is fabricated. The two obsolete
literal simp arguments were removed by exact constructor exclusions.

WeakSubtypeReserve reconstructs symbolic/conditional subtype cases at
`Λ ∪ source.loanSet`; explicit Value.loanSet/Value.loans equations identify
the conditional's source set with its actual child's, while retaining the
BC alternative premise unchanged. The original ambient set and all old
reserved cases remain. **Saved:** yes. Four larger roots remain to inspect.

### Checkpoint 2 — Eight roots converge; operand layout contracts inspected

SourceConstructorInversion, TransformReservedCyclicActivate and PreserveDissolve
now have complete actual-file MCP success:true and empty diagnostics. The two
fixed-constructor files use exact equality exclusions only. Dissolution
reuses PreserveGiveBack's existing private physical-observation API. Its first
write introduces no observation; its second writes the actual returned
sequence payload under an optional fake loan. SubtypeSteps.returnObservations
and the original cyclic-borrow payload Read recover all symbolic raw values
and conditional guard/bit headers, supplying BOTH frozen global agreements.
No Env.SharedTransform or generic admitted RootEndTransform shortcut was added.
Lean requires separate `public import` and `import all` directives; the invalid
combined form was rejected and corrected.

OperandPreservation's entire1619-line source has been read before editing.
Its explicit operandLayout is an executable layout expression: restore the
raw literal base layout and recurse on actual conditional payload only.
The private bcAdtArity layout observer can faithfully expose the first
conditional branch, with Compat's two branch premises proving the choice
layout-consistent. This is a non-predicate auxiliary observation completion,
not a new allowed source-place path or an invariant field.
All LayoutFacts/LayoutTree/EnvLayout/Context and Copied contracts remain frozen.
The actual copy theorem will be checked against these contracts rather than
assuming weak WF or using the known false Copied classifier to close cases.
**Saved:** yes. No new admission in this batch yet.

### Checkpoint 3 — Operand prefix repaired; conditional copy contract refuted

All OperandPreservation prefix repairs now elaborate: raw literal/layout
completion, compatibility-preserving conditional arity observation, actual
conditional read/write layout transport, both layout facts' fixed-head
exclusions, transparent EvalOp.literalValue and all physical path cases.
The only remaining case was copy_preserves's conditional branch.

The new copy_preserves_conditional_counterexample proves **every original
premise and the negation of the full original conclusion**, independently of
the already-admitted Copied classifier. Its declaration context is actually
empty and proved well formed. For any lifetime context, the type context
maps type variables to bool layouts and admits the required Copy capability.
The essential source/target are:

```text
source = if 0 then bot(some(lit opaque false), var "a") else var "a"
target = if 0 then lit opaque false                   else var "a"
```

This notation displays actual payload and BC alternative, not a new program
branch operation. The actual Copy uses botSkip/lit on the payload and BC.var
on the alternative. Every physical source node has the original LayoutFacts;
post-substitution both layouts are bool. The target's canonical BC branches
are instead literal-bool and raw var "a", whose shapes are incompatible.
Thus target LayoutTree.bcWf fails. The proof does not claim type-variable
substitution is injective or commute through layout exceptions.

Actual-file MCP verifies only propext/Classical.choice/Quot.sound before the
precise TODO-backed conditional admission was added. Local let aliases need
explicit unfolding for constructor contradictions; `LayoutTree.root` needs
explicit application to the polymorphic first conjunction component.
These elaboration issues were fixed, not treated as mathematical evidence.

No LayoutFacts/LayoutTree/Context field, original hypothesis/conclusion,
rule or Copied definition changed. A later repair may specialize actual
operations or revisit auxiliary/context design under owner authority; no
language-rule change is presumed necessary. **Saved:** yes.

### Checkpoint 4 — Actual copy runtime provenance proved independently

Context.copy no longer uses the already-false OperandSafety.copied_of_copy
classifier. The new private copy_runtime_guards is proved directly by actual
Copy induction: the result satisfies the unchanged OperandSafety.Mutable
predicate, and every physical Read of it has both owner IDs equal to none.
The generic owners_none_of_children lemma is justified by Read.cons_iff;
conditional cases descend only into the actual payload, not metadata.
MCP verifies copy_runtime_guards is standard-only.

These facts reconstruct the original runtime and mutable Context fields:
owned loans/cyclic borrows must be in the tail; new shared-borrow reads come
from the genuine copied_borrow_origin theorem and original source EnvRead.
No Copied, Mutable, Facts, Context or LayoutFacts definition was changed.
The full Context.copy still depends on the precisely admitted layout-tree
copy contract and is **not** claimed clean.

All nine actual files now elaborate: eight have empty diagnostics and
OperandPreservation has only the documented copy_preserves warning.
The auxiliary operandLayout completion is certified by layout_of_related;
bcAdtArity's conditional completion is certified by bcAdtArity_compat.
All old non-literal equations remain intact, and literal semantics use raw
data rather than canonical singleton/base equality. **Saved:** yes.
Next: single nine-target build, complete-file timings, exhaustive loaded
axiom-origin audit and contract/index/consumer evidence.

### Checkpoint 5 — Final target build/timings pass; origin loading underway

The single final nine-target build passed:9.77s wall/16.76s user/9.20s system.
An unused speculative private-copy import was removed afterward; actual MCP
rechecked OperandPreservation, and its stale olean/ilean alone was refreshed
during definitive timing so the audit imports the current body. No second
nine-target or whole-project build was run.

| File | Wall | User | System | LoC +/− |
| --- | ---: | ---: | ---: | ---: |
| Overwritable | 3.25s | 0.79s | 1.32s | +6/-0 |
| BodyValidity | 3.04s | 0.84s | 1.27s | +13/-0 |
| PlaceNoVar | 3.07s | 0.82s | 1.31s | +1/-0 |
| PreserveDissolve | 3.35s | 1.45s | 1.31s | +45/-2 |
| SourceConstructorInversion | 3.11s | 1.49s | 1.26s | +10/-0 |
| TransformReservedCyclicActivate | 3.16s | 1.33s | 1.30s | +8/-6 |
| WeakSubtypeReserve | 4.03s | 1.83s | 1.28s | +23/-1 |
| InitialBorrowObservation | 4.06s | 1.90s | 1.26s | +31/-2 |
| OperandPreservation | 6.31s | 6.22s | 1.48s | +255/-12 |

All complete files are below60s; only the precise copy_preserves admission
warns. Initial owning-module enumeration is415/422 standard-only, but the
direct-origin audit is not yet complete: it correctly rejects an unloaded
Env.dissolve_sbToSl body in TransformDissolveShared. Load actual defining
bodies and reject missing/unloaded/unidentified taint before handoff.
Build/timing/initial-audit logs are persisted. **Saved:** yes.

### Checkpoint 6 — Loaded audit complete; old Copied taint removed

All422 exact-owning-module constants, including private/generated companions,
pass the loaded body/type origin audit: **415 standard-only**, seven tainted.
There is **one new direct** root (copy_preserves), **two new indirect**
consumers (Context.copy and evalOp_preserves), and **four inherited-only**
constants. Context.copy and evalOp_preserves now depend only on the new exact
layout-copy blocker, not on OperandSafety.copied_of_copy.

The complete counterexample and independent copy_runtime_guards/
owners_none_of_children proofs are standard-only. The executable layout
observer certificates layout_of_related and bcAdtArity_compat are also clean.
Overwritable2/2, BodyValidity9/9, PlaceNoVar5/5,
SourceConstructorInversion20/20, TransformReservedCyclicActivate31/31 and
WeakSubtypeReserve10/10 are entirely standard-only.

PreserveDissolve63/64 retains only subtype_structural/sharedSubtype_true in
its main headline. InitialBorrowObservation's three constants retain only
preserves_accessFields/sharedAdtHead_back; no new origin was introduced by
the actual logical conditional branch replay. All stronger consumer
interfaces remain unchanged, and no falsity is inferred from inherited taint.

The initial/load1 audit attempts rejected unloaded dissolution bodies; after
loading their actual modules, every tainted root has identified direct
origins. Successful checker/log and rejected attempts are retained.
Known repaired-campaign direct obligations increase28→29, not a whole-repo
count. **Saved:** yes. Remaining: preservation/consumer checks and cleanup.

### Checkpoint 7 — Preserved contracts, exact consumers and final handoff

All128 original theorem headers are byte-identical to task-start and HEAD:
Overwritable2, BodyValidity7, PlaceNoVar5, PreserveDissolve7,
SourceConstructorInversion12, TransformReservedCyclicActivate24,
WeakSubtypeReserve5, InitialBorrowObservation2 and OperandPreservation64.
The three added theorems are the full counterexample and two independent
physical-copy runtime guard proofs.

**Auxiliary meaning ledger.** Nine of11 original owned support definitions
are unchanged. Two executable, non-predicate layout observations were
faithfully repaired:

- operandLayout uses the raw Literal.lit projection, maps symbolic literals
  to that same base layout and erases conditionals to actual-payload layouts.
  All other old equations are unchanged; layout_of_related certifies genuine
  supplied LLBC target compatibility under the original Declared hypothesis.
- bcAdtArity exposes the first conditional branch. Its compatibility theorem
  proves compatible branches have the same observed arity, so this is a
  common layout observation—not a physical constructor/path selection.

The checker normalizes only those registered equations/type-interface
migrations and verifies all other support text unchanged. LayoutFacts,
LayoutTree, EnvLayout, Context, Declared, CurrentRefinementOpaque and the
actual activation-path definitions are unchanged. All25 original external
support blocks and all23 protected declarations match.

All frozen Lean files match. The whole-file manifest remains **72/73**,
solely the acknowledged external staged doc/Proofs/llbca.typ mismatch:

- Expected a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c.
- Observed dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd.

No rebaseline/revert, invariant-field change or original theorem weakening.
Nine current source entries were externally staged during this batch;
exact before/after blobs and both complete index snapshots are retained.
No worker staging, commit, push or index restoration was issued.

**Exact source-consumer map.** All complete repository-relative paths,
source text and enclosing declarations are persisted:

- New copy_preserves → owned Context.copy at OperandPreservation.lean:1496,
  and LLBC/Proofs/Sim/Operands.lean:391.
- Context.copy → owned evalOp_preserves at OperandPreservation.lean:1803;
  evalOp_preserves → LLBC/Proofs/Sim/Operands.lean:653/667/669.
- Inherited preserve_dissolve → LLBCA/Proofs/Sim/Reorg/EndLifetimes/Cyclic/
  DissolveStep.lean:426.
- Inherited resBorrow_to_mutBorrow_of_live → the owned recursive cases and
  activatedBorrow_reserved_current, plus SourceConstructorReflection.lean:291,
  ConstructorReflection.lean:581 and ConstructorPullback.lean:1431.
  activatedBorrow_reserved_current → ConstructorReflection.lean:642.
- Clean Overwritable.toLLBC → LLBC CodeStatementCases.lean:122,
  StatementCases.lean:170/199 and Simulation.lean:106.
- Clean Subtype.reserve_source → LLBC WeakFutureSequence.lean:62.

These are source references, not downstream validation. No stronger consumer
is deemed false solely from a tainted dependency. The removed
OperandSafety.copied_of_copy origin does not occur in the current Context.copy
or evalOp_preserves closures; their sole origin is the new layout-copy blocker.

Separate MCP checks confirm the complete counterexample, actual copy runtime
guards, overwrite transfer and reserved-source saturation are standard-only.
The current compiled operand artifact was refreshed after unused-import
cleanup and used by the loaded audit, not an older source body.

**Evidence:** symbolic-sixteenth-source-start.json;
symbolic-sixteenth-index-start.txt/-final.txt/-delta.json;
symbolic-sixteenth-build.log/-timing.log;
symbolic-sixteenth-audit.lean/-axioms.log/-audit-summary.json and rejected
initial/load1 logs; symbolic-sixteenth-preservation.py/.log/.json;
symbolic-sixteenth-mcp-references.json/-mcp-verification.json;
symbolic-sixteenth-semantic-consumers.json/-source-consumers.json;
symbolic-sixteenth-operand.diff/-other-roots.diff. The checker was retained
before removing the assigned scratch.

**Bounded outcome:** nine targets compile,415/422 standard-only,
one complete-counterexample-backed direct admission, two new-origin indirect
consumers and four inherited-only constants. All whole files below60s with
wall/user/system recorded. Source/report saved; scratch removed. No global
build, next frontier, worker staging, skills/aggregator edits, nested agent,
reviewer or broad sorry campaign. Parent retains the full-build/staging
checkpoint, later easiest-first auxiliary-versus-rule work and final review.
