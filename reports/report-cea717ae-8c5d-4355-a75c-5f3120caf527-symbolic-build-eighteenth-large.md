# Eighteenth large-root frontier

**Final status at 2026-09-30 23:17 UTC: all three roots compile.**
Final exact loaded inventory: **814/818 standard-only**, four inherited-tainted
Schedule consumers, no new admissions. Checkpoint 10 supersedes the historical
partial handoff below. The two authorized private-helper equations preserve
every old equation and every original theorem interface.

**Handoff status at 2026-09-30 23:05 UTC:** EndLifetimes and Subtyping compile
with **585/585 standard-only owned constants**; Schedule remains blocked at
its incomplete protected `BCValueChildSources` support predicate. No new
admission. This is not a complete three-root pass.

**Status at 2026-09-30 22:55 UTC**

Sole worker `cea717ae-8c5d-4355-a75c-5f3120caf527`. Scope is exactly LLBC
`Sim/EndLifetimes.lean`, LLBC `Sim/Subtyping.lean`, and LLBCA
`Sim/Reorg/EndLifetimes/Schedule.lean`, this report, assigned temporary scratch
and optional dedicated eighteenth-large counterexample modules. No nested
agents, staging, global build, next frontier or broad admission cleanup.
All existing formal definitions, support/invariant contracts and top-level
theorem statements remain protected. Review is deferred to the parent.

### Checkpoint 1 — Source/index baselines and initial diagnostics

Saved all three original sources and hashes to session
`files/symbolic-eighteenth-large-source-start.json` and the index to
`symbolic-eighteenth-large-index-start.txt`, without overwriting a baseline.
The sources contain 1812, 1545 and 2714 lines respectively.

Complete actual-file MCP diagnostics for EndLifetimes show the original
66 failures: missing symbolic/conditional value and relation cases, missing
physical conditional edges, and two obsolete raw-literal case splits.
No source edit or new admission has occurred.
Initial batch deltas: EndLifetimes +0/-0; Subtyping +0/-0; Schedule +0/-0.

Next: work top-down through complete proof groups, retaining exact runtime
erasure witnesses and metadata compatibility; checkpoint before each new group.

### Checkpoint 2 — Metadata ending and conversion cases

EndLifetimes' first proof group now handles symbolic identity and conditional
actual-child ending in `Value.EndLifetimes.toLLBC`, physical no-lifetime
read preservation, canonical `toBC` ending in the correct flag-dependent
branch order, and both actual/alternative annotation WF preservation.
The literal `toBC` case now directly uses the wrapper's literal type rather
than treating the runtime wrapper as the obsolete raw-value enum.

The actual-child erasure goal closes with:

```lean
      simp only [Value.AnnotationsWf] at ha
      exact .ifThenElse rfl (ih ha.1 (ToLLBC.cases_iff.mp hr))
```

MCP goal inspection confirms that case; full-file validation remains pending
the later missing cases. Filtered diagnostics twice returned false/empty, so
they are not claimed as a verified prefix. Complete contracts through the
end of EndLifetimes have now been read. No statement, definition or admission
changed. File saved to disk: yes.

### Checkpoint 3 — EndLifetimes complete actual-file pass

**Status:** complete actual-file MCP `success: true`, empty diagnostics.
All 1812 original lines/contracts were read before completing this file.

`ending_child` now transports only the genuine conditional payload edge;
other concrete heads explicitly reject that edge. Fixed constructor/shared
borrow/reserved-loan observations exclude the two new heads by constructor
equality. Metadata ending retains the same target LLBC value, not merely an
equivalent layout. Both canonical branch orders are handled explicitly.

Lifetime renaming now preserves symbolic raw payloads, maps actual and
alternative conditional metadata, commutes with physical child lookup and
canonical conversion, and preserves actual target erasure. The BC
conditional compatibility case uses both original branch WF proofs and
their actual compatibility; no arbitrary layout/substitution commutation
is assumed. Existing memory/layout/context contracts are unchanged.

Exact reuse for conditional renaming erasure:

```lean
  | ifThenElse hv hr ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .ifThenElse rfl (ih (hm.read (.ifThenElse rfl rfl (.base rfl rfl))))
```

Earlier false/empty filtered diagnostics are superseded by this full-file
positive result. No new definition, theorem statement, admission, or test
fixture was added. File saved to disk: yes.
Next: complete Subtyping contracts and the mutual operational result recursor.

### Checkpoint 4 — Subtyping mutual operational simulation complete

**Status:** full Subtyping actual-file MCP `success: true`, empty diagnostics.
All 1545 original lines/contracts were read, including the full enclosing
contextual `ValueChange`, loan budgets, `SubtypeResult`, memory preservation
and environment transfer conclusions. None of those definitions changed.

Five real subtype cases and the two auxiliary forgettable recursor cases
were added. Literal widening and symbolic elimination keep the actual raw
LLBC value with a real reflexive contextual reorganization. Symbolic subtype
first derives memory WF for the literal view through the actual symbolic
elimination rule and `subtype_result`, then uses its literal-subtype IH and
rebuilds the symbolic target from exact erasure evidence.

Conditional subtyping recurses on the physical payload, preserving the
actual `ValueChange` witness and rebuilding full target memory using the
existing subtype preservation lemma plus the real BC alternative premise.
Conditional elimination directly uses the actual payload IH. There is no
new source-place edge or invented path/head.

The literal leaves' context/lifetime-set arguments are explicitly passed
to `subtype_result`: these parameters cannot be inferred from its result
alone. No private helper, support-definition change or admission was needed.
File saved to disk: yes. Next: full scheduling proof groups.

### Checkpoint 5 — Scheduling prefix repaired; protected support predicate incomplete

All 2714 original Schedule lines/contracts have been read. The first
physical progress proof now treats symbolic values as hard-count zero and
recurses through the actual conditional payload, retaining the exact
`HardHead` and `InnerNoHard` witnesses and a strict `sizeOf` decrease.
MCP goal inspection shows the conditional read witness closes. The two
fixed tuple/ADT forgettable inversions now explicitly exclude symbolic and
conditional constructors. No support definition was edited.

**Exact blocker:** private `BCValueChildSources`, whose incomplete match is
at original Schedule line 522 (now 534), is a support predicate used as a
theorem hypothesis/conclusion.
Its pattern match has no `BC.Value.symbolic` or `BC.Value.ifThenElse` cases,
so the definition itself does not elaborate under the approved new grammar.
This is not a false well-typed theorem, and warrants no admission or
counterexample. Unlike the earlier Literal alias, there is no HEAD
definitionally equal spelling correction: a new equation must be selected.

The natural proposed completion, preserving every existing equation, is:

```lean
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ =>
      BCValueEndableSource D Δ Γ Alpha τ₀ ∧
        BCValueEndableSource D Δ Γ Alpha τ₁
```

It would give both BC alternatives source evidence, while runtime reads
select only the actual payload according to the concrete branch bit.
However, the assignment explicitly freezes **all support contracts**; the
worker has not reclassified this support predicate as an unprotected
representation helper or silently added that conjunction. Owner approval
for these exact new-domain equations is required before editing this
predicate. Existing producer and consumer statements should then remain
unchanged, with explicit characterization and proof of the new cases.

The second missing-pattern error is in the proof of
`BCValueDeepSources.childSources`, not another definition; its two new
identity cases can be repaired after the first definition elaborates.
Further failures are proof cases and the two actual-origin symbol agreement
fields in `Env.HardReady.perform_checked`'s cyclic reserved return.
Those remain pending; no later MCP proof state is claimed reliable past
the first definition error. Generic loanfreedom/root-transform claims have
not been substituted for those agreement obligations.

**Current file state:** EndLifetimes and Subtyping have full positive MCP
checks. Schedule has proof-only prefix edits saved, remains incomplete,
and has no new admission. Next: bounded target validation, exhaustive loaded
audit of the two compiled modules, exact preservation ledger and handoff.

### Checkpoint 6 — Bounded validation and exact blocked handoff

**Status at 2026-09-30 23:05 UTC**

The single explicit three-production-target build compiled EndLifetimes and
Subtyping and failed only Schedule. Schedule's complete final MCP diagnostics
contain 36 real error items; the definitive per-file check independently
reports those same remaining errors. They are not interpreted as admissions
or evidence that the full scheduling contract is false.

| File | Outcome | Batch delta | Wall s | User s | System s | Standard-only / owned |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| LLBC EndLifetimes | compiled | +110/-25 | 4.411 | 5.572 | 1.469 | 102/102 |
| LLBC Subtyping | compiled | +51/-0 | 9.809 | 9.797 | 1.400 | 483/483 |
| LLBCA Schedule | protected support completion blocked | +12/-0 | 4.510 | 3.486 | 1.436 | not audited |

All measured whole-file wall and user+system CPU totals are below 60 seconds.
The two-module audit took 9.762s wall, 7.530s user, 1.254s system.
It enumerates exact owning modules, including private/generated constants;
all 585 closures contain only `propext`, `Classical.choice`, `Quot.sound`.
There are no tainted roots to trace in the two compiled modules. The checker
nevertheless rejects unloaded/missing body/type dependencies and missing
direct origins if a nonstandard closure is encountered. Schedule's failed
elaboration is explicitly excluded, not counted as a clean compiled module.

MCP `lean_verify` independently confirmed:
`Env.EndLifetimes.toLLBC`, `Env.EndLifetimes.memory`,
`EnvToLLBC.substLifetimes`, `SubtypingSimulation.subtype_value`,
and `SubtypingSimulation.envSubtype_transfer` are all standard-only.

**Preservation:** all 143 original theorem interfaces and all 30 existing
support definitions in the three files are unchanged. This includes the
incomplete `BCValueChildSources`, every scheduling measure/readiness
definition, the contextual `ValueChange` guarantees and `SubtypeResult`.
No new helper declaration, admission, axiom, resource option or import was
introduced in production. Existing resource options are unchanged.
All 23 protected declarations and prior external support blocks match.
Frozen source hashes remain **72/73**, all frozen Lean matches, and the sole
acknowledged mismatch remains external staged `doc/Proofs/llbca.typ`.
The index is byte-identical to the batch start. No global build, staging,
commit, push, nested agent, reviewer, skill or aggregator edit occurred.

**Source-consumer evidence:** `SubtypingSimulation.envSubtype_transfer` is
used in LLBC `Sim/Reorganization.lean:912` and `Sim/ExecutionState.lean:194`.
The pending `runHard_checked` is used in LLBCA ending `Run.lean:73`, call
`CleanupRunFraming.lean:50`, and `CleanupFraming.lean:36`.
These are source references only, not downstream validation claims.

Persistent session `files/` evidence uses prefix `symbolic-eighteenth-large`:

- `-source-start.json`, `-index-{start,final}.txt`: unchanged baselines/index.
- `-target-build.log`: the sole explicit three-target build.
- `-{EndLifetimes,Subtyping,Schedule}.log`: definitive timings/diagnostics.
- `-Schedule-mcp-final.json`: all 36 final MCP error items.
- `-audit.lean`, `-axioms.log`: exact two-owning-module audit and outputs.
- `-checker.log`, `-validation.json`, `check_eighteenth_large.py`: original
  interfaces/support hashes, timings, axiom inventories and frozen/index checks.
- `-source-consumers.json`: current source-use inventory.

The assigned scratch has been archived and removed; neither optional
counterexample file was needed. Known campaign admissions remain unchanged
(32 is the previous campaign tally, not a global repository count).

**Pending owner decision:** approve or specify the two new-domain equations
for `BCValueChildSources` displayed in checkpoint 5. No existing equation
needs changing. After that decision, repair the remaining BC structural
producer/transport cases, prove the actual conditional-child endability
evidence using both-branch BC evidence and the concrete bit, and derive both
global symbol agreements in cyclic reserved return from the actual cut,
subtype sequences and outer write. Then Schedule requires full MCP/build,
timing and loaded-owning-module audit. No weaker substitute for
`runHard_checked` has been introduced.

### Checkpoint 7 — Explicit auxiliary-scope clarification

**Status at 2026-09-30 23:08 UTC**

The parent explicitly identifies private `BCValueChildSources` as an
induction-support helper, not a maintained formal invariant or judgement,
and authorizes exactly the two new-domain equations proposed in checkpoint
5. This supersedes the pending-authorization classification; every old
equation and every existing producer/public-consumer statement remains
unchanged. Substantive validation will be the unchanged forgettable,
endable, deep-source and actual-bit child-consumer proofs, in addition to
explicit new-case characterization.

The two compiled LLBC sources are now read-only and their saved hashes
remain the baseline. Only Schedule, this report, assigned scratch and
optional dedicated tests are writable. No new owner question, rule or
invariant change is needed. The completion index baseline is saved as
`symbolic-eighteenth-large-completion-index-start.txt`.

### Checkpoint 8 — Authorized auxiliary completion and unchanged producers

Added exactly the symbolic-True and conditional-both-sources equations,
preserving all old equations. Two private iff lemmas explicitly characterize
those cases. Existing forgettable/endable/live/deep-source producer and
transport statements remain unchanged and their new cases now close.

Conditional subtyping pulls back each branch's endable source using its
actual subtype premise and source WF; elimination pulls both branches back
from the common target source. No new deep predicate equation or invariant
conjunct is needed. The runtime conditional read obtains both BC branch
sources through the existing evidence-to-source theorem and selects the
actual branch using `b`: false selects the second canonical BC branch, true
the first. It then follows the existing physical payload read.

Full actual-file MCP diagnostics now contain exactly one error:
the two missing agreement fields in the actual cyclic reserved return
record. No earlier errors or actionable warnings remain.
File saved to disk: yes. Next: derive both fields from concrete cut,
subtype-sequence and outer-write observation origins.

### Checkpoint 9 — Full Schedule actual-file pass with genuine agreement origins

**Status:** full actual-file MCP `success: true`, empty diagnostics.
Both missing global agreement fields now follow an explicit actual-origin
chain. A read of `cut` is classified by the actual cut write: unchanged
reads retain their source, reads into the replacement are impossible for
return observations because it is an empty dead borrow, and an observation
above the write is preserved by the real ancestor-head lemma.

Observations of `v_f` are transported back through `hseqF` and `hseqP`,
then through that cut origin and the original cyclic-reserved-loan read.
The outer write's generic read-case provenance covers unchanged environment
reads and replacement reads. Symbolic raw values and conditional bits are
then compared using the original environment's two actual agreement fields.
No local-WF, loanfree or generic root-transform assumption is used.

Exact final lift (MCP goal and multi-attempt both close):

```lean
exact ⟨π_l ++ (.loan :: R), u, hloan.append (.cyclicResLoan rfl rfl hu), hau⟩
```

All original scheduling progress measures, readiness conditions, full
invariant, phase exit guarantees and theorem statements remain unchanged.
No new admission or counterexample is needed. File saved to disk: yes.
Next: the targeted Schedule confirmation and final three-module loaded
axiom/preservation/timing inventory.

### Checkpoint 10 — Completed large-root handoff and exhaustive final ledger

**Status at 2026-09-30 23:17 UTC**

Schedule's targeted confirmation build passed; full actual-file MCP
diagnostics are empty. Together with the unchanged compiled LLBC sources,
**all three assigned roots now compile**. No global build was run.

| Module | Total batch delta | Standard-only / owned | Wall s | User s | System s |
| --- | ---: | ---: | ---: | ---: | ---: |
| LLBC EndLifetimes | +110/-25 | 102/102 | 4.411 | 5.572 | 1.469 |
| LLBC Subtyping | +51/-0 | 483/483 | 9.809 | 9.797 | 1.400 |
| LLBCA Schedule | +139/-13 | 229/233 | 4.910 | 4.111 | 1.528 |

The two LLBC source hashes and all their 585 previously audited constants
are unchanged and standard-only. Schedule's completion-only source delta
relative to the partial handoff is +127/-13. The final three-module audit
took 16.055s wall, 13.753s user, 1.313s system. All production and audit
wall/user+system timings are below 60s.

#### Clean substantive validation, not only equation reflexivity

Under exactly their original hypotheses, the following Schedule lemmas have
standard-only loaded closures: `BCValueChildSources_of_forgettable`,
`endable_live_childSources`, `endable_live_deepSources`,
`BCValueDeepSources_of_forgettable`, `BCValueDeepSources_of_subtype`,
`BCValueEndableSource_childSources`, `BCValueDeadBorrow_of_subtype`,
`Env.ReorgInvariant.read_endableEvidence`, and
`Env.ReorgInvariant.exists_hardReady`. Both new private iff characterizations
are standard-only too. MCP `lean_verify` independently confirms the
deep-source subtype producer and actual-read endability consumer.

The restored agreement fields use the concrete cut/read/sequence/write
origin chain recorded in checkpoint 9. No global agreement conclusion is
derived from local WF or loanfreedom. The inherited taint of the enclosing
perform theorem below is reported rather than concealed.

#### Exact inherited origin matrix

The four tainted owned constants are:
`Env.HardReady.perform_checked` (private), `Env.HardReady.perform` (private),
`Env.ReorgInvariant.runHard_checked`, and `Env.ReorgInvariant.runHard`.
Each has exactly the same five loaded direct origins:

1. `BorrowCheck.LLBCA.Env.RootEndTransform.wellFormed`.
2. `BorrowCheck.LLBCA.Read.outerSharedLoans_alphaAt`.
3. Private `BorrowCheck.LLBCA.SubtypeSteps.sharedSubtype_true`
   in `LLBCA/Proofs/RetargetSharedUnique.lean`.
4. Private `BorrowCheck.LLBCA.SubtypeSteps.sharedSubtype_of_le_true`
   in `Sim/Reorg/EndLifetimes/Preservation/SubtypeStepsPreservation.lean`.
5. Private `BorrowCheck.LLBCA.SharedSubtypeVT.subtype_structural`
   in `LLBCA/Proofs/Typing/SharedViewPreservation.lean`.

These are pre-existing dependencies of the original operational ending
helpers, not new admissions. In particular, the existing
`RootEndTransform.wellFormed` boundary remains inherited; it was not used as
a shortcut for either new agreement-field proof. No claim is made that a
stronger scheduling consumer is false merely because it inherits a root.
The persisted checker locks all four full names and all five full private/
public origin names, rejecting any unidentified, missing or unloaded taint.
Additional `import all` loads were required for CheckedTrace, PreserveHard,
TransformVirtualToFake and reserved-return/activation helpers before the
complete body-plus-type traversal passed.

#### Exact preservation and ownership

All **143 original theorem headers are byte-identical**. Of the 30 original
definitions/support blocks, 29 remain byte-identical and
`BCValueChildSources` has exactly the two explicitly authorized missing-domain
equations. Removing those exact additions reproduces its original body
byte-for-byte. The only new named declarations are the two private iff
characterizations. No language rule, HardReady constructor, finite measure,
BCValueEndableSource equation, maintained invariant field/definition,
simulation contract or original producer/consumer hypothesis changed.

All 23 protected declarations and previous external support blocks match.
Frozen hashes remain the acknowledged **72/73**, with all frozen Lean
matching and only the external staged reference mismatch. The index is
unchanged during completion. No stage/commit/push, reviewer/nested agent,
skill/aggregator edit, reserved next root, or broad admission campaign
occurred. No new counterexample or admission was required.

Persistent session evidence prefix: `symbolic-eighteenth-large-completion`.

- `-target-build.log`: successful targeted Schedule build.
- `-Schedule.log`: definitive full-file check and timing.
- `-audit.lean`, `-axioms.log`: all three exact owning modules, including
  private/generated constants and complete inherited-origin traversal.
- `-validation.json`, `-checker.log`, `check_eighteenth_large_completion.py`:
  exact authorized equation delta, all original headers/support blocks,
  unchanged LLBC hashes/585 constants, full origin matrix, timings and index.
- `-source-consumers.json`: clean-producer and tainted-consumer source-use
  inventory, supplementing checkpoint 6; not downstream validation.
- `-index-{start,final}.txt`: unchanged completion index evidence.

The assigned scratch is archived to completion evidence and removed from
the repository. Neither optional dedicated Tests module exists.
Stopped after the three outcomes/audits/timings/report/cleanup for the
parent's whole-validation, staging and eventual final-review sequence.
