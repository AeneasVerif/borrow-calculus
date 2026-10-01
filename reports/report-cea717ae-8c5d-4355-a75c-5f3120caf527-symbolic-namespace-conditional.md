# Operational namespace-aware conditional reorganization

**Status at 2026-09-30 08:45 UTC**

**Final outcome:** bounded partial handoff at 09:23 UTC. Both general
AddIfThenElse simulation branches remain unproved. Positive operational
True/False regressions and a full-hypothesis counterexample to exact flag
reflection are proved. The existential general simulation is NOT claimed false.

Worker `cea717ae-8c5d-4355-a75c-5f3120caf527`; sole proof writer.
Owned: new `Sim/Reorg/NamespaceConditional.lean`, proof-only infrastructure
in `NamespaceFreshSymbolic.lean` and both `Proofs/Symbols.lean` files if
necessary, aggregator import only, this report, optional
`lean/SymbolicConditionalScratch.lean`. No other edits; rules/invariants frozen;
no staging/commits or intermediate review.

### 1 — Canonical rules and exact objective

Read canonical BC `Reorg-AddIfThenElse-True/-False` in
`doc/BC/11-reorganization.typ:379–400`, LLBCα counterparts in
`doc/Proofs/llbca.typ:3397–3418`, and their actual Lean constructors.
Both rules use immutable singleton-symbol flag access and mutable target
access, with compatibility, lifetime validity and WF of the alternative.
No disjointness premise exists. Concrete flag access must reach a symbolic
literal with transparency `true`, not merely a logical shared type view.

The target is actual `ReorgSimWithSymbols`: real lower-level steps, full frozen
result invariant, exact target environment under one injective result map.
Namespace type reification is reviewed support but not itself realization.

**Initial status:** source inspection; no proof edits. Main risks to investigate
are immutable shared flag reflection and preservation of shared linkage when
the mutable target encloses a referenced payload.

### 2 — General flag reflection is not the mutable-access situation

`SharedSubtypeVT.ifThenElseElim` can expose a symbolic singleton *type* while
the actual shared-loan payload is a conditional containing that symbolic
literal. The same source place has no conditional traversal rule, so the
payload need not itself be `.symbolic t ⟨true, bool b⟩`. A direct analogue of
FreshSymbolic's exact mutable literal reflection cannot be assumed.

Existing `Sim/Rvalue/SharedAccess.lean:access_shared` promises only an actual
value shared-subtyping the requested type, not the exact symbolic value.
It also is not currently an available compiled dependency: actual-file MCP
returned `success:false` with no items, then a tool `%d ... NoneType` error
after waiting/retry. Prescribed definitive per-file fallback reported:
```text
SharedAccess.lean:1:0: error: object file
.../Sim/Rvalue/SharedAccessHelpers.olean ... does not exist
```
No dependency file was edited and no full build was started.

**Important distinction:** failure of exact flag reflection/direct-step
construction does **not** refute the existential full `Reorg` simulation.
A preparatory reorganization might expose the flag and later restore
necessary views. No theorem claiming the general target false is justified.

**Next:** preserve useful positive operational infrastructure and isolate this
reflection issue with a proved precise witness rather than introduce a
stronger source premise into the requested general statement.

### Checkpoint 1 — Full-invariant overlapping scalar fixture

**File:** new `NamespaceConditional.lean`.
**Declarations:** `conditionalFixtureHead`, `conditionalFixtureEnv`,
`conditionalFixture_read`, `conditionalFixture_invariant` (private).
**Status:** proved; actual-file MCP `success:true`, no diagnostics.

The environment contains named symbolic flag0, named visible symbol1, then
a frame and hidden anonymous symbol2. All physical literals contain the same
Boolean `b`. For `wrapped=true`, the flag itself becomes
`ifThenElse 0 b (symbolic 0 ⟨true,bool b⟩) (symbolic 3 bool)`.
The full frozen invariant holds before and after; symbol/conditional agreement
is checked on actual physical reads, not inferred from loan freedom.

**Exact agreement proof:**
```lean
symbolicAgreement := fun hr hr' => (symbolRaw hr).trans (symbolRaw hr').symm
symbolicConditionalAgreement := fun hr hr' => (conditionBit hr') ▸ symbolRaw hr
```
The alternate symbolic annotation is not mistaken for a physical occurrence.
This is a positive overlap regression intermediate, explicitly **not** the
general mutable-target theorem. **Saved:** yes.
**Next:** real True/False steps with an evolving non-surjective namespace and
hidden-image collision, followed by the precise shared-flag reflection witness.

### Checkpoint 2 — Actual True/False namespace regression proved

**Declaration:** public `conditional_overlap_namespace_regression (b : Bool)`.
**Status:** proved; full new-file MCP clean.
It includes the source full invariant, injectivity and nonsurjectivity of
`σ(n)=2n`, source visible support exactly `{0,2}`, hidden internal ID2 whose
source image is4, a genuine BC AddIfThenElse step, and a real LLBCα
reorganization with full final invariant and exact target conversion.
The flag and target are the **same place** `x`; no disjointness is assumed.
The new alternative uses external symbol4 despite that hidden-image collision.
Result map is `swap(4,6) ∘ σ`: it preserves existing visible images, assigns
fresh internal3 to external4, and does not rename executing data or contexts.

**Exact actual step:** each Boolean branch applies the corresponding
`DirectReorg.addIfThenElseTrue/False` to genuine `.Place.base` flag/target
derivations and `.EnvWrite.base`, followed by `.single`.

**Scope:** this theorem is a concrete, fully operational regression only.
The two intended general operational theorems are still **unproved**.
**Saved:** yes. **Next:** full-invariant shared-flag exact-reflection
counterexample, without claiming it disproves existential Reorg simulation.

### Checkpoint 3 — Full-hypothesis exact-reflection counterexample proved

**Declaration:** `conditional_flag_reflection_counterexample (b : Bool)`.
**Status:** proved, actual-file MCP clean; no admission.

The witness has `Γ.live={a}`, no frozen lifetimes or constraints, empty D/Δ,
and the following two named roots (all terms inline):
```text
r ↦ shrBorrow 0 [] a (symbolic 1 (val(bool b)))
                     (some a) (symbolic 1 (val(bool b)))
l ↦ shrLoan true 0 (some a)
      (ifThenElse 0 b
        (symbolic 1 ⟨true,bool b⟩)
        (symbolic 1 (val(bool b))))
```
The full source invariant is proved explicitly, including shared linkage via
`SharedSubtypeVT.ifThenElseElim`, both agreement fields, all old linkage and
uniqueness fields, cycle closure, zero-distance acyclicity and lifetime validity.
The flag-ID1 and conditional guard-ID0 differ; hence the source agreement
conditions are satisfied rather than silently assumed.

BC accesses `*r` immutably as the singleton symbolic flag1 and accesses `r`
mutably as its shared-borrow type. Taking that same shared-borrow type as the
alternative gives an actual BC AddIfThenElse-True/False derivation, with all
compatibility/validity/WF/write premises constructed.

Nevertheless, `reflectedFlag_no_exact_place` proves:
```lean
¬ ∃ π, Place reflectedFlagContext (reflectedFlagEnv b)
  ⟨"r", [.deref]⟩ .immut (.symbolic ⟨1⟩ ⟨true, .bool b⟩) π
```
The unique shared loan is physically at `⟨1,[]⟩`; dereferencing `r` reaches
its conditional payload. `PlaceEval.ifThenElse_result` proves constructor by
constructor that a PlaceEval starting at an unresolved conditional can only
return that conditional via Base. A physical `.ifThenElse` read is available,
but **is not a source-place projection**.

**Scope warning:** this refutes an exact flag-reflection helper even under the
full intended source/rule hypotheses. It does NOT refute existential full
`ReorgSimWithSymbols`: a sequence could conceivably normalize and restore views.
No false-general-theorem admission or weakened theorem has been introduced.

**Saved:** yes. **Remaining general work:** a constructive preparatory Reorg
which exposes an actual flag while retaining/restoring all BC views and the full
final invariant, followed by arbitrary mutable-target conditional wrapping and
arbitrary alternative-type reification. The FreshSymbolic direct-reflection
strategy cannot supply that preparation.

The general conditional PlaceEval inversion is exported as
`PlaceEval.ifThenElse_result` for reuse; all frozen rules remain unchanged.
The new module is default-reachable through its single added aggregator import.

### Checkpoint 4 — Validated partial handoff and precise remaining scope

**Status at 2026-09-30 09:23 UTC**

**General theorem status:** neither requested unrestricted operational
AddIfThenElse branch was proved. No weaker statement was substituted under a
general name, and no `sorry` was added. The exact-reflection counterexample is
a genuine limitation of the attempted direct-step strategy, not a refutation
of arbitrary multi-step `Reorg`. An alternative sequence may temporarily alter
views and later restore the exact requested final view; this batch does not
prove or disprove existence of such a sequence.

**What is complete and persistent:**

1. `conditional_overlap_namespace_regression` gives actual True and False
   steps (`b` is arbitrary), whole source/result invariants and exact namespace
   target equality, with flag=target overlap, a new alternative symbolic ID,
   nonempty visible support, hidden-image collision and nonsurjective σ.
2. `PlaceEval.ifThenElse_result` is a general, exported constructor-inversion
   lemma proving that source places do not traverse unresolved conditionals.
3. `conditional_flag_reflection_counterexample` provides full source
   `Env.SimInvariant`, an actual singleton-symbol BC flag access and an actual
   BC AddIfThenElse derivation for each Boolean branch, but no exact matching
   concrete flag at that place.

**Exact outstanding proof work:** immutable BC access can end at a stored
shared-symbol view while concrete evaluation ends at a conditional. General
realization therefore cannot apply the frozen LLBCα AddIfThenElse rule directly
using the reflected BC flag place. It needs a genuine preparatory/final
reorganization argument that makes an actual symbolic flag accessible while
ultimately retaining/restoring all required shared views and existing
conditional guards. Simply eliminating the obstructing conditional changes
the named loan's BC view, and ordinary subtype preservation of arbitrary shared
views is already known false; neither may be used as an oracle.
After resolving that, arbitrary mutable-target wrapping must transport all
physical paths through the new zero-cost `.ifThenElse` edge, preserve shared
linkage/cycles/agreements, and thread arbitrary alternative-type reification.
The namespace allocation support itself remains intact; no unsupported
type-substitution commutation was introduced.

**Validation and exhaustive axiom audit:**

| Owning module | All constants checked | Nonstandard closures |
|---|---:|---:|
| Sim/Reorg/NamespaceConditional | 88 | 0 |
| Sim/Reorg/NamespaceFreshSymbolic (unchanged) | 49 | 0 |
| LLBCA/Proofs/Symbols (unchanged) | 110 | 0 |
| BC/Proofs/Symbols (unchanged) | 114 | 0 |
| **Total** | **361** | **0** |

The audit used `Environment.getModuleIdxFor?` and `Lean.collectAxioms` on
every constant, including private/generated companions. Standard axioms only:
`propext`, `Classical.choice`, `Quot.sound`. Both public witness/regression
theorems also passed individual `lean_verify` with no warnings.
Whole actual-file MCP diagnostics: `success:true`, no items.

Final targeted build:
`cd lean && lake build BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceConditional`
passed, 838 jobs, **5.6s module elaboration**, **13.01s command wall time**.
Final per-file check/benchmark:
`cd lean && lake env lean BorrowCheck/LLBCA/Proofs/Sim/Reorg/NamespaceConditional.lean`
passed silently, **4.12s wall**, 2.18s user, 1.30s system.
The complete file is below60s. No global build loop was run.
Inherited replayed admissions from other modules do not taint the 361 audited
constants; none is used by the new proofs.

All **73 frozen hashes** and **23 protected declarations** still match.
Default reachability is
`BorrowCheck → BorrowCheck.LLBCA → BorrowCheck.LLBCA.Proofs →
BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceConditional`.
`git diff --check` and direct new-module whitespace validation pass.
No rule/invariant/support predicate, old public guarantee, executing code or
context was changed. No staged entries were touched; no commit/push/reviewer.

**Files/deltas for this batch:** new `NamespaceConditional.lean` **+598/−0**;
`LLBCA/Proofs.lean` **+1/−0** (new public import only); this new report.
All three optionally owned support files were left unchanged.
Only `lean/SymbolicConditionalScratch.lean` was created for the all-constant
audit and is removed before handoff.

**Reproduce the audit:** use the same `Lean.collectAxioms` loop preserved in
the previous `symbolic-call-frozen-followup` report, with the four exact module
names in the table above as targets. The owning-module filter includes all
private constants, not only names with a public namespace prefix.

**On-disk state:** clean proved source, no pending Lean goals or admissions;
general proof work remains explicitly open. The supervisor may assign a
subsequent bounded preparatory-reorganization investigation or move to another
proof frontier. Do not mark unrestricted AddIfThenElse simulation complete.
