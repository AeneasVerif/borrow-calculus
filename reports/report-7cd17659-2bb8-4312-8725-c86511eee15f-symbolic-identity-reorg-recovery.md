# Exact-identity opaque-payload recovery

**Final status at 2026-10-01 06:46 UTC:** A+B complete. The original
exact-identity FreshSymbolic conclusion is refuted by a standard-only
counterexample covering every finite actual Reorg and every full-invariant
exact-image endpoint. The two conditional cases remain unproved and untouched.
Step remains uncompiled; no full build passed or was attempted by this worker.

**Status at 2026-10-01 06:21 UTC**

Sole proof writer: `7cd17659-2bb8-4312-8725-c86511eee15f`.
Ownership explicitly registered for Step, NamespaceFreshSymbolic, the dedicated
SymbolicIdentityReorgCounterexamples test, this report, and optional
`lean/SymbolicIdentityRecoveryScratch.lean`. No other source may be edited.
No staging, commits, global build, conditional-case work, nested workers or
intermediate review. All rules, top-level statements and protected invariants
remain frozen.

### Checkpoint 1 — Recovery boundary and rule inventory

**Status:** read-only recovery complete; no proof edits yet.

Read all four required skills and the complete predecessor report
`report-cea717ae-8c5d-4355-a75c-5f3120caf527-symbolic-identity-reorg.md`.
The saved boundary is the 01:16 UTC checkpoint: runtime-fresh identity result
and both positive hidden-collision preparations are proved; opaque variable
payload blocks every finite subtype-only preparation. Arbitrary Reorg and
the whole exact-image existential remain unproved, not refuted.

The fixed source is:

```text
x      = lit(false)
opaque = var X (symbolic 0 true)
```

`opaqueΔ` maps all variables to base bool and has no constraints.
DirectReorg has precisely context-only rules, lifetime substitutions,
EnvSubtype, lifetime ending, FreshSymbolic and two AddIfThenElse rules.
The ending phase is the finite closure of DirectReorgEnd, followed by
Env.EndLifetimes. No intermediate SimInvariant premise exists.

**Next step:** inspect real Subtype introduction/elimination rules and
DirectReorgEnd writes for an actual cleanup or the smallest failed
provenance-certificate branch before attempting a full persistence induction.

**File saved to disk:** yes. Owned-source edits at recovery start: +0/-0
relative to current index for tracked files. Step and NamespaceFreshSymbolic
already have staged work; the 493-line dedicated Tests file exists untracked.
This worker will not change the index.

### Checkpoint 2 — Every individual ending rule preserves the marker certificate

**Status:** `recovery_directEnd` proved in the owned scratch; actual-file MCP
diagnostics return `success: true`, no diagnostics after the inspection section.
Not yet an all-Reorg theorem or an axiom-audited final result.

The certificate pairs:

```lean
private def recoveryPure (Ω : Env) : Prop :=
  ∀ {ρ name payload}, EnvRead Ω ρ (.var name payload) → payload = recoveryMarker
private def recoveryPresent (Ω : Env) : Prop :=
  ∃ p ∈ Ω.bindings, recoveryMarker ∈ Call.varPayloads p.2
```

where `recoveryMarker = .symbolic ⟨0⟩ ⟨true, .bool true⟩`.
This is a fixture-specific proof certificate, not a changed language or
simulation invariant. **No intermediate WF or SimInvariant is assumed.**
It follows from purity that any read of a nonsymbolic head cannot cross var:

```lean
intro hm
obtain ⟨ρ, name, payload, P, hv, hrp⟩ := hr.var_ancestor hm
rw [hp hv] at hrp
exact hne (recoveryMarker_read hrp)
```

`recoveryMarker_read` is explicit constructor inversion on Read. The generic
write lemma combines actual `EnvWrite.var_payload_property` and
`EnvWrite.varPayloads_preserved_or_removed`; the two-write move lemma uses
actual path disjointness to preserve the old empty-payload loan across the
first write, or recovers a removed marker by `EnvWrite.read_append` at the
second write. It does not use `DirectReorgEnd.var_payload_property_of_closed`
(which requires WF) nor `ReorgEnd.Checked`.

All 23 actual DirectReorgEnd constructors are covered, including nested
mutable/reserved cycle creation and reserved return. The critical paired
mutable-return branch is:

```lean
apply recovery_move hp hm hb hl hwb hwl hd
  (recovery_no_var hp hb (by intro he; cases he))
  (recovery_no_var hp hl (by intro he; cases he))
  (by simp only [Call.varPayloads]) (by simp only [Call.varPayloads])
simp only [apply_ite Call.varPayloads, Call.varPayloads, ite_self]
exact Call.sequence_varPayloads hseq
```

Nested writes use `Write.varPayloads_eq_of_no_var`, again deriving the
no-var condition from the certificate and the *actual* source read.

**Dead end / tooling finding:** a minimal example showed that merely
transitively importing VarPayloads in a non-public scratch import made
`simp only [Call.varPayloads]` unfold a private well-founded implementation
equation instead of the exported constructor equations. Explicit
`public import ...Environment.VarPayloads` fixed the MWE and all 23 branches.
No dependency or production source was changed. `rfl` alone is insufficient
for this well-founded definition; use its simplification equations.

**Remaining goals:** none in the saved scratch through `recovery_directEnd`.
**Next step:** close finite ReorgEnd, exact marker preservation under
Env.EndLifetimes and substitution, and Place-based introductions; then
compose actual finite Reorg with arbitrary intermediate contexts.
**File saved to disk:** yes, `lean/SymbolicIdentityRecoveryScratch.lean`.

### Checkpoint 3 — Complete finite ending subphase and metadata ending

**Status:** proved in scratch, positive MCP diagnostics with no warnings.
`recovery_reorgEnd` lifts the preceding result to every finite actual
ReorgEnd without adding checked-WF premises:

```lean
induction h with
| refl => exact ⟨hp, hm⟩
| tail hpre hstep ih => exact recovery_directEnd ih.1 ih.2 hstep
```

`recovery_valueEnd` proves exact payload-list equality for every
Value.EndLifetimes derivation when all original var payloads are the marker.
The var case obtains `payload = recoveryMarker` from the head membership,
then `recoveryMarker_end` inverts the actual symbolic ending rule. Every
other value constructor is explicitly covered; tuple and ADT fields use
pointwise flatMap equality. This handles *arbitrary* ending contexts.

`recovery_envEnd` lifts that equality over the actual Forall₂ binding relation.
Its list induction generalizes both environment binding expressions before
induction, then reverts the source purity hypothesis; no hidden intermediate
invariant is introduced:

```lean
generalize Ω.bindings = bs at hp' hb ⊢
generalize Ω'.bindings = bs' at hb ⊢
revert hp'
induction hb with
| nil => intro hp'; rfl
| @cons p p' ps ps' hi hs ih =>
    intro hp'
    simp only [List.flatMap_cons]
    rw [recovery_valueEnd hi.2 (hp' p (List.mem_cons_self ..))]
    rw [ih (fun p hp => hp' p (List.mem_cons_of_mem _ hp))]
```

`recovery_transport` transfers both purity and actual occurrence using exact
flatMap equality. No goals remain in these new lemmas.
**Next:** substitution, EnvSubtype, Place-based writes, complete Reorg.
**File saved to disk:** yes.

### Checkpoint 4 — All finite actual Reorg preserves an actual symbolic-true occurrence

**Status:** A proved. `recovery_opaque_reorg` has positive actual-file MCP
diagnostics and `lean_verify` returns exactly `propext`, `Classical.choice`,
`Quot.sound`. It quantifies arbitrary final and intermediate lifetime contexts:

```lean
private theorem recovery_opaque_reorg {Γ' : BC.LftCtx} {Ω' : Env}
    (h : Reorg BC.DeclCtx.empty opaqueΔ BC.LftCtx.empty opaqueEnv Γ' Ω') :
    ∃ π, EnvRead Ω' π recoveryMarker := by
  have hm := (recovery_reorg h recovery_opaque_pure recovery_opaque_present).2
  obtain ⟨π, name, hr⟩ := recovery_present_iff.mp hm
  exact ⟨π ++ [PathElem.var], hr.append (.var rfl rfl (.base rfl rfl))⟩
```

The retained marker remains an actual variable payload; the induction tracks
its occurrence without needing the wrapper name in its certificate.
Its initial wrapper is X. Full source invariant is independently available
as `opaque_invariant` but **not used** to fabricate intermediate WF.

`recovery_direct` explicitly covers every actual DirectReorg constructor:
context-only steps leave the certificate unchanged; both substitutions use
structural read inversion (valid even for non-injective substitutions);
EnvSubtype uses the prior exact payload equality; lifetime ending composes
the complete ReorgEnd and Env.EndLifetimes results; FreshSymbolic and both
conditional introductions use real mutable Place and EnvWrite premises.

The Place proof separately checks every jump: SharedBorrow jumps to a real
SharedLoan read, cyclic mutable loan to a real cyclic mutable borrow read,
and cyclic reserved borrow to a real cyclic reserved loan read. Certificate
purity excludes those heads below var, **without** assuming that an arbitrary
Place path is syntactically a BC projection. This avoids the false shortcut
that ignores environment jumps.

The complete finite closure is:

```lean
induction h with
| refl => exact ⟨hp, hm⟩
| tail hpre hstep ih => exact recovery_direct ih.1 ih.2 hstep
```

**Remaining goal:** B, exact-image/full-invariant endpoint exclusion.
An actual symbolic-true occurrence alone does not yet exclude every final
BC-image witness: hidden loan metadata can project BC symbols, so endpoint
reflection must inspect full final WF, liveness, and/or reachable shape.
No conclusion about original FreshSymbolic falsity is made yet.
**Next step:** prove faithful endpoint reflection, then combine symbolic
agreement. **File saved to disk:** yes, owned scratch.

### Checkpoint 5 — Entire exact-identity endpoint existential refuted

**Status:** A+B proved in scratch; `recovery_opaque_impossible` passes actual
MCP diagnostics and `lean_verify` with exactly the three standard axioms.

`recovery_endpoint_symbol` extracts a real current-frame named root from
the exact BC image, embeds its binding into the whole environment, then
uses `recovery_root_symbolic` with **final** local WF, all-live and
closed-cycles. It does not assume that the arbitrary final witness has the
source's shape or has no ghost wrappers.

Every possible root constructor is checked:
- ordinary mutable, reserved and cyclic-reserved loans require a concrete
  live lifetime, impossible in the required final empty context;
- a cyclic mutable loan at a binding root violates ClosedCycles: the
  matching borrow's path followed by `cycle` cannot prefix an empty path;
- a hidden shared loan at the root violates WF with empty enclosing
  shared-loan set and `allowDead = false`;
- every remaining non-symbolic constructor has a different BC head;
- literal conversion forces transparency and the raw literal false.

The core contradiction is now:

```lean
obtain ⟨π_t, ht⟩ := recovery_opaque_reorg hr
obtain ⟨π_f, hf⟩ := recovery_endpoint_symbol hi he
have h := hi.core.wellFormedAndLive.symbolicAgreement ht hf
cases h
```

This is a contradiction from two *actual* same-ID occurrences, not from
metadata agreement or an admitted general preservation result.

A tool iteration briefly inserted `simp at hlen` at the file's first blank
line because an unanchored whitespace patch matched there. MCP twice returned
unknown empty diagnostics; the prescribed per-file fallback identified that
syntax error (wall 1.73, user 0.39, system 0.75 seconds), after which an
anchored patch fixed it. The corrected actual file is positively verified.
No false success was inferred from either unknown response.

**Next:** publish the dedicated standard-only theorem with all original
source premises and genuine BC FreshSymbolic step, integrate only the
demonstrated false collision obligation's precise TODO admission into Step,
then perform exhaustive body/type/axiom and frozen-source validation.
**File saved to disk:** yes.

### Checkpoint 6 — Dedicated result published; only refuted Step case admitted

**Status:** final theorem is now on disk in the owned dedicated Tests module,
not scratch or production. Whole-file actual MCP diagnostics return
`success: true`, no items. `lean_verify` confirms
`BorrowCheck.LLBCA.opaque_payload_refutes_exact_identity_freshSymbolic`
uses only `propext`, `Classical.choice`, `Quot.sound`.
The scanner's `opaque` flags are names/comments/string literals, not
opaque proof declarations.

The public theorem packages **all** original premises:
well-formed empty declaration context; full original source SimInvariant;
visible freshness of ID0; genuine mutable literal access and environment
write at x; and the actual BC.DirectReorg FreshSymbolic derivation. It proves
actual symbolic-true persistence for every finite Reorg to any context, then
negates the entire existential Reorg/full-final-invariant/exact-target
witness at the requested final empty context.

Step's runtime-fresh branch is unchanged. Its previously unproved collision
preparation has been replaced by the explicitly permitted precise TODO
`sorry` for this **demonstrated false** old obligation. The original theorem
signature remains unchanged. Neither conditional case was edited or admitted.
Step imports no tests. NamespaceFreshSymbolic remains byte-identical to
recovery start; all its identity-intermediate and namespace guarantees remain.

**Next:** small support/test target build, per-file timings (including the
still-uncompiled Step), exhaustive exact-owning-module body/type axioms,
frozen source/index checks, and owned scratch archival/removal.
**File saved to disk:** yes.

### Checkpoint 7 — Final validation, classification and handoff

**Status at 2026-10-01 06:46 UTC**

**Proved:** actual symbolic-true persistence through every DirectReorgEnd,
finite ReorgEnd, Env.EndLifetimes, both lifetime substitutions, EnvSubtype,
all actual Place-based introductions, and every finite Reorg with arbitrary
intermediate contexts. Independently, every final full-invariant environment
with the requested exact BC image contains actual ID0 symbolic-false.
Global symbolicAgreement excludes their coexistence.

**Refuted:** the entire original exact-identity FreshSymbolic existential,
not merely its direct construction, subtype-only preparation, or one witness.
The public dedicated theorem includes D.WellFormed, full source invariant,
original BC access/write/visible freshness and the genuine BC step.

**Unproved and untouched:** Step's AddIfThenElse-True and
AddIfThenElse-False cases. The definitive Step check has exactly those two
error items. No compiled Step axiom inventory is claimed.

**Faithful auxiliary work versus owner decisions:** all new certificate,
path, ending and reflection helpers are private test-only proof machinery
under the existing rules. No language rule, protected invariant or old theorem
signature changed. Closing the refuted FreshSymbolic obligation requires an
owner-authorized formal decision; it is not a missing auxiliary proof.
Runtime freshness and a result correspondence map remain sufficient for their
separate unchanged theorems, but neither is silently substituted for identity.
The sole new `sorry` is the explicitly authorized, precisely documented false
collision branch. No unproved conditional branch gained an admission.

| File/artifact | Recovery delta | Wall s | User s | System s | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| NamespaceFreshSymbolic | +0/-0 | 3.990 | 2.958 | 1.284 | 50/50 exact-owned clean |
| Dedicated Tests | +633/-0 | 4.126 | 3.955 | 1.408 | 141/141 exact-owned clean |
| Step | +11/-13 | 3.132 | 0.855 | 1.295 | 2 unchanged conditional errors |
| This new report | +366/-0 | — | — | — | incremental handoff |
| Loaded body/type audit | session artifact | 9.69 | 7.42 | 1.28 | 191/191 standard-only |

The explicit support/test target build succeeds (wall 5.10, user 4.39,
system 2.13 seconds). Its replayed dependency admissions are pre-existing;
the complete owning-module closure rejects all nonstandard axioms. There
are no actionable diagnostics in either clean source. All measured passes,
including the honestly recorded failed scratch syntax check, are under 60s.

The audit inventories exact module ownership, including private/generated
constants, checks loaded checked-body/type entries, logs **both** body and
type dependency edges, and calls Lean.collectAxioms for every owned constant.
Its taint tracer rejects unloaded tainted bodies and unknown origins; no
tainted root exists. All 51 named declarations in the test source also match
exact owning-module entries. Separate lean_verify calls preserve the full
namespace theorem, non-surjective namespace regression, runtime-fresh identity
theorem, and both earlier tests.

All 37 old production theorem signatures and all 11 old test theorem
signatures are byte-identical. NamespaceFreshSymbolic is entirely identical
to recovery start. Removing the new test block/imports reproduces the exact
original test file; replacing only Step's collision branch reproduces its
original source. No production-to-test dependency or import cycle exists.

Frozen source remains **72/73**, with only the acknowledged external
`doc/Proofs/llbca.typ` mismatch. Every frozen Lean file matches.
All **23/23** protected invariant definitions, previous external support
blocks, OrdinaryConstructorRefinement and its separate tests match their
saved evidence. The index is byte-identical to task start. No stage,
commit, push, global build, reviewer, nested worker, skill or aggregator edit.

Owned scratch is archived to the session evidence and **removed** from the
project. All durable evidence uses session-files prefix
`symbolic-identity-reorg-recovery`:

- `-start.json`, `-index-start.txt`, `-index-final.txt`: initial source and index.
- `-build.log`, `-{NamespaceFreshSymbolic,tests,Step}.log`, `-timings.json`:
  exact targeted validation and timings.
- `-audit.lean`, `-axioms.log`: exhaustive owning-module/body/type audit.
- `-mcp-results.json`: actual diagnostics and six named lean_verify results.
- `-proof-scratch.lean`, `-scratch-check.log`: archived development evidence.
- `check_identity_reorg_recovery.py`, `-checker.log`, `-validation.json`:
  machine-checked source, statement, import, frozen and index preservation.

**Bounded task complete.** The next task belongs to the parent/owner;
no other conditional case, build root or broad sorry campaign was started.
**File saved to disk:** yes.
