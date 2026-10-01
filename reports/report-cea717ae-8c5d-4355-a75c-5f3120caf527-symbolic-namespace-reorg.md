# Namespace-aware operational FreshSymbolic

**Status at 2026-09-30 08:12 UTC**

Worker: `cea717ae-8c5d-4355-a75c-5f3120caf527`.
Owned files: this report, new
`lean/BorrowCheck/LLBCA/Proofs/Sim/Reorg/NamespaceFreshSymbolic.lean`,
`lean/BorrowCheck/LLBCA/Proofs.lean` (new import only), and optional
`lean/SymbolicNamespaceScratch.lean` (remove before handoff).
No other files may be edited. No staging/commits. Rules/invariants frozen.

### 1 — Baseline and scope

Read checkpoint025 and global-rules, lean-proofs, lean-lsp-mcp,
mechanizing-in-lean. Lean MCP tools are available; use absolute file paths.
All 73 whole-file frozen hashes and 23 protected declarations passed before edits.
The required conclusion is actual `Reorg`, full `Env.SimInvariant`, and exact
target conversion under one injective result map. Existing
`DirectReorg.freshSymbolic_headWithSymbols` lacks invariant preservation and
is only an intermediate, not completion.

### 2 — Initial source investigation

`Sim/Paths/Access.lean:access_toBC_mut_supported` provides actual mutable
place evaluation, an exact BC conversion, unfolded-path and mutable-path
certificates. Its source namespace is identity; source renaming can be removed
using the injective map's left inverse and `BC.EnvAccess.substSymbols`.
`Sim/Move/MoveReloc.lean:Value.WellFormed.write_pres` preserves local WF for
mutable writes of equally shaped values along unfolded, non-bottom paths.
`Sim/Environment/EnvLemmas.lean:Env.ClosedCycles.envWrite` and
`Sim/BorrowGraph/ZeroBorrowGraph.lean:Env.BorrowBound.write` supply independent
cycle/graph support. Full cross-binding WF (especially the two physical symbol
agreement fields and shared linkage) must still be proved honestly.

**State:** No Lean proof file created yet; no theorem proved. These are verified
source observations, not axiom-audited dependency claims.

**Next:** First prove full invariant preservation at a leading named literal,
reusing the existing real operational step; then extend the physical write
argument to actual mutable places. No new hypothesis on hidden symbols or
surjectivity will be introduced.

### Checkpoint 1 — Physical symbols and atomic-head reads

**File:** `NamespaceFreshSymbolic.lean`, first five private lemmas.
**Status:** proved; actual-file MCP diagnostics `success:true`, no items.
`Read.symbols_subset` and `EnvRead.symbols_subset` include hidden payloads and
conditional actual payloads, but do not mistake annotations/layouts for reads.
`read_leaf`, `head_read_cases`, `head_read_transfer` give same-path transport
when replacing an atomic leading named binding.

**Tactic/code:** Each read constructor explicitly transports the induction
hypothesis through the appropriate `Finset.subset_union_*`; tuple/ADT children
use `mem_foldl_union` and `List.mem_of_getElem?`. Recursive observer equations
need `simp only [Value.symbols]` before applying subset lemmas. At a path
`π = ⟨i+1, π.projs⟩`, use `rw [hp]`, not `subst π` (self-dependent RHS).

**Saved:** yes. **Next:** full head replacement invariant, including fresh
physical agreement, then operational head theorem.

### Checkpoint 2 — Full-invariant operational leading literal

**Declarations:** `Env.SimInvariant.freshSymbolic_head` and
`freshSymbolic_head_simWithSymbols` in the new module.
**Status:** proved; MCP actual-file diagnostics `success:true`, no items.

**Exact operational proof:**
```lean
  obtain ⟨t, σ', ht, hi, he, hsource, hstep, htarget⟩ :=
    DirectReorg.freshSymbolic_headWithSymbols D Δ Γ x lv Ω hinj hs
  exact ⟨_, .single hstep, hinv.freshSymbolic_head ht, σ', hi, htarget⟩
```

The auxiliary `freshSymbolic_head_wellFormed` rebuilds every WF field using
same-path physical reads. Old loan/borrow/conditional roots are unchanged.
`PlaceEval.mapEnv id` retains each shared-borrow witness. Fresh internal `t`
and physical-symbol inclusion rule out cross-tail new/old agreement conflicts;
new/new copies trivially agree. No loan-free insertion admission is used.
Anonymous droppability follows because the changed binder is named;
outer-frozen transport uses the actual root write; cycle containment uses
`Env.ClosedCycles.envWrite`; zero-distance acyclicity uses
`Env.BorrowBound.write` and `acyclic_of_origin`.

**Restrictions:** currently a leading named literal only. Arbitrary hidden tail,
source injective map need not be surjective, only visible target freshness.
This is an intermediate, not the requested general-place completion.
**Saved:** yes. **Next:** general mutable-place preservation/realization;
independently audit axiom closure before final claims.

### Checkpoint 3 — General mutable-write/read infrastructure

**Declarations:** private `MutRead.replace`, `Write.leaf_read_origin`,
`Write.mut_leaf_read_back`. **Status:** all proved, clean actual-file MCP.
`replace` constructively produces a physical write, a mutable readback and an
inverse physical write, including tuple/ADT index restoration. The two read
lemmas use prefix comparison: descendants of an atomic replacement are the
replacement itself; proper ancestors are classified by
`ancestor_descendable`/`write_out_descendable`; disjoint reads are unchanged.
Thus all non-descendable loan/borrow/conditional roots are preserved exactly,
while mutable-borrow and pending-reserved-loan current payloads need dedicated
header-preserving extraction.

**Reusable code:**
```lean
obtain ⟨before, after, hbefore, hinner, houter⟩ := hw.split
have he := houter.readback.det hread
subst after
```
For tuple writes the inverse uses
`rw [List.set_set, ← he, List.set_getElem_self]`.

**Saved:** yes. **Next:** lift root observers to an environment update and
rebuild the full invariant for the general mutable path.

### Checkpoint 4 — Full invariant for an actual mutable physical place

**Declarations:** private `freshSymbolic_write_wellFormed` and
`freshSymbolic_place_invariant`. **Status:** proved, clean actual-file MCP.

The latter takes the source full invariant, actual mutable `Place`, the
`UnfoldedPath`/`MutablePath` certificates provided by BC access reflection,
the absence of `.bot` in the reflected BC path, and freshness of internal `t`.
It constructs an actual `EnvWrite` and the full resulting simulation invariant.
These certificates will be derived internally in the final general theorem,
not imposed as stronger source hypotheses.

**Key invariant argument:** only mutable-borrow current payloads and pending
reserved-loan current payloads may change among linkage endpoints.
`Write.leaf_mutBorrow_back` / `Write.leaf_resLoan_back` preserve all their
header fields with existential current payloads. Other linkage endpoints,
shared-loan payloads and conditional roots retain exact same-path reads.
`update_read_family` and its forward counterpart lift these observations.
The proof explicitly reconstructs all linkage, uniqueness and physical
agreement fields; no retarget/shared-view admission is used.

**Exact final construction:**
```lean
obtain ⟨out, hw, hm', hb⟩ := (hm root hl).replace (new := .symbolic t lv)
have hew : EnvWrite Ω π (.symbolic t lv) (Ω.update π.pos out) :=
  .base hl hw rfl
```
Anonymous droppability uses `Place.findVarPos_of_closed` and
`Env.binder_of_findVarPos` to prove that the only changed root is named.
Other frozen invariant fields use the real physical write.

**Saved:** yes. **Next:** remove the source namespace by a left inverse,
reflect the BC literal access, derive exact BC write conversion, and connect
the constructed write to the approved `DirectReorg.freshSymbolic`.

### Checkpoint 5 — Exact arbitrary-namespace physical write conversion

**Declarations:** private `MutRead.write_toBCWithSymbols`,
`envWrite_toBCWithSymbols`. **Status:** proved; actual-file MCP clean.
These prove equality with a genuine BC `Write`/`EnvWrite` target, not merely
endpoint support algebra. The value proof follows the explicit mutable path,
including transparent fake loans, pending reserved current payloads, tuples,
boxes, mutable borrows and unfolded ADTs. No conditional source/place
projection is invented. The `.bot` case is excluded by the reflected BC path.
Layouts in ADT annotations remain literally unchanged.

The environment proof resolves the same named binding via the original
`Env.toBC_resolve` after `findVarPos_substSymbols` and `lookup_substSymbols`.
It reuses `bindingsToBC_update` at the identity view, then maps the actual
result namespace over both binding lists, using the newly proved root
conversion. No need to import the currently unowned legacy `Paths/Write.lean`.

**Saved:** yes. **Next:** literal inversion under source WF, source map
left-inverse transport, then assemble the full requested theorem.

### Checkpoint 6 — GENERAL operational FreshSymbolic proved

**Declaration:** `BorrowCheck.LLBCA.freshSymbolic_simWithSymbols`.
**Status:** proved with exactly the requested hypotheses: full source invariant,
injective source map, genuine mutable BC `EnvAccess` to a bare literal type,
external name fresh in the visible BC environment, and a genuine BC
`EnvWrite` of that symbolic literal.

Conclusion is the frozen `ReorgSimWithSymbols`: real LLBCα `Reorg`, the
entire frozen result `Env.SimInvariant`, and exact requested BC target under
one injective result map. No extra source restriction, hidden-image freshness,
surjectivity, Δ/context/code/runtime renaming or alternate target environment.

**Verification:** actual-file MCP diagnostics clean;
`lean_verify` on `BorrowCheck.LLBCA.freshSymbolic_simWithSymbols` reports
exactly `[propext, Classical.choice, Quot.sound]`, no warnings.

**Exact assembly:**
```lean
exact ⟨Ω', .single (.freshSymbolic ht hp hw rfl), hinv', σ', hi,
  envWrite_toBCWithSymbols (hp.findVarPos_of_closed hinv.closedCycles)
    hacc' hw hwrite' hm hu⟩
```
`access_of_namespace` uses a left inverse only (never a right inverse) to
recover the underlying literal access; `literal_of_mutable_image` rules out
hidden/metadata-only false literal witnesses using the actual physical read,
WF and cycle closure. All those dependencies are included in the clean
headline axiom closure.

**Saved:** yes. **Next:** persistent positive operational regression exercising
nonempty visible support, hidden-ID collision, nonsurjective source map; public
aggregator import; all-owned-constant axiom audit; final targeted build/timing
and frozen-source validations; hand off for independent review.

### Checkpoint 7 — Full operational collision regression and default import

**Status at 2026-09-30 08:35 UTC**

**Declarations:** private `namespaceRegressionEnv`, `namespaceRegression_read`,
`namespaceRegression_invariant`; public
`BorrowCheck.LLBCA.freshSymbolic_namespace_regression`.
**Status:** proved; full new-module MCP diagnostics `success:true`, no items.

The persistent regression uses:
```text
Ω = [
  x ↦ box(literal true, transparent=true),
  visible ↦ symbolic 1 (true, transparent=false),
  frame,
  anonymous ↦ symbolic 0 (true, transparent=false)
]
σ(n) = n + 1
```
The actual mutable place is `*x`, not a leading-literal fixture. The old
visible support is exactly `{2}`. Requested BC symbol `1` equals the hidden
internal symbol `0`'s source image, and σ is proved nonsurjective. The theorem
includes the full source invariant, a genuine BC DirectReorg.FreshSymbolic,
and the full-invariant operational `ReorgSimWithSymbols` target at the exact
two-binding result. Hidden frame/payloads are preserved by the constructive
write used by the general proof.

Added the sole allowed line to `LLBCA/Proofs.lean`: the public import of
`Sim.Reorg.NamespaceFreshSymbolic`.

**Saved:** yes. **Next:** final targeted build/benchmarks, all module constants
axiom scan, freeze/hygiene checks, independent-review handoff.

### Checkpoint 8 — Final validation and independent-review handoff

**Status at 2026-09-30 08:35 UTC**

**Task status:** implementation complete, ready for independent review.
No nested agents were launched. No full namespace statement/block/call
integration is claimed.

**Proved headline:** `BorrowCheck.LLBCA.freshSymbolic_simWithSymbols`, at
`lean/BorrowCheck/LLBCA/Proofs/Sim/Reorg/NamespaceFreshSymbolic.lean`.
There are no additional restrictions beyond the intended source full invariant,
injective σ, mutable literal access, visible external freshness, and actual BC
write. Result is the unchanged frozen target: actual `Reorg`, full resulting
`Env.SimInvariant`, one injective σ′, and exact BC target equality.
The leading-head full-invariant lemma and the nested-place collision regression
are also proved.

**Validation:**

- Whole new-module actual-file MCP: `success:true`, no diagnostics.
- `lean_verify` on both general theorem and regression:
  `[propext, Classical.choice, Quot.sound]`; no warnings.
- Complete module-ownership-based `Lean.collectAxioms` audit:
  **49/49 constants standard-axiom-only**, including private and generated
  companions. **Zero direct or indirect admissions.**
- Final targeted build:
  `cd lean && lake build BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic`
  passed, 837 jobs, **2.4s target elaboration**, **4.50s whole command**.
- Independent final per-file benchmark:
  `cd lean && lake env lean BorrowCheck/LLBCA/Proofs/Sim/Reorg/NamespaceFreshSymbolic.lean`
  passed with no output, **3.74s wall**, 2.90s user, 1.30s system.
  Thus the entire file, and a fortiori each proof, is below 60s.
- All **73/73 frozen hashes** still match; all **23/23 protected declarations**
  match. No baseline manifest changed.
- Exact default import chain verified:
  `BorrowCheck → BorrowCheck.LLBCA → BorrowCheck.LLBCA.Proofs →
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic`.
  No unrelated full/default build was run.
- `git diff --check` and direct new-module trailing-whitespace check pass.
  Source contains no `sorry`, `axiom`, `native_decide`, `unsafe`, tactic
  broadcasting, suppression/options, or TODO admissions.

The targeted build replayed inherited admission warnings in BC/Subtyping,
Sim/Core/Helpers, Typing/SharedViewPreservation and RetargetSharedUnique.
The exhaustive 49-constant audit establishes that none taints this module.

**Reproducible axiom scan** (used in the owned scratch, now removed):
```lean
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
import Lean
open Lean in
run_meta do
  let env ← getEnv
  let target := `BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut failures : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == target then
        checked := checked + 1
        let axioms ← collectAxioms name
        let bad := axioms.filter (fun a => !allowed.contains a)
        if !bad.isEmpty then
          failures := failures + 1
          logError m!"NONSTANDARD {name}: {bad}"
  logInfo m!"NamespaceFreshSymbolic: {checked} owned constants; {failures} nonstandard closures"
  if checked == 0 then
    throwError "No owned constants found"
```

**Persistent files / deltas:** new proof module **+1289/−0**; aggregator
**+1/−0**; new incremental report (this file). The worker performed no
staging/commits/pushes and no index operations. Final status includes preexisting
or concurrently owner-staged entries (`MM` aggregator, `AM` new module);
they were preserved, not reset. Optional scratch was the only removed file.

**Next supervisor action:** independent full review of the owned proof module,
its sole public-import change, and this report. Do not relaunch a proof writer
against this scope concurrently with that review.

### Workflow update — Owner defers review to campaign end

**Status at 2026-09-30 08:35 UTC**

The owner explicitly waived per-batch independent reviews after this batch's
completion. This supersedes the review-gate instructions above: the bounded
FreshSymbolic assignment is complete and does not await a batch review.
The supervisor may hand off directly to the next sole proof writer; one
independent review will take place at campaign end. All proof/axiom/build/freeze
validation results above remain applicable. No additional Lean edits were made.
