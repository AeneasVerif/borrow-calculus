# Symbolic twentieth build frontier — 2c82eba5-416d-4fe4-8c01-047b403dad1f

**Status at 2026-10-01 07:23 UTC**

Ownership handshake received. Sole writer; exactly the six assigned production
files, this report, optional scratch, and dedicated twentieth counterexample
tests. No staging, commits, global builds, nested agents, or review dispatch.
All operational rules, maintained invariants, and public theorem interfaces
remain frozen. The parent owns staging, whole-project validation, and final review.

## Baseline

All six assigned production files were clean against the index at handoff.
The checkpoint-twenty global log has 51 primary missing-case diagnostics.
Applicable skills loaded: global-rules, lean-proofs, lean-lsp-mcp,
mechanizing-in-lean. MCP schemas discovered; actual-file diagnostics confirmed
the missing `Copy.symbolic`/`Copy.ifThenElse` and `EvalOp.literalValue` cases.

### 1 — Copy and literal substitution tactics established before editing

**Context:** `CopyFraming.copy_mono`, `BodyOperand.evalOp_subst`.

**Finding:** Copy transports its recursive actual payload with the induction
hypothesis and preserves the independent BC alternative-copy derivation.
Singleton literal substitution is definitional only after explicitly unfolding
the equation-compiled `BC.Value.subst`.

**Tactics tested by actual-file MCP multi-attempt:**
```lean
| symbolic hs ht => exact .symbolic hs ht
| ifThenElse hs ht hc hb ih => exact .ifThenElse hs ht ih hb
```
```lean
| literalValue hop hτ he =>
    subst hop; subst hτ; subst he
    intro hw
    refine ⟨?_, ?_, hw⟩
    · simp only [BC.Operand.subst, BC.Value.subst]
      exact .literalValue rfl rfl rfl
    · simp only [BC.Value.WellFormed]
```

**Dead end:** Direct `rfl` and `trivial` without unfolding substitution/WF
fail at the opaque equation-compiled functions; no semantic obstacle.

### 2 — Cyclic representation boundary identified, not yet disposed

**Context:** `CyclicBaseConstruction.Write.refine_cyclicBase_repr`.

**Finding:** The actual frozen `CyclicRepr` in `CheckedCyclicRefinement.lean`
has no symbolic or conditional equation and falls through to `False`.
A physical write below an unresolved conditional is a real rule. Hence this
generic theorem's missing conditional case cannot be reconstructed by adding
a source-place edge or treating a logical branch as a physical head.

**Next step:** Construct an independent, standard-only witness satisfying
all three original premises and negating its full conclusion in the dedicated
LLBCA twentieth test. No admission or protected-definition change yet.

## Auxiliary definition/interface ledger

### Checkpoint 1 — Four production roots repaired

**Status:** proved and saved to disk. Full actual-file MCP diagnostics returned
`success:true`, zero errors/warnings for CopyFraming, BodyOperand,
PendingCurrentPreparation, and WeakSubtypingLinks.

Besides the tactics in entry 1, `SharedSubtypeVT.pending_current` now rejects
the five new source constructors explicitly by `cases hv`; its physical source
is fixed to a reserved-loan head. The weak reserved-borrow origin classifier
has explicit symbolic/conditional value cases, both definitionally `rfl`.
No theorem signature, premise, or conclusion changed.

### 3 — Operand potential missing-domain equation

**Context:** `LLBC/Proofs/Sim/Operands.lean`, `Value.operandNodes`.

**Finding:** Repository-wide exact-name search found all uses in this module:
zero characterization, write accounting, and auxiliary environment evolution
for operand sequencing. This is an annotation-insensitive physical node count,
not a maintained WF/simulation invariant. Physical conditionals must count
their actual child, like all other one-child physical wrappers.

**Authorized faithful repair:** add `.ifThenElse _ _ v _` to the existing
`1 + v.operandNodes` equation. Old constructor equations remain unchanged;
symbolic leaves still count 1. `ElementEvolution`/`EnvEvolution` declarations
remain unchanged. Validation will prove the exact generic write accounting
identity and both strong/weak public transfer consumers, plus a clean explicit
conditional-write regression in the dedicated test if needed.

### Checkpoint 2 — Operand transfer repaired

**Status:** saved to disk; `Operands.lean` actual-file MCP diagnostics
`success:true`, no diagnostics. The same physical read/write induction
closes the conditional accounting case by:
```lean
subst hv; subst hP; subst hout
have hi := ih (hr.after_child rfl) hn
simp only [Value.operandNodes]
omega
```
Both `evalOp_transfer` and `weak_evalOp_transfer` erase `literalValue` to the
real LLBC `.lit` operation and `.lit` value relation, preserving the environment
and its exact evolution certificate. Neither new case uses a WF insertion
oracle. Remaining root at this checkpoint: CyclicBaseConstruction.

### Checkpoint 3 — Complete independent cyclic-representation refutation

**Theorem:** `SymbolicTwentieth.refine_cyclicBase_repr_counterexample`,
`LLBCA/Proofs/Tests/SymbolicTwentiethCounterexamples.lean`.

**Status:** saved; MCP `success:true`, no diagnostics; `lean_verify` reports
exactly `[propext, Classical.choice, Quot.sound]`.

The test is parameterized by arbitrary `D Δ Γ ℓ b₀`. It exhibits source=target:
```lean
.ifThenElse ⟨0⟩ true
  (.cyclicResBorrow ℓ b₀ none (.tuple []) (.tuple []) []) (.tuple [])
```
at `P = [.ifThenElse]`, with `future = old = new = .tuple []`,
`β = none`, `suffix = []`. Physical read is
`.ifThenElse rfl rfl (.base rfl rfl)`, ordinary subtype `.refl rfl`,
physical write `.ifThenElse rfl rfl rfl (.base rfl rfl)`.
The complete `¬ CyclicRepr D Δ Γ source target` is
`by simp only [CyclicRepr, not_false_eq_true]`.
These are EVERY original theorem premise; it has no WF or nonidentity premise.
No admitted production theorem was imported or applied.

**Disposition:** retain the original production theorem statement and all
existing branches; precisely admit only its now-refuted physical conditional
case with a TODO referencing this test. Do not change frozen `CyclicRepr`,
derive arbitrary `False`, or reuse this admission to close unrelated obligations.

## Validation and preservation

### Checkpoint 4 — Six-root frontier converged

**Status at 2026-10-01 07:26 UTC**

All six production roots are saved and MCP-checked. Five report no diagnostics;
CyclicBaseConstruction reports only the one witnessed admission at
`Write.refine_cyclicBase_repr`. No temporary admission was used.

The remaining cyclic conditional cases are proved, independently of that
admission:
* fixed cyclic-reserved-borrow read/write heads reject conditional constructors;
* forgetting recurses through the actual child and retains the BC alternative;
* local WF recurses through the child, uses the actual subtype-back image
  to transport compatibility, and retains the alternative's BC WF;
* equal-image physical writes recurse through the actual child and preserve
  the alternative exactly.

Exact new conditional WF tactic:
```lean
subst_vars
have hr := hread.after_child rfl
have hb := hw.refine_cyclicBase_image hD hr hsource.1 hcf
have hc' := ih hr hsource.1 rfl
exact ⟨hc', hsource.2.1, (hb Γ Α).toCompat hD hc'.toBC |>.trans hsource.2.2⟩
```

**Next step:** one final seven-target production+test build, full per-file
wall/user/system timing, exact-owning-module body/type axiom audit including
private/generated declarations, frozen and interface checks, consumer inventory,
scratch removal. No global build or next frontier.

### Checkpoint 5 — Targeted final build and whole-file timings passed

The single seven-target Lake build succeeded (7.033 s wall / 13.430 user /
6.725 system); it is not a whole-project build. Individual whole-file checks
all succeeded below 60 s:

| File | wall | user | system |
|---|---:|---:|---:|
| CopyFraming | 2.944 | 0.786 | 1.246 |
| BodyOperand | 3.162 | 0.972 | 1.234 |
| PendingCurrentPreparation | 3.053 | 0.997 | 1.238 |
| CyclicBaseConstruction | 3.882 | 2.249 | 1.268 |
| WeakSubtypingLinks | 3.083 | 0.983 | 1.259 |
| Operands | 4.891 | 4.962 | 1.331 |
| LLBCA SymbolicTwentiethCounterexamples | 3.709 | 2.065 | 1.271 |

Reproducer and logs: session files `run-symbolic-twentieth-validation.py`,
`symbolic-twentieth-target-build.log`, individual
`symbolic-twentieth-<basename>.log`, and `symbolic-twentieth-timings.json`.
The initial runner invocation found no `python` alias; rerun with installed
`python3`, without installing any dependency. No Lean invocation ran in that
failed shell command.

### Checkpoint 6 — Exhaustive enumeration established; body audit not yet complete

The audit enumerates 348 exact-owning-module constants including private and
generated declarations: 338 standard-only, 10 tainted. Module counts:
CopyFraming 7/10 clean; BodyOperand 30/30; PendingCurrentPreparation 4/7;
CyclicBaseConstruction 8/10; WeakSubtypingLinks 21/21; Operands 220/222;
counterexample test 48/48.

Rounds 1–3 deliberately failed on unloaded tainted imported bodies; these
failures are **not** accepted as complete origin audits. The scratch auditor
now lists all encountered unloaded bodies before rejecting the run, so their
owning modules can be loaded with `import all` together. Exact partial logs
and timings are retained as `symbolic-twentieth-axioms-round{1,2,3}.log`.
No production source changed during audit. The weak transfer path is clean;
the two tainted operand constants are the older strong `copy_transfer` and
`evalOp_transfer`, pending complete origin tracing.

### Checkpoint 7 — Complete axiom/body/type audit passed

Round 8 succeeds: **348 constants, 338 standard-only, 10 tainted**.
Every owning-module constant, including private and generated names, was
enumerated by `Lean.collectAxioms`. Every tainted root was traversed through
**both loaded bodies and types**, recursively; no missing dependency,
unloaded tainted body, unidentified origin, native decision axiom, or custom
axiom remains. Final audit timing: 29.843 wall / 27.408 user / 1.385 system.
All failed import-loading rounds are retained honestly; none exceeds 60 s.

Reproducible final source: session `symbolic-twentieth-audit.lean`;
runner `run-symbolic-twentieth-audit.py`; full inventory/origins
`symbolic-twentieth-axioms.log` and identical `...-round8.log`.

#### Taint inventory

| Exact owned root (under `BorrowCheck.LLBCA`) | Classification / direct origins |
|---|---|
| `Call.shared_copy_framed` | inherited `Value.sharedCopy` |
| `Call.opCopy_sim_held_framed` | inherited `Value.sharedCopy` and private `placeEval_shared_subtype_aux` |
| `Call.opCopy_sim_held_liftContext` | same inherited pair |
| `Call.SupportedMatchPreparation.source_initial_pullback` | inherited 12 exact origins listed in full audit; constructor observers, reserved initial/current projections, shared access, cyclic reflexivity, shared-subtyping preservation |
| `Call.SupportedMatchPreparation.lift_pending_current` | inherited `CyclicRepr.refl._mutual` and private `SubtypeSteps.sharedSubtype_true` |
| `EnvRead.prepare_pending_current_constructor` | inherited 8 exact origins listed in full audit; no new direct admission |
| private `CyclicReprList.set` in CyclicBaseConstruction | inherited `CyclicRepr.refl._mutual` |
| `Write.refine_cyclicBase_repr` | **new direct witnessed admission**, plus previously inherited `CyclicRepr.refl._mutual` |
| `OperandSimulation.copy_transfer` | inherited `OperandPreservation.copy_preserves` |
| `OperandSimulation.evalOp_transfer` | inherited `OperandPreservation.copy_preserves` |

No inherited claim is declared false merely because it is tainted. No refuted
lemma and counterexample were combined to obtain an unrelated contradiction.

#### Verified actual clean public guarantees

Standard-only axiom results include `Call.copy_mono`, `Call.evalOp_subst`,
`SharedSubtypeVT.pending_current`, every WeakSubtypingLinks declaration,
`Write.refine_cyclicBase_image`, `Write.refine_cyclicBase_forgettable`,
`Write.refine_cyclicBase_wellFormed`, `Write.toBC_eq_of_same`,
`OperandSimulation.write_nodes`, `OperandSimulation.weak_evalOp_transfer`,
`EvalOp.toLLBC`, and `evalOps_toLLBC`. The latter two remain clean actual public
operand headlines, not merely a test prototype. Dedicated counterexample
module: **48/48 constants standard-only**.

#### Actual external source consumers (MCP references checked)

* New admission `Write.refine_cyclicBase_repr`:
  `CyclicBasePairs.lean:32` (`EnvWrite.refine_cyclicBase_read`) and `:86`
  (`EnvWrite.refine_cyclicBase_envRepr`);
  `CyclicBaseRefinement.lean:31` (`EnvWrite.refine_cyclicBase_raw`) and `:140`
  (`EnvWrite.refine_cyclicBase`). These files are outside this batch; source
  consumers are inventoried, **not rebuilt or claimed clean**.
* `Call.opCopy_sim_held_framed`:
  `Call/Framing/Operations/OperandFraming.lean:70`.
* `Call.SupportedMatchPreparation.source_initial_pullback`:
  `Preparation/SharedAccessPreparation.lean:261`.
* `Call.SupportedMatchPreparation.lift_pending_current`:
  `Preparation/SharedAccessPreparation.lean:368`.
* No external source references were returned for `Call.shared_copy_framed`,
  `Call.opCopy_sim_held_liftContext`, `EnvRead.prepare_pending_current_constructor`,
  private `CyclicReprList.set`, `OperandSimulation.copy_transfer`, or
  `OperandSimulation.evalOp_transfer`. Their actual internal consumers are
  visible in the full source and axiom graph; no external use is invented.

The auxiliary potential's consumers were validated by the generic physical
write identity and both strong/weak transfer proofs. Its only source uses are
inside Operands; this missing-domain equation is the **only** non-proof
definition delta. No alias migration, invariant conjunct, rule, or theorem
statement changed.

### Checkpoint 8 — Final preservation checks and handoff

**Status at 2026-10-01 07:57 UTC**

The reproducible `symbolic-twentieth-check.py` passed; its output is retained
in `symbolic-twentieth-checker.log`. All **67 original theorem interfaces**
(including private declarations) are unchanged. All **23 protected
invariant/support definitions** match; all frozen Lean sources match.
Frozen-source result is honestly **72/73**, not 73/73.
Known external drift remains `doc/Proofs/llbca.typ` only:
expected `a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c`,
observed `dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd`.
Nothing was reverted or rebaselined. `git diff --check` passes. Scratch was
removed; the exact audit source is preserved in session files. No LLBC test
or aggregator changes were needed. All eight task files remain unstaged;
the index and unrelated work were untouched.

| Task file | + | − |
|---|---:|---:|
| CopyFraming.lean | 2 | 0 |
| BodyOperand.lean | 7 | 0 |
| PendingCurrentPreparation.lean | 2 | 0 |
| CyclicBaseConstruction.lean | 44 | 3 |
| WeakSubtypingLinks.lean | 1 | 1 |
| Operands.lean | 16 | 2 |
| LLBCA/Proofs/Tests/SymbolicTwentiethCounterexamples.lean | 30 | 0 |
| This report | 314 | 0 |

**Protected decision left to owner:** the unrestricted
`Write.refine_cyclicBase_repr` guarantee is false under frozen `CyclicRepr`;
recovering a genuinely proved general guarantee requires either owner-approved
representation-domain equations or owner-approved theorem restriction.
Neither was made. The one admitted case is justified only by the complete
independent witness, not by inherited taint.

**Stop boundary:** this exact six-root build frontier is cleared with that
explicit false-old-claim disposition. Whole-project success is **not** claimed.
No global build, staging, next-frontier work, broad sorry campaign, or reviewer
dispatch occurred. Parent retains whole-build/staging/order and final review.
