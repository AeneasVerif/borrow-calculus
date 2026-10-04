# Twenty-first symbolic build frontier

**Status at 2026-10-01 08:09 UTC**

Agent: `ad489502-1385-4607-9fbc-b999e4ea9fc6`. Ownership handshake received.
Sole proof writer; no staging, commits, global builds, nested agents, or reviewers.

Owned production:
- `lean/BorrowCheck/LLBC/Proofs/Sim/CodeOperands.lean`
- `lean/BorrowCheck/LLBC/Proofs/Sim/WeakLoanViews.lean`
- `lean/BorrowCheck/LLBCA/Proofs/Sim/Refinement/Cyclic/CyclicBaseRefinement.lean`
- `lean/BorrowCheck/LLBCA/Proofs/Sim/Call/Body/Statements/BodyNestedCall.lean`

All four were unmodified relative to HEAD at entry: +0/−0 each.
Read all four required skills, the full checkpoint-twenty-one build log, all four
source files, and reproduced their diagnostics through MCP. No unknown-empty
diagnostic verdict has been called success.

### 1 — Baseline and meaning ledger

**Context:** The four actual build roots.

**Finding:**
- `CodeOperands`: missing `EvalOp.literalValue`; the literal-specific helper's
  unqualified `Literal` binder now resolves to the annotation record, whereas
  `git show HEAD:lean/BorrowCheck/LLBCA/Env.lean` line 19 proves the original
  domain was exactly `abbrev Literal := BC.Literal.Val`. Preserve the raw domain
  explicitly and reconstruct its old opaque `.lit ⟨false, lv⟩` representation.
  This is a representation migration, not a byte-identical header.
- `WeakLoanViews`: `Value.mutLoanView` is actually a **public auxiliary
  observation**, not a private predicate or maintained invariant. It records the
  ordinary mutable loan ID/future type reachable along a branch-index sequence,
  ignoring physical unary wrappers. Its existing producer `Read.mutLoanView`
  and converse `Value.mutLoanView_read` give the characterization. Preserve
  every old equation; add `symbolic → none` and conditional → actual-payload
  observation. Physical conditional traversal contributes no branch index.
  Consumers `EnvSubtype.mutLoan_origin/target` and the corresponding
  `RootSubtypes` proofs use this characterization, not source-place traversal.
- `CyclicBaseRefinement`: the new physical write case cannot have a fixed
  cyclic-reserved-loan source or a fixed variable output; invert the existing
  constructor equality. The stronger raw/refinement consumers already call
  `Write.refine_cyclicBase_repr`; compilation does not certify them as clean.
- `BodyNestedCall`: `switchSymbolic` is impossible for a fixed call statement,
  by its statement equality. This is not general symbolic switch simulation.

**Next step:** Repair cases top-down using MCP, preserve theorem contracts and
all maintained invariants, then exact module/body/type axiom audit and bounded
target validation.

### Checkpoint 1 — Code operand erasure repaired

**Theorem:** `OperandSimulation.weak_evalOp_code_transfer`,
`EvalOp.literal_code_transfer` in `CodeOperands.lean`.

**Status:** proved on disk; MCP actual-file diagnostics `success: true`, no items.

**Approach:** New `literalValue` case repeats the raw code-observer inversion:
```lean
  | literalValue hop hv hΩ =>
      intro op_l hcode Ω_l hs hEnv
      subst hop; subst hv; subst hΩ
      rw [BC.Operand.subst] at hcode
      have he := Program.operand_erasure_inv hcode
      dsimp at he
      clear hcode
      subst op_l
      exact ⟨_, Ω_l, .lit rfl rfl rfl, .lit rfl rfl, hEnv, EnvEvolution.refl hEnv⟩
```
MCP goal before final tactic was `CodeOpTransfer ... (.lit lit) (.lit
⟨true, lit⟩) Ω`; `lean_multi_attempt` closed it without diagnostics.

The literal-specific raw helper now binds `{lv : BC.Literal.Val}` and its
LLBCα evaluation premise explicitly reconstructs `.lit ⟨false, lv⟩`. Its
raw LLBC output, invariant assumptions, and postconditions are unchanged;
the actual generic transfer above handles *both* transparency cases.
No new admission. Axiom provenance remains to be audited.

**Dead ends:** none. **File saved to disk:** yes.
**Next step:** physical weak mutable-loan observation cases.

### Checkpoint 2 — Mutable-loan observation and transport repaired

**Theorems:** `Read.mutLoanView`, `Value.mutLoanView_read`,
`Subtype.mutLoanView_eq`, `EnvSubtype.mutLoan_origin/target`.

**Status:** complete actual-file MCP diagnostics `success: true`, no items.

**Representation ledger:** All existing `Value.mutLoanView` equations retained.
Only new constructors added: `.symbolic .. => none`; `.ifThenElse _ _ u _ =>
u.mutLoanView Q`. Its doc comment now explicitly says physical conditional
payloads. Both original characterization directions now cover those equations:
```lean
  | ifThenElse s b u t =>
      simp only [mutLoanView] at h
      obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read (v := u) h
      exact ⟨.ifThenElse :: P, vis, α₀, α, ts, .ifThenElse rfl rfl hr, hP⟩
```
MCP goal was existential physical read with unchanged `P.branches = Q`;
`multi_attempt` certified the displayed exact tactic. The forward read proof
uses the same named `ifThenElse` branch and equation rewrites as other unary
physical steps. Symbolic values have no ordinary mutable-loan observations.

Subtype recursor: literal/symbolic rules reduce to `simp only
[Value.mutLoanView]`; both conditional rules use `simpa only
[Value.mutLoanView] using ih Q`. New Forgettable motives remain `True` and
are explicitly named with the existing non-substantive cases.
Both original environment transport consumers compile unchanged.

**Dead end:** `rfl` and `exact ih Q` do not unfold the well-founded recursive
observation definition; use its equations, as above. An attempted
`remove_invImage_assumptions` in the *definition's* termination proof warned
that it does nothing and was removed. The recursive read proof's termination
context does use it; the converse already had it. No actionable warnings remain.

**File saved to disk:** yes. **Next step:** cyclic fixed-constructor inversions.

### Checkpoint 3 — Cyclic refinement constructor inversions

**Theorems:** `EnvWrite.refine_cyclicBase_images`,
`EnvWrite.refine_cyclicBase` in `CyclicBaseRefinement.lean`.

**Status:** MCP actual-file diagnostics `success: true`, no items. No new
admissions or changed signatures.

**Exact repairs:**
```lean
        | ifThenElse hv hp ho hi =>
            cases hv
```
in the image proof, where the actual MCP context contains
`hv : Value.cyclicResLoan ... = Value.ifThenElse ...`, and
```lean
            | ifThenElse hv hp ho hi =>
                cases ho
```
in the support proof's `hsourceVar`, where the output must be `.var name w`.
`multi_attempt` certified the first inversion. These are genuinely excluded
cases under existing fixed-source/output contracts; no source-place conditional
traversal was added.

The raw and supported refinement proofs still invoke the external
`Write.refine_cyclicBase_repr`, whose admitted conditional case is documented in
`CyclicBaseConstruction.lean` and formally refuted in the prior frontier's test.
This is an inherited-dependency warning, not a counterexample to the stronger
environment theorem. Exact closure audit pending.

**File saved to disk:** yes. **Next step:** nested-call inversion.

### Checkpoint 4 — Nested-call substitution repaired

**Theorem:** `Call.evalCall_subst` in `BodyNestedCall.lean`.
**Status:** MCP actual-file diagnostics `success: true`, no items.

**Exact tactic:** `| switchSymbolic he => cases he`.
MCP shows `he : BC.Statement.call p f αs τs ops =
BC.Statement.switch p' [(bool true, b_true), (bool false, b_false)] none`.
`multi_attempt` closes this constructor contradiction. No change to switching
rules or the theorem's full call-substitution and source-well-formedness
postcondition. No new admission. **File saved to disk:** yes.

All four baseline roots now have clean actual-file MCP diagnostics.
Next: one final four-target build, separate whole-file timing, frozen-file and
invariant checks, and exact loaded-body/type module axiom audit. No global
build or additional frontier work.

### Checkpoint 5 — Bounded build passed; initial exact audit incomplete

**Status at 2026-10-01 08:06 UTC**

One final **four-target** build passed in 5.887s wall / 6.987s user / 4.220s
system. No global build was run. Independent whole-file timing:

| File | wall | user | system |
|---|---:|---:|---:|
| CodeOperands | 4.092 | 1.961 | 1.314 |
| WeakLoanViews | 4.924 | 3.128 | 1.288 |
| CyclicBaseRefinement | 3.211 | 0.944 | 1.266 |
| BodyNestedCall | 3.411 | 1.074 | 1.318 |

All exit 0, under 60s, empty file-check logs. `python` was absent; using the
already-installed `python3` resolved the runner invocation before any build.
Reproducible scripts/logs use the `symbolic-twenty-first-` prefix in session
files, including `run-symbolic-twenty-first-validation.py`.

The initial audit enumerated exact module-owned constants (including generated
and private declarations): CodeOperands 22/22 clean, WeakLoanViews 110/110
clean, BodyNestedCall 8/8 clean, CyclicBaseRefinement 1/3 clean.
It **correctly rejected completion** due to unloaded tainted body
`EnvWrite.refine_cyclicBase_pairs`. Added its exact defining module via
`import all`; rerun next. The two tainted root bodies are raw and supported
cyclic-base refinement, not the image theorem. No new direct admissions.

Production delta: CodeOperands +11/−2, WeakLoanViews +36/−7,
CyclicBaseRefinement +4/−0, BodyNestedCall +1/−0.
**Saved:** all production and report on disk; audit scratch retained until
complete artifact backup and cleanup.

### Checkpoint 6 — Complete loaded-body/type audit and preservation checks

**Status:** passed. Audit round 2: exit 0, wall 19.157s / user 16.660s /
system 1.388s. No unloaded tainted bodies and no unidentified origins remain.

| Exact owned module | all public/private/generated | standard-only | inherited-tainted | new-direct |
|---|---:|---:|---:|---:|
| CodeOperands | 22 | 22 | 0 | 0 |
| WeakLoanViews | 110 | 110 | 0 | 0 |
| CyclicBaseRefinement | 3 | 1 | 2 | 0 |
| BodyNestedCall | 8 | 8 | 0 | 0 |
| **Total** | **143** | **141** | **2** | **0** |

Standard axioms are exactly subsets of `propext`, `Classical.choice`,
`Quot.sound`. The complete enumeration and per-root closure are persisted in
`symbolic-twenty-first-axioms.log`; the exact `Lean.collectAxioms` checker is
`symbolic-twenty-first-audit.lean`. The checker enumerates by
`env.getModuleIdxFor?`, with `import all` and non-exporting environment, then
walks every tainted root's loaded **BODY and TYPE** constants and rejects missing
entries/unloaded tainted bodies. It explicitly finds direct `sorryAx` usage in:

1. `BorrowCheck.LLBCA.Write.refine_cyclicBase_repr` —
   `LLBCA/Proofs/Sim/Refinement/Cyclic/CyclicBaseConstruction.lean:50`;
   **body** taint, not type taint. The conditional case cites the prior
   `SymbolicTwentieth.refine_cyclicBase_repr_counterexample`.
2. `BorrowCheck.LLBCA.CyclicRepr.refl._mutual` —
   `LLBCA/Proofs/Sim/Refinement/Cyclic/CyclicViews.lean:38`;
   **body** taint, not type taint, from the unrestricted mutual reflexivity
   group excluding symbolic/conditional constructors.

Both owned inherited consumers (`EnvWrite.refine_cyclicBase_raw`,
`EnvWrite.refine_cyclicBase`) reach **both** direct origins; no other direct
origin appears. Source call tracing:
- raw proof constructs `hrepr` using `hwrite.refine_cyclicBase_repr`, then
  calls `hrepr.toRaw`; tuple/list reflexivity inside the write representation
  proof reaches `CyclicRepr.refl`.
- supported proof likewise constructs `hrepr`, calls
  `hw.refine_cyclicBase_pairs`, and calls `Env.CyclicRepr.update`.
  Pair transport goes through `refine_cyclicBase_envRepr/read`; untouched
  bindings use unrestricted cyclic reflexivity.

These are inherited guarantees with explicit external dependencies, **not**
new direct proofs of the stronger claims and **not** a claim those stronger
statements are false. The actually restricted physical write inversions were
proved directly; there is no new admission and no explosion from an admitted
false lemma plus a counterexample.

Clean headline checks confirmed separately through MCP `lean_verify`:
`weak_evalOp_code_transfer`, `Subtype.mutLoanView_eq`,
`refine_cyclicBase_images`, `Call.evalCall_subst`. All are standard-only;
the image theorem specifically uses only `propext`, `Quot.sound`.
The exact-owned enumeration also validates `code_sequence`,
`literal_code_transfer`, both read/observation characterization directions,
both original environment loan-transport consumers, and private/generated
helpers. MCP results are persisted in `symbolic-twenty-first-mcp-verification.json`.

Preservation checker passed:
- 14 theorem/helper interfaces preserved, with only the explicitly documented
  raw-literal representation migration (opaque source reconstruction).
- All old observation equations identical after removing only the two new
  constructor equations; no protected invariant adjustment.
- Frozen source hashes **72/73**, with *only* acknowledged external
  `doc/Proofs/llbca.typ` mismatch:
  expected `a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c`,
  observed `dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd`.
- All **23/23** protected invariant/support declarations match the existing
  checker, which permits the already-approved zero-count path case.
- No direct `sorry`, `unsafe`, `native_decide`, error/resource-limit hacks, or
  broad semantic tactic broadcasts. All `all_goals` occurrences are confined
  to termination blocks. No actionable warnings or whitespace errors.
- Audit scratch backed up to session artifacts and removed. No new tests were
  necessary (no new admission/counterexample). No other source files changed.

**Handoff:** four actual root files repaired and target build verified; parent
still owns the next **whole-project** build checkpoint, staging, later easiest-
first campaign, and the single final review. No whole-build success is claimed.
No staging/index writes, commits, pushes, reviews, nested agents, or new frontier
work were performed.
