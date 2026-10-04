# Truthful raw literal inversion and immediate consumers

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-30 02:34 UTC

### 1 — Authorized interface migration and baseline

Own only RawRepresentationPaths, RawRepresentationEnv, RawRepresentationWrites
under LLBCA/Proofs, plus this report and removable scratch. User explicitly
authorizes replacing the old false literal inversion arms by existential
transparency with the same concrete BC.Literal.Val. Preserve both names and
all nonliteral arms; frozen EqModComp and invariants stay exact.

Before edits: all73 current frozen hashes match; protected validator passes
all23 definitions. Complete source closure excludes the eight pending
low-level/reserved roots and four admitted extraction roots.
Starting source SHA256:
- Paths: `acdc5a3c69f68ca27e6b7176876f6f6fb1c07191c4e43c08d8a5d6ca991b7bd5`
- Env: `d467eaad0cc36a2a3f081b6c73fb8c0793933062444cf17194d17762c10eaab9`
- Writes: `d8bf5e9903d785b1db9b504e53ad6703867decb3ad1137ac1794978d80f6a4f0`

No prior report will change; its negative wrapper-equality example remains
historical evidence. No nested agents or git mutations. Report saved before
source edits.

### Checkpoint 1 — Both inversion admissions eliminated

RawRepresentationPaths passes full-file MCP without any warning/admission.
Exact new arms:
```lean
-- invert, matching source v
| .lit l => ∃ transparent', w = .lit ⟨transparent', l.lit⟩
-- invert_back, matching target w
| .lit l => ∃ transparent, v = .lit ⟨transparent, l.lit⟩
```
Frozen EqModComp-Lit supplies precisely these witnesses:
```lean
| lit hv hw => subst v; exact ⟨_, hw⟩
| lit hv hw => subst w; exact ⟨_, hv⟩
```
Same concrete literal is preserved, including its bool/u32/i32 constructor
and value. Only the transparency bit is existential. All nonliteral arms,
symbolic ID/literal relation, and conditional ID/bit/child/alternative
compatibility premises remain unchanged. Removed both obsolete TODO+sorry
branches; docstring now states the truthful guarantee. Source saved.

### Checkpoint 2 — Immediate consumers

RawRepresentationEnv validates **unchanged**. Both whole-file MCP responses
were empty/unsuccessful and treated as UNKNOWN; after the prescribed retry,
`lake env lean BorrowCheck/LLBCA/Proofs/RawRepresentationEnv.lean` exited0,
no diagnostics. Its16 inversion uses are all preserved nonliteral arms, so no
consumer interface adjustment or invariant reconstruction is needed.

RawRepresentationWrites adds only:
```lean
| symbolic s lv => exact .symbolic rfl rfl (.lit rfl rfl)
| ifThenElse s b v τ =>
    exact .ifThenElse rfl rfl (EqModComp.refl_weak hw.1) (.refl rfl)
```
to weak reflexivity, and the conditional write case:
```lean
| ifThenElse hv hP hout h ih =>
    subst hv; subst hP; subst hout
    exact .ifThenElse rfl rfl (ih hw.1 (hr.after_child rfl) hnew) (.refl rfl)
```
The write keeps ID, bit, and alternative annotation exactly; only actual payload
EqModComp changes. No spec or theorem statement changes here. Whole-file MCP
passes without diagnostics/admissions. Sources saved; final three-root build,
timings, positive inversion regression and complete axiom scan next.

### Checkpoint 3 — Build and complete clean axiom audit

Final targeted3-module build passed **759 jobs in5.084s**. Its only warning
replays the old unused private BC `box_right_peel`; no owned theorem depends
on it. Individual checks exit0 without diagnostics:

| Module | Seconds | Audited constants |
|---|---:|---:|
| RawRepresentationPaths | 3.278 | 13 |
| RawRepresentationEnv | 3.168 | 12 |
| RawRepresentationWrites | 4.361 | 11 |

Reserved scratch actual-file MCP iterated every environment constant defined
by the three modules (including private/compiler helpers), then called
`Lean.collectAxioms`. Exact result:
```text
Audited 36 constants; sorryAx dependents: []
Other nonstandard axioms: []
Excluded imported modules: []
```
All36 constants are standard-only, with **zero direct or transitive admission
dependencies**. The imported-module exclusion check includes all eight pending
low-level/reserved roots and all four old conditional extraction modules.

Both inversions, `read`, `read_back`, `childAt`, `ids`,
`Env.ClosedCycles.raw_repr`, and `Write.raw_repr` use only
`[propext, Quot.sound]`. `Env.WeakWellFormed.raw_repr` additionally uses
`Classical.choice`. Separate `lean_verify` calls for both inversions confirm
their axioms and no source warnings.

### Checkpoint 4 — Positive inversion and concrete-agreement regressions

Actual-file MCP verified the following for *every* concrete BC literal.
Both witnesses use only `[propext, Quot.sound]`:
```lean
theorem differingTransparencyInversion (D : BC.DeclCtx) (lit : BC.Literal.Val) :
    (∃ transparent', (Value.lit ⟨false, lit⟩) = .lit ⟨transparent', lit⟩) ∧
    (∃ transparent, (Value.lit ⟨true, lit⟩) = .lit ⟨transparent, lit⟩) := by
  have h : EqModComp D (.lit ⟨true, lit⟩) (.lit ⟨false, lit⟩) := .lit rfl rfl
  exact ⟨h.invert, h.invert_back⟩

theorem literalConcreteAgreement {D : BC.DeclCtx} {lv lv' : Literal}
    (h : EqModComp D (.lit lv) (.lit lv')) : lv.lit = lv'.lit := by
  obtain ⟨transparent', he⟩ := h.invert
  cases he
  rfl
```
The new interface handles the old counterexample positively while retaining
exact runtime literal equality. No obsolete false statement is left admitted.
Sources and scratch saved; final integrity/delta inspection and scratch removal
remain.

### Final handoff — 2026-09-30 02:37 UTC

All3 registered targets converge. Both public auxiliary inversions are proved
without sorryAx; all36 owned constants are standard-only. No true consumer
requires admitted support, and no new mathematical blocker was found.

| File | Assignment additions | Assignment deletions |
|---|---:|---:|
| RawRepresentationPaths.lean | 9 | 14 |
| RawRepresentationEnv.lean | 0 | 0 |
| RawRepresentationWrites.lean | 6 | 0 |
| **Total** | **15** | **14** |

These are assignment-local deltas, not cumulative campaign git diffs. The
Paths baseline was reconstructed in memory from just the documented interface/
proof/docstring changes and its SHA verified against the starting hash above;
this confirms every nonliteral arm and all other file contents are unchanged.
Env is byte-identical to its starting hash. Writes has only six new proof-case
lines. All diffs were inspected; scoped whitespace checks pass.

Final freeze: **73/73** current whole-byte hashes match approved presentation
exceptions; **23/23** protected declarations validate, including the approved
zero-count case. Manifests and all protected sources remain untouched.
Both source and compiled import exclusion scans pass. No pending low-level/
reserved module or admitted extraction helper is consumed.

Build759 jobs,5.084s; individual maximum4.361s. Positive differing-transparency
and exact concrete-agreement regressions passed MCP and axiom checks; their
code is retained above. Scratch removed. No rules/invariants, prior reports,
skills, reference, generated documents, index/history, or out-of-scope sources
were edited. No full-repository claim; stop at the requested three-module
boundary, ready for independent review.
