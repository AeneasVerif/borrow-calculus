# Symbolic environment theorem and raw-representation repair

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-30 02:04 UTC

Owned: the ten supervisor-listed graph/environment/raw/ToCompat modules;
Invariant.lean ownership is theorem bodies only. All non-theorem
invariant/support declarations are protected, with the sole authorized
`PathElem.derefCount .ifThenElse = 0` extension. No nested agents or git mutation.

### 1 — Baseline freeze and isolation

The supplied validator confirms all **23 protected definitions** unchanged
(11 Invariant, 4 LocalCycles, 8 BorrowGraph). All **73** current whole-byte
hashes match approved presentation exceptions at start. Complete source
closure excludes all13 pending typing prerequisites and all four extraction
helper modules.

After theorem repair, the one permitted whole-byte mismatch is Invariant.lean;
its protected definitions must still validate exactly. No manifest will be
modified. Work graph count → environment theorem infrastructure → raw
representation/ToCompat. Report saved; no source edits yet.

### Checkpoint 1 — Protected graph and invariant prerequisites

BorrowGraph/Defs adds exactly the allowed `.ifThenElse => 0` count case,
without changing any old case, graph rule, or acyclicity predicate.
Invariant.lean has only four theorem-body lines added:
```lean
symbolicAgreement := h.symbolicAgreement
symbolicConditionalAgreement := h.symbolicConditionalAgreement
```
in mode weakening, plus explicit symbolic/conditional cases in the two
loan/borrow-ID inversion proofs. Mode weakening keeps the same environment,
so projecting both frozen agreement fields is sufficient.

Both complete files pass MCP without diagnostics. Immediately reran the
supplied protection validator: all23 declarations still match, including both
symbol agreement fields; only the approved zero-count observer exception.
Sources saved. No admissions.

### Checkpoint 2 — Local cycle preservation

LocalCycles.lean passes whole-file MCP, no diagnostics/admissions. Its four
frozen predicates are untouched. All explicit path-element splits include
the conditional step; old wrapper children cannot use it. Added two proved
auxiliary theorems, `Value.ClosedCycles.symbolic` (no physical children) and
`Value.ClosedCycles.ifThenElse` (actual payload only). The latter uses:
```lean
refine .of_children trivial ?_
intro e c hc
cases e with
| ifThenElse =>
    simp only [Value.childAt, Option.some.injEq] at hc
    exact hc ▸ h
| var | deref | loan | cycle | bot | field i => simp [Value.childAt] at hc
```
`Read.no_cycle_of_safe`, `Value.ClosedCycles.write`, and
`Subtype.closedCycles` now cover conditionals. Congruence and elimination
descend with `h.child (e := .ifThenElse) trivial rfl`; only congruence rebuilds
the wrapper. Literal widening/symbolic elimination yield closed literals;
symbolic congruence yields a closed symbolic leaf. No physical traversal of
alternative BC annotations is invented. Source saved.

### Checkpoint 3 — Strong-to-weak and raw compatibility

EnvLemmas remains unchanged: two empty unsuccessful MCP responses were treated
as UNKNOWN; the prescribed definitive `lake env lean .../EnvLemmas.lean`
fallback exited0 without diagnostics. StrongToWeak adds only symbolic True
and conditional `⟨h.1.weak hD, h.2⟩`; whole-file MCP passes.

RawRepresentation's unchanged theorem is **true**: it requires compatibility,
not equality of BC images. The old `.refl rfl` literal proof was wrong for
different transparency flags. Added private `repr_literal_compat`, with the
four Bool cases discharged by reflexivity, `Compat.literalValue`, and its
symmetry; `repr_literal_image` inverts literal EqModComp and rejects every
other explicit source head. Symbolic compatibility sandwiches the literal
compatibility between the two primitive symbolic layout erasures.

Conditional representation transports actual WeakWF recursively, alternative
WF by compatibility, and cross-branch compatibility by
`hchild.symm.trans (hw.2.2.trans hc)`. `Compat.ofShape` then handles the true
actual-left and false alternative-left orientations explicitly.

Dead ends/errors resolved:
- `Value.toBC` needed `simp only [Value.toBC]`; merely specifying the literal
  helper's parameters did not unfold its well-founded conversion.
- Conditional `simp only` needed `Bool.false_eq_true`/`↓reduceIte` explicitly.
- Recursing on the symbolic literal premise left a generated termination goal
  `1 + sizeOf v_lit < sizeOf v` (source equality available but not automatically
  consumed). Replaced that unnecessary recursive call with the direct
  literal inversion helper; no termination handler, measure change, or
  invImage simplification was introduced.

All RawRepresentation declarations now pass actual-file MCP without
diagnostics or admissions. Sources/report saved.

### Blocker 1 — Exact wrapped-literal runtime inversion is false

RawRepresentationPaths contains two false old literal branches:
`EqModComp.invert`: `match v with | .lit l => w = .lit l | ...`;
`EqModComp.invert_back`: `match w with | .lit l => v = .lit l | ...`.
Here `l` now includes transparency. Frozen EqModComp-Lit preserves the
concrete literal but permits both transparency flags independently.

Independently verified in the reserved scratch, importing definitions only:
```lean
theorem transparentLiteralInversionCounterexample (D : BC.DeclCtx) :
    EqModComp D (.lit ⟨true, .bool true⟩) (.lit ⟨false, .bool true⟩) ∧
    (Value.lit ⟨false, .bool true⟩) ≠ .lit ⟨true, .bool true⟩ ∧
    (Value.lit ⟨true, .bool true⟩) ≠ .lit ⟨false, .bool true⟩ := by
  refine ⟨.lit rfl rfl, ?_, ?_⟩
  · intro h
    cases h
  · intro h
    cases h
```
Actual scratch MCP passes; `#print axioms` reports only `[propext, Quot.sound]`.
Thus the missing condition is equality of transparency flags, not any
well-formedness or lifetime premise. We will retain the false literal arms,
mark precisely those branches TODO+sorry, add faithful symbolic/conditional
inversion arms for the new datatype, and not consume these false lemmas to
prove the independent physical-read results. This is not a reason to alter
EqModComp. Source counterexample and report saved.

### Checkpoint 4 — Raw physical paths, with isolated inversion admissions

RawRepresentationPaths now elaborates via actual-file MCP; the only warnings
are the two precisely documented inversion admissions. Old theorem arms are
unchanged, including their false literal equality. New symbolic arms preserve
the same ID and a literal EqModComp premise; new conditional arms preserve ID,
bit, actual-child EqModComp, and alternative BC compatibility.

`EqModComp.ids`, `childAt`, `read`, and `read_back` are proved independently:
symbolic leaves have no IDs/children; conditional physical childAt is
`Option.Rel.some hr` only at `.ifThenElse`. The two read proofs continue to
use childAt, not either admitted inversion. All old wrapper impossible
conditional path cases are explicit. File/report saved; complete taint scan
will check this isolation mechanically at final validation.

### Checkpoint 5 — Annotated subtyping WeakWF and compatibility

Typing/SubtypeWeak.lean passes whole-file MCP, no diagnostics/admissions.
`Subtype.weak_compat` gains literal widening, symbolic elimination/congruence,
conditional congruence/elimination, and the two trivial forgettability motive
cases. Congruence threads both actual and alternative consistency as in raw
representation; elimination uses *both* compatibility premises:
```lean
cases b with
| false =>
    simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
    exact .ifThenElse rfl hc hchild
| true =>
    simp only [Value.toBC, ↓reduceIte]
    exact .ifThenElse rfl hchild hc
```
No invariant, theorem statement, import, or normalization oracle changed.
Saved source; the admitted raw inversion lemmas are not in this import chain.

### Checkpoint 6 — Shared compatibility prerequisites

Typing/ToCompat.lean now passes full-file MCP with no diagnostics/admissions.
Literal shape uses the new BC shared-subtyping premise's `toShape` rather
than image equality. Symbolic erasure/congruence use the literal shape IH;
conditional shape uses actual-left when true and alternative-left when false.

`SharedSubtypeVT.wellFormed` transports both branch WF proofs. The true case
proves cross-branch shape with
```lean
(hi.toBC_shape hwf.1).symm.trans (hwf.2.2.toShape.trans ht.toShape)
```
and the false case with
```lean
ht.toShape.symm.trans (hwf.2.2.toShape.symm.trans (hi.toBC_shape hwf.1))
```
before `Compat.ofShape`. Conditional elimination returns the actual child's
target-WF IH. `simp only [BC.Value.WellFormed]` is required before treating
the well-founded observer's literal/symbolic targets as True or its
conditional target as a conjunction; bare `trivial` did not unfold it.

Sources saved. A repeat protected-definition check still passes all23.
Shape remains untouched; first MCP response is UNKNOWN, retry pending.
Next: final targeted10-module build, individual timings and complete axiom/
import audits. No new semantic definitions or imports were needed.

### Checkpoint 7 — Final build, timings, complete compiled axiom audit

Both unchanged files EnvLemmas and Shape required the prescribed per-file
fallback after two inconclusive MCP responses; both exited0, no diagnostics.
All eight edited files passed actual-file MCP (RawRepresentationPaths reports
only its two intentional admissions).

The final targeted ten-module build passed **761 jobs in 3.767s**. It replayed
the known, unused private BC `box_right_peel` warning and reported the two new
false inversion admissions. This is a bounded build, not a library-wide claim.
Individual final isolated elaboration:

| Module | Seconds | Owned constants |
|---|---:|---:|
| Sim/BorrowGraph/Defs | 3.041 | 31 |
| Sim/Environment/Invariant | 3.416 | 130 |
| Sim/Environment/LocalCycles | 3.240 | 80 |
| Sim/Environment/EnvLemmas | 3.126 | 30 |
| StrongToWeak | 4.744 | 5 |
| RawRepresentation | 5.466 | 18 |
| RawRepresentationPaths | 3.271 | 13 |
| Typing/SubtypeWeak | 3.547 | 22 |
| Typing/ToCompat | 3.384 | 21 |
| Typing/Shape | 3.061 | 2 |

Reserved-scratch actual-file MCP iterated every environment constant whose
defining module is one of the ten roots, including private/compiler helpers,
and called `Lean.collectAxioms`. Exact summary:
```text
Audited 352 constants; sorryAx dependents:
  [BorrowCheck.LLBCA.EqModComp.invert_back, BorrowCheck.LLBCA.EqModComp.invert]
Other nonstandard axioms: []
Excluded imported modules: []
```
Thus **350 standard-only constants**, two direct admissions, **zero additional
dependent constants in this batch**. In particular, the physical read helpers
do not consume the bad inversion statements. The excluded set is all13 pending
typing modules and the four prior conditional extraction modules; the audit
checked the actual compiled header's complete import closure.

Explicit axiom results:
- `EqModComp.read`, `read_back`: `[propext, Quot.sound]`.
- Raw and annotated `weak_compat`, `SharedSubtypeVT.toCompat`, and environment
  mode weakening: `[propext, Classical.choice, Quot.sound]`.
- The independent literal counterexample: `[propext, Quot.sound]`.
- `lean_verify` separately confirms annotated `weak_compat` and shared
  `toCompat`, no source-scan warnings.

All benchmarks are below60s; maximum5.466s. Sources and audit scratch saved.
Final read-only freeze/diff inspection and scratch removal remain.

### Final handoff — 2026-09-30 02:20 UTC

**Bounded result:** all ten targets elaborate. Eight sources changed, two
validated untouched. Of352 owned-module constants,350 are standard-axiom-only;
only the two independently refuted exact literal inversion statements are
admitted. No true result in the owned batch depends on either admission.
No pending extraction/typing modules were imported or consumed.

**Per-file batch deltas** (relative to this assignment's starting sources):

| File | Added | Removed |
|---|---:|---:|
| Sim/BorrowGraph/Defs.lean | 1 | 0 |
| Sim/Environment/Invariant.lean | 4 | 0 |
| Sim/Environment/LocalCycles.lean | 64 | 24 |
| Sim/Environment/EnvLemmas.lean | 0 | 0 |
| StrongToWeak.lean | 2 | 0 |
| RawRepresentation.lean | 48 | 2 |
| RawRepresentationPaths.lean | 55 | 23 |
| Typing/SubtypeWeak.lean | 45 | 0 |
| Typing/ToCompat.lean | 51 | 5 |
| Typing/Shape.lean | 0 | 0 |
| **Total** | **270** | **54** |

`git diff --numstat` shows Invariant +15/−0 because11 frozen symbolic-agreement
field lines predate this assignment; this worker added only the four theorem
body lines described above. No frozen declaration was modified.

**Freeze validation:** all72 non-exception snapshot files match their approved
whole-byte hashes exactly. Invariant is the sole expected mismatch:
`635c7a780c7373628f8fccef656ba6febd7423b949b15cd8136c5c76f860522d`.
The supplied validator again confirms all23 protected declarations, allowing
only the explicit zero-count observer case. The manifest and presentation
exception files were not edited. The complete source import closure agrees
with the compiled exclusion scan. All scoped whitespace checks pass.

**Downstream warning, outside this repair/audit boundary:** read-only source
inspection finds16 current calls to the bad inversion helpers in
`RawRepresentationEnv.lean`, within `Env.WeakWellFormed.raw_repr` (lines87–127)
and `Env.ClosedCycles.raw_repr` (lines137–147), with wrappers at150/155.
Those sources were not edited, imported by the audit, or newly validated.
Their intended non-literal conclusions may be true, but using the current
global inversion theorems would carry the admissions. A later authorized
batch should use sound restricted inversions or obtain approval for a faithful
replacement of the exact literal arm; do not mistake the current batch's
zero dependent count for a whole-campaign claim.

All changed proof diffs were read and checked. The only auxiliary statement
extensions are the missing symbolic/conditional arms of the runtime
inversions; all old arms and all existing meaningful hypotheses remain
unchanged. No rules, invariants, reference, generator, skills, released
sources/reports, index, or history were modified by this worker.

Scratch removed; independently checked counterexample retained verbatim in
this report. No document generation was needed. Stop at the requested boundary;
ready for the supervisor's independent review, not claiming review acceptance.
