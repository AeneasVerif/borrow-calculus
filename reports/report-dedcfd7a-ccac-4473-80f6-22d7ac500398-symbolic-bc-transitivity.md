# Symbolic BC substitution/transitivity/normalization

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-30 00:09 UTC

Owned: `BC/Proofs/{Substitution,Transitivity,TransFree,MoveTransport,EndableGate}.lean`,
this report, optional reserved scratch. Previous batches/reports are read-only.
No nested agents, user questions, git mutations, or frozen-source changes.

### 1 — Baseline and normalization contract

All 73 frozen hashes match the approved presentation baseline. All five
owned proof files start unchanged. Re-read proof/MCP iteration conventions.
TransFree will remain a genuine proof-only mirror without unrestricted
transitivity or a semantic-oracle constructor. Any mathematically false target
must retain its statement, have a preceding TODO block plus admission and
an independent counterexample here; no unverified timeout is a refutation.

**Saved:** report only. Working topologically from Substitution.

### Checkpoint 1 — General substitution verified

`Substitution.lean` whole-file MCP returns `success: true`, no diagnostics.
Added moveability recursion on both conditional branches and the immediate
symbolic case. Extended the shared substitution recursor and the existing
`substDeclCases` macro (ordinary/forgettable minor premises) faithfully.
No substitution relation, invariant structure, or theorem statement changed.

**Patterns:** singleton widening unfolds
`[Value.substDecl, Literal.Val.toType]` then applies `.literalValue rfl rfl`;
symbolic subtype transports its literal premise with
`by simpa only [Value.substDecl] using ih Γ hΓ trivial trivial`;
conditional congruence uses both pairs of `ArityOk` conjuncts, elimination
uses each source conjunct and the common target arity.
Forgettable conditional recursion similarly uses both branches.

**Saved:** yes. No admissions; no failed tactic beyond the initial missing
constructor/recursor mismatch diagnostics.

### Checkpoint 2 — Backward forgettability transport verified

`Transitivity.lean` actual-file MCP passed with no diagnostics.
`Subtype.trans` itself remains unchanged (primitive transitivity).
`Forgettable.of_subtype` now covers widening and symbolic leaves immediately,
conditional congruence by inverting target forgettability and transporting both
branch premises, and elimination by sending the common target's forgettability
back through both branch derivations.

Added a private, explicit-constructor `Forgettable.ifThenElse_inv`; no
judgement/observer change. The conditional congruence case ends with:
```lean
have hparts := hb.ifThenElse_inv
exact .ifThenElse rfl
  (ih₀ hw.2.1 hΓ hΑ hparts.1) (ih₁ hw.2.2 hΓ hΑ hparts.2)
```
Moved the helper before the existing `maxHeartbeats` scope/doc comment so
the original large theorem retains both. Sources saved, no admissions.

### Checkpoint 3 — Faithful trans-free mirrors; closure risk

Added direct mirrors of the five reviewed literal/symbolic/conditional rules
to `SubtypeTF` and its finite-height certificate. No unrestricted transitivity
or semantic-oracle constructor was added. The first four bridges
(`toSubtype`, `mono`, `retarget_alpha`, height `erase`) have matching named
cases. Current top-range MCP is UNKNOWN (empty success:false); later
certificate and cut proof cases remain.

**Important mathematical issue to verify:** direct symbolic elimination and
literal widening are not themselves closed under composition in the literal
trans-free mirror. Candidate counterexample:
```text
symbolic ⟨0⟩ (val (bool true))
  ≤ symbolic ⟨0⟩ bool
  ≤ lit bool
```
The first step is SymbolicSubtype over Literal-Value; the second is
Symbolic-Elim. A direct trans-free derivation from the original symbolic
singleton to `lit bool` has no applicable final rule: Symbolic-Elim preserves
its literal annotation, and SymbolicSubtype retains the symbol. A focused
symbolic-elimination continuation would enrich the auxiliary normal form,
analogously to the reserved continuations, but is not one of the requested
direct mirrors. Under the false-theorem policy I will verify this exact
counterexample before deciding the cut/completeness status; no claim of
normalization success and no admission yet.

**Saved:** mirror and bridge edits on disk.

### Checkpoint 4 — Direct symbolic normalization is refuted

Added private `symbolicNormalizationCounterexample` immediately after the
mirror declarations. It proves, for arbitrary `D Δ Γ Α`, source WF, both
trans-free steps, and nonexistence of the composite. Positive steps:
```lean
.symbolicSubtype rfl rfl (.literalValue rfl rfl)
.symbolicElim rfl rfl
```
For `¬ SubtypeTF D Δ Γ Α
  (.symbolic ⟨0⟩ (.val (.bool true))) (.lit .bool)`, all 32 mirror constructors
are explicitly eliminated. The only superficially matching one is
Symbolic-Elim:
```lean
| symbolicElim he₀ he₁ =>
    injection he₀ with hs hl
    subst hl
    cases he₁
```
It requires `.lit .bool = .lit (.val (.bool true))`, impossible.
The actual-file final goal at line 565 closes (`goals_after: []`), and the
entire prefix has no diagnostics; full-file axiom verification will follow.

**Refuted intended guarantees:** `SubtypeTF.trans` and
`Subtype.toTransFree`, and hence their height-certificate cut formulation.
Frozen ordinary subtyping derives the composite by primitive transitivity
without any invariant violation. The source is a well-formed symbolic scalar.
The missing auxiliary case is a focused Symbolic-Elim continuation (or an
explicit symbolic-literal widening normalization rule). A bare faithful
mirror does not include it. No language rule is at fault; no unrestricted
transitivity/semantic oracle is being added to conceal the gap.

**Saved:** counterexample proof, independent of any admitted normalization.
Next: finish the sound mirrors and document the false cut at its exact site.

### Checkpoint 5 — TransFree elaborates with one explicit false-cut admission

All sound structural work now elaborates: TF soundness, context/index
transport, height erasure/widening/existence, variance/header transports, and
new completeness constructor cases. Height certificates retain their original
uniform-predecessor meaning; new binary cases widen both premise heights to
their max before adding one (unrelated to the separate node-count SubtypeH).

The header transport uses a private `WfVariance.staticHead` proved by explicit
constructor cases. Declared symbolic/conditional heads are impossible, whereas
variables may substitute to arbitrary forms and use `hdr.varTrans`.
Conditional elimination's target transport recursively transports both
premises. One syntax dead end: `fun _ he => by cases he` inside a four-tuple
needed parentheses so the following comma was not parsed as another `cases`
target. This was an elaboration/notation issue, not a false theorem.

**Exact admitted theorem:**
```lean
private theorem SubtypeTFHeight.cut {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {n m : Nat} {Γ : LftCtx} {Α : LftSet} {a b c : Value}
    (h₀ : SubtypeTFHeight D Δ n Γ Α a b) (h₁ : SubtypeTFHeight D Δ m Γ Α b c)
    (hw : a.WellFormed D Δ) (focus : Bool) : SubtypeTF D Δ Γ Α a c
```
The verified counterexample has `n=2`, `m=1`: `h₀` is symbolic subtype of a
literal-widening certificate, `h₁` is symbolic elimination. It applies for
any well-formed declaration context. The exact source/target are in
Checkpoint 4. The old pre-symbolic proof is retained as a block comment;
the live proof is a directly preceding `TODO(symbolic_cut)` block plus
`sorry`, not an unrestricted normal-form constructor.

**Verification:** full actual-file MCP `success: true`, only one warning
(`cut` uses sorry). `lean_verify symbolicNormalizationCounterexample` lists
only `propext`, `Classical.choice`, `Quot.sound`, so the refutation is
independent of the false-cut admission. Its source scanner's `opaque` hit
is the pre-existing prose "premises remain opaque leaves", not a declaration.

**Dependency impact known so far:** `SubtypeTF.trans` and public
`Subtype.toTransFree` now depend on this admission and are not claimed
proved. Will enumerate downstream affected declarations after MoveTransport.
Source saved.

### Checkpoint 6 — Move/gate inversions close independently; certificate refutation

`MoveTransport.lean` adds the five constructor-disjoint source-head cases to
each of its six TF inversions, plus the two new impossible cases in the
constructor/mutable-loan forgettability inversions. `EndableGate.lean` adds
the two impossible symbolic/conditional cases in mutable-borrow inversion.
Both full files return MCP `success: true`, empty diagnostics. Their theorem
statements are unchanged and they take actual TF evidence rather than invoking
the admitted normalization theorem.

Added `symbolicCutCounterexample` alongside the existing empty-structure
regressions in TransFree. It supplies **all** cut premises simultaneously:
the concrete existing `tfCounterCtx` is well formed, the symbolic source is
well formed, the first certificate has height 2, the second height 1, and
the composite TF derivation is impossible. `lean_verify` confirms standard-only
axioms for this stronger refutation as well.

**Exact certificate package:**
```lean
⟨tfCounterCtx_wellFormed, by simp,
  .symbolicSubtype rfl rfl (.literalValue rfl rfl),
  .symbolicElim rfl rfl, symbolicNormalizationCounterexample.2.2.2⟩
```
No tactic failure or timeout is used as evidence for falsity. Sources saved;
all five files now elaborate, with precisely one new direct admission in
the false TF cut theorem. Next: final build, timings, full affected-declaration
audit, frozen hashes, handoff.

### Checkpoint 7 — Final build and complete owned-module axiom audit

Final targeted build succeeded (726 dependency jobs, 9.367s). Warnings:
the inherited isolated foundation `box_right_peel`, and this batch's direct
`SubtypeTFHeight.cut` admission. No other warning/error.

Used the reserved scratch file solely for an environment axiom audit,
filtering constants by their defining module (all five owned modules) and
calling `Lean.collectAxioms` on every one. The actual-file MCP result:
```text
Audited 510 constants from the five owned modules; sorryAx dependents:
  BorrowCheck.BC.Subtype.toTransFree
  _private.BorrowCheck.BC.Proofs.TransFree.0.BorrowCheck.BC.SubtypeTF.trans
  _private.BorrowCheck.BC.Proofs.TransFree.0.BorrowCheck.BC.SubtypeTFHeight.cut
```
Thus **one direct admission, two dependent declarations**, and no admission
dependency in Substitution, Transitivity, MoveTransport, or EndableGate.
The sound TF bridge/observer/height/header results and both counterexample
theorems are likewise clean. This is a complete constant scan of the owned
module scope, not merely local `sorry` counting.

The audit snippet needed `let mut total : Nat := 0`; leaving the type implicit
let the interpolated message induce `MessageData` and caused an irrelevant
metaprogram type mismatch. After adding the annotation it passed.
Scratch source is removed now; all findings are saved in this report.

### Checkpoint 8 — Final bounded handoff

**Status at 2026-09-30 00:25 UTC:** requested modules elaborate, with one
independently refuted direct admission. Stop at this frontier; no later
lifetime-ending/copy/simulation family was entered.

| File under `lean/BorrowCheck/BC/Proofs/` | Final individual wall time | LoC delta |
| --- | ---: | ---: |
| `Substitution.lean` | 4.222 s | +73/−3 |
| `Transitivity.lean` | 4.074 s | +42/−2 |
| `TransFree.lean` | 6.513 s | +337/−9 |
| `MoveTransport.lean` | 3.229 s | +34/−0 |
| `EndableGate.lean` | 3.059 s | +2/−0 |

These are final per-file `lake env lean` checks after targeted build
convergence; all exited 0 and are below 60s. The final TransFree source adds
an up-front documentation notice of the false normalization claim and expands
new wildcard syntax inversions to explicit named constructor alternatives.
MCP reverified it with only the deliberate admission warning. These final
changes do not alter any proof statement or axiom dependency.

**Direct admission:** `SubtypeTFHeight.cut`, `TransFree.lean:4094`;
the TODO-annotated `sorry` is line 4105. The repository's actual
`sorry_findings` checker classifies it as `documented-sorry`, severity warning.
All four other owned files have zero admission findings.

**Exact dependent false guarantees (statements unchanged):**
```lean
private theorem SubtypeTF.trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ v₂ : Value} (hD : D.WellFormed) (hw₀ : v₀.WellFormed D Δ)
    (h₀ : SubtypeTF D Δ Γ Α v₀ v₁) (h₁ : SubtypeTF D Δ Γ Α v₁ v₂) :
    SubtypeTF D Δ Γ Α v₀ v₂

theorem Subtype.toTransFree {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (hD : D.WellFormed) (hwf : v₀.WellFormed D Δ)
    (h : Subtype D Δ Γ Α v₀ v₁) : SubtypeTF D Δ Γ Α v₀ v₁
```
For the same counterexample, the ordinary `h` is
`.transRule (.symbolicSubtype rfl rfl (.literalValue rfl rfl))
(.symbolicElim rfl rfl)`. No additional condition of these statements excludes
it. The missing focused symbolic-elimination normal form is documented, not
silently repaired by changing frozen semantics or inserting a transitivity
oracle. `lean_verify Subtype.toTransFree` explicitly reports `sorryAx`;
`Subtype.isMoveable_inv_cons` reports only standard axioms. The complete
510-constant scan found exactly the three names already listed in Checkpoint 7.

**Verified without new admissions:** general substitution, moveability
substitution, backward forgettability, ordinary transitivity, sound TF erasure,
TF context/index/height/header transports, and all move/endability-gate
inversions. Both counterexample proofs are kernel-checked with standard axioms.

**Integrity:** all 73 frozen hashes match approved presentation exceptions;
`git diff --check` passes. Scratch removed. Previous source/report ownership
respected, no commits/staging/pushes, no skills/reference/generator changes.
No generated documents were altered. No full-repository-build claim.

**Saved:** all five sources and this incremental report.
