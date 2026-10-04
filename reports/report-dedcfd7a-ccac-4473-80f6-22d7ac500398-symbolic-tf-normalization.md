# Focused symbolic trans-free normalization

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-30 00:43 UTC

Owned: `BC/Proofs/TransFree.lean`, required constructor fallout in
`MoveTransport.lean`, this report, reserved scratch if needed. All prior
reports and other files are read-only. No nested agents or git mutations.

### 1 — Baseline and focused representation design

All 73 frozen hashes match the approved presentation baseline. Cumulative
worktree deltas at start: TransFree +337/−9, MoveTransport +34/−0 (these are
the accepted preceding batch, not this task's changes).

The new normal-form constructor will be **symbolic-left**:
```text
v = symbolic s l
SubtypeTF (lit l) w
────────────────────
SubtypeTF v w
```
Its intermediate is fixed by the visible source annotation, never arbitrary.
Soundness is primitive Symbolic-Elim followed by the recursively proved
continuation; there is no unrestricted transitivity or arbitrary Subtype
premise. The height certificate gives the continuation predecessor height.
Direct Symbolic-Elim is retained as a convenient faithful leaf.

Composition must handle symbolic-left and conditional elimination on the left
against every right rule, plus the five new direct right-rule cases. The
existing focus-sensitive lexicographic height recursion is retained. The
previous negative regressions will become positive standard-axiom witnesses.

**Saved:** report; implementation not yet changed.

### Checkpoint 1 — Focused constructor and positive regression

Added `SubtypeTF.symbolicLeft` and predecessor-height
`SubtypeTFHeight.symbolicLeft`. Exact soundness case:
```lean
case symbolicLeft =>
    intros; rename_i he hs ih
    exact .transRule (.symbolicElim he rfl) ih
```
Context/alpha transport, certificate erasure/widening/existence, and header
transport have explicit matching cases. Header post-composition follows the
literal continuation; pre-composition either comes from the type-variable
header or is impossible for declared symbolic syntax.

Replaced private negative regressions with positive
`symbolicNormalizationRegression` and `symbolicCutRegression`. The composite
witness is `.symbolicLeft rfl (.literalValue rfl rfl)`.
No public theorem interface changed.

**Verification:** actual-file MCP through line 4100 returned `success: true`,
empty diagnostics. The cut still carries its prior admission below this prefix;
no normalization success claimed yet. Sources saved.

### Checkpoint 2 — Cut proof restored and focused interactions implemented

Restored the retained pre-symbolic cut proof, removing its prior TODO/sorry.
Added explicit source-side symbolic-left and conditional-elimination
commutations to all 18 existing nested splits. Typical cases:
```lean
| symbolicLeft he g =>
    subst he
    exact .symbolicLeft rfl
      (SubtypeTFHeight.cut hD g hright (by simp) focus)
| ifThenElseElim he g₀ g₁ =>
    subst he
    have hr := Value.WellFormed.ifThenElse_iff.mp hw
    exact .ifThenElseElim rfl
      (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
      (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
```
Added all six new right-rule cases, including:
- symbolic subtype composed with elimination → symbolic-left of the literal
  comparison;
- symbolic subtype chains → recursive composition of literal certificates;
- symbolic-left on the right → compose its literal continuation with the
  preceding symbolic subtype premise;
- conditional congruence/congruence or congruence/elimination → compose both
  branches;
- literal widening after symbolic elimination → symbolic-left of widening;
- impossible successive widening into a singleton → three concrete-literal
  constructor contradictions.

Existing reserved/loan left commutations are explicitly retained in the new
right cases. No unrestricted cut constructor was introduced. The theorem has
a local two-million-heartbeat budget while the enlarged complete proof
elaborates; actual runtime must still remain below 60 seconds.

**Current MCP state:** first cut range returned empty `success:false`
(UNKNOWN). No success claim yet; the source is saved without admissions but
may still contain actionable errors. Next: definitive diagnostics and
termination/performance check.

### Checkpoint 3 — Cut and public normalization fully close in MCP

**Actual whole-file result:** `success: true`, `items: []`,
`failed_dependencies: []`. There is no remaining `sorry` in the live cut or
normalization proof. All six new right cases and all 18 old nested cases
elaborate, including the existing termination proof.

**Only repair needed after the first complete cut attempt:** the ADT case
already performs `cases focus`; its true branch has no variable named `focus`.
Its three new recursive calls must pass literal `true`, just like the adjacent
old branches. A first insufficiently anchored patch hit the earlier generic
symbolic-left case instead, leading to six failed decreases for the forced
focus switch. Restored those generic calls to `focus`, and anchored the ADT
edit using `have hargs := (Value.WellFormed.adt_iff.mp hmid).2`.

**Final ADT-specific code:**
```lean
| symbolicLeft he g =>
    subst he
    exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) true)
| ifThenElseElim he g₀ g₁ =>
    subst he
    have hr := Value.WellFormed.ifThenElse_iff.mp hw
    exact .ifThenElseElim rfl
      (SubtypeTFHeight.cut hD g₀ hright hr.2.1 true)
      (SubtypeTFHeight.cut hD g₁ hright hr.2.2 true)
```
This was not a tactic defect: the temporary errors accurately exposed the
incorrect focus argument. No additional relation/constructor was needed.

**Status:** live source saved, true normalization proof restored. Next:
remove stale admitted documentation, fix MoveTransport constructor fallout,
then verify standard-only axiom closures and measure actual runtime.

### Checkpoint 4 — Public blocker removed; required consumer fallout

`lean_verify` on both `SubtypeTFHeight.cut` and public
`Subtype.toTransFree` now reports only `propext`, `Classical.choice`, and
`Quot.sound`; **no `sorryAx`**. The source scanner's `opaque` hit is the
pre-existing height-certificate documentation, not an opaque proof.

Removed the stale admitted-normalization module notice and replaced it with
the focused symbolic-left explanation. Neither public normalization
hypotheses nor conclusion changed. The old negative regression names and all
`sorry`/`TODO(symbolic_cut)` source text are gone.

MoveTransport required only six new `symbolicLeft he => cases he` branches:
the source heads of its six inversion theorems are all nonsymbolic. No
semantic theorem statement or other proof logic changed. Two empty MCP
responses remained UNKNOWN; the prescribed definitive per-file check
`lake env lean BorrowCheck/BC/Proofs/MoveTransport.lean` exited 0 in 3.276s,
without diagnostics. Source saved. Final targeted build/audit remains.

### Checkpoint 5 — Positive public-normalizer regressions and complete audit

Final targeted build (`TransFree` + `MoveTransport`) succeeded in 3.464s;
the normalizer was already freshly compiled by the verification calls. Only
the inherited unused foundation `box_right_peel` warning was replayed.

The reserved scratch tested **public** `Subtype.toTransFree`, not merely
direct construction of the new node:
1. symbolic singleton → same symbol at bool → bare bool;
2. conditional with two different symbolic IDs and opposite Boolean singleton
   payloads → conditional congruence widening both → both-branch elimination
   → mutable-loan right wrapper.

The first exact proof:
```lean
theorem symbolic_public_normalization (D : DeclCtx) (Δ : TyVarCtx)
    (Γ : LftCtx) (Α : LftSet) (hD : D.WellFormed) :
    SubtypeTF D Δ Γ Α (.symbolic ⟨0⟩ (.val (.bool true))) (.lit .bool) := by
  apply Subtype.toTransFree hD (by simp)
  exact .transRule (.symbolicSubtype rfl rfl (.literalValue rfl rfl))
    (.symbolicElim rfl rfl)
```
The second source/target:
```lean
SubtypeTF D Δ Γ Α
  (.ifThenElse ⟨2⟩ (.symbolic ⟨0⟩ (.val (.bool true)))
    (.symbolic ⟨1⟩ (.val (.bool false))))
  (.mutLoan none (.lit .bool))
```
Its source WF is compatibility through the common `.lit .bool` layout:
```lean
have ha : Compat D (.symbolic ⟨0⟩ (.val (.bool true))) (.lit .bool) :=
  .symbolic rfl (.literalValue rfl rfl)
have hb : Compat D (.symbolic ⟨1⟩ (.val (.bool false))) (.lit .bool) :=
  .symbolic rfl (.literalValue rfl rfl)
exact ha.trans hb.symm
```
Unannotated inline composition initially left the common literal type
unresolved; explicit `ha`/`hb` types repaired this test-only inference issue.

The scratch used `Lean.collectAxioms` for **every constant defined by either
affected module**, including private/helper/equation-compiler declarations:
```text
Audited 442 affected-module constants; sorryAx dependents: []
symbolic_public_normalization: [propext, Classical.choice, Quot.sound]
conditional_wrapper_public_normalization: [propext, Classical.choice, Quot.sound]
```
Actual scratch MCP returned `success: true` with only these informational
outputs. Thus the formerly dependent public normalization result is genuinely
standard-axiom-only, and no new bad dependency moved elsewhere.
Scratch removed after recording the results; persistent positive regressions
also remain in TransFree. Source saved.

### Checkpoint 6 — Final normalization handoff

**Status at 2026-09-30 00:57 UTC:** priority objective achieved. The normalizer
and cut are proved, not admitted, and ready for independent review.

| File | Final wall time | Cumulative git LoC delta | Net lines this task |
| --- | ---: | ---: | ---: |
| `lean/BorrowCheck/BC/Proofs/TransFree.lean` | 23.587 s | +805/−9 | +468 |
| `lean/BorrowCheck/BC/Proofs/MoveTransport.lean` | 3.266 s | +40/−0 | +6 |

Cumulative statistics include the preceding accepted batch's +337/−9 and
+34/−0 respectively, recorded at this task's start. The current task changes
only the focused symbolic normal form, its bridges/cut/positive regressions,
stale documentation, and six required consumer case branches.

**Verification:** TransFree actual-file MCP has `success: true`, no diagnostics.
MoveTransport MCP remained UNKNOWN despite retries; the prescribed definitive
per-file check, final targeted build, and final benchmark all exited 0 without
diagnostics. Both final per-file times are below 60s. The existing
focus-sensitive lexicographic termination handler removes invImage assumptions;
no semantic goal broadcasting, unsafe tactic, new axiom, or oracle constructor.

**Proof/axiom status:** `SubtypeTFHeight.cut`, `SubtypeTF.trans`, and public
`Subtype.toTransFree` are standard-axiom-only. All **442** affected-module
constants have no `sorryAx` dependency. Both public-normalizer regression tests
pass with standard axioms. No new admission, false target, or unresolved goal.
The old isolated private `box_right_peel` is untouched and unused.

**Representation:** only one new focused constructor, `symbolicLeft`, whose
continuation intermediate is exactly the source's literal annotation.
Conditional composition needs no additional rule: existing congruence and
both-branch elimination close under the restored cut proof. Public normalizer
statements and all frozen language rules/invariants are unchanged.

**Integrity:** all 73 frozen hashes match approved presentation exceptions;
repository admission checker finds no admissions in either owned file;
`git diff --check` passes; scratch removed. No commits/staging/pushes, no
changes to old reports, other proof modules, definitions, reference, generator,
or skills. No full-repository-build claim.

**Saved to disk:** both sources and this incremental report.
