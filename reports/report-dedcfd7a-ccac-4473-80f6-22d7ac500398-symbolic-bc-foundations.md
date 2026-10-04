# Symbolic BC foundation proof repair

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-29 23:13 UTC

Owned proof files: `BC/Proofs/{Declarations,WellFormed,Shapes,Subtyping,Path,EvalRvalue}.lean`.
No other proof writer, nested delegation, rule/invariant edits, or git operations
are authorized. The previous LLBCα report and proof files are released/read-only.

### 1 — Initial checks

Re-read the applicable proof, MCP, mechanization, and global instructions.
All 73 frozen hashes match after applying the two explicitly reviewed
presentation exceptions. All six owned proof files initially have zero diff.

The declaration lookup proof is independent of the new declaration conjuncts.
The layout helper currently distinguishes singleton/base literal annotations
and lacks symbolic/conditional cases, so it must be migrated before downstream
shape arguments. The intended migration must respect annotation-insensitive
symbol compatibility, not merely add structural constructors.

**File saved to disk:** yes (report; no proof edits yet).

### Checkpoint 1 — Declaration/WF/shape foundations

**Status:** `Declarations.lean` verified unchanged by MCP. Initial
`WellFormed.lean` MCP replies were UNKNOWN twice; the prescribed definitive
per-file fallback exited 0 in 3.284s. Added only the two new unfolding lemmas
`Value.WellFormed.symbolic_iff` and `ifThenElse_iff`, proved by
`rw [Value.WellFormed]`. Full actual-file MCP now verifies it without warnings.

**Auxiliary migration:** Added `Literal.Ty.shape`, erasing `.val lit` to
`lit.ty` and otherwise preserving the scalar. `Value.shape` applies it to
ordinary and symbolic literals, erases symbol IDs, and chooses the first
conditional branch. The unchanged `Compat.toShape` statement holds even
without WF: Compat-IfThenElse already relates both branches to the target,
so the first induction hypothesis suffices. WF will be needed for the
converse shape theorem, to recover the second branch.

**Exact new cases:**
```lean
  | symbolic he0 _ ih => subst he0; simpa only [Value.shape] using ih
  | ifThenElse he0 _ _ ih₀ ih₁ => subst he0; simpa only [Value.shape] using ih₀
```
For `literalValue`, substitute both equalities, split the concrete literal,
then `simp [Value.shape, Literal.Ty.shape, Literal.Val.toType, Literal.Val.ty]`
in each named case. `rfl` alone did not unfold the well-founded `Value.shape`
equation; explicit simplification closed it.

**Verification:** Shapes and WellFormed each return MCP `success: true`,
empty diagnostics. No admissions. Sources saved to disk.

### Checkpoint 2 — Path and rvalue modules closed

**Context:** `Path.lean / Read.cons_iff`; `EvalRvalue.lean /
Value.IsLitType.exists_lit`, `Copy.implies_copyable`.

**Finding:** Neither symbolic nor conditional values expose a physical child
projection. Each dereference/loan/field inversion adds explicit cases
`| symbolic _ _ => simp [Value.childAt] at hc` and
`| ifThenElse _ _ _ => simp [Value.childAt] at hc`. No path semantics changed.
The literal-type inversion adds the same two impossible cases using `h.elim`.
Copyability extends directly:
```lean
  | symbolic hv _ => exact .symbolic hv
  | ifThenElse hv _ _ _ ih₀ ih₁ => exact .ifThenElse hv ih₀ ih₁
```

**Status:** both complete actual files return MCP `success: true`, no
diagnostics. No admissions, statement changes, or extra imports. Saved to disk.

### Checkpoint 3 — Structural induction and ADT classifier migration

**Context:** `Subtyping.lean / Value.induct`, `Value.shape_substDecl`,
`Value.adtArity`, both `adtArity_target` proofs.

**Auxiliary changes:** `Value.induct` now accepts the two required structural
handlers, passing them to `Value.rec` before the list handlers. This preserves
its intended induction principle for the expanded datatype. The declaration
substitution shape proof adds a reflexive symbolic case and uses the first
branch induction hypothesis in the conditional case.

The proof-only `Value.adtArity` classifier now follows the first conditional
branch, analogously to shape. Without that datatype migration, conditional
elimination could have an ADT target but a `none` source classifier. This is
an auxiliary classifier, not a language rule or environment invariant.
Both classifier transport proofs add literal/symbol impossibility and
conditional first-branch transport; no theorem statement is weakened.

**Verification state:** MCP reports UNKNOWN empty range responses while the
large containing file still has downstream missing constructors. These edits
are saved but not yet declared verified. Next: obtain definite top-range
diagnostics, then repair `Compat.ofShape` and the remaining recursors.

### Checkpoint 4 — Shape characterization and preservation repaired

The definitive fallback after the required MCP retry confirmed no errors in
the induction, substitution, or ADT-classifier section (file check 3.741s;
downstream failures remained). `Compat.ofShape` now peels symbolic wrappers
and conditional first branches. The second conditional compatibility premise
is derived from the frozen WF branch compatibility, avoiding recursion into
both alternatives:
```lean
  | .ifThenElse _ _ _, _, h₀, h₁, h => by
      have hw := Value.WellFormed.ifThenElse_iff.mp h₀
      have hc := Compat.ofShape hw.2.1 h₁ (by simpa only [Value.shape] using h)
      exact Compat.ifThenElse rfl hc (hw.1.symm.trans hc)
```
The symmetric right case uses `hc.symm`. Added the two corresponding
`outerWrappers` equations for termination (symbolic 1; conditional first
branch count plus 1). The existing lexicographic shape/wrapper rank works.

Literal equality is no longer inferred from shape equality. A private
`Literal.Ty.compat_shape` helper proves compatibility with the scalar
normalization (four explicit cases; singleton uses `.literalValue rfl rfl`).
The literal case composes normalization, the shape equality, and reverse
normalization. The helper was initially placed in Shapes; MCP held a stale
import even after a targeted upstream refresh. It now belongs privately in
Subtyping, its sole caller's module; no new public helper name is retained.

Both `SharedSubtype.toShape` and `Subtype.toShape` add the new cases.
The scalar case requires the explicit context:
```lean
exact (Compat.literalValue (D := D) (by assumption) (by assumption)).toShape
```
Without `D := D`, shape equality cannot infer the erased declaration context.
The current MCP top-range errors were only those two inference failures;
after correction the actual goal at the ordinary case closes (`goals_after: []`).

**Status:** source saved; no admissions. Whole-file verification awaits the
remaining monotonicity and peeling recursors.

### Checkpoint 5 — Context and enclosing-loan transport

Added explicit new constructor cases to `SharedSubtype.mono`, `Subtype.mono`,
`Forgettable.mono`, `Forgettable.change_alpha`, `Subtype.change_alpha`, and
`Subtype.relax_alpha`. Positional mutual-recursors now include literal widening
after transitivity, symbolic/conditional cases after ADT cases, and the two
forgettability cases at the end. No statement changes.

**Exact recurring pattern (context weakening):**
```lean
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ h ih Γ' hΓ
      exact .symbolicSubtype he₀ he₁ (ih Γ' hΓ)
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ Γ' hΓ
      exact .ifThenElse he₀ he₁ (ih₀ Γ' hΓ) (ih₁ Γ' hΓ)
  case ifThenElseElim =>
      intros; rename_i he₀ h₀ h₁ ih₀ ih₁ Γ' hΓ
      exact .ifThenElseElim he₀ (ih₀ Γ' hΓ) (ih₁ Γ' hΓ)
```
The enclosing-loan variants use `Α'' hΑ''` instead. Forgettability reconstructs
`.symbolic` directly and `.ifThenElse` from both recursive premises; irrelevant
mutual motives have individually named `intros; trivial` cases.

**Verification:** MCP range diagnostics through line 2430 contain no errors
but `success: false` remains UNKNOWN because later parts are broken. Actual
`lean_goal` at line 2383, the final case of `Subtype.relax_alpha`, shows
`goals_after: []`, with no preceding concrete errors. Full-file confirmation
still pending; all edits saved, no admissions.

### Checkpoint 6 — False box-peeling theorem identified

**Theorem (unchanged):**
```lean
private theorem Subtype.box_right_peel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} (h : Subtype D Δ Γ ∅ v₀ v₁) :
    ∀ {Γ' : LftCtx}, Ctx.Le Γ Γ' → ∀ {τ : Value},
      DeadLoanPeel Γ' v₁ (.box τ) →
      ∃ σ, DeadLoanPeel Γ' v₀ (.box σ) ∧ Subtype D Δ Γ' ∅ σ τ
```

**Concrete counterexample:** use any `D`, `Δ`, `Γ`, set `Γ' = Γ`, and take
```text
v₀ = ifThenElse ⟨0⟩
       (box (lit bool))
       (box (lit bool))
v₁ = box (lit bool)
τ  = lit bool
```
Subtype-IfThenElse-Elim (`doc/BC/06-subtyping.typ`) derives the subtype
premise from two reflexive subtyping premises. `Ctx.Le.refl Γ` discharges
weakening; the target `DeadLoanPeel` is reflexivity. But `DeadLoanPeel`
has only reflexivity and mutable/shared/reserved loan cases. Its existing
`eq_of_not_loan` theorem forces this conditional source to equal any peeled
output, contradicting its being a box.

**Missing condition:** either a conditional-aware proof observer or a source
restriction excluding these eliminations. Neither is silently added. The
observer and theorem statement remain unchanged. Only the explicit
`ifThenElseElim` proof case is admitted with the precise block comment.
All other new cases are impossible because their target cannot peel to a box.
This private theorem has no callers outside its module, as its existing
documentation states.

**Status:** mathematically false, one documented `sorry` saved. A direct
machine-checked counterexample will be tested after the containing module
converges; move on to remaining diagnostics, not semantics repair.

Also extended `Forgettable.inside_true` explicitly; conditional premises use
`ih₀ hins` and `ih₁ hins` and symbolic forgettability is immediate.

### Checkpoint 7 — All six modules elaborate

**Actual full-file MCP result for Subtyping:** `success: true`, exactly one
warning at `Subtype.box_right_peel`: `declaration uses sorry`. No errors or
actionable linter warnings. The five other owned modules already passed
without admissions (Declarations unchanged).

`lean_verify` confirms `Compat.ofShape`, `Subtype.toShape`, and
`Subtype.relax_alpha` depend only on `propext`, `Classical.choice`, and
`Quot.sound`. The explicit axiom check for the private `Subtype.box_right_peel`
reports `sorryAx` in addition to those standard axioms, as expected and
reported, not hidden.

**Status:** proof repair converged except the proven mathematical blocker.
Proceeding only to the six-module final confirmation, counterexample test,
per-file timings, frozen hash comparison, and handoff. Sources saved.

### Checkpoint 8 — Counterexample kernel-checked; targeted build passes

The final targeted build of exactly the six requested modules completed
successfully (716 dependency jobs, 6.509s wall). Its only warning is the
documented `Subtype.box_right_peel` admission. Reported rebuilt elaboration
times: EvalRvalue 1.9s, Path 2.2s, Shapes 2.3s, Subtyping 2.6s.

The reserved scratch file was used to test the following complete counterexample:
```lean
theorem conditional_box_peel_counterexample (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Subtype D Δ Γ ∅
      (.ifThenElse ⟨0⟩ (.box (.lit .bool)) (.box (.lit .bool)))
      (.box (.lit .bool)) ∧
    DeadLoanPeel Γ (.box (.lit .bool)) (.box (.lit .bool)) ∧
    ¬ ∃ σ, DeadLoanPeel Γ
      (.ifThenElse ⟨0⟩ (.box (.lit .bool)) (.box (.lit .bool))) (.box σ) := by
  refine ⟨.ifThenElseElim rfl (.refl rfl) (.refl rfl), .refl rfl, ?_⟩
  rintro ⟨σ, h⟩
  cases h with
  | refl he => cases he
  | mutLoan he hdead hinner => cases he
  | shrLoan he hdead hinner => cases he
  | resLoan he hdead hinner => cases he
```

**Verification:** actual-file MCP `success: true`, empty diagnostics.
`lean_verify` lists only `propext`, `Classical.choice`, `Quot.sound`: the
counterexample does NOT depend on the admitted theorem or `sorryAx`.
This proves the blocker independently rather than inferring falsity from
a failed tactic. The scratch file will now be removed as requested; exact
source is retained here.

### Checkpoint 9 — Final handoff and timings

**Status at 2026-09-29 23:27 UTC:** bounded foundation implementation is ready
for the supervisor's independent review. No broader proof family was touched.

| Owned module | Final individual wall time | Status |
| --- | ---: | --- |
| `Declarations.lean` | 2.986 s | unchanged, verified |
| `WellFormed.lean` | 3.072 s | verified, no admissions |
| `Shapes.lean` | 3.391 s | verified, no admissions |
| `Subtyping.lean` | 3.837 s | verified with exactly the documented false-theorem admission |
| `Path.lean` | 3.299 s | verified, no admissions |
| `EvalRvalue.lean` | 3.092 s | verified, no admissions |

All timings are `lake env lean` final per-file benchmarks after MCP
convergence, and all are under 60 seconds. The final Subtyping MCP recheck
after updating its auxiliary-function documentation returned `success: true`
with only the `Subtype.box_right_peel` admission warning at line 2958.

**Closed obligations:** expanded `Value.induct`, declaration-substitution shape
preservation, ordinary/shared ADT arity transport, `Compat.toShape` and
`Compat.ofShape`, ordinary/shared subtype shape preservation, context
monotonicity for ordinary/shared subtyping and forgettability, enclosing-loan
set transport/relaxation, `Forgettable.inside_true`, physical child inversion,
literal-type inversion, and copyability. Existing lookup and sequence facts
remain intact. The only altered public theorem interface is the authorized
datatype migration of `Value.induct`.

**Admitted obligation:** only the `ifThenElseElim` branch of the private
`Subtype.box_right_peel`. Its unchanged statement is mathematically refuted by
the independently kernel-checked counterexample in Checkpoint 8. No other
declaration depends on that admission within the repair slice.

**Frozen/ownership checks:** all 73 hashes match with the two approved
presentation exceptions; no unexpected change. The temporary scratch file
was removed. Previous reports, released LLBCα modules, definition-layer
sources, rules, invariants, reference, generator, and git index/history were
not edited. Canonical documents were not regenerated because there are no
presentation-registration changes.

**Diff:** Declarations +0/−0; WellFormed +11/−0; Shapes +21/−2;
Path +6/−0; EvalRvalue +4/−0. Subtyping proof/auxiliary changes were
+295/−25 before the final six-line documentation adjustment. `git diff
--check` passed; final exact statistics accompany the handoff.

**File saved to disk:** yes. This is a targeted six-module result, not a
full repository build or a claim that the false theorem is proved.

**Final exact Subtyping LoC delta:** +301/−27. Final whitespace check passed.

### Independent review handoff — 2026-09-29 23:42 UTC

Reviewer `f19bbaa0-b704-4980-82a0-4ea899f136f8` accepted the proofs and auxiliary
migrations, and independently verified the false-helper counterexample.
Its full axiom-closure scan found only the private `Subtype.box_right_peel`
itself depending on `sorryAx`, with zero callers. The supervisor added the
required `TODO(box_right_peel)` marker to the existing admission comment;
no proof, statement, rule, or invariant changed.
