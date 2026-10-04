# Ending-core frontier

Worker dedcfd7a-ccac-4473-80f6-22d7ac500398, sole writer.

## Baseline — 2026-09-30 07:22 UTC

Owned under Sim/Reorg/EndLifetimes:
Core/Endable, Core/Lift, Cyclic/CmbCount, SharedBorrows/NoHardShrBorrow,
Transform/GiveBackReserved. All five baseline sources match git HEAD.
The112-module complete source closure excludes all16 pending changed
simulation-frontier files. Actual topological order is the order above.
All73 frozen hashes and23 protected declarations match before edits.

Language/phase/readiness/WF/linkage/acyclicity specs remain frozen.
Physical conditional paths/counts traverse only the actual payload; logical
endability may additionally inspect alternative BC metadata as prescribed.
No other source or old report is owned. No agents, questions, git mutations,
namespace-contract changes, reference edits or generation.

Will verify through actual-file MCP, keep precise false/inherited dependencies
visible, then perform only the targeted five-root final build/audit/timings.
**Saved:** new report; no source edits yet.

### Checkpoint 1 — Core.Endable proved

Actual-file MCP passes with zero diagnostics. Added symbolic scalar cases to
the BC frozen-endability lemma and three LLBCα endability transports. Literal
conversion endability is uniform in the wrapper/annotation; no need to case
split raw bool/u32/i32 and no singleton exclusion.

Conditional frozen endability proves BOTH actual payload and alternative BC
type endable. Conversion equivalence handles both Bool orientations explicitly:
true uses actual-first, false actual-second. Existing size inductions and all
hypotheses unchanged. BC conditional WF is `Compat ∧ WF₀ ∧ WF₁`, so its
projections are `.2.1/.2.2`, unlike LLBCα's actual-first WF. Initial projection
errors corrected accordingly. The well-founded Value.Endable definition must
be unfolded with `simp only [Value.Endable] at hend` before accessing its
conditional conjunction.

**Saved:** Core.Endable proof-only changes; no admission or statement change.

### Checkpoint 2 — Core.Lift proved

Actual-file MCP succeeds with zero diagnostics. The existing malformed-ADT
counterexample gets impossible new ending-rule cases only; its shape premise
and all lift guarantees remain unchanged.

General ending existence preserves symbolic ID plus the complete literal
wrapper, and recursively ends actual conditional payload and alternative BC
annotation. `Value.EndLifetimes.toBCAux` handles the same fields; noLifetimeFor
only supplies actual-payload readiness, while the alternative's BC ending is
already an actual rule premise.

New private `symbolic_ending_inv` proves a BC symbolic ending leaves ID and
literal type unchanged. `conditional_ending_inv` exposes both branch endings.
The directed existsToBC construction uses these exact inversions: recurse on
the actual branch (left when true, right when false), retain the BC-selected
alternative ending, then prove exact toBC equality. No deterministic-ending
assumption and no fixed-layout shortcut.

Initial rfl failures at symbolic conversions required explicitly
`simp only [Value.toBC]`; the output equality uses the inversion's symmetry
after that unfolding. Removed both obsolete unused Literal.Val.toType simp
arguments. No new proof budget setting, admission, rule or statement change.
**Saved:** Core.Lift complete on disk.

### Checkpoint 3 — Cyclic/CmbCount proved

Faithful auxiliary measure clauses added:
`cmbCount (symbolic s lv)=0`;
`cmbCount (ifThenElse s b v τ)=cmbCount v`.
All old equations, including the existing CRB unit charge, are unchanged.
The alternative BC annotation is not a runtime node and contributes nothing.
Private cmbCountAt follows only the actual physical ↓if child.

Subtype's new scalar rules preserve zero; conditional congruence/elimination
reuse the actual-payload IH. Both new Forgettable recursor cases close True.
Read count lookup and exact Write balance gain the conditional case alongside
existing transparent wrappers. Existing endpoint/decrease/count statements
are unchanged. Actual-file MCP succeeds without diagnostics.
**Saved:** CmbCount source/report; no admission.

### Checkpoint 4 — Five-root elaboration complete

NoHardShrBorrow elaborates unchanged. GiveBackReserved adds only three
conditional impossibility/transparent-trace cases: ↓if contributes neither a
branch nor borrow trace, a conditional root cannot have a reserved descriptor,
and the empty retained dead borrow has no conditional child.
`Env.ReservedGivenBack` and every existing endpoint/path/index guarantee are
unchanged. Actual-file MCP passes without diagnostics for both modules.

All five roots now elaborate; no new false target, admission, semantic
redesign, source-contract wiring or linter suppression introduced. Next is
the targeted final build, isolated timings, complete compiled-constant and
import audit, positive conditional/count/lift regressions, then freeze checks
and cleanup. **Saved:** four edited sources, one unchanged.

### Checkpoint 5 — Final build/audit/regressions passed

Targeted build799 jobs in5.574s; all five isolated elaborations succeed.
Endable3.400s, Lift4.849s, CmbCount3.531s, NoHardShrBorrow3.061s,
GiveBackReserved3.188s. Only existing upstream admissions were replayed by
Lake; none is consumed by these modules' constants.

Complete actual-file scratch `Lean.collectAxioms` audit includes every
private/generated constant selected by module index:
Endable128, Lift91, CmbCount165, NoHardShrBorrow2, GiveBackReserved37.
**All423 standard-only; direct admissions0, inherited dependents0,
nonstandard axioms0.** Compiled import scan excludes all16 pending frontier
files and both namespace-contract modules.

Four checked regressions: symbolic count0 for every literal wrapper;
conditional CMB count=1+actual child count for arbitrary alternative BC type;
real Read/Write through ↓if with exact environment count decrease1; and
directed exact ending of symbolic/literal conditional alternatives for BOTH
Boolean orientations and arbitrary literal transparency. Actual BC ending
derivations and source structural WF/readiness are constructed, not assumed.
The last two tests have only the standard axioms (write accounting needs only
propext/Quot.sound). An initial scratch lookup failed because the value lift
lemma is private; `open private Value.endLifetimes_lift from ...Core.Lift`
allows explicit application without changing its visibility or source.

**Saved:** source unchanged since final build; scratch/report reflect checked
proofs. Final freeze/header/definition/diff review and cleanup remain.

### Reproducible regressions

The reserved scratch is removed at handoff. All four proofs below were
checked on disk by MCP. The exact-ending test distinguishes actual symbolic
and alternative literal branches, so both conversion orientations are tested.

```lean
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Lift
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.CmbCount

namespace BorrowCheck.LLBCA

theorem symbolicCountRegression (s : SymbolId) (lv : Literal) :
    (Value.symbolic s lv).cmbCount = 0 := rfl

theorem conditionalCountRegression (s : SymbolId) (b : Bool) (ℓ : LoanId)
    (α : Option Lifetime) (p c τ : BC.Value) (v : Value) :
    (Value.ifThenElse s b (.cyclicMutBorrow ℓ α p c v) τ).cmbCount =
      1 + v.cmbCount := rfl

theorem conditionalWriteCountRegression (s t : SymbolId) (b : Bool)
    (ℓ : LoanId) (p c τ : BC.Value) (lv : Literal) :
    (Env.mk [.binding .anon (.ifThenElse s b (.symbolic t lv) τ)]).cmbCount + 1 =
      (Env.mk [.binding .anon (.ifThenElse s b
        (.cyclicMutBorrow ℓ none p c (.symbolic t lv)) τ)]).cmbCount := by
  have hr : EnvRead
      ⟨[.binding .anon (.ifThenElse s b (.cyclicMutBorrow ℓ none p c (.symbolic t lv)) τ)]⟩
      ⟨0, [.ifThenElse]⟩ (.cyclicMutBorrow ℓ none p c (.symbolic t lv)) :=
    .base rfl (.ifThenElse rfl rfl (.base rfl rfl))
  have hw : EnvWrite
      ⟨[.binding .anon (.ifThenElse s b (.cyclicMutBorrow ℓ none p c (.symbolic t lv)) τ)]⟩
      ⟨0, [.ifThenElse]⟩ (.symbolic t lv)
      ⟨[.binding .anon (.ifThenElse s b (.symbolic t lv) τ)]⟩ :=
    .base rfl (.ifThenElse rfl rfl rfl (.base rfl rfl)) rfl
  have he := Env.cmbCount_write_balance hr hw
  simpa only [Value.cmbCount, Nat.add_zero] using he

open private Value.endLifetimes_lift
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Lift

theorem conditionalExactEndingRegression (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Ξ : BC.LftCtx) (s : SymbolId) (b : Bool) (lv : Literal) :
    ∃ v', Value.EndLifetimes D Ξ
      (.ifThenElse s b (.symbolic s lv) (.lit lv.toBC)) v' ∧
      v'.toBC = if b then .ifThenElse s (.symbolic s lv.toBC) (.lit lv.toBC)
        else .ifThenElse s (.lit lv.toBC) (.symbolic s lv.toBC) := by
  have hwf : (Value.ifThenElse s b (.symbolic s lv) (.lit lv.toBC)).WeakWellFormed D Δ := by
    simp only [Value.WeakWellFormed, BC.Value.WellFormed, CompatType, Value.toBC]
    exact ⟨trivial, trivial, .symbolic rfl (.refl rfl)⟩
  have hn : (Value.ifThenElse s b (.symbolic s lv) (.lit lv.toBC)).noLifetimeFor Ξ := by
    simp only [Value.noLifetimeFor]
  apply Value.endLifetimes_lift (Δ := Δ) Ξ _ _ hwf hn
  cases b with
  | true =>
      simp only [Value.toBC, ↓reduceIte]
      exact .ifThenElse rfl rfl (.symbolic rfl rfl) (.lit rfl rfl)
  | false =>
      simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
      exact .ifThenElse rfl rfl (.lit rfl rfl) (.symbolic rfl rfl)

end BorrowCheck.LLBCA
```

### Final handoff — 2026-09-30 07:32 UTC

| File under EndLifetimes | Additions | Deletions | Audited constants | Seconds |
|---|---:|---:|---:|---:|
| Core/Endable.lean | 39 | 4 | 128 | 3.400 |
| Core/Lift.lean | 71 | 6 | 91 | 4.849 |
| Cyclic/CmbCount.lean | 15 | 0 | 165 | 3.531 |
| SharedBorrows/NoHardShrBorrow.lean | 0 | 0 | 2 | 3.061 |
| Transform/GiveBackReserved.lean | 4 | 3 | 37 | 3.188 |
| **Total** | **129** | **13** | **423** | **max4.849** |

All423 owned constants (including compiler/private companions) standard-only.
Direct admission list empty; inherited-admission list empty; nonstandard-axiom
list empty. No new false statement or unresolved blocker. Existing raw malformed
ADT counterexample remains proved and unchanged in meaning. Separate
lean_verify checks for `Env.endLifetimes_lift` and `Value.Endable.of_toBC`
report only propext/Classical.choice/Quot.sound and no source warnings.

Full four-file diffs inspected. Every old theorem header matches exactly.
The only old observer definitions extended are Value.cmbCount (symbolic zero,
conditional actual charge) and private Value.cmbCountAt (actual ↓if);
all old clauses and all frozen invariants/specs are untouched. NoHardShrBorrow
unchanged. All73 hashes and23 protected declarations match after work.
Source112-module and compiled import checks exclude the16 pending frontier
files and namespace-contract modules; default reachability includes all5
roots without an aggregator edit. Whitespace checks pass.

No reference/generator/skill/old report/manifest/ancestor/index/history edits,
no new agents, no namespace/state/statement/cleanup framework work, no global
build or general simulation claim. No presentation annotation changed, so no
document generation required. Scratch removed at handoff; exact regressions
retained above. Saved and ready for independent review.
