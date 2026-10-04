# Existing simulation frontier repair

Worker dedcfd7a-ccac-4473-80f6-22d7ac500398, sole writer.

## Baseline — 2026-09-30 06:36 UTC

Registered scope: the18 supplied Sim roots plus Typing/ReservedFutureView.
8299 existing source lines; complete155-module source closure excludes
NamespaceContracts/NamespaceBridges. All73 frozen hashes and23 protected
definitions match. No other source, old report, reference, skill, manifest or
git index/history is owned.

Dependency-topological order obtained from the actual import graph:
EntryReloc; Scope; Abort; BorrowDepOp; Overwritable; Access;
ConstructorViewFrozen; RefinementViews; Basic; Work; SequenceLinks;
SubtypeStepsPreservation; Subtype; MutBorrowReloc; SharedPlace;
RvalueBorrowGraph; BorrowGraphCut; AssignmentZeroLoans; ReservedFutureView.
No namespace-contract import or old Core.Contracts redesign is permitted.

Proof checks will distinguish standard-only results from exact inherited
admission dependencies; genuine false targets require independent complete
counterexamples and explicit TODO admissions without weakening statements.
Only faithful new datatype cases of proof-only observers are permitted.

**Saved:** report on disk; no source edits yet.

### Checkpoint 1 — EntryReloc has a genuinely false WF transport target

Actual-file MCP found missing `symbolicAgreement` and
`symbolicConditionalAgreement` in `Call.wellFormed_relocate`.
Its hback premise observes only nonempty loan lists; hfwd does not constrain
extra loan-free roots. This is not enough for either new agreement clause.

Independently checked `rootRelocationCounterexample` includes ALL premises:
empty D/Δ/source Ω, arbitrary Γ, ρ=id, target one anonymous tuple
`[symbolic 0 ⟨false,bool true⟩, symbolic 0 ⟨false,bool false⟩]`.
The empty source's full invariant is constructed field-by-field. Target
bindings are locally WF and lifetime-valid; forward reads are impossible.
Backward loan-bearing reads are impossible by `Read.loans_subset` and the
empty tuple loan list. Its field0/field1 reads contradict symbolicAgreement.
MCP passes and `#print axioms` gives only propext/Classical.choice/Quot.sound.

Precise unchanged statement retained with TODO+sorry directly in the proof;
the old proof is inactive in a block comment. No hypothesis strengthened,
no frozen relation changed. Closed-cycle and acyclicity relocation remain
independent of this false WF result; final complete audit will enumerate
owned/direct/dependent companions and upstream public callers.

Initial counterexample simplification needed both `Value.loans` and
`Values.loans`; ordinary missing unfolding, no tactic bug.
**Saved:** EntryReloc and complete counterexample in reserved scratch.

### Checkpoint 2 — Frame.Scope fully proved

Added actual-write scope transport for all three new direct reorganization
rules and literalValue operand scope. New auxiliary `scope_expandSymb` proves
binder/frame scope unchanged by induction on environment elements, using
`scope_cons_binding` and `congrArg ((binderScope binder).toList ++ ·) ih`.

Ordinary switch now uses the unchanged source environment directly (its
premise is Place, not EvalOp). Symbolic switch transports scope through
RawRefine then expandSymb, splitting the selected Boolean branch before
recursive scope_block. The fuel/statement-size measure is unchanged; explicit
size simplifications handle both selected blocks. Removed actionable unused
switch size simp argument from the match branch. A first `split at heval with`
was a syntax error; `split at heval` followed by named `case isTrue/isFalse`
is accepted. Actual-file MCP passes with no diagnostics. No statement,
runtime grammar or scope predicate changed. **Saved:** yes.

### Checkpoint 3 — Abort, operand graph, overwritability repaired

Abort literal helper's old ill-typed `.lit lv` is now
`.lit ⟨false, lv⟩`, faithfully matching the actual ordinary-literal operand
rule. The arbitrary literal premise/range is preserved; no singleton case
made vacuous. Both witness values and default false literal use the wrapper.
This is the authorized auxiliary datatype-interface migration.

BorrowDepOp: added symbolic/conditional edge-head impossibility, copied
symbolic scalar case, copied conditional actual-payload induction, and
impossible conditional read case when the source is a mutable borrow.
Copy's alternative BC annotation is never treated as a physical child.

Overwritable: symbolic is directly overwritable; conditional uses the actual
`.ifThenElse` read, WF/lifetime first conjuncts, and
`hc.read_without_cycle hread (by simp)` before the existing size induction.
No frozen overwritability predicate or cycle guarantee changed.
All three actual-file MCP checks pass without diagnostics. **Saved:** yes.

### Checkpoint 4 — Access and refinement support proved

Access: new symbolic/conditional source heads are incompatible with reserved
loan/borrow images, so constructor-equality elimination closes them. Removed
the obsolete unused `BC.Literal.Val.toType` simp argument. No conditional
source Place rule invented.

ConstructorViewFrozen: symbolic annotations are lifetime-free; conditional
type substitution recursively proves both actual BC branches frozen, with
`Finset.mem_union_left/right` transporting each branch's lifetime premise.
Existing no-empty-lifetime/type-argument hypotheses unchanged.

RefinementViews: physical conditional writes preserve toBC by recursively
rewriting only actual payload conversion (`hread.after_child rfl`, then
`simp only [Value.toBC, hb]`). New shared-typing heads cannot be source shared
borrows in borrow_views_aux and are eliminated via their exact equality
premises. This is not the false general shared-view preservation claim.
All three modules pass actual-file MCP with no diagnostics. **Saved:** yes.

### Checkpoint 5 — Ending work slice converged

Basic, SequenceLinks and SubtypeStepsPreservation elaborate unchanged (actual
MCP success, no diagnostics). Their inherited dependencies still require the
final axiom audit; compilation alone is not a standard-only claim.

Work: new private `literal_toBC_size_le` proves
`sizeOf lv.toBC ≤ sizeOf lv` for both transparency flags and all three raw
literal classes. Scalar/symbolic conversion-size bounds use it; conditional
bounds apply the existing actual-payload size induction and both orientations.
The reviewed unowned transportWork measure is unchanged and already charges
symbol IDs, literal wrapper, conditional actual work and BC annotation size.

Only owned private `Value.transportWorkAt` gains the faithful physical
`(.ifThenElse _ _ v _, .ifThenElse)` clause. Read and write balance extend by
the actual child IH, `simp only [Value.transportWork, Value.transportWorkAt]`,
then omega. No readiness invariant, namespace-size preservation, or layout
physical traversal assumed. Actual-file Work MCP passes without diagnostics.
**Saved:** yes;12 roots processed.

### Checkpoint 6 — Retargeting agreement needs physical observation transport

Reorg.Subtype's mechanical cases are repaired. Its full environment WF
reconstruction needs both agreement fields. Unlike EntryReloc's loan-only
interface, actual LLBCα Subtype never invents physical symbolic IDs or changes
their concrete literals; conditional removal only discards guards. Therefore
this target is not classified false.

Added private proof-only `NamespaceAtom` and `Value.namespaceAtoms` recording
raw literals, (symbol ID, concrete literal), and (conditional ID, bit), traversing
actual physical payloads only. Plain literal atoms are needed to justify
the symbolicSubtype rule's inner literal-subtyping premise. BC annotations,
future types and layout fields are deliberately absent.

`Subtype.namespaceAtoms` proves target-list subset of source-list using the
actual mutual recursor, with the Forgettable motive True. Transitivity composes
membership functions; virtual-loan dead-left chains the stored sequence IHs;
tuple/ADT use actual indexwise IHs. SymbolicSubtype preserves raw literal by
singleton membership; conditional congruence adds the same head atom and
elimination takes a tail subset. No source WF/agreement assumption added.

Initial dead ends: ordinary induction cannot handle mutually inductive
Subtype; use `Subtype.rec` with both motives. Option.toList.flatMap loses
the generated recursive-size evidence; explicit option matching fixes it.
The observer is well-founded, so explicit equation simplification is needed.
Dead-borrow option cases must be split before those equations fire.
Generic `.trans` on list subsets resolved a deprecated set-order constant;
compose the membership functions explicitly instead. One actionable intro
merge warning fixed. Current fragment diagnostics have no errors; the main
WF record still awaits read-observation bridges. **Saved:** actual source.

### Checkpoint 7 — Retargeted environment symbol agreement proved

Entire Reorg.Subtype now passes actual-file MCP with no diagnostics. All old
statements and retarget invariants remain exact.

Private `NamespaceAtom.At` recognizes the physical head represented by an atom.
`Value.namespaceAtoms_read` realizes every recorded atom by a real physical
Read, using strong induction on Value size; wrappers prepend their actual
path element, tuple/ADT choose the actual indexed child, and conditional
observations use either the root or actual ↓if child. `Read.namespaceAtoms`
proves every read's observations are in its physical source.

`BindingRetargets.namespaceOrigin` combines target-root lookup, the binding's
real Subtype, and these two read lemmas. The specialized `symbolicOrigin`
returns a source read with the SAME ID and concrete literal (possibly a
different transparency flag); `conditionalOrigin` returns the SAME ID/bit.
The frozen agreement fields follow:
```lean
exact he₀.symm.trans ((hwf.symbolicAgreement hr₀ hr₁).trans he₁)
exact he₀.symm.trans (hwf.symbolicConditionalAgreement hr₀ hr₁)
```

No blanket agreement assumption, symbol uniqueness, loan-free inference,
conditional BC projection, or known false support was introduced. All new
observer/helper declarations are private and proof-only. Existing taint in
the old shared-view part, if any, will be separately enumerated by final
compiled audit.

Debugging: list membership needed `List.not_mem_nil, or_false`, rather than
an unused mem_singleton after mem_cons already expanded it. Dot notation on
a List.Forall₂ premise searches List.Forall₂, not BindingRetargets; use explicit
`BindingRetargets.namespaceOrigin h`/`symbolicOrigin hpointwise` calls.
**Saved:** complete source, no pending goals in Reorg.Subtype.

### Checkpoint 8 — Borrow relocation and graph frontier proved

MutBorrowReloc: three new conditional read/write alternatives are impossible
at fixed reserved-loan/mutable-borrow heads. The full WF theorem derives both
agreement fields by pulling the two actual symbolic/conditional reads back
with `mutBorrowReloc_in_simple ... (by simp)`, then applying the original
environment agreement. Its restricted MutRead cannot descend into a
conditional; no freshly invented symbolic value is involved.

SharedPlace elaborates unchanged. RvalueBorrowGraph adds real literalValue
operand behavior; first UNKNOWN MCP response was retried and yielded the
actionable missing constructor. BorrowGraphCut likewise retried UNKNOWN,
then added only impossible symbolic/conditional owner-head cases. Its graph
cut definition is unchanged.

AssignmentZeroLoans handles symbolic scalar zero counts, actual conditional
payload recursion under moveability/WF/lifetime/closed-cycle premises, conditional
copy, and singleton-literal operands. All four changed modules and SharedPlace
pass actual-file MCP without diagnostics. **Saved:** yes;18 roots processed.

### Checkpoint 9 — Nineteen-root elaboration frontier reached

ReservedFutureView adds only the new impossible physical ifThenElse projection
to its two exact single-child-equation proofs. Existing future/activation
observers and all statements are unchanged. MCP passes without diagnostics.
All19 roots now elaborate; EntryReloc has the one independently refuted direct
admission documented above. No other new admission introduced.

Next: one final19-root build/individual timings, complete compiled-constant
axiom audit (including inherited false support), source freeze/definition/
import/default-reachability checks, regression preservation and scratch cleanup.
This is not a general-simulation success claim. **Saved:** all changes on disk.

### Checkpoint 10 — Complete audit exposes one more OWN false wrapper

Final19-root build passed870 jobs in8.540s; per-file maximum4.331s.
Complete owned compiled audit scans888 constants:878 standard-only,10 tainted.
Initially1 direct admission (EntryReloc),9 inherited dependencies:
2 in SubtypeStepsPreservation and7 in Reorg.Subtype. Compiled namespace-module
isolation passes. No old loan-free insertion or box-peeling admission is used
by an owned result.

The owned `SubtypeSteps.sharedSubtype_of_le_true` is itself false, not merely
an unknown use of an upstream admission. Independently checked
`subtypeStepsSharedOfLeCounterexample` proves ALL hypotheses: empty declaration
context, identical Γ/Γwf/Γ′ with all three reflexive context inequalities,
existential source WF in BOTH modes, real Symbolic-Elim subtype step from
`symbolic 0 ⟨false,bool true⟩` to `lit ⟨false,bool true⟩`, source shared view
`symbolic 0 bool`, and impossibility of that target view by named rule cases.
Standard three axioms only; actual goal query closes, #print axioms clean.

Per the false-target policy, the private owned theorem now has a precise
TODO+sorry instead of its old use of refuted SharedSubtypeVT.subtype_of_le.
Its public `SubtypeSteps.sharedSubtype_of_le` wrapper remains unchanged.
Thus final taint classification is2 direct admissions,8 dependents, same10
affected constants. No public theorem weakened. A narrow fact cannot restore
this wrapper: its exact premises admit the displayed Symbolic-Elim step.

The7 Reorg.Subtype results still inherit the previously existing
`SubtypeSteps.sharedSubtype` admission through private
`RetargetedBindings.sbToSl`; new symbol-agreement fields and all their private
helpers are standard-only. Those7 overall results are NOT claimed proved.
Will recheck this one changed module and rerun the complete audit after the
localized false-wrapper annotation, rather than another19-root build.
**Saved:** source, report, both full counterexamples in scratch.

### Checkpoint 11 — Final audit/regressions, exact inherited dependency graph

Localized SubtypeStepsPreservation confirmation:784 jobs,3.362s; final isolated
file3.135s, only its documented admission warning. Complete scratch MCP rerun
passes;888 owned constants remain878 standard-only/10 affected. Positive
regressions check conditional false-branch symbolic transparency widening and
conditional elimination for both Boolean orientations. All four regression/
counterexample theorems use only the standard three axioms.

`open private ... from ...` makes private names usable by explicit application,
not field notation; regression calls use `Value.namespaceAtoms` and
`Subtype.namespaceAtoms` explicitly. Conditional-elimination's BC identity
premise needs ordinary conversion simplification, not rfl across the opaque
toBC definition. Separate lean_verify confirms `wf_mutBorrow_relocate` and
`Call.scope_stmt` standard-only with no warnings. lean_verify cannot parse a
generated private name's numeric segment; the complete module-index/collectAxioms
audit and private-helper regression cover it instead. One ranged MCP query
had a server formatting error; retry and final full diagnostics succeeded.

**All10 affected source declarations (no extra tainted compiler companions):**

1. `Call.wellFormed_relocate` — direct new documented admission; independent
   counterexample above. No owned dependent.
2. private `SubtypeSteps.sharedSubtype_of_le_true` in
   SubtypeStepsPreservation — direct documented admission replacing inherited
   false SharedSubtypeVT.subtype_of_le use.
3. `SubtypeSteps.sharedSubtype_of_le` — depends on2, unchanged public wrapper.
4. private `RetargetedBindings.sbToSl` in Reorg.Subtype — existing direct use
   of upstream `SubtypeSteps.sharedSubtype` in RetargetSharedUnique (whose
   private `sharedSubtype_true` is admitted).
5. `RetargetedBindings.wellFormedAndLive` — depends on4.
6. `RetargetedBindings.simInvariant_of_permissive` — depends on5.
7. private `RetargetedBindings.simInvariant` — depends on5.
8. `Env.exists_retargeted_subtype` — depends on7.
9. `Env.exists_retargeted_subtype_withCurFrame` — depends on7.
10. `Env.exists_retargeted_sim` — depends on8.

Ordinary names above have prefix `BorrowCheck.LLBCA.`. Private2 has prefix
`_private.BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.SubtypeStepsPreservation.0.BorrowCheck.LLBCA.`;
private4/7 prefix
`_private.BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype.0.BorrowCheck.LLBCA.`.
No repaired result uses six extraction admissions, old box peeling, or
wf_consAnon_loanFree. No other nonstandard axiom occurs.

The existing shared-borrow proof gets only a general SubtypeSteps chain for
the retargeted loan payload. The new namespace-origin fact proves retained
observations come from the source, NOT that every old symbolic shared view
survives elimination. Thus it cannot honestly replace the false
`hsteps.sharedSubtype` call. No stronger target-preservation premise is present
at that step; no such premise was added. The7 entire results remain tainted,
even though their new agreement fields are independently standard-only.
The source now explicitly comments on this inherited blocker.

Immediate out-of-scope source consumers of EntryReloc's admission:
`Call.callee_entry` (Call/Entry/Entry.lean);
`Call.popFrame_invariant_held` and its wrapper `Call.popFrame_invariant`
(Call/Return/Pop.lean); private `Call.named_result_source`, consumed by
`Call.held_moveable_write_acyclic` (Call/Return/HeldRestoreAcyclic.lean).
They are read-only future repair targets, not compiled/claimed verified here.

### Complete module audit, timings and assignment deltas

Paths are under Sim unless prefixed Typing. All counts include generated/private
companions, not just source theorem declarations.

| Module | +/− lines | Constants | Affected | Isolated seconds |
|---|---:|---:|---:|---:|
| Call/Entry/EntryReloc | 11/2 | 7 | 1 direct | 3.182 |
| Call/Frame/Scope | 38/3 | 72 | 0 | 3.577 |
| Call/Outcomes/Abort | 3/3 | 15 | 0 | 3.127 |
| Operand/BorrowDepOp | 18/2 | 16 | 0 | 3.334 |
| Overwritable | 11/1 | 16 | 0 | 3.171 |
| Paths/Access | 5/3 | 13 | 0 | 3.344 |
| Refinement/Constructors/ConstructorViewFrozen | 8/0 | 25 | 0 | 3.366 |
| Refinement/RefinementViews | 4/1 | 6 | 0 | 3.119 |
| Reorg/EndLifetimes/Core/Basic | 0/0 | 14 | 0 | 3.057 |
| Reorg/EndLifetimes/Core/Work | 35/6 | 207 | 0 | 3.794 |
| Reorg/EndLifetimes/Preservation/SequenceLinks | 0/0 | 17 | 0 | 3.058 |
| Reorg/EndLifetimes/Preservation/SubtypeStepsPreservation | 11/1 | 6 | 1 direct,1 dependent | 3.135 |
| Reorg/Subtype | 341/1 | 265 | 7 inherited | 4.116 |
| Rvalue/MutBorrowReloc | 17/3 | 23 | 0 | 4.331 |
| Rvalue/SharedPlace | 0/0 | 0 | 0 | 3.046 |
| BorrowGraph/RvalueBorrowGraph | 1/1 | 17 | 0 | 3.195 |
| BorrowGraph/BorrowGraphCut | 4/4 | 63 | 0 | 3.287 |
| BorrowGraph/AssignmentZeroLoans | 14/1 | 10 | 0 | 3.220 |
| Typing/ReservedFutureView | 2/2 | 96 | 0 | 3.137 |
| **Total** | **523/34** | **888** | **2 direct,8 dependent** | **max4.331** |

Basic, SequenceLinks and SharedPlace unchanged;16 sources edited. Final
header comparison finds only the approved ill-typed-to-wrapped-literal
auxiliary migration in `abort_literal_arguments`; all other existing theorem
headers match. All73 frozen hashes and23 protected declarations match.
Complete155-module source closure and compiled import scan exclude pending
NamespaceContracts/Bridges. Existing default proof aggregator reaches all19
roots, with no aggregator edit and no whole-aggregator build. Scoped whitespace
checks pass. **Saved:** yes.

### Reproducible complete counterexamples and positive regressions

The rule permitting the shared-view counterexample is **Subtype-Symbolic-Elim**
in canonical `doc/Proofs/llbca.typ` (mechanized as Subtype.symbolicElim). It
erases an ID without changing the concrete literal. The relocation counterexample
instead exploits the theorem's loan-only observation premise; it does not
require an evaluation or subtyping rule.

The following is the checked scratch proof source; every stated premise is
proved independently of the refuted theorems. `rootPath id π` definitionally
equals the displayed `⟨π.pos, π.projs⟩`.

```lean
import BorrowCheck.LLBCA.Proofs.Sim.Core.Helpers
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.SubtypeStepsPreservation

namespace BorrowCheck.LLBCA

private theorem noReadEmpty {π : Path} {v : Value}
    (h : EnvRead (⟨[]⟩ : Env) π v) : False := by
  cases h with
  | base hl hr => simp [Env.lookup, Env.bindings] at hl

private theorem emptyWellFormedAndLive (Γ : BC.LftCtx) :
    Env.WellFormedAndLive BC.DeclCtx.empty TyVarCtx.empty Γ ⟨[]⟩ where
  declsWf := by
    constructor
    · intro T td h
      cases h
    · intro f fd h
      cases h
  tyVarsWf := TyVarCtx.WellFormed.empty _ _
  bindingsWf := fun p hp => by cases hp
  mlToMb := fun hr => (noReadEmpty hr).elim
  mbToMl := fun hr => (noReadEmpty hr).elim
  cmlToCmb := fun hr => (noReadEmpty hr).elim
  cmbToCml := fun hr => (noReadEmpty hr).elim
  rlToRb := fun hr => (noReadEmpty hr).elim
  rbToRl := fun hr => (noReadEmpty hr).elim
  crlToCrb := fun hr => (noReadEmpty hr).elim
  crbToCrl := fun hr => (noReadEmpty hr).elim
  loanUnique := fun hr => (noReadEmpty hr).elim
  borrowUnique := fun hr => (noReadEmpty hr).elim
  sbToSl := fun hr => (noReadEmpty hr).elim
  symbolicAgreement := fun hr => (noReadEmpty hr).elim
  symbolicConditionalAgreement := fun hr => (noReadEmpty hr).elim
  allLive := fun p hp => by cases hp

theorem rootRelocationCounterexample (Γ : BC.LftCtx) :
    ∃ Ω Ω' : Env,
      Env.WellFormedAndLive BC.DeclCtx.empty TyVarCtx.empty Γ Ω ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormed BC.DeclCtx.empty TyVarCtx.empty Γ ∅) ∧
      Env.AllValidLifetimes Γ Ω' ∧
      (∀ {π v}, EnvRead Ω π v → EnvRead Ω' ⟨π.pos, π.projs⟩ v) ∧
      (∀ {π v}, v.loans ≠ [] → EnvRead Ω' π v →
        ∃ π₀, EnvRead Ω π₀ v ∧ (⟨π₀.pos, π₀.projs⟩ : Path) = π) ∧
      ¬ Env.WellFormedAndLive BC.DeclCtx.empty TyVarCtx.empty Γ Ω' := by
  refine ⟨⟨[]⟩, Env.consAnon
    (.tuple [.symbolic ⟨0⟩ ⟨false, .bool true⟩,
      .symbolic ⟨0⟩ ⟨false, .bool false⟩]) ⟨[]⟩,
    emptyWellFormedAndLive Γ, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Env.bindings_consAnon, Env.bindings_nil, List.mem_singleton] at hp
    subst p
    exact ⟨trivial, trivial, trivial⟩
  · intro p hp
    simp only [Env.bindings_consAnon, Env.bindings_nil, List.mem_singleton] at hp
    subst p
    exact ⟨trivial, trivial, trivial⟩
  · intro π v hr
    exact (noReadEmpty hr).elim
  · rintro ⟨pos, projs⟩ v hn hr
    cases pos with
    | zero =>
        rw [consAnon_envRead_zero] at hr
        have he : v.loans = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro ℓ hℓ
          have hm := hr.loans_subset ℓ hℓ
          simp [Value.loans, Values.loans] at hm
        exact (hn he).elim
    | succ pos =>
        rw [consAnon_envRead_succ] at hr
        exact (noReadEmpty hr).elim
  · intro h
    have he := h.symbolicAgreement
      (EnvRead.base (π := ⟨0, [.field 0]⟩) rfl (.fieldTuple rfl rfl rfl (.base rfl rfl)))
      (EnvRead.base (π := ⟨0, [.field 1]⟩) rfl (.fieldTuple rfl rfl rfl (.base rfl rfl)))
    cases he

private theorem literal_no_symbolic_view {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {lv : Literal} {s : SymbolId} {l : BC.Literal.Ty} :
    ¬ SharedSubtypeVT D Δ Γ (.lit lv) (.symbolic s l) := by
  intro h
  cases h with
  | lit hv ht => cases ht
  | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
  | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv | deadShrBorrowSkip hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | resLoan hv | resBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | activatedResLoanSkip hv | activatedResBorrowSkip hv | shrLoan hv | box hv
  | botBot hv | botEnter hv | adt hv | cons hv | shrLoanLeft hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | ifThenElseElim hv => cases hv
  | bot ht | mutLoanRight ht | shrLoanRight ht | mutBorrowDeadRight ht
  | shrBorrowDeadRight ht | resLoanDeadRight ht | resBorrowDeadRight ht => cases ht

theorem subtypeStepsSharedOfLeCounterexample (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    BC.DeclCtx.empty.WellFormed ∧
    BC.Ctx.Le Γ Γ ∧ BC.Ctx.Le Γ Γ ∧ BC.Ctx.Le Γ Γ ∧
    (∃ Α, (Value.symbolic ⟨0⟩ ⟨false, .bool true⟩).WellFormed
      BC.DeclCtx.empty Δ Γ Α true) ∧
    (∃ Α, (Value.symbolic ⟨0⟩ ⟨false, .bool true⟩).WellFormed
      BC.DeclCtx.empty Δ Γ Α false) ∧
    SubtypeSteps BC.DeclCtx.empty Δ Γ
      (.symbolic ⟨0⟩ ⟨false, .bool true⟩) (.lit ⟨false, .bool true⟩) ∧
    SharedSubtypeVT BC.DeclCtx.empty Δ Γ
      (.symbolic ⟨0⟩ ⟨false, .bool true⟩) (.symbolic ⟨0⟩ .bool) ∧
    ¬ SharedSubtypeVT BC.DeclCtx.empty Δ Γ
      (.lit ⟨false, .bool true⟩) (.symbolic ⟨0⟩ .bool) := by
  exact ⟨(emptyWellFormedAndLive Γ).declsWf, .refl Γ, .refl Γ, .refl Γ,
    ⟨∅, trivial⟩, ⟨∅, trivial⟩,
    .step (Α := ∅) (Λ := ∅) (.symbolicElim rfl rfl),
    .symbolicSubtype rfl rfl (.lit rfl rfl (.refl rfl)), literal_no_symbolic_view⟩

open private Value.namespaceAtoms Subtype.namespaceAtoms
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype

theorem namespaceAtomsTransparencyRegression
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (s : SymbolId) :
    Value.namespaceAtoms (.ifThenElse s false (.symbolic s ⟨false, .bool true⟩) (.lit .bool)) ⊆
      Value.namespaceAtoms (.ifThenElse s false (.symbolic s ⟨true, .bool true⟩) (.lit .bool)) := by
  exact Subtype.namespaceAtoms (Subtype.ifThenElse (D := D) (Δ := Δ) (Γ := Γ) (Α := ∅) (Λ := ∅)
    rfl rfl (.symbolicSubtype rfl rfl (.literalValue rfl rfl)) (.refl rfl))

theorem namespaceAtomsEliminationRegression
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (s : SymbolId) (b : Bool) :
    Value.namespaceAtoms (.symbolic s ⟨false, .bool true⟩) ⊆
      Value.namespaceAtoms (.ifThenElse s b (.symbolic s ⟨false, .bool true⟩)
        (.symbolic s .bool)) := by
  exact Subtype.namespaceAtoms (Subtype.ifThenElseElim
    (D := D) (Δ := Δ) (Γ := Γ) (Α := ∅) (Λ := ∅) rfl (.refl rfl)
      (.refl (by simp [Value.toBC, Literal.toBC, BC.Literal.Val.ty])))

end BorrowCheck.LLBCA
```

### Final handoff — 2026-09-30 07:15 UTC

Nineteen-root frontier elaborates;16 modules edited,3 unchanged.
Exact per-file deltas/axiom counts/timings are in the table above.
The full constant audit is878 standard-only,2 direct documented false
admissions,8 dependent source results, and0 additional tainted compiler
companions. Both false statements are independently refuted with every
hypothesis checked; all new observation-transport proofs are standard-only.

Final owned non-proof declaration comparison against baseline finds exactly
one old definition changed: private `Value.transportWorkAt` gets its faithful
actual conditional path case. Every old invariant/spec/relocation/readiness/
scope/graph-cut definition is unchanged. Fresh private physical observers
do not alter any language rule. Frozen73/23 checks,155-module isolation,
default reachability, existing-theorem-header comparison and whitespace
checks pass. Final Reorg.Subtype MCP still succeeds without diagnostics after
the explanatory inherited-blocker comment.

No new namespace-contract dependency/wiring, no unowned source/reference/
generator/skill/prior report/manifest/git mutation, no full-project build or
general simulation claim. No annotations changed, so no document generation.
Scratch removed at handoff; all counterexamples/regressions are retained here.
Saved and ready for independent review.
