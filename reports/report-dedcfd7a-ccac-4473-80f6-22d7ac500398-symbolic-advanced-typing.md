# Advanced annotated typing repair

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-30 02:42 UTC

### 1 — Scope, authority and baseline

Own only Typing/WellFormedSubtype, SharedSubtypeTrans,
SharedViewPreservation, TransportLiveSubtypeBackward, TransportSubtypeBackward
and Sim/Reorg/EndLifetimes/Core/TargetSupport. All previous sources/reports
read-only; no nested agents, git mutations, or rule/invariant changes.

All73 current frozen source hashes match approved presentation exceptions.
The supplied validator confirms all23 protected declarations. Complete
individual root closures exclude all three pending raw-representation modules
and all four admitted extraction-chain modules.

Proceed topologically. Distinguish proof fallout from genuine symbolic
shared-view loss; counterexamples must include valid-source premises and
standard-only independent proofs. All meaningful statements/invariants stay
fixed; faithful auxiliary observer clauses are the only authorized definition
extensions. Report saved before source edits.

### Checkpoint 1 — Permissive WF subtype preservation

WellFormedSubtype passes whole-file MCP, no diagnostics/admissions. Added
literal/symbolic trivial target cases and both conditional subtype rules.
Congruence preserves actual WF via IH, alternative WF via BC subtyping, and
cross-branch compatibility by:
```lean
(hwf.2.2.subtype hD hinner hwf.1 hinnerWf).compat
  (ht.toCompat hD hwf.2.1)
```
Elimination uses the actual-payload IH. Context weakening, loan-set indices,
and the existing permissive-mode conclusion remain unchanged. Source saved.

### Checkpoint 2 — Shared transitivity structural continuation work

SharedSubtypeTrans's `loanPayload` now handles conditional elimination by
descending through its actual premise and composing the alternative BC
premise with killed-loan elimination. Literal/symbolic/conditional-congruence
targets cannot equal a mutable-loan root.

Added a private proved `SharedSubtypeVT.literal_view`: an annotated literal
shared-below a BC literal yields exactly the underlying BC.SharedSubtype
premise. Proof is explicit constructor inversion (`lit` returns its premise;
all other cases contradict source or target head). MCP goal at its final
line144 reports `goals_after: []`; the preceding loanPayload prefix is clean.
This avoids unnecessary recursion from symbolic sources to synthetic literal
values and is not an oracle or new normal-form constructor.

The old primitive BC composition cases now commute conditional elimination
through the existing smaller-actual-value IH and compose the alternative
premise with their locally proved `hstep`/`htuple`/`houter`. Symbolic and
conditional-congruence intermediate heads are impossible in those old cases.
Removed obsolete `BC.Literal.Val.toType` simp arguments where no longer used.

MCP initially returned repeated empty UNKNOWN ranges; prescribed per-file
fallback displayed missing new constructor cases, not a mathematical
obstruction. No file-pass claim yet. Remaining work: new BC literal/symbolic/
conditional composition cases and conversion-as-shared-view cases.
Source saved; main transitivity proof still incomplete.

### Checkpoint 3 — Shared transitivity and deterministic shared views proved

SharedSubtypeTrans now passes **whole-file MCP with no diagnostics**. Public
`SharedSubtypeVT.trans` and `Value.WellFormed.shared_toBC` are fully proved.
All five new BC right-rule cases are explicit. Literal widening composes
the existing literal BC premise; symbolic elimination preserves the literal
view; symbolic congruence composes underlying literal views. Conditional
congruence/elimination compose actual and alternative premises according to
the true/false orientation. Nested conditional elimination and existing
virtual wrappers descend through the smaller physical value; stored loan/
reserved views use the frozen BC transitivity constructor.

No new normal form, cut constructor, or arbitrary oracle was introduced.
The same outer value-size induction and BC-derivation induction remain.
Literal conversion-as-shared-view now supplies its primitive BC reflexivity
premise; symbolic and both conditional orientations are explicit.

One edit-tool dead end: repeated unanchored `cases h with` patch hunks matched
the earlier keyBorrow split despite indentation, duplicating its new cases
and missing the final ADT-struct split. MCP reported duplicate alternatives.
Removed the duplicate using unique surrounding context and patched the final
split with its unique `adtStruct` hstep context. This was patch matching, not
a Lean tactic defect. One argument-name typo `δ` was corrected to `Δ`.

File saved. No admissions in the first two owned modules. Next: independently
test the suspected preservation counterexample before repairing that family.

### Blocker 1 — Ordinary subtyping does not preserve every symbolic shared view

The private `SharedSubtypeVT.subtype_structural` and both public wrappers
`SharedSubtypeVT.subtype` / `subtype_of_le` are false with the frozen rules.
Choose D.empty, any Δ/Γ, empty enclosing/loan sets, and all three contexts equal:
```text
source = symbolic ⟨0⟩ ⟨false, bool true⟩
target = lit ⟨false, bool true⟩
shared view = symbolic ⟨0⟩ bool
```
The declaration context is well formed (no declarations). The source is WF in
both strict and permissive modes. SharedSubtype-Symbolic-Subtype supplies the
symbolic view using literal reflexivity. Subtype-Symbolic-Elim removes the
physical symbol. A plain literal has no shared symbolic view: explicit
inversion of every SharedSubtypeVT constructor contradicts its source or
target head. Context-inclusion premises specialize to reflexivity, so they
do not avoid the counterexample.

Reserved scratch imports **definition modules only**
(`LLBCA.WellFormed`, `BC.DeclWellFormed`). MCP verified
`symbolicPreservationCounterexample` with all these premises and the negated
conclusion; axioms exactly `[propext, Classical.choice, Quot.sound]`.
No preservation theorem or admitted extraction helper is used.

Missing condition: preserving a physical symbol demanded by the shared view.
Frozen ordinary subtyping expressly permits discarding it. No rule or invariant
will be adjusted. Retain the false structural/public statements, put a precise
TODO+sorry at the structural core, and move on. Keep the old structural proof
as an explicitly inactive block comment for recovery, rather than pretending
missing new cases can establish the refuted guarantee. The independent
stored-view chain theorem has an explicit `hsteps` premise and remains true.
Counterexample/source/report saved.

### Checkpoint 4 — Cleanup support extended faithfully

TargetSupport passes complete-file MCP, no diagnostics/admissions.
`endingLifetimes` adds symbolic `[]` and conditional actual-child recursion.
`NoHardPendingIn` adds symbolic True and the actual child's unchanged predicate.
All old clauses, lifetime-inclusion/count hypotheses, and definitions of
hardCountIn itself remain exact. Embedded BC metadata remains separately
normalized, as the existing support definition documents.

Repaired the exact countP characterization, hard/soft support liveness
equivalence, and hard-count equations. Added simp theorems:
```lean
(Value.symbolic s lv).hardCountIn Γ = 0
(Value.ifThenElse s b v τ).hardCountIn Γ = v.hardCountIn Γ
```
Both are instances of the proved `Value.hardCountIn_eq`. No classifier
weakening or synthetic traversal. Source saved.

SharedViewPreservation has its precise TODO admission at the refuted core;
both activated payload helpers gain only impossible new source-head cases.
MCP currently reports the intentional admission warning and no errors, but
its success flag is still false; full-file verification remains pending.

### Checkpoint 5 — Exact literal materialization support

TransportLiveSubtypeBackward adds syntax-work cases:
symbolic costs `2 + sizeOf s + sizeOf lv` (one spare unit funds focused literal
elimination); conditional costs its syntax/annotation size plus actual work.
The physical-validity-to-no-hard proof descends through the actual conditional
payload and treats symbolic as a lifetime-free leaf.

Two new private helpers are proved:
- `Literal.singleton_inv`: `lv.toBC = .val lit → lv = ⟨true, lit⟩`.
  Split wrapper transparency and concrete literal kind; an opaque scalar type
  cannot be a singleton.
- `Literal.materialize_tf`: a TF subtype from `.lit lv.toBC` to `.lit l`
  yields a literal `lv'`, real annotated literal subtyping, exact `lv'.toBC=l`,
  and **equal wrapper size**. Only reflexivity and singleton widening survive
  explicit TF constructor inversion. Widening returns the same concrete
  literal with transparency false.

MCP at helper's last line505 reports `goals_after: []`; no earlier errors are
reported. All18 old conversion inversions now explicitly reject new symbolic/
conditional BC heads. Remaining core goals are the six new TF constructors.
No public statement, support premise, or count bound changed. Source saved.

### Checkpoint 6 — Backward materialization core fully proved

TransportLiveSubtypeBackward now passes **whole-file MCP without diagnostics**.
`transportSubtypeBackwardCore`, its exact future-sequence half, and the no-hard/
live specializations are proved with unchanged hypotheses/conclusions.

New TF cases:
- `literalValue`: singleton inversion gives the same concrete literal with
  transparency false; exact image, WF, validity, work and zero hard count.
- `symbolicSubtype`: `Literal.materialize_tf` updates only the literal
  annotation, retains the same ID, and gives equal annotation size.
- `symbolicLeft` and primitive `symbolicElim`: one focused helper removes the
  real symbol with annotated Symbolic-Elim, recurses on its literal image,
  then composes real annotated steps. The transitivity loan-set union is
  explicitly simplified using the symbolic source's empty loan set.
- Conditional congruence: recurse on the actual branch (left iff true), update
  the other BC annotation with its own subtype premise, and rebuild the same
  ID/bit wrapper. Conditional elimination uses the actual IH and the other
  premise rewritten with the exact resulting image.
- Hidden mutable/reserved/shared-loan sources reuse the existing verified
  materialization helpers; no synthetic physical extraction is used.

All exact work and checking-context hard-count bounds close with the original
induction contract. The new symbolic potential's spare unit funds literal
descent; conditional descent strictly removes its wrapper. No NoHardPending
condition was weakened or added to the public core.

Resolved errors/dead ends:
- `subst v`/`subst τ` could select an outer same-named local inside the large
  nested induction; `subst hv`/`subst hτ` use the actual equality premises.
- In `toBC_cases.tuple`, the last premise is a pointwise function, not the
  head equality. Split that named case explicitly and `cases ht` rather than
  blindly `cases` the final introduced hypothesis.
- Removed obsolete concrete-literal `toType` simp arguments; added the two
  impossible new Forgettable cases in reserved-left inversion.
- The enlarged ~4500-line core reached the aggregate200000 heartbeat budget
  near its final field materialization. Scoped its budget to400000; no tactic
  bug or broad automation change. Final file timing must still be below60s.

Source saved. The backward slice does not import the admitted shared-view
preservation module or any prior extraction/raw module.

### Checkpoint 7 — Six-target validation and complete axiom audit

TransportSubtypeBackward validates untouched. Its two empty unsuccessful MCP
responses required the prescribed per-file fallback, which exited0 without
diagnostics. SharedViewPreservation's persistent inconclusive MCP flag required
a definitive per-file check too; it exits0 with exactly the intentional
structural-core admission warning.

Final targeted build: **774 jobs,3.548s**, success. Warnings are the known unused
private BC `box_right_peel` and the single admitted shared-view structural core.
Individual isolated elaboration:

| Module | Seconds | Audited owned constants |
|---|---:|---:|
| Typing/WellFormedSubtype | 3.434 | 14 |
| Typing/SharedSubtypeTrans | 8.920 | 92 |
| Typing/SharedViewPreservation | 3.223 | 35 |
| Sim/Reorg/EndLifetimes/Core/TargetSupport | 3.769 | 254 |
| Typing/TransportLiveSubtypeBackward | 11.636 | 351 |
| Typing/TransportSubtypeBackward | 3.077 | 2 |

Reserved-scratch actual-file MCP audited every constant defined by the six
modules, including private/compiler helpers, with `Lean.collectAxioms`:
```text
Audited 748 constants; sorryAx dependents:
  BorrowCheck.LLBCA.SharedSubtypeVT.subtype_of_le
  BorrowCheck.LLBCA.SharedSubtypeVT.subtype
  _private.BorrowCheck.LLBCA.Proofs.Typing.SharedViewPreservation.0.BorrowCheck.LLBCA.SharedSubtypeVT.subtype_structural
Other nonstandard axioms: []
Excluded imported modules: []
```
Thus **745 standard-only constants**, **one direct admission**, and precisely
**two dependent public claims**, themselves refuted by the same counterexample.
No independently true result in this owned slice relies on admitted support.
In particular, shared transitivity, conversion-as-shared-view, the explicit
stored-view chain, backward materialization core, and all backward sequence
interfaces use only `[propext, Classical.choice, Quot.sound]`.

The compiled header exclusion scan covers all3 raw-representation roots and
all4 admitted extraction-chain modules. The backward slice also excludes the
newly admitted SharedViewPreservation module. Separate `lean_verify` checks of
shared transitivity and backward core report standard axioms and no warnings.
Maximum file time11.636s; the scoped400000 heartbeat budget does not conceal
a slow elaboration.

### Checkpoint 8 — Independent counterexample and positive regressions

The counterexample was first checked with only definition imports. Its exact
reproducible Lean proof (namespace BorrowCheck.LLBCA):
```lean
private theorem literal_has_no_symbolic_view {D : BC.DeclCtx} {Δ : TyVarCtx}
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

theorem symbolicPreservationCounterexample (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    BC.DeclCtx.empty.WellFormed ∧
    (Value.symbolic ⟨0⟩ ⟨false, .bool true⟩).WellFormed BC.DeclCtx.empty Δ Γ ∅ false ∧
    (Value.symbolic ⟨0⟩ ⟨false, .bool true⟩).WellFormed BC.DeclCtx.empty Δ Γ ∅ true ∧
    SharedSubtypeVT BC.DeclCtx.empty Δ Γ (.symbolic ⟨0⟩ ⟨false, .bool true⟩)
      (.symbolic ⟨0⟩ .bool) ∧
    Subtype BC.DeclCtx.empty Δ Γ ∅ ∅ (.symbolic ⟨0⟩ ⟨false, .bool true⟩)
      (.lit ⟨false, .bool true⟩) ∧
    ¬ SharedSubtypeVT BC.DeclCtx.empty Δ Γ (.lit ⟨false, .bool true⟩)
      (.symbolic ⟨0⟩ .bool) := by
  refine ⟨?_, trivial, trivial, ?_, .symbolicElim rfl rfl, literal_has_no_symbolic_view⟩
  · constructor
    · intro T td h
      cases h
    · intro f fd h
      cases h
  · exact .symbolicSubtype rfl rfl (.lit rfl rfl (.refl rfl))
```

After final build, positive actual-file MCP regressions used:
```lean
theorem symbolicBackwardRegression (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    ∃ out, Subtype BC.DeclCtx.empty Δ Γ ∅ ∅
      (.symbolic ⟨0⟩ ⟨true, .bool true⟩) out ∧ out.toBC = .lit .bool := by
  have hD := (symbolicPreservationCounterexample Δ Γ).1
  have hs : BC.Subtype BC.DeclCtx.empty Δ.toBC Γ ∅
      (.symbolic ⟨0⟩ (.val (.bool true))) (.lit .bool) :=
    .transRule (.symbolicSubtype rfl rfl (.literalValue rfl rfl)) (.symbolicElim rfl rfl)
  obtain ⟨out, hsub, he, hw, hl, hc⟩ :=
    (transportSubtypeBackwardCore (v := .symbolic ⟨0⟩ ⟨true, .bool true⟩)
      (Λ := ∅) (Γ' := Γ) hD (by simp [Value.loanSet, Value.loans])
      (allowDead := false) trivial trivial (by simp only [Value.toBC, Literal.toBC])
      (by simp only [BC.Value.AllValidLifetimes]) hs).1
  exact ⟨out, hsub, he⟩

theorem symbolicSharedCompositionRegression (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    SharedSubtypeVT BC.DeclCtx.empty Δ Γ
      (.symbolic ⟨0⟩ ⟨true, .bool true⟩) (.lit .bool) := by
  have hD := (symbolicPreservationCounterexample Δ Γ).1
  have hs : SharedSubtypeVT BC.DeclCtx.empty Δ Γ
      (.symbolic ⟨0⟩ ⟨true, .bool true⟩) (.symbolic ⟨0⟩ (.val (.bool true))) :=
    .symbolicSubtype rfl rfl (.lit rfl rfl (.refl rfl))
  exact hs.trans (Γwf := Γ) (Αwf := ∅) (allowDead := false) hD trivial
    (.transRule (.symbolicSubtype rfl rfl (.literalValue rfl rfl)) (.symbolicElim rfl rfl))
```
All three witnesses have exactly standard axioms; none uses the admitted
preservation claim. The backward test exercises the reviewed focused
normalizer on singleton-symbol widening followed by elimination.

An additional positive `conditionalBackwardRegression` verifies both branch
bits: from
`ifThenElse ⟨1⟩ b (symbolic ⟨0⟩ ⟨true, bool true⟩)
 (symbolic ⟨0⟩ (val (bool true)))`
the core produces a real annotated subtype with exact image `lit bool`.
Both BC branches widen/eliminate the same singleton symbol. Source WF and
all-lifetime validity are supplied explicitly; MCP confirms standard-only
axioms. The test required specifying `(s := ⟨1⟩)` on the BC conditional
elimination constructor, since otherwise the guard metavariable became
dependent on the Bool case split before unification.

Exact regression body, in the same scratch namespace as above:
```lean
theorem conditionalBackwardRegression (Δ : TyVarCtx) (Γ : BC.LftCtx) (b : Bool) :
    ∃ out, Subtype BC.DeclCtx.empty Δ Γ ∅ ∅
      (.ifThenElse ⟨1⟩ b (.symbolic ⟨0⟩ ⟨true, .bool true⟩)
        (.symbolic ⟨0⟩ (.val (.bool true)))) out ∧ out.toBC = .lit .bool := by
  have hD := (symbolicPreservationCounterexample Δ Γ).1
  have hs : BC.Subtype BC.DeclCtx.empty Δ.toBC Γ ∅
      (.symbolic ⟨0⟩ (.val (.bool true))) (.lit .bool) :=
    .transRule (.symbolicSubtype rfl rfl (.literalValue rfl rfl)) (.symbolicElim rfl rfl)
  have hw : (Value.ifThenElse ⟨1⟩ b (.symbolic ⟨0⟩ ⟨true, .bool true⟩)
      (.symbolic ⟨0⟩ (.val (.bool true)))).WellFormed BC.DeclCtx.empty Δ Γ ∅ false :=
    ⟨trivial, by simp only [BC.Value.WellFormed],
      .refl (by simp only [Value.toBC, Literal.toBC])⟩
  obtain ⟨out, hsub, he, hw', hl, hc⟩ :=
    (transportSubtypeBackwardCore (Γ' := Γ) hD
      (by simp [Value.loanSet, Value.loans]) hw
      (by simp [Value.AllValidLifetimes, BC.Value.AllValidLifetimes])
      (by cases b with
          | false => simp [Value.toBC, Literal.toBC]
          | true => simp [Value.toBC, Literal.toBC])
      (by simp only [BC.Value.AllValidLifetimes]) (.ifThenElseElim (s := ⟨1⟩) rfl hs hs)).1
  exact ⟨out, hsub, he⟩
```

### Final handoff — 2026-09-30 03:19 UTC

**Bounded outcome:** all6 targets elaborate. Five files changed; the small
TransportSubtypeBackward wrapper validates unchanged. The true WF,
shared-transitivity, deterministic-view, support/count and exact backward-
materialization obligations are proved. One false structural preservation
core is precisely documented and admitted; its two public wrappers inherit
that admission and are independently refuted too.

| File under LLBCA/Proofs | Added | Removed |
|---|---:|---:|
| Typing/WellFormedSubtype.lean | 17 | 0 |
| Typing/SharedSubtypeTrans.lean | 500 | 19 |
| Typing/SharedViewPreservation.lean | 24 | 11 |
| Sim/Reorg/EndLifetimes/Core/TargetSupport.lean | 22 | 2 |
| Typing/TransportLiveSubtypeBackward.lean | 480 | 20 |
| Typing/TransportSubtypeBackward.lean | 0 | 0 |
| **Total** | **1043** | **52** |

**Soundness accounting:** complete owned-module scan748 constants:
745 standard-only, one direct admission, two dependent false public
preservation claims. No true result in this batch is tainted. No raw
inversion, old extraction admission, or private box-peeling admission is
consumed by any owned constant. Callers outside the six-root boundary were
not newly validated and must not treat the preservation wrappers as proved.

**Checks:** all73 frozen hashes and23 protected declarations still match.
Source and compiled import scans exclude all pending raw/extraction modules.
Existing theorem-header comparison finds no changed old statement except
the explicitly authorized new constructor arms in the auxiliary
`Value.hardCountIn_eq` equation theorem. Main/public hypotheses and
conclusions, all old support equations, and all frozen rules/invariants
remain unchanged. Scoped whitespace checks pass.

Final build774 jobs; maximum file time11.636s. The independent definition-only
counterexample and all three positive symbolic/conditional regressions are
standard-axiom-only. Exact code and audit results are retained above.
Scratch removed. No prior source/report, reference, generator, skill, manifest,
index/history, or out-of-scope family was edited. No document generation was
needed. Sources/report saved; ready for independent review, not a
whole-repository or proof-completeness claim.
