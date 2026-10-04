# Focused source switch repair — 6829b946

**Status at 2026-10-01 10:09 UTC**

Direct parent handshake received. Sole production ownership is SourceExecution;
all other production modules are read-only. No global build, staging, commits,
reviewers, nested agents or broad sorry campaign. All theorem statements, rules
and maintained invariants remain frozen.

### 1 — Actual baseline and contracts

**Context:** SourceExecution/source_statement_step; complete twenty-fifth report;
SourceTransport, SourceCalls, BodyEvaluation, BC and LLBCα EvalStatement,
RawRefine, SharedAccessPreparation and environment invariant.

**Finding:** Actual MCP diagnostics reproduce precisely the ordinary operand
type mismatch at 105, cascading simp failure at 110, and missing symbolic case
at 41. No failed imports or warnings. The previous constructor assemblies are
already closed and will not be reproved.

**Goal:** Ordinary switch requires a literal-valued Place in the unchanged E.
Symbolic switch requires a separate BC symbolic read and actual Boolean Place,
RawRefine, expansion and same-fuel branch execution with full SourceResult.
The universal ht.statement is BC transport, not runtime execution.

**Current investigation:** Determine whether the original universal ht.reorg
permits an operation-specific realization through a reorganization probe.
BodyEvaluation's poison argument establishes symbol-free type-variable images
only; it does not remove unresolved conditionals from runtime E. The
SharedAccess counterexample already inhabits the full invariant with an
unresolved conditional on a shared place spine. This does not alone refute the
original source theorem because its explicit universal ht.reorg remains to be
inhabited.

**File saved to disk:** yes (report only); production unchanged.

### Checkpoint 1 — Necessary operational observation checked

**Context:** SymbolicSourceSwitchScratch/switch_execution_observation.

**Status:** proved; actual MCP diagnostics `success: true, items: []`.

**Finding:** Every runtime execution of a SWITCH, not just the intended
constructor, requires an immutable Place in the original E yielding either a
literal or a symbolic Boolean. This is a necessary frontier independent of
RawRefine, post-expansion image, branch fuel and SourceResult. In particular an
arbitrary preparatory Reorg from E cannot suffice: neither ordinary rule has a
pre-branch Reorg premise, and the symbolic rule observes E before RawRefine.

**Exact proof:** constructor inversion in saved scratch, explicit ordinary,
fallback and symbolic alternatives; impossible statement-shape alternatives
close with `cases hs`. Symbolic inversion uses `subst hl` followed by
`rcases hv with hv | ⟨s, hv⟩`; outputs are
`⟨_, _, hp, Or.inl ⟨_, hv⟩⟩` and
`⟨_, _, hp, Or.inr ⟨s, _, _, hv⟩⟩`.

**Remaining original-premise goal, now necessary rather than merely sufficient:**

```lean
∃ v π, Place (liftContext Γ Ξ σ.applyLft) E p .immut v π ∧
  ((∃ lv, v = .lit lv) ∨
    ∃ s transparent c, v = .symbolic s ⟨transparent, .bool c⟩)
```

**Dead ends audited:** `refinePlace_frameTransport` is restricted to ADT
constructor writes, not symbolic writes. Its shared preparation proof also
depends on the admitted shared-place kernel. It cannot be generalized merely
by changing the target constructor or invoked as a sound symbolic witness.
`head_lit_inv` applies to a held anonymous literal image, not a stored shared
view, so copying its proof into source-place reflection would omit its decisive
anonymous droppability/closed-cycle hypotheses.

**File saved to disk:** yes (scratch and report); production still unchanged.

### Checkpoint 2 — Ordinary observation is necessary, even allowing symbolic execution

**Status:** three additional sound helpers proved in actual scratch:
`access_lit_not_symbolic`, `envAccess_lit_not_symbolic`,
`ordinary_switch_execution_literal`. MCP full closed-prefix diagnostics were
`success: true, items: []`. No admissions or tainted semantic helper was used.

**Finding:** BC scalar access cannot yield both a literal type and a symbolic
type at the same place/capability, even when the path results differ. Thus an
ordinary-source switch with its transported literal access cannot evade the
literal Place obligation by using LLBCα's symbolic constructor. The necessary
original-premise frontier is strictly smaller than the prior sufficient
frontier: no HasType, branch execution, refinement or result postcondition.

```lean
∃ lv π_l,
  Place (liftContext Γ Ξ σ.applyLft) E p .immut (.lit lv) π_l
```

**Exact tactics:** scalar access induction is generalized over the capability
`k` (induction at the fixed index `.immut` failed with
`Invalid target: Index in target's type is not a variable`). Each explicit
access case inverts the second access. Matching projections use
`have he := hP.symm.trans hP'; cases he; exact ih hlit hs`; tuple/constructor
fields additionally use `Option.some.inj (hg.symm.trans hg')`. Literal base
uses `hlit.exists_lit` and impossible source-constructor equalities.
Environment access identifies the roots via
`Option.some.inj (hf.symm.trans hf')` and
`Option.some.inj (hl.symm.trans hl')`. Runtime symbolic inversion then closes:

```lean
| switchSymbolic hs hsymbol hp hl hv hr hb =>
    cases hs
    exact (envAccess_lit_not_symbolic ha hlit hsymbol).elim
```

**Concrete full-original-context attempts:** the original hD, hcall, hLower,
ht, hty, hf₀, hcs₀, hsig, hw, hinv, hb, hv, hsaved and source switch derivation
are all present in the saved experiment.

1. Transport the original immutable access, preserving singleton typing:

```lean
have hacc' := envAccess_subst_lift (ht.morph Ξ hsig) hacc
rw [isLitType_subst_eq hlit] at hacc'
simp only [substCapa] at hacc'
rw [← hb] at hacc'
obtain ⟨C, htarget, hC⟩ := ht.statement _ _ _ _ hsource hsig hw
rw [← hb] at htarget
```

2. Instantiate the ORIGINAL universal reorganization hypothesis:

```lean
obtain ⟨⟨E', hr, hi', hb', hv', hf'⟩, hs', hw'⟩ :=
  ht.reorg Ξ Ξ Ω_s Ω_s E hsig hw hinv hb hv hsaved .refl
```

MCP accepts this and produces actual `hr : Reorg ... E ... E'`, complete
`hi'`, exact same image `hb'`, payload freezing and frame transport. The goal
still requires Place in **E**, not E'. There is no runtime SWITCH premise that
can consume this preparatory Reorg.

3. Construct a genuine source Copy evaluation and transport it:

```lean
have hcopy : BC.EvalOp D f_d.tyVarCtx Ξ Ω_s (.copy p) τ Ω_s := by
  obtain ⟨lty, rfl⟩ := hlit.exists_lit
  exact .copy rfl hacc (.lit rfl rfl) rfl
obtain ⟨hcopy', hwτ, hwΩ⟩ := ht.operand _ _ _ _ _ hsig hw hcopy
```

MCP accepts this, producing BC EvalOp and source WF, but no runtime Place.
Invoking the generic runtime operand simulator would pass through the
independently refuted shared-access kernel; that route was not used.
`exact?` fails on the narrower observation goal.

**File saved to disk:** yes. Full original ordinary context archived as
`symbolic-source-switch-6829b946-ordinary-open.lean` in the supplied session
evidence directory. Original SourceExecution remains byte-unchanged.

### Checkpoint 3 — Symbolic observation isolated before any refinement

**Status:** original symbolic operation still unproved, not refuted.

The saved experiment retains ALL original hypotheses plus both writes,
both branch derivations and the original outcome inclusion. Its exact goal is:

```lean
∃ v π_l,
  Place (liftContext Γ Ξ σ.applyLft) E p .immut v π_l ∧
    ((∃ lv, v = .lit lv) ∨
      ∃ s transparent c, v = .symbolic s ⟨transparent, .bool c⟩)
```

This is weaker than even the intended Boolean observation: the literal
disjunct admits ANY literal. It is nevertheless necessary for every runtime
SWITCH execution by the checked `switch_execution_observation`. It does not
assume exact ID reflection or require the intended symbolic constructor.

**Exact successful preparation:**

```lean
have hsource : BC.EvalStmt D f_d.tyVarCtx Ξ Ω_s
    (.switch p [(.bool true, b_true), (.bool false, b_false)] none) Out :=
  .switchSymbolic rfl hacc htrue hfalse hbody_true hbody_false hsubset
have hacc' := envAccess_subst_lift (ht.morph Ξ hsig) hacc
simp only [substCapa, BC.Value.subst] at hacc'
rw [← hb] at hacc'
obtain ⟨C, htarget, hC⟩ := ht.statement _ _ _ _ hsource hsig hw
rw [← hb] at htarget
```

The reflexive `ht.reorg` probe again supplies only an endpoint E'. The genuine
substitution of both inspected-path writes is also accepted:

```lean
have htrue' := envWrite_subst (σ := σ) htrue
have hfalse' := envWrite_subst (σ := σ) hfalse
simp only [BC.Value.subst] at htrue' hfalse'
rw [← hb] at htrue' hfalse'
```

MCP still leaves exactly the displayed necessary raw-observation goal;
`exact?` cannot close it.

**Other route considered and rejected:** using an ordinary runtime constructor
and a block-entry reorganization could avoid global expansion, but would need
a genuine BC Reorg from the broad symbolic flag to the selected singleton and
expanded branch image. The symbolic switch's writes do not assert such a
Reorg; symbolic elimination yields a bare broad literal type, not a selected
singleton. Neither that missing specialization nor arbitrary Reorg→RawRefine
conversion was assumed. BodyEvaluation's actual poison lemma requires
universal **BC** Reorg transport; ht.reorg instead supplies runtime Reorg
endpoints. Its signature cannot be instantiated by pretending those are the
same judgement.

**Next step:** final bounded evidence checks, standard-only audit of the four
closed helpers, archive open experiment, remove owned scratch. No production
admission, false top-level claim, new invariant or contract change is justified.

**File saved to disk:** yes (symbolic scratch experiment and report).

### Final bounded handoff — Necessary operational frontiers, not a build repair

**Status at 2026-10-01 10:19 UTC**

**Result:** SourceExecution is still **unproved, not refuted**. Its production
file was deliberately left unchanged rather than installing an admission,
an unfaithful preparation premise, or a tainted generic access argument.
No complete-original-premise counterexample was established; no dedicated
negative test was therefore added.

**Material narrowing:** ordinary runtime realization necessarily requires a
literal Place in the original E, even allowing the symbolic rule as a possible
constructor. Symbolic realization necessarily requires an original-state raw
literal/symbolic-Boolean Place. These necessary goals omit ALL refinement,
expansion, typing, frame, payload and branch-result conjuncts from the previous
sufficient frontier. The four checked helpers establishing necessity are
archived for reuse, rather than adding unused diagnostic lemmas to production.

**Actual definitive checks:**

| Check | Wall | User | System | Exit |
|---|---:|---:|---:|---:|
| Closed observation helpers, actual scratch | 4.395s | 1.001s | 1.470s | 0 |
| Initial audit driver (Nat annotation missing) | 3.402s | 0.741s | 1.330s | 1 |
| Corrected exhaustive owning-module audit | 7.295s | 4.611s | 1.342s | 0 |
| Actual SourceExecution file | 5.865s | 3.055s | 1.494s | 1 |

No whole-file check exceeded 60 seconds. SourceExecution retains only the
same three errors at 105/110/41 and has no warnings. No global build, import
refresh, target-build loop or downstream consumer build was run. The requested
success-only final SourceExecution+usedTests build was not applicable: the
operational proof did not converge and there are no new used tests.

**Axiom evidence:** the exact compiled `SymbolicSourceSwitchScratch` module
contains **4/4 standard-only** declarations, including BOTH private access
lemmas and BOTH public runtime observation lemmas. Every owning-module body
is loaded; BODY+TYPE references are checked for missing constants. There are
zero tainted roots, so no tainted-origin traversal is needed. Actual-file
`lean_verify` independently reports only propext/Classical.choice/Quot.sound
for both headline observation helpers. This is **not** an axiom certificate
for uncompiled SourceExecution; its old olean was not audited.

**Preservation:** all 23 protected invariant/support definitions match.
Frozen files are **72/73**, with only the acknowledged external reference
drift in `doc/Proofs/llbca.typ`, expected
`a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c`,
observed `dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd`.
No manifest was rebased and no concurrent owner work was reverted.

**Owned per-file LoC:** SourceExecution **+0/−0**; new report **+281/−0**;
optional scratch removed after archiving; no dedicated test added.

**Persistent evidence:** supplied session files with prefix
`symbolic-source-switch-6829b946-`: `ordinary-open.lean`,
`symbolic-open.lean`, `closed-observations.lean`, `audit.lean`,
`closed-check.log`, `axioms.log`, `axioms-fixed.log`, `source-check.log`,
`timings.json`, `preservation.json`, `protected-definitions.log`.
The open files contain no sorry: their final necessary goals deliberately remain
unclosed. The separately checked closed-observation artifact has no open goal.

**Cleanup and stop:** owned scratch source and only its dedicated generated
outputs are removed. No staging/reset/commit/push, agent/reviewer launch,
rule/invariant/theorem-header/skill/aggregator changes or next-batch work.
Parent retains full validation, staging, broad campaign and final review.
