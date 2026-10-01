# Symbolic build twenty-third frontier

**Status at 2026-10-01 08:35 UTC**

Ownership confirmed for the four assigned production files. Sole proof writer;
no global build, staging, commit, nested delegation, or intermediate review.

### 1 — Initial contracts

The full-build checkpoint has exactly four failed roots and 46 primary diagnostics.
`BodyEvaluation` still treats ordinary switch as an operand operation; the approved
rule and repaired helper use immutable place access and the same branch environment.
The original recursive theorem accepts arbitrary statements and no declared-body
symbol-freedom premise. Its symbolic case must be investigated on those actual
premises, not on an invented function-body restriction.

`OperandFraming` calls the admitted, formally refuted arbitrary-property engine.
Its frozen `OperandRealization` certificate supplies opaque literals only.
The dependency contains a private explicit-singleton engine and private singleton
literal witness. A faithful local specialization must retain the original public
framing statement and cannot add a protected certificate field.

`RuntimeCleanupFrame` lacks symbolic/conditional cleanup cases.
`WeakMetadataEnding` lacks corresponding value, physical-child, and head cases;
stored BC alternatives require their separate real ending derivation.

**Initial production delta:** no changes. **Files saved:** yes (report).

### Checkpoint 1 — Framed operands and runtime cleanup compile

**Status at 2026-10-01 08:39 UTC**

**Status:** both complete actual files returned MCP `success: true`, empty diagnostics.

`OperandFraming` now imports all of the existing Operand module and opens its
private `opLiteralValue_sim_held` and `operand_sim_held_realization_withSingleton`.
This is a dependency visibility repair, not a theorem/certificate change. A local
singleton choice retains the complete `SimInvariant` witness from the existing
singleton lemma, and proves the actual saved caller tail and physical opaque
payload freezing by cases on real operand evaluation. Essential code:

```lean
obtain ⟨Ω', v, he, hi', hb, ht⟩ := opLiteralValue_sim_held (lv := lv) hi
refine ⟨Ω', v, he, hi', hb, ht, ?_⟩
cases he with
| literalValue hop hv henv | lit hop hv henv =>
    subst v
    rw [Env.consAnonList_cons, henv]
    refine ⟨hP.1, consAnon_var_frozen ?_ hP.2⟩
    intro P name w hr
    have hm := read_var_mem_payloads hr
    simp only [varPayloads, List.not_mem_nil] at hm
| move hop | copy hop | tuple hop | cons hop => cases hop
```

The original framed public guarantee is unchanged; its call no longer uses the
admitted generic arbitrary-P engine. Inherited shared-copy dependencies remain
to be origin-audited, not assumed clean.

`batch_value_eq` preserves symbolic literals definitionally. Conditional cleanup
recurses only through the actual child using `h.1`:

```lean
| ifThenElse s b v τ =>
    have he := ih _ (by simp_all; omega) v h.1 rfl
    exact congrArg (fun w => Value.ifThenElse s b w τ) he
```

**Files saved to disk:** yes. **Next:** weak metadata ending, then body substitution.

### Checkpoint 2 — Weak metadata ending compiles

**Status at 2026-10-01 08:41 UTC**

**Status:** complete actual file MCP `success: true`, no diagnostics.

The conditional weak-value case uses the real payload ending `he` and separately
the stored BC alternative ending `ht`; compatibility is composed through both.
No layout-copy or generic WF oracle was added.

```lean
| ifThenElse hv hw he ht ih =>
    intro hweak hno
    subst hv; subst hw
    simp only [Value.noLifetimeFor] at hno
    have hτ := ht.wellFormed_compat (Δ := Δ.toBC) hD
    exact ⟨ih hweak.1 hno, hτ.1.mp hweak.2.1,
      (he.weak_compat hD hweak.1 hno).symm.trans
        (hweak.2.2.trans (hτ.2 hweak.2.1))⟩
```

`childAt` transports precisely the physical `.ifThenElse` edge using
`Option.Rel.some he`; the stored BC alternative has no runtime child edge.
Symbolic literals preserve the complete identifier/literal. All forward/backward
mutable/reserved head exclusions and IDs are constructor-preserving cases.
The first attempt passed `hno` without unfolding the well-founded recursive
predicate; adding the explicit equation rewrite above was necessary.

**File saved to disk:** yes. **Next:** body ordinary/symbolic switch substitution.

### Checkpoint 3 — Ordinary switch repaired; symbolic branch remains open

**Status at 2026-10-01 08:41 UTC**

**Theorem:** `Call.callee_evalStmt_subst`, `BodyEvaluation.lean:31`.
**Status:** exactly one open symbolic-switch goal; no admission added.

The ordinary branch now transports `EnvAccess` through `envAccess_subst_lift`,
rewrites `isLitType_subst_eq`, and invokes the clean `switch_subst`. Every branch
and fallback recurses from the original same `Ω`, with original `hw`.
Actual-file MCP now reports only the explicit symbolic goal at line 187.

For symbolic switching these operations are already accepted in the actual file:

```lean
subst hstmt
have ha' := envAccess_subst_lift (hm Ξ hsig) ha
simp only [substCapa, BC.Value.subst] at ha'
have htrue' := envWrite_subst (σ := σ) htrue
have hfalse' := envWrite_subst (σ := σ) hfalse
simp only [BC.Value.subst] at htrue' hfalse'
```

The exact accepted facts are:

```lean
ha' :
  BC.EnvAccess (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
    p BC.Capa.immut (BC.Value.symbolic symbol BC.Literal.Ty.bool) π
htrue' :
  BC.EnvWrite (substEnv σ Ω) π
    (BC.Value.lit (BC.Literal.Ty.val (BC.Literal.Val.bool true)))
    (substEnv σ Ω_true)
hfalse' :
  BC.EnvWrite (substEnv σ Ω) π
    (BC.Value.lit (BC.Literal.Ty.val (BC.Literal.Val.bool false)))
    (substEnv σ Ω_false)
```

The exact remaining goal is:

```lean
⊢ ∃ Out',
    BC.EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
        (BC.Statement.subst σ
          (BC.Statement.switch p
            [(BC.Literal.Val.bool true, b_true), (BC.Literal.Val.bool false, b_false)]
            none))
        Out' ∧
      ∀ o ∈ Out', SourceOutcome D f_d Γ σ Out o
```

Original branch derivations:

```lean
hbody_true :
  BC.EvalBlock D f_d.tyVarCtx Ξ
    (BC.Env.expandSymb symbol true Ω_true) b_true Out_true
hbody_false :
  BC.EvalBlock D f_d.tyVarCtx Ξ
    (BC.Env.expandSymb symbol false Ω_false) b_false Out_false
hsubset : Out_true ∪ Out_false ⊆ Out
```

All original primitive interfaces `hD hm hop hrv hcall hforget henvsub hle hvalid
hreorg`, `hsig`, and `hw` remain in context unchanged. The obstruction to the
straight recursive proof is the difference between
`substEnv σ (Ω_true.expandSymb symbol true)` and
`(substEnv σ Ω_true).expandSymb symbol true`, and analogously for false.
The existing `BC.Value.substSymbols_expandSymb` theorem is **symbol renaming**;
it cannot be used for `BC.Value.subst`, which instantiates arbitrary type variables.

**Actual consumer inspection:** `Source.SourceTransport.statement` quantifies
over arbitrary `s`, not merely `f_d.body`. Its producer `callee_sourceTransport`
calls this theorem at line 166 from the original call instantiation clauses
(`hσty`, `hfallback`, `SubstFresh`, WF/liveness/endability, etc.). No declared-body
symbol-freedom restriction is passed to this recursive interface. The full
universal `hreorg` premise might entail additional restrictions on type images;
that implication has **not** been proved or refuted. Thus this is not a verified
counterexample to the whole theorem, and no new sorry is justified.

**Independent helper negative example:** dedicated
`Tests/SymbolicTwentyThirdCounterexamples.lean` proves with standard tactics that
unrestricted expansion/type-substitution commutation fails even for symbol-free
source `v = .var "T"`, when
`σ.ty "T" = .ifThenElse ⟨0⟩ (.lit .bool) (.lit .bool)`.
Expansion after substitution removes the conditional; substitution after source
expansion retains it. The test is MCP verified, but does not assert any of the
original primitive transport premises and is explicitly **not** a main-theorem
refutation. No production import of tests.

**MCP attempts:** simplification unfolds the substituted branch syntax but does
not bridge the environments. Applying actual `BC.EvalStmt.switchSymbolic` asks
for branch execution from the expanded substituted environments, rather than
the recursive theorem's substituted expanded environments. No invented LLBCA
BC-write/image premise was used: this module is transporting the BC source
derivation, whose actual rule genuinely has the two BC writes.

**Handoff prerequisite:** an operation-specific symbolic-branch substitution
transport derived from the complete original interfaces, or independently
proved constraints on substitution images derived from those same premises.
Unrestricted commutation or source-symbol-freedom alone is insufficient.
Source branch-expanded WF must also be proved for the recursive call.

**Files saved to disk:** yes. Explicit `skip` leaves the real unsolved goal;
no temporary `sorry`, changed theorem hypothesis, or weakened outcome guarantee.
Proceeding only to bounded validation/audits and preservation checks, not a new
proof campaign or external source edit.

### Checkpoint 4 — Bounded build and preservation check

**Status at 2026-10-01 08:42 UTC**

The single final build of four production targets plus the dedicated test exits 1
solely for the documented symbolic goal in BodyEvaluation. Three production
targets and the independent test build successfully. No global build.

| File | Exit | Wall | User | System |
|---|---:|---:|---:|---:|
| BodyEvaluation | 1 | 3.961s | 1.771s | 1.213s |
| OperandFraming | 0 | 3.346s | 1.070s | 1.255s |
| RuntimeCleanupFrame | 0 | 3.330s | 1.434s | 1.223s |
| WeakMetadataEnding | 0 | 3.440s | 1.946s | 1.304s |
| SymbolicTwentyThirdCounterexamples | 0 | 2.969s | 0.790s | 1.167s |

The bounded build itself: 5.288s wall / 6.750s user / 4.947s system.
Every successful per-file log is empty. Body's failure timing is not a successful
proof timing. Exact commands/results/logs are persisted as
`symbolic-twenty-third-validate.py`, `*-timings.json`, and the named `*.log`
under session files.

`symbolic-twenty-third-check.py` confirms all existing public/private theorem
and definition headers unchanged, no added named production declaration, no
direct sorry, no production-to-test dependency, and only the recorded Operand
`import all` change. Frozen manifest: **72/73**, exclusively the expected external
`doc/Proofs/llbca.typ` drift; all 23 protected invariant/support declarations match.
No rebaseline, staging, or reset. `git diff --check` passes.

Production LoC: WeakMetadataEnding +41/−19; BodyEvaluation +25/−7;
OperandFraming +30/−3; RuntimeCleanupFrame +4/−0. Test +20/−0 (untracked).

**Files saved:** yes. **Next:** exhaustive loaded-body/type audit of the three
successfully built production modules and the test. BodyEvaluation's current
failed module cannot honestly receive a successful all-constants axiom audit;
it will be marked unavailable, rather than auditing a stale olean.

### Checkpoint 5 — Exhaustive compiled-module audit and final handoff

**Status at 2026-10-01 08:46 UTC**

The reproducible `symbolic-twenty-third-audit.lean` enumerates ownership through
`env.getModuleIdxFor?`, including public/private/generated constants, invokes
`Lean.collectAxioms` on every owned constant, then traverses **loaded bodies and
types** for every tainted root. It rejects unloaded tainted bodies, missing
entries, and unidentified origins. Final runner exit 0, 19.131s wall /
16.635s user / 1.366s system. No unidentified/unloaded entry remains.

| Module | All owned constants | Standard-only | Inherited-tainted |
|---|---:|---:|---:|
| OperandFraming | 9 | 7 | 2 |
| RuntimeCleanupFrame | 40 | 40 | 0 |
| WeakMetadataEnding | 39 | 39 | 0 |
| SymbolicTwentyThirdCounterexamples | 49 | 49 | 0 |

**BodyEvaluation unavailable:** its current source has an actual open proof,
therefore no successful current all-constants audit is possible. A stale olean
was not imported or claimed verified. Full exact Lean goal/context is saved in
`symbolic-twenty-third-BodyEvaluation.log`.

The **only two inherited origins** of both `operand_choices_framed` and
`operand_sim_held_framed` are:

1. `BorrowCheck.LLBCA.Value.sharedCopy`, defined in
   `Sim/Operand/Operand.lean:2293`, direct body sorry at 2311.
   Loaded consumer path:
   `operand_sim_held_framed → operand_choices_framed →
   opCopy_sim_held_framed → shared_copy_framed → Value.sharedCopy`.
   Source calls: OperandFraming:75; CopyFraming:160 and :118.
2. Private `BorrowCheck.LLBCA.placeEval_shared_subtype_aux`, defined in
   `Sim/Rvalue/SharedAccess.lean:348`, conditional direct-access admission
   near :1258. Loaded path:
   `operand_sim_held_framed → operand_choices_framed →
   opCopy_sim_held_framed → access_shared → placeEval_shared →
   placeEval_shared_subtype → placeEval_shared_subtype_aux`.
   Source call: CopyFraming:157.

Both are direct **body** origins (`typeSorry=false`). These admitted old shared
copy/access claims remain inherited; the stronger framed consumer is not called
axiom-clean or refuted merely because it inherits them. No contradiction was
derived from an admitted lemma and its counterexample.

The opened private explicit-singleton engine and singleton literal witness are
independently standard-only by `Lean.collectAxioms`. The false generic arbitrary-P
`operand_sim_held_realization` is absent from the actual root dependency paths.
MCP `lean_verify` agrees on the framed headline (inherited sorry), cleanup
headline (standard-only), weak-environment preservation (standard-only), and the
negative helper test (standard-only). The source-scan `opaque` warning is prose,
not an opaque declaration.

**Preservation ledger:** every original declaration/support name and complete
header in all four production files remains unchanged (3 BodyEvaluation,
5 OperandFraming, 17 RuntimeCleanupFrame, 16 WeakMetadataEnding declarations).
No rule, invariant, grammar, auxiliary certificate field, or theorem hypothesis
changed. Only constructor proof cases, the ordinary switch caller, and the
private-engine visibility/call changed. The local singleton choice is an
ordinary proof-local auxiliary parameterization, not an invariant addition.

**Final LoC:** WeakMetadataEnding +41/−19; BodyEvaluation +25/−7;
OperandFraming +30/−3; RuntimeCleanupFrame +4/−0; dedicated test +20/−0.
No scratch file was created; the named scratch is absent.

**Final saved state:** three production repairs and test validated; the bounded
build still fails for the single explicit symbolic substitution obligation.
No new admission. Parent must not proceed as though a whole build passed.
Ownership may now be released. No global build, staging, commit, push, nested
agent, or independent review was performed.

**Artifacts:** session files contain `symbolic-twenty-third-{validate.py,
check.py,checker.log,timings.json,audit.lean,audit-run.py,axioms.log,axioms.json,
mcp-verification.json}` plus per-file/build logs. `axioms.json` preserves the
exact loaded consumer paths, not a source-grep approximation.

### Checkpoint 6 — Focused symbolic-switch continuation authorized

**Status at 2026-10-01 08:50 UTC**

Ownership is now restricted to BodyEvaluation, this report, the assigned scratch,
and the dedicated LLBCA test. The other three repairs/audits are accepted and
will not be revisited. No coordination messages or new handshake.

The parent requires substantive attempts beyond unqualified noncommutation:
derive operation-specific preparation from actual rules/universal `hreorg`,
or derive a sufficient restriction on images from that hypothesis. Exact source
branch-expanded WF and original code/outcome substitution remain obligations.
The existing helper counterexample does not instantiate any universal primitive
transport premise and does not refute the original theorem.

**Next:** inspect approved conditional insertion/access restrictions and establish
the source branch WF support before testing target branch preparation. No new
admission or protected interface change is authorized.

### Checkpoint 7 — Source expansion WF and exact two preparation goals

**Status at 2026-10-01 08:54 UTC**

**Status:** the actual symbolic case now proves both post-write source-WF facts,
both branch-expanded source-WF facts, invokes the original mutual recursion for
both unchanged substituted blocks, and composes the original SourceOutcome
witnesses through the true/false union. Two precisely oriented `BC.Reorg` goals
remain, rather than the previous undifferentiated statement existential.

New private support `expandSymb_compat` proves
`Compat D (v.expandSymb s b) v` from the actual `v.WellFormed D Δ`.
Its structural proof uses WF compatibility of both conditional alternatives,
preserves layout annotations exactly, and handles constructor fields through
the existing private `cons_fields_compat` (opened with `import all` of
BodyPathWellFormed). `expandSymb_wellFormed` then transports WF through the
clean compatibility equivalence and actual mapped environment bindings.
These are proof auxiliaries, not additional maintained invariant fields.

Essential conditional compatibility code:

```lean
have hl := ihl hw.2.1
have hr := ihr hw.2.2
by_cases hs : symbol = s
· subst s
  cases b with
  | false =>
      simp only [BC.Value.expandSymb, ↓reduceIte, Bool.false_eq_true]
      exact hr.trans (BC.Compat.ifThenElse rfl hw.1 (.refl rfl)).symm
  | true =>
      simp only [BC.Value.expandSymb, ↓reduceIte]
      exact hl.trans (BC.Compat.ifThenElse rfl (.refl rfl) hw.1.symm).symm
· simp only [BC.Value.expandSymb, hs, ↓reduceIte]
  exact .ifThenElse rfl
    (hl.trans (BC.Compat.ifThenElse rfl (.refl rfl) hw.1.symm).symm)
    (hr.trans (BC.Compat.ifThenElse rfl hw.1 (.refl rfl)).symm)
```

Actual-file MCP at the first open preparation confirms these exact recursive
results (all original interfaces remain available):

```lean
heval_true :
  BC.EvalBlock D Δ (liftContext Γ Ξ σ.applyLft)
    (substEnv σ (BC.Env.expandSymb symbol true Ω_true))
    (BC.Block.subst σ b_true) C_true
heval_false :
  BC.EvalBlock D Δ (liftContext Γ Ξ σ.applyLft)
    (substEnv σ (BC.Env.expandSymb symbol false Ω_false))
    (BC.Block.subst σ b_false) C_false
hsource_true : ∀ o ∈ C_true, SourceOutcome D f_d Γ σ Out_true o
hsource_false : ∀ o ∈ C_false, SourceOutcome D f_d Γ σ Out_false o
```

After `apply bc_reorg_prefix ?_ heval_true`, the exact remaining goal is:

```lean
⊢ BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft)
    (BC.Env.expandSymb symbol true (substEnv σ Ω_true))
    (liftContext Γ Ξ σ.applyLft)
    (substEnv σ (BC.Env.expandSymb symbol true Ω_true))
```

The second is the same with `false`/`Ω_false`.
The final outcome proof is already written:

```lean
intro o ho
rcases ho with ht | hf
· exact (hsource_true o ht).mono (fun _ h => hsubset (Or.inl h))
· exact (hsource_false o hf).mono (fun _ h => hsubset (Or.inr h))
```

**Validation:** helper-range MCP twice returned `success:false,items:[]`; waited
30 seconds and used prescribed definitive per-file fallback. Its only error
was the then-unfinished main symbolic case; 4.29s wall / 2.10s user / 1.34s system.
After the branch steps, actual-file goal inspection confirms accepted WF facts
and recursive derivations above. Current whole file is still not claimed passed.

**Dead ends/fixes:** WF is well-founded, so explicit unfolding of its equations
is needed before projections; qualified `BC.Compat` constructors are needed
before `.trans`. Rewriting the flag equality only in the target leaves recursive
IHs using the old symbol; `subst s` keeps them aligned.

**Saved:** yes. **Next:** genuine ground reconstruction with FreshSymbolic /
AddIfThenElse / subtype, then test its limits at immutable projections and
analyze the universal `hreorg` hypothesis rather than importing its admitted
producer.

### Checkpoint 8 — Actual reconstruction succeeds at roots; universal transport probe derived

**Status at 2026-10-01 09:06 UTC**

**Avenue 1, verified positive result:** dedicated test
`root_conditional_reconstruction` proves a genuine three-step `BC.Reorg`:

```text
[flag ↦ true, payload ↦ bool]
  → [flag ↦ s(true), payload ↦ bool]                 FreshSymbolic
  → [flag ↦ s(true), payload ↦ if s then bool else bool]  AddIfThenElse-True
  → [flag ↦ true, payload ↦ if s then bool else bool] Subtype-Symbolic-Elim
```

The complete target environment is exact, including the restored inspected
literal. This confirms that equality/commutation is unnecessarily strong.
The dedicated test's complete actual-file MCP returns `success:true,items:[]`.

**Verified limit, not a whole-Reorg impossibility claim:**
`no_mut_access_through_shared_borrow` proves by the actual Access constructors:

```lean
¬ BC.Access Γ (.shrBorrow α v) (.deref :: P) .mut out Pi
```

Thus the successful root construction cannot simply recurse through an immutable
reference to restore an introduced conditional there. Similarly the actual
Access/Write grammar has no mutable-borrow promise projection; `.deref` selects
only its current payload. Shared-subtyping / variance / dead-borrow rules may
still reconstruct some metadata, so no blanket impossibility is inferred.
The symbolic switch's source access is only immutable: even re-symbolizing the
inspected flag may lack the mutable access required by FreshSymbolic.

**Avenue 2, rigorously derived operational image constraint:** new private
`symbolic_probe_of_transport` uses only its explicit source-WF reorganization
transport premise. It constructs a source FreshSymbolic step with an arbitrary
well-bound type variable protected behind a shared reference, then applies that
premise. No admitted callee producer is imported or used in its body.
Actual-file MCP reports no goals at its final line.

Given `a ∈ Δ.names`, arbitrary `α` and `symbol`, it derives:

```lean
BC.Reorg D Δ' Ξ'
  ⟨[("probe", .lit .bool),
    ("protected", .shrBorrow (some (σ.applyLft α)) (σ.applyTy a))]⟩
  Ξ'
  ⟨[("probe", .symbolic symbol .bool),
    ("protected", .shrBorrow (some (σ.applyLft α)) (σ.applyTy a))]⟩
```

The complete source environment is WF because `.var a` is bound; its source
symbol set is empty. No target symbol freshness is assumed. The resulting
**full Reorg**, not DirectReorg, is a genuine constraint on any admissible
substitution image. The actual symbolic case now derives this universally as:

```lean
have hprobe := symbolic_probe_of_transport (σ := σ)
  (fun Ω₀ Ω₁ hw₀ hr => (hreorg Ξ Ξ Ω₀ Ω₁ hsig hw₀ hr).1)
```

This exposes why the prior direct-freshness counterexample is insufficient:
`hreorg` promises an arbitrary full reorganization, potentially including
erasure and reconstruction, not the one fresh step.

**Remaining task:** extract expansion-restorability of a protected image from
these full probe executions, accounting for shared-subtyping, promise variance,
dead metadata, context changes, and arbitrary intermediate conditionals. The
simple rule-inversion argument for *DirectReorg* does not extend to its reflexive
transitive closure. Need a genuine compositional observation of full Reorg,
not the known admitted shared-view preservation oracle.

**Semantic ledger:** the probe is an auxiliary consequence of an explicit
hypothesis, not a new invariant or an added premise of the main theorem.
Original mutual theorem headers and the ordinary switch branch are unchanged.
**Saved:** yes. Current BodyEvaluation delta +201/−7 relative to HEAD.

### Checkpoint 9 — Stronger poison-probe strategy identified

**Status at 2026-10-01 09:15 UTC**

New substantive route to a derived image constraint: the universal source-WF
transport permits an extra **non-live shared-borrow binding**; source WF does
not require valid lifetimes. Choose a lifetime outside the finite source live
set. The explicit morphism `hm` transports its deadness, so the exact target
poison binding remains invalid.

Candidate clean operational lemma (not yet proved):

```lean
BC.Reorg D Δ Ξ Ω Ξ' Ω' →
s ∈ Ω.symbols →
Ω.lookup 0 ≠ some (.symbolic s .bool) →
Ω'.lookup 0 = some (.symbolic s .bool) →
BC.Env.AllValidLifetimes Ξ' Ω'
```

Why this may hold by actual rule induction:
Subtype establishes target AllValid by its actual premise; ordinary EndLifetimes
establishes it by the clean `Value.EndLifetimes.allValid_right`; every subsequent
rule preserves AllValid. Without those two rules, symbol occurrence is monotone
and a binding cannot become a bare existing symbolic ID: FreshSymbolic requires
global freshness, AddIfThenElse only wraps, lifetime/context rules preserve heads.
Use the inline disjunction “AllValid, or s still occurs and root 0 is not s” in
the induction, without modifying any maintained invariant.

Applying this lemma to the actual universally transported source fresh probe
with the poison binding would force target AllValid, contradicting that binding.
It would therefore derive `s ∉ (σ.applyTy a).symbols` for every bound source type
variable and every symbol. This is stronger than necessary for expansion, but
unlike a guessed image restriction it would be derived from the exact original
interfaces. No admitted producer or counterexample contradiction is involved.

**Important:** this is a proof plan, not yet a proved image condition. The
concrete root reconstruction / immutable access limit tests and generalized
symbol-free payload probe are saved and verified. Also proved locally:
`image_lifetimes_of_transport hvalid a` gives image liveness in caller `Γ`
by applying the original universal `hvalid` at the empty source context.

### Checkpoint 10 — Full-Reorg collision lemma proved

**Status at 2026-10-01 09:24 UTC**

`reorg_symbolic_collision` is now proved in the actual production file.
MCP at its final line reports `goals:[]`; it has the exact signature proposed
in checkpoint 9, with **no declaration-WF or simulation oracle premise**.

Supporting operation-specific lemmas prove:

- actual physical writes preserve AllValid given valid source/new values;
- actual access transports AllValid to its selected value;
- a write preserves symbol occurrence if the new selected value includes the
  old selected symbols;
- an environment write producing a bare symbolic root either preserves the
  original root or writes that same symbolic value;
- lifetime substitution preserves symbols and bare symbolic roots and
  transports validity;
- actual ordinary lifetime ending establishes target validity without any
  source validity assumption (`Value.EndLifetimes.allValid_right`).

The core direct-rule lemma transports the **inline proof disjunction**

```lean
BC.Env.AllValidLifetimes Ξ Ω ∨
  (s ∈ Ω.symbols ∧ Ω.lookup 0 ≠ some (.symbolic s .bool))
```

through every named DirectReorg constructor. This is a proved observation
property, not a changed maintained simulation/reorganization invariant.
Subtype and ending take the left disjunct; actual FreshSymbolic freshness and
the shape of AddIfThenElse preserve the right disjunct. The full closure uses:

```lean
have hstate : ∀ target : BC.LftCtx × BC.Env,
    Relation.ReflTransGen
      (fun a b : BC.LftCtx × BC.Env => BC.DirectReorg D Δ a.1 a.2 b.1 b.2)
      (Ξ, Ω) target →
    BC.Env.AllValidLifetimes target.1 target.2 ∨
      (s ∈ target.2.symbols ∧
        target.2.lookup 0 ≠ some (.symbolic s .bool)) := by
  intro target hr
  induction hr with
  | refl => exact Or.inr ⟨hs, hn⟩
  | tail hp hl ih => exact direct_symbolic_collision hl ih
exact (hstate (Ξ', Ω') h).elim id (fun h => False.elim (h.2 he))
```

**Debugging:** induct on a variable pair `target`, not the syntactic pair
`(Ξ', Ω')`; similarly destruct environment records before List.Forall₂ induction.
Source-path induction uses the clean `Read.tail_of_prefix` rather than large
constructor inversion blocks. No old admitted helper or counterexample is used.

**Saved:** yes. **Next:** apply the universal `hreorg` to a three-binding source
probe with a dead-lifetime poison binding; use `hm.dead` to refute the target
validity conclusion, deriving actual symbol-freedom of bound type images.

### Checkpoint 11 — Original mutual body theorem closed, without admissions

**Status at 2026-10-01 09:29 UTC**

**Status:** complete actual `BodyEvaluation.lean` MCP diagnostics now return
`success:true,items:[]`. Both original mutual theorem statements are unchanged.
No sorry, skip, temporary admission, or strengthened hypothesis remains.

`type_image_symbols_of_transport` proves actual symbol-freedom for every bound
source type image from only deadness transport and the original universal
source-WF reorganization transport. It chooses a nonlive source lifetime using
finiteness, and constructs exactly:

```text
source = [probe ↦ bool,
          image ↦ a,
          poison ↦ &α shr bool]             (α ∉ Ξ.live)
target = [probe ↦ s(bool),
          image ↦ a,
          poison ↦ &α shr bool].
```

The source fresh step is real and source WF is proved. If `s` occurred in
`σ(a)`, the universally supplied full target Reorg and the proved collision
lemma would force target AllValid. Its poison binding contradicts `hm.dead`.
This uses the **explicit hypothesis**, not the already-admitted callee producer,
and does not combine an imported false theorem with a counterexample.

The exact final consumer is:

```lean
have himages := type_image_symbols_of_transport (σ := σ)
  (fun α hd => by simpa only [Option.map_some] using (hm Ξ hsig).dead hd)
  (fun Ω₀ Ω₁ hw₀ hr => (hreorg Ξ Ξ Ω₀ Ω₁ hsig hw₀ hr).1)
refine ⟨C_true ∪ C_false, ?_, ?_⟩
· refine .switchSymbolic rfl ha' htrue' hfalse' ?_ ?_ (fun _ h => h)
  · simpa only [substEnv_expandSymb_comm himages hw_true symbol true] using heval_true
  · simpa only [substEnv_expandSymb_comm himages hw_false symbol false] using heval_false
· intro o ho
  rcases ho with ht | hf
  · exact (hsource_true o ht).mono (fun _ h => hsubset (Or.inl h))
  · exact (hsource_false o hf).mono (fun _ h => hsubset (Or.inr h))
```

`subst_expandSymb_comm` is proved only with the **derived bound-image
symbol-freedom condition** and actual source WF. It handles constructor/bottom
layout annotations exactly; no symbol-renaming theorem is substituted for type
instantiation. The earlier unconditional commutation negative example remains
valid, and does not conflict with this stronger-premise result.

Both post-write and branch-expanded source-WF derivations remain real proofs;
both recursive branches retain the same original `σ` on code and SourceOutcome.
The ordinary switch repair and the three accepted other modules are untouched.

**Saved:** yes. **Next:** remove the two now-unused exploratory probe/liveness
auxiliaries (their discoveries remain above), perform final two-target
BodyEvaluation/test validation, timings, exhaustive module-owned body/type
axiom audit, and preservation checks. No global build or staging.

### Checkpoint 12 — Final focused build and timings pass

**Status at 2026-10-01 09:32 UTC**

The final **two-target** build (BodyEvaluation and dedicated test) exits 0.
The previously accepted three production targets were not rebuilt/audited again
by this follow-up. No global build.

| Validation | Wall | User | System | Exit |
|---|---:|---:|---:|---:|
| Two-target build | 5.009s | 4.057s | 2.389s | 0 |
| BodyEvaluation, entire final file | 4.551s | 3.065s | 1.293s | 0 |
| Dedicated test, entire final file | 2.835s | 0.893s | 1.205s | 0 |

Both independent per-file logs are empty. Actual-file MCP remains
`success:true,items:[]` after removal of the unused exploratory probe/liveness
lemmas. Their findings are retained in the report, not as unnecessary production
support. Main statement/block headlines independently report only
`propext, Classical.choice, Quot.sound` via MCP `lean_verify`.

The preservation checker confirms the three original declaration headers
unchanged and only new **private proof** auxiliaries. No protected rule,
maintained invariant, source-code grammar, SourceOutcome/SourceTransport field,
or original premise changed. Added imports expose the existing clean path /
constructor-layout helpers and the finite-symbol fold lemma.

Frozen source hashes remain **72/73**, only the known external reference drift;
all 23 protected invariant/support definitions match. No scratch exists.
Current BodyEvaluation delta +743/−7; dedicated test 99 lines, all new.

**Saved:** yes. Reproducible focused commands/logs are under session files as
`symbolic-twenty-third-followup-{validate.py,check.py,checker.log,timings.json}`
and the named build/per-file logs. **Next:** exhaustive current compiled
BodyEvaluation/test module ownership and loaded-body/type audit.

### Checkpoint 13 — Final completion; earlier open-goal handoff superseded

**Status at 2026-10-01 09:35 UTC**

**The assigned BodyEvaluation obligation is fully proved under its exact
original interfaces.** This supersedes checkpoints 3–5's open-goal status.
Together with the three previously accepted repairs, all four assigned roots
are now individually validated. The parent still owns the next whole build;
no whole-project success is claimed.

The exhaustive **current compiled module** audit exits 0:

| Module | Public/private/generated owned constants | Standard-only | Tainted |
|---|---:|---:|---:|
| BodyEvaluation | 61 | 61 | 0 |
| Dedicated SymbolicTwentyThirdCounterexamples | 83 | 83 | 0 |

Audit timing: 9.585s wall / 7.333s user / 1.267s system.
Every constant is selected by exact defining-module ownership and checked with
`Lean.collectAxioms`. No unloaded tainted body or unidentified origin exists.
The audit also traverses **actual loaded bodies and types** from both public
mutual headlines and verifies these exact paths:

```text
callee_evalStmt_subst / callee_evalBlock_subst
  → callee_evalStmt_subst._mutual
  → private type_image_symbols_of_transport
  → private reorg_symbolic_collision.
```

The new image-constraint body's complete actual constant dependency list is
stored in the audit output; it uses its explicit `htransport` argument, not
`callee_directReorg` or any admitted reorganization producer. Both original
headlines independently pass MCP `lean_verify` with standard axioms only.
The private-name `lean_verify` attempt could not parse the numeric `.0.` segment;
that tool attempt is **not** counted as a successful private check. The
exhaustive `import all` audit verifies the exact private constant and all
generated declarations.

**Precise existing support calls:** constructor expansion uses private
`Call.cons_fields_compat` in `BodyPathWellFormed.lean:112`; write symbol transport
uses `BC.Read.tail_of_prefix` in `BC/Proofs/Path.lean:469`; root update inversion
opens private lookup lemmas at :674/:685. Ending validity uses the actual
`BC.Value.EndLifetimes.allValid_right` at `BC/Proofs/Reorganization.lean:303`.
These are all covered by the standard-only transitive axiom results.

**Final semantic/preservation ledger:** 3 original public declaration headers
and the original context/namespace support remain unchanged. Added 25 private
proof auxiliaries: source expansion WF, list/path observation transport,
lifetime-renaming observations, full-Reorg collision analysis, bound-image
symbol-freedom, and conditional commutation with that **proved** constraint.
No new maintained invariant predicate or field, formal rule, grammar production,
SourceOutcome/SourceTransport contract, or original theorem premise changed.
All old helpers retain their producer/consumer guarantees. Two exploratory
auxiliaries were removed once superseded by the final poison-probe proof.

The negative helper tests remain clearly scoped: neither unqualified
commutation failure nor static-code substitution mismatch refutes the proved
main theorem. Positive root/promise reconstruction and the precise immutable
access exclusion are also standard-only. No production-to-test dependency.

**Final LoC relative to HEAD:** BodyEvaluation +743/−7; dedicated test +99/−0.
The accepted earlier production deltas remain OperandFraming +30/−3,
RuntimeCleanupFrame +4/−0, WeakMetadataEnding +41/−19, untouched in this follow-up.
BodyEvaluation's entire final file checks in 4.551s; test in 2.835s, with no
warnings. Frozen hashes remain 72/73 with only the expected reference mismatch;
all 23 protected definitions match. Task files are unstaged; no index operation,
scratch, commit, push, global build, nested agent, or reviewer was used.

**Persistent artifacts:** use the final `symbolic-twenty-third-followup-*`
checker, validation/timings, audit Lean/runner/log/JSON, and MCP verification JSON
under the session files directory. Earlier failed logs are retained as historical
checkpoints, not overwritten or presented as current results.

**Stop / ownership:** focused follow-up complete, all files saved; ownership can
be released. Parent may run the next actual whole build, and stage only after
that passes, then continue the approved campaign sequence.
