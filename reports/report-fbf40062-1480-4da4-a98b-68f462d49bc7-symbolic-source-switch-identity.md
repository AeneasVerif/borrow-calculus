# Source switch identity inhabitation — fbf40062

**Status at 2026-10-01 10:23 UTC**

Direct parent ownership confirmation received. Sole proof writer; only
SourceExecution, the dedicated test file, optional removable scratch, and this
report are writable. No global build, staging, commits, nested agents, or
review dispatch. All original theorem statements, rules, and invariants frozen.

### 1 — Universal source typing differs from local call arity

**Context:** SourceTransport.reorg; SymbolicTwentyFourthCounterexamples;
SymbolicIdentityConditionalCounterexamples.

**Finding:** The archived full-local-call negative fixtures use a signature
with no type variables and a BC binding `("opaque", .var "X")`. They prove
source arity, not source well-formedness. Consequently they cannot directly
instantiate `SourceTransport.reorg`, whose second argument requires every
binding to be well formed under `f_d.tyVarCtx`. Binding `X` explicitly is a
distinct attempt: it makes the source well formed under identity substitution,
but may make the universal reorganization field itself inconsistent.

**Next step:** Formally check the empty-signature exclusion, then the tiny
`X`-binding configuration against independent all-Reorg negative fixtures.
Separately inspect the ordinary non-opaque shared-projection fixture so that
no conclusion about the actual source theorem is inferred from local arity.

**File saved to disk:** yes (report). Production unchanged.

### Checkpoint 1 — Empty signature rejected; bound-marker transport impossible

**Context:** Dedicated Tests/SymbolicSourceSwitchIdentityCounterexamples.lean /
`empty_signature_excludes_opaque_source` and
`identity_bound_marker_excludes_sourceTransport` (private).

**Status:** proved; full actual-file MCP diagnostics `success: true, items: []`.

**Exact first attempt:** With `f_d.typeVars = []`,
`¬ (.var "X").WellFormed D f_d.tyVarCtx` closes with:

```lean
simp [identitySignature, BC.FunDecl.tyVarCtx]
```

Thus the old all-local-call arity fixture cannot instantiate universal
`ht.reorg` as written. This is a source-WF failure, not runtime reflection.

**Exact second attempt:** Bind `X` in the source signature, identity σ, empty
signature lifetimes and lifetime contexts, `Δ = opaqueΔ`,
`saved = opaqueEnv.outFrames`. Now ALL inputs of the selected `ht.reorg`
invocation are constructed, including genuine source-WF:

```lean
have hw : ∀ q ∈ source.bindings,
    q.2.WellFormed BC.DeclCtx.empty (identitySignature [] ["X"]).tyVarCtx := by
  simp [source, identitySignature, BC.FunDecl.tyVarCtx]
have hr : BC.Reorg BC.DeclCtx.empty (identitySignature [] ["X"]).tyVarCtx
    BC.LftCtx.empty source BC.LftCtx.empty target :=
  .single (.freshSymbolic hfresh ha hwrt rfl)
obtain ⟨⟨E', hr', hi', hb', hv', hf'⟩, hsig', hw'⟩ :=
  ht.reorg BC.LftCtx.empty BC.LftCtx.empty source target opaqueEnv
    (by simp [identitySignature]) hw hi hsource
    (identity_var_frozen opaque_invariant) (FrameTransport.refl _) hr
rw [identity_lift_empty] at hr' hi'
apply recovery_opaque_impossible hr' hi'
simpa [substEnv, target, BC.Value.subst, identitySubst] using hb'
```

The negative endpoint lemma is an independent all-finite-Reorg theorem from
SymbolicIdentityReorgCounterexamples, NOT an admitted transport producer.
It retains the hidden true occurrence at symbol 0 while the exact target
requires a false occurrence at symbol 0; final full-invariant agreement fails.
No assumption of intermediate WF is used.

**Remaining goal(s):** none for these lemmas. This excludes one concrete
identity transport configuration, not SourceExecution in general.

**Dead end:** Public theorem types cannot mention private imported fixture
constants in Lean's module system. Keep fixture-specific proofs private and
expose only inline/existential public statements after convergence.

**Next step:** Check the frozen shared conditional identity configuration
with genuinely bound `X`; then connect the resulting boundary to the ordinary
non-opaque shared-projection attempt without claiming a full theorem refutation.

**File saved to disk:** yes. Production unchanged.

### Checkpoint 4 — Exact marker image prevents substitution escape

**Context:** Dedicated Tests /
`source_marker_exact_image_requires_fixed_variable`.

**Status:** proved; actual full-file MCP `success: true, items: []`.

**Exact public signature:**

```lean
theorem source_marker_exact_image_requires_fixed_variable {σ : BC.Subst} {τ : BC.Value}
    (hb : (⟨[("r", τ), ("opaque", .var "X")]⟩ : BC.Env) =
      substEnv σ ⟨[("r", τ), ("opaque", .var "X")]⟩) :
    σ.applyTy "X" = .var "X"
```

**Exact tactic:** Take `congrArg (fun Ω : BC.Env => Ω.lookup 1) hb`, then
`simpa [substEnv, BC.Env.lookup, BC.Value.subst, BC.Subst.applyTy] using hlookup.symm`.

Thus the marker probes cannot be carried over to σ X ≠ X while retaining the
same exact original `hb`. This is an independently checked equality boundary,
not an assumption about substitution freshness or a generic access oracle.

**File saved to disk:** yes. Production unchanged.

### Checkpoint 3 — Ordinary identity fixture checked, one interface still open

**Context:** Dedicated Tests / `ordinary_identity_nontransport_premises`.

**Status:** proved, actual full-file MCP `success: true, items: []`.
The auxiliary statement explicitly enumerates EVERY original source-step
premise EXCEPT `SourceTransport`; it is NOT advertised as a theorem refutation.
The source switch is the ordinary rule, with an empty branch list and an empty
fallback block, so no unrelated coverage or branch-result machinery is needed.

**Exact configuration:** Empty D, Δ, Γ₀, Γ, source signature, identity σ,
fuel `n = 0`, source context with live `{a}` and no frozen lifetimes. The
runtime fixture is the existing SharedAccessCounterexample:

```text
r ↦ shared-borrow 0 [] a
      promise = (Bool)
      current = (Bool)
l ↦ shared-loan 0 a
      ifThenElse 0 true
        (true)
        (Bool)
switch (*r).field0 { _ → [] }
```

The BC access returns `lit Bool` via the stored tuple view; the concrete
remaining field projection cannot traverse the unresolved conditional.
No generic shared-access simulator is called.

**ALL checked non-transport premises:** D.WellFormed, universal hcall (every
fuel), complete hLower at zero, TyVarCtx.WellFormed, frozen/constraint
inclusions, signature freezing, source-WF, full hinv, exact identity hb,
frozen variable payloads in Γ₀ (no variable reads), FrameTransport saved,
and actual ordinary BC.EvalStmt. The existing sound `no_place` theorem is
reused rather than reproving runtime switch inversion.

**Important boundary:** This non-opaque fixture has Δ.empty and f_d.typeVars=[].
The opaque negative probes from checkpoints 1–2 cannot instantiate this same
`ht.reorg`: source-WF rejects X, and the runtime invariant has no opaque
type-variable payload. Conversely, binding X admits the probes but requires
the corresponding nonempty Δ and makes their identity `ht.reorg` inconsistent.
These configurations cannot be silently interchanged.

**Exact missing original premise:**

```lean
SourceTransport BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty BC.LftCtx.empty
  (identitySignature [] []) identitySubst SharedAccessCounterexample.env.outFrames
```

Its inhabitation is NOT proved or disproved in this run. No admitted producer
was used to fill it. The actual source theorem remains open, not refuted.

**Dead ends:** Bare rfl access assembly leaves opaque lookup/metavariable
ambiguity; provide the explicit typed root lookup before `EnvAccess.base`.
Source-WF simplification leaves the actual conditional Compat premise; finish
with `.refl rfl`, rather than treating the simplified goal as closed.
The fallback outcome must be the explicit singleton, not an unresolved `_`.

**Next step:** Expose honest reusable existential statements, check exact-module
private/generated axioms and BODY+TYPE origins, save timings, hand off without
production admissions or further proof-frontier work.

**File saved to disk:** yes. Production unchanged.

### Checkpoint 2 — Frozen shared identity transport excluded independently

**Context:** Dedicated Tests /
`identity_frozen_shared_marker_excludes_sourceTransport b`.

**Status:** proved for both Booleans; full actual-file MCP
`success: true, items: []`. No admissions in the dedicated test.

**Exact configuration:** `σ = ⟨id, BC.Value.var⟩`,
`f_d.lifetimes = [a]`, `f_d.typeVars = ["X"]`,
`Γ₀ = Γ = Ξ = sealedContext` with live/frozen `{a}`,
`Δ = sealedTypes b`, `saved = (sealedSource b).outFrames`.
The source environment is

```text
r ↦ &a shared (symbolic 1 (Bool b))
opaque ↦ X
```

and `X`'s runtime payload seals the shared loan and its unresolved conditional.
Unlike the prior local-call fixture, BOTH source bindings are formally WF under
the actual signature context:

```lean
simp [source, τ, reflectedFlagBorrow, Value.toBC,
  identitySignature, BC.FunDecl.tyVarCtx]
```

**Approach:** Invoke the actual universal `ht.reorg` on the genuine conditional
step at the named root `r`; all invocation premises are proved. The exact
lifted context equals `sealedContext`, with no reflexive-probe endpoint ambiguity.

```lean
cases b with
| false => exact .single (.addIfThenElseFalse hflag ha (.refl rfl) hl hτ hwrt rfl)
| true => exact .single (.addIfThenElseTrue hflag ha (.refl rfl) hl hτ hwrt rfl)
...
rw [identity_lift_sealed] at hr' hi'
apply sealed_impossible b hr' hi'
simpa [substEnv, target, τ, reflectedFlagBorrow, Value.toBC,
  BC.Value.subst, identitySubst] using hb'
```

`sealed_impossible` independently excludes EVERY finite operational Reorg
exact-image full-invariant endpoint; no admitted source transport is used.
The excluded universal field is precisely `SourceTransport.reorg`, not
`hcall`, `hLower`, or a runtime fuel restriction.

**Additional legitimate obligations closed:** `empty_decl_callFrozenInductionStep`
is proved at ALL fuels by named source-statement constructor inversion.
The CALL case contradicts `BC.DeclCtx.empty.HasFunDecl`, so no universal handler
is assumed. `zero_source_lower` proves the complete `hLower` input at `n = 0`
by `Nat.not_lt_zero`; it does not restrict calls to fuel zero.

**Remaining goal(s):** none for these helpers. The ordinary, non-opaque,
empty-type-variable fixture still cannot be excluded by these marker probes.

**Next step:** Persist the exact ordinary original-premise fixture with every
non-transport premise, then audit the complete module and stop at the evidenced
identity boundary. No source-switch constructor reassembly is planned.

**File saved to disk:** yes. Production unchanged.

### Final bounded handoff — Option (3), genuine interface boundary

**Status at 2026-10-01 10:35 UTC**

**Result:** SourceExecution remains open, not refuted. No production edit or
admission is justified by this run. The materially new result is a formally
proved distinction between (a) empty-signature marker source-WF exclusion,
(b) genuinely source-WF bound-marker identity configurations whose universal
`SourceTransport.reorg` is impossible, and (c) the non-opaque ordinary shared
projection fixture where every OTHER original source-step premise is checked
but transport inhabitation remains open.

The ordinary checked fixture deliberately reuses the existing broad `Bool`
tuple view, not a newly claimed singleton ordinary view. The frozen sealed
fixture does have the singleton symbolic Boolean view; it is used only to
disprove the identity transport interface, not to assemble symbolic SWITCH.
No complete-original-premise source-switch counterexample is claimed.

**Public declarations in namespace `BorrowCheck.LLBCA.Call`:**

| Declaration | Exact result |
|---|---|
| `source_empty_signature_marker_not_wellFormed` | `¬ (.var "X").WellFormed D (empty signature).tyVarCtx` |
| `source_marker_exact_image_requires_fixed_variable` | Exact two-binding marker image implies `σ.applyTy "X" = .var "X"` |
| `source_identity_bound_marker_transport_uninhabited` | `∃ Δ saved, TyVarCtx.WellFormed D Δ ∅ ∧ ¬ SourceTransport D Δ ∅ ∅ (signature [] ["X"]) id saved` |
| `source_identity_frozen_shared_transport_uninhabited b` | `∃ Δ Γ saved`, live/frozen Γ=`{a}`, Δ WF at Γ, and no identity transport for signature `[a] ["X"]` |
| `source_ordinary_identity_nontransport_fixture` | `∃ Ξ E Ω_s Out`, every original source-step premise other than ht, actual ordinary BC SWITCH at n=0, and no original-E Place |

**Final validation:**

| Check | Wall | User | System | Exit |
|---|---:|---:|---:|---:|
| Targeted exact test compile, refreshed owning olean | 4.65s | 2.01s | 1.39s | 0 |
| Exact-module private/public/generated axiom audit | 7.19s | 4.54s | 1.35s | 0 |

Actual test-source full MCP diagnostics: `success: true, items: []`.
MCP `lean_verify` checks all five public roots: only `propext`, `Quot.sound`,
and, where required, `Classical.choice`. Source-scan “opaque” hits are the
fixture binder name/comments, not an opaque proof or admission.
The refreshed compiled module audit checked **39** exact owning declarations,
including **33** theorem/equation/splitter/simp declarations, with loaded BODY
and TYPE dependencies; EVERY root is standard-only. No tainted owning root
requires an origin justification. This is not a claim that all imported
modules are admission-free or that a global build passes.

MCP's first audit scratch call was UNKNOWN (false + no items). Waited 30s and
retried; actual audit errors were then corrected. Final synchronous per-file
audit exited 0. There were no >60s definitive timing outliers.

**Production frontier independently rechecked:** Exactly the original three
SourceExecution errors at 105 (ordinary Place/operand mismatch), 110 (simp),
and 41 (missing symbolic case), with no additional errors or warnings.
No source switch realization constructor was reconstructed.

**Preservation:** All **23** protected definitions match the frozen snapshots.
Frozen source hashes remain **72/73**, with ONLY the pre-existing owner edit
to `doc/Proofs/llbca.typ` and the same hash as the previous worker's report.
No index operations were run.

**Persistent artifacts:** Session files prefix
`symbolic-source-switch-identity-fbf40062-` contains final test source,
audit source, audit log, test-check log, preservation JSON, protected-definition
log, and validation summary. Optional project scratch is removed at handoff.

**File +/− (worker-owned only):**

- `SourceExecution.lean`: **+0/−0**.
- `Tests/SymbolicSourceSwitchIdentityCounterexamples.lean`: **+364/−0**.
- This NEW report: added; final line count recorded in validation summary.
- `lean/SymbolicSourceSwitchIdentityScratch.lean`: removed after archival.

**Remaining exact ordinary boundary:** Inhabitation of the empty-signature,
empty-Δ identity `SourceTransport` printed in checkpoint 3. Neither its seven
universal fields nor its negation have been supplied for that configuration.
The marker probes demonstrably cannot be silently used there.
Parent decides the next step and owns the single final independent review.
No global build, next frontier, review dispatch, staging, commit, or push.
