# Empty-source identity transport — c7a9b9ec

**Status at 2026-10-01 10:37 UTC**

Direct parent ownership handshake received. Sole proof writer. Only the dedicated
test, optional SourceExecution (conditional on a complete original proof), owned
scratch, and this report are writable. No nested agents, review dispatch, global
build, staging, commit, or push. Rules, invariant definitions and original theorem
statements remain frozen.

### 1 — Exact interface and previously established boundary

**Context:** SourceTransport / the empty-signature identity configuration.

**Finding:** Read both complete predecessor reports and the actual dedicated test.
Its ordinary fixture proves every original premise except transport. The bound-X
negative fixtures cannot instantiate empty-signature source well-formedness.
The seven fields are morph, operand, statement, subtype, context, valid, reorg.
The last field quantifies over all source-WF reorganizations and demands an actual
framed runtime result; source evaluation reflexivity alone cannot provide it.

**Next step:** Examine sound per-operation reorganization interfaces and establish
the six BC-side fields without importing an admitted realization producer.

**File saved to disk:** yes. Source files unchanged.

### Checkpoint 1 — Operand and full statement fields proved without realization

**Context:** Dedicated test / `empty_identity_morphism`,
`empty_identity_operand`, `identity_value_subst`, `identity_env_subst`,
`empty_identity_bc_reorg`, `empty_identity_statement`.

**Status:** proved in actual file; full MCP diagnostics `success: true, items: []`.
`lean_verify empty_identity_statement` reports only propext, Classical.choice,
Quot.sound. Statement is genuinely universal, including symbolic switches,
and yields the actual `SourceOutcome` certificate; it is not asserted by rfl.

**Approach taken:** Instantiate the sound BC-only `evalOp_subst`,
`evalRv_subst`, `callee_evalStmt_subst` transports. The CALL case is impossible
under D.empty, explicitly by all statement constructors. Prove BC identity
reorganization separately using source identity and source well-formedness
preservation:

```lean
have key : ∀ {a b : BC.LftCtx × BC.Env},
    Relation.ReflTransGen (fun a b : BC.LftCtx × BC.Env =>
      BC.DirectReorg BC.DeclCtx.empty (identitySignature [] []).tyVarCtx
        a.1 a.2 b.1 b.2) a b →
    (∀ p ∈ a.2.bindings,
      p.2.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx) →
    ∀ p ∈ b.2.bindings,
      p.2.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx := by
  intro a b hr
  induction hr with
  | refl => exact fun h => h
  | tail hpre hstep ih =>
      intro h
      exact directReorg_wellFormed hD hstep (ih h)
```

**Dead end:** The first statement proof used `callee_reorg_preserving_source`,
whose axiom check revealed sorryAx. Removed it rather than claiming that an
empty-signature instantiation cleans a tainted theorem. The replacement above
does not call any admitted runtime simulator or source realization.

**Exact identity tactic pattern:** Unfold `BC.Value.subst` BEFORE unfolding
`identitySubst`, so induction equalities still match:

```lean
case mutBorrow =>
  intro α p c ihp ihc
  simp only [BC.Value.subst, ihp, ihc]
  simp [identitySubst]
```

MCP `lean_goal` exposed the earlier ordering failure. `lean_multi_attempt`
checked three corrected one-case sequences, all closing with no diagnostics.
Multiline snippets needed a single-line tactic sequence at column 5; the
earlier malformed insertion diagnostics were not counted as proof success.

**Remaining goals:** none for these helpers. The runtime `reorg` field remains
unproved; BC reorganization preservation above is NOT a runtime witness.

**Next step:** Complete context/valid/subtype fields and formalize the precise
restricted operational frontier. Production remains unchanged.

**File saved to disk:** yes.

### Checkpoint 2 — Six fields complete; exact equivalence proved

**Status at 2026-10-01 10:46 UTC**

**Context:** Dedicated test /
`source_empty_identity_six_transport_fields`,
`source_empty_identity_transport_iff_framed_reorg`.

**Status:** proved, full actual-file MCP `success: true, items: []`.
The six-field conjunction matches morph/operand/statement/subtype/context/valid
with every original quantified source-WF/signature premise. It does not assert
runtime execution or transport inhabitation. The equivalence removes only
definitional identity substitutions, vacuous empty-signature facts, and the
source-WF postcondition independently proved by BC reorganization preservation.
It proves that the unresolved runtime field is exactly sufficient as well as
necessary; no new production hypothesis or invariant was introduced.

**Remaining exact field (for ANY saved, hence the requested saved):**

```lean
∀ (Ξ Ξ' : BC.LftCtx) (Ω Ω' : BC.Env) (E : Env),
  (∀ p ∈ Ω.bindings, p.2.WellFormed BC.DeclCtx.empty
    (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).tyVarCtx) →
  Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty Ξ [] E →
  E.toBC = Ω →
  (∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
    w.Frozen BC.LftCtx.empty) →
  FrameTransport saved E.outFrames →
  BC.Reorg BC.DeclCtx.empty
    (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).tyVarCtx
    Ξ Ω Ξ' Ω' →
  ReorgFrameResult BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty Ξ E Ξ' Ω'
```

**Operation-specific interface checks:** `#print axioms` establishes that
equivalence, fresh-lifetime, add-constraint, rename and collapse framed producers
are standard-only. The subtype and end-lifetime framed producers contain
sorryAx; they cannot be used as sound universal restricted evidence without
independent replacement. Both FreshSymbolic namespace producers are standard-only,
but one requires full runtime symbol freshness and the other changes the symbol
correspondence. Neither is the required exact framed universal conclusion.

**File saved to disk:** yes. Production remains unchanged.

### Checkpoint 3 — Concrete FreshSymbolic route: stronger freshness unavailable

**Context:** Owned scratch / `empty_fresh_probe`.

**Status:** abandoned at a precise open goal, NOT claimed impossible.
The probe carries genuine empty-signature source-WF, full invariant at Δ.empty,
exact identity image, frozen-variable premise, and FrameTransport from empty saved.
It uses the actual source fresh-symbol access/write/freshness premises, not a
refl reorganization probe.

**Attempt:**

```lean
rw [← hb] at ha hs hw
have hsRuntime : s ∉ E.symbols := by
  exact?
obtain ⟨E', hr, hi', hb'⟩ :=
  freshSymbolic_sim_of_runtime_fresh hi ha hsRuntime hw
```

**Exact goal from MCP:**

```text
Ξ : BC.LftCtx
Ω Ω' : BC.Env
E : Env
p : BC.Place
τ : BC.Literal.Ty
π : BC.Path
s : SymbolId
hsource :
  ∀ q ∈ Ω.bindings,
    BC.Value.WellFormed BC.DeclCtx.empty
      { lifetimes := [], typeVars := [], inputs := [], output := BC.Value.lit BC.Literal.Ty.bool,
        locals := [], body := [], move := [], forget := [], lifetimeConstraints := ∅ }.tyVarCtx q.2
hi : Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty Ξ [] E
hb : E.toBC = Ω
hv :
  ∀ q ∈ E.bindings,
    ∀ {P : PathElems} {name : String} {w : Value}, Read q.2 P (Value.var name w) →
      Value.Frozen BC.LftCtx.empty w
hframe : FrameTransport { elems := [] } E.outFrames
ha : BC.EnvAccess Ξ E.toBC p BC.Capa.mut (BC.Value.lit τ) π
hs : s ∉ E.toBC.symbols
hw : BC.EnvWrite E.toBC π (BC.Value.symbolic s τ) Ω'
⊢ s ∉ E.symbols
```

**Dead ends checked by `lean_multi_attempt`:**
`exact hs` fails on visible versus full runtime support;
`exact?` cannot close;
`simpa [Env.symbols, Env.toBC, BC.Env.symbols] using hs` exposes distinct
folds over all runtime bindings and named current-frame BC bindings.
Even if this stronger freshness were available, the selected endpoint still
needs frozen-variable and frame preservation. Reusing initial `hv`/`hframe`
for a changed E' is a type mismatch, not a proof; it was not kept.

**Next step:** Try the sound namespace-changing producer without stronger
freshness and inspect its exact-image/framing goals.

**File saved to disk:** yes (unclosed scratch, no explicit sorry); final artifact
will remove this scratch after archival.

### Checkpoint 4 — Distinct namespace route produces two exact endpoint gaps

**Context:** Scratch / `empty_fresh_namespace_probe`.

**Status:** abandoned after actual goal inspection, no final unproved helper
kept in the dedicated test. This is a second concrete attempt at the first
operational case, not a repeated general SWITCH proof.

**Exact successful prefix:**

```lean
rw [← hb] at ha hs hw
have ha' : BC.EnvAccess Ξ (E.toBCWithSymbols id) p .mut (.lit τ) π := by
  simpa only [Env.toBCWithSymbols_id] using ha
have hs' : s ∉ (E.toBCWithSymbols id).symbols := by
  simpa only [Env.toBCWithSymbols_id] using hs
have hw' : BC.EnvWrite (E.toBCWithSymbols id) π (.symbolic s τ) Ω' := by
  simpa only [Env.toBCWithSymbols_id] using hw
obtain ⟨E', hr, hi', ρ, hρ, hb'⟩ :=
  freshSymbolic_simWithSymbols hi Function.injective_id ha' hs' hw'
refine ⟨E', hr, hi', ?_, ?_, ?_⟩
```

**Exact common context:** all original probe hypotheses from checkpoint 3 remain;
the additional hypotheses reported by MCP are:

```text
ha' : BC.EnvAccess Ξ (Env.toBCWithSymbols id E) p BC.Capa.mut (BC.Value.lit τ) π
hs' : s ∉ (Env.toBCWithSymbols id E).symbols
hw' : BC.EnvWrite (Env.toBCWithSymbols id E) π (BC.Value.symbolic s τ) Ω'
E' : Env
hr : Reorg BC.DeclCtx.empty TyVarCtx.empty Ξ E Ξ E'
hi' : Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty Ξ [] E'
ρ : SymbolId → SymbolId
hρ : Function.Injective ρ
hb' : Env.toBCWithSymbols ρ E' = Ω'
```

**Remaining goals from MCP:**

```text
case refine_1
⊢ E'.toBC = Ω'

case refine_3
⊢ FrameTransport E.outFrames E'.outFrames
```

The variable-payload goal **is closed independently**, not by reusing hv:

```lean
intro q hq P name w hread
obtain ⟨Α, hwell⟩ := (hi'.core.wellFormedAndLive.bindingsWf q hq).read hread
obtain ⟨τ, hτ, hw, hs, hf, ht, hforget⟩ := hwell
simp [TyVarCtx.empty] at hτ
```

Initial `exact hf` was correctly rejected: it only supplies Frozen Ξ, not Frozen ∅.
The actual empty type context excludes the variable read altogether, which is
why the corrected proof works. Added this as the sound private test helper
`empty_types_var_frozen`; the final exact equivalence now removes the redundant
variable-freezing input too, while retaining every original production premise.
`ordinary_saved_empty` proves that the requested fixture's saved value is exactly
`⟨[]⟩`.

**Dead ends:** At a fresh blank line, `lean_multi_attempt` checked `exact hb'`,
`simpa only [Env.toBCWithSymbols_id] using hb'`, and `exact?`. All genuinely fail:
ρ is an arbitrary injective output map, not id. No symbol-renaming runtime rule
was invented and no source exact-image requirement was weakened. Full scratch
diagnostics after closing the variable branch report exactly the two open
`exact?` goals, with no other errors or warnings.

**First exact new operational lemma required:** checkpoint 3's theorem statement
with conclusion `ReorgFrameResult ... Ξ E Ξ Ω'`, under visible-only freshness
`s ∉ Ω.symbols`, source-WF at the empty signature, complete invariant at Δ.empty,
exact image E.toBC=Ω and empty saved-frame transport. Its proof must select an
actual endpoint with IDENTITY image and frame preservation—e.g. a sound restricted
collision preparation before the fresh-symbol step. The clean namespace producer
proves real execution but not that postcondition. This is not a proof that such
an endpoint is impossible; neither A nor B is claimed.

**Next step:** Bounded option C reached: six universal fields standard-only, exact
remaining equivalence, and two actual operation-specific failed approaches.
Perform targeted owning-file compilation, exhaustive axiom/dependency audit,
preservation checks, archive and remove owned scratch. No production edits.

**File saved to disk:** yes.

### Final bounded handoff — Option C, six fields and an exact operational frontier

**Status at 2026-10-01 10:52 UTC**

**Result:** Neither the exact empty-signature identity SourceTransport nor its
negation is claimed. SourceExecution remains unproved, not refuted, and no new
production admission is justified. The narrow investigation is materially beyond
the predecessor's undifferentiated “need ht”: **all six non-runtime universal
fields are proved standard-only**, and the exact remaining runtime field is
characterized by a proved equivalence.

**New public declarations:** Both at
`lean/BorrowCheck/LLBCA/Proofs/Tests/SymbolicSourceSwitchIdentityCounterexamples.lean`.

- `source_empty_identity_six_transport_fields`, line 465: exact
  morph/operand/statement/subtype/context/valid conjunction, no runtime
  reorganization input and no SourceTransport assumption.
- `source_empty_identity_transport_iff_framed_reorg`, line 536: for any saved,
  hence the requested fixture's exact saved, transport exists iff universal
  genuine framed runtime reorganization exists. The RHS remains unproved.
  It retains source-WF, full invariant, exact image, actual source reorganization,
  and saved-frame transport; signature freezing is vacuous and variable
  freezing follows from Δ.empty, with a checked independent proof.
- Private `ordinary_saved_empty`, line 458, checks that the fixture's saved is
  precisely `⟨[]⟩`; no silent substitution between marker and empty configurations.

**Missing operational theorem:** `empty_fresh_probe` from checkpoint 3 is the
first concrete direct-rule obligation. Its source freshness is only visible
freshness; the existing exact-ID theorem demands stronger runtime freshness.
The alternate clean namespace theorem selects a real execution and full invariant,
but leaves exactly identity-image and caller-frame goals after the independent
empty-variable proof. These failed attempts do not refute universal transport.
Subtype and end-lifetime framed helper axiom checks additionally prevent treating
the remaining cases as already sound. No admitted producer was used in a final
proof, and no false admitted theorem was combined with a counterexample.

**Final validation:**

| Check | Wall | User | System | Exit |
|---|---:|---:|---:|---:|
| Actual test file, refreshed exact owning olean | 25.81s | 2.91s | 2.15s | 0 |
| Exhaustive exact-module axiom/BODY+TYPE audit | 25.21s | 5.43s | 1.85s | 0 |

Actual test full MCP diagnostics: `success: true, items: []`. Both new public
roots independently pass MCP `lean_verify` with only propext, Classical.choice,
Quot.sound. The axiom audit inspects **51/51** exact owning declarations,
including **45** public/private/generated theorem/equation/splitter/simp
declarations. Every owning BODY and immediate BODY+TYPE dependency is loaded.
Every root is standard-only: **zero tainted owning roots**, so no unidentified
or unloaded tainted dependency was accepted. Existing source-scan “opaque”
matches are the predecessor's fixture binder/comment vocabulary, not opaque
proof declarations. This does not certify imported modules admission-free.

The first audit MCP response was UNKNOWN (false/empty). Waited 30s and retried;
the retry returned many infos but no positive whole-file success verdict.
Used one definitive synchronous per-file fallback, exit 0. No timing exceeded
60s. No global build, dependency rebuild loop, or SourceExecution reproof was run.

**Preservation:** all **23** protected definitions match. Frozen source matches
remain **72/73**, with ONLY the acknowledged owner-staged `doc/Proofs/llbca.typ`
hash `dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd`
(snapshot expected `a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c`).
No rebaseline, staging, resets, commits or pushes. The dedicated predecessor's
entire 364-line source is preserved, with insertion-only changes.

**Worker-owned per-file +/−:** dedicated Tests **+384/−0** (748 final lines);
SourceExecution **+0/−0**; new report added; owned scratch removed after archival.
SourceExecution's existing staged owner change was not touched.

**Persistent artifacts:** supplied session files prefix
`symbolic-empty-source-transport-c7a9b9ec-` contains the stronger-freshness open
probe, namespace open probe, exact final test, audit source/log, compile log,
protected-definition log, frozen preservation JSON and final validation summary.
The open probes are explicitly NOT final proofs and contain no explicit sorry.

**Cleanup / ownership:** scratch source removed; no scratch-generated files
were created by the no-output audit invocation. Parent owns global build,
staging, any subsequent campaign and the one final independent review.
