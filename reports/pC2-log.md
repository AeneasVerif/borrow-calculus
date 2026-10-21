# Agent C log, round 2 (branch pn/pC, base son/fn1 = 83bacf33)

Items: (1) RC-12-cmb-content, (2) R5 ×2, (3) reinst_end-general. Baseline 17 `declaration uses sorry`.

## (3) reinst_end-general — CLOSED (commit d9e905b8)
- Finish.lean (`Env.WellFormed.endLifetimes`, `sbToSl` case) ended the shared-loan link from
  `kill(Γ, A)` into `Γ.endLifetimes A`; `LLBCA.LftCtx.endLifetimes` is (reducibly) `killSet`, so
  the contexts do not move: exactly the proved instance `SharedSubtypeVTP.endLifetimesCtxRec`
  (`Ξ = kill(Γ, A)`, `live ⊆ Ξ.live` by `subset_rfl`; full WF of the loan content from
  `Env.wellFormed_read_at`). Switched; the general `SharedSubtypeVT.endLifetimesCtxRec` /
  `endLifetimesCtx` (with the PN-TODO sorry) deleted, and the now unused private
  `SharedEndCtx.terminal` in Finish. Build green, 16 sorries.

## (1) RC-12-cmb-content — NARROWED (commit 39400d57), not closed
Done (proof-side, no statement of a rule/invariant/top-level theorem touched):
- `Subtype.toEndTransform` (Preserve) takes `hkeep : source.CyclicLinks target` instead of
  deriving it from the `Subtype` step; its only remaining caller, PreserveSimple
  `preserve_simple_write`, takes `hkeep` too, discharged at its 13 `DirectSimpleEnd` cases (in-place
  rewrites of a node's own metadata) by the new `Value.CyclicLinksR.of_childAt_eq` /
  `Value.CyclicLinks.of_childAt_eq` (RetargetLinks; same children, not a cyclic root),
  `Value.CyclicLinksR.cyclicMutBorrow … Value.CyclicLinks.refl` (cyclicMutBorrowKeep) and
  `Value.CyclicLinksR.cyclicMutLoan` (now public). `Value.CyclicLinks.refl` made public.
- TransformVirtualToFake reads the retained values from its `SequenceLinks` (`hlinks`) instead of
  `SubtypeSteps.cyclicLinks`; `SubtypeSteps.cyclicLinks` deleted; the unused private
  `Value.EndTransform.virtualMutLoan_fakeMutLoan` (Preserve) deleted.
- The false `Subtype.cyclicLinks` (sorry, docstring updated) now has exactly two consumers:
  Reorg/Subtype `BindingRetargets.envRead_cyclicMutBorrow_{target,origin}Eq` (→ `cmlToCmbData` /
  `cmbToCmlData` of `RetargetedBindings.wellFormedAndLive`) and Restore
  `subtypedValSequence.links` (→ `SequenceLinks.cyclicLinks`, Eq, read by ~25 Transform* sites).

Why it cannot be deleted this round (all remaining producers are outside my files or need a new
sorry in a wrapper kept for another agent's call site):
- The fact needed is "contents kept" (`source.CyclicLinks target`); `Subtype` alone never gives it
  (`Subtype-CyclicMutableBorrow` moves the content). It holds for the steps the proof constructs:
  the only constructive CMB case of `transportSubtypeBackwardCoreH` (TLSB l. ~2537) keeps the
  content (`.refl rfl`), `Value.strictView` and `Value.dropDeadHidden` leave CML/CMB nodes untouched.
- Sequence side: every `subtypedValSequence.links` call gets its sequence from
  `transportSubtypeSequenceBackward*`/`transportNoHardSubtypeSequenceBackward*`/
  `transportLiveSubtypeSequenceBackward` (TLSB core, A/D area), except
  `Env.returnReserved_sbToSl` (TransformReservedReturnShared), which takes `hseqP`/`hseqF` as
  hypotheses from **Schedule.lean l. 2871 (agent B)**, and which needs the Eq contents
  (`return_cmb_target`: the target CMB's content is `innerCut`).
- Reorg side: `BindingRetargets` producers are `reflAt`/`reflFrom`/`retargetBindingsIdAux`/anon
  branch (refl), `retargetBindingsAux` named branch (`BC.Subtype.retargetValue` = TLSB Live
  sequence, then `strictView` in strict mode), `Env.dropDeadHidden_retargets`, and
  `RetargetedBindings.updateAt`/`updateNamed`, called by Refinement.lean:95,
  ViewUpdatePreserve.lean:789 (via `retargetValue`), SharedReloc ×2 (fresh shared loan around the
  rule's `hsub : v_a ≤ v_l`) and **`Sim/Call/Return/Output.lean:155` (agent A)**.

Exact plan to close (each step keeps the build green if done in this order):
1. A/D (TLSB owners): add `v.CyclicLinks v'` as a last conjunct of both parts of
   `transportSubtypeBackwardCoreH` / `transportSubtypeBackwardCore` and of the wrappers
   `transportNoHardSubtypeSequenceBackward`, `transportLiveSubtypeSequenceBackward`
   (single steps: the CMB case is `CyclicLinksR.cyclicMutBorrow rfl` + IH, the other cases
   `CyclicLinksR.wrap`/`of_childAt_eq`/structural; sequences: `Value.CyclicLinks.chain`).
   Then (me) the TSB file wrappers (`…Frozen`, `…NoHard…Frozen`, `…In`) forward it.
2. (me) `subtypedValSequence.links` takes `hkeep : source.CyclicLinks target`; its 12 callers pass
   the new conjunct; `Env.returnReserved_sbToSl` gets `hkeepP hkeepF` — **B** passes them in
   Schedule.lean (they come from the same restore lemmas that build its `hlinks`).
3. (me) 9th conjunct `source.2.CyclicLinks target.2` in `BindingRetargets` (RetargetDefs.lean);
   producers: refl cases `Value.CyclicLinks.refl`; `retargetValue` returns it (TLSB conjunct +
   `v.CyclicLinks v.strictView`, to prove with `CyclicLinksR.wrapRight` for the dropped
   `shrLoan false _ none` wrappers — `loan` is invisible to `branches`/`borrowTrace`);
   `dropDeadHidden` likewise; `updateAt`/`updateNamed` take `hkeep` (Refinement/ViewUpdate:
   from `retargetValue`; SharedReloc: from the producer of the rule's `hsub`, identity for
   Rv-SharedBorrow-Fresh). **A** switches Output.lean:155 to the `hkeep` form.
4. (me) `cmlToCmbData`/`cmbToCmlData` read the conjunct; delete the two `…Eq` lemmas and
   `Subtype.cyclicLinks`. Net: −1 sorry, no new one.
Alternative to step 3 with fewer touched producers: the weaker conjunct "every CMB of the target
has its content from a CMB of the source with the same id" suffices for `cmlToCmbData` /
`cmbToCmlData` together with `hwf.borrowUnique` (no path tracking), but the producers are the
same.

## (2) R5 ×2 — BLOCKED on an invariant/rule change (owner/A); no code change this round
Consumers of the false `Value.sharedCore_toBC` / `SharedSubtypeVTP.toSharedCore_le`
(`SharedSubtypeVT.toSharedCore`), with what each really asks:
- HardStep ~1312 (`ReorgEnd-MutableBorrow-Cyclic`): WF of the new CMB, conjunct
  `SharedSubtypeGhost τ_c_0 τ_c` with `τ_c_0 = v.sharedCore D` (the rule's choice,
  Reorganization.lean `mutBorrowCyclic`) and `τ_c = v'_c.toBC`.
- PreserveGiveBack ~171, ~459 (`ReorgEnd-MutableBorrow-Kill`): WF of the new DMB, same conjunct
  with `τ_c_0 = v_c.sharedCore D`, `τ_c = v_c.toBC`.
- CyclicPair ~1290, TransformGiveBackShared ~201: the view rules
  `SharedSubtype-{Cyclic,Dead}MutBorrow` (premise `τ_c_0 ≤& τ'_c`) for every view `τ'_c` the
  content had before the kill.
  These four are **false as stated** whenever the borrowed value contains a function pointer
  whose two types are pinned at unrelated instances (formal cex `r5.*`,
  `Proofs/Tests/SharedCoreFnPtr.lean`): no single BC type is below every pinned view, so neither
  the WF conjunct nor the view premise can be established for `τ_c_0 = shared_core(v_c)`. Not a
  proof gap: the invariant (`wf_value` of DMB/CMB) and the two view rules need a change.
  Proposal (for A / owner): store the pinned initial current view of a dead/cyclic mutable
  borrow as *value-level* data, i.e. keep `shared_core` as a value whose function-pointer
  leaves keep `f, τ⃗` (spec § 5 "keep as data, re-anchor the premises", extended from
  `SharedSubtype-FnPtr`/`Copy-FnPtr` to `τ_c,0`), and read the WF conjunct and the two view
  premises as a shared view of that value (`⊢ core ≤& τ'` by the value judgement, whose FnPtr
  case is the pin). Then `core ≤& view` holds for every view (the pinned leaves accept any
  pinned view of the same `f, τ⃗`), `core ≤& toBC` too, and HardStep/PreserveGiveBack/CyclicPair/
  TransformGiveBackShared go through with `Value.sharedCore_shared`-style lemmas. Smaller
  alternative (weaker): a WF conjunct "`v_c` has no function-pointer value" for borrows that may
  be killed — almost certainly too strong for the language.
- SharedCorePrefix (l. ~169, ~181, ~285), SourceConstructorPullback ~630,
  SourceConstructorReflection ~88: not invariant-blocked, but they use "the core bounds every
  view" structurally (core as common lower bound of two views; source depth of the core equals
  that of every view). Re-anchoring = re-proving them by inversion of the views themselves
  (Reflection: the leaf cases can use `toSharedCore_le_of_noFnPtr`, NoFnPtr of a leaf is `True`;
  the ~10 wrapper cases need a direct inversion of `SharedSubtypeVTP` at the wrapper, with the
  Skip rules); SharedCorePrefix's `.shared` steps would have to be stated from the view rather
  than the core. Several hours each and no sorry reduction while the four blocked consumers keep
  the lemmas alive; not attempted. If the proposal above is adopted they become unnecessary.

## STATE AT HAND-OFF (agent C, round 2)
- Branch pn/pC (worktree /Users/sonho/Projects/bc1-par/pC); commits d9e905b8 (item 3),
  39400d57 (item 1 narrowing, HEAD). `lake build` GREEN (reports/pC2-final.log, 3178 jobs),
  **16** `declaration uses sorry` (baseline 17).
- Closed: (3) reinst_end-general (sorry removed, general lemma deleted).
- Open: (1) RC-12-cmb-content — false `Subtype.cyclicLinks` kept (1 sorry) for two consumers
  only; closing needs the TLSB conjunct (A/D), Schedule's `returnReserved_sbToSl` call (B),
  Output.lean (A), then my steps 2–4 above. (2) R5 ×2 — four consumers need an invariant/rule
  change (proposal above, owner/A); the other three would need re-proofs by view inversion.
- No rule, invariant, reference or top-level theorem statement changed; no axiom. Changed
  proof-helper statements: `Subtype.toEndTransform` (+`hkeep`), private
  `preserve_simple_write` (+`hkeep`). New: `Value.CyclicLinksR.of_childAt_eq`,
  `Value.CyclicLinks.of_childAt_eq`; made public: `Value.CyclicLinks.refl`,
  `Value.CyclicLinksR.cyclicMutLoan`. Deleted: `SharedSubtypeVT.endLifetimesCtxRec`/
  `endLifetimesCtx` (general), private `SharedEndCtx.terminal` (Finish),
  `SubtypeSteps.cyclicLinks`, private `Value.EndTransform.virtualMutLoan_fakeMutLoan` (Preserve).
- Leftover (cosmetic): the private `SharedSubtypeVTP.endLifetimesSan` still has the `strong`
  flag / `hfn` hypothesis although only `strong := true` is used now.
- Uncommitted by rule: Tests/SharedCoreFnPtr.lean (R5 counterexample), reports/.

# Round 2b (after merging son/fn1 = 730da32a; baseline 13 `declaration uses sorry`)

## (1) RC-12-cmb-content — CLOSED (commits b5710a46, 2bdab2a9); `Subtype.cyclicLinks` deleted
- TLSB (`transportSubtypeBackwardCoreH`/`Core`, `transportNoHardSubtypeSequenceBackward`,
  `transportLiveSubtypeSequenceBackward`) and the TSB wrappers (`…Sequence…`, `…Frozen`,
  `…NoHardFrozen`, `…In`) return `v.CyclicLinks v'` as a last conjunct. Not a local change:
  every result site of the 4800-line induction rebuilds a node, so each gets a keep proof from
  the shape of the node (≈100 sites, one appended component each; the only
  `Subtype-CyclicMutableBorrow` site is `CyclicLinksR.cyclicMutBorrow rfl refl`). Edits at the
  PS-1 site (A) are one appended `keepSame` on the result tuple.
- New public helpers (RetargetLinks): `Value.CyclicLinksR.of_children`, `of_childAt_eq`,
  `Value.CyclicLinks.keep{Same,Wrap,WrapRight,WrapLeft,FakeRight,Fields,Tuple,Adt,Trans}`
  (auto-param shape obligations, discharged by `rfl`/`simp only [Value.childAt]` at concrete
  constructors), `Write.cyclicLinks` (a write along a cycle-free path keeps the contents when
  the written value keeps those of the replaced one); `WriteRead.cycle_not_mem` (Place.lean);
  public `CyclicLinksR.trans/wrapRight/wrapLeft/leaf/symm/cyclicMutLoan`,
  `Value.CyclicLinks.refl/trans`.
- Consumers now take the fact from their producers: `subtypedValSequence.links (hkeep)`
  (12 callers via the TSB conjunct; `Env.returnReserved_sbToSl` gets `hkeepP hkeepF`, passed by
  Schedule from the restore lemma's `SequenceLinks`), `Subtype.toEndTransform (hkeep)` (round 2),
  `BindingRetargets` 9th conjunct `source.2.CyclicLinks target.2` (RetargetDefs) read by
  `cmlToCmbData`/`cmbToCmlData` (the `…Eq` lemmas now use it).
- Producers of the conjunct: refl cases; `BC.Subtype.retargetValue` (`Value.Retargets` gets the
  conjunct: TLSB + new `Value.cyclicLinks_strictView`); `Env.dropDeadHidden_retargets` (new
  `Value.cyclicLinks_dropDeadHidden`); `RetargetedBindings.updateAt/updateNamed (hkeep)`, whose
  callers are: `DirectRefine.physical_preserves` (new last premise of `DirectRefine.physical`,
  supplied at its only construction from the `BindingRetargets` conjunct), SharedReloc shared-loan
  writes (`hkeep : v_a.CyclicLinks v_l`, `Rv-SharedBorrow-Fresh` passes `refl`, root via
  `Write.cyclicLinks`), `EnvWrite.retargetNamed (hkeep)`, Output (A's file, allowed: one binder +
  one argument).
- Physical view updates: `PhysicalViewUpdatePlaceResult` records `v.CyclicLinks w` **grouped with
  its `SharedBorrowLinked` conjunct** (`(w.SharedBorrowLinked … ∧ v.CyclicLinks w)`), and
  `EnvWrite.retarget_preserves`/`EnvWrite.physicalRefine` take that pair as their `hsbNew`: the
  positional consumer `Sim/Call/Framing/Refinement/RefineFraming.lean` (agent A, not edited)
  only forwards that component, so it compiles unchanged. Producer `Value.retargetFoldedAdt`
  (its per-field `Good` gets the keep). If A prefers a separate conjunct, RefineFraming's two
  `obtain` patterns need one more binder.
- Statement changes of proof-layer helpers/judgements (no LLBCα rule, invariant, reference or
  top-level theorem touched): `BindingRetargets`, `Value.Retargets`,
  `PhysicalViewUpdatePlaceResult` (one conjunct each), **`DirectRefine.physical` (proof-layer
  checked-refinement judgement, `@[typst]` notation only, not used in the reference text): new
  last premise `v.CyclicLinks v'`** — flag for the coordinator; TLSB/TSB statements (+conjunct),
  `subtypedValSequence.links`, `Env.returnReserved_sbToSl`, `resBorrow_activate_from_sequence_checked`,
  `updateAt/updateNamed`, `retargetNamed`, `retarget_preserves`/`physicalRefine` (`hsbNew` pair),
  `sharedLoan_write_preserves`, `DirectRefine.physical_preserves` (+`hkeep`).
- Build green (reports/pC3-final.log), **12** `declaration uses sorry` (13 → 12).

## (2) R5 — implementation-ready proposal (rule/invariant change; owner + agent A)

**Problem (recap).** A dead or cyclic mutable borrow stores a *pinned initial current view*
`τ_(c,0) = shared_core(v_c)` (ReorgEnd-MutableBorrow-Kill / -Cyclic, llbca.typ l. 4848–4850),
with `shared_core(FnPtr(f, τ⃗, τ_fn, τ_fn,0)) = τ_fn,0` (l. 2014). `wf_value` asks
`τ_(c,0) ⊑& τ_c` (DMB l. 363, CMB l. 380; prose l. 150–152) and the two view rules ask
`τ_(c,0) ⊑& τ'_c` (SharedSubtype-CyclicMutableBorrow l. 2263–2270, -DeadMutableBorrow
l. 2271–2279). Under PN the two types of a pointer are pinned independently, and the views of a
pointer are any pinned instances: no BC type is below all of them (formal cex `r5.*`,
`Proofs/Tests/SharedCoreFnPtr.lean`). So the conjunct cannot be established at creation and the
premises cannot be derived for later views as soon as the borrowed value contains a function
pointer: HardStep (~1312), PreserveGiveBack (~171, ~459), CyclicPair (~1290),
TransformGiveBackShared (~201) consume the false `Value.sharedCore_toBC` /
`SharedSubtypeVTP.toSharedCore_le`.

**Proposed change: compare the pinned core up to function-pointer leaves.**
1. Reference, new definition (after `shared_core`, l. ~2016):
   `⌊τ⌋_fn` replaces every function-pointer type in `τ` by a fixed placeholder (structural on
   BC types). Core comparison:
   `D, Δ, Γ ⊢_ghost τ_0 ⊑&^core τ  ::=  ∃ τ_m. ⌊τ_0⌋_fn = ⌊τ_m⌋_fn ∧ compat(D, τ_0, τ_m)
   ∧ D, Δ, Γ ⊢_ghost τ_m ⊑& τ`.
   (τ_m agrees with the core outside pointer types and has compatible pointer types.)
2. `wf_value` DMB (l. 363) and CMB (l. 380): `#SSub(τ_(c,0), τ_c)` → `#SSubCore(τ_(c,0), τ_c)`;
   prose l. 150–152 accordingly ("… and `τ_(c,0) ⊑&^core τ_c` …: the pinned core fixes the
   shared view of the content outside function pointers; a pointer is compared through its pins").
3. SharedSubtype-CyclicMutableBorrow (l. 2266) and -DeadMutableBorrow (l. 2275): premise
   `D, Δ, Γ ⊢_ghost τ_(c,0) ⊑& τ'_c` → `D, Δ, Γ ⊢_ghost τ_(c,0) ⊑&^core τ'_c`.
   (ReorgEnd rules unchanged: they keep storing `shared_core(v_c)`.)
4. Lean (definition layer, agent A): `BC.Value.eraseFnPtr` (BC/…, structural) and
   `SharedSubtypeCore D Δ Γ τ₀ τ := ∃ τm, τ₀.eraseFnPtr = τm.eraseFnPtr ∧ BC.Compat D τ₀ τm ∧
   SharedSubtypeGhost D Δ Γ τm τ` (SharedSubtypeMixed.lean, next to `SharedSubtypeGhost`);
   `WellFormed.lean` l. 66 (DMB) and l. 103 (CMB): `SharedSubtypeGhost D Δ Γ τ_c_0 τ_c` →
   `SharedSubtypeCore …`; `Subtyping.lean` l. 158 (`SharedSubtypeVTP.cyclicMutBorrow`) and l. 167
   (`.deadMutBorrow`): same replacement in the premise. DocGen notation for `⊑&^core`.
5. Proofs (me, after A): replace the false lemmas by
   - `Value.sharedCore_core_toBC : v.WellFormed … → SharedSubtypeCore (v.sharedCore D) v.toBC`
     (τ_m := core with each pointer leaf replaced by its visible type τ_fn; the pointer case is
     `refl` + compat of the two pinned types, from both pins against the same signature; the
     other cases are the existing `sharedCore_toBC_gen` at `strong := false` with that leaf);
   - `SharedSubtypeVTP.toSharedCore_core_le : SharedSubtypeVTP Γ_b … v τ → … →
     SharedSubtypeCore (v.sharedCore D) τ` (τ_m := core with pointer leaves replaced by the
     view's pointer components; pointer case: the view itself, compat from its pin);
   - `SharedSubtypeCore.trans_shared` (with `⊑&` on the right), and the `SharedSubtypeCore`
     transports mirroring every transport of the old conjunct (`kill`/`killSet`/`endLifetimes`/
     substitution/`mono`/freeze): `eraseFnPtr` commutes with lifetime and type-variable maps
     (pointer types are erased whole), `Compat` and `⊑&` already have those transports.
   Then HardStep, PreserveGiveBack, CyclicPair, TransformGiveBackShared use the `core` lemmas
   (they only build the new WF conjunct / premise), and the false `Value.sharedCore_toBC` /
   `SharedSubtypeVTP.toSharedCore_le` are deleted with their 2 sorries (12 → 10).
   SharedCorePrefix / SourceConstructorPullback / SourceConstructorReflection keep using the
   true `_of_noFnPtr` variants where they suffice; elsewhere they switch to the `core` lemma and
   read the decomposition off `τ_m` (same constructors as the core outside pointer leaves; a
   pointer leaf has no constructor content and source depth 0).
6. Completeness sketch: the new conjunct and premises are implied by the old ones (take
   `τ_m = τ_0`), so every derivation the simulation builds today remains a derivation; the two
   creation sites get the conjunct from `sharedCore_core_toBC`, the view premises from
   `toSharedCore_core_le` at the time of the kill (the view of the content is a view of `v_c`)
   and from `trans_shared` when the view later moves.
7. Soundness sketch: `τ_(c,0)` is never BC-visible (`to_BC` of DMB/CMB uses `τ_p, τ_c`) and is
   only used to bound later shared views of the borrow's current. Outside pointer types the
   bound is unchanged (`⌊τ_(c,0)⌋_fn = ⌊τ_m⌋_fn`, `τ_m ⊑& τ'`). At a pointer leaf, a shared view
   of a dead borrow can never be called (the borrow is dead: no deref, BC types it `&dead`), and
   the retained content of a cyclic borrow keeps its own pins (`wf_value` FnPtr clause on `v_c`,
   `HtL(v_c, τ_c)`), which is what justifies a call after the content is given back
   (SharedSubtype-FnPtr checks the view against the signature of the function itself). Hence
   only shape (compat) is needed from the core at pointer leaves, which is what `⊑&^core` keeps.
   Proof obligation to check while implementing: the consumers of the old premise in
   TransformGiveBackShared/CyclicPair that re-derive a view of the given-back content
   (`sharedCore_shared` + `transGhost`) must take the pointer components of that view from the
   content's own pins instead of from `τ_(c,0)`.

## STATE AT HAND-OFF (agent C, round 2b)
- Branch pn/pC; commits b5710a46 (TLSB keep + EndLifetimes threading), 2bdab2a9 (Reorg-side
  producers, `Subtype.cyclicLinks` deleted, HEAD before this log). `lake build` GREEN
  (reports/pC3-final.log), **12** `declaration uses sorry` (13 → 12).
- Closed: RC-12-cmb-content (no new sorry). Parked: R5 ×2 (proposal above, needs the owner and
  agent A for the definition layer). Earlier: reinst_end-general closed.
- Files touched outside the original ownership, as allowed this round: TLSB (result tuples only,
  incl. one line at the PS-1 fnPtr site), TSB, Schedule (one call), Output (one binder, one
  argument); also unlisted Refinement/ViewUpdate*/SharedReloc/Rvalue/RetargetComplete/
  Retarget/CheckedRefinement/Place. Not touched: RefineFraming (A), compiles unchanged.
- Flag: `DirectRefine.physical` (proof-layer judgement, `@[typst]`) gained a last premise.
- No LLBCα rule, invariant, reference text or top-level theorem changed; no axiom.

# Round 3 — R5 implemented as RC-20 (after merging son/fn1; baseline 12, then 10 after the son/fn1 merges)

## RC-20 — core comparison for dead/cyclic mutable borrows (rule/invariant change, owner authority)

**What.** The pinned initial current view `τ_(c,0)` of a dead (DMB) or cyclic (CMB) mutable borrow
is now compared with the current views *up to its function-pointer types*.
- New definitions (llbca.typ l. 2023–2040, after `shared_core`; macros `pfnerase`, `jssubcore`
  in doc/helpers.typ l. 235–238):
  `⌊τ⌋_fn` replaces every function-pointer type by the placeholder `for⟨0⟩ fn() → () where ∅`,
  structurally under every other type constructor except the layout annotations (type of `⊥`,
  type arguments of a constructor application), which are kept;
  `𝒟,Δ,Γ ⊢_ghost τ_0 ≤&^fn τ ::= ∃ τ_m. ⌊τ_0⌋_fn = ⌊τ_m⌋_fn ∧ compat(𝒟,τ_0,τ_m) ∧
  well_formed(𝒟, Δ^BC, τ_m) ∧ 𝒟,Δ,Γ ⊢_ghost τ_m ≤& τ`.
- `wf_value` DMB (l. 366) and CMB (l. 383): `#SSub(τ_(c,0), τ_c)` → `#SSubCore(τ_(c,0), τ_c)`
  (macro l. 329); prose l. 150–155.
- SharedSubtype-CyclicMutableBorrow (l. 2288), -DeadMutableBorrow (l. 2297): premise
  `τ_(c,0) ≤& τ'_c` → `τ_(c,0) ≤&^fn τ'_c`.
- Lean: `fnErase`, `SharedSubtypeCore` (SharedSubtypeMixed.lean l. 418, 444, `@[typst]`
  `pfnerase` / `jssubcore`); WellFormed.lean l. 67 (DMB), l. 104 (CMB); Subtyping.lean l. 158
  (`SharedSubtypeVTP.cyclicMutBorrow`), l. 167 (`.deadMutBorrow`). DocGen regenerated
  (lean/documents/bc.typ), no `?…?`, `make check-doc` OK.
- Design changes w.r.t. the round-2b proposal: `wf(τ_m)` added (otherwise views of a dead
  borrow need not be well formed: `SharedSubtypeVTP.wellFormed` uses it); layout annotations
  kept by `⌊·⌋_fn` (otherwise endings, which choose any compatible layout annotation, could not
  be mirrored).

**Why.** R5: `shared_core(FnPtr) = τ_fn,0` and the views of a pointer are its pins, two pins being
independent (PN): no type is below all of them, so `τ_(c,0) ≤& τ_c` could not be established at
the creation of a DMB/CMB (`Value.sharedCore_toBC` false, cex `Proofs/Tests/SharedCoreFnPtr.lean`)
nor re-derived for later views (`SharedSubtypeVTP.toSharedCore_le` false).

**Soundness.** `τ_(c,0)` is never BC-visible (`to_BC` of DMB/CMB uses `τ_p, τ_c`); outside pointer
types the bound is unchanged (`⌊τ_(c,0)⌋ = ⌊τ_m⌋`, `τ_m ≤& τ`); at pointer leaves only the layout
(compat) is kept — a DMB is dead (never dereferenced), and the retained content of a CMB keeps
its own pins (`wf_value` FnPtr clause on `v_c`), which is what justifies calls after give-back.
**Completeness.** The new conjunct/premises are implied by the old ones (`τ_m = τ_0`, `wf(τ_0)` is
already a conjunct); creation sites get them from `Value.sharedCore_core_toBC`, view premises
from `SharedSubtypeVTP.toSharedCore_core_le`.

**Proofs (all in pn/pC).**
- Proofs/Ghost/MixedCore.lean (new): `SharedSubtypeCore.{imp, of_ghost, transGhost, transRule,
  mono, toCompat, wf_fwd, toShape}`, `fnErase_substLifetimes`, list helpers, `fnErase_inv_*`,
  `fnErase_endLifetimes_mirror` (an ending of `a` is mirrored by an ending of any `m` with
  `⌊a⌋ = ⌊m⌋`).
- SharedCore.lean: `Value.sharedCore_wf`, `Value.sharedCore_core_toBC`,
  `SharedSubtypeVTP.toSharedCore_core_le`, `SharedSubtypeVT.toSharedCore_core` (proved);
  `NoFnPtr` now also excludes DMB/CMB (their premise is no longer `≤&`), `_of_noFnPtr` variants
  kept (true).
- Transports: ExpandTyping (`fnErase_expandFn`, `SharedSubtypeCore.expandRec`), Substitution
  (`SharedSubtypeCore.substT`), SharedSubtypeEndLifetimes (`SharedSubtypeCore.endLifetimesLS`),
  Finish (`coreEndWF`), Fresh (`SharedSubtypeCore.addLive`, **sorry, see below**), mono/trans in
  Proofs/WellFormed, WellFormedSubtype, SharedSubtypeTrans (`.transRule` alias only), ToCompat,
  StrongToWeak, LLBC/Proofs/Sim/Weak/Values.
- Consumers migrated: HardStep, PreserveGiveBack ×2, CyclicPair, TransformGiveBackShared,
  ReservedReturn, TransformReservedReturnShared; ConstructorPullback CMB case is now closed by
  contradiction (a cyclic borrow is dead, the base view's lifetime is live).

**Open.**
1. `PN-TODO(R5-fresh)` Fresh.lean `SharedSubtypeCore.addLive` (1 sorry, statement believed true):
   the witness `τ_m` may contain the fresh `α` inside its pointer types, where
   `SharedSubtypeMixed.addLiveF` does not apply. Missing: rename `α` in `τ_m` to a fresh `β`
   (`SharedSubtypeMixed.substLifetimes` with `Equiv.swap`, `fnErase_substLifetimes`, compat/wf
   renaming), plus a lemma that `⊢_ghost ≤ˢ` reads layout annotations of `τ` only up to
   compatibility (`α ∉ τ.lifetimes` does not cover them). Alternative (definition change):
   add `lifetimes(τ_m) ⊆ lifetimes(τ_0) ∪ lifetimes(τ)` to `≤&^fn`.
2. R5 ×2 NOT closed: `Value.sharedCore_toBC` (SharedCore.lean l. 280) and
   `SharedSubtypeVTP.toSharedCore_le` (l. 1271) are still sorried and still used by the
   *lower-bound* consumers, which need `sharedCore(v) ≤& τ` for every shared view `τ`, not just the
   DMB/CMB invariant: SharedCorePrefix (`PlaceEval.sharedCorePrefix` cyclic-loan case,
   `SharedSubtypeVT.sharedCore_sourceDepth`), SourceConstructorPullback
   (`source_constructor_pullback_mixed`: the shared core as a common lower bound of two views),
   SourceConstructorReflection (`hmax` decompositions). These are false at function-pointer
   leaves of `v` itself (independent pins), independent of RC-20. Fix directions: (a) sourceDepth
   — depth only reads the top spine; prove it by induction on the view with `_of_noFnPtr` at
   leaves; (b) Reflection — replace `hmax` by `SharedSubtypeVTP` inversion in the box/mutBorrow/
   resLoan cases and `_of_noFnPtr` elsewhere; (c) Pullback — needs a common lower bound taking
   its pointer leaves from `initial` (constructor refinements never act inside pointer types).
3. A's RC-19 (pins at ±Γ_b, 76eb571e) not yet in son/fn1 at my final merge: predicted merge of
   it into pC auto-merges all my files (only conflict: TLSB, not touched by me this round).
   RC-20 does not use `PinProt` beyond `τ = .fnPtr …` (shape), so it should be unaffected.

## STATE AT HAND-OFF (agent C, round 3)
- Branch pn/pC: a15098f4 (RC-20 reference/defs/core lemmas/fallout; message says RC-17),
  24479990 (endings mirror, R5-fresh tagged; message says RC-19), fa2aa15b (merge son/fn1 =
  124197e8), 88134535 (renumbering to RC-20), then this log commit.
  Final full build GREEN (reports/pC4-final.log): **11** `declaration uses sorry` = son/fn1's 10
  + `PN-TODO(R5-fresh)`.
- Rule change: RC-20 (above). Closed: the R5 invariant (DMB/CMB conjunct + view premises are now
  establishable; all creation/construction sites proved). Open: R5 ×2 lower-bound consumers,
  R5-fresh.
- No axiom; no BC rule or top-level theorem statement changed.
