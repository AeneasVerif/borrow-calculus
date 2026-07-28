# Plan: close the LLBCα-to-BC reorganization simulation

## 1. Fixed goal and constraints

The sole proof-level `sorry` is the `endLifetimes` branch of:

```lean
directReorg_sim
```

at `lean/BorrowCheck/LLBCA/Proofs/Reorganization.lean:3730`.

BC semantics and the target theorem remain unchanged.

For:

```text
hinv   : Env.SimInvariant Γ [] Ω
hgroup : BC.IsEndableLftGroup Γ Alpha
hall   : BC.AllEndable Γ Alpha Ω.toBC
hend   : BC.Env.EndLifetimes Alpha Ω.toBC Ω_r'
Γ_d    = Γ.killSet Alpha
```

construct:

```text
exists Ω_final,
  LLBCA.Reorg Γ Ω Γ_d Ω_final
  and Env.SimInvariant Γ_d [] Ω_final
  and Ω_final.toBC = Ω_r'.
```

Implementation starts from the reviewed informal audit:

```text
informal-proof/reorganization-ending.md
```

and its verified MWEs.

No normalized shadow environment will be maintained during the operational
loop.

## 2. Two semantic passes

The LLBCα rule remains:

```text
Ω --ReorgEnd Γ_d Alpha--> Ω_end
  --Env.EndLifetimes Alpha--> Ω_final.
```

The first pass changes LLBCα operational values and removes scheduled
value-level lifetime fields.

The second pass changes embedded BC types:

- binder types;
- mutable promise/fixed/future fields;
- VML fixed/future fields;
- shared-borrow stored types.

At every operational step maintain the fixed BC target:

```lean
BC.Env.EndLifetimes Alpha Ω_step.toBC Ω_r'
```

for the same `Ω_r'`.

This is the relational form of the invariant described as:

```text
end Alpha (Ω_step.toBC) is constant.
```

## 3. LLBCα rule changes

### 3.1 `ReorgEnd-SharedBorrow-Keep`

Keep the user's generalized replacement lifetime.

Reference rule:

```text
EnvRead Ω π_l (SL ℓ α_l v_l)
EnvRead Ω π_b (SB ℓ P α_b τ)
LftDead Γ α_b
LftLive Γ α'
LftLe Γ α' α_l
ToBC (SB ℓ P α' τ) τ_b
BC.Compat τ_b τ_bot
EnvWrite Ω π_b
  (bot (some (SB ℓ P α' τ)) τ_bot) Ω'
-------------------------------------------------
DirectReorgEnd Γ Alpha Ω Ω'
```

Corrections to the current Typst edit:

- write at `π_b`, not the unbound `π`;
- the `ToBC` source uses the retained lifetime `α'`, not `α_l`.

The rule does **not** require a `PlaceEval` premise.

The simulation chooses an `α'` that is valid for the complete stored
projection path and proves the `PlaceEval` fact while preserving the
invariant.

If no retained view is needed, use `ReorgEnd-SharedBorrow` and write
`bot none`.

### 3.2 `ReorgEnd-MutBorrow-KeepLoan`

Replace only the two exact typing premises:

```text
HasType Γ v τ_p
HasType (Γ.kill α) v' τ_f
```

with:

```text
EndingHasType Γ Alpha v τ_p
EndingHasType (Γ.kill α) Alpha v' τ_f.
```

Keep the existing `Subtype` and `SharedSubtypeVT` premises explicit. The
operational writes are unchanged.

### 3.3 `ReorgEnd-MutBorrow-KillLoan`

Use the same explicit `EndingHasType` replacements as KeepLoan and retain the
existing `Subtype` and `SharedSubtypeVT` premises.

Replace only:

```text
End Alpha τ_f τ'_f
ToBC v' τ'_f
```

with an intermediate type:

```text
ToBC v' τ''_f
End Alpha τ''_f τ'_f
End Alpha τ_f   τ'_f.
```

Both the actual returned value and the old future contract end at the same
target type.

### 3.4 `ReorgEnd-VirtualMutLoan`

Keep:

```text
Subtype Γ Ω.loanSet v v'
```

and replace:

```text
End Alpha τ_f τ'_f
ToBC v' τ'_f
```

with explicit common-endpoint premises:

```text
ToBC v' τ''_f
End Alpha τ''_f τ'_f
End Alpha τ_f   τ'_f
```

### 3.5 `MutBorrow-KeepBorrow`

The operational rule remains unchanged.

Its invariant proof uses ending-aware typing and forgettability for the
mutable borrow retained inside the virtual bottom.

## 4. New ending-aware predicates

### 4.1 Ending-aware typing

```lean
def EndingHasType
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (v : Value) (τ : BC.Value) : Prop :=
  ∃ τ_v τ'_v τ',
    ToBC v τ_v ∧
    BC.Value.EndLifetimes Alpha τ_v τ'_v ∧
    BC.Value.EndLifetimes Alpha τ τ' ∧
    BC.Subtype Γ τ'_v τ'
```

KillLoan and VML state the exact common future endpoint separately in their
rule premises; it is not hidden inside this predicate.

### 4.2 Ending-aware forgettability

```lean
def EndingForgettable
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (track : Option Lifetime) (v : Value) : Prop :=
  ∃ v',
    Value.EndLifetimes Alpha v v' ∧
    Forgettable Γ track v'
```

Use it for:

- `MutBorrow-KeepBorrow` virtual-bottom payloads;
- anonymous droppability;
- ending-aware `WellTyped.bot`.

### 4.3 Value subtyping in operational rules

Do not add an `EndingSubtype` wrapper to the operational semantics. Keep each
existing `Subtype Γ Ω.loanSet v v'` premise directly in its rule. Introduce a
proof-local transport lemma only if a concrete preservation obligation needs
it.

### 4.4 Ending-aware shared subtype

Define:

```lean
def EndingSharedSubtypeVT
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (v : Value) (τ : BC.Value) : Prop :=
  ∃ Ω' v' τ',
    Env.EndLifetimes Alpha Ω Ω' ∧
    Value.EndLifetimes Alpha v v' ∧
    BC.Value.EndLifetimes Alpha τ τ' ∧
    SharedSubtypeVT Γ Ω' v' τ'
```

Endpoint alignment with the final environment is supplied by the LLBCα/env
confluence and transport lemmas in Section 7.

Required interface:

```lean
SharedSubtypeVT.toEnding :
  SharedSubtypeVT Γ Ω v τ →
  EndingSharedSubtypeVT Γ Alpha Ω v τ

EndingSharedSubtypeVT.mono :
  BC.Ctx.Le Γ Δ →
  EndingSharedSubtypeVT Γ Alpha Ω v τ →
  EndingSharedSubtypeVT Δ Alpha Ω v τ

EndingSharedSubtypeVT.endLifetimes :
  Env.EndLifetimes Alpha Ω Ω' →
  Value.EndLifetimes Alpha v v' →
  BC.Value.EndLifetimes Alpha τ τ' →
  EndingSharedSubtypeVT Γ Alpha Ω v τ →
  SharedSubtypeVT Γ Ω' v' τ'
```

The last theorem uses endpoint confluence/transport lemmas from Section 7.

### 4.5 Coordinated mutable-loan/borrow relationship

```lean
structure EndingRelatedMutb ... : Prop
```

is represented in Lean as one existential proposition containing common
targets:

```text
τ'_p τ'_s τ'_f τ'_c

End Alpha τ_p τ'_p
End Alpha τ_s τ'_s
End Alpha τ_f τ'_f
End Alpha τ_c τ'_c

Subtype Γ τ'_p τ'_s
Subtype Γ τ'_s τ'_f
SharedSubtype Γ τ'_s τ'_f
Compat τ'_c τ'_p
LftLe Γ β α_s
LftLe Γ α_s α.
```

The shared `τ'_s` and `τ'_f` prevent incompatible independent choices.

### 4.6 No coordinated rule packages

Do not introduce `EndingMutRetarget` or `EndingVmlRetarget`. Keep the
individual typing, subtype, shared-view, exact-conversion, and ending premises
visible in each rule. This avoids duplicating premises and makes the common
future endpoint explicit where it is operationally required.

Do not require `v'.noLifetimeFor Alpha` in an individual operational rule.
Inner scheduled components may remain in `v'`; the chosen loop ends them
later. Derive `noLifetimeFor` only for the terminal environment after
`pendingCount Alpha = 0`.

## 5. Existing Lean infrastructure to modify or reuse

Do not recreate these declarations:

| Existing declaration | Planned action |
|---|---|
| `Env.EndingWellFormed` (`Reorganization.lean:2679`) | Replace exact fields with ending-aware variants; restore the `BC.Compat` conjunct in `sbToSl` |
| `Env.EndingInvariant` (`:2907`) | Change VML/typing/droppability field types; retain acyclicity |
| `Env.EndingLoopInvariant` (`:3074`) | Retain `ending/target/promise` shape; replace the promise certificate |
| `Env.SimInvariant.toEndingLoopInvariant` (`:3085`) | Rewrite proof for the new fields |
| `Env.ReadyEnd` (`:3110`) | Add shared Keep selection data as needed; make mutable witness retain `v.noLifetimeFor Alpha`/leaf data |
| `step_shrLoan_core` (`:3184`) | Reuse target/measure construction; add invariant preservation |
| `step_shrBorrow_core` (`:3210`) | Reuse real-bottom target/measure construction |
| `step_virtualMutLoanRetargetFixed_core` (`:3231`) | Reuse target/measure construction; adapt invariant |
| `step_mutBorrowKeepBorrow_core` (`:3267`) | Reuse target/measure construction; adapt ending-aware promise/forgettable proof |
| `ready_of_mutBorrowSet` (`:3362`) | Preserve its leaf and inner-clean evidence instead of discarding it |
| `exists_ready` (`:3419`) | Rewrite selection order; it currently selects an arbitrary mutable borrow first |
| `Env.endLifetimes_lift` (`:3592`) | Reuse exact `toBC` construction; strengthen terminal invariant theorem |
| `Env.EndingLoopInvariant.liftTarget` (`:3663`) | Replace/supersede by `finish` |
| `BC.Value.EndLifetimes.refl_of_noLifetime` (`:53`) | Reuse |
| `BC.Value.EndLifetimes.noLifetimeFor_right` (`:79`) | Reuse |
| `BC.Value.EndLifetimes.toShape` / `toCompat` (`:130`, `:175`) | Derive BC ending-result compatibility/equivalence corollaries |
| `BC.Value.EndLifetimes.mutBorrow_dead_congr` / `shrBorrow_dead_congr` (`:197`, `:216`) | Reuse for target-aligned bottom annotations |
| `BC.Value.EndLifetimes.*_inv` (`:235-287`) | Reuse for endpoint inversion |
| `BC.Value.EndLifetimes.write_left` / `BC.Env.EndLifetimes.write_left` (`:382`, `:532`) | Reuse |
| `Value.EndLifetimes.read` (`:1695`) | Reuse skeleton/read transport |
| `Value.EndLifetimes.loanSet_eq` (`:1747`) | Reuse loan-set transport |
| `Env.AllLiveOrPending.endLifetimes` (`:3297`) | Reuse terminal all-liveness restoration |

The four existing `_core` step lemmas already prove:

```text
DirectReorgEnd + preserved BC target + strict pending decrease.
```

For those cases, remaining work is ending-invariant preservation, not step
reconstruction.

## 6. Relaxed ending invariant

### 6.1 `EndingWellTyped`

Replace exact ending-phase `WellTyped` only where it contains non-inductive
typing/forgettability premises.

Define an ending-aware judgement mirroring `WellTyped`:

- mutable-borrow current typing uses `EndingHasType`;
- virtual-bottom payload forgettability uses
  `EndingForgettable`;
- structural constructors remain structural;
- compatibility uses an ending-aware compatibility lemma; ending preserves
  shape, but borrow-to-bottom changes mean ordinary compatibility must be
  transported with `Compat.trans`.

Required terminal theorem:

```lean
EndingWellTyped.endLifetimes :
  Value.EndLifetimes Alpha v v' →
  EndingWellTyped Γ Alpha v →
  WellTyped Γ v'
```

### 6.2 `EndingWellFormed`

Fields:

```text
lftWf
bindingsWt        : EndingWellTyped
mlToMb / mbToMl   : EndingRelatedMutb
borrowPromise     : ending-aware promise certificate
allLive           : AllLiveOrPending
mlUnique / mbUnique / slUnique
sbToSl            : current path/link invariant
```

Retain both:

```text
EndingSharedSubtypeVT ...
BC.Compat ...
```

in `sbToSl`, so ordinary compatibility can be restored at termination.

### 6.3 VML invariants

Replace:

```text
Env.VmlLinked
Env.VmlTyped
```

during the ending loop with:

```text
Env.EndingVmlLinked
Env.EndingVmlTyped
```

using common ended `τ'_s`/`τ'_f` witnesses and `EndingHasType`.

### 6.4 Anonymous droppability

Replace:

```text
Env.AnonDroppable
```

with:

```text
Env.EndingAnonDroppable
```

using `EndingForgettable`.

### 6.5 Loop invariant

```lean
structure Env.EndingLoopInvariant ... where
  ending :
    Env.EndingInvariant Γ_d Alpha Ω_step
  target :
    BC.Env.EndLifetimes Alpha Ω_step.toBC Ω_r'
  promise :
    scheduled mutable borrows carry coordinated
    EndingHasType + EndingForgettable certificates
```

`Env.EndingInvariant` contains:

```text
EndingWellFormed
EndingVmlLinked
EndingVmlTyped
EndingAnonDroppable
BorrowAcyclic
```

The structure is indexed by the original `Γ`; its `ending` field is over
`Γ.killSet Alpha`, matching the existing convention at
`Reorganization.lean:3074`.

No normalized shadow environment is a field.

## 7. BC and LLBCα ending transport/confluence

Reuse the existing BC lemmas listed in Section 5. Derive:

```lean
BC.Value.EndLifetimes.compat_right :
  End Alpha τ σ₀ →
  End Alpha τ σ₁ →
  BC.Compat σ₀ σ₁

BC.Value.EndLifetimes.equiv_right :
  End Alpha τ σ₀ →
  End Alpha τ σ₁ →
  BC.EquivType Γ_d σ₀ σ₁
```

Then transport:

```lean
BC.Subtype.end_transport
BC.SharedSubtype.end_transport
BC.Forgettable.end_transport
```

and their LLBCα wrappers.

`BC.Value.EndLifetimes.compat_right` and `equiv_right` are short corollaries
of existing `toCompat`/`toShape`, not new structural inductions.

Also prove LLBCα endpoint alignment:

```lean
Value.EndLifetimes.compat_right
Value.EndLifetimes.equiv_right

Value.EndLifetimes.wellTyped_transport
Value.EndLifetimes.forgettable_transport
Value.EndLifetimes.hasType_transport
Value.EndLifetimes.subtype_transport

Env.EndLifetimes.congr_right
Env.EndLifetimes.sharedSubtypeVT_transport
Env.EndLifetimes.relatedMutb_transport
Env.EndLifetimes.sbToSl_transport
Env.EndLifetimes.vmlLinked_transport
Env.EndLifetimes.vmlTyped_transport
Env.EndLifetimes.anonDroppable_transport
```

Reuse `Value.EndLifetimes.read` and `loanSet_eq`. Prove only the genuinely
missing environment/`PlaceEval`/borrow-dependency congruence lemmas.

Purpose:

- align independent ending witnesses with the endpoint selected by
  `Ω_r'`/the terminal `Env.EndLifetimes` derivation;
- justify using existential ending-aware predicates without a global shadow.

Also prove introduction lemmas used by the initial invariant:

```lean
HasType.toEndingHasType
Forgettable.toEndingForgettable
SharedSubtypeVT.toEndingSharedSubtypeVT
relatedMutb.toEndingRelatedMutb
WellTyped.toEndingWellTyped
```

These require coordinated ending of subtype/compatibility derivations; they
are not definitional simplifications.

If full `EquivType` is too strong, replace it with the exact directed
subtyping lemmas needed by the terminal construction.

## 8. Initial invariant theorem

Prove:

```lean
Env.SimInvariant.toEndingLoopInvariant :
  Env.SimInvariant Γ [] Ω →
  BC.IsEndableLftGroup Γ Alpha →
  BC.AllEndable Γ Alpha Ω.toBC →
  BC.Env.EndLifetimes Alpha Ω.toBC Ω_r' →
  Env.EndingLoopInvariant Γ Alpha Ω Ω_r'
```

Subproofs:

- ordinary typing → ending-aware typing;
- ordinary `relatedMutb` → `EndingRelatedMutb`;
- ordinary shared subtype → ending-aware shared subtype;
- `BC.AllEndable` supplies scheduled mutable promise and ending-aware
  forgettability;
- named, anonymous, VML-hidden, and virtual-bottom reads;
- retain `BC.Compat` in ending `sbToSl`.

## 9. Ready-step selection

Maintain:

```text
Env.pendingCount Alpha Ω_step
```

and:

```text
pendingCount = 0 ↔ noLifetimeFor.
```

Selection order:

1. scheduled shared borrow, selected outermost with respect to
   `ShrBorrowTraversalDep`;
2. scheduled shared loan after no scheduled shared borrow remains;
3. acyclic mutable-borrow leaf, carrying
   `v.noLifetimeFor Alpha`;
4. remaining VML.

For shared borrow:

- prove either real-bottom ending is invariant-safe;
- or choose a live `α'` satisfying the generalized keep rule and prove the
  complete `PlaceEval` witness in the simulation proof.

The `PlaceEval` fact is not a rule premise.

Required named lemmas:

```lean
ShrBorrowTraversalDep
ShrBorrowTraversalDep.acyclic
Env.exists_outermost_scheduled_shrBorrow

PlaceEval.split_projection_prefix

EndingSharedSubtypeVT.classify_shrBorrow_leaf

Env.EndingLoopInvariant.keepShrBorrow_or_dropSafe
```

The last theorem states: for the selected outermost scheduled shared borrow,
either writing `bot none` preserves every surviving shared-link obligation,
or there exists a live `α'` for which the generalized keep rule can be
applied and its post-write `sbToSl` witness reconstructed.

The genuine-leaf case extracts `α'` from a normalized shared-borrow target;
right-bot/dead-wrapper cases are rebuilt by the corresponding wrapper
constructor and use real-bottom ending.

## 10. Step construction and preservation

For every selected step prove:

```lean
exists Ω_next,
  DirectReorgEnd Γ_d Alpha Ω_step Ω_next
  and Env.EndingLoopInvariant Γ Alpha Ω_next Ω_r'
  and Ω_next.pendingCount Alpha < Ω_step.pendingCount Alpha.
```

Cases:

- SharedBorrow;
- SharedBorrow-Keep;
- SharedLoan;
- MutBorrow-KeepBorrow;
- MutBorrow-KeepLoan;
- MutBorrow-KillLoan;
- VirtualMutLoan-RetargetFixed;
- VirtualMutLoan.

Preserve separately:

```text
target EndLifetimes
EndingWellTyped
EndingRelatedMutb
EndingSharedSubtypeVT
EndingVmlLinked / EndingVmlTyped
EndingAnonDroppable
uniqueness
matching/path facts
scheduled promise/forgettable certificate
BorrowAcyclic
pending-count decrease.
```

For `SharedBorrow-Keep`, additionally preserve the retained borrow's complete
ordinary `sbToSl` witness across every later shared/mutable/VML step. This is
the key reason for the outermost traversal selection and keep-witness
extraction theorem.

Each bottom annotation `τ_bot` is extracted from the fixed target
`BC.Env.EndLifetimes Alpha Ω_step.toBC Ω_r'`; it is not chosen freely.
Reuse:

```lean
BC.Env.EndLifetimes.write_left_llbca
BC.Env.EndLifetimes.write_endedShrBorrow
BC.Env.EndLifetimes.write_keepMutBorrow
```

and analogous new lemmas for the target-aware mutable/VML rules.

## 11. Operational iteration

Well-founded recursion on:

```text
Ω_step.pendingCount Alpha.
```

Result:

```lean
exists Ω_end,
  ReorgEnd Γ_d Alpha Ω Ω_end ∧
  Env.EndingLoopInvariant Γ Alpha Ω_end Ω_r' ∧
  Ω_end.noLifetimeFor Alpha
```

## 12. Terminal embedded-type cleanup

Prove:

```lean
Env.EndingLoopInvariant.finish :
  Env.EndingLoopInvariant Γ Alpha Ω_end Ω_r' →
  Ω_end.noLifetimeFor Alpha →
  ∃ Ω_final,
    Env.EndLifetimes Alpha Ω_end Ω_final ∧
    Env.SimInvariant (Γ.killSet Alpha) [] Ω_final ∧
    Ω_final.toBC = Ω_r'
```

Construction:

1. use `Env.endLifetimes_lift`/the fixed target to obtain an exact
   `Ω_final`;
2. align ending-aware existential witnesses to this exact endpoint using the
   confluence/transport lemmas;
3. convert:
   - `EndingWellTyped` → `WellTyped`;
   - `EndingRelatedMutb` → `relatedMutb`;
   - `EndingSharedSubtypeVT` → `SharedSubtypeVT`;
   - ending VML invariants → ordinary VML invariants;
   - ending droppability → ordinary droppability;
   - `AllLiveOrPending + noLifetimeFor + End` → `AllLive`;
   - recover the missing `relatedMutb` liveness conjunct
     `LftLive Γ_d β` from terminal `AllLive`;
4. preserve uniqueness, paths, loan sets, and borrow acyclicity under the
   skeleton-preserving terminal pass.

## 13. Final theorem

In `directReorg_sim`:

```text
subst Γ'
build initial EndingLoopInvariant
run the pending-count loop
finish the terminal type cleanup
construct DirectReorg.endLifetimes
return Reorg.single + final SimInvariant + exact toBC equality.
```

`reorganization_sim_aux` and `reorganization_sim` should remain unchanged.

## 14. Reference and Lean update order

After explicit semantic approval:

1. update `doc/Proofs/llbca.typ`:
   - generalized `SharedBorrow-Keep`;
   - `τ''_f` in KillLoan/VML;
   - ending-aware rule premises;
2. run `make main`;
3. independently review the rendered reference and rerender after fixes;
4. update Lean semantic rules and DocGen registrations;
5. run `make lean-doc`, check every `DirectReorgEnd` constructor has the
   correct `docRule` registration, and retain generated PDFs;
6. update `doc/Proofs/llbca-bc.typ` proof strategy, explicitly replacing the
   paragraph beginning "The exact witnesses required by the kill-loan and
   VML rules come from an exact-retarget lemma";
7. run `make main` and independently review the rendered documents again;
8. implement proof predicates and lemmas using Lean LSP;
9. independently review each completed phase;
10. verify no `sorry`, no unexpected axioms, and final builds.

## 15. Verification artifacts

Current MWEs under `informal-proof/`:

- `mwe-reorg-end-type-pass.lean`;
- `mwe-inner-ending-breaks-promise.lean`;
- `mwe-shared-borrow-keep.lean`;
- `mwe-shared-keep-capability.lean`.

They diagnose old rule/invariant failures; they do not refute the fixed BC
simulation theorem.
