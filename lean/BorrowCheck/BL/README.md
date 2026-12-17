# Borrow Logic

A semantic soundness proof of the Borrow Calculus (`BorrowCheck/BC/`) over the pointer language
(`BorrowCheck/PL/`), in Iris (iris-lean).

## The result

`BorrowCheck.BL.AdequacyI.bc_sound_closed` (`Typing/ResultI.lean`), on BC's own judgement:

```
∀ D, D.BorrowChecks →
  ∀ {f v S_e b}, PL.ProgramInit D f v S_e b →
    PL.Safe D (PL.Cfg.init b, S_e) ∧
    ∀ res S', PL.Steps D (PL.Cfg.init b, S_e) (⟨.fin (.res res), []⟩, S') →
      res = .return ∧ ∃ v' : UInt32, PL.EvalOp D S' (.move outPlace) (.lit (.int .u32 v'.toBitVec))
```

With `bc_sound_entry_closed` (any entry without lifetime or type parameters, literal inputs) and
`bc_program_closed` (PL's big-step form), and `program_eval` (the old proof's top-level statement, used by
`BorrowCheck/Sim.lean`). They come from `bc_sound` (`Typing/AdequacyBCI.lean`) and `bc_sound_entry`
(`Typing/AdequacyEntryI.lean`) at `bcGF`. No instance argument (the ghost functors are the bundle
`bcGF`, `Typing/AdequacyClosedI.lean`), no hypothesis, axioms `propext`, `Classical.choice`, `Quot.sound`.

Scope: BC derivations and PL executions, nothing about Rust source. Safety: every reachable configuration is
final or can step; abort and divergence are allowed. No condition on the declarations beyond BC's
well-formedness: `Forgettable-Adt` is proved on every well-formed context (`Spec/ForgBudgetReduce.lean`,
`forg_adt_of_budget`; the knot it unties: `Spec/KnotForg.lean`).

## The induction

`Typing/SoundI.lean` is the induction on BC's own derivations (`EvalOp`, `EvalRv`, `Reorg`, `EvalStmt`,
`EvalBlock`: `evalOp_sound` … `evalBlock_sound`); it calls one lemma per rule (`Typing/Rule*I.lean`) through the
place oracle of BC's derivations (`PlaceOracle.ofBC`, `Typing/SoundPlaceI.lean`, over `Typing/PlaceOracleI.lean`).
`Typing/TrimI.lean`: the names clause of `FunDecl.BorrowChecksNamed`, free from `FunDecl.BorrowChecks`.
The contracts by Löb induction and the result at any ghost functors: `Typing/AdequacyBCI.lean`.

A program through the result: `Typing/ExampleI.lean` (a crate of `BorrowCheck/Examples` through its own
`borrowChecks`).

## The model

The lodger's registry: `Logic/ModelLd*.lean` over `Logic/RegI*.lean`; its instances of the interface classes are
assembled in `registryM` (`Typing/AdequacyI.lean`) and allocated by `regLR_alloc` (`Logic/ModelLdAlloc.lean`).

## The account

`Typing/RuleAllI.lean`: for each record of `Typing/FieldsI.lean` (one field per BC rule) an *open* record
holding the complement of each proved part; `scripts/check-bl-open.sh` prints fields / proved / open
(`TOTAL 185 182 3`). `bc_sound_open` (`Typing/AdequacyOpenI.lean`) is the implication from the open fields: the
account, not the result.

## Layers

Every file under `BorrowCheck/BL` is in exactly one layer; a file imports its own layer and the layers above it,
the model (L3) only from the model and adequacy (L7). `scripts/check-bl-layers.sh` checks every import
(patterns in `scripts/check-bl-layers.py`); `scripts/check-bl-abstraction.sh` checks that L4 and L6 name nothing
of the model.

| layer | files | gives |
|---|---|---|
| L0 specification | `Spec/` | shares, the order, settlement, BC's types translated; one meaning per BC type judgement. No Iris. |
| L1 time, memory | `Algebra/Graded.lean`, `Logic/World.lean`, `Logic/WorldI.lean`, `Logic/Timed.lean`, `Sem/World.lean`, `Sem/Mem*.lean`, `Sem/Crossed.lean`, `Typing/HeapPL*.lean`, `EntryPL.lean`, `CrossedPL.lean`, `ConLayPL.lean`, `Inst.lean`, `Inv*.lean`, `FnLeafI.lean` | worlds, propositions indexed by time, the memory interface and its PL instance |
| L2 registry | `Logic/Islands*.lean` except `Logic/IslandsModel.lean` | the interface of islands: ends, codes, keys, claims, views, rules |
| L3 model | `Logic/Model*.lean`, `Logic/RegI*.lean`, `Logic/IslandsModel.lean` | the lodger's registry and its Iris realisation |
| L4 types | `Sem/*I.lean`, `Sem/*Loc*.lean`, `Sem/IslandsReal.lean` | `rawI`, `ownI`, the typed rules, shared references, the reader |
| L5 clock | `Typing/Clock*I.lean`, `View*.lean`, `Sim.lean`, `BCLevel.lean`, `CallStep*.lean`, `SoundType*.lean` | BC's lifetime context read as a time |
| L6 rules | `Typing/FieldsI*.lean`, `Rule*I.lean`, `CopyZI.lean`, `PlaceOracleI.lean`, `SoundPlaceI.lean`, `TrimI.lean`, `SoundI.lean` | one lemma per BC rule, the induction on BC's derivations |
| L7 adequacy | `Typing/Adequacy*I.lean`, `Typing/ResultI.lean`, `Sem/RealI.lean` | the model plugged in; the final theorems |
| L8 instances | `Typing/ExampleI.lean` | a program through the result |

The statements of L4 and L6 are over `tProp`, graded by the ends of L2; L5 names the world on purpose.

## Checks

```
bash scripts/check-bl-layers.sh        # every import against the table
bash scripts/check-bl-abstraction.sh   # L4 / L6 name nothing of the model
bash scripts/check-bl-sorry.sh         # no constant under BL depends on sorryAx or a declared axiom
bash scripts/check-bl-open.sh          # the account
bash scripts/check-bl-seal.sh          # the reader's definitions are unfolded only inside the reader
bash scripts/check-bl-result.sh        # statements and axioms of the results
lake build BL
```
