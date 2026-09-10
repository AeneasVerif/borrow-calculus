/-
  BorrowCheck.LLBCA.Proofs.Sim.Acyclic — transports of the counted
  borrow-dependency invariant `Env.BorrowDepAcyclic` used by statement
  evaluation.

  `Env.BorrowDepAcyclic.of_direct_origin` (`Sim/BorrowDep.lean`) asks for a map
  sending every *direct* edge of the post-state to a dependency of the pre-state
  **at the same count**. Since the count of an edge is read off its *inner* path
  `P` only — the environment path `π` of the source read plays no part in it —
  the cheapest sufficient condition is that every value readable in the
  post-state is readable, at some path, in the pre-state. That is
  `Env.BorrowDepAcyclic.of_envRead_origin`, from which the structural transports
  below follow immediately.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Operand.BorrowDepOp
public import BorrowCheck.LLBCA.Proofs.Sim.Assign.AssignReloc
public import BorrowCheck.LLBCA.EvalRvalue
public import BorrowCheck.LLBCA.Reorganization

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### The read-origin transport -/

/-- If every value readable in `Ω'` is readable somewhere in `Ω`, then `Ω'`
    inherits the counted invariant from `Ω`.

    Both `DirectBorrowDep` constructors locate the source borrow with an
    `EnvRead` and then read *inside* its pointee along `P`; only `P` is counted.
    Re-anchoring the outer read therefore rebuilds the very same edge at the very
    same count. -/
theorem Env.BorrowDepAcyclic.of_envRead_origin {Ω Ω' : Env}
    (hacyc : Ω.BorrowDepAcyclic)
    (hmap : ∀ {π : Path} {w : Value}, EnvRead Ω' π w → ∃ π₀, EnvRead Ω π₀ w) :
    Ω'.BorrowDepAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' n hdep
  cases hdep with
  | @borrow π P v_b v v' v'_c houter hborrow hinner htarget hn =>
      subst hn
      obtain ⟨π₀, houter₀⟩ := hmap houter
      exact BorrowDep.borrow houter₀ hborrow hinner htarget
  | @loan π P v_b v v_l houter hborrow hinner hloan hn =>
      subst hn
      obtain ⟨π₀, houter₀⟩ := hmap houter
      exact BorrowDep.loan houter₀ hborrow hinner hloan

/-! ### `Env.consAnon` versus `Env.pushAnon`

The two differ only in the *type annotation* of the pushed binder, which no
read looks at. -/

/-- Turning the held anonymous binding into a typed one preserves the
    invariant. -/
theorem Env.BorrowDepAcyclic.pushAnon_of_consAnon {Ω : Env} {τ : BC.Value}
    {v : Value} (hacyc : (Env.consAnon v Ω).BorrowDepAcyclic) :
    (Ω.pushAnon τ v).BorrowDepAcyclic :=
  hacyc.of_envRead_origin (fun hread => ⟨_, hread.pushAnon_to_consAnon⟩)

/-- The converse direction. -/
theorem Env.BorrowDepAcyclic.consAnon_of_pushAnon {Ω : Env} {τ : BC.Value}
    {v : Value} (hacyc : (Ω.pushAnon τ v).BorrowDepAcyclic) :
    (Env.consAnon v Ω).BorrowDepAcyclic :=
  hacyc.of_envRead_origin
    (fun hread => ⟨_, EnvRead.consAnon_to_pushAnon (τ := τ) hread⟩)

/-- Pushing the *content* of a box instead of the box itself preserves the
    invariant: a read reaching `v` is the same read reaching `.box v` with one
    extra `deref` in front of the environment path, and the environment path is
    not counted. This is what `Eval-Free` needs — it keeps `v`, not `□ v`. -/
theorem Env.BorrowDepAcyclic.consAnon_unbox {Ω : Env} {v : Value}
    (hacyc : (Env.consAnon (.box v) Ω).BorrowDepAcyclic) :
    (Env.consAnon v Ω).BorrowDepAcyclic := by
  apply hacyc.of_envRead_origin
  intro π w hread
  obtain ⟨i, Q⟩ := π
  cases i with
  | zero =>
      refine ⟨⟨0, PathElem.deref :: Q⟩, ?_⟩
      rw [consAnon_envRead_zero] at hread ⊢
      exact Read.derefBox rfl rfl hread
  | succ i =>
      refine ⟨⟨i + 1, Q⟩, ?_⟩
      rw [consAnon_envRead_succ] at hread ⊢
      exact hread

/-! ### `Eval-Free`: the box disappears and its content is kept

`Eval-Free` is `Op-Move` on the boxed place followed by an unboxing: the place
is overwritten with `⊥(none, τ_b)` and the *content* `v` of the box — not the
box — is pushed as an anonymous binding. -/

/-- **`Eval-Free` preserves the counted invariant.** -/
theorem Env.BorrowDepAcyclic.free_relocate {Γ : LftCtx} {Ω Ω₁ : Env}
    {p : BC.Place} {v : Value} {i : Nat} {Pi : PathElems}
    {τ τ_b : BC.Value}
    (hacyc : Ω.BorrowDepAcyclic)
    (hpl : Place Γ Ω p .mut (.box v) ⟨i, Pi⟩)
    (hnc : PathElem.cycle ∉ Pi)
    (hwrite : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_b) Ω₁) :
    (Ω₁.pushAnon τ v).BorrowDepAcyclic :=
  Env.BorrowDepAcyclic.pushAnon_of_consAnon
    (Env.BorrowDepAcyclic.consAnon_unbox
      (Env.BorrowDepAcyclic.move_relocate hacyc hpl hnc hwrite))

/-! ### The two remaining preservation obligations

Both are stated here, and both are **open**. They are the `sorry`s the
*completed* cases of the statement-evaluation simulation rest on — `Eval-Assign`
on the first, the three block rules on the second. `statement_sim` itself
carries one further `sorry` of its own (`Eval-Call-*`); see
the module header of `Sim/Statement.lean`. -/

/-- **`Eval-Assign` preserves the counted invariant.**

    Unlike `Op-Move`, an assignment does not merely remove a subtree: it
    *replaces* the destination subtree by `v_rv` and relocates the overwritten
    value `v_dest` to a fresh anonymous binding. Every direct edge of the result
    therefore has one of three origins —

    * an edge entirely outside the destination, which relocates unchanged;
    * an edge whose source borrow is (or lies inside) `v_dest`, which was an edge
      of `Ω₁` before the move and keeps its inner path;
    * an edge whose source borrow lies *above* the destination and whose inner
      path now runs into `v_rv`. This is the only genuinely new one: in `Ω₁` that
      borrow's pointee held the old subtree, so the edge did not exist there and
      must be rebuilt from the fact that `v_rv` was produced by `EvalRv` from
      `Ω` — that is, by a *rank* argument on mutable borrows, as the
      pre-`4c4a1d5` `Sim/Assign/Acyclic.lean` did for the uncounted invariant
      (`Env.BorrowAcyclic.move_restore`).

    **Two obligations, not one.** The enumeration above is relative to `Ω₁`, so
    the proof has to reach `Ω₁` first:

    1. *`EvalRv` preserves the counted invariant*: from `Ω.BorrowDepAcyclic`,
       `Env.BorrowDepAcyclic (Env.consAnonList [v_rv] Ω₁)`. This is exactly the
       missing strengthening of `RvSim` (`Sim/Contracts.lean`) — its operand
       counterpart `OpSim` already carries the invariant, and `rvalue_sim`
       would have to re-establish it in every rvalue rule, `Rv-MutBorrow` and
       `Rv-SharedBorrow-*` included, which *create* borrows.
    2. the rank argument on mutable borrows carrying that across the write and
       the relocation, as the pre-`4c4a1d5` `Sim/Assign/Acyclic.lean` did for
       the uncounted invariant (`Env.BorrowAcyclic.move_restore`).

    Unlike `Env.BorrowDepAcyclic.move_relocate`, which only ever *deletes*
    edges and therefore needs no well-formedness at all, this one *creates*
    them, so the well-formedness hypotheses are not optional: the rank argument
    runs on UNICITY of mutable borrows, which only `Env.WellFormed` supplies.
    Dropping `hinv`/`hinv₁` would leave an environment free to hold two mutable
    borrows of one identifier `ℓ` together with a loan of `ℓ`, vacuously acyclic
    before the write and self-dependent at distance zero after it. `hnb` and
    `hnc` are the two path side conditions every relocation lemma in
    `Sim/MoveReloc.lean` asks for. All of `hD`, `hinv`, `hacyc`, `hrv`,
    `hinv₁`, `hpl`, `hnb`, `hnc`, `hwrite` are in scope at the single call site,
    in `assign_sim`.

    Both obligations are units of work of their own; until then this is
    assumed. -/
theorem Env.BorrowDepAcyclic.assign_restore {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {p : BC.Place} {rv : BC.Rvalue}
    {v_rv v_dest : Value} {π_dest : Path} {τ_dest : BC.Value}
    (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hrv : EvalRv D Δ Γ Ω rv v_rv Ω₁)
    (hinv₁ : Env.SimInvariant D Δ Γ [v_rv] Ω₁)
    (hpl : Place Γ Ω₁ p .mut v_dest π_dest)
    (hnb : PathElem.bot ∉ π_dest.projs)
    (hnc : PathElem.cycle ∉ π_dest.projs)
    (hwrite : EnvWrite Ω₁ π_dest v_rv Ω₂) :
    (Ω₂.pushAnon τ_dest v_dest).BorrowDepAcyclic := by
  -- TODO(assign-restore-acyclic): the rank argument for the edges an assignment
  -- *creates*; see the docstring above for the three edge origins.
  sorry

/-- **Reorganization preserves the counted invariant.**

    Every block step begins with a reorganization (`Eval-Block-Empty`,
    `Eval-Block-Seq-Continue`, `Eval-Block-Seq-Exit`), so the counted invariant
    has to survive `Reorg`. The rules split into three groups:

    * `Reorg-Equiv`, `Reorg-FreshLifetime`, `Reorg-AddConstraint` leave `Ω`
      untouched — immediate;
    * `Reorg-CollapseLifetimes` and `Reorg-SubstLifetimes` rewrite lifetimes
      only, and `Value.substLifetimes` commutes with `Read`, so every edge maps
      across at the same count — mechanical, but needs the commutation lemmas;
    * `Reorg-Subtype` and `Reorg-EndLifetimes` are the real content.
      `EnvSubtype` may *introduce* borrows (subtyping unfolds `⊥` and splits
      loans), and `ReorgEnd-MutableBorrow-Kill` /
      `ReorgEnd-MutableBorrow-Cyclic` move a whole retained value into the slot
      of its loan — precisely the step that could create a zero-distance cycle
      if the borrow graph allowed it. The deleted
      `Sim/Reorg/EndLifetimes/TransformGiveBackAcyclic.lean` proved the
      corresponding statement for the *uncounted* invariant; it has to be redone
      for the counted one.

    As there — and for the same reason as
    `Env.BorrowDepAcyclic.assign_restore` — the simulation invariant is a
    hypothesis: the give-back steps create edges, and UNICITY of loans and
    borrows is what bounds them. It is taken at *both* ends of the chain,
    because `Reorg` is a `Relation.ReflTransGen` and no LLBC^α-driven
    "`DirectReorg` preserves `Env.SimInvariant`" lemma exists — every
    invariant transport in `Sim/Reorg/Step.lean` is driven by a *BC* step. A
    proof will therefore either have to establish that missing per-step
    transport, or be restructured to run alongside `reorganization_steps_sim`,
    which does have the invariant at every intermediate state. Both call sites
    in `Sim/Statement.lean` have `hinv` and `hinv'` in scope. -/
theorem Reorg.borrowDepAcyclic {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hinv' : Env.SimInvariant D Δ Γ' [] Ω')
    (hacyc : Ω.BorrowDepAcyclic) (hreorg : Reorg D Δ Γ Ω Γ' Ω') :
    Ω'.BorrowDepAcyclic := by
  -- TODO(reorg-acyclic): redo `TransformGiveBackAcyclic` for the *counted*
  -- invariant; see the docstring above for the three rule groups.
  sorry

end BorrowCheck.LLBCA

end
