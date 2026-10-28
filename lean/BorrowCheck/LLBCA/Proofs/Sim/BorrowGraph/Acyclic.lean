/-
  BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.Acyclic — transports of the counted
  borrow-dependency invariant `Env.BorrowDepAcyclic` used by statement
  evaluation.

  `Env.BorrowDepAcyclic.of_direct_origin` (`Sim/BorrowGraph/BorrowDep.lean`) asks for a map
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
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.AssignmentZeroLoans
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowGraphCut
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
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
  | borrow houter hborrow hinner htarget hn =>
      subst hn
      obtain ⟨π₀, houter₀⟩ := hmap houter
      exact BorrowDep.borrow_current houter₀ hborrow hinner htarget
  | @loan π P v_b v v_l houter hborrow hinner hloan hn =>
      subst hn
      obtain ⟨π₀, houter₀⟩ := hmap houter
      exact BorrowDep.loan_current houter₀ hborrow hinner hloan

/-! ### `Env.consAnon` versus `Env.pushAnon`

The two now construct the same bare anonymous binding. -/

/-- Holding and pushing the same value preserve the same invariant. -/
theorem Env.BorrowDepAcyclic.pushAnon_of_consAnon {Ω : Env}
    {v : Value} (hacyc : (Env.consAnon v Ω).BorrowDepAcyclic) :
    (Ω.pushAnon v).BorrowDepAcyclic :=
  hacyc.of_envRead_origin (fun hread => ⟨_, hread.pushAnon_to_consAnon⟩)

/-- The converse direction. -/
theorem Env.BorrowDepAcyclic.consAnon_of_pushAnon {Ω : Env}
    {v : Value} (hacyc : (Ω.pushAnon v).BorrowDepAcyclic) :
    (Env.consAnon v Ω).BorrowDepAcyclic :=
  hacyc.of_envRead_origin
    (fun hread => ⟨_, EnvRead.consAnon_to_pushAnon hread⟩)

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
theorem Env.BorrowDepAcyclic.free_relocate {Ω Ω₁ : Env}
    {v : Value} {i : Nat} {Pi : PathElems}
    {τ_b : BC.Value}
    (hacyc : Ω.BorrowDepAcyclic)
    (hmut : Env.MutablePath Ω ⟨i, Pi⟩ (.box v))
    (hwrite : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_b) Ω₁) :
    (Ω₁.pushAnon v).BorrowDepAcyclic :=
  Env.BorrowDepAcyclic.pushAnon_of_consAnon
    (Env.BorrowDepAcyclic.consAnon_unbox
      (Env.BorrowDepAcyclic.move_relocate hacyc hmut hwrite))

/-! ### The statement-level preservation obligations

Statement/block simulation, including function calls, depends on these results:
`Eval-Assign` on the first, and reorganization steps on the second.
There is no remaining CALL-specific admission. -/

/-- **`Eval-Assign` preserves the counted invariant.**

    The held post-rvalue simulation invariant supplies counted acyclicity.
    The actual evaluation witness is still needed to establish absence of
    zero-distance loan targets in its result.

    The held result has no zero-distance mutable-loan target: moveability
    excludes live loans and closed cycles keep every cyclic loan behind its
    partner's indirection. Consequently writing the result creates no zero
    edge above the destination. Its internal edges, and those of the displaced
    value kept anonymously, already obey the held environment's relation.
    No strengthening of `RvSim` or selected-realization assumption is needed. -/
theorem Env.BorrowDepAcyclic.assign_restore_of_zeroLoans {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω₁ Ω₂ : Env} {p : BC.Place} {v_rv v_dest : Value} {π_dest : Path}
    (hzero : v_rv.zeroLoans = [])
    (hinv₁ : Env.SimInvariant D Δ Γ [v_rv] Ω₁)
    (hpl : Place Γ Ω₁ p .mut v_dest π_dest)
    (hwrite : EnvWrite Ω₁ π_dest v_rv Ω₂) :
    (Ω₂.pushAnon v_dest).BorrowDepAcyclic := by
  have ha : (Env.consAnon v_rv Ω₁).BorrowDepAcyclic :=
    hinv₁.borrowDepAcyclic
  have hb : (Env.consAnon v_rv Ω₁).BorrowBound
      (fun a b => BorrowDep (Env.consAnon v_rv Ω₁) a b 0) :=
    (Env.consAnon v_rv Ω₁).borrowBound_self
  obtain ⟨hvalue, henv⟩ := Env.borrowBound_consAnon_iff.mp hb
  have hdest := hpl.read_at_output
  have hout : (Env.consAnon v_dest Ω₂).BorrowBound
      (fun a b => BorrowDep (Env.consAnon v_rv Ω₁) a b 0) := by
    apply Env.borrowBound_consAnon_iff.mpr
    refine ⟨henv.read hdest, ?_⟩
    exact henv.write hwrite hdest
      (fun _ _ => by simp [Value.ZeroBound, hzero]) hvalue
  intro ℓ n hd
  exact (Env.BorrowDepAcyclic.pushAnon_of_consAnon
    (hout.acyclic_of_origin ha)) hd


/-- Stripping ghost holders does not change the zero-distance loans. -/
theorem Value.zeroLoans_unghost (v : Value) : v.unghost.zeroLoans = v.zeroLoans :=
  Value.unghost_ghost_rec (P := fun u => u.zeroLoans = v.zeroLoans)
    (fun _ _ h => by simpa only [Value.zeroLoans] using h) rfl

/-- `Env.BorrowDepAcyclic.assign_restore_of_zeroLoans` for an evaluated rvalue. -/
theorem Env.BorrowDepAcyclic.assign_restore {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {p : BC.Place} {rv : BC.Rvalue}
    {v_rv v_dest : Value} {π_dest : Path}
    (hrv : EvalRv D Δ Γ₀ Ω rv v_rv Γ Ω₁)
    (hinv₁ : Env.SimInvariant D Δ Γ [v_rv] Ω₁)
    (hpl : Place Γ Ω₁ p .mut v_dest π_dest)
    (hwrite : EnvWrite Ω₁ π_dest v_rv Ω₂) :
    (Ω₂.pushAnon v_dest).BorrowDepAcyclic := by
  have hwf := hinv₁.core.wellFormedAndLive
  have hmem : (BC.Binder.anon, v_rv) ∈ (Env.consAnonList [v_rv] Ω₁).bindings := by
    simp [Env.consAnonList, Env.bindings_consAnon]
  have hzero := hrv.zeroLoans ((hwf.bindingsWf _ hmem).to_allowDead hwf.declsWf)
    (hwf.allLive _ hmem) (Env.ClosedCycles.head_consAnon hinv₁.closedCycles)
  exact fun {_} {_} hd => Env.BorrowDepAcyclic.assign_restore_of_zeroLoans hzero hinv₁ hpl hwrite hd

/-- **Reorganization preserves the counted invariant.**

    Bound every zero-distance edge by the source's transitive zero-distance
    dependency relation. Ordinary subtyping preserves that bound. Giveback
    contracts a pair of edges through the returned borrow, so transitivity
    suffices; cyclic conversion preserves the relevant indirection count.
    Lifetime substitution and metadata ending change no graph identifier.

    This bound follows the actual runtime chain, without requiring declaration
    well-formedness, simulation invariants at its endpoints or intermediate
    states, or particular BC-driven realization witnesses. -/
theorem Reorg.borrowDepAcyclic {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (hacyc : Ω.BorrowDepAcyclic) (hreorg : Reorg D Δ Γ Ω Γ' Ω') :
    Ω'.BorrowDepAcyclic := by
  have hbase : Ω.BorrowBound (fun a b => BorrowDep Ω a b 0) := Ω.borrowBound_self
  have hout : Ω'.BorrowBound (fun a b => BorrowDep Ω a b 0) :=
    hreorg.borrowBound @hbase (fun h₀ h₁ => .trans rfl h₀ h₁)
  intro ℓ n hd
  exact hout.acyclic_of_origin hacyc hd

end BorrowCheck.LLBCA

end
