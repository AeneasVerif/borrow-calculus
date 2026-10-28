/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand.CopyableCycle — **a cyclic mutable loan's
  BC view is never `BC.Copy`-able.**

  This is what refutes the cyclic mutable loan at six sites in
  `Value.exactCopy` and `Value.sharedCopy`, directly from
  `Env.BorrowDepAcyclic`.

  The argument does **not** go through `BC.Copyable`: the step
  "`Subtype σ τ` + `Copy τ τ'` ⟹ `σ` is copyable" is *false* for `BC.Copyable`,
  because `Subtype-MutableLoan-Dead-Left` puts a non-copyable `mut_loan` below a
  copyable type. It goes through `BC.Value.CopyableD`
  (`BorrowCheck/BC/Proofs/CopyTransport.lean`), which is copyability relaxed so
  that it transports *down* a subtyping — `BC.Subtype.copyableD` and
  `BC.SharedSubtype.copyableD` — with no frozenness hypothesis.

  The core lemma is `noIndirection_of_copyableD`: a value whose BC view is
  `CopyableD` has nothing behind an indirection. Every recursive `Read` case
  crosses an *uncounted* projection (`.var`, `.loan`, `.field i`, `.ifThenElse`) and every
  *counted* one (`.deref`, `.cycle`) lands on a node whose `CopyableD` clause is
  `False`. `Env.BorrowDepAcyclic` then bites: `BorrowDep-Loan` makes the cyclic
  pair depend on itself at `PathElems.derefCount Q`, which the invariant forces
  to be positive.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowDep
public import BorrowCheck.LLBCA.Proofs.Sim.Move.Moveable
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.BorrowDepOp
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.BC.Proofs.CopyTransport
public import BorrowCheck.BC.Proofs.ExtCopy

@[expose] public section

set_option autoImplicit false

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-! ## Pushing a stack of copies keeps the counted invariant

The iterated form of `Env.BorrowDepAcyclic.consAnon_noMutOrCyclicBorrow`, needed
because `Value.exactCopy` and `Value.sharedCopy` recurse in
`Env.consAnonList outs.reverse Ω` at `Copy-Tuple`. -/

theorem Env.BorrowDepAcyclic.consAnonList_noMutOrCyclicBorrow {Ω : Env} :
    ∀ {held : List Value}, Ω.BorrowDepAcyclic →
      (∀ w ∈ held, w.NoMutOrCyclicBorrow) →
      (Env.consAnonList held Ω).BorrowDepAcyclic
  | [], h, _ => h
  | w :: ws, h, hall =>
      Env.BorrowDepAcyclic.consAnon_noMutOrCyclicBorrow
        (Env.BorrowDepAcyclic.consAnonList_noMutOrCyclicBorrow (held := ws) h
          (fun u hu => hall u (List.mem_cons_of_mem _ hu)))
        (hall w (List.mem_cons_self ..))

/-! ## Small facts about `BC.Copyable` -/

/-- Every lifetime of an all-frozen type is live, hence not dead; the empty
    lifetime is never frozen. -/
theorem frozen_not_dead {Γ : BC.LftCtx}
    (α : Option Lifetime) (h : BC.LftFrozenOpt Γ α) : ¬ BC.LftDead Γ α := by
  cases α with
  | none => exact h.elim
  | some a =>
      intro hdead
      exact hdead.not_live (Γ.frozenLive h)

/-- The dead free lifetime a copyable-view clause records for a coerced lifetime. -/
private theorem dead_of_ofOpt {Γ : LftCtx} {β : Option Lifetime}
    (h : ∃ a, (β >>= fun x => pure (BC.LftVar.free x)) = BC.LftVar.ofOpt a ∧ BC.LftDead Γ a) :
    BC.LftDead Γ β := by
  obtain ⟨a, ha, hd⟩ := h
  rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at ha
  exact ha ▸ hd

/-- `BC.Copyable` at the empty type-variable context weakens to any context: the
    only `Δ`-sensitive rule is `Copyable-Var`, whose premise `TyVarCopy` is
    unsatisfiable at `BC.TyVarCtx.empty`. -/
private theorem copyable_weaken {Δ₀ : BC.TyVarCtx} {τ : BC.Value}
    (h : BC.Copyable BC.TyVarCtx.empty τ) : BC.Copyable Δ₀ τ := by
  induction h with
  | lit hv => exact .lit hv
  | var _ hcopy =>
      exact absurd hcopy (by
        simp [BC.TyVarCopy, BC.TyVarCtx.empty])
  | shrBorrow hv => exact .shrBorrow hv
  | tuple hv _ ih => exact .tuple hv ih
  | shrLoan hv _ ih => exact .shrLoan hv ih
  | symbolic hv => exact .symbolic hv
  | ifThenElse hv h₀ h₁ ih₀ ih₁ => exact .ifThenElse hv ih₀ ih₁
  | fnPtr hv => exact .fnPtr hv

/-- A `BC.Copy` derivation exhibits its source as `BC.Copyable`. -/
theorem copyable_of_copy {Δ₀ : BC.TyVarCtx} {τ τ' : BC.Value}
    (h : BC.Copy Δ₀ τ τ') : BC.Copyable Δ₀ τ := by
  induction h with
  | lit hv _ => exact .lit hv
  | var hv _ hcopy => exact .var hv hcopy
  | shrBorrow hv _ => exact .shrBorrow hv
  | tuple hv _ _ _ ih => exact .tuple hv (fun i hi => ih i hi)
  | shrLoan hv _ ih => exact .shrLoan hv ih
  | symbolic hv ht => exact .symbolic hv
  | ifThenElse hv ht h₀ h₁ ih₀ ih₁ => exact .ifThenElse hv ih₀ ih₁
  | fnPtr hv _ => exact .fnPtr hv

private theorem bcValues_allValid_get {Γ : LftCtx} :
    ∀ {τs : List BC.Value}, BC.Values.AllValidLifetimes Γ τs →
      ∀ i (hi : i < τs.length), BC.Value.AllValidLifetimes Γ τs[i] := by
  intro τs h i hi
  exact h _ (List.getElem_mem hi)

/-- The *live* bridge from `BC.Copyable` to `BC.Value.CopyableD`. The two
    predicates differ only on a shared borrow, where `Copyable` demands
    `some α` and `CopyableD` demands `¬ LftDead Γ α`;
    `BC.Value.AllValidLifetimes` supplies the latter. -/
private theorem copyableD_of_copyable_live {Γ : LftCtx} {Δ₀ : BC.TyVarCtx} :
    ∀ {τ : BC.Value}, BC.Value.AllValidLifetimes Γ τ → BC.Copyable Δ₀ τ →
      τ.CopyableD Γ Δ₀ := by
  intro τ hal h
  induction h with
  | lit heq => subst heq; trivial
  | var heq hcopy => subst heq; exact hcopy
  | shrBorrow heq =>
      rename_i b _
      subst heq
      have hlive : BC.LftLive Γ b := by
        rw [BC.Value.AllValidLifetimes_shrBorrow] at hal
        simpa using hal.1
      exact ⟨some b, rfl, fun hdead => hdead.not_live hlive⟩
  | tuple heq _ ih =>
      subst heq
      simp only [BC.Value.CopyableD]
      rw [BC.Value.AllValidLifetimes_tuple] at hal
      exact BC.Values.CopyableD_of_get
        (fun i hi => ih i hi (bcValues_allValid_get hal i hi))
  | shrLoan heq _ ih =>
      subst heq
      simp only [BC.Value.CopyableD]
      rw [BC.Value.AllValidLifetimes_shrLoan] at hal
      exact ⟨hal.1.closed, ih hal.2⟩
  | symbolic heq =>
      subst heq
      trivial
  | ifThenElse heq h₀ h₁ ih₀ ih₁ =>
      subst heq
      simp only [BC.Value.CopyableD]
      rw [BC.Value.AllValidLifetimes_ifThenElse] at hal
      exact ⟨ih₀ hal.1, ih₁ hal.2⟩
  | fnPtr heq =>
      subst heq
      trivial

/-! ## The core lemma

**A value whose BC view is `CopyableD` has nothing behind an indirection.**

`BC.Value.CopyableD` is `False` on `box`, `mut_borrow`, `adt`, `cons` and `⊥` —
exactly the `Value.toBC` images a *counted* `Read` step can cross, plus the
bottom. The `.var` case is a recursion step, not a hole: `Env.WellFormed`'s
`tyVarsWf.copy` makes the concretization copyable, `tyVarsWf.frozen` makes it frozen,
and `Value.WellFormed`'s type-variable clause types the wrapped value at that
concretization, so `BC.Subtype.copyableD` transports copyability inwards. -/

private theorem noIndirection_of_copyableD {Δ : TyVarCtx} {Γ : LftCtx}
    (hfroz : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ)
    (hcopyCtx : ∀ {name : String}, TyVarCopy Δ name →
      ∃ τ, Δ.types name = some τ ∧ BC.Copyable BC.TyVarCtx.empty τ) :
    ∀ {v : Value} {Q : PathElems} {w : Value}, Read v Q w →
      v.toBC.CopyableD Γ Δ.toBC →
      (∃ Α : BC.LftSet, v.WellFormed D Δ Γ Α true) → v.AllValidLifetimes Γ →
      PathElems.derefCount Q = 0 := by
  intro v Q w hread
  induction hread with
  | @ifThenElse source inner out s b τ_i_0 τ P Q hv hp hi ih =>
      intro hcp hwf hal
      subst hv; subst hp
      obtain ⟨Α, hwf⟩ := hwf
      have hcp' : inner.toBC.CopyableD Γ Δ.toBC := by
        cases b with
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, if_false, BC.Value.CopyableD] at hcp
            exact hcp.2
        | true =>
            simp only [Value.toBC, if_true, BC.Value.CopyableD] at hcp
            exact hcp.1
      simpa [PathElem.derefCount] using ih hcp' ⟨Α, hwf.1⟩ hal.1
  | @resLoan v v' c res vis ℓ a₀ b₀ γ b p f ts projs Pi he hp hi ih =>
      intro hcp hwf hal
      subst he; subst hp
      obtain ⟨Α, hwf⟩ := hwf
      cases res with
      | false =>
          cases vis with
          | false => exact (((hwf.2.2.2.2.2.2.2.2.1 rfl).leDead hwf.2.1).not_live hal.2.2.1).elim
          | true =>
              simp only [Value.toBC, BC.Value.CopyableD] at hcp
              exact (((dead_of_ofOpt hcp.1).leDead hwf.2.1).not_live hal.2.2.1).elim
      | true =>
          simp only [Value.toBC, BC.Value.CopyableD] at hcp
          exact (((dead_of_ofOpt hcp.1).leDead hwf.2.1).not_live hal.2.2.1).elim
  | @cyclicResLoan v v' c vis ℓ Α_c b₀ b f ts projs Pi he hp hi ih =>
      intro hcp hwf hal
      subst he
      obtain ⟨Α, hwf⟩ := hwf
      cases vis with
      | false => exact ((hwf.2.1 rfl).not_live hal.2.1).elim
      | true =>
          simp only [Value.toBC, BC.Value.CopyableD] at hcp
          exact ((dead_of_ofOpt (β := some _) hcp.1).not_live hal.2.1).elim
  | activatedResLoan he hp hi ih =>
      intro hcp hwf hal
      subst he; subst hp
      obtain ⟨Α, hwf⟩ := hwf
      simp only [Value.toBC, BC.Value.CopyableD] at hcp
      have hinner := hwf.2.2.2.copyableD
        (fun _ hd => BC.LftCtx.kill_eq_of_dead hd) hcp
      simpa [PathElem.derefCount] using ih hinner ⟨Α, hwf.2.2.1⟩ hal.2.2.1
  | activatedResBorrow he hp hi ih =>
      intro hcp hwf hal
      subst he
      simp [Value.toBC, BC.Value.CopyableD] at hcp
  | ghost he hp hi ih =>
      intro hcp hwf hal
      subst he; subst hp
      obtain ⟨Α, hwf⟩ := hwf
      simp only [Value.toBC] at hcp
      simpa [PathElem.derefCount] using ih hcp ⟨Α, hwf⟩ hal
  | base hQ _ =>
      intro _ _ _
      subst hQ
      rfl
  | @var v v' u name projs Pi hv hQ _ ih =>
      /- `Read-Var`: `.var` is uncounted, and the wrapped value's BC type is a
         subtype of the concretization, which `tyVarsWf.copy` makes copyable. -/
      intro hcp hwf hal
      subst hv; subst hQ
      obtain ⟨Α, hwf⟩ := hwf
      obtain ⟨τ_c, hlookup, hwfInner, htype, _, _, _⟩ := hwf
      have hsub := htype
      have htyvar : TyVarCopy Δ name := by
        simpa [Value.toBC, BC.Value.CopyableD] using hcp
      obtain ⟨τ_c', hlookup', hcopyable⟩ := hcopyCtx htyvar
      have hτc : τ_c' = τ_c :=
        Option.some.inj (hlookup'.symm.trans hlookup)
      subst hτc
      have hcopyD : τ_c'.CopyableD Γ Δ.toBC :=
        BC.Value.CopyableD_of_copyable frozen_not_dead
          (hfroz hlookup) (copyable_weaken hcopyable)
      have hinner : u.toBC.CopyableD Γ Δ.toBC := by
        exact hsub.copyableD (fun _ hd => BC.LftCtx.kill_eq_of_dead hd) hcopyD
      simpa [PathElem.derefCount] using ih hinner ⟨Α, hwfInner⟩ hal
  | @derefBox v v' v₀ projs Pi hv hQ _ _ =>
      /- `Read-DerefBox`: `toBC`'s box case gives a `box`, which is not `CopyableD`. -/
      intro hcp _ _
      subst hv
      simp [Value.toBC, BC.Value.CopyableD] at hcp
  | @derefMutBorrow v v' ℓ α₀ α τ_p_0 τ_p v_c projs Pi hv hQ _ _ =>
      intro hcp _ _
      subst hv
      simp [Value.toBC, BC.Value.CopyableD] at hcp
  | @cyclicMutBorrow v v' v_c ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c projs Pi hv hQ _ _ =>
      /- `Read-CyclicMutableBorrow`: `toBC`'s CMB case gives a mutable
         borrow, which is not `CopyableD`. This is the only *counted* step by
         which a cyclic mutable loan can be reached at all. -/
      intro hcp _ _
      subst hv
      simp [Value.toBC, BC.Value.CopyableD] at hcp
  | @virtualMutLoan v v' u α₀ a τ_f τ_seq projs Pi hv hQ _ _ =>
      /- `Read-VirtualMutableLoan`: `CopyableD` demands a dead lifetime and
         `Value.AllValidLifetimes` supplies a live one. -/
      intro hcp _ hal
      subst hv
      simp only [Value.toBC, BC.Value.CopyableD] at hcp
      have hlive : BC.LftLive Γ a := by
        simpa [Value.AllValidLifetimes, BC.LftLiveOpt] using hal.2.1
      exact absurd hlive (dead_of_ofOpt (β := some _) hcp.1).not_live
  | @fakeMutLoan v v' u α projs Pi hv hQ _ ih =>
      /- `Read-FakeMutableLoan`: `.loan` is uncounted; recurse on the second
         conjunct of the `mut_loan` clause. -/
      intro hcp hwf hal
      subst hv; subst hQ
      simp only [Value.toBC, BC.Value.CopyableD] at hcp
      obtain ⟨Α, hwf⟩ := hwf
      simp only [Value.WellFormed] at hwf
      simpa [PathElem.derefCount] using ih hcp.2 ⟨Α, hwf⟩ hal.2
  | @bot v v' u τ projs Pi hv hQ _ _ =>
      intro hcp _ _
      subst hv
      simp [Value.toBC, BC.Value.CopyableD] at hcp
  | @shrLoan v v' u vis ℓ α projs Pi hv hQ _ ih =>
      /- `Read-SharedLoan`: `.loan` is uncounted. -/
      intro hcp hwf hal
      subst hv; subst hQ
      obtain ⟨Α, hwf⟩ := hwf
      simp only [Value.WellFormed] at hwf
      cases vis with
      | false =>
          simp only [Value.toBC] at hcp
          simpa [PathElem.derefCount] using ih hcp ⟨Α, hwf.2⟩ hal.2
      | true =>
          simp only [Value.toBC, BC.Value.CopyableD] at hcp
          simpa [PathElem.derefCount] using ih hcp.2 ⟨insert α Α, hwf.2⟩ hal.2
  | @fieldTuple v v' v_i vs i projs Pi hv hlook hQ _ ih =>
      /- `Read-Field-Tuple`: `.field i` is uncounted. -/
      intro hcp hwf hal
      subst hv; subst hQ
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlook
      simp only [Value.toBC, BC.Value.CopyableD] at hcp
      have hcompD :=
        BC.Values.CopyableD_get hcp i (by simpa using hi)
      rw [List.getElem_map] at hcompD
      subst hget
      obtain ⟨Α, hwf⟩ := hwf
      simpa [PathElem.derefCount] using
        ih hcompD ⟨Α, Values.WellFormed.get hwf i hi⟩
          (Values.AllValidLifetimes.get hal i hi)
  | @fieldAdt v v' υ_f T n cons αs τs υs ηs f projs Pi hv hlook hQ _ _ =>
      /- `Read-Field-Adt`: an ADT or a folded constructor application, neither of
         which is `CopyableD`. -/
      intro hcp _ _
      subst hv
      cases cons with
      | false =>
          cases αs with
          | none => simp [Value.toBC, BC.Value.CopyableD] at hcp
          | some αs => simp [Value.toBC, BC.Value.CopyableD] at hcp
      | true => simp [Value.toBC, BC.Value.CopyableD] at hcp

/-! ## Extracting the cyclic route from `Env.ClosedCycles`

`Env.ClosedCycles` says every cyclic mutable loan lies inside its matching
cyclic mutable borrow, as a *path prefix*. What the refutation needs is the
`Read` route from the borrow's retained value down to the loan, because that is
what `BorrowDep-Loan` measures. -/

/-- The `Read` route a `closed_cycles` prefix hides: the matching cyclic mutable
    borrow, the projection list leading from its retained value down to the
    loan, and the typing of that retained value at the loan's base future type.

    `Env.WellFormed.cmlToCmb` supplies the typing but at a borrow of its own
    choosing, and `Env.ClosedCycles` supplies the containment at a borrow of
    *its* choosing; `Env.WellFormed.borrowUnique` identifies the two. -/
private theorem Env.WellFormedAndLive.cyclicMutLoan_route {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {π_l : Path}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hread : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ (π_b : Path) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value) (v_c : Value)
      (Q : PathElems),
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
      Read v_c Q (.cyclicMutLoan vis ℓ Α_c α τ_f τs) ∧
      HasType D Δ Γ ∅ v_c τ_c ∧ BC.Compat D τ_c τ_f := by
  obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, hprefix⟩ := hclosed.1 hread
  obtain ⟨π_t, β_t, τ_pt_0, τ_pt, τ_ct_0, τ_ct, v_t, hborrow_t, hty⟩ := hwf.cmlToCmb hread
  have hπ : π_t = π_b := hwf.borrowUnique hborrow hborrow_t rfl rfl
  rw [hπ] at hborrow_t
  have hvalue : Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c
      = .cyclicMutBorrow ℓ Α_c β_t τ_pt_0 τ_pt τ_ct_0 τ_ct v_t :=
    EnvRead.det hborrow hborrow_t
  injection hvalue with _ _ _ _ _ _ hτ_c _
  rw [← hτ_c] at hty
  have hcontent : HasType D Δ Γ ∅ v_c τ_c := by
    obtain ⟨Α_b, hwb⟩ := hwf.wellFormed_of_envRead hborrow
    simp only [Value.WellFormed] at hwb
    exact hwb.2.2.1
  obtain ⟨Q, hQ⟩ := hprefix.2
  refine ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, Q, hborrow, ?_, hcontent, hty⟩
  have hreadCyc : EnvRead Ω (π_b ++ [PathElem.cycle]) v_c :=
    hborrow.append
      (Read.cyclicMutBorrow (v := Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)
        rfl rfl (Read.base rfl rfl))
  have hpath : (⟨π_l.pos, (π_b.projs ++ [PathElem.cycle]) ++ Q⟩ : Path) = π_l := by
    obtain ⟨pos_l, projs_l⟩ := π_l
    simp only [Path.mk.injEq, true_and]
    exact hQ
  have hsplit : EnvRead Ω
      ⟨π_l.pos, (π_b.projs ++ [PathElem.cycle]) ++ Q⟩
      (.cyclicMutLoan vis ℓ Α_c α τ_f τs) := hpath.symm ▸ hread
  obtain ⟨u, hu, htail⟩ := hsplit.split
  have hueq : u = v_c := by
    refine EnvRead.det hu ?_
    obtain ⟨pos_b, projs_b⟩ := π_b
    have hpos : pos_b = π_l.pos := hprefix.1
    subst hpos
    exact hreadCyc
  subst hueq
  exact htail

/-- A route below the retained value of a cyclic mutable borrow crosses no indirection when
    the base future type of its loan is relaxed-copyable. The pairing clause links the
    borrow's current type to that future type by compatibility only
    (`Env.WellFormed.cmlToCmb`, Re-review 10). -/
private theorem cyclicContent_noIndirection {Δ : TyVarCtx} {Γ : LftCtx} {v_c w : Value}
    {Q : PathElems} {τ_c τ_f : BC.Value}
    (hfroz : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ)
    (hcopyCtx : ∀ {name : String}, TyVarCopy Δ name →
      ∃ τ, Δ.types name = some τ ∧ BC.Copyable BC.TyVarCtx.empty τ)
    (hread : Read v_c Q w)
    (hwf : ∃ Α : BC.LftSet, v_c.WellFormed D Δ Γ Α true) (hal : v_c.AllValidLifetimes Γ)
    (hty : HasType D Δ Γ ∅ v_c τ_c) (hcompat : BC.Compat D τ_c τ_f)
    (hcp : τ_f.CopyableD Γ Δ.toBC) : PathElems.derefCount Q = 0 := by
  -- TODO(exadt-w3): the old pairing clause typed `v_c` at `τ_f`, so `HasType.copyableD`
  -- moved `CopyableD` back to `v_c.toBC` and `noIndirection_of_copyableD` applied. FALSE as
  -- stated with `HasType v_c τ_c ∧ Compat τ_c τ_f` only: `Compat` makes loans transparent, so
  -- `v_c` may be a LIVE cyclic reserved loan `crl(true, k, Α, β₀, β, int, [], box(1))`
  -- (`τ_c = v_c.toBC = mutLoan β int`, `τ_f = int`): its retained value is not in its image and
  -- its local WF does not relate it to `int`, so the route `[loan, deref]` counts one deref.
  -- (`CopyableD` of a loan demands a dead lifetime, which is what excluded this before.)
  -- Needs either proposal P-SHV (retained value below `τ_f`, restoring the old proof) or a
  -- hypothesis relating every reserved loan's retained value on the route to its future type
  -- (env-level, from `crlToCrb` and the CRB clause), with a shape-level
  -- `noIndirection_of_copyableD` (`BC.Compat.toShape`).
  exact (fun _ _ _ _ _ _ _ _ => sorry) @hfroz @hcopyCtx hread hwf hal hty hcompat hcp

/-! ## The two replacement obligations

Both are the same five steps. The `latestFuture` view is `CopyableD` because
`BC.Copy` consumes it; that transports down to the retained value's own BC type,
`noIndirection_of_copyableD` turns it into `PathElems.derefCount Q = 0`, and
`BorrowDep-Loan` plus `Env.BorrowDepAcyclic` refute that. -/

/-- The hidden view of a cyclic mutable loan is never `BC.Copyable`.

    This is the `Value.exactCopy` obligation: there `toBC`'s hidden-CML case
    exposes `latestFuture τ_f τs` as the value's *own* BC type, and the
    surrounding `BC.Copy` derivation makes it copyable. -/
private theorem hiddenView_not_copyable {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ρ : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hread : EnvRead Ω ρ (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hcopyable : BC.Copyable Δ.toBC (latestFuture τ_f τs)) : False := by
  have hwfLoan := hwf.wellFormed_of_envRead hread
  have halLoan := hwf.allLive_of_envRead hread
  -- the loan's hidden view is `CopyableD`
  have halτ : BC.Value.AllValidLifetimes Γ (latestFuture τ_f τs) := by
    simp only [Value.AllValidLifetimes] at halLoan
    rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with h | h
    · rw [h]; exact halLoan.2.2.1
    · exact halLoan.2.2.2 _ h
  have hcpD : (latestFuture τ_f τs).CopyableD Γ Δ.toBC :=
    copyableD_of_copyable_live halτ hcopyable
  -- the partner borrow, and the route from its retained value to the loan
  obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, Q, hborrow, hinside, hty, hcompat⟩ :=
    hwf.cyclicMutLoan_route hclosed hread
  -- transport it down to the base future type
  obtain ⟨Α_l, hwfLoan⟩ := hwfLoan
  simp only [Value.WellFormed] at hwfLoan
  have hsubτ : BC.ExtSubtype D Δ.toBC (.ext Γ) Α_l .regular τ_f (latestFuture τ_f τs) :=
    subtypeSequence.mem_subtype hwfLoan.2.2.1 (latestFuture_mem τ_f τs)
  have hkill : ∀ a : Option Lifetime, BC.LftDead Γ a →
      BC.LftCtx.kill Γ.toLftCtx a = Γ.toLftCtx :=
    fun _ hd => BC.LftCtx.kill_eq_of_dead hd
  -- so the retained value has nothing behind an indirection
  have hreadC : EnvRead Ω (π_b ++ [PathElem.cycle]) v_c :=
    hborrow.append
      (Read.cyclicMutBorrow (v := Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)
        rfl rfl (Read.base rfl rfl))
  have hzero : PathElems.derefCount Q = 0 :=
    cyclicContent_noIndirection
      (fun h => hwf.tyVarsWf.frozen h) (fun h => hwf.tyVarsWf.copy h)
      hinside (hwf.wellFormed_of_envRead hreadC) (hwf.allLive_of_envRead hreadC) hty hcompat
      (hsubτ.copyableD (fun _ => nofun) hkill hcpD)
  -- but the counted invariant forces at least one
  exact absurd (hacyc (BorrowDep.loan hborrow rfl hinside rfl)) (by simp [hzero])

/-- The shared view of a cyclic mutable loan is never `BC.Copyable`.

    This is the `Value.sharedCopy` obligation, arriving through
    `SharedSubtype-CyclicMutableLoan`, whose premise is a `BC.ExtSubtype`
    from `mut_loan β τ_view`. `BC.ExtSubtype.copyableD` transports
    `CopyableD` across it, and the `mut_loan` clause of `BC.Value.CopyableD`
    hands back the view itself. -/
theorem sharedView_not_copyable {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ρ : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {β : Option Lifetime}
    {τ_f τ τ_view : BC.Value} {τs : List BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hread : EnvRead Ω ρ (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hmem : τ_view ∈ τ_f :: τs)
    {m : BC.ExtSubtypeMode}
    (hshared : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ)
    (halτ : BC.Value.AllValidLifetimes Γ τ)
    (hcopyable : BC.Copyable Δ.toBC τ) : False := by
  have hkill : ∀ a : Option Lifetime, BC.LftDead Γ a →
      BC.LftCtx.kill Γ.toLftCtx a = Γ.toLftCtx :=
    fun _ hd => BC.LftCtx.kill_eq_of_dead hd
  have hcpD : τ.CopyableD Γ Δ.toBC :=
    copyableD_of_copyable_live halτ hcopyable
  have hviewD : τ_view.CopyableD Γ Δ.toBC := by
    by_cases hm : ∀ ρ, m ≠ .sharedExists ρ
    case pos =>
      exact (hshared.copyableD hm hkill hcpD).2
    case neg =>
      -- TODO(exadt-w3): `m = shared-exists(ρ^?)`: `τ_view` is relaxed-copyable when
      -- `mut_loan β τ_view ≤ τ` in `shared-exists(ρ^?)` and `τ` is relaxed-copyable.
      -- `BC.ExtSubtype.copyableD` excludes this mode (Shared-MutableLoan-Exists does not
      -- relate the loan lifetimes), so this needs its own induction.
      sorry
  obtain ⟨π_b, β_b, τ_p_0, τ_p, τ_c_0, τ_c, v_c, Q, hborrow, hinside, hty, hcompat⟩ :=
    hwf.cyclicMutLoan_route hclosed hread
  obtain ⟨Α_l, hwfLoan⟩ := hwf.wellFormed_of_envRead hread
  simp only [Value.WellFormed] at hwfLoan
  have hsubτ : BC.ExtSubtype D Δ.toBC (.ext Γ) Α_l .regular τ_f τ_view :=
    subtypeSequence.mem_subtype hwfLoan.2.2.1 hmem
  have hreadC : EnvRead Ω (π_b ++ [PathElem.cycle]) v_c :=
    hborrow.append
      (Read.cyclicMutBorrow (v := Value.cyclicMutBorrow ℓ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c)
        rfl rfl (Read.base rfl rfl))
  have hzero : PathElems.derefCount Q = 0 :=
    cyclicContent_noIndirection
      (fun h => hwf.tyVarsWf.frozen h) (fun h => hwf.tyVarsWf.copy h)
      hinside (hwf.wellFormed_of_envRead hreadC) (hwf.allLive_of_envRead hreadC) hty hcompat
      (hsubτ.copyableD (fun _ => nofun) hkill hviewD)
  exact absurd (hacyc (BorrowDep.loan hborrow rfl hinside rfl)) (by simp [hzero])

/-- The hidden-loan alternatives of the `ToBC` inversions, refuted together at a
    node whose BC view is copyable: a hidden concrete mutable loan by the
    dead/live clash on its current lifetime, a hidden *cyclic* one — whose
    lifetime is optional, so that clash is unavailable — by
    `hiddenView_not_copyable`.

    This is the replacement for `hiddenLoan_absurd`'s cycle-free-path argument,
    which rested on the false `access_shared_cycleFreeRead`. -/
theorem hiddenLoan_absurd_copyable {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {π : Path} {v : Value} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hread : EnvRead Ω π v)
    (hcopyable : BC.Copyable Δ.toBC τ)
    (h : v.HiddenMutLoan τ ∨ v.HiddenCyclicMutLoan τ) : False := by
  rcases h with hhid | hcyc
  · obtain ⟨_, hwfv⟩ := hwf.wellFormed_of_envRead hread
    exact hhid.absurd hwfv (hwf.allLive_of_envRead hread)
  · obtain ⟨ℓ, Α_c, α, τ_f, τs, rfl, hτ⟩ := hcyc
    exact hiddenView_not_copyable hwf hclosed hacyc hread
      (by rw [hτ]; exact hcopyable)

theorem BC.Value.AllFrozen.mono
    {Γ Γ' : BC.LftCtx} {τ : BC.Value}
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (h : τ.AllFrozen Γ) :
    τ.AllFrozen Γ' := by
  have hopt : ∀ α : Option BC.LftVar,
      BC.LftFrozenOptOrBound Γ α → BC.LftFrozenOptOrBound Γ' α := by
    intro α hα
    match α, hα with
    | none, hα => exact hα
    | some (.free a), hα => exact hfrozen hα
    | some (.bound b), hα => exact hα
  induction τ using BC.Value.induct with
  | lit | symbolic | var | bot =>
      simp only [BC.Value.AllFrozen]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨fun α hα => hfrozen (h.1 α hα), fun τ' hmem => ihs τ' hmem (h.2.1 τ' hmem),
        ih h.2.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | tuple τs ihs =>
      simp only [BC.Value.AllFrozen] at h ⊢
      intro τ hmem
      exact ihs τ hmem (h τ hmem)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hopt α h.1,
        ihp h.2.1, ihc h.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, hopt β h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, hopt β h.2.1, ihp h.2.2.1,
        ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | shrBorrow α τ ih
  | mutLoan α τ ih
  | shrLoan α τ ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, ih h.2⟩
  | box τ ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ih h
  | adt T αs τs ihs =>
      simp only [BC.Value.AllFrozen] at h ⊢
      refine ⟨fun α hmem => hopt α (h.1 α hmem), fun τ hmem => ?_⟩
      exact ihs τ hmem (h.2 τ hmem)
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact fun υ hmem => ihυ υ hmem (h υ hmem)

end BorrowCheck.LLBCA

end
