/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand.CopyableCycle — **a cyclic mutable loan's
  BC view is never `BC.Copy`-able.**

  This is what refutes the cyclic mutable loan in `Value.sharedCopyFrozen`
  (through which `Value.exactCopy` and `Value.sharedCopy` are obtained), directly
  from `Env.BorrowDepAcyclic`.

  The argument does **not** go through `BC.Copyable`: the step
  "`Subtype σ τ` + `Copy τ τ'` ⟹ `σ` is copyable" is *false* for `BC.Copyable`,
  because `Subtype-MutableLoan-Dead-Left` puts a non-copyable `mut_loan` below a
  copyable type. It goes through `BC.Ty.CopyableD`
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
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

set_option autoImplicit false

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-! ## Pushing a stack of copies keeps the counted invariant

The iterated form of `Env.BorrowDepAcyclic.consAnon_noMutOrCyclicBorrow`, needed
because `Value.sharedCopyFrozen` recurses in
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
theorem frozen_not_dead {Γ : LftCtx}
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

/-- A `BC.Copy` derivation exhibits its source as `BC.Copyable`. -/
theorem copyable_of_copy {Δ₀ : BC.TyVarCtx} {τ τ' : BC.Ty}
    (h : BC.Copy D Δ₀ τ τ') : BC.Copyable D Δ₀ τ := by
  induction h with
  | lit hv _ => exact .lit hv
  | var hv _ hcopy => exact .var hv hcopy
  | shrBorrow hv _ => exact .shrBorrow hv
  | tuple hv _ _ _ ih => exact .tuple hv (fun i hi => ih i hi)
  | shrLoan hv _ ih => exact .shrLoan hv ih
  | symbolic hv ht => exact .symbolic hv
  | ifThenElse hv ht h₀ h₁ ih₀ ih₁ => exact .ifThenElse hv ih₀ ih₁
  | fnPtr hv _ => exact .fnPtr hv
  | adt hv _ hd hC hlen hargs => exact .adt hv hd hC hlen hargs
  | cons hv _ hlen _ ih => exact .cons hv (fun k hk => ih k hk)
  | variants hv _ hlen hnone hlens hpt ih =>
      refine .variants hv (fun n υs hn k hk => ?_)
      obtain ⟨υs', hn'⟩ := Option.ne_none_iff_exists'.mp
        (fun h => by rw [(hnone n).mpr h] at hn; cases hn)
      exact ih n υs υs' ⟨hn, hn'⟩ k hk (by rw [← hlens n υs υs' ⟨hn, hn'⟩]; exact hk)

/-- The coercion of a list of optional lifetimes is the pointwise coercion. -/
theorem coe_list_ofOpt (αs : List (Option Lifetime)) :
    (αs : List (Option BC.LftVar)) = αs.map BC.LftVar.ofOpt := by
  induction αs with
  | nil => rfl
  | cons a as ih =>
      show BC.LftVar.ofOpt a :: (as : List (Option BC.LftVar)) = _
      rw [ih]
      rfl

/-- A frozen closed type has valid lifetimes. -/
theorem allValid_of_allFrozen {Γ : LftCtx} {τ : BC.Ty}
    (h : τ.AllFrozen Γ) : BC.Ty.ValidLifetimes Γ τ :=
  BC.Ty.allLive_of_lifetimes τ (fun α hα => Γ.frozenLive (h.lifetimes_frozen α hα))

/-! ## The core lemma

**A value whose BC view is `CopyableD` has nothing behind an indirection.**

`BC.Ty.CopyableD` is `False` on `box`, `mut_borrow` and `⊥` —
exactly the `Value.toBC` images a *counted* `Read` step can cross, plus the
bottom. The `.var` case is a recursion step, not a hole: the type-variable
clause of `Value.WellFormed` makes the concretization copyable and types the
wrapped value at it, `tyVarsWf.frozen` makes it frozen, so `BC.Subtype.copyableD`
transports copyability inwards. The ADT fields are below the instantiated declared
fields, which the ADT clause of `BC.Ty.CopyableD` puts below copyable types. -/

private theorem noIndirection_of_copyableD (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γw : LftCtx}
    {Γ₀ : LftCtx} (hle : BC.Ctx.Le Γw Γ) (hdead : ∀ a, BC.LftDead Γ a → BC.LftDead Γw a)
    (hlive : ∀ α, BC.LftLive Γ₀ α → BC.LftLive Γ α)
    (hfroz : ∀ {name : String} {τ : BC.Ty},
      Δ.types name = some τ → τ.AllFrozen Γ₀) :
    ∀ {v : Value} {Q : PathElems} {w : Value}, Read v Q w →
      v.toBC.CopyableD D Γ Δ.toBC →
      (∃ Α : BC.LftSet, v.WellFormed D Δ Γw Α true) →
      v.AllValidLifetimes Γw →
      PathElems.derefCount Q = 0 := by
  intro v Q w hread
  induction hread with
  | @ifThenElse source inner out s b τ_i_0 τ P Q hv hp hi ih =>
      intro hcp hwf hal
      subst hv; subst hp
      obtain ⟨Α, hwf⟩ := hwf
      have hcp' : inner.toBC.CopyableD D Γ Δ.toBC := by
        cases b with
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, if_false, BC.Ty.CopyableD] at hcp
            exact hcp.2
        | true =>
            simp only [Value.toBC, if_true, BC.Ty.CopyableD] at hcp
            exact hcp.1
      simpa [PathElem.derefCount] using ih hcp' ⟨Α, hwf.1⟩ hal.1
  | @resLoan v v' c res vis ℓ a₀ b₀ γ b p f ts projs Pi he hp hi ih =>
      intro hcp hwf hal
      subst he; subst hp
      obtain ⟨Α, hwf⟩ := hwf
      cases res with
      | false =>
          cases vis with
          | false =>
              exact (((hwf.2.2.2.2.2.2.2.2.1 rfl).leDead hwf.2.1).not_live hal.2.2.1).elim
          | true =>
              simp only [Value.toBC, BC.Ty.CopyableD] at hcp
              exact (((hdead _ (dead_of_ofOpt hcp.1)).leDead hwf.2.1).not_live hal.2.2.1).elim
      | true =>
          simp only [Value.toBC, BC.Ty.CopyableD] at hcp
          exact (((hdead _ (dead_of_ofOpt hcp.1)).leDead hwf.2.1).not_live hal.2.2.1).elim
  | @cyclicResLoan v v' c vis ℓ Α_c b₀ b f ts projs Pi he hp hi ih =>
      intro hcp hwf hal
      subst he
      obtain ⟨Α, hwf⟩ := hwf
      cases vis with
      | false => exact ((hwf.2.1 rfl).not_live hal.2.1).elim
      | true =>
          simp only [Value.toBC, BC.Ty.CopyableD] at hcp
          exact ((hdead _ (dead_of_ofOpt (β := some _) hcp.1)).not_live hal.2.1).elim
  | activatedResLoan he hp hi ih =>
      intro hcp hwf hal
      subst he; subst hp
      obtain ⟨Α, hwf⟩ := hwf
      simp only [Value.toBC, BC.Ty.CopyableD] at hcp
      have hinner :=
        BC.Subtype.copyableD hD (hwf.2.2.2.mono hle) (hwf.2.2.1.weak hD).toBCWF hcp
      simpa [PathElem.derefCount] using ih hinner ⟨Α, hwf.2.2.1⟩ hal.2.2.1
  | activatedResBorrow he hp hi ih =>
      intro hcp hwf hal
      subst he
      simp [Value.toBC, BC.Ty.CopyableD] at hcp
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
      obtain ⟨τ_c, hlookup, hwfInner, htype, _, hwfτc, _, hcopyτ⟩ := hwf
      have htyvar : TyVarCopy Δ name := by
        simpa [Value.toBC, BC.Ty.CopyableD] using hcp
      have hcopyD : τ_c.CopyableD D Γ Δ.toBC :=
        BC.Ty.CopyableD.of_copyable hD (hcopyτ htyvar) hwfτc
          ((allValid_of_allFrozen (hfroz hlookup)).mono
            hlive)
      have hinner : u.toBC.CopyableD D Γ Δ.toBC :=
        BC.Subtype.copyableD hD (htype.mono hle) (hwfInner.weak hD).toBCWF hcopyD
      simpa [PathElem.derefCount] using ih hinner ⟨Α, hwfInner⟩ hal
  | @derefBox v v' v₀ projs Pi hv hQ _ _ =>
      /- `Read-DerefBox`: `toBC`'s box case gives a `box`, which is not `CopyableD`. -/
      intro hcp _ _
      subst hv
      simp [Value.toBC, BC.Ty.CopyableD] at hcp
  | @derefMutBorrow v v' ℓ α₀ α τ_p_0 τ_p v_c projs Pi hv hQ _ _ =>
      intro hcp _ _
      subst hv
      simp [Value.toBC, BC.Ty.CopyableD] at hcp
  | pinnedMutBorrow hv hQ _ _ =>
      intro hcp _ _
      subst hv
      simp [Value.toBC, BC.Ty.CopyableD] at hcp
  | @cyclicMutBorrow v v' v_c ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c projs Pi hv hQ _ _ =>
      /- `Read-CyclicMutableBorrow`: `toBC`'s CMB case gives a mutable
         borrow, which is not `CopyableD`. This is the only *counted* step by
         which a cyclic mutable loan can be reached at all. -/
      intro hcp _ _
      subst hv
      simp [Value.toBC, BC.Ty.CopyableD] at hcp
  | @virtualMutLoan v v' u α₀ a τ_f τ_seq projs Pi hv hQ _ ih =>
      /- `Read-VirtualMutableLoan`: `.loan` is uncounted. The `mut_loan` clause of `CopyableD`
         makes the current lifetime `a` dead in `Γ`, hence the initial one (`α₀ ≤ a`), so the
         content's typing in `kill(Γw, α₀)` lowers to `Γ`, below the copyable latest view. -/
      intro hcp hwf hal
      subst hv; subst hQ
      obtain ⟨Α, hwf⟩ := hwf
      simp only [Value.toBC, BC.Ty.CopyableD] at hcp
      have hda : BC.LftDead Γ (some a) := dead_of_ofOpt (β := some _) hcp.1
      have hd₀ : BC.LftDead Γ (some α₀) := hda.leDead (hle.lftLe hwf.2.1)
      have hty : BC.Subtype D Δ.toBC Γ Α u.toBC τ_f :=
        hwf.2.2.1.mono ((hle.kill _).trans (BC.Ctx.Le.kill_dead hd₀))
      have hlat : BC.Subtype D Δ.toBC Γ Α τ_f (latestFuture τ_f τ_seq) :=
        (subtypeSequence.mem_subtype hwf.2.2.2.1 (latestFuture_mem τ_f τ_seq)).mono hle
      have hinner : u.toBC.CopyableD D Γ Δ.toBC :=
        BC.Subtype.copyableD hD (BC.Subtype.trans hty hlat) (hwf.1.weak hD).toBCWF hcp.2
      simpa [PathElem.derefCount] using ih hinner ⟨Α, hwf.1⟩ hal.2.2.1
  | @fakeMutLoan v v' u α projs Pi hv hQ _ ih =>
      /- `Read-FakeMutableLoan`: `.loan` is uncounted; recurse on the second
         conjunct of the `mut_loan` clause. -/
      intro hcp hwf hal
      subst hv; subst hQ
      simp only [Value.toBC, BC.Ty.CopyableD] at hcp
      obtain ⟨Α, hwf⟩ := hwf
      simp only [Value.WellFormed] at hwf
      simpa [PathElem.derefCount] using ih hcp.2 ⟨Α, hwf⟩ hal.2
  | @bot v v' u τ projs Pi hv hQ _ _ =>
      intro hcp _ _
      subst hv
      simp [Value.toBC, BC.Ty.CopyableD] at hcp
  | @deadMutBorrow v v' u α τ_p_0 τ_p τ_c_0 τ_c projs Pi hv hQ _ _ =>
      intro hcp _ _
      subst hv
      simp [Value.toBC, BC.Ty.CopyableD] at hcp
  | @deadShrBorrow v v' u α τ₀ τ projs Pi hv hQ _ _ =>
      /- A copyable shared borrow is not dead, while a dead shared borrow is. -/
      intro hcp hwf _
      subst hv
      obtain ⟨Α, hwf⟩ := hwf
      simp only [Value.toBC, BC.Ty.CopyableD, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at hcp
      obtain ⟨a, rfl, hnd⟩ := hcp
      exact (hnd (hle.lftDead hwf.1)).elim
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
          simp only [Value.toBC, BC.Ty.CopyableD] at hcp
          simpa [PathElem.derefCount] using ih hcp.2 ⟨insert α Α, hwf.2⟩ hal.2
  | @fieldTuple v v' v_i vs i projs Pi hv hlook hQ _ ih =>
      /- `Read-Field-Tuple`: `.field i` is uncounted. -/
      intro hcp hwf hal
      subst hv; subst hQ
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlook
      simp only [Value.toBC, BC.Ty.CopyableD] at hcp
      have hcompD :=
        BC.Tys.CopyableD_get hcp i (by simpa using hi)
      rw [List.getElem_map] at hcompD
      subst hget
      obtain ⟨Α, hwf⟩ := hwf
      simpa [PathElem.derefCount] using
        ih hcompD ⟨Α, Values.WellFormed.get hwf i hi⟩
          (Values.AllValidLifetimes.get hal i hi)
  | @fieldAdt v v' υ_f T n cons αs τs υs ηs ζ φ f projs Pi hv hlook hQ _ ih =>
      /- `Read-Field-Adt`: `.field f` is uncounted, and the field is below a
         copyable type — one of its own fields' views if the ADT is unfolded, an
         instantiated declared field if it is folded. -/
      intro hcp hwf hal
      subst hv; subst hQ
      obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hlook
      subst hget
      obtain ⟨Α, hwf⟩ := hwf
      have hwfF : υs[f].WellFormed D Δ Γw Α true :=
        Values.WellFormed.get hwf.adt_values f hf
      have halF : υs[f].AllValidLifetimes Γw :=
        hal.read (.fieldAdt rfl (List.getElem?_eq_getElem hf) rfl (.base rfl rfl))
      obtain ⟨T_d, hd, hcons, -, -, -, -, hnc, hlen, -, htyped, -, -⟩ := hwf
      have hbelow : υs[f].toBC.CopyableBelow D Γ Δ.toBC := by
        cases cons with
        | true =>
            simp only [Value.toBC, BC.Ty.CopyableD] at hcp
            exact hcp _ (List.mem_map_of_mem (List.getElem_mem hf))
        | false =>
            cases αs with
            | none => exact absurd (hcons.mpr rfl) (by simp)
            | some hdr =>
                obtain ⟨αs, θ₀⟩ := hdr
                simp only [Value.toBC, BC.Ty.CopyableD] at hcp
                obtain ⟨T_d', αs₀, hd', hαs, hfieldsD⟩ := hcp
                rw [coe_list_ofOpt] at hαs
                obtain rfl := hd.unique hd'
                obtain rfl : αs = αs₀ := List.map_injective_iff.mpr
                  (fun _ _ h => BC.LftVar.ofOpt_inj.mp h) hαs
                obtain rfl : ηs = [] := List.eq_nil_of_length_eq_zero
                  (by simpa [hfieldsD.1 n] using (hnc rfl).1)
                have e : T_d.fieldTypesExists n αs τs [] = T_d.fieldTypes n αs τs :=
                  BC.TypeDecl.fieldTypesExists_replicate_none T_d n αs τs 0
                simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some,
                  List.map_nil, e] at hlen htyped
                cases ζ with
                | some β => exact absurd rfl ((hnc rfl).2.2 (by simp))
                | none =>
                have hty : HasType D Δ Γ Α υs[f] (T_d.fieldTypes n αs τs)[f] :=
                  (htyped trivial f hf (by omega)).mono hle
                exact BC.Ty.CopyableBelow.of_sharedSubtype (hty : BC.Subtype ..).toShared
                  (hfieldsD.2 n _ (List.getElem_mem _))
      simpa [PathElem.derefCount] using
        ih (hbelow.copyableD hD (hwfF.weak hD).toBCWF) ⟨Α, hwfF⟩ halF
  | @fieldVariants v v' υ_f T n τs υs V f projs Pi hv hlook hQ _ ih =>
      /- `Read-Field-Variants`: `.field f` is uncounted, and the field's view is a field
         of the actual variant of the set of variants, below a copyable type. -/
      intro hcp hwf hal
      subst hv; subst hQ
      obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hlook
      subst hget
      obtain ⟨Α, hwf⟩ := hwf
      have hwfF := Values.WellFormed.get hwf.2.2 f hf
      have halF : υs[f].AllValidLifetimes Γw :=
        hal.read (.fieldVariants rfl (List.getElem?_eq_getElem hf) rfl (.base rfl rfl))
      obtain ⟨-, ⟨T_d, hd, hn, hbc, -⟩, -⟩ := hwf
      obtain ⟨-, ⟨T_d', hd', -, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hbc.toL
      obtain rfl := hd.unique hd'
      rw [List.length_set] at hlenV
      have hnV : n < V.length := hlenV ▸ hn
      have hmem : some (υs.map Value.toBC) ∈ V.set n (some (υs.map Value.toBC)) :=
        List.mem_iff_getElem.mpr ⟨n, by simpa only [List.length_set] using hnV, by simp⟩
      simp only [Value.toBC, BC.Ty.CopyableD] at hcp
      have hbelow : υs[f].toBC.CopyableBelow D Γ Δ.toBC :=
        hcp _ hmem _ (List.mem_map_of_mem (List.getElem_mem hf))
      simpa [PathElem.derefCount] using
        ih (hbelow.copyableD hD (hwfF.weak hD).toBCWF) ⟨Α, hwfF⟩ halF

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
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hread : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ (π_b : Path) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty) (v_c : Value)
      (Q : PathElems),
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
      Read v_c Q (.cyclicMutLoan vis ℓ Α_c α τ_f τs) ∧
      HasType D Δ (Env.hctx Γ Ω) ∅ v_c τ_f := by
  obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, hprefix⟩ := hclosed.1 hread
  obtain ⟨π_t, β_t, τ_pt_0, τ_pt, τ_ct_0, τ_ct, v_t, hborrow_t, hty⟩ := hwf.cmlToCmbH hread
  have hπ : π_t = π_b := hwf.borrowUnique hborrow hborrow_t rfl rfl
  rw [hπ] at hborrow_t
  have hvalue : Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c
      = .cyclicMutBorrow ℓ Α_c β_t τ_pt_0 τ_pt τ_ct_0 τ_ct v_t :=
    EnvRead.det hborrow hborrow_t
  injection hvalue with _ _ _ _ _ _ _ hv_c
  rw [← hv_c] at hty
  obtain ⟨Q, hQ⟩ := hprefix.2
  refine ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, Q, hborrow, ?_, hty⟩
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

/-! ## The two replacement obligations

Both are the same five steps. The `latestFuture` view is `CopyableD` because
`BC.Copy` consumes it; that transports down to the retained value's own BC type,
`noIndirection_of_copyableD` turns it into `PathElems.derefCount Q = 0`, and
`BorrowDep-Loan` plus `Env.BorrowDepAcyclic` refute that. -/

/-- The hidden view of a cyclic mutable loan is never relaxed-copyable.

    This is the obligation of a copy at a value's *own* BC type: there
    `toBC`'s hidden-CML case exposes `latestFuture τ_f τs` as that type, and the
    surrounding copy derivation makes it relaxed-copyable. -/
theorem hiddenView_not_copyableD {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ρ : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hread : EnvRead Ω ρ (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hcpD : (latestFuture τ_f τs).CopyableD D (Env.hctx Γ Ω) Δ.toBC) : False := by
  have hD := hwf.declsWf
  -- the partner borrow, and the route from its retained value to the loan
  obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, Q, hborrow, hinside, hty⟩ :=
    hwf.cyclicMutLoan_route hclosed hread
  have hsubVc : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_f := hty
  -- transport it down to the retained value's own BC type
  obtain ⟨Α_l, hwfLoan⟩ := hwf.wellFormed_of_envRead_hctx hread
  simp only [Value.WellFormed] at hwfLoan
  have hsubτ : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α_l τ_f (latestFuture τ_f τs) :=
    subtypeSequence.mem_subtype hwfLoan.2.2.1 (latestFuture_mem τ_f τs)
  have hreadC : EnvRead Ω (π_b ++ [PathElem.cycle]) v_c :=
    hborrow.append
      (Read.cyclicMutBorrow (v := Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)
        rfl rfl (Read.base rfl rfl))
  obtain ⟨Α_c', hwfC⟩ := hwf.wellFormed_of_envRead_hctx hreadC
  have hcpVc : v_c.toBC.CopyableD D (Env.hctx Γ Ω) Δ.toBC :=
    BC.Subtype.copyableD hD (BC.Subtype.trans hsubVc.of_empty_alpha hsubτ)
      (hwfC.weak hD).toBCWF hcpD
  -- so the retained value has nothing behind an indirection
  have hzero : PathElems.derefCount Q = 0 :=
    noIndirection_of_copyableD hD (BC.Ctx.Le.refl _) (fun _ h => h)
      (fun α h => (Env.hctx_live_mem_iff Γ Ω α).2 (Or.inl h))
      (fun h => hwf.tyVarsWf.frozen h)
      hinside hcpVc ⟨Α_c', hwfC⟩
      (Value.AllValidLifetimes.hctx_iff.mpr (hwf.allLive_of_envRead hreadC))
  -- but the counted invariant forces at least one
  exact absurd (hacyc (BorrowDep.loan hborrow rfl hinside rfl)) (by simp [hzero])

/-- The latest future view of a well-formed cyclic mutable loan is well formed
    and has valid lifetimes. -/
private theorem cyclicMutLoan_latestFuture {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ρ : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hread : EnvRead Ω ρ (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    (latestFuture τ_f τs).WellFormed D Δ.toBC ∧
      BC.Ty.ValidLifetimes (Γ.extend Ω.hidden []) (latestFuture τ_f τs) := by
  have halLoan := hwf.allLive_of_envRead hread
  obtain ⟨_, hwfLoan⟩ := hwf.wellFormed_of_envRead_hctx hread
  simp only [Value.WellFormed] at hwfLoan
  simp only [Value.AllValidLifetimes] at halLoan
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with h | h
  · rw [h]
    exact ⟨hwfLoan.2.2.2.1, halLoan.2.2.1⟩
  · exact ⟨hwfLoan.2.2.2.2 _ h, halLoan.2.2.2 _ h⟩

/-- The shared view of a cyclic mutable loan is never relaxed-copyable.

    This is the `Value.sharedCopyFrozen` obligation, arriving through
    `SharedSubtype-CyclicMutableLoan`, whose premise is a `BC.SharedSubtype`
    from `mut_loan β τ_view`. `BC.SharedSubtype.copyableD` transports
    `CopyableD` across it, and the `mut_loan` clause of `BC.Ty.CopyableD`
    hands back the view itself. The hidden lifetimes are live in `Γ` (the callers work in
    `Γ ∪ {hidden(Ω), ∅}`), so the lifetimes dead in `Γ` stay dead for the retained value. -/
theorem sharedView_not_copyableD_le {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ρ : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {β : Option Lifetime}
    {τ_f τ τ_view : BC.Ty} {τs : List BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhid : ∀ x ∈ Ω.hidden, x ∈ Γ.live)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hread : EnvRead Ω ρ (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hmem : τ_view ∈ τ_f :: τs)
    (hshared : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) τ)
    (hcpD : τ.CopyableD D Γ Δ.toBC) : False := by
  obtain ⟨π_b, β_b, τ_p_0, τ_p, τ_c_0, τ_c, v_c, Q, hborrow, hinside, hty⟩ :=
    hwf.cyclicMutLoan_route hclosed hread
  have hD := hwf.declsWf
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) Γ := hcl
  obtain ⟨Α_l, hwfLoan⟩ := hwf.wellFormed_of_envRead_hctx hread
  simp only [Value.WellFormed] at hwfLoan
  have hwView : τ_view.WellFormed D Δ.toBC := by
    rcases List.mem_cons.mp hmem with h | h
    · exact h ▸ hwfLoan.2.2.2.1
    · exact hwfLoan.2.2.2.2 _ h
  have hcpView : τ_view.CopyableD D Γ Δ.toBC := by
    have h := BC.SharedSubtype.copyableD hD hshared
      (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwView, lftVar_LC_bind _ _⟩) hcpD
    simp only [BC.Ty.CopyableD] at h
    exact h.2
  have hreadC : EnvRead Ω (π_b ++ [PathElem.cycle]) v_c :=
    hborrow.append
      (Read.cyclicMutBorrow (v := Value.cyclicMutBorrow ℓ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c)
        rfl rfl (Read.base rfl rfl))
  obtain ⟨Α_c', hwfC⟩ := hwf.wellFormed_of_envRead_hctx hreadC
  have hcpVc : v_c.toBC.CopyableD D Γ Δ.toBC :=
    BC.Subtype.copyableD hD
      (BC.Subtype.trans (hty.mono hle).of_empty_alpha
        ((subtypeSequence.mem_subtype hwfLoan.2.2.1 hmem).mono hle))
      (hwfC.weak hD).toBCWF hcpView
  have hdeadRes : ∀ a, BC.LftDead Γ a → BC.LftDead (Env.hctx Γ Ω) a := by
    intro a h
    cases h with
    | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
    | dead hdeq hn => cases hdeq; exact .dead rfl fun hl => hn (((Env.hctx_live_mem_iff Γ Ω _).1 hl).elim id (hhid _))
  have hzero : PathElems.derefCount Q = 0 :=
    noIndirection_of_copyableD hD hle hdeadRes (fun _ h => h)
      (fun h => hwf.tyVarsWf.frozen h)
      hinside hcpVc ⟨Α_c', hwfC⟩
      (Value.AllValidLifetimes.hctx_iff.mpr (hwf.allLive_of_envRead hreadC))
  exact absurd (hacyc (BorrowDep.loan hborrow rfl hinside rfl)) (by simp [hzero])

/-- The shared view of a cyclic mutable loan is never relaxed-copyable, in `Env.hctx Γ Ω`.
    (`sharedView_not_copyableD_le` with the reasoning context `Env.hctx Γ Ω` itself.)

    This is the `Value.sharedCopyFrozen` obligation, arriving through
    `SharedSubtype-CyclicMutableLoan`, whose premise is a `BC.SharedSubtype`
    from `mut_loan β τ_view`. `BC.SharedSubtype.copyableD` transports
    `CopyableD` across it, and the `mut_loan` clause of `BC.Ty.CopyableD`
    hands back the view itself. The hidden lifetimes are live in `Γ` (the callers work in
    `Γ ∪ {hidden(Ω), ∅}`), so the lifetimes dead in `Γ` stay dead for the retained value. -/
theorem sharedView_not_copyableD_hctx {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ρ : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {β : Option Lifetime}
    {τ_f τ τ_view : BC.Ty} {τs : List BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hread : EnvRead Ω ρ (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hmem : τ_view ∈ τ_f :: τs)
    (hshared : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) (.mutLoan β τ_view) τ)
    (hcpD : τ.CopyableD D (Env.hctx Γ Ω) Δ.toBC) : False := by
  obtain ⟨π_b, β_b, τ_p_0, τ_p, τ_c_0, τ_c, v_c, Q, hborrow, hinside, hty⟩ :=
    hwf.cyclicMutLoan_route hclosed hread
  have hD := hwf.declsWf
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω) := BC.Ctx.Le.refl _
  obtain ⟨Α_l, hwfLoan⟩ := hwf.wellFormed_of_envRead_hctx hread
  simp only [Value.WellFormed] at hwfLoan
  have hwView : τ_view.WellFormed D Δ.toBC := by
    rcases List.mem_cons.mp hmem with h | h
    · exact h ▸ hwfLoan.2.2.2.1
    · exact hwfLoan.2.2.2.2 _ h
  have hcpView : τ_view.CopyableD D (Env.hctx Γ Ω) Δ.toBC := by
    have h := BC.SharedSubtype.copyableD hD hshared
      (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwView, lftVar_LC_bind _ _⟩) hcpD
    simp only [BC.Ty.CopyableD] at h
    exact h.2
  have hreadC : EnvRead Ω (π_b ++ [PathElem.cycle]) v_c :=
    hborrow.append
      (Read.cyclicMutBorrow (v := Value.cyclicMutBorrow ℓ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c)
        rfl rfl (Read.base rfl rfl))
  obtain ⟨Α_c', hwfC⟩ := hwf.wellFormed_of_envRead_hctx hreadC
  have hcpVc : v_c.toBC.CopyableD D (Env.hctx Γ Ω) Δ.toBC :=
    BC.Subtype.copyableD hD
      (BC.Subtype.trans (hty.mono hle).of_empty_alpha
        ((subtypeSequence.mem_subtype hwfLoan.2.2.1 hmem).mono hle))
      (hwfC.weak hD).toBCWF hcpView
  have hdeadRes : ∀ a, BC.LftDead (Env.hctx Γ Ω) a → BC.LftDead (Env.hctx Γ Ω) a :=
    fun _ h => h
  have hzero : PathElems.derefCount Q = 0 :=
    noIndirection_of_copyableD hD hle hdeadRes (fun _ h => h)
      (fun h => BC.Ty.AllFrozen.mono (Env.frozen_subset_hctx Γ Ω) (hwf.tyVarsWf.frozen h))
      hinside hcpVc ⟨Α_c', hwfC⟩
      (Value.AllValidLifetimes.hctx_iff.mpr (hwf.allLive_of_envRead hreadC))
  exact absurd (hacyc (BorrowDep.loan hborrow rfl hinside rfl)) (by simp [hzero])

/-- `sharedView_not_copyableD_hctx` for `BC.Copyable`. -/
theorem sharedView_not_copyable_hctx {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ρ : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {β : Option Lifetime}
    {τ_f τ τ_view : BC.Ty} {τs : List BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hread : EnvRead Ω ρ (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hmem : τ_view ∈ τ_f :: τs)
    (hshared : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) (.mutLoan β τ_view) τ)
    (hwτ : τ.WellFormed D Δ.toBC)
    (halτ : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) τ)
    (hcopyable : BC.Copyable D Δ.toBC τ) : False :=
  sharedView_not_copyableD_hctx hwf hclosed hacyc hread hmem hshared
    (BC.Ty.CopyableD.of_copyable hwf.declsWf hcopyable hwτ halτ)

/-- The shared view of a cyclic mutable loan is never `BC.Copyable`, in a context `Γ` that
    `Env.hctx Γ Ω` derives. -/
theorem sharedView_not_copyable_le {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ρ : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {β : Option Lifetime}
    {τ_f τ τ_view : BC.Ty} {τs : List BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhid : ∀ x ∈ Ω.hidden, x ∈ Γ.live)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hread : EnvRead Ω ρ (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hmem : τ_view ∈ τ_f :: τs)
    (hshared : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) τ)
    (hwτ : τ.WellFormed D Δ.toBC)
    (halτ : BC.Ty.ValidLifetimes Γ τ)
    (hcopyable : BC.Copyable D Δ.toBC τ) : False :=
  sharedView_not_copyableD_le hwf hhid hcl hclosed hacyc hread hmem hshared
    (BC.Ty.CopyableD.of_copyable hwf.declsWf hcopyable hwτ halτ)

/-- The hidden-loan alternatives of the `ToBC` inversions, refuted together at a
    node whose BC view is relaxed-copyable: a hidden concrete mutable loan by the
    dead/live clash on its current lifetime, a hidden *cyclic* one — whose
    lifetime is optional, so that clash is unavailable — by
    `hiddenView_not_copyableD`. -/
theorem hiddenLoan_absurd_copyableD {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {π : Path} {v : Value} {τ : BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hread : EnvRead Ω π v)
    (hcpD : τ.CopyableD D (Env.hctx Γ Ω) Δ.toBC)
    (h : v.HiddenMutLoan τ ∨ v.HiddenCyclicMutLoan τ) : False := by
  rcases h with hhid | hcyc
  · obtain ⟨_, hwfv⟩ := hwf.wellFormed_of_envRead_hctx hread
    exact hhid.absurd hwfv (Value.AllValidLifetimes.hctx_iff.mpr (hwf.allLive_of_envRead hread))
  · obtain ⟨ℓ, Α_c, α, τ_f, τs, rfl, hτ⟩ := hcyc
    exact hiddenView_not_copyableD hwf hclosed hacyc hread (by rw [hτ]; exact hcpD)

/-- `hiddenLoan_absurd_copyableD` at a copyable node.

    This is the replacement for `hiddenLoan_absurd`'s cycle-free-path argument,
    which rested on the false `access_shared_cycleFreeRead`. -/
theorem hiddenLoan_absurd_copyable {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {π : Path} {v : Value} {τ : BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hread : EnvRead Ω π v)
    (hcopyable : BC.Copyable D Δ.toBC τ)
    (h : v.HiddenMutLoan τ ∨ v.HiddenCyclicMutLoan τ) : False := by
  rcases h with hhid | hcyc
  · obtain ⟨_, hwfv⟩ := hwf.wellFormed_of_envRead_hctx hread
    exact hhid.absurd hwfv (Value.AllValidLifetimes.hctx_iff.mpr (hwf.allLive_of_envRead hread))
  · obtain ⟨ℓ, Α_c, α, τ_f, τs, rfl, hτ⟩ := hcyc
    obtain ⟨hwτ, halτ⟩ := cyclicMutLoan_latestFuture hwf hread
    exact hiddenView_not_copyableD hwf hclosed hacyc hread
      (BC.Ty.CopyableD.of_copyable hwf.declsWf (by rw [hτ]; exact hcopyable) hwτ
        (halτ.mono_on fun a _ hl => Env.extend_live_subset_hctx Γ Ω a hl))

end BorrowCheck.LLBCA

end
