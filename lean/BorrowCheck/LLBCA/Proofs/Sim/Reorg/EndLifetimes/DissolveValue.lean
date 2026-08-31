module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preserve

@[expose] public section

/-!
# `Value.dissolveAt` — the rewriting performed by `ReorgEnd-CyclicMutableBorrow`

`Value.dissolveAt ℓ₀ v_f` is the *total* rewriting the cycle-dissolution step
performs on values: the cyclic mutable loan named `ℓ₀` becomes the restored
value `v_f` (wrapped in a fake mutable loan when the loan was visible), the
cyclic mutable borrow named `ℓ₀` becomes the dead mutable borrow the rule
writes, and everywhere else the rewriting is the structural identity.

Unlike `Value.SharedTransform`, which relates two *arbitrary* values, this is a
function; that is what lets the dissolve's shared layer invert it at every
constructor `PlaceEval` acts on.

**Application order.**  Always apply `Value.dissolveAt ℓ₀ v_f v` explicitly.
Dot notation `v.dissolveAt ℓ₀ v_f` inserts `v` at `v_f`, the first explicit
`Value`-typed argument, and structural recursion then fails.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ## 1 — the rewriting function -/

mutual
/-- The value rewriting of `ReorgEnd-CyclicMutableBorrow`, at the loan
    identifier `ℓ₀`, with `v_f` the restored value written back at the loan. -/
noncomputable def Value.dissolveAt (ℓ₀ : LoanId) (v_f : Value) : Value → Value
  | .lit l => .lit l
  | .var s v => .var s (Value.dissolveAt ℓ₀ v_f v)
  | .tuple vs => .tuple (Values.dissolveAt ℓ₀ v_f vs)
  | .mutLoan vis ℓ α₀ α τ_f τs => .mutLoan vis ℓ α₀ α τ_f τs
  | .mutBorrow ℓ α₀ α τ_p v =>
      .mutBorrow ℓ α₀ α τ_p (Value.dissolveAt ℓ₀ v_f v)
  | .deadMutBorrow α τ_p τ_c none => .deadMutBorrow α τ_p τ_c none
  | .deadMutBorrow α τ_p τ_c (some v) =>
      .deadMutBorrow α τ_p τ_c (some (Value.dissolveAt ℓ₀ v_f v))
  | .cyclicMutLoan vis ℓ α τ_f τs =>
      if ℓ = ℓ₀ then (if vis then .fakeMutLoan α v_f else v_f)
      else .cyclicMutLoan vis ℓ α τ_f τs
  | .cyclicMutBorrow ℓ β τ_p τ_c v =>
      if ℓ = ℓ₀ then .deadMutBorrow none τ_p τ_c none
      else .cyclicMutBorrow ℓ β τ_p τ_c (Value.dissolveAt ℓ₀ v_f v)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α (Value.dissolveAt ℓ₀ v_f v) τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α (Value.dissolveAt ℓ₀ v_f v)
  | .shrLoan ℓ α v => .shrLoan ℓ α (Value.dissolveAt ℓ₀ v_f v)
  | .shrBorrow ℓ P α₀ τ₀ α τ => .shrBorrow ℓ P α₀ τ₀ α τ
  | .deadShrBorrow α τ none => .deadShrBorrow α τ none
  | .deadShrBorrow α τ (some v) =>
      .deadShrBorrow α τ (some (Value.dissolveAt ℓ₀ v_f v))
  | .box v => .box (Value.dissolveAt ℓ₀ v_f v)
  | .adt T n? cons αs τs vs =>
      .adt T n? cons αs τs (Values.dissolveAt ℓ₀ v_f vs)
  | .bot none τ => .bot none τ
  | .bot (some v) τ => .bot (some (Value.dissolveAt ℓ₀ v_f v)) τ

/-- `Value.dissolveAt`, applied pointwise to the fields of a tuple or ADT. -/
noncomputable def Values.dissolveAt (ℓ₀ : LoanId) (v_f : Value) :
    List Value → List Value
  | [] => []
  | v :: vs => Value.dissolveAt ℓ₀ v_f v :: Values.dissolveAt ℓ₀ v_f vs
end

theorem Values.dissolveAt_eq_map (ℓ₀ : LoanId) (v_f : Value)
    (vs : List Value) :
    Values.dissolveAt ℓ₀ v_f vs =
      vs.map (Value.dissolveAt ℓ₀ v_f) := by
  induction vs with
  | nil => rfl
  | cons head tail ih =>
      simp only [Values.dissolveAt, List.map_cons, ih]

/-! ## 2 — the rewriting is the identity outside the dissolved pair -/

/-- Outside the dissolved pair the rewriting is the identity.

    Both premises are `Read`-shaped, and both are needed: `Value.loans` charges
    shared borrows too, so `ℓ₀ ∉ v.loans` is *not* what
    `Env.WellFormed.loanUnique` and `.borrowUnique` supply at the call site.
    Instantiated at the retained value `v_c` of the dissolved borrow, this is
    what lets the replay hand the *unchanged* `v_c` to the subtype transport. -/
theorem Value.dissolveAt_id {ℓ₀ : LoanId} {v_f v : Value}
    (hloan : ∀ {Q : PathElems} {vis : Bool} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      ¬ Read v Q (.cyclicMutLoan vis ℓ₀ α τ_f τs))
    (hborrow : ∀ {Q : PathElems} {β : Option Lifetime}
      {τ_p τ_c : BC.Value} {w : Value},
      ¬ Read v Q (.cyclicMutBorrow ℓ₀ β τ_p τ_c w)) :
    Value.dissolveAt ℓ₀ v_f v = v := by
  have key : ∀ n, ∀ {v : Value}, sizeOf v < n →
      (∀ {Q : PathElems} {vis : Bool} {α : Option Lifetime}
        {τ_f : BC.Value} {τs : List BC.Value},
        ¬ Read v Q (.cyclicMutLoan vis ℓ₀ α τ_f τs)) →
      (∀ {Q : PathElems} {β : Option Lifetime}
        {τ_p τ_c : BC.Value} {w : Value},
        ¬ Read v Q (.cyclicMutBorrow ℓ₀ β τ_p τ_c w)) →
      Value.dissolveAt ℓ₀ v_f v = v := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize hloan hborrow
        have listKey : ∀ vs : List Value,
            sizeOf (Value.tuple vs) < n + 1 →
            (∀ i (hi : i < vs.length),
              (∀ {Q : PathElems} {vis : Bool} {α : Option Lifetime}
                {τ_f : BC.Value} {τs : List BC.Value},
                ¬ Read vs[i] Q (.cyclicMutLoan vis ℓ₀ α τ_f τs)) ∧
              (∀ {Q : PathElems} {β : Option Lifetime}
                {τ_p τ_c : BC.Value} {w : Value},
                ¬ Read vs[i] Q (.cyclicMutBorrow ℓ₀ β τ_p τ_c w))) →
            Values.dissolveAt ℓ₀ v_f vs = vs := by
          intro vs
          induction vs with
          | nil => intro _ _; rfl
          | cons v vs ihTail =>
              intro hsizeList hcomponents
              have hhead := hcomponents 0 (by simp)
              simp only [Values.dissolveAt, List.cons.injEq]
              refine ⟨ih (by simp at hsizeList; omega)
                  hhead.1 hhead.2, ?_⟩
              refine ihTail (by simp at hsizeList ⊢; omega)
                (fun i hi => ?_)
              have htail := hcomponents (i + 1) (by simpa using hi)
              rw [List.getElem_cons_succ] at htail
              exact htail
        cases v with
        | lit _ => rfl
        | var name inner =>
            simp only [Value.dissolveAt, Value.var.injEq, true_and]
            exact ih (by simp at hsize ⊢; omega)
              (fun hread => hloan (.var rfl rfl hread))
              (fun hread => hborrow (.var rfl rfl hread))
        | tuple vs =>
            simp only [Value.dissolveAt, Value.tuple.injEq]
            exact listKey vs (by simp at hsize ⊢; omega)
              (fun i hi =>
                ⟨fun hread =>
                    hloan (.fieldTuple rfl
                      (List.getElem?_eq_getElem hi) rfl hread),
                  fun hread =>
                    hborrow (.fieldTuple rfl
                      (List.getElem?_eq_getElem hi) rfl hread)⟩)
        | mutLoan => rfl
        | mutBorrow ℓ α₀ α τ_p inner =>
            simp only [Value.dissolveAt, Value.mutBorrow.injEq,
              true_and]
            exact ih (by simp at hsize ⊢; omega)
              (fun hread => hloan (.derefMutBorrow rfl rfl hread))
              (fun hread => hborrow (.derefMutBorrow rfl rfl hread))
        | deadMutBorrow α τ_p τ_c inner =>
            cases inner with
            | none => rfl
            | some inner =>
                simp only [Value.dissolveAt, Value.deadMutBorrow.injEq,
                  Option.some.injEq, true_and]
                exact ih (by simp at hsize ⊢; omega)
                  (fun hread => hloan (.deadMutBorrow rfl rfl hread))
                  (fun hread => hborrow (.deadMutBorrow rfl rfl hread))
        | cyclicMutLoan vis ℓ α τ_f τs =>
            have hne : ℓ ≠ ℓ₀ := by
              intro heq
              subst heq
              exact hloan (Q := []) (.base rfl rfl)
            simp only [Value.dissolveAt, hne, ↓reduceIte]
        | cyclicMutBorrow ℓ β τ_p τ_c inner =>
            have hne : ℓ ≠ ℓ₀ := by
              intro heq
              subst heq
              exact hborrow (Q := []) (.base rfl rfl)
            simp only [Value.dissolveAt, hne, ↓reduceIte,
              Value.cyclicMutBorrow.injEq, true_and]
            exact ih (by simp at hsize ⊢; omega)
              (fun hread => hloan (.cyclicMutBorrow rfl rfl hread))
              (fun hread => hborrow (.cyclicMutBorrow rfl rfl hread))
        | virtualMutLoan α₀ α inner τ_f τs =>
            simp only [Value.dissolveAt, Value.virtualMutLoan.injEq,
              true_and, and_true]
            exact ih (by simp at hsize ⊢; omega)
              (fun hread => hloan (.virtualMutLoan rfl rfl hread))
              (fun hread => hborrow (.virtualMutLoan rfl rfl hread))
        | fakeMutLoan α inner =>
            simp only [Value.dissolveAt, Value.fakeMutLoan.injEq,
              true_and]
            exact ih (by simp at hsize ⊢; omega)
              (fun hread => hloan (.fakeMutLoan rfl rfl hread))
              (fun hread => hborrow (.fakeMutLoan rfl rfl hread))
        | shrLoan ℓ α inner =>
            simp only [Value.dissolveAt, Value.shrLoan.injEq,
              true_and]
            exact ih (by simp at hsize ⊢; omega)
              (fun hread => hloan (.shrLoan rfl rfl hread))
              (fun hread => hborrow (.shrLoan rfl rfl hread))
        | shrBorrow => rfl
        | deadShrBorrow α τ inner =>
            cases inner with
            | none => rfl
            | some inner =>
                simp only [Value.dissolveAt, Value.deadShrBorrow.injEq,
                  Option.some.injEq, true_and]
                exact ih (by simp at hsize ⊢; omega)
                  (fun hread => hloan (.deadShrBorrow rfl rfl hread))
                  (fun hread => hborrow (.deadShrBorrow rfl rfl hread))
        | box inner =>
            simp only [Value.dissolveAt, Value.box.injEq]
            exact ih (by simp at hsize ⊢; omega)
              (fun hread => hloan (.derefBox rfl rfl hread))
              (fun hread => hborrow (.derefBox rfl rfl hread))
        | adt T n? cons αs τs vs =>
            simp only [Value.dissolveAt, Value.adt.injEq, true_and]
            exact listKey vs (by simp at hsize ⊢; omega)
              (fun i hi =>
                ⟨fun hread =>
                    hloan (.fieldAdt rfl
                      (List.getElem?_eq_getElem hi) rfl hread),
                  fun hread =>
                    hborrow (.fieldAdt rfl
                      (List.getElem?_eq_getElem hi) rfl hread)⟩)
        | bot inner τ =>
            cases inner with
            | none => rfl
            | some inner =>
                simp only [Value.dissolveAt, Value.bot.injEq,
                  Option.some.injEq, and_true]
                exact ih (by simp at hsize ⊢; omega)
                  (fun hread => hloan (.bot rfl rfl hread))
                  (fun hread => hborrow (.bot rfl rfl hread))
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hloan hborrow

/-! ## 3 — the dissolve data

What `ReorgEnd-CyclicMutableBorrow` knows about the value it writes back at the
dissolved loan. Every field is supplied by `RestoredSequence`
(`Restore.lean`), except `restoredFrozen`, which is the `hnewFrozen` premise the
existing write-preservation machinery (`EnvWrite.endWrite_preserves`) demands
of every reorganization write. -/

/-- The data of one dissolution, as seen by a single value. -/
structure Value.DissolveData (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Λ : Finset LoanId) (ℓ₀ : LoanId) (τ_f : BC.Value)
    (τs : List BC.Value) (v_c v_f : Value) : Prop where
  /-- The retained value of the dissolved cyclic mutable borrow. -/
  retainedWf : v_c.WellFormed D Δ Γ
  /-- The value written back at the dissolved cyclic mutable loan. -/
  restoredWf : v_f.WellFormed D Δ Γ
  /-- `ReorgEnd-CyclicMutableBorrow`'s fifth premise. -/
  sequence : subtypedValSequence D Δ Γ Λ v_c (τ_f :: τs) v_f
  /-- The restored value realizes the loan's latest future view, so the BC image
      at the loan does not move at all. -/
  restoredToBC : ToBC v_f (latestFuture τ_f τs)
  /-- The `hnewFrozen` obligation of the write at the loan. Unlike the
      give-back's, it is *not* vacuous: an ordinary mutable loan carries a fixed
      lifetime `α₀ ∈ Alpha`, which is dead and therefore never frozen, whereas a
      cyclic mutable loan has no fixed lifetime and a *visible* one may have a
      live, frozen current lifetime. -/
  restoredFrozen : ∀ {vis : Bool} {α : Option Lifetime},
    (Value.cyclicMutLoan vis ℓ₀ α τ_f τs).Frozen Γ →
    (if vis then Value.fakeMutLoan α v_f else v_f).Frozen Γ

/-- Every cyclic mutable loan named `ℓ₀` reachable in `v` is the dissolved one.
    At the call site this is `Env.WellFormed.loanUnique`. -/
def Value.DissolveUnique (ℓ₀ : LoanId) (τ_f : BC.Value)
    (τs : List BC.Value) (v : Value) : Prop :=
  ∀ {Q : PathElems} {vis : Bool} {α : Option Lifetime}
    {τ'_f : BC.Value} {τ's : List BC.Value},
    Read v Q (.cyclicMutLoan vis ℓ₀ α τ'_f τ's) →
    τ'_f = τ_f ∧ τ's = τs

/-! ## 4 — the rewriting preserves frozenness

A cyclic mutable *borrow* is never frozen in a well-formed value: its retained
lifetime is dead, and a frozen lifetime is live. So only the loan half has
anything to prove, and that is exactly `Value.DissolveData.restoredFrozen`. -/

private theorem Value.Frozen.dissolveAt {Γ : LftCtx} {Λ : Finset LoanId}
    {ℓ₀ : LoanId} {τ_f : BC.Value} {τs : List BC.Value} {v_c v_f : Value}
    (hΓ : LftCtxWellFormed Γ)
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f) :
    ∀ {v : Value}, v.WellFormed D Δ Γ →
      Value.DissolveUnique ℓ₀ τ_f τs v →
      v.Frozen Γ →
      (Value.dissolveAt ℓ₀ v_f v).Frozen Γ := by
  have key : ∀ n, ∀ {v : Value}, sizeOf v < n →
      v.WellFormed D Δ Γ →
      Value.DissolveUnique ℓ₀ τ_f τs v →
      v.Frozen Γ →
      (Value.dissolveAt ℓ₀ v_f v).Frozen Γ := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize hwf hunique hfrozen
        have listKey : ∀ vs : List Value,
            sizeOf (Value.tuple vs) < n + 1 →
            (∀ i (hi : i < vs.length),
              vs[i].WellFormed D Δ Γ ∧
                Value.DissolveUnique ℓ₀ τ_f τs vs[i]) →
            Values.Frozen Γ vs →
            Values.Frozen Γ (Values.dissolveAt ℓ₀ v_f vs) := by
          intro vs
          induction vs with
          | nil => intro _ _ _; trivial
          | cons head tail ihTail =>
              intro hsizeList hcomponents hfrozenList
              have hhead := hcomponents 0 (by simp)
              refine ⟨ih (by simp at hsizeList; omega)
                  hhead.1 hhead.2 hfrozenList.1, ?_⟩
              refine ihTail (by simp at hsizeList ⊢; omega)
                (fun i hi => ?_) hfrozenList.2
              have htail := hcomponents (i + 1) (by simpa using hi)
              rw [List.getElem_cons_succ] at htail
              exact htail
        cases v with
        | lit _ => exact hfrozen
        | var name inner =>
            obtain ⟨_, _, hinnerWf, _⟩ := hwf
            simp only [Value.dissolveAt, Value.Frozen] at hfrozen ⊢
            exact ih
              (by simp only [Value.var.sizeOf_spec] at hsize; omega)
              hinnerWf
              (fun hread => hunique (.var rfl rfl hread)) hfrozen
        | tuple vs =>
            exact listKey vs (by simp at hsize ⊢; omega)
              (fun i hi =>
                ⟨Values.WellFormed.get hwf i hi,
                  fun hread =>
                    hunique (.fieldTuple rfl
                      (List.getElem?_eq_getElem hi) rfl hread)⟩)
              hfrozen
        | mutLoan => exact hfrozen
        | mutBorrow ℓ α₀ α τ_p inner =>
            exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.1,
              ih (by simp at hsize ⊢; omega) hwf.2.2.1
                (fun hread =>
                  hunique (.derefMutBorrow rfl rfl hread))
                hfrozen.2.2.2⟩
        | deadMutBorrow α τ_p τ_c inner =>
            cases inner with
            | none => exact hfrozen
            | some inner =>
                exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.1,
                  ih (by simp at hsize ⊢; omega) hwf.2.2.2.2.1
                    (fun hread =>
                      hunique (.deadMutBorrow rfl rfl hread))
                    hfrozen.2.2.2⟩
        | cyclicMutLoan vis ℓ α τ'_f τ's =>
            by_cases hℓ : ℓ = ℓ₀
            · subst hℓ
              obtain ⟨rfl, rfl⟩ := hunique (Q := []) (.base rfl rfl)
              simpa only [Value.dissolveAt, ↓reduceIte] using
                hdata.restoredFrozen hfrozen
            · simpa only [Value.dissolveAt, hℓ, ↓reduceIte] using
                hfrozen
        | cyclicMutBorrow ℓ β τ_p τ_c inner =>
            /- A cyclic mutable borrow retains a *dead* lifetime, and a frozen
               lifetime is live, so this case is vacuous. -/
            exfalso
            cases β with
            | none => exact hfrozen.1
            | some b =>
                exact hΓ.not_live_of_dead hwf.2.1 (hΓ.1 hfrozen.1)
        | virtualMutLoan α₀ α inner τ'_f τ's =>
            have hinnerWf : inner.WellFormed D Δ Γ := by
              simp only [Value.WellFormed] at hwf
              exact hwf.1
            exact ⟨hfrozen.1, hfrozen.2.1,
              ih (by simp at hsize ⊢; omega) hinnerWf
                (fun hread =>
                  hunique (.virtualMutLoan rfl rfl hread))
                hfrozen.2.2.1,
              hfrozen.2.2.2.1, hfrozen.2.2.2.2⟩
        | fakeMutLoan α inner =>
            exact ⟨hfrozen.1,
              ih (by simp at hsize ⊢; omega) hwf
                (fun hread => hunique (.fakeMutLoan rfl rfl hread))
                hfrozen.2⟩
        | shrLoan ℓ α inner =>
            exact ⟨hfrozen.1,
              ih (by simp at hsize ⊢; omega) hwf
                (fun hread => hunique (.shrLoan rfl rfl hread))
                hfrozen.2⟩
        | shrBorrow => exact hfrozen
        | deadShrBorrow α τ inner =>
            cases inner with
            | none => exact hfrozen
            | some inner =>
                exact ⟨hfrozen.1, hfrozen.2.1,
                  ih (by simp at hsize ⊢; omega) hwf.2.2.2.1
                    (fun hread =>
                      hunique (.deadShrBorrow rfl rfl hread))
                    hfrozen.2.2⟩
        | box inner =>
            simp only [Value.dissolveAt, Value.Frozen] at hfrozen ⊢
            exact ih
              (by simp only [Value.box.sizeOf_spec] at hsize; omega)
              hwf
              (fun hread => hunique (.derefBox rfl rfl hread))
              hfrozen
        | adt T n? cons αs τ's vs =>
            exact ⟨hfrozen.1, hfrozen.2.1,
              listKey vs (by simp at hsize ⊢; omega)
                (fun i hi =>
                  ⟨Values.WellFormed.get hwf.2.1 i hi,
                    fun hread =>
                      hunique (.fieldAdt rfl
                        (List.getElem?_eq_getElem hi) rfl hread)⟩)
                hfrozen.2.2⟩
        | bot inner τ =>
            cases inner with
            | none => exact hfrozen
            | some inner =>
                simp only [Value.dissolveAt, Value.Frozen] at hfrozen ⊢
                exact ih
                  (by
                    simp only [Value.bot.sizeOf_spec,
                      Option.some.sizeOf_spec] at hsize
                    omega)
                  hwf.2.2.1
                  (fun hread => hunique (.bot rfl rfl hread))
                  hfrozen
  intro v hwf hunique hfrozen
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hwf hunique hfrozen

/-! ## 5 — the structural bundle

The `placeDeref`-free part of `Value.SharedTransform`, for `Value.dissolveAt`.

It cannot be a `Value.SharedTransform`: at the dissolved cyclic mutable loan
the `placeDeref` field quantifies over *all* environments and asks for a place
evaluation of the rewritten value wherever the loan had one, and there is
none once the partner borrow is gone: `PlaceProj-CyclicMutableLoan` is the only
rule that enters a cyclic mutable loan, and it needs the partner borrow. So
none of the
`Value.SharedTransform.{var,box,tuple,adt,…}` combinators applies here and the
bundle is proved from scratch. -/

/-- Well-formedness, the backward BC subtyping, the BC shape and the shared
    views, all preserved by `Value.dissolveAt`. -/
structure Value.DissolveResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (ℓ₀ : LoanId) (v_f : Value) (source : Value) : Prop where
  wellFormed : (Value.dissolveAt ℓ₀ v_f source).WellFormed D Δ Γ
  subtypeBack : BC.Subtype D Δ.toBC Γ
    (Value.dissolveAt ℓ₀ v_f source).toBC source.toBC
  shape : (Value.dissolveAt ℓ₀ v_f source).toBC.shape = source.toBC.shape
  sharedView : ∀ {Γ' : LftCtx} {τ : BC.Value},
    BC.Ctx.Le Γ Γ' →
    SharedSubtypeVT D Δ Γ' source τ →
    SharedSubtypeVT D Δ Γ' (Value.dissolveAt ℓ₀ v_f source) τ

private theorem Values.wellFormed_of_get {Γ : LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), Value.WellFormed D Δ Γ vs[i]) :
    Values.WellFormed D Δ Γ vs := by
  induction vs with
  | nil => trivial
  | cons head tail ih =>
      refine ⟨h 0 (by simp), ih (fun i hi => ?_)⟩
      have hsucc := h (i + 1) (by simpa using hi)
      rw [List.getElem_cons_succ] at hsucc
      exact hsucc

/-- A rewriting whose BC image is a subtype of the original's preserves
    `CompatType`, because compatibility is exactly equality of BC shapes. -/
private theorem CompatType.ofSubtypeBack (hD : D.WellFormed) {Γ : LftCtx}
    {source target : Value} {σ : BC.Value}
    (hsourceWf : source.WellFormed D Δ Γ)
    (htargetWf : target.WellFormed D Δ Γ)
    (hback : BC.Subtype D Δ.toBC Γ target.toBC source.toBC)
    (hcompat : CompatType D source σ) :
    CompatType D target σ := by
  have hwfσ : BC.Value.WellFormed D Δ.toBC σ :=
    CompatType.wellFormed_target hD hsourceWf hcompat
  obtain ⟨σ_v, hto, hc⟩ := hcompat
  have hsourceShape : source.toBC.shape = σ.shape :=
    (congrArg BC.Value.shape hto.toBC_eq).trans hc.toShape
  have hshape : target.toBC.shape = source.toBC.shape :=
    (hback.toCompat hD htargetWf.toBC).toShape
  exact ⟨target.toBC,
    ToBC.total (v := target) (by consindexed),
    BC.Compat.ofShape htargetWf.toBC hwfσ
      (hshape.trans hsourceShape)⟩

/-- **W4, the mutable half of the bundle.**  `Value.dissolveAt` preserves
    well-formedness and moves the BC image *down*. -/
private theorem Value.dissolveAt_wellFormed {Γ : LftCtx} {Λ : Finset LoanId}
    {ℓ₀ : LoanId} {τ_f : BC.Value} {τs : List BC.Value} {v_c v_f : Value}
    (hD : D.WellFormed)
    (hΓ : LftCtxWellFormed Γ)
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f) :
    ∀ {v : Value}, v.WellFormed D Δ Γ →
      Value.DissolveUnique ℓ₀ τ_f τs v →
      (Value.dissolveAt ℓ₀ v_f v).WellFormed D Δ Γ ∧
        BC.Subtype D Δ.toBC Γ
          (Value.dissolveAt ℓ₀ v_f v).toBC v.toBC := by
  intro v hwf hunique
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit lv => exact ⟨hwf, .refl rfl⟩
    | var name inner =>
        obtain ⟨τ, hlookup, hinnerWf, htype, hfrozen, hwfτ⟩ := hwf
        have hinner := ih (sizeOf inner)
          (by simp only [Value.var.sizeOf_spec] at hsize; omega)
          hinnerWf (fun hread => hunique (.var rfl rfl hread)) rfl
        refine ⟨⟨τ, hlookup, hinner.1,
            HasType.ofSubtypeBack hinner.1 hinner.2 htype,
            Value.Frozen.dissolveAt hΓ hdata hinnerWf
              (fun hread => hunique (.var rfl rfl hread)) hfrozen,
            hwfτ.1, ?_⟩,
          .refl (by simp only [Value.dissolveAt, Value.toBC])⟩
        intro inside hinside
        exact Forgettable.of_toBC hD hinner.1
          (ToBC.total (v := Value.dissolveAt ℓ₀ v_f inner)
            (Value.WellFormed.consIndexed _ hinner.1))
          (BC.Subtype.forgettable_left hD hinner.1.toBC hinner.2
            ((hwfτ.2 inside hinside).toBC))
    | tuple vs =>
        have hresults : ∀ i (hi : i < vs.length),
            (Value.dissolveAt ℓ₀ v_f vs[i]).WellFormed D Δ Γ ∧
              BC.Subtype D Δ.toBC Γ
                (Value.dissolveAt ℓ₀ v_f vs[i]).toBC vs[i].toBC := by
          intro i hi
          exact ih (sizeOf vs[i]) (by
              have hlt := Value.getElem_size_lt vs i hi
              omega)
            (Values.WellFormed.get hwf i hi)
            (fun hread =>
              hunique (.fieldTuple rfl
                (List.getElem?_eq_getElem hi) rfl hread))
            rfl
        have htargetWf :
            Values.WellFormed D Δ Γ
              (vs.map (Value.dissolveAt ℓ₀ v_f)) :=
          Values.wellFormed_of_get (fun i hi => by
            have hiSource : i < vs.length := by simpa using hi
            simpa only [List.getElem_map] using
              (hresults i hiSource).1)
        refine ⟨by
            simpa only [Value.dissolveAt, Values.dissolveAt_eq_map,
              Value.WellFormed] using htargetWf, ?_⟩
        simp only [Value.dissolveAt, Values.dissolveAt_eq_map, Value.toBC]
        exact .tuple rfl rfl (by simp) (fun i hi => by
          have hiSource : i < vs.length := by simpa using hi
          simpa only [List.getElem_map] using
            (hresults i hiSource).2)
    | mutLoan vis ℓ α₀ α τ'_f τ's => exact ⟨hwf, .refl rfl⟩
    | mutBorrow ℓ α₀ α τ_p inner =>
        have hinner := ih (sizeOf inner) (by simp at hsize ⊢; omega)
          hwf.2.2.1
          (fun hread => hunique (.derefMutBorrow rfl rfl hread)) rfl
        refine ⟨⟨hwf.1,
            CompatType.ofSubtypeBack hD hwf.2.2.1 hinner.1 hinner.2
              hwf.2.1,
            hinner.1, hwf.2.2.2⟩, ?_⟩
        simpa only [Value.dissolveAt, Value.toBC] using
          BC.Subtype.mutBorrow rfl rfl (.refl rfl) (.refl rfl) hinner.2
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none => exact ⟨hwf, .refl rfl⟩
        | some inner =>
            have hinner := ih (sizeOf inner) (by simp at hsize ⊢; omega)
              hwf.2.2.2.2.1
              (fun hread => hunique (.deadMutBorrow rfl rfl hread)) rfl
            have hforget :
                Forgettable D Δ Γ false
                  (Value.dissolveAt ℓ₀ v_f inner) :=
              transportForgettableBackward hD hinner.1
                (ToBC.total (v := Value.dissolveAt ℓ₀ v_f inner)
                  (Value.WellFormed.consIndexed _ hinner.1))
                (hinner.2.forgettable_left hD hinner.1.toBC
                  hwf.2.2.2.1.toBC)
            exact ⟨⟨hwf.1, hwf.2.1,
                HasType.ofSubtypeBack hinner.1 hinner.2 hwf.2.2.1,
                hforget, hinner.1,
                hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩,
              .refl (by simp only [Value.dissolveAt, Value.toBC])⟩
    | cyclicMutLoan vis ℓ α τ'_f τ's =>
        by_cases hℓ : ℓ = ℓ₀
        · obtain ⟨hτ_f, hτs⟩ :=
            hunique (Q := []) (.base rfl (by rw [hℓ]))
          have hto : ToBC v_f (latestFuture τ'_f τ's) := by
            rw [hτ_f, hτs]
            exact hdata.restoredToBC
          have heq :
              Value.dissolveAt ℓ₀ v_f
                  (.cyclicMutLoan vis ℓ α τ'_f τ's) =
                if vis then Value.fakeMutLoan α v_f else v_f := by
            simp only [Value.dissolveAt, hℓ, ↓reduceIte]
          rw [heq]
          cases vis with
          | true =>
              refine ⟨hdata.restoredWf, ?_⟩
              show BC.Subtype D Δ.toBC Γ
                (Value.fakeMutLoan α v_f).toBC _
              simp only [Value.toBC]
              rw [hto.toBC_eq]
              exact .refl rfl
          | false =>
              refine ⟨hdata.restoredWf, ?_⟩
              show BC.Subtype D Δ.toBC Γ v_f.toBC _
              simp only [Value.toBC]
              rw [hto.toBC_eq]
              exact .refl rfl
        · have heq :
              Value.dissolveAt ℓ₀ v_f
                  (.cyclicMutLoan vis ℓ α τ'_f τ's) =
                .cyclicMutLoan vis ℓ α τ'_f τ's := by
            simp only [Value.dissolveAt, hℓ, ↓reduceIte]
          rw [heq]
          exact ⟨hwf, .refl rfl⟩
    | cyclicMutBorrow ℓ β τ_p τ_c inner =>
        by_cases hℓ : ℓ = ℓ₀
        · have heq :
              Value.dissolveAt ℓ₀ v_f
                  (.cyclicMutBorrow ℓ β τ_p τ_c inner) =
                .deadMutBorrow none τ_p τ_c none := by
            simp only [Value.dissolveAt, hℓ, ↓reduceIte]
          rw [heq]
          refine ⟨⟨hwf.1, BC.LftDead.empty,
              hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩, ?_⟩
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hwf.2.1) (.refl rfl) (.refl rfl)
        · have hinner := ih (sizeOf inner) (by simp at hsize ⊢; omega)
            hwf.2.2.2.1
            (fun hread => hunique (.cyclicMutBorrow rfl rfl hread)) rfl
          have heq :
              Value.dissolveAt ℓ₀ v_f
                  (.cyclicMutBorrow ℓ β τ_p τ_c inner) =
                .cyclicMutBorrow ℓ β τ_p τ_c
                  (Value.dissolveAt ℓ₀ v_f inner) := by
            simp only [Value.dissolveAt, hℓ, ↓reduceIte]
          rw [heq]
          exact ⟨⟨hwf.1, hwf.2.1,
              HasType.ofSubtypeBack hinner.1 hinner.2 hwf.2.2.1,
              hinner.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩,
            .refl (by simp only [Value.toBC])⟩
    | virtualMutLoan α₀ α inner τ'_f τ's =>
        have hinnerWf : inner.WellFormed D Δ Γ := by
          simp only [Value.WellFormed] at hwf
          exact hwf.1
        have hinner := ih (sizeOf inner) (by simp at hsize ⊢; omega)
          hinnerWf
          (fun hread => hunique (.virtualMutLoan rfl rfl hread)) rfl
        obtain ⟨τ_v, hto_v, htyped⟩ := hwf.2.2.1
        rw [← hto_v.toBC_eq] at htyped
        have htyped' :
            HasType D Δ (Γ.kill (some α₀))
              (Value.dissolveAt ℓ₀ v_f inner) τ'_f :=
          ⟨_, ToBC.total (v := Value.dissolveAt ℓ₀ v_f inner)
              (Value.WellFormed.consIndexed _ hinner.1),
            BC.Subtype.trans
              (hinner.2.mono (BC.Ctx.Le.kill_self Γ _)) htyped⟩
        have hforget :
            Forgettable D Δ Γ true (Value.dissolveAt ℓ₀ v_f inner) :=
          transportForgettableBackward hD hinner.1
            (ToBC.total (v := Value.dissolveAt ℓ₀ v_f inner)
              (Value.WellFormed.consIndexed _ hinner.1))
            (hinner.2.forgettable_left hD hinner.1.toBC
              hwf.2.2.2.2.1.toBC)
        exact ⟨⟨hinner.1, hwf.2.1, htyped', hwf.2.2.2.1, hforget,
            hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩,
          .refl (by simp only [Value.dissolveAt, Value.toBC])⟩
    | fakeMutLoan α inner =>
        have hinner := ih (sizeOf inner) (by simp at hsize ⊢; omega)
          (v := inner) hwf
          (fun hread => hunique (.fakeMutLoan rfl rfl hread)) rfl
        refine ⟨hinner.1, ?_⟩
        simpa only [Value.dissolveAt, Value.toBC] using
          BC.Subtype.mutLoan rfl rfl (.refl rfl) hinner.2
    | shrLoan ℓ α inner =>
        have hinner := ih (sizeOf inner) (by simp at hsize ⊢; omega)
          (v := inner) hwf
          (fun hread => hunique (.shrLoan rfl rfl hread)) rfl
        refine ⟨hinner.1, ?_⟩
        simpa only [Value.dissolveAt, Value.toBC] using
          BC.Subtype.shrLoan rfl rfl (.refl rfl) hinner.2
    | shrBorrow ℓ P α₀ τ₀ α τ => exact ⟨hwf, .refl rfl⟩
    | deadShrBorrow α τ inner =>
        cases inner with
        | none => exact ⟨hwf, .refl rfl⟩
        | some inner =>
            have hinner := ih (sizeOf inner) (by simp at hsize ⊢; omega)
              hwf.2.2.2.1
              (fun hread => hunique (.deadShrBorrow rfl rfl hread)) rfl
            have hforget :
                Forgettable D Δ Γ false
                  (Value.dissolveAt ℓ₀ v_f inner) :=
              transportForgettableBackward hD hinner.1
                (ToBC.total (v := Value.dissolveAt ℓ₀ v_f inner)
                  (Value.WellFormed.consIndexed _ hinner.1))
                (hinner.2.forgettable_left hD hinner.1.toBC
                  hwf.2.2.1.toBC)
            exact ⟨⟨hwf.1,
                CompatType.ofSubtypeBack hD hwf.2.2.2.1 hinner.1
                  hinner.2 hwf.2.1,
                hforget, hinner.1, hwf.2.2.2.2⟩,
              .refl (by simp only [Value.dissolveAt, Value.toBC])⟩
    | box inner =>
        have hinner := ih (sizeOf inner)
          (by simp only [Value.box.sizeOf_spec] at hsize; omega)
          (v := inner) hwf
          (fun hread => hunique (.derefBox rfl rfl hread)) rfl
        refine ⟨hinner.1, ?_⟩
        simpa only [Value.dissolveAt, Value.toBC] using
          BC.Subtype.box rfl rfl hinner.2
    | bot inner τ =>
        cases inner with
        | none => exact ⟨hwf, .refl rfl⟩
        | some inner =>
            have hinner := ih (sizeOf inner)
              (by
                simp only [Value.bot.sizeOf_spec,
                  Option.some.sizeOf_spec] at hsize
                omega)
              hwf.2.2.1
              (fun hread => hunique (.bot rfl rfl hread)) rfl
            have hforget :
                Forgettable D Δ Γ false
                  (Value.dissolveAt ℓ₀ v_f inner) :=
              transportForgettableBackward hD hinner.1
                (ToBC.total (v := Value.dissolveAt ℓ₀ v_f inner)
                  (Value.WellFormed.consIndexed _ hinner.1))
                (hinner.2.forgettable_left hD hinner.1.toBC
                  hwf.1.toBC)
            exact ⟨⟨hforget,
                CompatType.ofSubtypeBack hD hwf.2.2.1 hinner.1
                  hinner.2 hwf.2.1,
                hinner.1, hwf.2.2.2⟩,
              .refl (by simp only [Value.dissolveAt, Value.toBC])⟩
    | adt T n? cons αs τ's vs =>
        have hresults : ∀ i (hi : i < vs.length),
            (Value.dissolveAt ℓ₀ v_f vs[i]).WellFormed D Δ Γ ∧
              BC.Subtype D Δ.toBC Γ
                (Value.dissolveAt ℓ₀ v_f vs[i]).toBC vs[i].toBC := by
          intro i hi
          exact ih (sizeOf vs[i]) (by
              have hlt := Values.getElem_sizeOf_lt vs i hi
              simp at hsize
              omega)
            (Values.WellFormed.get hwf.2.1 i hi)
            (fun hread =>
              hunique (.fieldAdt rfl
                (List.getElem?_eq_getElem hi) rfl hread))
            rfl
        have hfieldsWf :
            Values.WellFormed D Δ Γ
              (vs.map (Value.dissolveAt ℓ₀ v_f)) :=
          Values.wellFormed_of_get (fun i hi => by
            have hiSource : i < vs.length := by simpa using hi
            simpa only [List.getElem_map] using
              (hresults i hiSource).1)
        have htargetWf :
            (Value.adt T n? cons αs τ's
              (vs.map (Value.dissolveAt ℓ₀ v_f))).WellFormed D Δ Γ := by
          obtain ⟨⟨hmemT, hlenα, hlenτ, nn, hnn, hnnlt, hctor⟩,
            hvsWf, hwfa⟩ := hwf
          simp only [Value.WellFormed]
          refine ⟨⟨hmemT, hlenα, hlenτ, nn, hnn, hnnlt, ?_⟩,
            hfieldsWf, hwfa⟩
          intro τf hτf
          obtain ⟨hlenvs, hcompat, htyped⟩ := hctor τf hτf
          refine ⟨by simpa using hlenvs, fun k hk hk' => ?_,
            fun hconsFalse k hk hk' => ?_⟩
          · have hkSource : k < vs.length := by simpa using hk
            have hset :
                (vs.map (Value.dissolveAt ℓ₀ v_f))[k]'hk =
                  Value.dissolveAt ℓ₀ v_f vs[k] := by
              simp only [List.getElem_map]
            rw [hset]
            exact CompatType.ofSubtypeBack hD
              (Values.WellFormed.get hvsWf k hkSource)
              (hresults k hkSource).1 (hresults k hkSource).2
              (hcompat k hkSource hk')
          · have hkSource : k < vs.length := by simpa using hk
            obtain ⟨τ_v, hto_v, hsub_v⟩ :=
              htyped hconsFalse k hkSource hk'
            have hset :
                (vs.map (Value.dissolveAt ℓ₀ v_f))[k]'hk =
                  Value.dissolveAt ℓ₀ v_f vs[k] := by
              simp only [List.getElem_map]
            rw [hset]
            refine ⟨_,
              ToBC.total (v := Value.dissolveAt ℓ₀ v_f vs[k])
                (Value.WellFormed.consIndexed _
                  (hresults k hkSource).1), ?_⟩
            have hback := (hresults k hkSource).2
            rw [hto_v.toBC_eq] at hback
            exact BC.Subtype.trans hback hsub_v
        refine ⟨by
            simpa only [Value.dissolveAt, Values.dissolveAt_eq_map]
              using htargetWf, ?_⟩
        -- `ToBc-Adt` ignores the fields, so only the constructor-application
        -- conversion has anything to compare.
        cases n? with
        | none =>
            exact .refl (by
              simp [Value.dissolveAt, Values.dissolveAt_eq_map, Value.toBC])
        | some nn =>
            cases cons with
            | false =>
                exact .refl (by
                  simp [Value.dissolveAt, Values.dissolveAt_eq_map,
                    Value.toBC])
            | true =>
                simp only [Value.dissolveAt, Values.dissolveAt_eq_map,
                  Value.toBC]
                exact .cons rfl rfl (.refl rfl) (by simp)
                  (fun k hk => by
                    have hkSource : k < vs.length := by simpa using hk
                    simpa only [List.getElem_map] using
                      (hresults k hkSource).2)

/-! ## 6 — the shared views survive the rewriting

One induction on the `SharedSubtypeVT` derivation. The give-back needs one
70-line lemma per value constructor (`TransformGiveBackSharedWrite.lean`)
because `Value.SharedTransform` relates two *arbitrary* values; here the target
is a *function* of the source, so a single induction reaches every constructor.

The only case with real content is the dissolved cyclic mutable loan, and it is
the transposition of `Value.returnMutLoan_sharedView`
(`TransformGiveBackShared.lean`): the shared view was taken at some stored
future view `τ_view`, and `SharedSubtypeVT.chain_from_stored_view` climbs the
subtyped chain of `ReorgEnd-CyclicMutableBorrow`'s fifth premise from there to
the restored value. -/

private theorem Value.dissolveAt_sharedView {Γ : LftCtx} {Λ : Finset LoanId}
    {ℓ₀ : LoanId} {τ_f : BC.Value} {τs : List BC.Value} {v_c v_f : Value}
    (hD : D.WellFormed)
    (hΓ : LftCtxWellFormed Γ)
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f) :
    ∀ {Γ' : LftCtx} {v : Value} {τ : BC.Value},
      SharedSubtypeVT D Δ Γ' v τ →
      BC.Ctx.Le Γ Γ' →
      v.WellFormed D Δ Γ →
      Value.DissolveUnique ℓ₀ τ_f τs v →
      SharedSubtypeVT D Δ Γ' (Value.dissolveAt ℓ₀ v_f v) τ := by
  intro Γ' v τ hview
  induction hview with
  | lit hv hτ =>
      intro _ _ _
      subst hv
      exact .lit rfl hτ
  | var hv hτ hcontains =>
      intro _ _ _
      subst hv
      exact .var rfl hτ hcontains
  | tuple hv hτ hlen hcomponents ih =>
      rename_i vs _
      intro hΓΓ' hwf hunique
      subst hv
      refine .tuple rfl hτ
        (by simpa [Values.dissolveAt_eq_map] using hlen)
        (fun i hi => ?_)
      have hiSource : i < vs.length := by
        simpa [Values.dissolveAt_eq_map] using hi
      have hstep := ih i hiSource hΓΓ'
        (Values.WellFormed.get hwf i hiSource)
        (fun hread =>
          hunique (.fieldTuple rfl
            (List.getElem?_eq_getElem hiSource) rfl hread))
      simpa only [Values.dissolveAt_eq_map, List.getElem_map] using hstep
  | mutBorrow hv hτ hle hp hinner ih =>
      intro hΓΓ' hwf hunique
      subst hv
      exact .mutBorrow rfl hτ hle hp
        (ih hΓΓ' hwf.2.2.1
          (fun hread => hunique (.derefMutBorrow rfl rfl hread)))
  | cyclicMutBorrow hv hτ hle hp hc =>
      intro hΓΓ' hwf hunique
      subst hv
      simp only [Value.dissolveAt]
      split
      · exact .deadMutBorrow rfl hτ
          (.deadLe (BC.LftDead.leDead (hΓΓ'.lftDead hwf.2.1) hle))
          hp hc
      · exact .cyclicMutBorrow rfl hτ hle hp hc
  | deadMutBorrow hv hτ hle hp hc =>
      rename_i v_inner
      intro _ _ _
      subst hv
      cases v_inner with
      | none => exact .deadMutBorrow rfl hτ hle hp hc
      | some inner => exact .deadMutBorrow rfl hτ hle hp hc
  | deadMutBorrowSkip hv hinner ih =>
      intro hΓΓ' hwf hunique
      subst hv
      exact .deadMutBorrowSkip rfl
        (ih hΓΓ' hwf.2.2.2.2.1
          (fun hread => hunique (.deadMutBorrow rfl rfl hread)))
  | shrBorrow hv hτ hle hshared =>
      intro _ _ _
      subst hv
      exact .shrBorrow rfl hτ hle hshared
  | deadShrBorrow hv hτ hle hshared =>
      rename_i v_inner
      intro _ _ _
      subst hv
      cases v_inner with
      | none => exact .deadShrBorrow rfl hτ hle hshared
      | some inner => exact .deadShrBorrow rfl hτ hle hshared
  | deadShrBorrowSkip hv hinner ih =>
      intro hΓΓ' hwf hunique
      subst hv
      exact .deadShrBorrowSkip rfl
        (ih hΓΓ' hwf.2.2.2.1
          (fun hread => hunique (.deadShrBorrow rfl rfl hread)))
  | mutLoan hv hle hmem hshared =>
      intro _ _ _
      subst hv
      exact .mutLoan rfl hle hmem hshared
  | virtualMutLoan hv hle hmem hshared =>
      intro _ _ _
      subst hv
      exact .virtualMutLoan rfl hle hmem hshared
  | cyclicMutLoan hv hmem hshared =>
      intro hΓΓ' hwf hunique
      subst hv
      simp only [Value.dissolveAt]
      split
      · rename_i hℓ
        obtain ⟨hτ_f, hτs⟩ :=
          hunique (Q := []) (.base rfl (by rw [hℓ]))
        rw [hτ_f, hτs] at hmem
        obtain ⟨vl, hlen, hfirst, hlast, hsubs, htos⟩ :=
          subtypedValSequence.exists_chain hdata.sequence
        have hsharedInner :=
          SharedSubtypeVT.chain_from_stored_view hD
            hlen hfirst hlast hsubs htos
            (fun i hi hwfi hviewi =>
              hviewi.subtype_of_le hD hΓΓ' (BC.Ctx.Le.refl Γ)
                hΓΓ' hwfi (hsubs i hi))
            (BC.Ctx.Le.refl Γ) hdata.retainedWf hmem
            (fun hwfw htoView => by
              have hexact := hwfw.shared_toBC hD
              rw [htoView.toBC_eq] at hexact
              exact SharedSubtypeVT.trans hD hwfw
                (.mutLoanRight rfl
                  (hexact.mono (BC.Ctx.Le.trans hΓΓ'
                    (BC.Ctx.Le.kill_self _ _))))
                hshared)
        split
        · exact .fakeMutLoanSkip rfl hsharedInner
        · exact hsharedInner
      · exact .cyclicMutLoan rfl hmem hshared
  | fakeMutLoan hv hτ hle hinner ih =>
      intro hΓΓ' hwf hunique
      subst hv
      exact .fakeMutLoan rfl hτ hle
        (ih hΓΓ' hwf
          (fun hread => hunique (.fakeMutLoan rfl rfl hread)))
  | virtualMutLoanSkip hv hinner ih =>
      intro hΓΓ' hwf hunique
      subst hv
      refine .virtualMutLoanSkip rfl
        (ih hΓΓ' ?_
          (fun hread => hunique (.virtualMutLoan rfl rfl hread)))
      simp only [Value.WellFormed] at hwf
      exact hwf.1
  | fakeMutLoanSkip hv hinner ih =>
      intro hΓΓ' hwf hunique
      subst hv
      exact .fakeMutLoanSkip rfl
        (ih hΓΓ' hwf
          (fun hread => hunique (.fakeMutLoan rfl rfl hread)))
  | shrLoan hv hτ hinner ih =>
      intro hΓΓ' hwf hunique
      subst hv
      exact .shrLoan rfl hτ
        (ih hΓΓ' hwf
          (fun hread => hunique (.shrLoan rfl rfl hread)))
  | shrLoanLeft hv hinner ih =>
      intro hΓΓ' hwf hunique
      subst hv
      exact .shrLoanLeft rfl
        (ih hΓΓ' hwf
          (fun hread => hunique (.shrLoan rfl rfl hread)))
  | box hv hτ hinner ih =>
      intro hΓΓ' hwf hunique
      subst hv
      exact .box rfl hτ
        (ih hΓΓ' hwf
          (fun hread => hunique (.derefBox rfl rfl hread)))
  | botBot hv hτ hc =>
      rename_i v_inner _ _
      intro _ _ _
      subst hv
      cases v_inner with
      | none => exact .botBot rfl hτ hc
      | some w => exact .botBot rfl hτ hc
  | botEnter hv hinner ih =>
      intro hΓΓ' hwf hunique
      subst hv
      exact .botEnter rfl
        (ih hΓΓ' hwf.2.2.1
          (fun hread => hunique (.bot rfl rfl hread)))
  | adt hv hτ hcompat hidx hm hfields hlen hcomponents ih =>
      rename_i vs
      intro hΓΓ' hwf hunique
      subst hv
      refine .adt rfl hτ hcompat hidx hm hfields
        (by simpa [Values.dissolveAt_eq_map] using hlen)
        (fun k hk hk' => ?_)
      have hkSource : k < vs.length := by
        simpa [Values.dissolveAt_eq_map] using hk
      have hstep := ih k hkSource hk' hΓΓ'
        (Values.WellFormed.get hwf.2.1 k hkSource)
        (fun hread =>
          hunique (.fieldAdt rfl
            (List.getElem?_eq_getElem hkSource) rfl hread))
      simpa only [Values.dissolveAt_eq_map, List.getElem_map] using hstep
  | cons hv hτ hcompat hlen hcomponents ih =>
      rename_i vs _
      intro hΓΓ' hwf hunique
      subst hv
      refine .cons rfl hτ hcompat
        (by simpa [Values.dissolveAt_eq_map] using hlen)
        (fun k hk => ?_)
      have hkSource : k < vs.length := by
        simpa [Values.dissolveAt_eq_map] using hk
      have hstep := ih k hkSource hΓΓ'
        (Values.WellFormed.get hwf.2.1 k hkSource)
        (fun hread =>
          hunique (.fieldAdt rfl
            (List.getElem?_eq_getElem hkSource) rfl hread))
      simpa only [Values.dissolveAt_eq_map, List.getElem_map] using hstep
  | bot hτ hcompat =>
      intro hΓΓ' hwf hunique
      have hback := Value.dissolveAt_wellFormed hD hΓ hdata hwf hunique
      exact .bot hτ
        (CompatType.ofSubtypeBack hD hwf hback.1 hback.2 hcompat)
  | mutLoanRight hτ hinner ih =>
      intro hΓΓ' hwf hunique
      exact .mutLoanRight hτ
        (ih (hΓΓ'.trans (BC.Ctx.Le.kill_self _ _)) hwf hunique)
  | shrLoanRight hτ hinner ih =>
      intro hΓΓ' hwf hunique
      exact .shrLoanRight hτ (ih hΓΓ' hwf hunique)
  | mutBorrowDeadRight hτ hdead hcompat =>
      intro hΓΓ' hwf hunique
      have hback := Value.dissolveAt_wellFormed hD hΓ hdata hwf hunique
      exact .mutBorrowDeadRight hτ hdead
        (CompatType.ofSubtypeBack hD hwf hback.1 hback.2 hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      intro hΓΓ' hwf hunique
      have hback := Value.dissolveAt_wellFormed hD hΓ hdata hwf hunique
      exact .shrBorrowDeadRight hτ hdead
        (CompatType.ofSubtypeBack hD hwf hback.1 hback.2 hcompat)

/-! ## 7 — the bundle -/

/-- **W4** — the structural bundle of `Value.dissolveAt`, the analogue of
    `Value.endHardShrBorrows_result` (`EndShrBorrowsInvariant.lean`) for the
    cycle dissolution.

    The two hypotheses on the rewritten value are exactly what the environment
    supplies at the call site: `Env.WellFormed.bindingsWf` for `hwf`, and
    `Env.WellFormed.loanUnique` (plus `EnvRead.det`) for `hunique`. -/
theorem Value.dissolveAt_result {Γ : LftCtx} {Λ : Finset LoanId}
    {ℓ₀ : LoanId} {τ_f : BC.Value} {τs : List BC.Value} {v_c v_f : Value}
    (hD : D.WellFormed)
    (hΓ : LftCtxWellFormed Γ)
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f)
    {v : Value}
    (hwf : v.WellFormed D Δ Γ)
    (hunique : Value.DissolveUnique ℓ₀ τ_f τs v) :
    Value.DissolveResult D Δ Γ ℓ₀ v_f v :=
  let hback := Value.dissolveAt_wellFormed hD hΓ hdata hwf hunique
  { wellFormed := hback.1
    subtypeBack := hback.2
    shape := (hback.2.toCompat hD hback.1.toBC).toShape
    sharedView := fun hΓΓ' hview =>
      Value.dissolveAt_sharedView hD hΓ hdata hview hΓΓ' hwf hunique }

end BorrowCheck.LLBCA

end
