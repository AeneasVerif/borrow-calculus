module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve
public import BorrowCheck.BC.Proofs.Basic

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
  | .lit q l => .lit q l
  | .fnPtr f τs τ_fn τ_fn_0 => .fnPtr f τs τ_fn τ_fn_0
  | .resLoan res ℓ a₀ α p c vis b₀ β f ts =>
      .resLoan res ℓ a₀ α p (Value.dissolveAt ℓ₀ v_f c) vis b₀ β f ts
  | .resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f => .resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f
  | .activatedResLoan α p c β f v =>
      .activatedResLoan α p c β f (Value.dissolveAt ℓ₀ v_f v)
  | .activatedResBorrow α p β f v =>
      .activatedResBorrow α p β f (Value.dissolveAt ℓ₀ v_f v)
  | .cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
      .cyclicResLoan vis ℓ Α_c b₀ β f ts (Value.dissolveAt ℓ₀ v_f c)
  | .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts => .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts
  | .var s v => .var s (Value.dissolveAt ℓ₀ v_f v)
  | .tuple vs => .tuple (Values.dissolveAt ℓ₀ v_f vs)
  | .mutLoan vis ℓ α₀ α τ_f τs => .mutLoan vis ℓ α₀ α τ_f τs
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      .mutBorrow ℓ α₀ α τ_p_0 τ_p (Value.dissolveAt ℓ₀ v_f v)
  | .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
      .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c (Value.dissolveAt ℓ₀ v_f v)
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none => .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some (Value.dissolveAt ℓ₀ v_f v))
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      if ℓ = ℓ₀ then (if vis then .fakeMutLoan α v_f else v_f)
      else .cyclicMutLoan vis ℓ Α_c α τ_f τs
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      if ℓ = ℓ₀ then .deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none
      else .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c (Value.dissolveAt ℓ₀ v_f v)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α (Value.dissolveAt ℓ₀ v_f v) τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α (Value.dissolveAt ℓ₀ v_f v)
  | .shrLoan vis ℓ α v =>
      .shrLoan vis ℓ α (Value.dissolveAt ℓ₀ v_f v)
  | .shrBorrow ℓ α₀ τ₀ α τ => .shrBorrow ℓ α₀ τ₀ α τ
  | .deadShrBorrow α τ₀ τ none => .deadShrBorrow α τ₀ τ none
  | .deadShrBorrow α τ₀ τ (some v) => .deadShrBorrow α τ₀ τ (some (Value.dissolveAt ℓ₀ v_f v))
  | .box v => .box (Value.dissolveAt ℓ₀ v_f v)
  | .adt T n? cons αs τs vs ηs ζ φ =>
      .adt T n? cons αs τs (Values.dissolveAt ℓ₀ v_f vs) ηs ζ φ
  | .variants T n τs vs V => .variants T n τs (Values.dissolveAt ℓ₀ v_f vs) V
  | .bot none τ => .bot none τ
  | .bot (some v) τ => .bot (some (Value.dissolveAt ℓ₀ v_f v)) τ
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b (Value.dissolveAt ℓ₀ v_f v) τ_i_0 τ

/-- `Value.dissolveAt`, applied pointwise to the fields of a tuple or ADT. -/
noncomputable def Values.dissolveAt (ℓ₀ : LoanId) (v_f : Value) :
    List Value → List Value
  | [] => []
  | v :: vs => Value.dissolveAt ℓ₀ v_f v :: Values.dissolveAt ℓ₀ v_f vs
end

mutual
/-- `Value.dissolveAt` preserves validity, given a valid restored value. -/
theorem Value.AllValidLifetimes.dissolveAt {Γ : LftCtx} {ℓ₀ : LoanId} {v_f : Value}
    (hf : v_f.AllValidLifetimes Γ) :
    ∀ {v : Value}, v.AllValidLifetimes Γ → (Value.dissolveAt ℓ₀ v_f v).AllValidLifetimes Γ
  | .lit .., h => h
  | .fnPtr .., h => h
  | .resLoan .., h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Value.AllValidLifetimes.dissolveAt hf h.2.2.2.2.1,
        h.2.2.2.2.2⟩
  | .resBorrow .., h => h
  | .activatedResLoan .., h =>
      ⟨h.1, h.2.1, Value.AllValidLifetimes.dissolveAt hf h.2.2.1, h.2.2.2⟩
  | .activatedResBorrow .., h =>
      ⟨h.1, h.2.1, Value.AllValidLifetimes.dissolveAt hf h.2.2.1, h.2.2.2⟩
  | .cyclicResLoan .., h =>
      ⟨h.1, h.2.1, h.2.2.1, Value.AllValidLifetimes.dissolveAt hf h.2.2.2.1, h.2.2.2.2⟩
  | .cyclicResBorrow .., h => h
  | .var _ inner, h => Value.AllValidLifetimes.dissolveAt hf (v := inner) h
  | .tuple _, h => Values.AllValidLifetimes.dissolveAt hf h
  | .mutLoan .., h => h
  | .mutBorrow .., h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Value.AllValidLifetimes.dissolveAt hf h.2.2.2.2⟩
  | .pinnedMutBorrow .., h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        Value.AllValidLifetimes.dissolveAt hf h.2.2.2.2.2⟩
  | .deadMutBorrow _ _ _ _ _ none, h => h
  | .deadMutBorrow _ _ _ _ _ (some _), h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        Value.AllValidLifetimes.dissolveAt hf h.2.2.2.2.2⟩
  | .cyclicMutLoan vis ℓ _ _ _ _, h => by
      unfold Value.dissolveAt
      by_cases hℓ : ℓ = ℓ₀
      · rw [if_pos hℓ]
        cases vis with
        | false => exact hf
        | true => exact ⟨h.1, hf⟩
      · rw [if_neg hℓ]
        exact h
  | .cyclicMutBorrow ℓ _ _ _ _ _ _ _, h => by
      unfold Value.dissolveAt
      by_cases hℓ : ℓ = ℓ₀
      · rw [if_pos hℓ]
        exact ⟨Or.inl rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
      · rw [if_neg hℓ]
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
          Value.AllValidLifetimes.dissolveAt hf h.2.2.2.2.2.2⟩
  | .virtualMutLoan .., h =>
      ⟨h.1, h.2.1, Value.AllValidLifetimes.dissolveAt hf h.2.2.1, h.2.2.2⟩
  | .fakeMutLoan .., h => ⟨h.1, Value.AllValidLifetimes.dissolveAt hf h.2⟩
  | .shrLoan .., h => ⟨h.1, Value.AllValidLifetimes.dissolveAt hf h.2⟩
  | .shrBorrow .., h => h
  | .deadShrBorrow _ _ _ none, h => h
  | .deadShrBorrow _ _ _ (some _), h =>
      ⟨h.1, h.2.1, h.2.2.1, Value.AllValidLifetimes.dissolveAt hf h.2.2.2⟩
  | .box inner, h => Value.AllValidLifetimes.dissolveAt hf (v := inner) h
  | .adt _ _ _ none _ _ _ _ _, h => ⟨h.1, Values.AllValidLifetimes.dissolveAt hf h.2⟩
  | .adt _ _ _ (some _) _ _ _ _ _, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Values.AllValidLifetimes.dissolveAt hf h.2.2.2.2⟩
  | .variants .., h => ⟨Values.AllValidLifetimes.dissolveAt hf h.1, h.2⟩
  | .bot none _, h => h
  | .bot (some inner) _, h => Value.AllValidLifetimes.dissolveAt hf (v := inner) h
  | .ifThenElse .., h => ⟨Value.AllValidLifetimes.dissolveAt hf h.1, h.2⟩

/-- `Values.dissolveAt` preserves validity. -/
theorem Values.AllValidLifetimes.dissolveAt {Γ : LftCtx} {ℓ₀ : LoanId} {v_f : Value}
    (hf : v_f.AllValidLifetimes Γ) :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      Values.AllValidLifetimes Γ (Values.dissolveAt ℓ₀ v_f vs)
  | [], h => h
  | _ :: _, h => ⟨Value.AllValidLifetimes.dissolveAt hf h.1, Values.AllValidLifetimes.dissolveAt hf h.2⟩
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
    (hloan : ∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
      ¬ Read v Q (.cyclicMutLoan vis ℓ₀ Α_c α τ_f τs))
    (hborrow : ∀ {Q : PathElems} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {w : Value},
      ¬ Read v Q (.cyclicMutBorrow ℓ₀ Α_c β τ_p_0 τ_p τ_c_0 τ_c w)) :
    Value.dissolveAt ℓ₀ v_f v = v := by
  have key : ∀ n, ∀ {v : Value}, sizeOf v < n →
      (∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
        {τ_f : BC.Ty} {τs : List BC.Ty},
        ¬ Read v Q (.cyclicMutLoan vis ℓ₀ Α_c α τ_f τs)) →
      (∀ {Q : PathElems} {Α_c : BC.LftSet} {β : Option Lifetime}
        {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {w : Value},
        ¬ Read v Q (.cyclicMutBorrow ℓ₀ Α_c β τ_p_0 τ_p τ_c_0 τ_c w)) →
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
              (∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
                {τ_f : BC.Ty} {τs : List BC.Ty},
                ¬ Read vs[i] Q (.cyclicMutLoan vis ℓ₀ Α_c α τ_f τs)) ∧
              (∀ {Q : PathElems} {Α_c : BC.LftSet} {β : Option Lifetime}
                {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {w : Value},
                ¬ Read vs[i] Q (.cyclicMutBorrow ℓ₀ Α_c β τ_p_0 τ_p τ_c_0 τ_c w))) →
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
        | resBorrow | cyclicResBorrow => rfl
        | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
            have hc := ih (v := c) (by simp at hsize; omega)
              (fun hr => hloan (.resLoan rfl rfl hr)) (fun hr => hborrow (.resLoan rfl rfl hr))
            simp only [Value.dissolveAt, hc]
        | activatedResLoan α p t β f c =>
            have hc := ih (v := c) (by simp at hsize; omega)
              (fun hr => hloan (.activatedResLoan rfl rfl hr)) (fun hr => hborrow (.activatedResLoan rfl rfl hr))
            simp only [Value.dissolveAt, hc]
        | activatedResBorrow α p β f c =>
            have hc := ih (v := c) (by simp at hsize; omega)
              (fun hr => hloan (.activatedResBorrow rfl rfl hr)) (fun hr => hborrow (.activatedResBorrow rfl rfl hr))
            simp only [Value.dissolveAt, hc]
        | cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
            have hc := ih (v := c) (by simp at hsize; omega)
              (fun hr => hloan (.cyclicResLoan rfl rfl hr)) (fun hr => hborrow (.cyclicResLoan rfl rfl hr))
            simp only [Value.dissolveAt, hc]
        | lit q lv => rfl
        | fnPtr f τs τ_fn τ_fn_0 => rfl
        | ifThenElse s b inner τ_i_0 τ =>
            have hc := ih (v := inner) (by simp at hsize; omega)
              (fun hr => hloan (.ifThenElse rfl rfl hr))
              (fun hr => hborrow (.ifThenElse rfl rfl hr))
            simp only [Value.dissolveAt, hc]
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
        | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
            simp only [Value.dissolveAt, Value.mutBorrow.injEq,
              true_and]
            exact ih (by simp at hsize ⊢; omega)
              (fun hread => hloan (.derefMutBorrow rfl rfl hread))
              (fun hread => hborrow (.derefMutBorrow rfl rfl hread))
        | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c inner =>
            simp only [Value.dissolveAt, Value.pinnedMutBorrow.injEq,
              true_and]
            exact ih (by simp at hsize ⊢; omega)
              (fun hread => hloan (.pinnedMutBorrow rfl rfl hread))
              (fun hread => hborrow (.pinnedMutBorrow rfl rfl hread))
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
            cases ov with
            | none => rfl
            | some inner =>
                simp only [Value.dissolveAt, Value.deadMutBorrow.injEq,
                  Option.some.injEq, true_and]
                exact ih (by simp at hsize ⊢; omega)
                  (fun hread => hloan (.deadMutBorrow rfl rfl hread))
                  (fun hread => hborrow (.deadMutBorrow rfl rfl hread))
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            have hne : ℓ ≠ ℓ₀ := by
              intro heq
              subst heq
              exact hloan (Q := []) (.base rfl rfl)
            simp only [Value.dissolveAt, hne, ↓reduceIte]
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner =>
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
        | shrLoan vis ℓ α inner =>
            simp only [Value.dissolveAt, Value.shrLoan.injEq,
              true_and]
            exact ih (by simp at hsize ⊢; omega)
              (fun hread => hloan (.shrLoan rfl rfl hread))
              (fun hread => hborrow (.shrLoan rfl rfl hread))
        | shrBorrow => rfl
        | deadShrBorrow α τ₀ τ ov =>
            cases ov with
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
        | adt T n? cons αs τs vs ηs ζ φ =>
            simp only [Value.dissolveAt, Value.adt.injEq, true_and, and_true]
            exact listKey vs (by simp at hsize ⊢; omega)
              (fun i hi =>
                ⟨fun hread =>
                    hloan (.fieldAdt rfl
                      (List.getElem?_eq_getElem hi) rfl hread),
                  fun hread =>
                    hborrow (.fieldAdt rfl
                      (List.getElem?_eq_getElem hi) rfl hread)⟩)
        | variants T n τs vs V =>
            simp only [Value.dissolveAt, Value.variants.injEq, true_and, and_true]
            exact listKey vs (by simp at hsize ⊢; omega)
              (fun i hi =>
                ⟨fun hread =>
                    hloan (.fieldVariants rfl
                      (List.getElem?_eq_getElem hi) rfl hread),
                  fun hread =>
                    hborrow (.fieldVariants rfl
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

/-- The data of one dissolution, as seen by a single value.

    `Α_l` is the enclosing *visible* shared-loan set of the dissolved loan's own
    position — `Env.alphaAt Γ π_l` at the call site. The restored value and the
    subtyped sequence live at that index and nowhere lower: the sequence comes
    from the loan's `Value.WellFormed`, whose `subtypeSequence` conjunct is
    stated at the loan's ambient index, and `Α` occurs only positively, so it
    cannot be lowered to `∅`. `retainedWf` is at the retained value's own
    stored set — the
    retained value sits behind a borrow indirection. -/
structure Value.DissolveData (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Λ : Finset LoanId) (ℓ₀ : LoanId) (τ_f : BC.Ty)
    (τs : List BC.Ty) (v_c v_f : Value)
    (Α_l : BC.LftSet := ∅)
    (allowDead : Bool := false) : Prop where
  /-- The retained value of the dissolved cyclic mutable borrow. -/
  retainedWf : ∃ Α_r : BC.LftSet, v_c.WellFormed D Δ Γ Α_r allowDead
  /-- The hidden lifetimes of the retained value are live (it is read from the environment,
      `EnvRead.hiddenLive`). -/
  retainedHL : v_c.HiddenLive Γ
  /-- The value written back at the dissolved cyclic mutable loan. -/
  restoredWf : v_f.WellFormed D Δ Γ Α_l allowDead
  /-- The hidden lifetimes of the restored value are live (it is read from the environment's
      retained value, `EnvRead.hiddenLive`). -/
  restoredHL : v_f.HiddenLive Γ
  /-- The fold anchors of the restored value are dead (`anchors_contained` at the cyclic mutable
      borrow). -/
  restoredAD : v_f.AnchorsDead Γ
  /-- `ReorgEnd-CyclicMutableBorrow`'s fifth premise. -/
  sequence : subtypedValSequence D Δ Γ Α_l Λ v_c (τ_f :: τs) v_f
  /-- The restored value realizes the loan's latest future view, so the BC image
      at the loan does not move at all. -/
  restoredToBC : v_f.toBC = latestFuture τ_f τs
  /-- The `hnewFrozen` obligation of the write at the loan. Unlike the
      give-back's, it is *not* vacuous: an ordinary mutable loan carries a fixed
      lifetime `α₀` that is dead in the target and therefore never frozen, whereas a
      cyclic mutable loan has no fixed lifetime and a *visible* one may have a
      live, frozen current lifetime. -/
  restoredFrozen : ∀ {vis : Bool} {Α_c : BC.LftSet} {α : Option Lifetime},
    (Value.cyclicMutLoan vis ℓ₀ Α_c α τ_f τs).Frozen Γ →
    (if vis then Value.fakeMutLoan α v_f else v_f).Frozen Γ

/-- The dissolve data at a *weaker* mode. Only `retainedWf` and `restoredWf`
    mention `allowDead`, and both are `Value.WellFormed`, which is monotone in
    it. The guard `allowDead = true → mode = true` is exactly what the descent
    of `Value.dissolveAt_bundle` needs: the mode only ever moves from
    `allowDead` to the permissive `true`, when the descent enters the retained
    value of a dead or cyclic borrow. -/
theorem Value.DissolveData.mono_mode {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {Α_l : BC.LftSet}
    {allowDead mode : Bool} {ℓ₀ : LoanId} {τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value}
    (h : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f Α_l allowDead)
    (hm : allowDead = true → mode = true) (hD : D.WellFormed := by assumption) :
    Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f Α_l mode := by
  cases mode with
  | true =>
      obtain ⟨Α_r, hretained⟩ := h.retainedWf
      exact { retainedWf := ⟨Α_r, hretained.to_allowDead⟩
              retainedHL := h.retainedHL
              restoredWf := h.restoredWf.to_allowDead
              restoredHL := h.restoredHL
              restoredAD := h.restoredAD
              sequence := h.sequence
              restoredToBC := h.restoredToBC
              restoredFrozen := h.restoredFrozen }
  | false =>
      cases hAD : allowDead with
      | false =>
          subst hAD
          exact h
      | true => exact absurd (hm hAD) (by simp)

/-- Every cyclic mutable loan named `ℓ₀` reachable in `v` is the dissolved one.
    At the call site this is `Env.WellFormed.loanUnique`. -/
def Value.DissolveUnique (ℓ₀ : LoanId) (τ_f : BC.Ty)
    (τs : List BC.Ty) (v : Value) : Prop :=
  ∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
    {τ'_f : BC.Ty} {τ's : List BC.Ty},
    Read v Q (.cyclicMutLoan vis ℓ₀ Α_c α τ'_f τ's) →
    τ'_f = τ_f ∧ τ's = τs

/-- What the descent of `Value.dissolveAt_bundle` needs to know about the
    occurrences of the dissolved loan inside `v`: they carry the dissolved
    loan's stored future sequence — that is `Value.DissolveUnique` — **and** the
    index the descent reaches at each of them subsumes `Α_l`, the index at which
    `Value.DissolveData.restoredWf` and `-.sequence` hold.

    `Value.alphaAt Γ Α v Q` is exactly the index `Value.WellFormed` threads down to
    the occurrence — resetting behind a borrow indirection, growing at a visible
    shared loan — so the subsumption clause is `Value.WellFormed.change_alpha`'s
    premise stated at the right place. The predicate descends for free, because
    `Read` and `Value.alphaAt` are defined by the same recursion: the child's
    instance *is* the parent's instance at the extended path. At the call site
    it holds by reflexivity: `Env.WellFormed.cmlUnique` makes the occurrence the
    dissolved loan itself, whose index is `Α_l` by `Env.alphaAt_append`. -/
def Value.DissolveOcc (Γ : LftCtx) (ℓ₀ : LoanId) (τ_f : BC.Ty)
    (τs : List BC.Ty) (Α_l Α : BC.LftSet) (v : Value) : Prop :=
  ∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
    {τ'_f : BC.Ty} {τ's : List BC.Ty},
    Read v Q (.cyclicMutLoan vis ℓ₀ Α_c α τ'_f τ's) →
    τ'_f = τ_f ∧ τ's = τs ∧
      ∀ β ∈ Α_l, BC.LftDead Γ β ∨
        ∃ γ ∈ Value.alphaAt Γ Α v Q, BC.LftLe Γ β γ

theorem Value.DissolveOcc.toUnique {Γ : LftCtx} {ℓ₀ : LoanId} {τ_f : BC.Ty}
    {τs : List BC.Ty} {Α_l Α : BC.LftSet} {v : Value}
    (h : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α v) :
    Value.DissolveUnique ℓ₀ τ_f τs v :=
  fun hread => ⟨(h hread).1, (h hread).2.1⟩

/-- Descent into a tuple component. Unlike every other path element, a field
    selection makes `Value.alphaAt` go through `vs[i]?`, which does not reduce
    until the lookup is rewritten. -/
theorem Value.DissolveOcc.fieldTuple {Γ : LftCtx} {ℓ₀ : LoanId} {τ_f : BC.Ty}
    {τs : List BC.Ty} {Α_l Α : BC.LftSet} {vs : List Value} {i : Nat}
    (h : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α (.tuple vs)) (hi : i < vs.length) :
    Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α vs[i] := by
  intro Q A vis α τ'_f τ's hread
  have hstep := h (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hread)
  simpa only [Value.alphaAt, List.getElem?_eq_getElem hi] using hstep

/-- Descent into an ADT field. -/
theorem Value.DissolveOcc.fieldAdt {Γ : LftCtx} {ℓ₀ : LoanId} {τ_f : BC.Ty}
    {τs : List BC.Ty} {Α_l Α : BC.LftSet} {T : String} {n? : Nat}
    {cons : Bool} {αs : Option AdtHeader} {σs : List BC.Ty}
    {vs : List Value} {i : Nat}
    (h : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α (.adt T n? cons αs σs vs ηs ζ φ))
    (hi : i < vs.length) :
    Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α vs[i] := by
  intro Q A vis α τ'_f τ's hread
  have hstep := h (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hread)
  simpa only [Value.alphaAt, List.getElem?_eq_getElem hi] using hstep

/-- Descent into a field of a set of variants. -/
theorem Value.DissolveOcc.fieldVariants {Γ : LftCtx} {ℓ₀ : LoanId} {τ_f : BC.Ty}
    {τs : List BC.Ty} {Α_l Α : BC.LftSet} {T : String} {n : Nat} {σs : List BC.Ty}
    {vs : List Value} {V : List (Option (List BC.Ty))} {i : Nat}
    (h : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α (.variants T n σs vs V))
    (hi : i < vs.length) :
    Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α vs[i] := by
  intro Q A vis α τ'_f τ's hread
  have hstep := h (.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl hread)
  simpa only [Value.alphaAt, List.getElem?_eq_getElem hi] using hstep

/-- The dissolved loan does not occur in `v` at all, so `Value.dissolveAt` is
    the identity on it. -/
def Value.DissolveAbsent (ℓ₀ : LoanId) (v : Value) : Prop :=
  ∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
    {τ'_f : BC.Ty} {τ's : List BC.Ty},
    ¬ Read v Q (.cyclicMutLoan vis ℓ₀ Α_c α τ'_f τ's)

/-- A frozen value contains no cyclic mutable loan: `Value.Frozen` descends into
    every child a read can select, and is `False` at a cyclic mutable loan. -/
theorem Value.Frozen.dissolveAbsent {Γ : LftCtx} {ℓ₀ : LoanId} {v : Value}
    (hfrozen : v.Frozen Γ) : Value.DissolveAbsent ℓ₀ v :=
  fun hread => (Value.Frozen.read hfrozen hread : Value.Frozen _ _)

/-- The index side condition of the *forgettable* half, the exact analogue of
    `ForgetSide` (`Preserve.lean`): forgettability carries its own index, which
    the well-formedness index does not track.

    The disjuncts are the ways the restored value's forgettability can be
    obtained at the ambient forgettability index: `inside = true` makes the index
    inert; an *absent* loan makes the obligation vacuous; `Α_l` is subsumed by
    `Α`, which is `Value.WellFormed.change_alpha`'s premise; or, at every
    occurrence of the loan, `Α_l` is subsumed by the index `Value.alphaAt`
    accumulates on the way to it (the form `Value.DissolveOcc` gives at the
    content of a bottom, whose forgettability `Value.WellFormed` states at the
    bottom's own index). The forgettable descent preserves it:
    `Forgettable-MutableBorrow` and `Forgettable-Box` move the index to
    `inside = true`; `Forgettable-SharedLoan` enlarges `Α` exactly as
    `Value.alphaAt` does; every other recursive value premise keeps
    `(Α, inside)`. -/
def Value.DissolveSide (Γ : LftCtx) (ℓ₀ : LoanId) (Α_l Α : BC.LftSet)
    (inside : Bool) (v : Value) : Prop :=
  inside = true ∨ Value.DissolveAbsent ℓ₀ v ∨
    (∀ β ∈ Α_l, BC.LftDead Γ β ∨ ∃ γ ∈ Α, BC.LftLe Γ β γ) ∨
    ∃ Γa : LftCtx, ∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
      {τ'_f : BC.Ty} {τ's : List BC.Ty},
      Read v Q (.cyclicMutLoan vis ℓ₀ Α_c α τ'_f τ's) →
      ∀ β ∈ Α_l, BC.LftDead Γ β ∨ ∃ γ ∈ Value.alphaAt Γa Α v Q, BC.LftLe Γ β γ

theorem Value.DissolveSide.inside {Γ : LftCtx} {ℓ₀ : LoanId}
    {Α_l Α : BC.LftSet} {inside : Bool} {v : Value} (h : inside = true) :
    Value.DissolveSide Γ ℓ₀ Α_l Α inside v :=
  Or.inl h

theorem Value.DissolveSide.of_absent {Γ : LftCtx} {ℓ₀ : LoanId}
    {Α_l Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : Value.DissolveAbsent ℓ₀ v) :
    Value.DissolveSide Γ ℓ₀ Α_l Α inside v :=
  Or.inr (Or.inl h)

/-- Descent through a wrapper that keeps the forgettability index: the absence
    disjunct transports along the read that reaches the child, and the
    occurrence disjunct along the same read, since the wrapper leaves
    `Value.alphaAt` unchanged. -/
theorem Value.DissolveSide.step {Γ : LftCtx} {ℓ₀ : LoanId}
    {Α_l Α : BC.LftSet} {inside : Bool} {v w : Value} {e : PathElem}
    (h : Value.DissolveSide Γ ℓ₀ Α_l Α inside v)
    (hstep : ∀ (Q : PathElems) (r : Value), Read w Q r → Read v (e :: Q) r)
    (halpha : ∀ (Γa : LftCtx) (Q : PathElems),
      Value.alphaAt Γa Α v (e :: Q) = Value.alphaAt Γa Α w Q) :
    Value.DissolveSide Γ ℓ₀ Α_l Α inside w := by
  rcases h with h | h | h | ⟨Γa, h⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ?_)
    intro Q A vis α τ'_f τ's hread
    exact h (hstep Q _ hread)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr ⟨Γa, ?_⟩))
    intro Q A vis α τ'_f τ's hread β hβ
    rw [← halpha Γa Q]
    exact h (hstep Q _ hread) β hβ

/-- Descent into the payload of a shared loan, whose index `Forgettable-SharedLoan` and
    `Value.alphaAt` both enlarge by the loan's lifetime when it is visible. -/
theorem Value.DissolveSide.shrLoan {Γ : LftCtx} {ℓ₀ : LoanId}
    {Α_l Α : BC.LftSet} {inside vis : Bool} {ℓ : LoanId} {β : Option Lifetime} {w : Value}
    (h : Value.DissolveSide Γ ℓ₀ Α_l Α inside (.shrLoan vis ℓ β w)) :
    Value.DissolveSide Γ ℓ₀ Α_l (if vis = true then insert β Α else Α) inside w := by
  rcases h with h | h | h | ⟨Γa, h⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ?_)
    intro Q A vis' α τ'_f τ's hread
    exact h (.shrLoan rfl rfl hread)
  · refine Or.inr (Or.inr (Or.inl fun γ hγ => (h γ hγ).imp_right fun ⟨δ, hδ, hle⟩ =>
      ⟨δ, ?_, hle⟩))
    cases vis with
    | true => exact Finset.mem_insert_of_mem hδ
    | false => exact hδ
  · refine Or.inr (Or.inr (Or.inr ⟨Γa, ?_⟩))
    intro Q A vis' α τ'_f τ's hread γ hγ
    have h' := h (.shrLoan rfl rfl hread) γ hγ
    cases vis with | false | true => simpa only [Value.alphaAt] using h'

/-! ## 4 — the rewriting preserves frozenness

A cyclic mutable *borrow* is never frozen in a well-formed value: its retained
lifetime is dead, and a frozen lifetime is live. So only the loan half has
anything to prove, and that is exactly `Value.DissolveData.restoredFrozen`. -/

private theorem Value.Frozen.dissolveAt {Γ : LftCtx} {Λ : Finset LoanId} {Α_l : BC.LftSet} {allowDead : Bool}
    {ℓ₀ : LoanId} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c v_f : Value}
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f Α_l allowDead) :
    ∀ {v : Value} {Α : BC.LftSet}, v.WellFormed D Δ Γ Α allowDead →
      Value.DissolveUnique ℓ₀ τ_f τs v →
      v.Frozen Γ →
      (Value.dissolveAt ℓ₀ v_f v).Frozen Γ := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet} {mode : Bool}, sizeOf v < n →
      v.WellFormed D Δ Γ Α mode →
      Value.DissolveUnique ℓ₀ τ_f τs v →
      v.Frozen Γ →
      (Value.dissolveAt ℓ₀ v_f v).Frozen Γ := by
    intro n
    induction n with
    | zero =>
        intro v Α mode hsize
        omega
    | succ n ih =>
        intro v Α mode hsize hwf hunique hfrozen
        have listKey : ∀ vs : List Value,
            sizeOf (Value.tuple vs) < n + 1 →
            (∀ i (hi : i < vs.length),
              vs[i].WellFormed D Δ Γ Α mode ∧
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
        | resBorrow | cyclicResBorrow => exact hfrozen
        | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
            exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.1, hfrozen.2.2.2.1,
              ih (by simp at hsize; omega) hwf.2.2.2.1
                (fun hr => hunique (.resLoan rfl rfl hr)) hfrozen.2.2.2.2.1, hfrozen.2.2.2.2.2⟩
        | activatedResLoan α p t β f c =>
            exact ⟨hfrozen.1, hfrozen.2.1, ih (by simp at hsize; omega) hwf.2.2.1
              (fun hr => hunique (.activatedResLoan rfl rfl hr)) hfrozen.2.2.1, hfrozen.2.2.2⟩
        | activatedResBorrow α p β f c =>
            exact ⟨hfrozen.1, hfrozen.2.1, ih (by simp at hsize; omega) hwf.2.1
              (fun hr => hunique (.activatedResBorrow rfl rfl hr)) hfrozen.2.2.1, hfrozen.2.2.2⟩
        | cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
            exact ⟨hfrozen.1, hfrozen.2.1, ih (by simp at hsize; omega) hwf.2.2.2.1
              (fun hr => hunique (.cyclicResLoan rfl rfl hr)) hfrozen.2.2.1, hfrozen.2.2.2⟩
        | lit q lv => exact hfrozen
        | fnPtr f τs τ_fn τ_fn_0 => exact hfrozen
        | ifThenElse s b inner τ_i_0 τ =>
            exact ⟨ih (by simp at hsize; omega) hwf.1
              (fun hr => hunique (.ifThenElse rfl rfl hr)) hfrozen.1, hfrozen.2⟩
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
        | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
            exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.1, hfrozen.2.2.2.1,
              ih (by simp at hsize ⊢; omega) hwf.2.2.2.1
                (fun hread =>
                  hunique (.derefMutBorrow rfl rfl hread))
                hfrozen.2.2.2.2⟩
        | pinnedMutBorrow => exact hfrozen.1.elim
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
            cases ov with
            | none => exact hfrozen
            | some inner =>
                simp only [Value.dissolveAt, Value.Frozen] at hfrozen ⊢
                exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.1, hfrozen.2.2.2.1,
                  hfrozen.2.2.2.2.1, ih
                  (by
                    simp only [Value.deadMutBorrow.sizeOf_spec,
                      Option.some.sizeOf_spec] at hsize
                    omega)
                  hwf.2.2.2.2.2.2.2.2.2
                  (fun hread => hunique (.deadMutBorrow rfl rfl hread))
                  hfrozen.2.2.2.2.2⟩
        | cyclicMutLoan vis ℓ Α_c α τ'_f τ's =>
            by_cases hℓ : ℓ = ℓ₀
            · subst hℓ
              obtain ⟨rfl, rfl⟩ := hunique (Q := []) (.base rfl rfl)
              simpa only [Value.dissolveAt, ↓reduceIte] using
                hdata.restoredFrozen hfrozen
            · simpa only [Value.dissolveAt, hℓ, ↓reduceIte] using
                hfrozen
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner =>
            /- A cyclic mutable borrow retains a *dead* lifetime, and a frozen
               lifetime is live, so this case is vacuous. -/
            exfalso
            cases β with
            | none => exact hfrozen.1
            | some b =>
                exact hwf.2.1.not_live (Γ.frozenLive hfrozen.1)
        | virtualMutLoan α₀ α inner τ'_f τ's =>
            have hinnerWf : inner.WellFormed D Δ Γ Α mode := by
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
        | shrLoan vis ℓ α inner =>
            exact ⟨hfrozen.1,
              ih (by simp at hsize ⊢; omega) hwf.2
                (fun hread => hunique (.shrLoan rfl rfl hread))
                hfrozen.2⟩
        | shrBorrow => exact hfrozen
        | deadShrBorrow α τ₀ τ ov =>
            cases ov with
            | none => exact hfrozen
            | some inner =>
                simp only [Value.dissolveAt, Value.Frozen] at hfrozen ⊢
                exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.1, ih
                  (by
                    simp only [Value.deadShrBorrow.sizeOf_spec,
                      Option.some.sizeOf_spec] at hsize
                    omega)
                  hwf.2.2.2.2.2.2
                  (fun hread => hunique (.deadShrBorrow rfl rfl hread))
                  hfrozen.2.2.2⟩
        | box inner =>
            simp only [Value.dissolveAt, Value.Frozen] at hfrozen ⊢
            exact ih
              (by simp only [Value.box.sizeOf_spec] at hsize; omega)
              hwf
              (fun hread => hunique (.derefBox rfl rfl hread))
              hfrozen
        | adt T n? cons αs τ's vs =>
            exact ⟨listKey vs (by simp at hsize ⊢; omega)
                (fun i hi =>
                  ⟨Values.WellFormed.get hwf.adt_values i hi,
                    fun hread =>
                      hunique (.fieldAdt rfl
                        (List.getElem?_eq_getElem hi) rfl hread)⟩)
                hfrozen.1, hfrozen.2⟩
        | variants T n? τ's vs V =>
            exact ⟨listKey vs (by simp at hsize ⊢; omega)
                (fun i hi =>
                  ⟨Values.WellFormed.get hwf.2.2 i hi,
                    fun hread =>
                      hunique (.fieldVariants rfl
                        (List.getElem?_eq_getElem hi) rfl hread)⟩)
                hfrozen.1, hfrozen.2⟩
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
  intro v Α hwf hunique hfrozen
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
    (Α : BC.LftSet) (ℓ₀ : LoanId) (v_f : Value) (source : Value)
    (allowDead : Bool := false) : Prop where
  wellFormed : (Value.dissolveAt ℓ₀ v_f source).WellFormed D Δ Γ Α allowDead
  subtypeBack : BC.Subtype D Δ.toBC Γ Α
    (Value.dissolveAt ℓ₀ v_f source).toBC source.toBC
  shape : (Value.dissolveAt ℓ₀ v_f source).toBC.shape = source.toBC.shape
  sharedView : ∀ {Γ' : LftCtx} {τ : BC.Ty},
    BC.Ctx.Le Γ Γ' →
    SharedSubtypeVT D Δ Γ' source τ →
    SharedSubtypeVT D Δ Γ' (Value.dissolveAt ℓ₀ v_f source) τ

private theorem Values.wellFormed_of_get {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length), Value.WellFormed D Δ Γ Α vs[i] allowDead) :
    Values.WellFormed D Δ Γ Α vs allowDead := by
  induction vs with
  | nil => trivial
  | cons head tail ih =>
      refine ⟨h 0 (by simp), ih (fun i hi => ?_)⟩
      have hsucc := h (i + 1) (by simpa using hi)
      rw [List.getElem_cons_succ] at hsucc
      exact hsucc

/-- A rewriting whose BC image is a subtype of the original's preserves
    `CompatType`, because compatibility is exactly equality of BC shapes. -/
private theorem CompatType.ofSubtypeBack (hD : D.WellFormed) {Γ : LftCtx} {allowDead : Bool}
    {Α Α' : BC.LftSet} {source target : Value} {σ : BC.Ty}
    (hsourceWf : source.WellFormed D Δ Γ Α allowDead)
    (htargetWf : target.WellFormed D Δ Γ Α' allowDead)
    (hback : BC.Subtype D Δ.toBC Γ Α' target.toBC source.toBC)
    (hcompat : CompatType D source σ) :
    CompatType D target σ := by
  have hwfσ : BC.Ty.WellFormedL D Δ.toBC σ :=
    hcompat.wellFormedL_target hD hsourceWf
  have hsourceShape : source.toBC.shape = σ.shape :=
    hcompat.toShape
  have hshape : target.toBC.shape = source.toBC.shape :=
    (hback.toCompatRec hD htargetWf.toBC htargetWf.toBC_closed).toShape
  exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
    ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
    (hshape.trans hsourceShape)

/-- `HasType.ofSubtypeBack` with the backward subtyping step taken at the
    *ambient* index instead of `∅`; transitivity composes at whatever index the
    two steps share, and the descent here supplies the step at the ambient one.
    (A private copy of `Preserve.lean`'s `HasType.ofSubtypeBack_alpha`.) -/
private theorem HasType.ofSubtypeBack_alpha {Γ : LftCtx}
    {Α : BC.LftSet} {source target : Value}
    {τ : BC.Ty}
    (hback : BC.Subtype D Δ.toBC Γ Α target.toBC source.toBC)
    (h : HasType D Δ Γ Α source τ) :
    HasType D Δ Γ Α target τ := by
  exact BC.Subtype.trans hback h

/-- **The BC image moves down at every index.** Dissolving changes the BC
    image only at the dissolved cyclic mutable borrow, whose lifetime becomes
    `none` (`β` is dead, so `none ≤ β`); at the dissolved loan the restored
    value realizes the latest future view verbatim. Neither change depends on
    the subtyping index, so the relation holds at every `Α` — in particular at
    the filtered and empty indices the BC rules require below a borrow. -/
private theorem Value.dissolveAt_toBC_subtype_any {Γ : LftCtx}
    {ℓ₀ : LoanId} {τ_f : BC.Ty} {τs : List BC.Ty} {v_f : Value}
    (hto : v_f.toBC = latestFuture τ_f τs) :
    ∀ (n : Nat) {v : Value} {Α_w : BC.LftSet} {mode : Bool},
      sizeOf v = n → v.WellFormed D Δ Γ Α_w mode →
      Value.DissolveUnique ℓ₀ τ_f τs v → ∀ (Α : BC.LftSet),
      BC.Subtype D Δ.toBC Γ Α (Value.dissolveAt ℓ₀ v_f v).toBC v.toBC := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro v Α_w mode hsize hwf hunique Α
  cases v with
  | lit q l => exact .refl
  | resLoan res ℓ a₀ α p c vis b₀ β f ss =>
      cases res with
      | false =>
          cases vis with
          | false => exact .reflOld (by simp only [Value.dissolveAt, Value.toBC])
          | true => exact .reflOld (by simp only [Value.dissolveAt, Value.toBC])
      | true =>
          have hc := ih (sizeOf c) (by simp at hsize; omega) rfl hwf.2.2.2.1
            (fun hr => hunique (.resLoan rfl rfl hr))
          simp only [Value.dissolveAt, Value.toBC]
          exact .resLoan rfl rfl (.refl) (.refl) (.refl)
            (hc _) (.refl)
  | resBorrow | cyclicResBorrow => exact .refl
  | activatedResLoan | activatedResBorrow | var | virtualMutLoan | fnPtr | pinnedMutBorrow =>
      exact .reflOld (by simp only [Value.dissolveAt, Value.toBC])
  | cyclicResLoan vis =>
      cases vis with
      | false | true => exact .reflOld (by simp only [Value.dissolveAt, Value.toBC])
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none => exact .refl
      | some inner => exact .reflOld (by simp only [Value.dissolveAt, Value.toBC])
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => exact .refl
      | some inner => exact .reflOld (by simp only [Value.dissolveAt, Value.toBC])
  | bot inner τ =>
      cases inner with
      | none => exact .refl
      | some inner => exact .reflOld (by simp only [Value.dissolveAt, Value.toBC])
  | mutLoan | shrBorrow => exact .refl
  | tuple vs =>
      simp only [Value.dissolveAt, Values.dissolveAt_eq_map, Value.toBC]
      exact .tuple rfl rfl (by simp) (fun i hi => by
        have hiSource : i < vs.length := by simpa using hi
        have hlt := Value.getElem_size_lt vs i hiSource
        simpa only [List.getElem_map] using
          ih (sizeOf vs[i]) (by omega) rfl (Values.WellFormed.get hwf i hiSource)
            (fun hr => hunique (.fieldTuple rfl (List.getElem?_eq_getElem hiSource) rfl hr)) Α)
  | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
      have hi := ih (sizeOf inner) (by simp at hsize ⊢; omega) rfl hwf.2.2.2.1
        (fun hr => hunique (.derefMutBorrow rfl rfl hr))
      simp only [Value.dissolveAt, Value.toBC]
      exact .mutBorrow rfl rfl (.refl) (.refl) (hi _)
  | cyclicMutLoan vis ℓ Α_c α τ'_f τ's =>
      by_cases hℓ : ℓ = ℓ₀
      · obtain ⟨rfl, rfl⟩ := hunique (Q := []) (.base rfl (by rw [hℓ]))
        cases vis with
        | true =>
            simp only [Value.dissolveAt, hℓ, ↓reduceIte, Value.toBC]
            rw [hto]
            exact .refl
        | false =>
            simp only [Value.dissolveAt, hℓ, ↓reduceIte, Value.toBC, Bool.false_eq_true]
            rw [hto]
            exact .refl
      · simp only [Value.dissolveAt, hℓ, ↓reduceIte]
        exact .refl
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner =>
      by_cases hℓ : ℓ = ℓ₀
      · simp only [Value.dissolveAt, hℓ, ↓reduceIte, Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe hwf.2.1) (.refl) (.refl)
      · simp only [Value.dissolveAt, hℓ, ↓reduceIte, Value.toBC]
        exact .refl
  | fakeMutLoan α inner =>
      have hi := ih (sizeOf inner) (by simp at hsize ⊢; omega) rfl hwf
        (fun hr => hunique (.fakeMutLoan rfl rfl hr))
      simpa only [Value.dissolveAt, Value.toBC] using
        BC.SubtypeM.mutLoan rfl rfl (.refl) (hi Α)
  | shrLoan vis ℓ α inner =>
      have hi := ih (sizeOf inner) (by simp at hsize ⊢; omega) rfl hwf.2
        (fun hr => hunique (.shrLoan rfl rfl hr))
      cases vis with
      | false => simpa only [Value.dissolveAt, Value.toBC] using hi Α
      | true =>
          simpa only [Value.dissolveAt, Value.toBC] using
            BC.SubtypeM.shrLoan rfl rfl (.refl) (hi _)
  | box inner =>
      have hi := ih (sizeOf inner) (by simp only [Value.box.sizeOf_spec] at hsize; omega)
        rfl hwf (fun hr => hunique (.derefBox rfl rfl hr))
      simpa only [Value.dissolveAt, Value.toBC] using BC.SubtypeM.box rfl rfl (hi Α)
  | adt T n? cons αs τ's vs =>
      cases cons with
      | false =>
          cases αs with
          | none => exact .reflOld (by simp [Value.dissolveAt, Value.toBC])
          | some hdr =>
              obtain ⟨lfts, θ₀⟩ := hdr
              exact .reflOld (by simp [Value.dissolveAt, Value.toBC])
      | true =>
          simp only [Value.dissolveAt, Values.dissolveAt_eq_map, Value.toBC]
          exact .cons rfl rfl rfl (fun _ _ => .refl)
            (by simp)
            (fun k hk => by
              have hkSource : k < vs.length := by simpa using hk
              have hlt := Values.getElem_sizeOf_lt vs k hkSource
              simp only [Value.adt.sizeOf_spec] at hsize
              simpa only [List.getElem_map] using
                ih (sizeOf vs[k]) (by omega) rfl
                  (Values.WellFormed.get hwf.adt_values k hkSource)
                  (fun hr => hunique (.fieldAdt rfl (List.getElem?_eq_getElem hkSource) rfl hr)) Α)
  | variants T n? τ's vs V =>
      simp only [Value.dissolveAt, Values.dissolveAt_eq_map, Value.toBC]
      obtain ⟨T_dF, -, -, hbcF, -⟩ := hwf.2.1
      refine BC.SubtypeM.variants_set_fields_of_set hbcF (by simp) (fun k hk _ => ?_)
      have hkSource : k < vs.length := by simpa using hk
      have hlt := Values.getElem_sizeOf_lt vs k hkSource
      simp only [Value.variants.sizeOf_spec] at hsize
      simpa only [List.getElem_map] using
        ih (sizeOf vs[k]) (by omega) rfl
          (Values.WellFormed.get hwf.2.2 k hkSource)
          (fun hr => hunique (.fieldVariants rfl (List.getElem?_eq_getElem hkSource) rfl hr)) Α
  | ifThenElse s b inner τ_i_0 τ =>
      have hi := ih (sizeOf inner) (by simp at hsize; omega) rfl hwf.1
        (fun hr => hunique (.ifThenElse rfl rfl hr))
      cases b with
      | false =>
          simpa only [Value.dissolveAt, Value.toBC, Bool.false_eq_true, if_false] using
            BC.SubtypeM.ifThenElse (s := s) rfl rfl (.refl) (hi Α)
      | true =>
          simpa only [Value.dissolveAt, Value.toBC, if_true] using
            BC.SubtypeM.ifThenElse (s := s) rfl rfl (hi Α) (.refl)

/-- The contexts in which the forgettability of the fields of folded values is checked, when
    their hidden lifetimes are live in `Γ`: `Γ` extended by anchor constraints only, with the
    same live and frozen lifetimes. -/
private def DissolveFieldCtx (Γ Γf : LftCtx) : Prop :=
  BC.Ctx.Le Γ Γf ∧ (∀ x, x ∈ Γf.live ↔ x ∈ Γ.live) ∧ Γf.frozen = Γ.frozen

private theorem DissolveFieldCtx.refl (Γ : LftCtx) : DissolveFieldCtx Γ Γ :=
  ⟨BC.Ctx.Le.refl Γ, fun _ => Iff.rfl, rfl⟩

private theorem DissolveFieldCtx.dead_back {Γ Γf : LftCtx} (h : DissolveFieldCtx Γ Γf)
    {α : Option Lifetime} (hd : BC.LftDead Γf α) : BC.LftDead Γ α := by
  cases hd with
  | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
  | dead hdeq hn => cases hdeq; exact .dead rfl fun hl => hn ((h.2.1 _).2 hl)

/-- The field context `Γf ∪ {η⃗, ζ ≤ η⃗}` of a folded value whose hidden lifetimes are live in
    `Γ`. -/
private theorem DissolveFieldCtx.extend {Γ Γf : LftCtx} (h : DissolveFieldCtx Γ Γf)
    {ηs : List Lifetime} (ζ : Option Lifetime) (hη : ∀ η ∈ ηs, η ∈ Γ.live) :
    BC.Ctx.Le Γf (Γf.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
        (⟨some ζ, some η⟩ : BC.LftOptConstraint))) ∧
      DissolveFieldCtx Γ (Γf.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
        (⟨some ζ, some η⟩ : BC.LftOptConstraint))) := by
  have hC := BC.anchorConstraints_longer ζ ηs
  have hlive : ∀ x, x ∈ (Γf.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
      (⟨some ζ, some η⟩ : BC.LftOptConstraint))).live ↔ x ∈ Γf.live := by
    intro x
    rw [BC.LftCtx.mem_extend_live_iff_of_longer hC]
    exact ⟨fun hx => hx.elim id fun hx => (h.2.1 x).2 (hη x hx), Or.inl⟩
  have hle : BC.Ctx.Le Γf (Γf.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
      (⟨some ζ, some η⟩ : BC.LftOptConstraint))) :=
    ⟨fun _ hc => .assum (BC.LftCtx.constraints_subset_extend_of_longer hC hc),
      fun x hx => .dead rfl fun hl => hx ((hlive x).1 hl)⟩
  refine ⟨hle, h.1.trans hle, fun x => (hlive x).trans (h.2.1 x), ?_⟩
  rw [BC.LftCtx.extend_eq_extendPre_of_longer hC]
  exact h.2.2

/-- The dissolve side condition moves to a context with more orderings and deaths. -/
private theorem Value.DissolveSide.ctxLe {Γ Γ' : LftCtx} {ℓ₀ : LoanId} {Α_l Α : BC.LftSet}
    {inside : Bool} {v : Value} (h : Value.DissolveSide Γ ℓ₀ Α_l Α inside v)
    (hle : BC.Ctx.Le Γ Γ') : Value.DissolveSide Γ' ℓ₀ Α_l Α inside v := by
  rcases h with h | h | h | ⟨Γa, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl fun β hβ =>
      (h β hβ).imp hle.lftDead fun ⟨γ, hγ, hl⟩ => ⟨γ, hγ, hle.lftLe hl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Γa, fun hr β hβ =>
      (h hr β hβ).imp hle.lftDead fun ⟨γ, hγ, hl⟩ => ⟨γ, hγ, hle.lftLe hl⟩⟩))

private theorem hidden_live_of_read {Γ : LftCtx} {v w : Value} {P : PathElems}
    (hhid : ∀ η ∈ v.hidden, η ∈ Γ.live) (hr : Read v P w) : ∀ η ∈ w.hidden, η ∈ Γ.live :=
  fun η h => hhid η (hr.hidden_subset η h)

/-- **The structural forgettability transport, one step.** Forgettability is a
    judgement on the value alone, and `Value.WellFormed`'s `.var` clause states
    its forgettability obligation at the *fixed* index `∅` while the ambient
    well-formedness sits at `Α`. A `toBC` round trip therefore cannot rebuild
    that clause after the rewriting — `BC.Subtype.forgettable_left` ties the two
    indices — so the transport is done structurally, by induction on the
    forgettability derivation itself. The two induction hypotheses are the ones
    of `Value.dissolveAt_bundle`; only `Forgettable-MutableBorrow` needs the
    mutable half, and only at the strictly smaller borrowed value. -/
private theorem Value.forgettable_dissolveAt_step {Γ : LftCtx} {Α_l : BC.LftSet} {allowDead : Bool}
    {Λ : Finset LoanId}
    {ℓ₀ : LoanId} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c v_f : Value}
    (hD : D.WellFormed)
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f Α_l allowDead)
    {Γv : LftCtx} (hvf : v_f.AllValidLifetimes Γv)
    {n : Nat}
    (ihw : ∀ m, m < n → ∀ {w : Value} {Α₀ : BC.LftSet},
      w.WellFormed D Δ Γ Α₀ allowDead →
      Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α₀ w →
      sizeOf w = m → w.AllValidLifetimes Γv → (∀ η ∈ w.hidden, η ∈ Γ.live) →
      (Value.dissolveAt ℓ₀ v_f w).WellFormed D Δ Γ Α₀ allowDead ∧
        BC.Subtype D Δ.toBC Γ Α₀
          (Value.dissolveAt ℓ₀ v_f w).toBC w.toBC)
    (ihf : ∀ m, m < n →
      ∀ {w : Value} {Γf : LftCtx} {Α_w Α' : BC.LftSet} {inside : Bool},
      w.WellFormed D Δ Γ Α_w allowDead →
      Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_w w →
      Value.DissolveSide Γf ℓ₀ Α_l Α' inside w →
      sizeOf w = m →
      Forgettable D Δ Γf Α' inside w → w.AllValidLifetimes Γv →
      DissolveFieldCtx Γ Γf → (∀ η ∈ w.hidden, η ∈ Γ.live) →
      Forgettable D Δ Γf Α' inside (Value.dissolveAt ℓ₀ v_f w))
    (ihfT : ∀ m, m < n →
      ∀ {w : Value} {Γf : LftCtx} {Α_w Α' : BC.LftSet} {inside : Bool},
      w.WellFormed D Δ Γ Α_w true →
      Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_w w →
      Value.DissolveSide Γf ℓ₀ Α_l Α' inside w →
      sizeOf w = m →
      Forgettable D Δ Γf Α' inside w → w.AllValidLifetimes Γv →
      DissolveFieldCtx Γ Γf → (∀ η ∈ w.hidden, η ∈ Γ.live) →
      Forgettable D Δ Γf Α' inside (Value.dissolveAt ℓ₀ v_f w))
    {v : Value} (hsize : sizeOf v = n)
    {Γf : LftCtx} {Α_w Α : BC.LftSet} {inside : Bool}
    (hwf : v.WellFormed D Δ Γ Α_w allowDead)
    (hunique : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_w v)
    (hside : Value.DissolveSide Γf ℓ₀ Α_l Α inside v)
    (hf : Forgettable D Δ Γf Α inside v) (hval : v.AllValidLifetimes Γv)
    (hΓf : DissolveFieldCtx Γ Γf) (hhid : ∀ η ∈ v.hidden, η ∈ Γ.live) :
    Forgettable D Δ Γf Α inside (Value.dissolveAt ℓ₀ v_f v) := by
  cases hf with
  | @ifThenElse _ Α inside source inner s b τ_i_0 τ hv hc ht =>
      subst hv
      exact .ifThenElse rfl
        (ihf (sizeOf inner) (by simp at hsize; omega) hwf.1
          (fun hr => hunique (.ifThenElse rfl rfl hr))
          (hside.step (fun _ _ hr => .ifThenElse rfl rfl hr) fun _ _ => rfl) rfl hc hval.1 hΓf
          (hidden_live_of_read hhid (.ifThenElse rfl rfl (.base rfl rfl)))) ht
  | @pinnedMutBorrow _ _ _ _ inner ℓ α₀ β_c τ_p_0 τ_p τ_c hv hs hc =>
      subst hv
      have hocc : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l
          (BC.LftSet.filterLe Γ (some α₀) Α_w) inner :=
        fun hread => hunique (.pinnedMutBorrow rfl rfl hread)
      simp only [Value.dissolveAt]
      exact .pinnedMutBorrow rfl hs
        (ihfT (sizeOf inner) (by simp at hsize; omega) hwf.2.2.2.1 hocc
          (Value.DissolveSide.inside rfl) rfl hc hval.2.2.2.2.2 hΓf
          (hidden_live_of_read hhid (.pinnedMutBorrow rfl rfl (.base rfl rfl))))
  | @resLoan _ Α inside source current res vis ℓ a₀ b₀ α β p f ss hv hty hc hfuture =>
      subst hv
      have hocc : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l
          (BC.LftSet.filterLe Γ (some a₀) Α_w) current :=
        fun hr => hunique (.resLoan rfl rfl hr)
      have hhc := hidden_live_of_read hhid (.resLoan rfl rfl (.base rfl rfl))
      have hw := ihw (sizeOf current) (by simp at hsize; omega) hwf.2.2.2.1 hocc rfl
        hval.2.2.2.2.1 hhc
      have hw0 : BC.Subtype D Δ.toBC Γ ∅
          (Value.dissolveAt ℓ₀ v_f current).toBC current.toBC :=
        Value.dissolveAt_toBC_subtype_any hdata.restoredToBC _ rfl hwf.2.2.2.1 hocc.toUnique ∅
      exact .resLoan rfl
        (BC.SubtypeM.trans (hw0.mono (hΓf.1.trans (BC.Ctx.Le.kill_self Γf α))) hty)
        (ihf (sizeOf current) (by simp at hsize; omega) hwf.2.2.2.1 hocc (.inside rfl) rfl hc
          hval.2.2.2.2.1 hΓf hhc)
        hfuture
  | resBorrow hv hf => subst hv; exact .resBorrow rfl hf
  | cyclicResBorrow hv hf => subst hv; exact .cyclicResBorrow rfl hf
  | cyclicResLoan hv hf => subst hv; exact .cyclicResLoan rfl hf
  | @activatedResLoan _ Α inside source current α β p c f hv ht hc =>
      subst hv
      exact .activatedResLoan rfl ht
        (ihf (sizeOf current) (by simp at hsize; omega) hwf.2.2.1
          (fun hr => hunique (.activatedResLoan rfl rfl hr))
          (hside.step (fun _ _ hr => .activatedResLoan rfl rfl hr) fun _ _ => rfl) rfl hc hval.2.2.1 hΓf
          (hidden_live_of_read hhid (.activatedResLoan rfl rfl (.base rfl rfl))))
  | @activatedResBorrow _ Α inside source current α β p f hv ht hc =>
      subst hv
      exact .activatedResBorrow rfl ht
        (ihf (sizeOf current) (by simp at hsize; omega) hwf.2.1
          (fun hr => hunique (.activatedResBorrow rfl rfl hr))
          (hside.step (fun _ _ hr => .activatedResBorrow rfl rfl hr) fun _ _ => rfl) rfl hc hval.2.2.1 hΓf
          (hidden_live_of_read hhid (.activatedResBorrow rfl rfl (.base rfl rfl))))
  | @var _ _ _ _ inner name hv hconstraint =>
      subst hv
      simp only [Value.dissolveAt]
      exact .var rfl hconstraint
  | lit hv =>
      subst hv
      simp only [Value.dissolveAt]
      exact .lit rfl
  | fnPtr hv =>
      subst hv
      simp only [Value.dissolveAt]
      exact .fnPtr rfl
  | @tuple _ _ _ _ vs hv hcomponents =>
      subst hv
      simp only [Value.dissolveAt, Values.dissolveAt_eq_map]
      refine .tuple rfl (fun i hi => ?_)
      have hiSource : i < vs.length := by simpa using hi
      have hstep := ihf (sizeOf vs[i])
        (by
          have hlt := Value.getElem_size_lt vs i hiSource
          omega)
        (Values.WellFormed.get hwf i hiSource)
        (hunique.fieldTuple hiSource)
        (hside.step (fun _ _ hread =>
          .fieldTuple rfl (List.getElem?_eq_getElem hiSource) rfl hread)
          fun _ _ => by simp only [Value.alphaAt, List.getElem?_eq_getElem hiSource])
        rfl (hcomponents i hiSource) (Values.AllValidLifetimes.get hval i hiSource) hΓf
        (hidden_live_of_read hhid
          (.fieldTuple rfl (List.getElem?_eq_getElem hiSource) rfl (.base rfl rfl)))
      simpa only [List.getElem_map] using hstep
  | @mutBorrow _ _ _ _ inner ℓ β₀ β τ_p_0 τ_p hv hsub hinner =>
      subst hv
      simp only [Value.dissolveAt]
      have hunique_inner : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l
          (BC.LftSet.filterLe Γ (some β₀) Α_w) inner :=
        fun hread => hunique (.derefMutBorrow rfl rfl hread)
      have hres := ihw (sizeOf inner)
        (by
          simp only [Value.mutBorrow.sizeOf_spec] at hsize
          omega)
        hwf.2.2.2.1
        (hunique_inner) rfl hval.2.2.2.2
        (hidden_live_of_read hhid (.derefMutBorrow rfl rfl (.base rfl rfl)))
      refine .mutBorrow rfl ?_ ?_
      · have hres0 : BC.Subtype D Δ.toBC Γ ∅
            (Value.dissolveAt ℓ₀ v_f inner).toBC inner.toBC :=
          Value.dissolveAt_toBC_subtype_any hdata.restoredToBC _ rfl hwf.2.2.2.1
            hunique_inner.toUnique ∅
        refine BC.Subtype.trans
          (hres0.mono (hΓf.1.trans (BC.Ctx.Le.kill_self Γf β))) ?_
        exact hsub
      · exact ihf (sizeOf inner)
          (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega)
          hwf.2.2.2.1 hunique_inner (Value.DissolveSide.inside rfl)
          rfl hinner hval.2.2.2.2 hΓf
          (hidden_live_of_read hhid (.derefMutBorrow rfl rfl (.base rfl rfl)))
  | deadMutBorrow hv hbc =>
      subst hv
      rename_i ov
      cases ov with
      | none => exact .deadMutBorrow rfl hbc
      | some inner =>
          simp only [Value.dissolveAt]
          exact .deadMutBorrow rfl hbc
  | mutLoan hv hbc =>
      subst hv
      simp only [Value.dissolveAt]
      exact .mutLoan rfl hbc
  | @cyclicMutLoan _ _ _ _ vis ℓ Α_c β τ'_f τ's hv hbc =>
      subst hv
      by_cases hℓ : ℓ = ℓ₀
      · obtain ⟨rfl, rfl, _⟩ :=
          hunique (Q := []) (.base rfl (by rw [hℓ]))
        obtain ⟨hbcInner, hallow⟩ :=
          bcForgettable_mutLoanLatest_inside_inv hD hwf.2.2.2.1 hwf.2.2.2.2 hbc
        have hrestoredWf := hdata.restoredWf.mono (hrev := fun η _ hl => (hΓf.2.1 η).2 hl) hD
          hΓf.1 (fun _ h => hΓf.2.2 ▸ h) (fun _ α hd => hΓf.dead_back hd)
        have hHLf : v_f.HiddenLive Γf := fun η hη => (hΓf.2.1 η).2 (hdata.restoredHL η hη)
        have hADf : v_f.AnchorsDead Γf := hdata.restoredAD.mono fun _ hd => by
          cases hd with
          | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
          | dead hdeq hn => cases hdeq; exact .dead rfl fun hl => hn ((hΓf.2.1 _).1 hl)
        have hrestored : Forgettable D Δ Γf Α inside v_f := by
          rcases hside with hins | habs | hle | ⟨Γa, hocc⟩
          · subst hins
            exact (transportForgettableBackward (hHL := hHLf) (hanc := hADf)
              hD hrestoredWf hvf
              hdata.restoredToBC
              hbcInner.change_alpha_inside).change_alpha_inside
          · exact (habs (Q := []) (.base rfl (by rw [hℓ]))).elim
          · exact transportForgettableBackward (hanc := hADf) (hHL := hHLf) hD
              (hrestoredWf.change_alpha hle hHLf) hvf hdata.restoredToBC hbcInner
          · have hle : ∀ β ∈ Α_l, BC.LftDead Γf β ∨ ∃ γ ∈ Α, BC.LftLe Γf β γ := fun β hβ => by
              simpa only [Value.alphaAt] using hocc (Q := []) (.base rfl (by rw [hℓ])) β hβ
            exact transportForgettableBackward (hanc := hADf) (hHL := hHLf) hD
              (hrestoredWf.change_alpha hle hHLf) hvf hdata.restoredToBC hbcInner
        simp only [Value.dissolveAt, hℓ, ↓reduceIte]
        cases vis with
        | false => exact hrestored
        | true => exact .fakeMutLoan rfl hallow hrestored
      · simp only [Value.dissolveAt, hℓ, ↓reduceIte]
        exact .cyclicMutLoan rfl hbc
  | @cyclicMutBorrow _ _ _ _ inner ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c hv hsub hbc =>
      subst hv
      by_cases hℓ : ℓ = ℓ₀
      · simp only [Value.dissolveAt, hℓ, ↓reduceIte]
        exact .deadMutBorrow rfl (hsub.mono (BC.Ctx.Le.kill_self Γf none))
      · simp only [Value.dissolveAt, hℓ, ↓reduceIte]
        have hocc : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_c inner :=
          fun hread => hunique (.cyclicMutBorrow rfl rfl hread)
        exact .cyclicMutBorrow rfl hsub
          (ihfT (sizeOf inner) (by simp at hsize; omega) hwf.2.2.2.1 hocc
            (Value.DissolveSide.inside rfl) rfl hbc hval.2.2.2.2.2.2 hΓf
            (hidden_live_of_read hhid (.cyclicMutBorrow rfl rfl (.base rfl rfl))))
  | @virtualMutLoan _ _ _ _ inner β₀ β τ'_f τ's hv hbc hinner =>
      subst hv
      simp only [Value.dissolveAt]
      refine .virtualMutLoan rfl hbc ?_
      have hinnerWf : inner.WellFormed D Δ Γ Α_w allowDead := by
        simp only [Value.WellFormed] at hwf
        exact hwf.1
      exact ihf (sizeOf inner)
        (by
          simp only [Value.virtualMutLoan.sizeOf_spec] at hsize
          omega)
        hinnerWf
        (fun hread => hunique (.virtualMutLoan rfl rfl hread))
        (hside.step (fun _ _ hread => .virtualMutLoan rfl rfl hread) fun _ _ => rfl)
        rfl hinner hval.2.2.1 hΓf
        (hidden_live_of_read hhid (.virtualMutLoan rfl rfl (.base rfl rfl)))
  | @fakeMutLoan _ _ _ _ inner β hv hallow hinner =>
      subst hv
      simp only [Value.dissolveAt]
      refine .fakeMutLoan rfl hallow ?_
      exact ihf (sizeOf inner)
        (by
          simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
          omega)
        hwf
        (fun hread => hunique (.fakeMutLoan rfl rfl hread))
        (hside.step (fun _ _ hread => .fakeMutLoan rfl rfl hread) fun _ _ => rfl)
        rfl hinner hval.2 hΓf
        (hidden_live_of_read hhid (.fakeMutLoan rfl rfl (.base rfl rfl)))
  | @shrLoan _ _ _ _ inner vis ℓ β hv hallow hinner =>
      subst hv
      simp only [Value.dissolveAt]
      refine .shrLoan rfl hallow ?_
      exact ihf (sizeOf inner)
        (by
          simp only [Value.shrLoan.sizeOf_spec] at hsize
          omega)
        hwf.2
        (fun hread => hunique (.shrLoan rfl rfl hread))
        hside.shrLoan
        rfl hinner hval.2 hΓf
        (hidden_live_of_read hhid (.shrLoan rfl rfl (.base rfl rfl)))
  | shrBorrow hv =>
      subst hv
      simp only [Value.dissolveAt]
      exact .shrBorrow rfl
  | deadShrBorrow hv =>
      subst hv
      rename_i ov
      cases ov with
      | none => exact .deadShrBorrow rfl
      | some inner =>
          simp only [Value.dissolveAt]
          exact .deadShrBorrow rfl
  | @box _ _ _ _ inner hv hinner =>
      subst hv
      simp only [Value.dissolveAt]
      refine .box rfl ?_
      exact ihf (sizeOf inner)
        (by
          simp only [Value.box.sizeOf_spec] at hsize
          omega)
        hwf
        (fun hread => hunique (.derefBox rfl rfl hread))
        (Value.DissolveSide.inside rfl)
        rfl hinner hval hΓf
        (hidden_live_of_read hhid (.derefBox rfl rfl (.base rfl rfl)))
  | @adt _ _ _ _ T T_d n cons αs σs vs ηs ζ φ Γ_h hv hd hlenα hlenτ hm
      hlenvs hclause hΓh hfields =>
      subst hv
      subst hΓh
      simp only [Value.dissolveAt, Values.dissolveAt_eq_map]
      refine .adt rfl hd hlenα hlenτ hm (by simpa using hlenvs)
        hclause rfl (fun k hk => ?_)
      have hkSource : k < vs.length := by simpa using hk
      have hηlive : ∀ η ∈ ηs, η ∈ Γ.live := fun η hη => hhid η (by simp [Value.hidden, hη])
      obtain ⟨hle, hΓh⟩ := hΓf.extend ζ hηlive
      have hvs : Values.AllValidLifetimes Γv vs := by
        cases αs with
        | none => exact hval.2
        | some _ => exact hval.2.2.2.2
      have hstep := ihf (sizeOf vs[k])
        (by
          have hlt := Values.getElem_sizeOf_lt vs k hkSource
          simp only [Value.adt.sizeOf_spec] at hsize
          omega)
        (Values.WellFormed.get hwf.adt_values k hkSource)
        (hunique.fieldAdt hkSource)
        ((hside.step (fun _ _ hread =>
          .fieldAdt rfl (List.getElem?_eq_getElem hkSource) rfl hread)
          fun _ _ => by simp only [Value.alphaAt, List.getElem?_eq_getElem hkSource]).ctxLe hle)
        rfl (hfields k hkSource) (Values.AllValidLifetimes.get hvs k hkSource) hΓh
        (hidden_live_of_read hhid
          (.fieldAdt rfl (List.getElem?_eq_getElem hkSource) rfl (.base rfl rfl)))
      simpa only [List.getElem_map] using hstep
  | @variants _ _ _ _ T n σs vs V hv hfields hbc =>
      subst hv
      simp only [Value.dissolveAt, Values.dissolveAt_eq_map]
      refine .variants rfl (fun k hk => ?_) hbc
      have hkSource : k < vs.length := by simpa using hk
      have hstep := ihf (sizeOf vs[k])
        (by
          have hlt := Values.getElem_sizeOf_lt vs k hkSource
          simp only [Value.variants.sizeOf_spec] at hsize
          omega)
        (Values.WellFormed.get hwf.2.2 k hkSource)
        (hunique.fieldVariants hkSource)
        (hside.step (fun _ _ hread =>
          .fieldVariants rfl (List.getElem?_eq_getElem hkSource) rfl hread)
          fun _ _ => by simp only [Value.alphaAt, List.getElem?_eq_getElem hkSource])
        rfl (hfields k hkSource) (Values.AllValidLifetimes.get hval.1 k hkSource) hΓf
        (hidden_live_of_read hhid
          (.fieldVariants rfl (List.getElem?_eq_getElem hkSource) rfl (.base rfl rfl)))
      simpa only [List.getElem_map] using hstep
  | @bot _ _ _ _ inner τ hv =>
      subst hv
      cases inner with
      | none => exact .bot rfl
      | some inner => exact .bot rfl

/-- **W4, the mutable half of the bundle.**  `Value.dissolveAt` preserves
    well-formedness and moves the BC image *down*. -/
private theorem Value.dissolveAt_bundle {Γ : LftCtx} {Λ : Finset LoanId} {Α_l : BC.LftSet} {allowDead : Bool}
    {ℓ₀ : LoanId} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c v_f : Value}
    (hD : D.WellFormed)
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f Α_l allowDead)
    {Γv : LftCtx} (hvf : v_f.AllValidLifetimes Γv) :
    ∀ {v : Value}, (∀ η ∈ v.hidden, η ∈ Γ.live) →
      (∀ {Α : BC.LftSet} {mode : Bool}, (allowDead = true → mode = true) →
        v.WellFormed D Δ Γ Α mode →
        Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α v → v.AllValidLifetimes Γv →
        (Value.dissolveAt ℓ₀ v_f v).WellFormed D Δ Γ Α mode ∧
          BC.Subtype D Δ.toBC Γ Α
            (Value.dissolveAt ℓ₀ v_f v).toBC v.toBC) ∧
      (∀ {Γf : LftCtx} {Α_w Α' : BC.LftSet} {inside : Bool} {mode : Bool},
        (allowDead = true → mode = true) →
        v.WellFormed D Δ Γ Α_w mode →
        Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_w v →
        Value.DissolveSide Γf ℓ₀ Α_l Α' inside v →
        Forgettable D Δ Γf Α' inside v → v.AllValidLifetimes Γv →
        DissolveFieldCtx Γ Γf →
        Forgettable D Δ Γf Α' inside (Value.dissolveAt ℓ₀ v_f v)) := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    have ihwGen : ∀ m, m < n → ∀ {w : Value} {Α₀ : BC.LftSet} {mode : Bool},
        (allowDead = true → mode = true) →
        w.WellFormed D Δ Γ Α₀ mode →
        Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α₀ w →
        sizeOf w = m → w.AllValidLifetimes Γv → (∀ η ∈ w.hidden, η ∈ Γ.live) →
        (Value.dissolveAt ℓ₀ v_f w).WellFormed D Δ Γ Α₀ mode ∧
          BC.Subtype D Δ.toBC Γ Α₀
            (Value.dissolveAt ℓ₀ v_f w).toBC w.toBC := by
      intro m hm w Α₀ mode hmode hwf' huniq' hsz hval' hhid'
      exact (ih m hm hsz hhid').1 hmode hwf' huniq' hval'
    have ihfGen : ∀ m, m < n →
        ∀ {w : Value} {Γf : LftCtx} {Α_w Α' : BC.LftSet} {inside : Bool} {mode : Bool},
        (allowDead = true → mode = true) →
        w.WellFormed D Δ Γ Α_w mode →
        Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_w w →
        Value.DissolveSide Γf ℓ₀ Α_l Α' inside w →
        sizeOf w = m →
        Forgettable D Δ Γf Α' inside w → w.AllValidLifetimes Γv →
        DissolveFieldCtx Γ Γf → (∀ η ∈ w.hidden, η ∈ Γ.live) →
        Forgettable D Δ Γf Α' inside (Value.dissolveAt ℓ₀ v_f w) := by
      intro m hm w Γf Α_w Α' inside mode hmode hwf' huniq' hside' hsz hf hval' hΓf' hhid'
      exact (ih m hm hsz hhid').2 hmode hwf' huniq' hside' hf hval' hΓf'
    /- The permissive-mode specialisations, used where the descent enters the
       retained value of a dead or cyclic borrow: `Value.WellFormed` checks
       those at `true` unconditionally. -/
    have ihwT : ∀ m, m < n → ∀ {w : Value} {Α₀ : BC.LftSet},
        w.WellFormed D Δ Γ Α₀ true →
        Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α₀ w →
        sizeOf w = m → w.AllValidLifetimes Γv → (∀ η ∈ w.hidden, η ∈ Γ.live) →
        (Value.dissolveAt ℓ₀ v_f w).WellFormed D Δ Γ Α₀ true ∧
          BC.Subtype D Δ.toBC Γ Α₀
            (Value.dissolveAt ℓ₀ v_f w).toBC w.toBC := by
      intro m hm w Α₀ hwf' huniq' hsz hval' hhid'
      exact ihwGen m hm (fun _ => rfl) hwf' huniq' hsz hval' hhid'
    intro hhid
    refine ⟨?_, ?_⟩
    · intro Α mode hmode hwf hunique hval
      have ihw : ∀ m, m < n → ∀ {w : Value} {Α₀ : BC.LftSet},
          w.WellFormed D Δ Γ Α₀ mode →
          Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α₀ w →
          sizeOf w = m → w.AllValidLifetimes Γv → (∀ η ∈ w.hidden, η ∈ Γ.live) →
          (Value.dissolveAt ℓ₀ v_f w).WellFormed D Δ Γ Α₀ mode ∧
            BC.Subtype D Δ.toBC Γ Α₀
              (Value.dissolveAt ℓ₀ v_f w).toBC w.toBC := by
        intro m hm w Α₀ hwf' huniq' hsz hval' hhid'
        exact ihwGen m hm hmode hwf' huniq' hsz hval' hhid'
      have ihf : ∀ m, m < n →
          ∀ {w : Value} {Γf : LftCtx} {Α_w Α' : BC.LftSet} {inside : Bool},
          w.WellFormed D Δ Γ Α_w mode →
          Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_w w →
          Value.DissolveSide Γf ℓ₀ Α_l Α' inside w →
          sizeOf w = m →
          Forgettable D Δ Γf Α' inside w → w.AllValidLifetimes Γv →
          DissolveFieldCtx Γ Γf → (∀ η ∈ w.hidden, η ∈ Γ.live) →
          Forgettable D Δ Γf Α' inside (Value.dissolveAt ℓ₀ v_f w) := by
        intro m hm w Γf Α_w Α' inside hwf' huniq' hside' hsz hf hval' hΓf' hhid'
        exact ihfGen m hm hmode hwf' huniq' hside' hsz hf hval' hΓf' hhid'
      cases v with
      | resBorrow | cyclicResBorrow => exact ⟨hwf, .refl⟩
      | resLoan res ℓ a₀ α p c vis b₀ β f ss =>
          have hocc : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l
              (BC.LftSet.filterLe Γ (some a₀) Α) c :=
            fun hr => hunique (.resLoan rfl rfl hr)
          have hc := ihw (sizeOf c) (by simp at hsize; omega) hwf.2.2.2.1 hocc rfl
            hval.2.2.2.2.1 (hidden_live_of_read hhid (.resLoan rfl rfl (.base rfl rfl)))
          have hcompat := (hc.2.toCompatRec hD hc.1.toBC hc.1.toBC_closed).trans hwf.2.2.2.2.1
          refine ⟨⟨hwf.1, hwf.2.1, hwf.2.2.1, hc.1, hcompat,
            hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1, ?_, hwf.2.2.2.2.2.2.2.2⟩, ?_⟩
          · intro hvis
            obtain ⟨hd, ht, hf⟩ := hwf.2.2.2.2.2.2.2.1 hvis
            have hc0 : BC.Subtype D Δ.toBC Γ ∅
                (Value.dissolveAt ℓ₀ v_f c).toBC c.toBC :=
              Value.dissolveAt_toBC_subtype_any hdata.restoredToBC _ rfl hwf.2.2.2.1
                hocc.toUnique ∅
            exact ⟨hd, BC.SubtypeM.trans hc0 ht,
              ihf (sizeOf c) (by simp at hsize; omega) hwf.2.2.2.1 hocc (.inside rfl) rfl hf
                hval.2.2.2.2.1 (DissolveFieldCtx.refl Γ)
                (hidden_live_of_read hhid (.resLoan rfl rfl (.base rfl rfl)))⟩
          · cases res with
            | false =>
                cases vis with
                | false => exact .reflOld (by simp only [Value.dissolveAt, Value.toBC])
                | true => exact .reflOld (by simp only [Value.dissolveAt, Value.toBC])
            | true =>
                exact Value.dissolveAt_toBC_subtype_any hdata.restoredToBC _ rfl hwf
                  hunique.toUnique Α
      | activatedResLoan α p c β f inner =>
          have hi := ihw (sizeOf inner) (by simp at hsize; omega) hwf.2.2.1
            (fun hr => hunique (.activatedResLoan rfl rfl hr)) rfl hval.2.2.1
            (hidden_live_of_read hhid (.activatedResLoan rfl rfl (.base rfl rfl)))
          exact ⟨⟨hwf.1, hwf.2.1, hi.1, BC.SubtypeM.trans hi.2 hwf.2.2.2⟩,
            .reflOld (by simp only [Value.dissolveAt, Value.toBC])⟩
      | activatedResBorrow α p β f inner =>
          have hi := ihw (sizeOf inner) (by simp at hsize; omega) hwf.2.1
            (fun hr => hunique (.activatedResBorrow rfl rfl hr)) rfl hval.2.2.1
            (hidden_live_of_read hhid (.activatedResBorrow rfl rfl (.base rfl rfl)))
          exact ⟨⟨hwf.1, hi.1, BC.SubtypeM.trans hi.2 hwf.2.2⟩,
            .reflOld (by simp only [Value.dissolveAt, Value.toBC])⟩
      | cyclicResLoan vis ℓ Α_c b₀ β f ss current =>
          have hocc : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_c current :=
            fun hr => hunique (.cyclicResLoan rfl rfl hr)
          have hi := ihwT (sizeOf current) (by simp at hsize; omega) hwf.2.2.2.1 hocc rfl
            hval.2.2.2.1 (hidden_live_of_read hhid (.cyclicResLoan rfl rfl (.base rfl rfl)))
          have hforget := ihfGen (sizeOf current) (by simp at hsize; omega)
            (fun _ => rfl) hwf.2.2.2.1 hocc (Value.DissolveSide.inside rfl) rfl
            hwf.2.2.2.2.1 hval.2.2.2.1 (DissolveFieldCtx.refl Γ)
            (hidden_live_of_read hhid (.cyclicResLoan rfl rfl (.base rfl rfl)))
          refine ⟨⟨hwf.1, hwf.2.1, hwf.2.2.1, hi.1, hforget, hwf.2.2.2.2.2⟩, ?_⟩
          cases vis with
          | false | true => exact .reflOld (by simp only [Value.dissolveAt, Value.toBC])
      | lit q lv => exact ⟨hwf, .refl⟩
      | fnPtr f τs τ_fn τ_fn_0 => exact ⟨hwf, .refl⟩
      | ifThenElse s b inner τ_i_0 τ =>
          have hinner := ihw (sizeOf inner) (by simp at hsize; omega) hwf.1
            (fun hr => hunique (.ifThenElse rfl rfl hr)) rfl hval.1
            (hidden_live_of_read hhid (.ifThenElse rfl rfl (.base rfl rfl)))
          have hcompat := (hinner.2.toCompatRec hD hinner.1.toBC hinner.1.toBC_closed).trans hwf.2.2.1
          refine ⟨⟨hinner.1, hwf.2.1, hcompat, hwf.2.2.2⟩, ?_⟩
          cases b with
          | false =>
              simpa only [Value.dissolveAt, Value.toBC, Bool.false_eq_true, if_false] using
                BC.SubtypeM.ifThenElse (s := s) rfl rfl (.refl) hinner.2
          | true =>
              simpa only [Value.dissolveAt, Value.toBC, if_true] using
                BC.SubtypeM.ifThenElse (s := s) rfl rfl hinner.2 (.refl)
      | var name inner =>
          obtain ⟨τ, hlookup, hinnerWf, htype, hfrozen, hwfτ⟩ := hwf
          have huniqueInner : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α inner :=
            fun hread => hunique (.var rfl rfl hread)
          have hinner := ihwT (sizeOf inner)
            (by simp only [Value.var.sizeOf_spec] at hsize; omega)
            hinnerWf huniqueInner rfl hval
            (hidden_live_of_read hhid (.var rfl rfl (.base rfl rfl)))
          refine ⟨⟨τ, hlookup, hinner.1,
              HasType.ofSubtypeBack_alpha hinner.2 htype,
              Value.Frozen.dissolveAt (hdata.mono_mode (fun _ => rfl))
                hinnerWf huniqueInner.toUnique hfrozen,
              hwfτ.1, ?_, hwfτ.2.2⟩,
            .reflOld (by simp only [Value.dissolveAt, Value.toBC])⟩
          intro hconstraint
          exact ihfGen (sizeOf inner)
            (by simp only [Value.var.sizeOf_spec] at hsize; omega)
            (fun _ => rfl) hinnerWf huniqueInner
            (Value.DissolveSide.of_absent
              (Value.Frozen.dissolveAbsent hfrozen))
            rfl (hwfτ.2.1 hconstraint) hval (DissolveFieldCtx.refl Γ)
            (hidden_live_of_read hhid (.var rfl rfl (.base rfl rfl)))
      | tuple vs =>
          have hresults : ∀ i (hi : i < vs.length),
              (Value.dissolveAt ℓ₀ v_f vs[i]).WellFormed D Δ Γ Α mode ∧
                BC.Subtype D Δ.toBC Γ Α
                  (Value.dissolveAt ℓ₀ v_f vs[i]).toBC vs[i].toBC := by
            intro i hi
            exact ihw (sizeOf vs[i]) (by
                have hlt := Value.getElem_size_lt vs i hi
                omega)
              (Values.WellFormed.get hwf i hi)
              (hunique.fieldTuple hi)
              rfl (Values.AllValidLifetimes.get hval i hi)
              (hidden_live_of_read hhid
                (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
          have htargetWf :
              Values.WellFormed D Δ Γ Α
                (vs.map (Value.dissolveAt ℓ₀ v_f)) mode :=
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
      | mutLoan vis ℓ α₀ α τ'_f τ's => exact ⟨hwf, .refl⟩
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          have hinner := ihw (sizeOf inner) (by simp at hsize ⊢; omega)
            hwf.2.2.2.1
            (fun hread => hunique (.derefMutBorrow rfl rfl hread)) rfl hval.2.2.2.2
            (hidden_live_of_read hhid (.derefMutBorrow rfl rfl (.base rfl rfl)))
          refine ⟨⟨hwf.1,
              CompatType.ofSubtypeBack hD hwf.2.2.2.1 hinner.1 hinner.2
                hwf.2.1,
              hwf.2.2.1, hinner.1, hwf.2.2.2.2⟩, ?_⟩
          exact Value.dissolveAt_toBC_subtype_any hdata.restoredToBC _ rfl hwf
            hunique.toUnique Α
      | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c inner =>
          have hocc : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l
              (BC.LftSet.filterLe Γ (some α₀) Α) inner :=
            fun hread => hunique (.pinnedMutBorrow rfl rfl hread)
          have hinner := ihwT (sizeOf inner) (by simp at hsize ⊢; omega)
            hwf.2.2.2.1 hocc rfl hval.2.2.2.2.2
            (hidden_live_of_read hhid (.pinnedMutBorrow rfl rfl (.base rfl rfl)))
          have hsub₀ := Value.dissolveAt_toBC_subtype_any hdata.restoredToBC _ rfl
            hwf.2.2.2.1 hocc.toUnique ∅
          exact ⟨⟨hwf.1, hwf.2.1, HasType.ofSubtypeBack_alpha hsub₀ hwf.2.2.1,
              hinner.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩,
            .reflOld (by simp only [Value.dissolveAt, Value.toBC])⟩
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
          cases ov with
          | none => exact ⟨hwf, .refl⟩
          | some inner =>
              obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hf, hct, hwi⟩ := hwf
              have hinner := ihw (sizeOf inner)
                (by
                  simp only [Value.deadMutBorrow.sizeOf_spec,
                    Option.some.sizeOf_spec] at hsize
                  omega)
                hwi
                (fun hread => hunique (.deadMutBorrow rfl rfl hread)) rfl hval.2.2.2.2.2
                (hidden_live_of_read hhid (.deadMutBorrow rfl rfl (.base rfl rfl)))
              have hocc : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α inner :=
                fun hread => hunique (.deadMutBorrow rfl rfl hread)
              have hforget :
                  Forgettable D Δ Γ Α false
                    (Value.dissolveAt ℓ₀ v_f inner) :=
                ihf (sizeOf inner)
                  (by
                    simp only [Value.deadMutBorrow.sizeOf_spec,
                      Option.some.sizeOf_spec] at hsize
                    omega)
                  hwi hocc
                  (Or.inr (Or.inr (Or.inr ⟨Γ, fun hread β hβ => (hocc hread).2.2 β hβ⟩)))
                  rfl hf hval.2.2.2.2.2 (DissolveFieldCtx.refl Γ)
                  (hidden_live_of_read hhid (.deadMutBorrow rfl rfl (.base rfl rfl)))
              exact ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hforget,
                  CompatType.ofSubtypeBack hD hwi hinner.1 hinner.2 hct, hinner.1⟩,
                .reflOld (by simp only [Value.dissolveAt, Value.toBC])⟩
      | cyclicMutLoan vis ℓ Α_c α τ'_f τ's =>
          by_cases hℓ : ℓ = ℓ₀
          · obtain ⟨hτ_f, hτs, hle⟩ :=
              hunique (Q := []) (.base rfl (by rw [hℓ]))
            have hrestoredWf : v_f.WellFormed D Δ Γ Α mode :=
              (hdata.mono_mode hmode).restoredWf.change_alpha (hHL := hdata.restoredHL) hle
            have hto : v_f.toBC = latestFuture τ'_f τ's := by
              rw [hτ_f, hτs]
              exact hdata.restoredToBC
            have heq :
                Value.dissolveAt ℓ₀ v_f
                    (.cyclicMutLoan vis ℓ Α_c α τ'_f τ's) =
                  if vis then Value.fakeMutLoan α v_f else v_f := by
              simp only [Value.dissolveAt, hℓ, ↓reduceIte]
            rw [heq]
            cases vis with
            | true =>
                refine ⟨hrestoredWf, ?_⟩
                show BC.Subtype D Δ.toBC Γ Α
                  (Value.fakeMutLoan α v_f).toBC _
                simp only [Value.toBC]
                rw [hto]
                exact .refl
            | false =>
                refine ⟨hrestoredWf, ?_⟩
                show BC.Subtype D Δ.toBC Γ Α v_f.toBC _
                simp only [Value.toBC]
                rw [hto]
                exact .refl
          · have heq :
                Value.dissolveAt ℓ₀ v_f
                    (.cyclicMutLoan vis ℓ Α_c α τ'_f τ's) =
                  .cyclicMutLoan vis ℓ Α_c α τ'_f τ's := by
              simp only [Value.dissolveAt, hℓ, ↓reduceIte]
            rw [heq]
            exact ⟨hwf, .refl⟩
      | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner =>
          by_cases hℓ : ℓ = ℓ₀
          · have heq :
                Value.dissolveAt ℓ₀ v_f
                    (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner) =
                  .deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c  none:= by
              simp only [Value.dissolveAt, hℓ, ↓reduceIte]
            rw [heq]
            refine ⟨⟨hwf.1, BC.LftDead.emptyDead rfl,
                hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1,
                hwf.2.2.2.2.2.2.2.2, trivial⟩, ?_⟩
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe hwf.2.1) (.refl) (.refl)
          · have hocc : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_c inner :=
              fun hread => hunique (.cyclicMutBorrow rfl rfl hread)
            have hinner := ihwT (sizeOf inner) (by simp at hsize ⊢; omega)
              hwf.2.2.2.1 hocc rfl hval.2.2.2.2.2.2
              (hidden_live_of_read hhid (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
            have hsub₀ := Value.dissolveAt_toBC_subtype_any hdata.restoredToBC _ rfl
              hwf.2.2.2.1 hocc.toUnique ∅
            have heq :
                Value.dissolveAt ℓ₀ v_f
                    (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner) =
                  .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c
                    (Value.dissolveAt ℓ₀ v_f inner) := by
              simp only [Value.dissolveAt, hℓ, ↓reduceIte]
            rw [heq]
            exact ⟨⟨hwf.1, hwf.2.1,
                HasType.ofSubtypeBack_alpha hsub₀ hwf.2.2.1,
                hinner.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩,
              .reflOld (by simp only [Value.toBC])⟩
      | virtualMutLoan α₀ α inner τ'_f τ's =>
          have hinnerWf : inner.WellFormed D Δ Γ Α mode := by
            simp only [Value.WellFormed] at hwf
            exact hwf.1
          have hinner := ihw (sizeOf inner) (by simp at hsize ⊢; omega)
            hinnerWf
            (fun hread => hunique (.virtualMutLoan rfl rfl hread)) rfl hval.2.2.1
            (hidden_live_of_read hhid (.virtualMutLoan rfl rfl (.base rfl rfl)))
          have htyped' :
              HasType D Δ (Γ.killOpt (some α₀)) Α
                (Value.dissolveAt ℓ₀ v_f inner) τ'_f :=
            BC.Subtype.trans
              (hinner.2.mono (BC.Ctx.Le.kill_self Γ _)) hwf.2.2.1
          have hforget :
              Forgettable D Δ Γ ∅ true (Value.dissolveAt ℓ₀ v_f inner) :=
            ihf (sizeOf inner) (by simp at hsize ⊢; omega)
              hinnerWf
              (fun hread => hunique (.virtualMutLoan rfl rfl hread))
              (Value.DissolveSide.inside rfl)
              rfl hwf.2.2.2.2.1 hval.2.2.1 (DissolveFieldCtx.refl Γ)
              (hidden_live_of_read hhid (.virtualMutLoan rfl rfl (.base rfl rfl)))
          exact ⟨⟨hinner.1, hwf.2.1, htyped', hwf.2.2.2.1, hforget,
              hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩,
            .reflOld (by simp only [Value.dissolveAt, Value.toBC])⟩
      | fakeMutLoan α inner =>
          have hinner := ihw (sizeOf inner) (by simp at hsize ⊢; omega)
            (w := inner) hwf
            (fun hread => hunique (.fakeMutLoan rfl rfl hread)) rfl hval.2
            (hidden_live_of_read hhid (.fakeMutLoan rfl rfl (.base rfl rfl)))
          refine ⟨hinner.1, ?_⟩
          simpa only [Value.dissolveAt, Value.toBC] using
            BC.SubtypeM.mutLoan rfl rfl (.refl) hinner.2
      | shrLoan vis ℓ α inner =>
          cases vis with
          | false =>
              have hinner := ihw (sizeOf inner)
                (by simp at hsize ⊢; omega)
                (w := inner) (Α₀ := Α) (by simpa using hwf.2)
                (fun hread => hunique (.shrLoan rfl rfl hread)) rfl hval.2
                (hidden_live_of_read hhid (.shrLoan rfl rfl (.base rfl rfl)))
              refine ⟨⟨hwf.1, by simpa using hinner.1⟩, ?_⟩
              simpa only [Value.dissolveAt, Value.toBC] using hinner.2
          | true =>
              have hinner := ihw (sizeOf inner)
                (by simp at hsize ⊢; omega)
                (w := inner) (Α₀ := insert α Α) (by simpa using hwf.2)
                (fun hread => hunique (.shrLoan rfl rfl hread)) rfl hval.2
                (hidden_live_of_read hhid (.shrLoan rfl rfl (.base rfl rfl)))
              refine ⟨⟨hwf.1, by simpa using hinner.1⟩, ?_⟩
              simp only [Value.dissolveAt, Value.toBC]
              have hsub := hinner.2
              rw [Finset.insert_eq, Finset.union_comm] at hsub
              exact BC.SubtypeM.shrLoan rfl rfl (.refl) hsub
      | shrBorrow ℓ α₀ τ₀ α τ => exact ⟨hwf, .refl⟩
      | deadShrBorrow α τ₀ τ ov =>
          cases ov with
          | none => exact ⟨hwf, .refl⟩
          | some inner =>
              obtain ⟨h₁, h₂, h₃, h₄, hf, hct, hwi⟩ := hwf
              have hinner := ihw (sizeOf inner)
                (by
                  simp only [Value.deadShrBorrow.sizeOf_spec,
                    Option.some.sizeOf_spec] at hsize
                  omega)
                hwi
                (fun hread => hunique (.deadShrBorrow rfl rfl hread)) rfl hval.2.2.2
                (hidden_live_of_read hhid (.deadShrBorrow rfl rfl (.base rfl rfl)))
              have hocc : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α inner :=
                fun hread => hunique (.deadShrBorrow rfl rfl hread)
              have hforget :
                  Forgettable D Δ Γ Α false
                    (Value.dissolveAt ℓ₀ v_f inner) :=
                ihf (sizeOf inner)
                  (by
                    simp only [Value.deadShrBorrow.sizeOf_spec,
                      Option.some.sizeOf_spec] at hsize
                    omega)
                  hwi hocc
                  (Or.inr (Or.inr (Or.inr ⟨Γ, fun hread β hβ => (hocc hread).2.2 β hβ⟩)))
                  rfl hf hval.2.2.2 (DissolveFieldCtx.refl Γ)
                  (hidden_live_of_read hhid (.deadShrBorrow rfl rfl (.base rfl rfl)))
              exact ⟨⟨h₁, h₂, h₃, h₄, hforget,
                  CompatType.ofSubtypeBack hD hwi hinner.1 hinner.2 hct, hinner.1⟩,
                .reflOld (by simp only [Value.dissolveAt, Value.toBC])⟩
      | box inner =>
          have hinner := ihw (sizeOf inner)
            (by simp only [Value.box.sizeOf_spec] at hsize; omega)
            (w := inner) hwf
            (fun hread => hunique (.derefBox rfl rfl hread)) rfl hval
            (hidden_live_of_read hhid (.derefBox rfl rfl (.base rfl rfl)))
          refine ⟨hinner.1, ?_⟩
          simpa only [Value.dissolveAt, Value.toBC] using
            BC.SubtypeM.box rfl rfl hinner.2
      | bot inner τ =>
          cases inner with
          | none => exact ⟨hwf, .refl⟩
          | some inner =>
              have hinner := ihw (sizeOf inner)
                (by
                  simp only [Value.bot.sizeOf_spec,
                    Option.some.sizeOf_spec] at hsize
                  omega)
                hwf.2.2.1
                (fun hread => hunique (.bot rfl rfl hread)) rfl hval
                (hidden_live_of_read hhid (.bot rfl rfl (.base rfl rfl)))
              /- The content's own forgettability, transported structurally; the index side
                 condition is the one `Value.DissolveOcc` gives at each occurrence. -/
              have hocc : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α inner :=
                fun hread => hunique (.bot rfl rfl hread)
              have hforget :
                  Forgettable D Δ Γ Α false
                    (Value.dissolveAt ℓ₀ v_f inner) :=
                ihf (sizeOf inner)
                  (by
                    simp only [Value.bot.sizeOf_spec,
                      Option.some.sizeOf_spec] at hsize
                    omega)
                  hwf.2.2.1 hocc
                  (Or.inr (Or.inr (Or.inr ⟨Γ, fun hread β hβ => (hocc hread).2.2 β hβ⟩)))
                  rfl hwf.1 hval (DissolveFieldCtx.refl Γ)
                  (hidden_live_of_read hhid (.bot rfl rfl (.base rfl rfl)))
              exact ⟨⟨hforget,
                  CompatType.ofSubtypeBack hD hwf.2.2.1 hinner.1
                    hinner.2 hwf.2.1,
                  hinner.1, hwf.2.2.2⟩,
                .reflOld (by simp only [Value.dissolveAt, Value.toBC])⟩
      | adt T n? cons αs τ's vs ηs ζ φ =>
          have hvsAdt : Values.AllValidLifetimes Γv vs := by
            cases αs with
            | none => exact hval.2
            | some _ => exact hval.2.2.2.2
          have hresults : ∀ i (hi : i < vs.length),
              (Value.dissolveAt ℓ₀ v_f vs[i]).WellFormed D Δ Γ Α mode ∧
                BC.Subtype D Δ.toBC Γ Α
                  (Value.dissolveAt ℓ₀ v_f vs[i]).toBC vs[i].toBC := by
            intro i hi
            exact ihw (sizeOf vs[i]) (by
                have hlt := Values.getElem_sizeOf_lt vs i hi
                simp at hsize
                omega)
              (Values.WellFormed.get hwf.adt_values i hi)
              (hunique.fieldAdt hi)
              rfl (Values.AllValidLifetimes.get hvsAdt i hi)
              (hidden_live_of_read hhid
                (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
          have hfieldsWf :
              Values.WellFormed D Δ Γ Α
                (vs.map (Value.dissolveAt ℓ₀ v_f)) mode :=
            Values.wellFormed_of_get (fun i hi => by
              have hiSource : i < vs.length := by simpa using hi
              simpa only [List.getElem_map] using
                (hresults i hiSource).1)
          have htargetWf :
              (Value.adt T n? cons αs τ's
                (vs.map (Value.dissolveAt ℓ₀ v_f)) ηs ζ φ).WellFormed D Δ Γ Α mode := by
            have hvsWf := hwf.adt_values
            obtain ⟨T_d, hd, hshape, hlenα, hlenτ, hnnlt, hcons₃, hnc, hlenvs, hcompat,
              htyped, -, hargs⟩ := hwf
            refine ⟨T_d, hd, hshape, hlenα, hlenτ, hnnlt, hcons₃, hnc, by simpa using hlenvs,
              fun k hk hk' => ?_, fun hconsFalse k hk hk' => ?_, hfieldsWf, hargs⟩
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
              have hsub_v :=
                htyped hconsFalse k hkSource hk'
              have hset :
                  (vs.map (Value.dissolveAt ℓ₀ v_f))[k]'hk =
                    Value.dissolveAt ℓ₀ v_f vs[k] := by
                simp only [List.getElem_map]
              rw [hset]
              have hback := (hresults k hkSource).2
              exact BC.Subtype.trans (BorrowCheck.BC.Subtype.kill_mono ζ hback) hsub_v
          refine ⟨by
              simpa only [Value.dissolveAt, Values.dissolveAt_eq_map]
                using htargetWf, ?_⟩
          /- Folded conversion ignores fields; constructor conversion transports them. -/
          cases cons with
          | false =>
              cases αs with
              | none => exact .reflOld (by simp [Value.dissolveAt, Value.toBC])
              | some hdr =>
                  obtain ⟨lfts, θ₀⟩ := hdr
                  exact .reflOld (by simp [Value.dissolveAt, Value.toBC])
          | true =>
              simp only [Value.dissolveAt, Values.dissolveAt_eq_map,
                Value.toBC]
              exact .cons rfl rfl rfl (fun _ _ => .refl)
                (by simp)
                (fun k hk => by
                  have hkSource : k < vs.length := by simpa using hk
                  simpa only [List.getElem_map] using
                    (hresults k hkSource).2)
      | variants T n? τ's vs V =>
          have hresults : ∀ i (hi : i < vs.length),
              (Value.dissolveAt ℓ₀ v_f vs[i]).WellFormed D Δ Γ Α mode ∧
                BC.Subtype D Δ.toBC Γ Α
                  (Value.dissolveAt ℓ₀ v_f vs[i]).toBC vs[i].toBC := by
            intro i hi
            exact ihw (sizeOf vs[i]) (by
                have hlt := Values.getElem_sizeOf_lt vs i hi
                simp at hsize
                omega)
              (Values.WellFormed.get hwf.2.2 i hi)
              (hunique.fieldVariants hi)
              rfl (Values.AllValidLifetimes.get hval.1 i hi)
              (hidden_live_of_read hhid
                (.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
          have hfieldsWf :
              Values.WellFormed D Δ Γ Α
                (vs.map (Value.dissolveAt ℓ₀ v_f)) mode :=
            Values.wellFormed_of_get (fun i hi => by
              have hiSource : i < vs.length := by simpa using hi
              simpa only [List.getElem_map] using
                (hresults i hiSource).1)
          obtain ⟨hVn, ⟨T_d, hd, hnnlt, hbc, hctor⟩, hvsWf⟩ := hwf
          refine ⟨?_, ?_⟩
          · simp only [Value.dissolveAt, Values.dissolveAt_eq_map, Value.WellFormed]
            refine ⟨hVn, ⟨T_d, hd, hnnlt, hbc, fun τf hτf => ?_⟩, hfieldsWf⟩
            obtain ⟨hlenvs, hcompat⟩ := hctor τf hτf
            refine ⟨by simpa using hlenvs, fun k hk hk' => ?_⟩
            have hkSource : k < vs.length := by simpa using hk
            have hset :
                (vs.map (Value.dissolveAt ℓ₀ v_f))[k]'hk =
                  Value.dissolveAt ℓ₀ v_f vs[k] := by
              simp only [List.getElem_map]
            rw [hset]
            exact CompatType.ofSubtypeBack hD
              (Values.WellFormed.get hvsWf k hkSource)
              (hresults k hkSource).1 (hresults k hkSource).2
              (hcompat k hkSource hk')
          · simp only [Value.dissolveAt, Values.dissolveAt_eq_map, Value.toBC]
            refine BC.SubtypeM.variants_set_fields_of_set hbc (by simp) (fun k hk _ => ?_)
            have hkSource : k < vs.length := by simpa using hk
            simpa only [List.getElem_map] using (hresults k hkSource).2
    · intro Γf Α_w Α' inside mode hmode hwf hunique hside hf hval hΓf
      have ihw : ∀ m, m < n → ∀ {w : Value} {Α₀ : BC.LftSet},
          w.WellFormed D Δ Γ Α₀ mode →
          Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α₀ w →
          sizeOf w = m → w.AllValidLifetimes Γv → (∀ η ∈ w.hidden, η ∈ Γ.live) →
          (Value.dissolveAt ℓ₀ v_f w).WellFormed D Δ Γ Α₀ mode ∧
            BC.Subtype D Δ.toBC Γ Α₀
              (Value.dissolveAt ℓ₀ v_f w).toBC w.toBC := by
        intro m hm w Α₀ hwf' huniq' hsz hval' hhid'
        exact ihwGen m hm hmode hwf' huniq' hsz hval' hhid'
      have ihf : ∀ m, m < n →
          ∀ {w : Value} {Γf : LftCtx} {Α_w Α' : BC.LftSet} {inside : Bool},
          w.WellFormed D Δ Γ Α_w mode →
          Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_w w →
          Value.DissolveSide Γf ℓ₀ Α_l Α' inside w →
          sizeOf w = m →
          Forgettable D Δ Γf Α' inside w → w.AllValidLifetimes Γv →
          DissolveFieldCtx Γ Γf → (∀ η ∈ w.hidden, η ∈ Γ.live) →
          Forgettable D Δ Γf Α' inside (Value.dissolveAt ℓ₀ v_f w) := by
        intro m hm w Γf Α_w Α' inside hwf' huniq' hside' hsz hf hval' hΓf' hhid'
        exact ihfGen m hm hmode hwf' huniq' hside' hsz hf hval' hΓf' hhid'
      have ihfT : ∀ m, m < n →
          ∀ {w : Value} {Γf : LftCtx} {Α_w Α' : BC.LftSet} {inside : Bool},
          w.WellFormed D Δ Γ Α_w true →
          Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_w w →
          Value.DissolveSide Γf ℓ₀ Α_l Α' inside w →
          sizeOf w = m →
          Forgettable D Δ Γf Α' inside w → w.AllValidLifetimes Γv →
          DissolveFieldCtx Γ Γf → (∀ η ∈ w.hidden, η ∈ Γ.live) →
          Forgettable D Δ Γf Α' inside (Value.dissolveAt ℓ₀ v_f w) := by
        intro m hm w Γf Α_w Α' inside hwf' huniq' hside' hsz hf hval' hΓf' hhid'
        exact ihfGen m hm (fun _ => rfl) hwf' huniq' hside' hsz hf hval' hΓf' hhid'
      exact Value.forgettable_dissolveAt_step hD (hdata.mono_mode hmode) hvf ihw ihf ihfT
        hsize hwf hunique hside hf hval hΓf hhid

/-- `Value.dissolveAt_wellFormed`, the mutable half of the bundle. -/
private theorem Value.dissolveAt_wellFormed {Γ : LftCtx} {Λ : Finset LoanId} {Α_l : BC.LftSet} {allowDead : Bool}
    {ℓ₀ : LoanId} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c v_f : Value}
    (hD : D.WellFormed)
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f Α_l allowDead)
    {v : Value} {Α : BC.LftSet} {mode : Bool}
    (hmode : allowDead = true → mode = true)
    (hwf : v.WellFormed D Δ Γ Α mode)
    (hunique : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α v)
    {Γv : LftCtx} (hvf : v_f.AllValidLifetimes Γv) (hval : v.AllValidLifetimes Γv)
    (hhid : ∀ η ∈ v.hidden, η ∈ Γ.live) :
    (Value.dissolveAt ℓ₀ v_f v).WellFormed D Δ Γ Α mode ∧
      BC.Subtype D Δ.toBC Γ Α
        (Value.dissolveAt ℓ₀ v_f v).toBC v.toBC :=
  (Value.dissolveAt_bundle hD hdata hvf hhid).1 hmode hwf hunique hval

/-- The structural forgettability transport of `Value.dissolveAt`. -/
private theorem Value.forgettable_dissolveAt {Γ : LftCtx} {Λ : Finset LoanId} {Α_l : BC.LftSet} {allowDead : Bool}
    {ℓ₀ : LoanId} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c v_f : Value}
    (hD : D.WellFormed)
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f Α_l allowDead)
    {v : Value} {Α_w Α : BC.LftSet} {inside : Bool}
    (hwf : v.WellFormed D Δ Γ Α_w allowDead)
    (hunique : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_w v)
    (hside : Value.DissolveSide Γ ℓ₀ Α_l Α inside v)
    (hf : Forgettable D Δ Γ Α inside v)
    {Γv : LftCtx} (hvf : v_f.AllValidLifetimes Γv) (hval : v.AllValidLifetimes Γv)
    (hhid : ∀ η ∈ v.hidden, η ∈ Γ.live) :
    Forgettable D Δ Γ Α inside (Value.dissolveAt ℓ₀ v_f v) :=
  (Value.dissolveAt_bundle hD hdata hvf hhid).2 (fun h => h) hwf hunique hside hf hval
    (DissolveFieldCtx.refl Γ)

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

private theorem Value.dissolveAt_sharedView {Γ : LftCtx} {Λ : Finset LoanId} {Α_l : BC.LftSet} {allowDead : Bool}
    {ℓ₀ : LoanId} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c v_f : Value}
    (hD : D.WellFormed)
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f Α_l allowDead) :
    ∀ {Γ' : LftCtx} {v : Value} {τ : BC.Ty},
      SharedSubtypeVT D Δ Γ' v τ →
      BC.Ctx.Le Γ Γ' →
      (∃ Α : BC.LftSet, v.WellFormed D Δ Γ Α true ∧
        Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α v) →
      SharedSubtypeVT D Δ Γ' (Value.dissolveAt ℓ₀ v_f v) τ := by
  intro Γ' v τ hview
  induction hview with
  | resLoanDeadRight ht hd hp hf hi ih =>
      intro hΓ hsource
      exact .resLoanDeadRight ht hd hp hf (ih hΓ hsource)
  | resBorrowRight ht hi ih =>
      intro hΓ hsource
      exact .resBorrowRight ht (ih hΓ hsource)
  | resLoan hv ha hb hp hc hm hs ih =>
      rintro hΓ ⟨Α, hw, hocc⟩
      subst hv
      exact .resLoan rfl ha hb hp
        (ih hΓ ⟨_, hw.2.2.2.1, fun hr => hocc (.resLoan rfl rfl hr)⟩) hm hs
  | resBorrow hv ha hb hm hf hs =>
      intro hΓ hsource
      subst hv
      exact .resBorrow rfl ha hb hm hf hs
  | cyclicResLoan hv hb hm hs =>
      intro hΓ hsource
      subst hv
      exact .cyclicResLoan rfl hb hm hs
  | cyclicResBorrow hv ht hb hm hf hc =>
      intro hΓ hsource
      subst hv
      exact .cyclicResBorrow rfl ht hb hm hf hc
  | activatedResLoan hv ht hd hp hc hl ih =>
      rintro hΓ ⟨Α, hw, hocc⟩
      subst hv
      exact .activatedResLoan rfl ht hd hp hc
        (ih hΓ ⟨Α, hw.2.2.1, fun hr => hocc (.activatedResLoan rfl rfl hr)⟩)
  | activatedResBorrow hv ht hl ih =>
      rintro hΓ ⟨Α, hw, hocc⟩
      subst hv
      exact .activatedResBorrow rfl ht
        (ih hΓ ⟨Α, hw.2.1, fun hr => hocc (.activatedResBorrow rfl rfl hr)⟩)
  | activatedResLoanSkip hv hi ih =>
      rintro hΓ ⟨Α, hw, hocc⟩
      subst hv
      exact .activatedResLoanSkip rfl
        (ih hΓ ⟨Α, hw.2.2.1, fun hr => hocc (.activatedResLoan rfl rfl hr)⟩)
  | activatedResBorrowSkip hv hi ih =>
      rintro hΓ ⟨Α, hw, hocc⟩
      subst hv
      exact .activatedResBorrowSkip rfl
        (ih hΓ ⟨Α, hw.2.1, fun hr => hocc (.activatedResBorrow rfl rfl hr)⟩)
  | lit hv hτ hsub =>
      intro _ _
      subst hv
      exact .lit rfl hτ hsub
  | fnPtr hv hτ hs =>
      intro _ _
      subst hv
      exact .fnPtr rfl hτ hs
  | var hv hτ hcontains =>
      intro _ _
      subst hv
      exact .var rfl hτ hcontains
  | tuple hv hτ hlen hcomponents ih =>
      rename_i vs _
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      refine .tuple rfl hτ
        (by simpa [Values.dissolveAt_eq_map] using hlen)
        (fun i hi => ?_)
      have hiSource : i < vs.length := by
        simpa [Values.dissolveAt_eq_map] using hi
      have hstep := ih i hiSource hΓΓ'
        ⟨_, Values.WellFormed.get hwf i hiSource,
          hunique.fieldTuple hiSource⟩
      simpa only [Values.dissolveAt_eq_map, List.getElem_map] using hstep
  | mutBorrow hv hτ hle hp hinner ih =>
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      exact .mutBorrow rfl hτ hle hp
        (ih hΓΓ' ⟨_, hwf.2.2.2.1,
            fun hread => hunique (.derefMutBorrow rfl rfl hread)⟩)
  | pinnedMutBorrow hv hτ hle hp hinner ih =>
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      exact .pinnedMutBorrow rfl hτ hle hp
        (ih hΓΓ' ⟨_, hwf.2.2.2.1,
            fun hread => hunique (.pinnedMutBorrow rfl rfl hread)⟩)
  | folded hv hne hs =>
      intro _ _
      subst hv
      exact .folded rfl hne hs
  | cyclicMutBorrow hv hτ hle hp hc =>
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      simp only [Value.dissolveAt]
      split
      · exact .deadMutBorrow rfl hτ
          (.deadLe (BC.LftDead.leDead (hΓΓ'.lftDead hwf.2.1) hle))
          hp hc
      · exact .cyclicMutBorrow rfl hτ hle hp hc
  | deadMutBorrow hv hτ hle hp hc =>
      rename_i v_inner
      intro _ _
      subst hv
      cases v_inner with
      | none => exact .deadMutBorrow rfl hτ hle hp hc
      | some w =>
          simp only [Value.dissolveAt]
          exact .deadMutBorrow rfl hτ hle hp hc
  | shrBorrow hv hτ hle hshared =>
      intro _ _
      subst hv
      exact .shrBorrow rfl hτ hle hshared
  | deadShrBorrow hv hτ hle hshared =>
      rename_i v_inner
      intro _ _
      subst hv
      cases v_inner with
      | none => exact .deadShrBorrow rfl hτ hle hshared
      | some w =>
          simp only [Value.dissolveAt]
          exact .deadShrBorrow rfl hτ hle hshared
  | mutLoan hv hle hmem hshared =>
      intro _ _
      subst hv
      exact .mutLoan rfl hle hmem hshared
  | virtualMutLoan hv hle hmem hshared =>
      intro _ _
      subst hv
      exact .virtualMutLoan rfl hle hmem hshared
  | cyclicMutLoan hv hmem hshared =>
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      simp only [Value.dissolveAt]
      split
      · rename_i hℓ
        obtain ⟨hτ_f, hτs, _⟩ :=
          hunique (Q := []) (.base rfl (by rw [hℓ]))
        rw [hτ_f, hτs] at hmem
        obtain ⟨vl, hlen, hfirst, hlast, hsubs, htos⟩ :=
          subtypedValSequence.exists_chain hdata.sequence
        obtain ⟨Α_r, hretained⟩ := hdata.retainedWf
        have hret : ∀ β ∈ Α_l, BC.LftDead Γ β ∨ ∃ γ ∈ Α_r ∪ Α_l, BC.LftLe Γ β γ :=
          fun β hβ => Or.inr ⟨β, Finset.mem_union_right _ hβ, BC.LftLe.refl⟩
        have hsharedInner :=
          SharedSubtypeVT.chain_from_stored_view_retarget hD hdata.retainedHL
            hlen hfirst hlast hsubs htos
            (fun i hi hHLi hwfi hviewi =>
              hviewi.subtype_of_le_retarget (hHL := hHLi) hD hΓΓ' (BC.Ctx.Le.refl Γ)
                hΓΓ' hret hwfi (hsubs i hi))
            (BC.Ctx.Le.refl Γ) hret
            (hretained.mono_alpha Finset.subset_union_left) hmem
            (fun hwfw htoView => by
              have hexact := hwfw.shared_toBC hD
              rw [htoView] at hexact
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
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      exact .fakeMutLoan rfl hτ hle
        (ih hΓΓ' ⟨_, hwf,
            fun hread => hunique (.fakeMutLoan rfl rfl hread)⟩)
  | virtualMutLoanSkip hv hinner ih =>
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      refine .virtualMutLoanSkip rfl
        (ih hΓΓ' ?_)
      simp only [Value.WellFormed] at hwf
      exact ⟨_, hwf.1, fun hread => hunique (.virtualMutLoan rfl rfl hread)⟩
  | fakeMutLoanSkip hv hinner ih =>
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      exact .fakeMutLoanSkip rfl
        (ih hΓΓ' ⟨_, hwf,
            fun hread => hunique (.fakeMutLoan rfl rfl hread)⟩)
  | shrLoan hv hτ hinner ih =>
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      exact .shrLoan rfl hτ
        (ih hΓΓ' ⟨_, hwf.2,
            fun hread => hunique (.shrLoan rfl rfl hread)⟩)
  | shrLoanLeft hv hinner ih =>
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      exact .shrLoanLeft rfl
        (ih hΓΓ' ⟨_, hwf.2,
            fun hread => hunique (.shrLoan rfl rfl hread)⟩)
  | box hv hτ hinner ih =>
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      exact .box rfl hτ
        (ih hΓΓ' ⟨_, hwf,
            fun hread => hunique (.derefBox rfl rfl hread)⟩)
  | botBot hv hτ hc =>
      rename_i v_inner _ _
      intro _ _
      subst hv
      cases v_inner with
      | none => exact .botBot rfl hτ hc
      | some w => exact .botBot rfl hτ hc
  | botEnter hv hinner ih =>
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      exact .botEnter rfl
        (ih hΓΓ' ⟨_, hwf.2.2.1,
            fun hread => hunique (.bot rfl rfl hread)⟩)
  | deadMutBorrowEnter hv hinner ih =>
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      simp only [Value.dissolveAt]
      exact .deadMutBorrowEnter rfl
        (ih hΓΓ' ⟨_, hwf.2.2.2.2.2.2.2.2.2,
            fun hread => hunique (.deadMutBorrow rfl rfl hread)⟩)
  | deadShrBorrowEnter hv hinner ih =>
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      simp only [Value.dissolveAt]
      exact .deadShrBorrowEnter rfl
        (ih hΓΓ' ⟨_, hwf.2.2.2.2.2.2,
            fun hread => hunique (.deadShrBorrow rfl rfl hread)⟩)
  | adt hv hτ hd hα hlenτ hcompat hm hη hfields hlen hcomponents ih =>
      rename_i vs _
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      refine .adt rfl hτ hd hα hlenτ hcompat hm hη hfields
        (by simpa [Values.dissolveAt_eq_map] using hlen)
        (fun k hk => ?_)
      have hkSource : k < vs.length := by
        simpa [Values.dissolveAt_eq_map] using hk
      have hstep := ih k hkSource hΓΓ'
        ⟨_, Values.WellFormed.get hwf.adt_values k hkSource,
          hunique.fieldAdt hkSource⟩
      simpa only [Values.dissolveAt_eq_map, List.getElem_map] using hstep
  | cons hv hτ hlenτ hcompat hlen hcomponents ih =>
      rename_i vs _ _
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      refine .cons rfl hτ hlenτ hcompat
        (by simpa [Values.dissolveAt_eq_map] using hlen)
        (fun k hk => ?_)
      have hkSource : k < vs.length := by
        simpa [Values.dissolveAt_eq_map] using hk
      have hstep := ih k hkSource hΓΓ'
        ⟨_, Values.WellFormed.get hwf.adt_values k hkSource,
          hunique.fieldAdt hkSource⟩
      simpa only [Values.dissolveAt_eq_map, List.getElem_map] using hstep
  | variants hv hτ hd hlenτ hcompat hV' hlk hlen hcomponents hσ hlenm hcm ih =>
      rename_i vs V V' μs σ
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      refine .variants rfl hτ hd hlenτ hcompat hV' hlk (by simpa [Values.dissolveAt_eq_map]
                                                             using hlen)
        (fun k hk => ?_) hσ hlenm hcm
      have hkSource : k < vs.length := by
        simpa [Values.dissolveAt_eq_map] using hk
      have hstep := ih k hkSource hΓΓ'
        ⟨_, Values.WellFormed.get hwf.2.2 k hkSource,
          hunique.fieldVariants hkSource⟩
      simpa only [Values.dissolveAt_eq_map, List.getElem_map] using hstep
  | consVariants hv hτ hd hlenτ hcompat hV' hlk hlen hcomponents hσ hlenm hcm ih =>
      rename_i vs _ _ _ _
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      refine .consVariants rfl hτ hd hlenτ hcompat hV' hlk (by simpa [Values.dissolveAt_eq_map]
                                                                 using hlen)
        (fun k hk => ?_) hσ hlenm hcm
      have hkSource : k < vs.length := by
        simpa [Values.dissolveAt_eq_map] using hk
      have hstep := ih k hkSource hΓΓ'
        ⟨_, Values.WellFormed.get hwf.adt_values k hkSource,
          hunique.fieldAdt hkSource⟩
      simpa only [Values.dissolveAt_eq_map, List.getElem_map] using hstep
  | variantsAdt hv hτ hd hα hlenτ hcompat hn hex hσ hlen hcomponents ih =>
      rename_i vs
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      refine .variantsAdt rfl hτ hd hα hlenτ hcompat hn hex hσ (by simpa [Values.dissolveAt_eq_map]
                                                                 using hlen)
        (fun k hk => ?_)
      have hkSource : k < vs.length := by
        simpa [Values.dissolveAt_eq_map] using hk
      have hstep := ih k hkSource hΓΓ'
        ⟨_, Values.WellFormed.get hwf.2.2 k hkSource,
          hunique.fieldVariants hkSource⟩
      simpa only [Values.dissolveAt_eq_map, List.getElem_map] using hstep
  | variantsCons hv hτ hlenτ hcompat hlen hcomponents ih =>
      rename_i vs μs
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      subst hv
      refine .variantsCons rfl hτ hlenτ hcompat (by simpa [Values.dissolveAt_eq_map] using hlen)
        (fun k hk => ?_)
      have hkSource : k < vs.length := by
        simpa [Values.dissolveAt_eq_map] using hk
      have hstep := ih k hkSource hΓΓ'
        ⟨_, Values.WellFormed.get hwf.2.2 k hkSource,
          hunique.fieldVariants hkSource⟩
      simpa only [Values.dissolveAt_eq_map, List.getElem_map] using hstep
  | bot hτ hcompat =>
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      have hsub := Value.dissolveAt_toBC_subtype_any hdata.restoredToBC _ rfl hwf
        hunique.toUnique ∅
      have hwr := (hsub.wellFormedL_iff hD).mpr hwf.toBC
      exact .bot hτ ((hsub.toCompatRec hD hwr).trans hcompat)
  | mutBorrowDeadRight hτ hd hcompat =>
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      have hsub := Value.dissolveAt_toBC_subtype_any hdata.restoredToBC _ rfl hwf
        hunique.toUnique ∅
      have hwr := (hsub.wellFormedL_iff hD).mpr hwf.toBC
      exact .mutBorrowDeadRight hτ hd ((hsub.toCompatRec hD hwr).trans hcompat)
  | shrBorrowDeadRight hτ hd hcompat =>
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      have hsub := Value.dissolveAt_toBC_subtype_any hdata.restoredToBC _ rfl hwf
        hunique.toUnique ∅
      have hwr := (hsub.wellFormedL_iff hD).mpr hwf.toBC
      exact .shrBorrowDeadRight hτ hd ((hsub.toCompatRec hD hwr).trans hcompat)
  | mutLoanRight hτ hinner ih =>
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      exact .mutLoanRight hτ
        (ih (hΓΓ'.trans (BC.Ctx.Le.kill_self _ _)) ⟨_, hwf, hunique⟩)
  | shrLoanRight hτ hinner ih =>
      rintro hΓΓ' ⟨Α_v, hwf, hunique⟩
      exact .shrLoanRight hτ (ih hΓΓ' ⟨_, hwf, hunique⟩)
  | symbolicElim hv ht hs ih =>
      intro hΓ hsource
      subst hv
      exact .symbolicElim rfl ht hs
  | symbolicSubtype hv ht hs ih =>
      intro hΓ hsource
      subst hv
      exact .symbolicSubtype rfl ht hs
  | ifThenElseTrue hv ht hs hi ih =>
      rintro hΓ ⟨Α, hw, hocc⟩
      subst hv
      exact .ifThenElseTrue rfl ht
        (ih hΓ ⟨Α, hw.1, fun hr => hocc (.ifThenElse rfl rfl hr)⟩) hi
  | ifThenElseFalse hv ht hi hs ih =>
      rintro hΓ ⟨Α, hw, hocc⟩
      subst hv
      exact .ifThenElseFalse rfl ht hi
        (ih hΓ ⟨Α, hw.1, fun hr => hocc (.ifThenElse rfl rfl hr)⟩)

/-! ## 7 — the bundle -/

/-- **W4** — the structural bundle of `Value.dissolveAt`, the analogue of
    `Value.endHardShrBorrows_result` (`EndShrBorrowsInvariant.lean`) for the
    cycle dissolution.

    The two hypotheses on the rewritten value are exactly what the environment
    supplies at the call site: `Env.WellFormed.bindingsWf` for `hwf`, and
    `Env.WellFormed.loanUnique` (plus `EnvRead.det`) for `hunique`. -/
theorem Value.dissolveAt_result {Γ : LftCtx} {Λ : Finset LoanId} {Α_l : BC.LftSet} {allowDead : Bool}
    {ℓ₀ : LoanId} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c v_f : Value}
    (hD : D.WellFormed)
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f Α_l allowDead)
    {v : Value} {Α : BC.LftSet} {mode : Bool}
    (hmode : allowDead = true → mode = true)
    (hwf : v.WellFormed D Δ Γ Α mode)
    (hunique : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α v)
    {Γv : LftCtx} (hvf : v_f.AllValidLifetimes Γv) (hval : v.AllValidLifetimes Γv)
    (hhid : ∀ η ∈ v.hidden, η ∈ Γ.live) :
    Value.DissolveResult D Δ Γ Α ℓ₀ v_f v mode :=
  let hback := Value.dissolveAt_wellFormed hD hdata hmode hwf hunique hvf hval hhid
  { wellFormed := hback.1
    subtypeBack := hback.2
    shape := (hback.2.toCompatRec hD hback.1.toBC hback.1.toBC_closed).toShape
    sharedView := fun hΓΓ' hview =>
      Value.dissolveAt_sharedView hD hdata hview hΓΓ'
        ⟨Α, hwf.to_allowDead, hunique⟩ }

end BorrowCheck.LLBCA

end
