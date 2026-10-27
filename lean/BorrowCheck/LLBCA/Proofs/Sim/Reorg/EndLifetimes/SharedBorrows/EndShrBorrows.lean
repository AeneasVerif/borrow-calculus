module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.NoHardShrBorrow

@[expose] public section

namespace BorrowCheck.LLBCA

open Classical

mutual
noncomputable def Value.endHardShrBorrows
    (Γ : BC.LftCtx) : Value → Value
  | .lit q lv => .lit q lv
  | .fnPtr f τs τ_fn τ_fn_0 => .fnPtr f τs τ_fn τ_fn_0
  | .resLoan res ℓ α₀ α p v vis β₀ β f ts =>
      .resLoan res ℓ α₀ α p (v.endHardShrBorrows Γ) vis β₀ β f ts
  | .resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f => .resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f
  | .activatedResLoan α p c β f v ηs => .activatedResLoan α p c β f (v.endHardShrBorrows Γ) ηs
  | .ghost v ηs => .ghost (v.endHardShrBorrows Γ) ηs
  | .activatedResBorrow α p β f v => .activatedResBorrow α p β f (v.endHardShrBorrows Γ)
  | .cyclicResLoan vis ℓ Α_c β₀ β f ts v => .cyclicResLoan vis ℓ Α_c β₀ β f ts (v.endHardShrBorrows Γ)
  | .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts => .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts
  | .var name v => .var name (v.endHardShrBorrows Γ)
  | .tuple vs => .tuple (Values.endHardShrBorrows Γ vs)
  | .mutLoan vis ℓ α₀ α τ_f τs =>
      .mutLoan vis ℓ α₀ α τ_f τs
  | .mutBorrow ℓ α₀ α τ_p₀ τ_p current =>
      .mutBorrow ℓ α₀ α τ_p₀ τ_p
        (current.endHardShrBorrows Γ)
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs =>
      .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      .cyclicMutLoan vis ℓ Α_c α τ_f τs
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current =>
      .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c
        (current.endHardShrBorrows Γ)
  | .virtualMutLoan α₀ α inner τ_f τs =>
      .virtualMutLoan α₀ α
        (inner.endHardShrBorrows Γ) τ_f τs
  | .fakeMutLoan α inner =>
      .fakeMutLoan α (inner.endHardShrBorrows Γ)
  | .shrLoan vis ℓ α inner =>
      .shrLoan vis ℓ α (inner.endHardShrBorrows Γ)
  | .shrBorrow ℓ α₀ τ₀ α τ =>
      if ¬ BC.LftLive Γ α₀
      then .deadShrBorrow none τ₀ τ
      else .shrBorrow ℓ α₀ τ₀ α τ
  | .deadShrBorrow α τ₀ τ =>
      .deadShrBorrow α τ₀ τ
  | .box inner =>
      .box (inner.endHardShrBorrows Γ)
  | .adt T n? cons αs τs vs ηs =>
      .adt T n? cons αs τs
        (Values.endHardShrBorrows Γ vs) ηs
  | .bot none τ => .bot none τ
  | .bot (some inner) τ =>
      .bot (some (inner.endHardShrBorrows Γ)) τ
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b (v.endHardShrBorrows Γ) τ_i_0 τ

noncomputable def Values.endHardShrBorrows
    (Γ : BC.LftCtx) : List Value → List Value
  | [] => []
  | v :: vs =>
      v.endHardShrBorrows Γ :: Values.endHardShrBorrows Γ vs
end

noncomputable def Env.endHardShrBorrows
    (Γ : BC.LftCtx) (Ω : Env) : Env :=
  ⟨Ω.elems.map fun e =>
    match e with
    | .binding b v => .binding b (v.endHardShrBorrows Γ)
    | .frame => .frame⟩

mutual
/-- Ending hard shared borrows keeps the hidden lifetimes of a value. -/
theorem Value.endHardShrBorrows_hiddenAdt (Γ : BC.LftCtx) :
    ∀ v : Value, (v.endHardShrBorrows Γ).hiddenAdt = v.hiddenAdt
  | .lit .. | .fnPtr .. | .resBorrow .. | .cyclicResBorrow .. | .mutLoan ..
  | .deadMutBorrow .. | .cyclicMutLoan .. | .deadShrBorrow .. | .bot none _ => by
      simp only [Value.endHardShrBorrows]
  | .shrBorrow _ α₀ _ _ _ => by
      by_cases h : BC.LftLive Γ α₀
      · simp only [Value.endHardShrBorrows, h, not_true_eq_false, ↓reduceIte]
      · simp only [Value.endHardShrBorrows, h, not_false_eq_true, ↓reduceIte, Value.hiddenAdt]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .activatedResLoan _ _ _ _ _ v _ | .ghost v _
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .var _ v
  | .mutBorrow _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v | .virtualMutLoan _ _ v _ _
  | .fakeMutLoan _ v | .shrLoan _ _ _ v | .box v | .bot (some v) _
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.endHardShrBorrows, Value.hiddenAdt]
      exact Value.endHardShrBorrows_hiddenAdt Γ v
  | .tuple vs => by
      simp only [Value.endHardShrBorrows, Value.hiddenAdt]
      exact Values.endHardShrBorrows_hiddenAdt Γ vs ∅
  | .adt _ _ _ _ _ vs _ => by
      simp only [Value.endHardShrBorrows, Value.hiddenAdt]
      rw [Values.endHardShrBorrows_hiddenAdt Γ vs ∅]

/-- `Value.endHardShrBorrows_hiddenAdt`, folded over a list of values. -/
theorem Values.endHardShrBorrows_hiddenAdt (Γ : BC.LftCtx) :
    ∀ (vs : List Value) (acc : Finset Lifetime),
      (Values.endHardShrBorrows Γ vs).foldl (fun acc v => acc ∪ v.hiddenAdt) acc =
        vs.foldl (fun acc v => acc ∪ v.hiddenAdt) acc
  | [], _ => rfl
  | v :: vs, acc => by
      simp only [Values.endHardShrBorrows, List.foldl_cons]
      rw [Value.endHardShrBorrows_hiddenAdt Γ v]
      exact Values.endHardShrBorrows_hiddenAdt Γ vs _
end

mutual
/-- Ending hard shared borrows keeps the retained lists of a value. -/
theorem Value.endHardShrBorrows_retained (Γ : BC.LftCtx) :
    ∀ v : Value, (v.endHardShrBorrows Γ).retained = v.retained
  | .lit .. | .fnPtr .. | .resBorrow .. | .cyclicResBorrow .. | .mutLoan ..
  | .deadMutBorrow .. | .cyclicMutLoan .. | .deadShrBorrow .. | .bot none _ => by
      simp only [Value.endHardShrBorrows]
  | .shrBorrow _ α₀ _ _ _ => by
      by_cases h : BC.LftLive Γ α₀
      · simp only [Value.endHardShrBorrows, h, not_true_eq_false, ↓reduceIte]
      · simp only [Value.endHardShrBorrows, h, not_false_eq_true, ↓reduceIte, Value.retained]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .activatedResLoan _ _ _ _ _ v _ | .ghost v _
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .var _ v
  | .mutBorrow _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v | .virtualMutLoan _ _ v _ _
  | .fakeMutLoan _ v | .shrLoan _ _ _ v | .box v | .bot (some v) _
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.endHardShrBorrows, Value.retained]
      rw [Value.endHardShrBorrows_retained Γ v]
  | .tuple vs => by
      simp only [Value.endHardShrBorrows, Value.retained]
      exact Values.endHardShrBorrows_retained Γ vs 0
  | .adt _ _ _ _ _ vs _ => by
      simp only [Value.endHardShrBorrows, Value.retained]
      exact Values.endHardShrBorrows_retained Γ vs 0

/-- `Value.endHardShrBorrows_retained`, folded over a list of values. -/
theorem Values.endHardShrBorrows_retained (Γ : BC.LftCtx) :
    ∀ (vs : List Value) (acc : Multiset Lifetime),
      (Values.endHardShrBorrows Γ vs).foldl (fun acc v => acc + v.retained) acc =
        vs.foldl (fun acc v => acc + v.retained) acc
  | [], _ => rfl
  | v :: vs, acc => by
      simp only [Values.endHardShrBorrows, List.foldl_cons]
      rw [Value.endHardShrBorrows_retained Γ v]
      exact Values.endHardShrBorrows_retained Γ vs _
end

/-- Ending hard shared borrows keeps the hidden lifetimes (ADT hidden lists and retained lists). -/
theorem Value.endHardShrBorrows_hiddenOf (Γ : BC.LftCtx) (v : Value) :
    (v.endHardShrBorrows Γ).hiddenOf = v.hiddenOf := by
  simp only [Value.hiddenOf, Value.endHardShrBorrows_hiddenAdt, Value.endHardShrBorrows_retained]

@[simp] theorem Env.bindings_endHardShrBorrows
    (Γ : BC.LftCtx) (Ω : Env) :
    (Ω.endHardShrBorrows Γ).bindings =
      Ω.bindings.map (fun p => (p.1, p.2.endHardShrBorrows Γ)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => simpa [Env.endHardShrBorrows] using ih
          | binding b v => simpa [Env.endHardShrBorrows] using ih

@[simp] theorem Env.outFrames_bindings_endHardShrBorrows
    (Γ : BC.LftCtx) (Ω : Env) :
    (Ω.endHardShrBorrows Γ).outFrames.bindings =
      Ω.outFrames.bindings.map (fun p => (p.1, p.2.endHardShrBorrows Γ)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame =>
              simpa [Env.endHardShrBorrows, Env.outFrames] using
                Env.bindings_endHardShrBorrows Γ ⟨rest⟩
          | binding b v => exact ih

@[simp] theorem Env.curFrame_bindings_endHardShrBorrows
    (Γ : BC.LftCtx) (Ω : Env) :
    (Ω.endHardShrBorrows Γ).curFrame.bindings =
      Ω.curFrame.bindings.map (fun p => (p.1, p.2.endHardShrBorrows Γ)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => rfl
          | binding b v => simpa [Env.endHardShrBorrows] using ih

mutual
def Value.NoHardShrBorrow
    (Γ : BC.LftCtx) : Value → Prop
  | .lit _ _ => True
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .activatedResLoan _ _ _ _ _ v _ | .ghost v _
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v => v.NoHardShrBorrow Γ
  | .resBorrow .. | .cyclicResBorrow .. | .fnPtr .. => True
  | .var _ v => v.NoHardShrBorrow Γ
  | .tuple vs => Values.NoHardShrBorrow Γ vs
  | .mutLoan .. => True
  | .mutBorrow _ _ _ _ _ current =>
      current.NoHardShrBorrow Γ
  | .deadMutBorrow _ _ _ _ _ _ => True
  | .cyclicMutLoan .. => True
  | .cyclicMutBorrow _ _ _ _ _ _ _ current =>
      current.NoHardShrBorrow Γ
  | .virtualMutLoan _ _ inner _ _ =>
      inner.NoHardShrBorrow Γ
  | .fakeMutLoan _ inner =>
      inner.NoHardShrBorrow Γ
  | .shrLoan _ _ _ inner =>
      inner.NoHardShrBorrow Γ
  | .shrBorrow _ α₀ _ _ _ => BC.LftLive Γ α₀
  | .deadShrBorrow _ _ _ => True
  | .box inner => inner.NoHardShrBorrow Γ
  | .adt _ _ _ _ _ vs _ => Values.NoHardShrBorrow Γ vs
  | .bot none _ => True
  | .bot (some inner) _ =>
      inner.NoHardShrBorrow Γ
  | .ifThenElse _ _ v _ _ => v.NoHardShrBorrow Γ

def Values.NoHardShrBorrow
    (Γ : BC.LftCtx) : List Value → Prop
  | [] => True
  | v :: vs =>
      v.NoHardShrBorrow Γ ∧ Values.NoHardShrBorrow Γ vs
end

private theorem Values.NoHardShrBorrow.get {Γ : BC.LftCtx}
    {vs : List Value} (h : Values.NoHardShrBorrow Γ vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].NoHardShrBorrow Γ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

@[simp] theorem Value.endHardShrBorrows_noHardShr
    {Γ : BC.LftCtx} :
    ∀ {v : Value},
      (v.endHardShrBorrows Γ).NoHardShrBorrow Γ := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | resLoan res ℓ α₀ α p v vis β₀ β f ts | activatedResLoan α p c β f v | ghost v
    | activatedResBorrow α p β f v | cyclicResLoan vis ℓ Α_c β₀ β f ts v =>
        exact ih (v := v) (sizeOf v) (by simp at hsize ⊢; omega) rfl
    | resBorrow | cyclicResBorrow => trivial
    | lit | mutLoan | cyclicMutLoan | fnPtr =>
        trivial
    | var name v =>
        exact ih (v := v) (sizeOf v) (by
          simp only [Value.var.sizeOf_spec] at hsize
          omega) rfl
    | tuple vs =>
        have hcomponents : ∀ w ∈ vs,
            (w.endHardShrBorrows Γ).NoHardShrBorrow Γ := by
          intro w hw
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hw
          subst w
          exact ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) rfl
        have build : ∀ xs : List Value,
            (∀ w ∈ xs,
              (w.endHardShrBorrows Γ).NoHardShrBorrow Γ) →
            Values.NoHardShrBorrow Γ
              (Values.endHardShrBorrows Γ xs) := by
          intro xs hall
          induction xs with
          | nil => trivial
          | cons head tail ihList =>
              exact ⟨hall head (by simp),
                ihList (fun w hw => hall w (by simp [hw]))⟩
        exact build vs hcomponents
    | adt T n? cns αs τs vs ηs =>
        have hcomponents : ∀ w ∈ vs,
            (w.endHardShrBorrows Γ).NoHardShrBorrow Γ := by
          intro w hw
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hw
          subst w
          refine ih (sizeOf vs[i]) ?_ rfl
          have hlt := Values.getElem_sizeOf_lt vs i hi
          simp only [Value.adt.sizeOf_spec] at hsize
          omega
        have build : ∀ xs : List Value,
            (∀ w ∈ xs,
              (w.endHardShrBorrows Γ).NoHardShrBorrow Γ) →
            Values.NoHardShrBorrow Γ
              (Values.endHardShrBorrows Γ xs) := by
          intro xs hall
          induction xs with
          | nil => trivial
          | cons head tail ihList =>
              exact ⟨hall head (by simp),
                ihList (fun w hw => hall w (by simp [hw]))⟩
        exact build vs hcomponents
    | mutBorrow ℓ α₀ α τ_p₀ τ_p current
    | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c current =>
        exact ih (sizeOf current) (by
          simp at hsize ⊢
          omega) (v := current) rfl
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c
    | deadShrBorrow α τ₀ τ_p => trivial
    | virtualMutLoan α₀ α inner τ_f τs
    | fakeMutLoan α inner
    | shrLoan _ _ α inner
    | box inner =>
        exact ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) rfl
    | shrBorrow ℓ α₀ τ₀ α τ =>
        by_cases! hmem : ¬ BC.LftLive Γ α₀
        · simp [Value.endHardShrBorrows,
            Value.NoHardShrBorrow, hmem]
        · simp [Value.endHardShrBorrows,
            Value.NoHardShrBorrow, hmem]
    | bot inner τ =>
        cases inner with
        | none => trivial
        | some inner =>
            exact ih (sizeOf inner) (by
              simp at hsize ⊢
              omega) (v := inner) rfl
    | ifThenElse s b inner τ_i_0 τ =>
        exact ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) rfl

private theorem Value.NoHardShrBorrow.read
    {Γ : BC.LftCtx} {v r : Value}
    {Q : PathElems}
    (h : v.NoHardShrBorrow Γ)
    (hread : Read v Q r) :
    r.NoHardShrBorrow Γ := by
  induction hread with
  | resLoan hs hp hr ih | activatedResLoan hs hp hr ih | ghost hs hp hr ih
  | activatedResBorrow hs hp hr ih | cyclicResLoan hs hp hr ih | ifThenElse hs hp hr ih =>
      subst hs
      exact ih h
  | base hQ hr =>
      subst hr
      exact h
  | var hsource hQ hinner ih =>
      subst hsource
      exact ih h
  | derefBox hsource hQ hinner ih =>
      subst hsource
      exact ih h
  | derefMutBorrow hsource hQ hinner ih =>
      subst hsource
      exact ih h
  | cyclicMutBorrow hsource hQ hinner ih =>
      subst hsource
      exact ih h
  | virtualMutLoan hsource hQ hinner ih =>
      subst hsource
      exact ih h
  | fakeMutLoan hsource hQ hinner ih =>
      subst hsource
      exact ih h
  | bot hsource hQ hinner ih =>
      subst hsource
      exact ih h
  | shrLoan hsource hQ hinner ih =>
      subst hsource
      exact ih h
  | fieldTuple hsource hlookup hQ hinner ih =>
      subst hsource
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      apply ih
      rw [← hget]
      exact Values.NoHardShrBorrow.get h _ hi

  | fieldAdt hsource hlookup hQ hinner ih =>
      subst hsource
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      apply ih
      rw [← hget]
      exact Values.NoHardShrBorrow.get h _ hi

private theorem Values.NoHardShrBorrow.of_get {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].NoHardShrBorrow Γ) :
    Values.NoHardShrBorrow Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      refine ⟨h 0 (by simp), ih ?_⟩
      intro i hi
      exact h (i + 1) (by simpa using Nat.succ_lt_succ hi)

private theorem Value.NoHardShrBorrow.of_reads {Γ : BC.LftCtx} {v : Value}
    (h : ∀ {Pi : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value},
      Read v Pi (.shrBorrow ℓ α₀ τ₀ α τ) → BC.LftLive Γ α₀) :
    v.NoHardShrBorrow Γ := by
  cases v with
  | lit | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow | fnPtr => trivial
  | var name inner =>
      exact Value.NoHardShrBorrow.of_reads (v := inner) (fun hr => h (.var rfl rfl hr))
  | box inner =>
      exact Value.NoHardShrBorrow.of_reads (v := inner) (fun hr => h (.derefBox rfl rfl hr))
  | mutBorrow ℓ α₀ α τ₀ τ inner =>
      exact Value.NoHardShrBorrow.of_reads (v := inner) (fun hr => h (.derefMutBorrow rfl rfl hr))
  | cyclicMutBorrow ℓ Α_c β τ_p_0 p τ_c_0 c inner =>
      exact Value.NoHardShrBorrow.of_reads (v := inner) (fun hr => h (.cyclicMutBorrow rfl rfl hr))
  | virtualMutLoan α₀ α inner f ts =>
      exact Value.NoHardShrBorrow.of_reads (v := inner) (fun hr => h (.virtualMutLoan rfl rfl hr))
  | fakeMutLoan α inner =>
      exact Value.NoHardShrBorrow.of_reads (v := inner) (fun hr => h (.fakeMutLoan rfl rfl hr))
  | shrLoan vis ℓ α inner =>
      exact Value.NoHardShrBorrow.of_reads (v := inner) (fun hr => h (.shrLoan rfl rfl hr))
  | resLoan res ℓ α₀ α p inner vis β₀ β f ts =>
      exact Value.NoHardShrBorrow.of_reads (v := inner) (fun hr => h (.resLoan rfl rfl hr))
  | activatedResLoan α p c β f inner =>
      exact Value.NoHardShrBorrow.of_reads (v := inner) (fun hr => h (.activatedResLoan rfl rfl hr))
  | ghost inner =>
      exact Value.NoHardShrBorrow.of_reads (v := inner) (fun hr => h (.ghost rfl rfl hr))
  | activatedResBorrow α p β f inner =>
      exact Value.NoHardShrBorrow.of_reads (v := inner) (fun hr => h (.activatedResBorrow rfl rfl hr))
  | cyclicResLoan vis ℓ Α_c β₀ β f ts inner =>
      exact Value.NoHardShrBorrow.of_reads (v := inner) (fun hr => h (.cyclicResLoan rfl rfl hr))
  | deadMutBorrow α τ_p_0 p τ_c_0 c => trivial
  | deadShrBorrow α τ₀ τ => trivial
  | bot inner τ =>
      cases inner with
      | none => trivial
      | some inner =>
          exact Value.NoHardShrBorrow.of_reads (v := inner) (fun hr => h (.bot rfl rfl hr))
  | shrBorrow ℓ α₀ τ₀ α τ => exact h (.base rfl rfl)
  | tuple vs =>
      apply Values.NoHardShrBorrow.of_get
      intro i hi
      have hsize := Values.getElem_sizeOf_lt vs i hi
      exact Value.NoHardShrBorrow.of_reads (v := vs[i])
        (fun hr => h (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr))
  | adt T n cons αs ts vs ηs =>
      apply Values.NoHardShrBorrow.of_get
      intro i hi
      have hsize := Values.getElem_sizeOf_lt vs i hi
      exact Value.NoHardShrBorrow.of_reads (v := vs[i])
        (fun hr => h (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr))
  | ifThenElse s b inner τ_i_0 τ =>
      exact Value.NoHardShrBorrow.of_reads (v := inner) (fun hr => h (.ifThenElse rfl rfl hr))
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- The structural proof mirror is exactly the fixed physical-read condition.
    Conditional alternatives and layout annotations are not physical children. -/
theorem Value.noHardShrBorrow_iff_reads {Γ : BC.LftCtx} {v : Value} :
    v.NoHardShrBorrow Γ ↔
      ∀ {Pi : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
        {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value},
        Read v Pi (.shrBorrow ℓ α₀ τ₀ α τ) → BC.LftLive Γ α₀ := by
  constructor
  · intro h Pi ℓ α₀ τ₀ α τ hr
    exact h.read hr
  · exact Value.NoHardShrBorrow.of_reads

/-- The auxiliary structural mirror agrees exactly with the unchanged
    environment invariant, across all bindings and retained physical values. -/
theorem Env.noHardShrBorrow_iff_bindings {Γ : BC.LftCtx} {Ω : Env} :
    Ω.NoHardShrBorrow Γ ↔ ∀ p ∈ Ω.bindings, p.2.NoHardShrBorrow Γ := by
  constructor
  · intro h p hp
    apply Value.noHardShrBorrow_iff_reads.mpr
    intro Pi ℓ α₀ τ₀ α τ hr
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hp
    have hl : Ω.lookup i = some p.2 := by
      simp only [Env.lookup, List.getElem?_eq_getElem hi, hget, Option.map_some]
    exact h (EnvRead.base (π := ⟨i, Pi⟩) hl hr)
  · intro h π ℓ α₀ τ₀ α τ hr
    cases hr with
    | base hl hi =>
        obtain ⟨binder, hm⟩ := Env.mem_bindings_of_lookup hl
        exact (h (binder, _) hm).read hi

theorem Env.endHardShrBorrows_noHardShr
    {Γ : BC.LftCtx} {Ω : Env} :
    (Ω.endHardShrBorrows Γ).NoHardShrBorrow Γ := by
  intro π ℓ α₀ τ₀ α τ hread
  cases hread with
  | @base root hlook hinner =>
      unfold Env.lookup at hlook
      rw [Env.bindings_endHardShrBorrows, List.getElem?_map] at hlook
      simp only [Option.map_map] at hlook
      obtain ⟨p, hget, hvalue⟩ :=
        Option.map_eq_some_iff.mp hlook
      simp only [Function.comp_apply] at hvalue
      subst root
      have hrootNoHard :=
        Value.endHardShrBorrows_noHardShr
          (v := p.2) (Γ := Γ)
      exact hrootNoHard.read hinner

end BorrowCheck.LLBCA

end
