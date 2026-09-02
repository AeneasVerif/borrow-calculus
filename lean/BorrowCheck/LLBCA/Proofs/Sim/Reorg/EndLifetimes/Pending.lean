module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Work

@[expose] public section

namespace BorrowCheck.LLBCA

noncomputable def Value.depth (v : Value) : Nat := sizeOf v

mutual
noncomputable def Value.pendingCount
    (Alpha : Finset Lifetime) : Value → Nat
  | .lit _ => 0
  | .var _ v => v.pendingCount Alpha
  | .tuple vs => Values.pendingCount Alpha vs
  | .mutLoan _ _ α₀ α _ _ =>
      (if α₀ ∈ Alpha then 1 else 0) +
      (if α ∈ Alpha then 1 else 0)
  | .mutBorrow _ α₀ α _ v =>
      (if α₀ ∈ Alpha then 1 else 0) +
      (if BC.LftMem α Alpha then 1 else 0) +
      v.pendingCount Alpha
  | .deadMutBorrow α _ _ none =>
      if BC.LftMem α Alpha then 1 else 0
  | .deadMutBorrow α _ _ (some v) =>
      (if BC.LftMem α Alpha then 1 else 0) +
      v.pendingCount Alpha
  -- A cyclic mutable loan has no initial lifetime (its borrow has ended) and
  -- stores no value, so only its optional current lifetime can be pending.
  | .cyclicMutLoan _ _ α _ _ =>
      if BC.LftMem α Alpha then 1 else 0
  -- A cyclic mutable borrow is a dead mutable borrow that still holds its
  -- value, so it is charged exactly like `deadMutBorrow _ _ _ (some v)`.
  | .cyclicMutBorrow _ β _ _ v =>
      (if BC.LftMem β Alpha then 1 else 0) +
      v.pendingCount Alpha
  | .virtualMutLoan α₀ α v _ _ =>
      (if α₀ ∈ Alpha then 1 else 0) +
      (if α ∈ Alpha then 1 else 0) +
      v.pendingCount Alpha
  | .fakeMutLoan α v =>
      (if BC.LftMem α Alpha then 1 else 0) +
      v.pendingCount Alpha
  | .shrLoan _ _ α v =>
      (if BC.LftMem α Alpha then 1 else 0) +
      v.pendingCount Alpha
  | .shrBorrow _ _ α₀ _ α _ =>
      (if α₀ ∈ Alpha then 1 else 0) +
      (if BC.LftMem α Alpha then 1 else 0)
  | .deadShrBorrow α _ none =>
      if BC.LftMem α Alpha then 1 else 0
  | .deadShrBorrow α _ (some v) =>
      (if BC.LftMem α Alpha then 1 else 0) +
      v.pendingCount Alpha
  | .box v => v.pendingCount Alpha
  -- The lifetime parameters of an ADT designate no loan or borrow, so only the
  -- fields can hold a pending obligation (mirrors `Value.noLifetimeFor`).
  | .adt _ _ _ _ _ vs => Values.pendingCount Alpha vs
  | .bot none _ => 0
  | .bot (some v) _ => v.pendingCount Alpha

noncomputable def Values.pendingCount
    (Alpha : Finset Lifetime) : List Value → Nat
  | [] => 0
  | v :: vs =>
      v.pendingCount Alpha + Values.pendingCount Alpha vs
end

noncomputable def Env.pendingCount
    (Alpha : Finset Lifetime) (Ω : Env) : Nat :=
  (Ω.bindings.map fun p => p.2.pendingCount Alpha).sum

private theorem Values.pendingCount_eq_zero_iff
    {Alpha : Finset Lifetime} {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      vs[i].pendingCount Alpha = 0 ↔ vs[i].noLifetimeFor Alpha) :
    Values.pendingCount Alpha vs = 0 ↔
      Values.noLifetimeFor Alpha vs := by
  induction vs with
  | nil =>
      simp [Values.pendingCount, Values.noLifetimeFor]
  | cons head tail ih =>
      simp only [Values.pendingCount, Nat.add_eq_zero_iff]
      simp only [Values.noLifetimeFor]
      have hhead := h 0 (by simp)
      have htail : ∀ i (hi : i < tail.length),
          tail[i].pendingCount Alpha = 0 ↔
            tail[i].noLifetimeFor Alpha := by
        intro i hi
        convert h (i + 1)
          (by simpa using Nat.succ_lt_succ hi) using 1
        · simp only [List.getElem_cons_succ]
        · simp only [List.getElem_cons_succ]
      constructor
      · rintro ⟨hheadZero, htailZero⟩ v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · simpa only [List.getElem_cons_zero] using
            hhead.mp hheadZero
        · have htailNone := (ih htail).mp htailZero
          simp only [Values.noLifetimeFor] at htailNone
          exact htailNone v hv
      · intro hall
        refine ⟨hhead.mpr (by
          simpa only [List.getElem_cons_zero] using
            hall head List.mem_cons_self), ?_⟩
        apply (ih htail).mpr
        simp only [Values.noLifetimeFor]
        intro v hv
        exact hall v (List.mem_cons_of_mem head hv)

private theorem Values.noLifetimeFor_noHardPending_of
    {Alpha : Finset Lifetime} {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      vs[i].noLifetimeFor Alpha →
        vs[i].NoHardPending Alpha)
    (hnone : Values.noLifetimeFor Alpha vs) :
    Values.NoHardPending Alpha vs := by
  induction vs with
  | nil => trivial
  | cons head tail ih =>
      simp only [Values.noLifetimeFor] at hnone
      refine ⟨?_, ih ?_ ?_⟩
      · exact h 0 (by simp) (by
          simpa only [List.getElem_cons_zero] using
            hnone head List.mem_cons_self)
      · intro i hi
        convert h (i + 1)
          (by simpa using Nat.succ_lt_succ hi) using 1
        · simp only [List.getElem_cons_succ]
      · simp only [Values.noLifetimeFor]
        intro v hv
        exact hnone v (List.mem_cons_of_mem head hv)

@[simp] theorem Value.pendingCount_eq_zero
    {Alpha : Finset Lifetime} :
    ∀ {v : Value},
      v.pendingCount Alpha = 0 ↔ v.noLifetimeFor Alpha := by
  intro v
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit =>
        simp [Value.pendingCount, Value.noLifetimeFor]
    | var name w =>
        simp only [Value.pendingCount, Value.noLifetimeFor]
        apply ih w.depth (v := w)
        · simp only [Value.depth, Value.var.sizeOf_spec] at hdepth ⊢
          omega
        · rfl
    | tuple vs =>
        simp only [Value.pendingCount, Value.noLifetimeFor]
        apply Values.pendingCount_eq_zero_iff
        intro i hi
        apply ih vs[i].depth
        · have hlt := Value.getElem_size_lt vs i hi
          simp only [Value.depth] at hdepth ⊢
          omega
        · rfl
    | adt T n? cons αs τs vs =>
        simp only [Value.pendingCount, Value.noLifetimeFor]
        apply Values.pendingCount_eq_zero_iff
        intro i hi
        apply ih vs[i].depth
        · have hlt := Values.getElem_sizeOf_lt vs i hi
          simp only [Value.depth, Value.adt.sizeOf_spec] at hdepth ⊢
          omega
        · rfl
    | mutLoan vis ℓ α₀ α τ_f τs =>
        by_cases hα₀ : α₀ ∈ Alpha
        · simp [Value.pendingCount, Value.noLifetimeFor, hα₀]
        · by_cases hα : α ∈ Alpha
          · simp [Value.pendingCount, Value.noLifetimeFor,
              hα₀, hα]
          · simp [Value.pendingCount, Value.noLifetimeFor,
              hα₀, hα]
    | mutBorrow ℓ α₀ α τ_p w =>
        have hi := ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) rfl
        by_cases hα₀ : α₀ ∈ Alpha
        · simp [Value.pendingCount, Value.noLifetimeFor, hα₀]
        · by_cases hα : BC.LftMem α Alpha
          · simp [Value.pendingCount, Value.noLifetimeFor,
              hα₀, hα]
          · simp [Value.pendingCount, Value.noLifetimeFor,
              hα₀, hα, hi]
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none =>
            by_cases hα : BC.LftMem α Alpha
            · simp [Value.pendingCount, Value.noLifetimeFor, hα]
            · simp [Value.pendingCount, Value.noLifetimeFor, hα]
        | some w =>
            have hi := ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) rfl
            by_cases hα : BC.LftMem α Alpha
            · simp [Value.pendingCount, Value.noLifetimeFor, hα]
            · simp [Value.pendingCount, Value.noLifetimeFor,
                hα, hi]
    | cyclicMutLoan vis ℓ α τ_f τs =>
        by_cases hα : BC.LftMem α Alpha
        · simp [Value.pendingCount, Value.noLifetimeFor, hα]
        · simp [Value.pendingCount, Value.noLifetimeFor, hα]
    | cyclicMutBorrow ℓ β τ_p τ_c w =>
        have hi := ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) rfl
        by_cases hβ : BC.LftMem β Alpha
        · simp [Value.pendingCount, Value.noLifetimeFor, hβ]
        · simp [Value.pendingCount, Value.noLifetimeFor, hβ, hi]
    | virtualMutLoan α₀ α w τ_f τs =>
        have hi := ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) rfl
        by_cases hα₀ : α₀ ∈ Alpha
        · simp [Value.pendingCount, Value.noLifetimeFor,
            BC.LftMem, hα₀]
        · by_cases hα : α ∈ Alpha
          · simp [Value.pendingCount, Value.noLifetimeFor,
              BC.LftMem, hα₀, hα]
          · simp [Value.pendingCount, Value.noLifetimeFor,
              BC.LftMem, hα₀, hα, hi]
    | fakeMutLoan α w =>
        have hi := ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) rfl
        by_cases hα : BC.LftMem α Alpha
        · simp [Value.pendingCount, Value.noLifetimeFor, hα]
        · simp [Value.pendingCount, Value.noLifetimeFor,
            hα, hi]
    | shrLoan vis ℓ α w =>
        have hi := ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) rfl
        by_cases hα : BC.LftMem α Alpha
        · simp [Value.pendingCount, Value.noLifetimeFor, hα]
        · simp [Value.pendingCount, Value.noLifetimeFor,
            hα, hi]
    | shrBorrow ℓ P α₀ τ₀ α τ =>
        by_cases hα₀ : α₀ ∈ Alpha
        · simp [Value.pendingCount, Value.noLifetimeFor, hα₀]
        · by_cases hα : BC.LftMem α Alpha
          · simp [Value.pendingCount, Value.noLifetimeFor,
              hα₀, hα]
          · simp [Value.pendingCount, Value.noLifetimeFor,
              hα₀, hα]
    | deadShrBorrow α τ inner =>
        cases inner with
        | none =>
            by_cases hα : BC.LftMem α Alpha
            · simp [Value.pendingCount, Value.noLifetimeFor, hα]
            · simp [Value.pendingCount, Value.noLifetimeFor, hα]
        | some w =>
            have hi := ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) rfl
            by_cases hα : BC.LftMem α Alpha
            · simp [Value.pendingCount, Value.noLifetimeFor, hα]
            · simp [Value.pendingCount, Value.noLifetimeFor,
                hα, hi]
    | box w =>
        simp only [Value.pendingCount, Value.noLifetimeFor]
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) rfl
    | bot inner τ =>
        cases inner with
        | none =>
            simp [Value.pendingCount, Value.noLifetimeFor]
        | some w =>
            simp only [Value.pendingCount, Value.noLifetimeFor]
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) rfl

@[simp] theorem Env.pendingCount_eq_zero
    {Alpha : Finset Lifetime} {Ω : Env} :
    Ω.pendingCount Alpha = 0 ↔ Ω.noLifetimeFor Alpha := by
  cases Ω with
  | mk bindings =>
      induction bindings with
      | nil =>
          simp [Env.pendingCount, Env.noLifetimeFor]
      | cons p ps ih =>
          simp only [Env.pendingCount, List.map_cons,
            List.sum_cons, Nat.add_eq_zero_iff,
            Env.noLifetimeFor, List.mem_cons]
          rw [Value.pendingCount_eq_zero]
          constructor
          · rintro ⟨hp, hps⟩ q (rfl | hq)
            · exact hp
            · exact (ih.mp hps) q hq
          · intro hall
            exact ⟨hall p (Or.inl rfl),
              ih.mpr (fun q hq => hall q (Or.inr hq))⟩

private theorem Value.noLifetimeFor_noHardPending
    {Alpha : Finset Lifetime} :
    ∀ {v : Value}, v.noLifetimeFor Alpha →
      v.NoHardPending Alpha := by
  intro v hnone
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit => trivial
    | var name w =>
        simp only [Value.noLifetimeFor] at hnone
        apply ih w.depth (v := w)
        · simp only [Value.depth, Value.var.sizeOf_spec] at hdepth ⊢
          omega
        · exact hnone
        · rfl
    | tuple vs =>
        simp only [Value.noLifetimeFor] at hnone
        apply Values.noLifetimeFor_noHardPending_of
          (hnone := hnone)
        intro i hi hcomponent
        apply ih vs[i].depth
        · have hlt := Value.getElem_size_lt vs i hi
          simp only [Value.depth] at hdepth ⊢
          omega
        · exact hcomponent
        · rfl
    | adt T n? cons αs τs vs =>
        simp only [Value.noLifetimeFor] at hnone
        apply Values.noLifetimeFor_noHardPending_of
          (hnone := hnone)
        intro i hi hcomponent
        apply ih vs[i].depth
        · have hlt := Values.getElem_sizeOf_lt vs i hi
          simp only [Value.depth, Value.adt.sizeOf_spec] at hdepth ⊢
          omega
        · exact hcomponent
        · rfl
    | mutLoan =>
        simp only [Value.noLifetimeFor] at hnone
        exact hnone
    | mutBorrow ℓ α₀ α τ_p w =>
        simp only [Value.noLifetimeFor] at hnone
        exact ⟨hnone.1, ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone.2.2 rfl⟩
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none => trivial
        | some w =>
            simp only [Value.noLifetimeFor] at hnone
            change w.NoHardPending Alpha
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hnone.2 rfl
    | cyclicMutLoan =>
        simp only [Value.noLifetimeFor] at hnone
        exact hnone
    | cyclicMutBorrow ℓ β τ_p τ_c w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.NoHardPending Alpha
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone.2 rfl
    | virtualMutLoan α₀ α w τ_f τs =>
        simp only [Value.noLifetimeFor] at hnone
        have hα₀ : α₀ ∉ Alpha := by
          simpa [BC.LftMem] using hnone.1
        exact ⟨hα₀, hnone.2.1, ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone.2.2 rfl⟩
    | fakeMutLoan α w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.NoHardPending Alpha
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone.2 rfl
    | shrLoan vis ℓ α w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.NoHardPending Alpha
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone.2 rfl
    | shrBorrow =>
        simp only [Value.noLifetimeFor] at hnone
        exact hnone.1
    | deadShrBorrow α τ inner =>
        cases inner with
        | none => trivial
        | some w =>
            simp only [Value.noLifetimeFor] at hnone
            change w.NoHardPending Alpha
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hnone.2 rfl
    | box w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.NoHardPending Alpha
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone rfl
    | bot inner τ =>
        cases inner with
        | none => trivial
        | some w =>
            simp only [Value.noLifetimeFor] at hnone
            change w.NoHardPending Alpha
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hnone rfl

inductive Value.PendingHead
    (Alpha : Finset Lifetime) (target : Value) : Prop where
  | mutLoanFixed : ∀ {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      target = .mutLoan vis ℓ α₀ α τ_f τs →
      α₀ ∈ Alpha → PendingHead Alpha target
  | mutLoanCurrent : ∀ {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      target = .mutLoan vis ℓ α₀ α τ_f τs →
      α ∈ Alpha → PendingHead Alpha target
  | mutBorrowFixed :
      target = .mutBorrow ℓ α₀ α τ_p v →
      α₀ ∈ Alpha → PendingHead Alpha target
  | mutBorrowCurrent :
      target = .mutBorrow ℓ α₀ α τ_p v →
      BC.LftMem α Alpha → PendingHead Alpha target
  | deadMutBorrow :
      target = .deadMutBorrow α τ_p τ_c inner →
      BC.LftMem α Alpha → PendingHead Alpha target
  /-- A cyclic mutable loan has a single, optional lifetime. -/
  | cyclicMutLoan :
      target = .cyclicMutLoan vis ℓ α τ_f τs →
      BC.LftMem α Alpha → PendingHead Alpha target
  /-- A cyclic mutable borrow is a dead borrow that still holds its value; its
      own lifetime can be pending, exactly as a dead mutable borrow's. -/
  | cyclicMutBorrow :
      target = .cyclicMutBorrow ℓ β τ_p τ_c v →
      BC.LftMem β Alpha → PendingHead Alpha target
  | virtualMutLoanFixed :
      target = .virtualMutLoan α₀ α v τ_f τs →
      α₀ ∈ Alpha → PendingHead Alpha target
  | virtualMutLoanCurrent :
      target = .virtualMutLoan α₀ α v τ_f τs →
      α ∈ Alpha → PendingHead Alpha target
  | fakeMutLoan :
      target = .fakeMutLoan α v →
      BC.LftMem α Alpha → PendingHead Alpha target
  | shrLoan :
      target = .shrLoan vis ℓ α v →
      BC.LftMem α Alpha → PendingHead Alpha target
  | shrBorrowFixed :
      target = .shrBorrow ℓ P α₀ τ₀ α τ →
      α₀ ∈ Alpha → PendingHead Alpha target
  | shrBorrowCurrent :
      target = .shrBorrow ℓ P α₀ τ₀ α τ →
      BC.LftMem α Alpha → PendingHead Alpha target
  | deadShrBorrow :
      target = .deadShrBorrow α τ inner →
      BC.LftMem α Alpha → PendingHead Alpha target

def Value.PendingHead.InnerFree
    (Alpha : Finset Lifetime) : Value → Prop
  | .mutBorrow _ _ _ _ v => v.pendingCount Alpha = 0
  | .virtualMutLoan _ _ v _ _ => v.pendingCount Alpha = 0
  | _ => True

private theorem Value.pendingCount_pos_ready_read
    {Alpha : Finset Lifetime} :
    ∀ {v : Value}, 0 < v.pendingCount Alpha →
      ∃ Q r, Read v Q r ∧ r.PendingHead Alpha ∧
        Value.PendingHead.InnerFree Alpha r := by
  intro v hpos
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit =>
        simp [Value.pendingCount] at hpos
    | var name w =>
        simp only [Value.pendingCount] at hpos
        obtain ⟨Q, r, hr, hp, hf⟩ :=
          ih w.depth (by
            simp [Value.depth] at hdepth ⊢
            omega) hpos rfl
        exact ⟨.var :: Q, r, .var rfl rfl hr, hp, hf⟩
    | tuple vs =>
        have exists_pos : ∀ xs : List Value,
            0 < Values.pendingCount Alpha xs →
            ∃ i, ∃ hi : i < xs.length,
              0 < xs[i].pendingCount Alpha := by
          intro xs hxs
          induction xs with
          | nil => simp [Values.pendingCount] at hxs
          | cons head tail ihList =>
              simp only [Values.pendingCount] at hxs
              by_cases hhead : 0 < head.pendingCount Alpha
              · exact ⟨0, by simp, by simpa using hhead⟩
              · have hheadZero :=
                  Nat.eq_zero_of_not_pos hhead
                obtain ⟨i, hi, hpositive⟩ :=
                  ihList (by simpa [hheadZero] using hxs)
                exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi,
                  by simpa only [List.getElem_cons_succ] using hpositive⟩
        obtain ⟨i, hi, hcomponent⟩ :=
          exists_pos vs (by simpa only [Value.pendingCount] using hpos)
        obtain ⟨Q, r, hr, hp, hf⟩ :=
          ih vs[i].depth (by
            have hlt := Value.getElem_size_lt vs i hi
            simp only [Value.depth] at hdepth ⊢
            omega) hcomponent rfl
        exact ⟨.field i :: Q, r,
          .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr,
          hp, hf⟩
    | adt T n? cons αs τs vs =>
        have exists_pos : ∀ xs : List Value,
            0 < Values.pendingCount Alpha xs →
            ∃ i, ∃ hi : i < xs.length,
              0 < xs[i].pendingCount Alpha := by
          intro xs hxs
          induction xs with
          | nil => simp [Values.pendingCount] at hxs
          | cons head tail ihList =>
              simp only [Values.pendingCount] at hxs
              by_cases hhead : 0 < head.pendingCount Alpha
              · exact ⟨0, by simp, by simpa using hhead⟩
              · have hheadZero :=
                  Nat.eq_zero_of_not_pos hhead
                obtain ⟨i, hi, hpositive⟩ :=
                  ihList (by simpa [hheadZero] using hxs)
                exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi,
                  by simpa only [List.getElem_cons_succ] using hpositive⟩
        obtain ⟨i, hi, hcomponent⟩ :=
          exists_pos vs (by simpa only [Value.pendingCount] using hpos)
        obtain ⟨Q, r, hr, hp, hf⟩ :=
          ih vs[i].depth (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp only [Value.depth, Value.adt.sizeOf_spec] at hdepth ⊢
            omega) hcomponent rfl
        exact ⟨.field i :: Q, r,
          .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr,
          hp, hf⟩
    | mutLoan vis ℓ α₀ α τ_f τs =>
        by_cases hα₀ : α₀ ∈ Alpha
        · exact ⟨[], _, .base rfl rfl,
            .mutLoanFixed rfl hα₀, trivial⟩
        · by_cases hα : α ∈ Alpha
          · exact ⟨[], _, .base rfl rfl,
              .mutLoanCurrent rfl hα, trivial⟩
          · simp [Value.pendingCount, hα₀, hα] at hpos
    | mutBorrow ℓ α₀ α τ_p w =>
        by_cases hw : 0 < w.pendingCount Alpha
        · obtain ⟨Q, r, hr, hp, hf⟩ :=
            ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hw rfl
          exact ⟨.deref :: Q, r,
            .derefMutBorrow rfl rfl hr, hp, hf⟩
        · have hw0 : w.pendingCount Alpha = 0 :=
            Nat.eq_zero_of_not_pos hw
          by_cases hα₀ : α₀ ∈ Alpha
          · exact ⟨[], _, .base rfl rfl,
              .mutBorrowFixed rfl hα₀, hw0⟩
          · by_cases hα : BC.LftMem α Alpha
            · exact ⟨[], _, .base rfl rfl,
                .mutBorrowCurrent rfl hα, hw0⟩
            · simp [Value.pendingCount, hα₀, hα, hw0] at hpos
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none =>
            by_cases hα : BC.LftMem α Alpha
            · exact ⟨[], _, .base rfl rfl,
                .deadMutBorrow rfl hα, trivial⟩
            · simp [Value.pendingCount, hα] at hpos
        | some w =>
            by_cases hw : 0 < w.pendingCount Alpha
            · obtain ⟨Q, r, hr, hp, hf⟩ :=
                ih w.depth (by
                  simp [Value.depth] at hdepth ⊢
                  omega) hw rfl
              exact ⟨.bot :: Q, r,
                .deadMutBorrow rfl rfl hr, hp, hf⟩
            · have hw0 : w.pendingCount Alpha = 0 :=
                Nat.eq_zero_of_not_pos hw
              by_cases hα : BC.LftMem α Alpha
              · exact ⟨[], _, .base rfl rfl,
                  .deadMutBorrow rfl hα, trivial⟩
              · simp [Value.pendingCount, hα, hw0] at hpos
    | cyclicMutLoan vis ℓ α τ_f τs =>
        by_cases hα : BC.LftMem α Alpha
        · exact ⟨[], _, .base rfl rfl,
            .cyclicMutLoan rfl hα, trivial⟩
        · simp [Value.pendingCount, hα] at hpos
    | cyclicMutBorrow ℓ β τ_p τ_c w =>
        by_cases hw : 0 < w.pendingCount Alpha
        · obtain ⟨Q, r, hr, hp, hf⟩ :=
            ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hw rfl
          exact ⟨.cycle :: Q, r,
            .cyclicMutBorrow rfl rfl hr, hp, hf⟩
        · have hw0 : w.pendingCount Alpha = 0 :=
            Nat.eq_zero_of_not_pos hw
          by_cases hβ : BC.LftMem β Alpha
          · exact ⟨[], _, .base rfl rfl,
              .cyclicMutBorrow rfl hβ, trivial⟩
          · simp [Value.pendingCount, hβ, hw0] at hpos
    | virtualMutLoan α₀ α w τ_f τs =>
        by_cases hw : 0 < w.pendingCount Alpha
        · obtain ⟨Q, r, hr, hp, hf⟩ :=
            ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hw rfl
          exact ⟨.loan :: Q, r,
            .virtualMutLoan rfl rfl hr, hp, hf⟩
        · have hw0 : w.pendingCount Alpha = 0 :=
            Nat.eq_zero_of_not_pos hw
          by_cases hα₀ : α₀ ∈ Alpha
          · exact ⟨[], _, .base rfl rfl,
              .virtualMutLoanFixed rfl hα₀, hw0⟩
          · by_cases hα : α ∈ Alpha
            · exact ⟨[], _, .base rfl rfl,
                .virtualMutLoanCurrent rfl hα, hw0⟩
            · simp [Value.pendingCount, hα₀, hα, hw0] at hpos
    | fakeMutLoan α w =>
        by_cases hw : 0 < w.pendingCount Alpha
        · obtain ⟨Q, r, hr, hp, hf⟩ :=
            ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hw rfl
          exact ⟨.loan :: Q, r,
            .fakeMutLoan rfl rfl hr, hp, hf⟩
        · have hw0 : w.pendingCount Alpha = 0 :=
            Nat.eq_zero_of_not_pos hw
          by_cases hα : BC.LftMem α Alpha
          · exact ⟨[], _, .base rfl rfl,
              .fakeMutLoan rfl hα, trivial⟩
          · simp [Value.pendingCount, hα, hw0] at hpos
    | shrLoan vis ℓ α w =>
        by_cases hw : 0 < w.pendingCount Alpha
        · obtain ⟨Q, r, hr, hp, hf⟩ :=
            ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hw rfl
          exact ⟨.loan :: Q, r,
            .shrLoan rfl rfl hr, hp, hf⟩
        · have hw0 : w.pendingCount Alpha = 0 :=
            Nat.eq_zero_of_not_pos hw
          by_cases hα : BC.LftMem α Alpha
          · exact ⟨[], _, .base rfl rfl,
              .shrLoan rfl hα, trivial⟩
          · simp [Value.pendingCount, hα, hw0] at hpos
    | shrBorrow ℓ P α₀ τ₀ α τ =>
        by_cases hα₀ : α₀ ∈ Alpha
        · exact ⟨[], _, .base rfl rfl,
            .shrBorrowFixed rfl hα₀, trivial⟩
        · by_cases hα : BC.LftMem α Alpha
          · exact ⟨[], _, .base rfl rfl,
              .shrBorrowCurrent rfl hα, trivial⟩
          · simp [Value.pendingCount, hα₀, hα] at hpos
    | deadShrBorrow α τ inner =>
        cases inner with
        | none =>
            by_cases hα : BC.LftMem α Alpha
            · exact ⟨[], _, .base rfl rfl,
                .deadShrBorrow rfl hα, trivial⟩
            · simp [Value.pendingCount, hα] at hpos
        | some w =>
            by_cases hw : 0 < w.pendingCount Alpha
            · obtain ⟨Q, r, hr, hp, hf⟩ :=
                ih w.depth (by
                  simp [Value.depth] at hdepth ⊢
                  omega) hw rfl
              exact ⟨.bot :: Q, r,
                .deadShrBorrow rfl rfl hr, hp, hf⟩
            · have hw0 : w.pendingCount Alpha = 0 :=
                Nat.eq_zero_of_not_pos hw
              by_cases hα : BC.LftMem α Alpha
              · exact ⟨[], _, .base rfl rfl,
                  .deadShrBorrow rfl hα, trivial⟩
              · simp [Value.pendingCount, hα, hw0] at hpos
    | box w =>
        simp only [Value.pendingCount] at hpos
        obtain ⟨Q, r, hr, hp, hf⟩ :=
          ih w.depth (by
            simp [Value.depth] at hdepth ⊢
            omega) hpos rfl
        exact ⟨.deref :: Q, r,
          .derefBox rfl rfl hr, hp, hf⟩
    | bot inner τ =>
        cases inner with
        | none =>
            simp [Value.pendingCount] at hpos
        | some w =>
            simp only [Value.pendingCount] at hpos
            obtain ⟨Q, r, hr, hp, hf⟩ :=
              ih w.depth (by
                simp [Value.depth] at hdepth ⊢
                omega) hpos rfl
            exact ⟨.bot :: Q, r,
              .bot rfl rfl hr, hp, hf⟩

theorem Env.pendingCount_pos_ready_read
    {Alpha : Finset Lifetime} {Ω : Env}
    (hpos : 0 < Ω.pendingCount Alpha) :
    ∃ π r, EnvRead Ω π r ∧ r.PendingHead Alpha ∧
      Value.PendingHead.InnerFree Alpha r := by
  cases Ω with
  | mk bindings =>
      unfold Env.pendingCount at hpos
      induction bindings with
      | nil =>
          simp at hpos
      | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons] at hpos
          by_cases hp : 0 < p.2.pendingCount Alpha
          · obtain ⟨Q, r, hr, hs, hf⟩ :=
              Value.pendingCount_pos_ready_read hp
            exact ⟨⟨0, Q⟩, r,
              EnvRead.base (by simp [Env.lookup]) hr, hs, hf⟩
          · have hp0 : p.2.pendingCount Alpha = 0 :=
              Nat.eq_zero_of_not_pos hp
            simp [hp0] at hpos
            obtain ⟨π, r, hr, hs, hf⟩ := ih hpos
            exact ⟨⟨π.pos + 1, π.projs⟩, r, by
              cases hr with
              | base hlook hread =>
                  exact EnvRead.base (by
                    simpa [Env.lookup] using hlook) hread,
              hs, hf⟩

private noncomputable def Value.pendingCountAt
    (Alpha : Finset Lifetime)
    (v : Value) (P : PathElems) : Option Nat :=
  match P with
  | [] => some (v.pendingCount Alpha)
  | e :: P =>
      match v, e with
      | .var _ v, .var => v.pendingCountAt Alpha P
      | .box v, .deref => v.pendingCountAt Alpha P
      | .mutBorrow _ _ _ _ v, .deref =>
          v.pendingCountAt Alpha P
      | .deadMutBorrow _ _ _ (some v), .bot =>
          v.pendingCountAt Alpha P
      | .deadShrBorrow _ _ (some v), .bot =>
          v.pendingCountAt Alpha P
      | .cyclicMutBorrow _ _ _ _ v, .cycle =>
          v.pendingCountAt Alpha P
      | .virtualMutLoan _ _ v _ _, .loan =>
          v.pendingCountAt Alpha P
      | .fakeMutLoan _ v, .loan => v.pendingCountAt Alpha P
      | .bot (some v) _, .bot => v.pendingCountAt Alpha P
      | .shrLoan _ _ _ v, .loan => v.pendingCountAt Alpha P
      | .tuple vs, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.pendingCountAt Alpha P
      | .adt _ _ _ _ _ vs, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.pendingCountAt Alpha P
      | _, _ => none

private theorem Read.pendingCountAt
    {Alpha : Finset Lifetime}
    {v old : Value} {P : PathElems}
    (h : Read v P old) :
    v.pendingCountAt Alpha P =
      some (old.pendingCount Alpha) := by
  induction h with
  | base hP hv =>
      subst hP
      subst hv
      simp [Value.pendingCountAt]
  | var hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | derefBox hv hP hinner ih
  | derefMutBorrow hv hP hinner ih
  | deadMutBorrow hv hP hinner ih
  | deadShrBorrow hv hP hinner ih
  | cyclicMutBorrow hv hP hinner ih
  | virtualMutLoan hv hP hinner ih
  | fakeMutLoan hv hP hinner ih
  | bot hv hP hinner ih
  | shrLoan hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | fieldTuple hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.pendingCountAt, hlookup]
      exact ih
  | fieldAdt hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.pendingCountAt, hlookup]
      exact ih

private theorem Values.pendingCount_set_balance
    {Alpha : Finset Lifetime} :
    ∀ {vs : List Value} {i : Nat} {old new : Value},
      vs[i]? = some old →
      Values.pendingCount Alpha (vs.set i new) +
          old.pendingCount Alpha =
        Values.pendingCount Alpha vs + new.pendingCount Alpha := by
  intro vs
  induction vs with
  | nil =>
      intro i
      simp
  | cons v vs ih =>
      intro i old new hget
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst v
          simp only [List.set_cons_zero, Values.pendingCount]
          ac_rfl
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ, Values.pendingCount]
          have hbalance := ih (new := new) hget
          omega

private theorem Write.pendingCount_balance
    {Alpha : Finset Lifetime}
    {v new out : Value} {P : PathElems}
    (h : Write v P new out) :
    out.pendingCount Alpha +
        (v.pendingCountAt Alpha P).getD 0 =
      v.pendingCount Alpha + new.pendingCount Alpha := by
  induction h with
  | base hP hout =>
      subst hP
      subst hout
      simp [Value.pendingCountAt, Nat.add_comm]
  | var hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.pendingCount, Value.pendingCountAt]
      omega
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | shrLoan hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.pendingCount, Value.pendingCountAt]
      omega
  | @fieldTuple _ _ _ old replacement vs i projs Pi
      hv hlookup hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.pendingCount, Value.pendingCountAt, hlookup]
      have hlist := Values.pendingCount_set_balance
        (Alpha := Alpha) (new := replacement) hlookup
      omega
  | @fieldAdt _ _ _ old replacement T n? cns αs τs vs i projs Pi
      hv hlookup hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.pendingCount, Value.pendingCountAt, hlookup]
      have hlist := Values.pendingCount_set_balance
        (Alpha := Alpha) (new := replacement) hlookup
      omega

private theorem Value.pendingCount_write_lt
    {Alpha : Finset Lifetime}
    {v old new out : Value} {P : PathElems}
    (hread : Read v P old)
    (hwrite : Write v P new out)
    (hlt : new.pendingCount Alpha < old.pendingCount Alpha) :
    out.pendingCount Alpha < v.pendingCount Alpha := by
  have hbalance :=
    hwrite.pendingCount_balance (Alpha := Alpha)
  have hAt := hread.pendingCountAt (Alpha := Alpha)
  rw [hAt] at hbalance
  simp only [Option.getD_some] at hbalance
  omega

private theorem pendingCountSum_set_balance
    {Alpha : Finset Lifetime} :
    ∀ {bindings : List (TypedBinder × Value)}
      {i : Nat} {b : TypedBinder} {old new : Value},
      bindings[i]? = some (b, old) →
      ((bindings.set i (b, new)).map
          fun p => p.2.pendingCount Alpha).sum +
          old.pendingCount Alpha =
        (bindings.map fun p => p.2.pendingCount Alpha).sum +
          new.pendingCount Alpha := by
  intro bindings
  induction bindings with
  | nil =>
      intro i
      simp
  | cons p ps ih =>
      intro i b old new hget
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst p
          simp
          omega
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ, List.map_cons,
            List.sum_cons]
          have hbalance := ih (new := new) hget
          omega

theorem Env.pendingCount_write_balance
    {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω') :
    Ω'.pendingCount Alpha + old.pendingCount Alpha =
      Ω.pendingCount Alpha + new.pendingCount Alpha := by
  cases hread with
  | base hlook hread =>
      cases hwrite with
      | @base root root' hlook' hwrite hΩ =>
          have hroot := Option.some.inj
            (hlook.symm.trans hlook')
          subst hroot
          subst Ω'
          obtain ⟨b, hget, hvalue⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hvalue
          cases Ω with
          | mk bindings =>
              unfold Env.update Env.pendingCount
              simp only [hget]
              have henv :=
                pendingCountSum_set_balance
                  (Alpha := Alpha) (new := root') hget
              have hvalue :=
                hwrite.pendingCount_balance (Alpha := Alpha)
              have hAt :=
                hread.pendingCountAt (Alpha := Alpha)
              rw [hAt] at hvalue
              simp only [Option.getD_some] at hvalue
              have henv' :
                  (List.map (fun p =>
                    p.2.pendingCount Alpha)
                    (bindings.set π.pos (b.1, root'))).sum +
                      b.2.pendingCount Alpha =
                    (List.map (fun p =>
                      p.2.pendingCount Alpha) bindings).sum +
                      root'.pendingCount Alpha := by
                simpa using henv
              omega

theorem Env.pendingCount_write_lt
    {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hlt : new.pendingCount Alpha <
      old.pendingCount Alpha) :
    Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  have hbalance :=
    Env.pendingCount_write_balance
      (Alpha := Alpha) hread hwrite
  omega


/-! ### The hard-obligation count of an environment

`Env.hardCount` counts exactly the obligations `Value.NoHardPending` forbids.
It is the measure `Env.ReorgInvariant.runHard` terminates on: a hard step always
removes at least one hard obligation, whereas it may legitimately *increase* the
total pending count, because the value it gives back is transported to the
loan's future type and that type may shorten a borrow's current lifetime into
`Alpha`.

The balance machinery below mirrors the `Env.pendingCount` machinery above
one-for-one; both counts are "local charge plus the charges of the children a
`Read`/`Write` may descend into", which is what makes the balance lemmas hold.
-/

noncomputable def Env.hardCount
    (Alpha : Finset Lifetime) (Ω : Env) : Nat :=
  (Ω.bindings.map fun p => p.2.hardCount Alpha).sum

private noncomputable def Value.hardCountAt
    (Alpha : Finset Lifetime)
    (v : Value) (P : PathElems) : Option Nat :=
  match P with
  | [] => some (v.hardCount Alpha)
  | e :: P =>
      match v, e with
      | .var _ v, .var => v.hardCountAt Alpha P
      | .box v, .deref => v.hardCountAt Alpha P
      | .mutBorrow _ _ _ _ v, .deref =>
          v.hardCountAt Alpha P
      | .deadMutBorrow _ _ _ (some v), .bot =>
          v.hardCountAt Alpha P
      | .deadShrBorrow _ _ (some v), .bot =>
          v.hardCountAt Alpha P
      | .cyclicMutBorrow _ _ _ _ v, .cycle =>
          v.hardCountAt Alpha P
      | .virtualMutLoan _ _ v _ _, .loan =>
          v.hardCountAt Alpha P
      | .fakeMutLoan _ v, .loan => v.hardCountAt Alpha P
      | .bot (some v) _, .bot => v.hardCountAt Alpha P
      | .shrLoan _ _ _ v, .loan => v.hardCountAt Alpha P
      | .tuple vs, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.hardCountAt Alpha P
      | .adt _ _ _ _ _ vs, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.hardCountAt Alpha P
      | _, _ => none

private theorem Read.hardCountAt
    {Alpha : Finset Lifetime}
    {v old : Value} {P : PathElems}
    (h : Read v P old) :
    v.hardCountAt Alpha P =
      some (old.hardCount Alpha) := by
  induction h with
  | base hP hv =>
      subst hP
      subst hv
      simp [Value.hardCountAt]
  | var hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | derefBox hv hP hinner ih
  | derefMutBorrow hv hP hinner ih
  | deadMutBorrow hv hP hinner ih
  | deadShrBorrow hv hP hinner ih
  | cyclicMutBorrow hv hP hinner ih
  | virtualMutLoan hv hP hinner ih
  | fakeMutLoan hv hP hinner ih
  | bot hv hP hinner ih
  | shrLoan hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | fieldTuple hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.hardCountAt, hlookup]
      exact ih
  | fieldAdt hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.hardCountAt, hlookup]
      exact ih

private theorem Values.hardCount_set_balance
    {Alpha : Finset Lifetime} :
    ∀ {vs : List Value} {i : Nat} {old new : Value},
      vs[i]? = some old →
      Values.hardCount Alpha (vs.set i new) +
          old.hardCount Alpha =
        Values.hardCount Alpha vs + new.hardCount Alpha := by
  intro vs
  induction vs with
  | nil =>
      intro i
      simp
  | cons v vs ih =>
      intro i old new hget
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst v
          simp only [List.set_cons_zero, Values.hardCount]
          ac_rfl
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ, Values.hardCount]
          have hbalance := ih (new := new) hget
          omega

private theorem Write.hardCount_balance
    {Alpha : Finset Lifetime}
    {v new out : Value} {P : PathElems}
    (h : Write v P new out) :
    out.hardCount Alpha +
        (v.hardCountAt Alpha P).getD 0 =
      v.hardCount Alpha + new.hardCount Alpha := by
  induction h with
  | base hP hout =>
      subst hP
      subst hout
      simp [Value.hardCountAt, Nat.add_comm]
  | var hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.hardCount, Value.hardCountAt]
      omega
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | shrLoan hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.hardCount, Value.hardCountAt]
      omega
  | @fieldTuple _ _ _ old replacement vs i projs Pi
      hv hlookup hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.hardCount, Value.hardCountAt, hlookup]
      have hlist := Values.hardCount_set_balance
        (Alpha := Alpha) (new := replacement) hlookup
      omega
  | @fieldAdt _ _ _ old replacement T n? cns αs τs vs i projs Pi
      hv hlookup hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.hardCount, Value.hardCountAt, hlookup]
      have hlist := Values.hardCount_set_balance
        (Alpha := Alpha) (new := replacement) hlookup
      omega

theorem Value.hardCount_write_lt
    {Alpha : Finset Lifetime}
    {v old new out : Value} {P : PathElems}
    (hread : Read v P old)
    (hwrite : Write v P new out)
    (hlt : new.hardCount Alpha < old.hardCount Alpha) :
    out.hardCount Alpha < v.hardCount Alpha := by
  have hbalance :=
    hwrite.hardCount_balance (Alpha := Alpha)
  have hAt := hread.hardCountAt (Alpha := Alpha)
  rw [hAt] at hbalance
  simp only [Option.getD_some] at hbalance
  omega

private theorem hardCountSum_set_balance
    {Alpha : Finset Lifetime} :
    ∀ {bindings : List (TypedBinder × Value)}
      {i : Nat} {b : TypedBinder} {old new : Value},
      bindings[i]? = some (b, old) →
      ((bindings.set i (b, new)).map
          fun p => p.2.hardCount Alpha).sum +
          old.hardCount Alpha =
        (bindings.map fun p => p.2.hardCount Alpha).sum +
          new.hardCount Alpha := by
  intro bindings
  induction bindings with
  | nil =>
      intro i
      simp
  | cons p ps ih =>
      intro i b old new hget
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst p
          simp
          omega
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ, List.map_cons,
            List.sum_cons]
          have hbalance := ih (new := new) hget
          omega

theorem Env.hardCount_write_balance
    {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω') :
    Ω'.hardCount Alpha + old.hardCount Alpha =
      Ω.hardCount Alpha + new.hardCount Alpha := by
  cases hread with
  | base hlook hread =>
      cases hwrite with
      | @base root root' hlook' hwrite hΩ =>
          have hroot := Option.some.inj
            (hlook.symm.trans hlook')
          subst hroot
          subst Ω'
          obtain ⟨b, hget, hvalue⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hvalue
          cases Ω with
          | mk bindings =>
              unfold Env.update Env.hardCount
              simp only [hget]
              have henv :=
                hardCountSum_set_balance
                  (Alpha := Alpha) (new := root') hget
              have hvalue :=
                hwrite.hardCount_balance (Alpha := Alpha)
              have hAt :=
                hread.hardCountAt (Alpha := Alpha)
              rw [hAt] at hvalue
              simp only [Option.getD_some] at hvalue
              have henv' :
                  (List.map (fun p =>
                    p.2.hardCount Alpha)
                    (bindings.set π.pos (b.1, root'))).sum +
                      b.2.hardCount Alpha =
                    (List.map (fun p =>
                      p.2.hardCount Alpha) bindings).sum +
                      root'.hardCount Alpha := by
                simpa using henv
              omega

theorem Env.hardCount_write_lt
    {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hlt : new.hardCount Alpha <
      old.hardCount Alpha) :
    Ω'.hardCount Alpha < Ω.hardCount Alpha := by
  have hbalance :=
    Env.hardCount_write_balance
      (Alpha := Alpha) hread hwrite
  omega

end BorrowCheck.LLBCA

end
