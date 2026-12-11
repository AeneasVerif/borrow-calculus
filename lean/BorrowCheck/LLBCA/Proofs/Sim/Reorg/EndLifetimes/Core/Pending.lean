module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Work
public import BorrowCheck.LLBCA.Proofs.Anchors

@[expose] public section

namespace BorrowCheck.LLBCA

open Classical

noncomputable def Value.depth (v : Value) : Nat := sizeOf v

mutual
noncomputable def Value.pendingCount
    (Γ : BC.LftCtx) : Value → Nat
  | .lit _ _ => 0
  | .fnPtr .. => 0
  | .resLoan _ _ α₀ α _ v _ β₀ β _ _ =>
      (if ¬ BC.LftLive Γ α₀ then 1 else 0) +
      (if ¬ BC.LftValid Γ α then 1 else 0) +
      (if ¬ BC.LftLive Γ β₀ then 1 else 0) +
      (if ¬ BC.LftValid Γ β then 1 else 0) + v.pendingCount Γ
  | .resBorrow _ _ α₀ α _ _ β₀ β _ _ =>
      (if ¬ BC.LftLive Γ α₀ then 1 else 0) +
      (if ¬ BC.LftLive Γ α then 1 else 0) +
      (if ¬ BC.LftLive Γ β₀ then 1 else 0) +
      (if ¬ BC.LftValid Γ β then 1 else 0)
  | .activatedResLoan α _ _ β _ v | .activatedResBorrow α _ β _ v =>
      (if ¬ BC.LftValid Γ α then 1 else 0) +
      (if ¬ BC.LftValid Γ β then 1 else 0) + v.pendingCount Γ
  | .cyclicResLoan _ _ _ β₀ β _ _ v =>
      (if ¬ BC.LftLive Γ β₀ then 1 else 0) +
      (if ¬ BC.LftLive Γ β then 1 else 0) + v.pendingCount Γ
  | .cyclicResBorrow _ _ β₀ β _ _ _ _ =>
      (if ¬ BC.LftLive Γ β₀ then 1 else 0) +
      (if ¬ BC.LftValid Γ β then 1 else 0)
  | .var _ v => v.pendingCount Γ
  | .tuple vs => Values.pendingCount Γ vs
  | .mutLoan _ _ α₀ α _ _ =>
      (if (¬ BC.LftLive Γ α₀) then 1 else 0) +
      (if (¬ BC.LftLive Γ α) then 1 else 0)
  | .mutBorrow _ α₀ α _ _ v =>
      (if (¬ BC.LftLive Γ α₀) then 1 else 0) +
      (if (¬ BC.LftValid Γ α) then 1 else 0) +
      v.pendingCount Γ
  | .pinnedMutBorrow _ α₀ β _ _ _ v =>
      (if (¬ BC.LftLive Γ α₀) then 1 else 0) +
      (if (¬ BC.LftValid Γ β) then 1 else 0) +
      v.pendingCount Γ
  | .deadMutBorrow α _ _ _ _ none =>
      if (¬ BC.LftValid Γ α) then 1 else 0
  | .deadMutBorrow α _ _ _ _ (some v) =>
      (if (¬ BC.LftValid Γ α) then 1 else 0) +
      v.pendingCount Γ
  -- A cyclic mutable loan has no initial lifetime (its borrow has ended) and
  -- stores no value, so only its optional current lifetime can be pending.
  | .cyclicMutLoan _ _ _ α _ _ =>
      if (¬ BC.LftValid Γ α) then 1 else 0
  -- A cyclic mutable borrow is a dead mutable borrow that still holds its
  -- value, so it is charged exactly like `deadMutBorrow _ _ _ (some v)`.
  | .cyclicMutBorrow _ _ β _ _ _ _ v =>
      (if (¬ BC.LftValid Γ β) then 1 else 0) +
      v.pendingCount Γ
  | .virtualMutLoan α₀ α v _ _ =>
      (if (¬ BC.LftLive Γ α₀) then 1 else 0) +
      (if (¬ BC.LftLive Γ α) then 1 else 0) +
      v.pendingCount Γ
  | .fakeMutLoan α v =>
      (if (¬ BC.LftValid Γ α) then 1 else 0) +
      v.pendingCount Γ
  | .shrLoan _ _ α v =>
      (if (¬ BC.LftValid Γ α) then 1 else 0) +
      v.pendingCount Γ
  | .shrBorrow _ α₀ _ α _ =>
      (if (¬ BC.LftLive Γ α₀) then 1 else 0) +
      (if (¬ BC.LftValid Γ α) then 1 else 0)
  | .deadShrBorrow α _ _ none =>
      if (¬ BC.LftValid Γ α) then 1 else 0
  | .deadShrBorrow α _ _ (some v) =>
      (if (¬ BC.LftValid Γ α) then 1 else 0) +
      v.pendingCount Γ
  | .box v => v.pendingCount Γ
  -- The lifetime parameters of an ADT designate no loan or borrow, so only the
  -- fields can hold a pending obligation (mirrors `Value.noLifetimeFor`).
  | .adt _ _ _ _ _ vs _ _ _ => Values.pendingCount Γ vs
  | .variants _ _ _ vs _ => Values.pendingCount Γ vs
  | .bot none _ => 0
  | .bot (some v) _ => v.pendingCount Γ
  | .ifThenElse _ _ v _ _ => v.pendingCount Γ

noncomputable def Values.pendingCount
    (Γ : BC.LftCtx) : List Value → Nat
  | [] => 0
  | v :: vs =>
      v.pendingCount Γ + Values.pendingCount Γ vs
end

noncomputable def Env.pendingCount
    (Γ : BC.LftCtx) (Ω : Env) : Nat :=
  (Ω.bindings.map fun p => p.2.pendingCount Γ).sum

private theorem Values.pendingCount_eq_zero_iff
    {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      vs[i].pendingCount Γ = 0 ↔ vs[i].noLifetimeFor Γ) :
    Values.pendingCount Γ vs = 0 ↔
      Values.noLifetimeFor Γ vs := by
  induction vs with
  | nil =>
      simp [Values.pendingCount, Values.noLifetimeFor]
  | cons head tail ih =>
      simp only [Values.pendingCount, Nat.add_eq_zero_iff]
      simp only [Values.noLifetimeFor]
      have hhead := h 0 (by simp)
      have htail : ∀ i (hi : i < tail.length),
          tail[i].pendingCount Γ = 0 ↔
            tail[i].noLifetimeFor Γ := by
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
    {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      vs[i].noLifetimeFor Γ →
        vs[i].NoHardPendingIn Γ)
    (hnone : Values.noLifetimeFor Γ vs) :
    Values.NoHardPendingIn Γ vs := by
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
    {Γ : BC.LftCtx} :
    ∀ {v : Value},
      v.pendingCount Γ = 0 ↔ v.noLifetimeFor Γ := by
  intro v
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | resLoan res ℓ α₀ α p w vis β₀ β f ts
    | activatedResLoan α p c β f w
    | activatedResBorrow α p β f w
    | cyclicResLoan vis ℓ Α_c β₀ β f ts w =>
        have hi := ih w.depth (by simp [Value.depth] at hdepth ⊢; omega) (v := w) rfl
        simp [Value.pendingCount, hi, Value.noLifetimeFor, and_assoc]
    | resBorrow | cyclicResBorrow =>
        simp [Value.pendingCount, Value.noLifetimeFor, and_assoc]
    | lit | fnPtr =>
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
    | variants T n? τs vs V =>
        simp only [Value.pendingCount, Value.noLifetimeFor]
        apply Values.pendingCount_eq_zero_iff
        intro i hi
        apply ih vs[i].depth
        · have hlt := Values.getElem_sizeOf_lt vs i hi
          simp only [Value.depth, Value.variants.sizeOf_spec] at hdepth ⊢
          omega
        · rfl
    | mutLoan vis ℓ α₀ α τ_f τs =>
        by_cases! hα₀ : (¬ BC.LftLive Γ α₀)
        · simp [Value.pendingCount, Value.noLifetimeFor, hα₀]
        · by_cases! hα : (¬ BC.LftLive Γ α)
          · simp [Value.pendingCount, Value.noLifetimeFor,
              hα₀, hα]
          · simp [Value.pendingCount, Value.noLifetimeFor,
              hα₀, hα]
    | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
        have hi := ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) rfl
        by_cases! hα₀ : (¬ BC.LftLive Γ α₀)
        · simp [Value.pendingCount, Value.noLifetimeFor, hα₀]
        · by_cases! hα : (¬ BC.LftValid Γ α)
          · simp [Value.pendingCount, Value.noLifetimeFor,
              hα₀, hα]
          · simp [Value.pendingCount, Value.noLifetimeFor,
              hα₀, hα, hi]
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner =>
        cases inner with
        | none =>
            by_cases! hα : (¬ BC.LftValid Γ α)
            · simp [Value.pendingCount, Value.noLifetimeFor, hα]
            · simp [Value.pendingCount, Value.noLifetimeFor, hα]
        | some w =>
            have hi := ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) rfl
            by_cases! hα : (¬ BC.LftValid Γ α)
            · simp [Value.pendingCount, Value.noLifetimeFor, hα]
            · simp [Value.pendingCount, Value.noLifetimeFor, hα, hi]
    | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
        by_cases! hα : (¬ BC.LftValid Γ α)
        · simp [Value.pendingCount, Value.noLifetimeFor, hα]
        · simp [Value.pendingCount, Value.noLifetimeFor, hα]
    | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
        have hi := ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) rfl
        by_cases! hβ : (¬ BC.LftValid Γ β)
        · simp [Value.pendingCount, Value.noLifetimeFor, hβ]
        · simp [Value.pendingCount, Value.noLifetimeFor, hβ, hi]
    | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c w =>
        have hi := ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) rfl
        by_cases! hα₀ : (¬ BC.LftLive Γ α₀)
        · simp [Value.pendingCount, Value.noLifetimeFor, hα₀]
        · by_cases! hβ : (¬ BC.LftValid Γ β_c)
          · simp [Value.pendingCount, Value.noLifetimeFor,
              hα₀, hβ]
          · simp [Value.pendingCount, Value.noLifetimeFor,
              hα₀, hβ, hi]
    | virtualMutLoan α₀ α w τ_f τs =>
        have hi := ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) rfl
        by_cases! hα₀ : (¬ BC.LftLive Γ α₀)
        · simp [Value.pendingCount, Value.noLifetimeFor,
            hα₀]
        · by_cases! hα : (¬ BC.LftLive Γ α)
          · simp [Value.pendingCount, Value.noLifetimeFor,
              hα₀, hα]
          · simp [Value.pendingCount, Value.noLifetimeFor,
              hα₀, hα, hi]
    | fakeMutLoan α w =>
        have hi := ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) rfl
        by_cases! hα : (¬ BC.LftValid Γ α)
        · simp [Value.pendingCount, Value.noLifetimeFor, hα]
        · simp [Value.pendingCount, Value.noLifetimeFor,
            hα, hi]
    | shrLoan vis ℓ α w =>
        have hi := ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) rfl
        by_cases! hα : (¬ BC.LftValid Γ α)
        · simp [Value.pendingCount, Value.noLifetimeFor, hα]
        · simp [Value.pendingCount, Value.noLifetimeFor,
            hα, hi]
    | shrBorrow ℓ α₀ τ₀ α τ =>
        by_cases! hα₀ : (¬ BC.LftLive Γ α₀)
        · simp [Value.pendingCount, Value.noLifetimeFor, hα₀]
        · by_cases! hα : (¬ BC.LftValid Γ α)
          · simp [Value.pendingCount, Value.noLifetimeFor,
              hα₀, hα]
          · simp [Value.pendingCount, Value.noLifetimeFor,
              hα₀, hα]
    | deadShrBorrow α τ₀ τ inner =>
        cases inner with
        | none =>
            by_cases! hα : (¬ BC.LftValid Γ α)
            · simp [Value.pendingCount, Value.noLifetimeFor, hα]
            · simp [Value.pendingCount, Value.noLifetimeFor, hα]
        | some w =>
            have hi := ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) rfl
            by_cases! hα : (¬ BC.LftValid Γ α)
            · simp [Value.pendingCount, Value.noLifetimeFor, hα]
            · simp [Value.pendingCount, Value.noLifetimeFor, hα, hi]
    | box w =>
        simp only [Value.pendingCount, Value.noLifetimeFor]
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) rfl
    | ifThenElse s b w τ_i_0 τ =>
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

/-- The pending count of an environment vanishes exactly when every binding has no
    lifetime left to end in `Γ`. -/
theorem Env.pendingCount_eq_zero_bindings
    {Γ : BC.LftCtx} {Ω : Env} :
    Ω.pendingCount Γ = 0 ↔ ∀ p ∈ Ω.bindings, p.2.noLifetimeFor Γ := by
  unfold Env.pendingCount
  induction Ω.bindings with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff, List.mem_cons,
        forall_eq_or_imp]
      rw [Value.pendingCount_eq_zero, ih]

/-- `no_lifetime_for(Γ, Ω)` checks the bindings in `Γ ∪ {hidden(Ω), ∅}`. -/
@[simp] theorem Env.pendingCount_eq_zero
    {Γ : BC.LftCtx} {Ω : Env} :
    Ω.pendingCount (Γ.extend Ω.hidden []) = 0 ↔ Ω.noLifetimeFor Γ :=
  Env.pendingCount_eq_zero_bindings.trans
    (forall₂_congr fun _ _ => Iff.symm Value.noLifetimeFor.hctx_iff)

private theorem Value.noLifetimeFor_noHardPending
    {Γ : BC.LftCtx} :
    ∀ {v : Value}, v.noLifetimeFor Γ →
      v.NoHardPendingIn Γ := by
  intro v hnone
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | resLoan res ℓ α₀ α p w vis β₀ β f ts =>
        simp only [Value.noLifetimeFor] at hnone
        exact ⟨hnone.1, hnone.2.2.1, hnone.2.2.1,
          ih w.depth (by simp [Value.depth] at hdepth ⊢; omega) hnone.2.2.2.2 rfl⟩
    | resBorrow =>
        simp only [Value.noLifetimeFor] at hnone
        exact ⟨hnone.1, hnone.2.1, hnone.2.2.1⟩
    | fnPtr => simp [Value.NoHardPendingIn]
    | activatedResLoan α p c β f w | activatedResBorrow α p β f w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.NoHardPendingIn Γ
        exact ih w.depth (by simp [Value.depth] at hdepth ⊢; omega) hnone.2.2 rfl
    | cyclicResLoan vis ℓ Α_c β₀ β f ts w =>
        simp only [Value.noLifetimeFor] at hnone
        exact ⟨hnone.1, hnone.2.1,
          ih w.depth (by simp [Value.depth] at hdepth ⊢; omega) hnone.2.2 rfl⟩
    | cyclicResBorrow =>
        simp only [Value.noLifetimeFor] at hnone
        exact hnone.1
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
    | variants T n? τs vs V =>
        simp only [Value.noLifetimeFor] at hnone
        apply Values.noLifetimeFor_noHardPending_of
          (hnone := hnone)
        intro i hi hcomponent
        apply ih vs[i].depth
        · have hlt := Values.getElem_sizeOf_lt vs i hi
          simp only [Value.depth, Value.variants.sizeOf_spec] at hdepth ⊢
          omega
        · exact hcomponent
        · rfl
    | mutLoan =>
        simp only [Value.noLifetimeFor] at hnone
        exact hnone
    | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
        simp only [Value.noLifetimeFor] at hnone
        exact ⟨hnone.1, ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone.2.2 rfl⟩
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner =>
        cases inner with
        | none => trivial
        | some w =>
            simp only [Value.noLifetimeFor] at hnone
            change w.NoHardPendingIn Γ
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hnone.2 rfl
    | cyclicMutLoan =>
        simp only [Value.noLifetimeFor] at hnone
        exact hnone
    | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.NoHardPendingIn Γ
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone.2 rfl
    | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c w =>
        simp only [Value.noLifetimeFor] at hnone
        exact ⟨hnone.1, ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone.2.2 rfl⟩
    | virtualMutLoan α₀ α w τ_f τs =>
        simp only [Value.noLifetimeFor] at hnone
        exact ⟨hnone.1, hnone.2.1, ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone.2.2 rfl⟩
    | fakeMutLoan α w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.NoHardPendingIn Γ
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone.2 rfl
    | shrLoan vis ℓ α w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.NoHardPendingIn Γ
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone.2 rfl
    | shrBorrow =>
        simp only [Value.noLifetimeFor] at hnone
        exact hnone.1
    | deadShrBorrow α τ₀ τ inner =>
        cases inner with
        | none => trivial
        | some w =>
            simp only [Value.noLifetimeFor] at hnone
            change w.NoHardPendingIn Γ
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hnone.2 rfl
    | box w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.NoHardPendingIn Γ
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone rfl
    | ifThenElse s b w τ_i_0 τ =>
        simp only [Value.noLifetimeFor] at hnone
        change w.NoHardPendingIn Γ
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone rfl
    | bot inner τ =>
        cases inner with
        | none => trivial
        | some w =>
            simp only [Value.noLifetimeFor] at hnone
            change w.NoHardPendingIn Γ
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hnone rfl

inductive Value.PendingHead
    (Γ : BC.LftCtx) (target : Value) : Prop where
  | resLoan :
      target = .resLoan res ℓ α₀ α p v vis β₀ β f ts →
      ¬ (BC.LftLive Γ α₀ ∧ BC.LftValid Γ α ∧ BC.LftLive Γ β₀ ∧ BC.LftValid Γ β) →
      PendingHead Γ target
  | resBorrow :
      target = .resBorrow res ℓ α₀ α p ts β₀ β f₀ f →
      ¬ (BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧ BC.LftLive Γ β₀ ∧ BC.LftValid Γ β) →
      PendingHead Γ target
  | activatedResLoan :
      target = .activatedResLoan α p c β f v →
      ¬ (BC.LftValid Γ α ∧ BC.LftValid Γ β) → PendingHead Γ target
  | activatedResBorrow :
      target = .activatedResBorrow α p β f v →
      ¬ (BC.LftValid Γ α ∧ BC.LftValid Γ β) → PendingHead Γ target
  | cyclicResLoan :
      target = .cyclicResLoan vis ℓ Α_c β₀ β f ts v →
      ¬ (BC.LftLive Γ β₀ ∧ BC.LftLive Γ β) → PendingHead Γ target
  | cyclicResBorrow :
      target = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts →
      ¬ (BC.LftLive Γ β₀ ∧ BC.LftValid Γ β) → PendingHead Γ target
  | mutLoanFixed : ∀ {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
      target = .mutLoan vis ℓ α₀ α τ_f τs →
      (¬ BC.LftLive Γ α₀) → PendingHead Γ target
  | mutLoanCurrent : ∀ {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
      target = .mutLoan vis ℓ α₀ α τ_f τs →
      (¬ BC.LftLive Γ α) → PendingHead Γ target
  | mutBorrowFixed :
      target = .mutBorrow ℓ α₀ α τ_p_0 τ_p v →
      (¬ BC.LftLive Γ α₀) → PendingHead Γ target
  | mutBorrowCurrent :
      target = .mutBorrow ℓ α₀ α τ_p_0 τ_p v →
      (¬ BC.LftValid Γ α) → PendingHead Γ target
  | pinnedMutBorrowFixed :
      target = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v →
      (¬ BC.LftLive Γ α₀) → PendingHead Γ target
  | pinnedMutBorrowCurrent :
      target = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v →
      (¬ BC.LftValid Γ β_c) → PendingHead Γ target
  | deadMutBorrow : ∀ {v? : Option Value},
      target = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? →
      (¬ BC.LftValid Γ α) → PendingHead Γ target
  /-- A cyclic mutable loan has a single, optional lifetime. -/
  | cyclicMutLoan :
      target = .cyclicMutLoan vis ℓ Α_c α τ_f τs →
      (¬ BC.LftValid Γ α) → PendingHead Γ target
  /-- A cyclic mutable borrow is a dead borrow that still holds its value; its
      own lifetime can be pending, exactly as a dead mutable borrow's. -/
  | cyclicMutBorrow :
      target = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v →
      (¬ BC.LftValid Γ β) → PendingHead Γ target
  | virtualMutLoanFixed :
      target = .virtualMutLoan α₀ α v τ_f τs →
      (¬ BC.LftLive Γ α₀) → PendingHead Γ target
  | virtualMutLoanCurrent :
      target = .virtualMutLoan α₀ α v τ_f τs →
      (¬ BC.LftLive Γ α) → PendingHead Γ target
  | fakeMutLoan :
      target = .fakeMutLoan α v →
      (¬ BC.LftValid Γ α) → PendingHead Γ target
  | shrLoan :
      target = .shrLoan vis ℓ α v →
      (¬ BC.LftValid Γ α) → PendingHead Γ target
  | shrBorrowFixed :
      target = .shrBorrow ℓ α₀ τ₀ α τ →
      (¬ BC.LftLive Γ α₀) → PendingHead Γ target
  | shrBorrowCurrent :
      target = .shrBorrow ℓ α₀ τ₀ α τ →
      (¬ BC.LftValid Γ α) → PendingHead Γ target
  | deadShrBorrow : ∀ {v? : Option Value},
      target = .deadShrBorrow α τ₀ τ v? →
      (¬ BC.LftValid Γ α) → PendingHead Γ target

def Value.PendingHead.InnerFree
    (Γ : BC.LftCtx) : Value → Prop
  | .mutBorrow _ _ _ _ _ v => v.pendingCount Γ = 0
  | .pinnedMutBorrow _ _ _ _ _ _ v => v.pendingCount Γ = 0
  | .virtualMutLoan _ _ v _ _ => v.pendingCount Γ = 0
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .cyclicResLoan _ _ _ _ _ _ _ v =>
      v.pendingCount Γ = 0
  | _ => True

private theorem Value.pendingCount_pos_ready_read
    {Γ : BC.LftCtx} :
    ∀ {v : Value}, 0 < v.pendingCount Γ →
      ∃ Q r, Read v Q r ∧ r.PendingHead Γ ∧
        Value.PendingHead.InnerFree Γ r := by
  intro v hpos
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | resLoan res ℓ α₀ α p w vis β₀ β f ts =>
        by_cases hw : 0 < w.pendingCount Γ
        · obtain ⟨Q, r, hr, hp, hf⟩ := ih w.depth
            (by simp [Value.depth] at hdepth ⊢; omega) hw rfl
          exact ⟨.loan :: Q, r, .resLoan rfl rfl hr, hp, hf⟩
        · have hz := Nat.eq_zero_of_not_pos hw
          refine ⟨[], _, .base rfl rfl, .resLoan rfl ?_, hz⟩
          rintro ⟨ha, ha', hb, hb'⟩
          simp [Value.pendingCount, ha, ha', hb, hb', hz] at hpos
    | fnPtr => simp [Value.pendingCount] at hpos
    | resBorrow =>
        refine ⟨[], _, .base rfl rfl, .resBorrow rfl ?_, trivial⟩
        rintro ⟨ha, ha', hb, hb'⟩
        simp [Value.pendingCount, ha, ha', hb, hb'] at hpos
    | activatedResLoan α p c β f w =>
        by_cases hw : 0 < w.pendingCount Γ
        · obtain ⟨Q, r, hr, hp, hf⟩ := ih w.depth
            (by simp [Value.depth] at hdepth ⊢; omega) hw rfl
          exact ⟨.loan :: Q, r, .activatedResLoan rfl rfl hr, hp, hf⟩
        · have hz := Nat.eq_zero_of_not_pos hw
          refine ⟨[], _, .base rfl rfl, .activatedResLoan rfl ?_, trivial⟩
          rintro ⟨ha, hb⟩
          simp [Value.pendingCount, ha, hb, hz] at hpos
    | activatedResBorrow α p β f w =>
        by_cases hw : 0 < w.pendingCount Γ
        · obtain ⟨Q, r, hr, hp, hf⟩ := ih w.depth
            (by simp [Value.depth] at hdepth ⊢; omega) hw rfl
          exact ⟨.loan :: Q, r, .activatedResBorrow rfl rfl hr, hp, hf⟩
        · have hz := Nat.eq_zero_of_not_pos hw
          refine ⟨[], _, .base rfl rfl, .activatedResBorrow rfl ?_, trivial⟩
          rintro ⟨ha, hb⟩
          simp [Value.pendingCount, ha, hb, hz] at hpos
    | cyclicResLoan vis ℓ Α_c β₀ β f ts w =>
        by_cases hw : 0 < w.pendingCount Γ
        · obtain ⟨Q, r, hr, hp, hf⟩ := ih w.depth
            (by simp [Value.depth] at hdepth ⊢; omega) hw rfl
          exact ⟨.loan :: Q, r, .cyclicResLoan rfl rfl hr, hp, hf⟩
        · have hz := Nat.eq_zero_of_not_pos hw
          refine ⟨[], _, .base rfl rfl, .cyclicResLoan rfl ?_, hz⟩
          rintro ⟨hb, hb'⟩
          simp [Value.pendingCount, hb, hb', hz] at hpos
    | cyclicResBorrow =>
        refine ⟨[], _, .base rfl rfl, .cyclicResBorrow rfl ?_, trivial⟩
        rintro ⟨hb, hb'⟩
        simp [Value.pendingCount, hb, hb'] at hpos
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
            0 < Values.pendingCount Γ xs →
            ∃ i, ∃ hi : i < xs.length,
              0 < xs[i].pendingCount Γ := by
          intro xs hxs
          induction xs with
          | nil => simp [Values.pendingCount] at hxs
          | cons head tail ihList =>
              simp only [Values.pendingCount] at hxs
              by_cases hhead : 0 < head.pendingCount Γ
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
            0 < Values.pendingCount Γ xs →
            ∃ i, ∃ hi : i < xs.length,
              0 < xs[i].pendingCount Γ := by
          intro xs hxs
          induction xs with
          | nil => simp [Values.pendingCount] at hxs
          | cons head tail ihList =>
              simp only [Values.pendingCount] at hxs
              by_cases hhead : 0 < head.pendingCount Γ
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
    | variants T n? τs vs V =>
        have exists_pos : ∀ xs : List Value,
            0 < Values.pendingCount Γ xs →
            ∃ i, ∃ hi : i < xs.length,
              0 < xs[i].pendingCount Γ := by
          intro xs hxs
          induction xs with
          | nil => simp [Values.pendingCount] at hxs
          | cons head tail ihList =>
              simp only [Values.pendingCount] at hxs
              by_cases hhead : 0 < head.pendingCount Γ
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
            simp only [Value.depth, Value.variants.sizeOf_spec] at hdepth ⊢
            omega) hcomponent rfl
        exact ⟨.field i :: Q, r,
          .fieldVariants rfl (List.getElem?_eq_getElem hi) rfl hr,
          hp, hf⟩
    | mutLoan vis ℓ α₀ α τ_f τs =>
        by_cases! hα₀ : (¬ BC.LftLive Γ α₀)
        · exact ⟨[], _, .base rfl rfl,
            .mutLoanFixed rfl hα₀, trivial⟩
        · by_cases! hα : (¬ BC.LftLive Γ α)
          · exact ⟨[], _, .base rfl rfl,
              .mutLoanCurrent rfl hα, trivial⟩
          · simp [Value.pendingCount, hα₀, hα] at hpos
    | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
        by_cases hw : 0 < w.pendingCount Γ
        · obtain ⟨Q, r, hr, hp, hf⟩ :=
            ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hw rfl
          exact ⟨.deref :: Q, r,
            .derefMutBorrow rfl rfl hr, hp, hf⟩
        · have hw0 : w.pendingCount Γ = 0 :=
            Nat.eq_zero_of_not_pos hw
          by_cases! hα₀ : (¬ BC.LftLive Γ α₀)
          · exact ⟨[], _, .base rfl rfl,
              .mutBorrowFixed rfl hα₀, hw0⟩
          · by_cases! hα : (¬ BC.LftValid Γ α)
            · exact ⟨[], _, .base rfl rfl,
                .mutBorrowCurrent rfl hα, hw0⟩
            · simp [Value.pendingCount, hα₀, hα, hw0] at hpos
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner =>
        cases inner with
        | none =>
            by_cases! hα : (¬ BC.LftValid Γ α)
            · exact ⟨[], _, .base rfl rfl,
                .deadMutBorrow rfl hα, trivial⟩
            · simp [Value.pendingCount, hα] at hpos
        | some w =>
            by_cases hw : 0 < w.pendingCount Γ
            · obtain ⟨Q, r, hr, hp, hf⟩ :=
                ih w.depth (by
                  simp [Value.depth] at hdepth ⊢
                  omega) hw rfl
              exact ⟨.bot :: Q, r,
                .deadMutBorrow rfl rfl hr, hp, hf⟩
            · have hw0 : w.pendingCount Γ = 0 :=
                Nat.eq_zero_of_not_pos hw
              by_cases! hα : (¬ BC.LftValid Γ α)
              · exact ⟨[], _, .base rfl rfl,
                  .deadMutBorrow rfl hα, trivial⟩
              · simp [Value.pendingCount, hα, hw0] at hpos
    | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
        by_cases! hα : (¬ BC.LftValid Γ α)
        · exact ⟨[], _, .base rfl rfl,
            .cyclicMutLoan rfl hα, trivial⟩
        · simp [Value.pendingCount, hα] at hpos
    | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
        by_cases hw : 0 < w.pendingCount Γ
        · obtain ⟨Q, r, hr, hp, hf⟩ :=
            ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hw rfl
          exact ⟨.cycle :: Q, r,
            .cyclicMutBorrow rfl rfl hr, hp, hf⟩
        · have hw0 : w.pendingCount Γ = 0 :=
            Nat.eq_zero_of_not_pos hw
          by_cases! hβ : (¬ BC.LftValid Γ β)
          · exact ⟨[], _, .base rfl rfl,
              .cyclicMutBorrow rfl hβ, trivial⟩
          · simp [Value.pendingCount, hβ, hw0] at hpos
    | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c w =>
        by_cases hw : 0 < w.pendingCount Γ
        · obtain ⟨Q, r, hr, hp, hf⟩ :=
            ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hw rfl
          exact ⟨.deref :: Q, r,
            .pinnedMutBorrow rfl rfl hr, hp, hf⟩
        · have hw0 : w.pendingCount Γ = 0 :=
            Nat.eq_zero_of_not_pos hw
          by_cases! hα₀ : (¬ BC.LftLive Γ α₀)
          · exact ⟨[], _, .base rfl rfl,
              .pinnedMutBorrowFixed rfl hα₀, hw0⟩
          · by_cases! hβ : (¬ BC.LftValid Γ β_c)
            · exact ⟨[], _, .base rfl rfl,
                .pinnedMutBorrowCurrent rfl hβ, hw0⟩
            · simp [Value.pendingCount, hα₀, hβ, hw0] at hpos
    | virtualMutLoan α₀ α w τ_f τs =>
        by_cases hw : 0 < w.pendingCount Γ
        · obtain ⟨Q, r, hr, hp, hf⟩ :=
            ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hw rfl
          exact ⟨.loan :: Q, r,
            .virtualMutLoan rfl rfl hr, hp, hf⟩
        · have hw0 : w.pendingCount Γ = 0 :=
            Nat.eq_zero_of_not_pos hw
          by_cases! hα₀ : (¬ BC.LftLive Γ α₀)
          · exact ⟨[], _, .base rfl rfl,
              .virtualMutLoanFixed rfl hα₀, hw0⟩
          · by_cases! hα : (¬ BC.LftLive Γ α)
            · exact ⟨[], _, .base rfl rfl,
                .virtualMutLoanCurrent rfl hα, hw0⟩
            · simp [Value.pendingCount, hα₀, hα, hw0] at hpos
    | fakeMutLoan α w =>
        by_cases hw : 0 < w.pendingCount Γ
        · obtain ⟨Q, r, hr, hp, hf⟩ :=
            ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hw rfl
          exact ⟨.loan :: Q, r,
            .fakeMutLoan rfl rfl hr, hp, hf⟩
        · have hw0 : w.pendingCount Γ = 0 :=
            Nat.eq_zero_of_not_pos hw
          by_cases! hα : (¬ BC.LftValid Γ α)
          · exact ⟨[], _, .base rfl rfl,
              .fakeMutLoan rfl hα, trivial⟩
          · simp [Value.pendingCount, hα, hw0] at hpos
    | shrLoan vis ℓ α w =>
        by_cases hw : 0 < w.pendingCount Γ
        · obtain ⟨Q, r, hr, hp, hf⟩ :=
            ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hw rfl
          exact ⟨.loan :: Q, r,
            .shrLoan rfl rfl hr, hp, hf⟩
        · have hw0 : w.pendingCount Γ = 0 :=
            Nat.eq_zero_of_not_pos hw
          by_cases! hα : (¬ BC.LftValid Γ α)
          · exact ⟨[], _, .base rfl rfl,
              .shrLoan rfl hα, trivial⟩
          · simp [Value.pendingCount, hα, hw0] at hpos
    | shrBorrow ℓ α₀ τ₀ α τ =>
        by_cases! hα₀ : (¬ BC.LftLive Γ α₀)
        · exact ⟨[], _, .base rfl rfl,
            .shrBorrowFixed rfl hα₀, trivial⟩
        · by_cases! hα : (¬ BC.LftValid Γ α)
          · exact ⟨[], _, .base rfl rfl,
              .shrBorrowCurrent rfl hα, trivial⟩
          · simp [Value.pendingCount, hα₀, hα] at hpos
    | deadShrBorrow α τ₀ τ inner =>
        cases inner with
        | none =>
            by_cases! hα : (¬ BC.LftValid Γ α)
            · exact ⟨[], _, .base rfl rfl,
                .deadShrBorrow rfl hα, trivial⟩
            · simp [Value.pendingCount, hα] at hpos
        | some w =>
            by_cases hw : 0 < w.pendingCount Γ
            · obtain ⟨Q, r, hr, hp, hf⟩ :=
                ih w.depth (by
                  simp [Value.depth] at hdepth ⊢
                  omega) hw rfl
              exact ⟨.bot :: Q, r,
                .deadShrBorrow rfl rfl hr, hp, hf⟩
            · have hw0 : w.pendingCount Γ = 0 :=
                Nat.eq_zero_of_not_pos hw
              by_cases! hα : (¬ BC.LftValid Γ α)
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
    | ifThenElse s b w τ_i_0 τ =>
        simp only [Value.pendingCount] at hpos
        obtain ⟨Q, r, hr, hp, hf⟩ :=
          ih w.depth (by
            simp [Value.depth] at hdepth ⊢
            omega) hpos rfl
        exact ⟨.ifThenElse :: Q, r, .ifThenElse rfl rfl hr, hp, hf⟩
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
    {Γ : BC.LftCtx} {Ω : Env}
    (hpos : 0 < Ω.pendingCount Γ) :
    ∃ π r, EnvRead Ω π r ∧ r.PendingHead Γ ∧
      Value.PendingHead.InnerFree Γ r := by
  cases Ω with
  | mk elems =>
      unfold Env.pendingCount at hpos
      induction elems with
      | nil =>
          simp at hpos
      | cons e es ih =>
          cases e with
          | frame =>
              simp only [Env.bindings_cons_frame] at hpos
              obtain ⟨π, r, hr, hs, hf⟩ := ih hpos
              refine ⟨π, r, ?_, hs, hf⟩
              cases hr with
              | base hlook hread =>
                  exact EnvRead.base (by
                    simpa [Env.lookup] using hlook) hread
          | binding b v =>
              simp only [Env.bindings_cons_binding, List.map_cons,
                List.sum_cons] at hpos
              by_cases hp : 0 < v.pendingCount Γ
              · obtain ⟨Q, r, hr, hs, hf⟩ :=
                  Value.pendingCount_pos_ready_read hp
                exact ⟨⟨0, Q⟩, r,
                  EnvRead.base (by simp [Env.lookup]) hr, hs, hf⟩
              · have hp0 : v.pendingCount Γ = 0 :=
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
    (Γ : BC.LftCtx)
    (v : Value) (P : PathElems) : Option Nat :=
  match P with
  | [] => some (v.pendingCount Γ)
  | e :: P =>
      match v, e with
      | .var _ v, .var => v.pendingCountAt Γ P
      | .box v, .deref => v.pendingCountAt Γ P
      | .mutBorrow _ _ _ _ _ v, .deref =>
          v.pendingCountAt Γ P
      | .pinnedMutBorrow _ _ _ _ _ _ v, .deref =>
          v.pendingCountAt Γ P
      | .cyclicMutBorrow _ _ _ _ _ _ _ v, .cycle =>
          v.pendingCountAt Γ P
      | .virtualMutLoan _ _ v _ _, .loan =>
          v.pendingCountAt Γ P
      | .fakeMutLoan _ v, .loan => v.pendingCountAt Γ P
      | .resLoan _ _ _ _ _ v _ _ _ _ _, .loan => v.pendingCountAt Γ P
      | .activatedResLoan _ _ _ _ _ v, .loan => v.pendingCountAt Γ P
      | .activatedResBorrow _ _ _ _ v, .loan => v.pendingCountAt Γ P
      | .cyclicResLoan _ _ _ _ _ _ _ v, .loan => v.pendingCountAt Γ P
      | .bot (some v) _, .bot => v.pendingCountAt Γ P
      | .deadMutBorrow _ _ _ _ _ (some v), .bot => v.pendingCountAt Γ P
      | .deadShrBorrow _ _ _ (some v), .bot => v.pendingCountAt Γ P
      | .shrLoan _ _ _ v, .loan => v.pendingCountAt Γ P
      | .ifThenElse _ _ v _ _, .ifThenElse => v.pendingCountAt Γ P
      | .tuple vs, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.pendingCountAt Γ P
      | .adt _ _ _ _ _ vs _ _ _, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.pendingCountAt Γ P
      | .variants _ _ _ vs _, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.pendingCountAt Γ P
      | _, _ => none

private theorem Read.pendingCountAt
    {Γ : BC.LftCtx}
    {v old : Value} {P : PathElems}
    (h : Read v P old) :
    v.pendingCountAt Γ P =
      some (old.pendingCount Γ) := by
  induction h with
  | resLoan hv hP hi ih | activatedResLoan hv hP hi ih
  | activatedResBorrow hv hP hi ih | cyclicResLoan hv hP hi ih | ifThenElse hv hP hi ih =>
      subst hv; subst hP
      exact ih
  | base hP hv =>
      subst hP
      subst hv
      simp [Value.pendingCountAt]
  | var hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | derefBox hv hP hinner ih
  | derefMutBorrow hv hP hinner ih | pinnedMutBorrow hv hP hinner ih
  | cyclicMutBorrow hv hP hinner ih
  | virtualMutLoan hv hP hinner ih
  | fakeMutLoan hv hP hinner ih
  | bot hv hP hinner ih
  | deadMutBorrow hv hP hinner ih
  | deadShrBorrow hv hP hinner ih
  | shrLoan hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | fieldTuple hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.pendingCountAt, hlookup]
      exact ih
  | fieldAdt hv hlookup hP hinner ih | fieldVariants hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.pendingCountAt, hlookup]
      exact ih

private theorem Values.pendingCount_set_balance
    {Γ : BC.LftCtx} :
    ∀ {vs : List Value} {i : Nat} {old new : Value},
      vs[i]? = some old →
      Values.pendingCount Γ (vs.set i new) +
          old.pendingCount Γ =
        Values.pendingCount Γ vs + new.pendingCount Γ := by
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
    {Γ : BC.LftCtx}
    {v new out : Value} {P : PathElems}
    (h : Write v P new out) :
    out.pendingCount Γ +
        (v.pendingCountAt Γ P).getD 0 =
      v.pendingCount Γ + new.pendingCount Γ := by
  induction h with
  | ifThenElse hv hp ho hi ih =>
      subst hv; subst hp; subst ho
      exact ih
  | resLoan hv hP ho hi ih | activatedResLoan hv hP ho hi ih
  | activatedResBorrow hv hP ho hi ih | cyclicResLoan hv hP ho hi ih =>
      subst hv; subst hP; subst ho
      simp only [Value.pendingCount, Value.pendingCountAt]
      omega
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
  | derefMutBorrow hv hP hout hinner ih | pinnedMutBorrow hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih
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
        (Γ := Γ) (new := replacement) hlookup
      omega
  | @fieldAdt _ _ _ old replacement T n? cns αs τs vs _ _ _ i projs Pi
      hv hlookup hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.pendingCount, Value.pendingCountAt, hlookup]
      have hlist := Values.pendingCount_set_balance
        (Γ := Γ) (new := replacement) hlookup
      omega
  | @fieldVariants _ _ _ old replacement T n? τs vs V i projs Pi
      hv hlookup hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.pendingCount, Value.pendingCountAt, hlookup]
      have hlist := Values.pendingCount_set_balance
        (Γ := Γ) (new := replacement) hlookup
      omega

private theorem Value.pendingCount_write_lt
    {Γ : BC.LftCtx}
    {v old new out : Value} {P : PathElems}
    (hread : Read v P old)
    (hwrite : Write v P new out)
    (hlt : new.pendingCount Γ < old.pendingCount Γ) :
    out.pendingCount Γ < v.pendingCount Γ := by
  have hbalance :=
    hwrite.pendingCount_balance (Γ := Γ)
  have hAt := hread.pendingCountAt (Γ := Γ)
  rw [hAt] at hbalance
  simp only [Option.getD_some] at hbalance
  omega

private theorem pendingCountSum_set_balance
    {Γ : BC.LftCtx} :
    ∀ {bindings : List (Binder × Value)}
      {i : Nat} {b : Binder} {old new : Value},
      bindings[i]? = some (b, old) →
      ((bindings.set i (b, new)).map
          fun p => p.2.pendingCount Γ).sum +
          old.pendingCount Γ =
        (bindings.map fun p => p.2.pendingCount Γ).sum +
          new.pendingCount Γ := by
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
    {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω') :
    Ω'.pendingCount Γ + old.pendingCount Γ =
      Ω.pendingCount Γ + new.pendingCount Γ := by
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
          have hbind : Ω.bindings[π.pos]? = some (b.1, b.2) := hget
          have henv :=
            pendingCountSum_set_balance
              (Γ := Γ) (new := root') hbind
          have hvalue :=
            hwrite.pendingCount_balance (Γ := Γ)
          have hAt :=
            hread.pendingCountAt (Γ := Γ)
          rw [hAt] at hvalue
          simp only [Option.getD_some] at hvalue
          unfold Env.pendingCount
          rw [Env.bindings_update Ω π.pos root' hbind]
          omega

theorem Env.pendingCount_write_lt
    {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hlt : new.pendingCount Γ <
      old.pendingCount Γ) :
    Ω'.pendingCount Γ < Ω.pendingCount Γ := by
  have hbalance :=
    Env.pendingCount_write_balance
      (Γ := Γ) hread hwrite
  omega


/-! ### The hard-obligation count of an environment

`Env.hardCountIn` counts exactly the obligations `Value.NoHardPendingIn` forbids.
It is the measure `Env.ReorgInvariant.runHard` terminates on: a hard step always
removes at least one hard obligation, whereas it may legitimately *increase* the
total pending count, because the value it gives back is transported to the
loan's future type and that type may shorten a borrow's current lifetime to
one that is dead in the target context.

The balance machinery below mirrors the `Env.pendingCount` machinery above
one-for-one; both counts are "local charge plus the charges of the children a
`Read`/`Write` may descend into", which is what makes the balance lemmas hold.
-/

noncomputable def Env.hardCountIn
    (Γ : BC.LftCtx) (Ω : Env) : Nat :=
  (Ω.bindings.map fun p => p.2.hardCountIn Γ).sum

private noncomputable def Value.hardCountAt
    (Γ : BC.LftCtx)
    (v : Value) (P : PathElems) : Option Nat :=
  match P with
  | [] => some (v.hardCountIn Γ)
  | e :: P =>
      match v, e with
      | .var _ v, .var => v.hardCountAt Γ P
      | .box v, .deref => v.hardCountAt Γ P
      | .mutBorrow _ _ _ _ _ v, .deref =>
          v.hardCountAt Γ P
      | .pinnedMutBorrow _ _ _ _ _ _ v, .deref =>
          v.hardCountAt Γ P
      | .cyclicMutBorrow _ _ _ _ _ _ _ v, .cycle =>
          v.hardCountAt Γ P
      | .virtualMutLoan _ _ v _ _, .loan =>
          v.hardCountAt Γ P
      | .fakeMutLoan _ v, .loan => v.hardCountAt Γ P
      | .resLoan _ _ _ _ _ v _ _ _ _ _, .loan => v.hardCountAt Γ P
      | .activatedResLoan _ _ _ _ _ v, .loan => v.hardCountAt Γ P
      | .activatedResBorrow _ _ _ _ v, .loan => v.hardCountAt Γ P
      | .cyclicResLoan _ _ _ _ _ _ _ v, .loan => v.hardCountAt Γ P
      | .bot (some v) _, .bot => v.hardCountAt Γ P
      | .deadMutBorrow _ _ _ _ _ (some v), .bot => v.hardCountAt Γ P
      | .deadShrBorrow _ _ _ (some v), .bot => v.hardCountAt Γ P
      | .shrLoan _ _ _ v, .loan => v.hardCountAt Γ P
      | .ifThenElse _ _ v _ _, .ifThenElse => v.hardCountAt Γ P
      | .tuple vs, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.hardCountAt Γ P
      | .adt _ _ _ _ _ vs _ _ _, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.hardCountAt Γ P
      | .variants _ _ _ vs _, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.hardCountAt Γ P
      | _, _ => none

private theorem Read.hardCountAt
    {Γ : BC.LftCtx}
    {v old : Value} {P : PathElems}
    (h : Read v P old) :
    v.hardCountAt Γ P =
      some (old.hardCountIn Γ) := by
  induction h with
  | resLoan hv hP hi ih | activatedResLoan hv hP hi ih
  | activatedResBorrow hv hP hi ih | cyclicResLoan hv hP hi ih | ifThenElse hv hP hi ih =>
      subst hv; subst hP
      exact ih
  | base hP hv =>
      subst hP
      subst hv
      simp [Value.hardCountAt]
  | var hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | derefBox hv hP hinner ih
  | derefMutBorrow hv hP hinner ih | pinnedMutBorrow hv hP hinner ih
  | cyclicMutBorrow hv hP hinner ih
  | virtualMutLoan hv hP hinner ih
  | fakeMutLoan hv hP hinner ih
  | bot hv hP hinner ih
  | deadMutBorrow hv hP hinner ih
  | deadShrBorrow hv hP hinner ih
  | shrLoan hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | fieldTuple hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.hardCountAt, hlookup]
      exact ih
  | fieldAdt hv hlookup hP hinner ih | fieldVariants hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.hardCountAt, hlookup]
      exact ih

private theorem Values.hardCount_set_balance
    {Γ : BC.LftCtx} :
    ∀ {vs : List Value} {i : Nat} {old new : Value},
      vs[i]? = some old →
      Values.hardCountIn Γ (vs.set i new) +
          old.hardCountIn Γ =
        Values.hardCountIn Γ vs + new.hardCountIn Γ := by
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
          simp only [List.set_cons_zero, Values.hardCountIn]
          ac_rfl
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ, Values.hardCountIn]
          have hbalance := ih (new := new) hget
          omega

private theorem Write.hardCount_balance
    {Γ : BC.LftCtx}
    {v new out : Value} {P : PathElems}
    (h : Write v P new out) :
    out.hardCountIn Γ +
        (v.hardCountAt Γ P).getD 0 =
      v.hardCountIn Γ + new.hardCountIn Γ := by
  induction h with
  | ifThenElse hv hp ho hi ih =>
      subst hv; subst hp; subst ho
      simpa [Value.hardCountAt, Value.hardCountIn, Value.endingLifetimes] using ih
  | resLoan hv hP ho hi ih | cyclicResLoan hv hP ho hi ih =>
      subst hv; subst hP; subst ho
      simp [Value.hardCountAt, Value.hardCountIn, Value.endingLifetimes,
        List.countP_cons] at ih ⊢
      omega
  | activatedResLoan hv hP ho hi ih | activatedResBorrow hv hP ho hi ih =>
      subst hv; subst hP; subst ho
      simp [Value.hardCountAt, Value.hardCountIn, Value.endingLifetimes] at ih ⊢
      omega
  | base hP hout =>
      subst hP
      subst hout
      simp [Value.hardCountAt, Nat.add_comm]
  | var hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp [Value.hardCountAt]
      omega
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih | pinnedMutBorrow hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih
  | shrLoan hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp [Value.hardCountAt]
      omega
  | @fieldTuple _ _ _ old replacement vs i projs Pi
      hv hlookup hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp [Value.hardCountAt, hlookup]
      have hlist := Values.hardCount_set_balance
        (Γ := Γ) (new := replacement) hlookup
      omega
  | @fieldAdt _ _ _ old replacement T n? cns αs τs vs _ _ _ i projs Pi
      hv hlookup hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp [Value.hardCountAt, hlookup]
      have hlist := Values.hardCount_set_balance
        (Γ := Γ) (new := replacement) hlookup
      omega
  | @fieldVariants _ _ _ old replacement T n? τs vs V i projs Pi
      hv hlookup hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp [Value.hardCountAt, hlookup]
      have hlist := Values.hardCount_set_balance
        (Γ := Γ) (new := replacement) hlookup
      omega

theorem Value.hardCount_write_lt
    {Γ : BC.LftCtx}
    {v old new out : Value} {P : PathElems}
    (hread : Read v P old)
    (hwrite : Write v P new out)
    (hlt : new.hardCountIn Γ < old.hardCountIn Γ) :
    out.hardCountIn Γ < v.hardCountIn Γ := by
  have hbalance :=
    hwrite.hardCount_balance (Γ := Γ)
  have hAt := hread.hardCountAt (Γ := Γ)
  rw [hAt] at hbalance
  simp only [Option.getD_some] at hbalance
  omega

private theorem hardCountSum_set_balance
    {Γ : BC.LftCtx} :
    ∀ {bindings : List (Binder × Value)}
      {i : Nat} {b : Binder} {old new : Value},
      bindings[i]? = some (b, old) →
      ((bindings.set i (b, new)).map
          fun p => p.2.hardCountIn Γ).sum +
          old.hardCountIn Γ =
        (bindings.map fun p => p.2.hardCountIn Γ).sum +
          new.hardCountIn Γ := by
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
    {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω') :
    Ω'.hardCountIn Γ + old.hardCountIn Γ =
      Ω.hardCountIn Γ + new.hardCountIn Γ := by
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
          have hbind : Ω.bindings[π.pos]? = some (b.1, b.2) := hget
          have henv :=
            hardCountSum_set_balance
              (Γ := Γ) (new := root') hbind
          have hvalue :=
            hwrite.hardCount_balance (Γ := Γ)
          have hAt :=
            hread.hardCountAt (Γ := Γ)
          rw [hAt] at hvalue
          simp only [Option.getD_some] at hvalue
          unfold Env.hardCountIn
          rw [Env.bindings_update Ω π.pos root' hbind]
          omega

theorem Env.hardCount_write_lt
    {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hlt : new.hardCountIn Γ <
      old.hardCountIn Γ) :
    Ω'.hardCountIn Γ < Ω.hardCountIn Γ := by
  have hbalance :=
    Env.hardCount_write_balance
      (Γ := Γ) hread hwrite
  omega

end BorrowCheck.LLBCA

end
