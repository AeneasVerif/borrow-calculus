module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportMeasures
public import BorrowCheck.LLBCA.Reorganization

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- Runtime cleanup support with multiplicity. The hard variant reserves a
    pending RL's future-head charge at its initial β₀; the soft variant keeps
    its actual optional observer. Other optional fields that simple cleanup
    can clear are omitted by hard cleanup. Embedded BC metadata is normalized
    separately. -/
def Value.endingLifetimes (hard : Bool) : Value → List Lifetime
  | .lit _ => []
  | .symbolic _ _ => []
  | .ifThenElse _ _ v _ => v.endingLifetimes hard
  | .var _ v => v.endingLifetimes hard
  | .tuple vs => Values.endingLifetimes hard vs
  | .mutLoan _ _ α₀ α _ _ => [α₀, α]
  | .mutBorrow _ α₀ α _ v =>
      α₀ :: (if hard then [] else α.toList) ++ v.endingLifetimes hard
  | .deadMutBorrow α _ _ none => if hard then [] else α.toList
  | .deadMutBorrow α _ _ (some v) =>
      (if hard then [] else α.toList) ++ v.endingLifetimes hard
  | .cyclicMutLoan _ _ α _ _ => α.toList
  | .cyclicMutBorrow _ β _ _ v =>
      (if hard then [] else β.toList) ++ v.endingLifetimes hard
  | .virtualMutLoan α₀ α v _ _ => α₀ :: α :: v.endingLifetimes hard
  | .fakeMutLoan α v =>
      (if hard then [] else α.toList) ++ v.endingLifetimes hard
  | .shrLoan _ _ α v =>
      (if hard then [] else α.toList) ++ v.endingLifetimes hard
  | .shrBorrow _ _ α₀ _ α _ => α₀ :: (if hard then [] else α.toList)
  | .deadShrBorrow α _ none => if hard then [] else α.toList
  | .deadShrBorrow α _ (some v) =>
      (if hard then [] else α.toList) ++ v.endingLifetimes hard
  | .resLoan _ _ α₀ α _ v _ β₀ β _ _ =>
      [α₀, β₀] ++ (if hard then [β₀] else β.toList ++ α.toList) ++ v.endingLifetimes hard
  | .resBorrow _ _ α₀ α _ _ β₀ β _ =>
      [α₀, α, β₀] ++ (if hard then [] else β.toList)
  | .activatedResLoan α _ _ β _ v | .activatedResBorrow α _ β _ v =>
      (if hard then [] else α.toList ++ β.toList) ++ v.endingLifetimes hard
  | .cyclicResLoan _ _ β₀ β _ _ v => [β₀, β] ++ v.endingLifetimes hard
  | .cyclicResBorrow _ β₀ β _ _ _ => β₀ :: (if hard then [] else β.toList)
  | .box v => v.endingLifetimes hard
  | .adt _ _ _ _ _ vs => Values.endingLifetimes hard vs
  | .bot none _ => []
  | .bot (some v) _ => v.endingLifetimes hard

def Values.endingLifetimes (hard : Bool) : List Value → List Lifetime
  | [] => []
  | v :: vs => v.endingLifetimes hard ++ Values.endingLifetimes hard vs
end

noncomputable def Value.hardCountIn (Γ : BC.LftCtx) (v : Value) : Nat := by
  classical
  exact (v.endingLifetimes true).countP (fun α => decide (¬ BC.LftLive Γ α))

noncomputable def Values.hardCountIn (Γ : BC.LftCtx) : List Value → Nat
  | [] => 0
  | v :: vs => v.hardCountIn Γ + Values.hardCountIn Γ vs

mutual
def Value.NoHardPendingIn (Γ : BC.LftCtx) : Value → Prop
  | .lit _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ _ v _ => v.NoHardPendingIn Γ
  | .var _ v => v.NoHardPendingIn Γ
  | .tuple vs => Values.NoHardPendingIn Γ vs
  | .mutLoan _ _ α₀ α _ _ => BC.LftLive Γ α₀ ∧ BC.LftLive Γ α
  | .mutBorrow _ α₀ _ _ v => BC.LftLive Γ α₀ ∧ v.NoHardPendingIn Γ
  | .deadMutBorrow _ _ _ none => True
  | .deadMutBorrow _ _ _ (some v) => v.NoHardPendingIn Γ
  | .cyclicMutLoan _ _ α _ _ => BC.LftLiveOpt Γ α
  | .cyclicMutBorrow _ _ _ _ v => v.NoHardPendingIn Γ
  | .virtualMutLoan α₀ α v _ _ =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧ v.NoHardPendingIn Γ
  | .fakeMutLoan _ v => v.NoHardPendingIn Γ
  | .shrLoan _ _ _ v => v.NoHardPendingIn Γ
  | .shrBorrow _ _ α₀ _ _ _ => BC.LftLive Γ α₀
  | .deadShrBorrow _ _ none => True
  | .deadShrBorrow _ _ (some v) => v.NoHardPendingIn Γ
  | .resLoan _ _ α₀ _ _ v _ β₀ _ _ _ =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ β₀ ∧ BC.LftLive Γ β₀ ∧ v.NoHardPendingIn Γ
  | .resBorrow _ _ α₀ α _ _ β₀ _ _ =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧ BC.LftLive Γ β₀
  | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v => v.NoHardPendingIn Γ
  | .cyclicResLoan _ _ β₀ β _ _ v =>
      BC.LftLive Γ β₀ ∧ BC.LftLive Γ β ∧ v.NoHardPendingIn Γ
  | .cyclicResBorrow _ β₀ _ _ _ _ => BC.LftLive Γ β₀
  | .box v => v.NoHardPendingIn Γ
  | .adt _ _ _ _ _ vs => Values.NoHardPendingIn Γ vs
  | .bot none _ => True
  | .bot (some v) _ => v.NoHardPendingIn Γ

def Values.NoHardPendingIn (Γ : BC.LftCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.NoHardPendingIn Γ ∧ Values.NoHardPendingIn Γ vs
end

private theorem Values.hardCount_eq_countP_of
    (Alpha : Finset Lifetime) (vs : List Value)
    (h : ∀ v ∈ vs, v.hardCount Alpha =
      (v.endingLifetimes true).countP (fun α => decide (α ∈ Alpha))) :
    Values.hardCount Alpha vs =
      (Values.endingLifetimes true vs).countP (fun α => decide (α ∈ Alpha)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      rw [Values.hardCount, Values.endingLifetimes, List.countP_append,
        h v List.mem_cons_self]
      exact congrArg (_ + ·) (ih (fun w hw => h w (List.mem_cons_of_mem v hw)))

private theorem option_countP_mem (Alpha : Finset Lifetime) (α : Option Lifetime) :
    α.toList.countP (fun β => decide (β ∈ Alpha)) =
      if α ∈ Alpha.image some then 1 else 0 := by
  cases α with
  | none => simp
  | some α => simp

theorem Value.hardCount_eq_countP (Alpha : Finset Lifetime) (v : Value) :
    v.hardCount Alpha =
      (v.endingLifetimes true).countP (fun α => decide (α ∈ Alpha)) := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | lit => rfl
      | symbolic => rfl
      | ifThenElse s b w τ =>
          exact ih (sizeOf w) (by simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega) w rfl
      | resLoan res ℓ α₀ α p w vis β₀ β f ts =>
          have hw := ih (sizeOf w) (by simp at hsize; omega) w rfl
          simp [Value.hardCount, Value.endingLifetimes, hw, List.countP_cons,
            Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      | cyclicResLoan vis ℓ β₀ β f ts w
      | activatedResLoan α p c β f w | activatedResBorrow α p β f w =>
          have hw := ih (sizeOf w) (by simp at hsize; omega) w rfl
          simp [Value.hardCount, Value.endingLifetimes, hw, List.countP_cons,
            Nat.add_comm, Nat.add_assoc]
      | resBorrow | cyclicResBorrow =>
          simp [Value.hardCount, Value.endingLifetimes, List.countP_cons,
            Nat.add_comm, Nat.add_left_comm]
      | var name w =>
          exact ih (sizeOf w) (by
            simp only [Value.var.sizeOf_spec] at hsize
            omega) w rfl
      | tuple vs =>
          apply Values.hardCount_eq_countP_of
          intro w hw
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
          exact ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) vs[i] rfl
      | mutLoan vis ℓ α₀ α τ_f τs =>
          simp [Value.hardCount, Value.endingLifetimes, List.countP_cons, Nat.add_comm]
      | mutBorrow ℓ α₀ α τ_p w =>
          have hw := ih (sizeOf w) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) w rfl
          simp [Value.hardCount, Value.endingLifetimes, hw, List.countP_cons, Nat.add_comm]
      | deadMutBorrow α τ_p τ_c inner =>
          cases inner with
          | none => rfl
          | some w =>
              simpa only [Value.hardCount, Value.endingLifetimes, Bool.true_eq,
                ↓reduceIte, List.nil_append] using
                ih (sizeOf w) (by
                  simp only [Value.deadMutBorrow.sizeOf_spec,
                    Option.some.sizeOf_spec] at hsize
                  omega) w rfl
      | cyclicMutLoan vis ℓ α τ_f τs =>
          exact (option_countP_mem Alpha α).symm
      | cyclicMutBorrow ℓ β τ_p τ_c w =>
          simpa only [Value.hardCount, Value.endingLifetimes, Bool.true_eq,
            ↓reduceIte, List.nil_append] using
            ih (sizeOf w) (by
              simp only [Value.cyclicMutBorrow.sizeOf_spec] at hsize
              omega) w rfl
      | virtualMutLoan α₀ α w τ_f τs =>
          have hw := ih (sizeOf w) (by
            simp only [Value.virtualMutLoan.sizeOf_spec] at hsize
            omega) w rfl
          simp [Value.hardCount, Value.endingLifetimes, hw, List.countP_cons,
            Nat.add_comm, Nat.add_assoc]
      | fakeMutLoan α w =>
          simpa only [Value.hardCount, Value.endingLifetimes, Bool.true_eq,
            ↓reduceIte, List.nil_append] using
            ih (sizeOf w) (by
              simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
              omega) w rfl
      | shrLoan vis ℓ α w =>
          simpa only [Value.hardCount, Value.endingLifetimes, Bool.true_eq,
            ↓reduceIte, List.nil_append] using
            ih (sizeOf w) (by
              simp only [Value.shrLoan.sizeOf_spec] at hsize
              omega) w rfl
      | shrBorrow ℓ P α₀ τ₀ α τ =>
          simp [Value.hardCount, Value.endingLifetimes]
      | deadShrBorrow α τ inner =>
          cases inner with
          | none => rfl
          | some w =>
              simpa only [Value.hardCount, Value.endingLifetimes, Bool.true_eq,
                ↓reduceIte, List.nil_append] using
                ih (sizeOf w) (by
                  simp only [Value.deadShrBorrow.sizeOf_spec,
                    Option.some.sizeOf_spec] at hsize
                  omega) w rfl
      | box w =>
          exact ih (sizeOf w) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) w rfl
      | adt T n? cons αs τs vs =>
          apply Values.hardCount_eq_countP_of
          intro w hw
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
          exact ih (sizeOf vs[i]) (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp only [Value.adt.sizeOf_spec] at hsize
            omega) vs[i] rfl
      | bot inner τ =>
          cases inner with
          | none => rfl
          | some w =>
              exact ih (sizeOf w) (by
                simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec] at hsize
                omega) w rfl

open Classical in
theorem Value.hardCountIn_eq_of_support (Γ : BC.LftCtx)
    (support : Finset Lifetime) (v : Value)
    (hs : ∀ α ∈ v.endingLifetimes true, α ∈ support) :
    v.hardCount (support.filter (fun α => ¬ BC.LftLive Γ α)) =
      v.hardCountIn Γ := by
  classical
  rw [Value.hardCount_eq_countP]
  apply List.countP_congr
  intro α hα
  simp [hs α hα]

/-- A universally quantified finite-support transport bound controls every
    target-dead hard occurrence, even when the killed closure is infinite. -/
theorem Value.hardCountIn_le_of_forall {Γ : BC.LftCtx} {v v' : Value}
    (h : ∀ (Alpha : Finset Lifetime),
      (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
      v'.hardCount Alpha ≤ v.hardCount Alpha) :
    v'.hardCountIn Γ ≤ v.hardCountIn Γ := by
  classical
  let support := (v'.endingLifetimes true ++ v.endingLifetimes true).toFinset
  have hv' : ∀ α ∈ v'.endingLifetimes true, α ∈ support := by
    intro α hα
    simp [support, hα]
  have hv : ∀ α ∈ v.endingLifetimes true, α ∈ support := by
    intro α hα
    simp [support, hα]
  rw [← Value.hardCountIn_eq_of_support Γ support v' hv',
    ← Value.hardCountIn_eq_of_support Γ support v hv]
  apply h
  intro α hα
  exact .mem (Finset.mem_filter.mp hα).2

theorem Value.hardCountIn_eq_zero {Γ : BC.LftCtx} {v : Value} :
    v.hardCountIn Γ = 0 ↔
      ∀ α ∈ v.endingLifetimes true, BC.LftLive Γ α := by
  classical
  simp [Value.hardCountIn, List.countP_eq_zero]

private theorem option_all_live (Γ : BC.LftCtx) (α : Option Lifetime) :
    (∀ β ∈ α.toList, BC.LftLive Γ β) ↔ BC.LftLiveOpt Γ α := by
  cases α with
  | none => simp [BC.LftLiveOpt]
  | some α => simp [BC.LftLiveOpt]

private theorem optional_eq_all_live (Γ : BC.LftCtx) (α : Option Lifetime) :
    (∀ β, α = some β → BC.LftLive Γ β) ↔ BC.LftLiveOpt Γ α := by
  simpa using option_all_live Γ α

private theorem Values.endingLifetimes_live_of (Γ : BC.LftCtx) (vs : List Value)
    (h : ∀ v ∈ vs,
      (v.NoHardPendingIn Γ ↔ ∀ α ∈ v.endingLifetimes true, BC.LftLive Γ α) ∧
      (v.noLifetimeFor Γ ↔ ∀ α ∈ v.endingLifetimes false, BC.LftLive Γ α)) :
    (Values.NoHardPendingIn Γ vs ↔
      ∀ α ∈ Values.endingLifetimes true vs, BC.LftLive Γ α) ∧
    ((∀ v ∈ vs, v.noLifetimeFor Γ) ↔
      ∀ α ∈ Values.endingLifetimes false vs, BC.LftLive Γ α) := by
  induction vs with
  | nil => simp [Values.NoHardPendingIn, Values.endingLifetimes]
  | cons v vs ih =>
      have hv := h v List.mem_cons_self
      have hvs := ih (fun w hw => h w (List.mem_cons_of_mem v hw))
      simp [Values.NoHardPendingIn, Values.endingLifetimes, hv.1, hv.2, hvs.1, hvs.2,
        or_imp, forall_and]

theorem Value.endingLifetimes_live (Γ : BC.LftCtx) (v : Value) :
    (v.NoHardPendingIn Γ ↔ ∀ α ∈ v.endingLifetimes true, BC.LftLive Γ α) ∧
    (v.noLifetimeFor Γ ↔ ∀ α ∈ v.endingLifetimes false, BC.LftLive Γ α) := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | resLoan res ℓ α₀ α p w vis β₀ β f ts | cyclicResLoan vis ℓ β₀ β f ts w
      | activatedResLoan α p c β f w | activatedResBorrow α p β f w =>
          have hw := ih (sizeOf w) (by simp at hsize; omega) w rfl
          simp [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes,
            hw.1, hw.2, or_imp, forall_and, optional_eq_all_live, and_left_comm]
      | resBorrow | cyclicResBorrow =>
          simp [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes,
            or_imp, forall_and, optional_eq_all_live]
      | lit | symbolic =>
          simp [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes]
      | ifThenElse s b w τ =>
          simpa only [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes] using
            ih (sizeOf w) (by simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega) w rfl
      | var name w =>
          simpa only [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes] using
            ih (sizeOf w) (by
              simp only [Value.var.sizeOf_spec] at hsize
              omega) w rfl
      | tuple vs =>
          simp only [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes]
          apply Values.endingLifetimes_live_of
          intro w hw
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
          exact ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) vs[i] rfl
      | mutLoan vis ℓ α₀ α τ_f τs =>
          simp [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes]
      | mutBorrow ℓ α₀ α τ_p w =>
          have hw := ih (sizeOf w) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) w rfl
          simp [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes,
            hw.1, hw.2, or_imp, forall_and, optional_eq_all_live]
      | deadMutBorrow α τ_p τ_c inner =>
          cases inner with
          | none =>
              simp [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes,
                optional_eq_all_live]
          | some w =>
              have hw := ih (sizeOf w) (by
                simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hsize
                omega) w rfl
              simp [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes,
                hw.1, hw.2, or_imp, forall_and, optional_eq_all_live]
      | cyclicMutLoan vis ℓ α τ_f τs =>
          simp [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes,
            optional_eq_all_live]
      | cyclicMutBorrow ℓ β τ_p τ_c w =>
          have hw := ih (sizeOf w) (by
            simp only [Value.cyclicMutBorrow.sizeOf_spec] at hsize
            omega) w rfl
          simp [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes,
            hw.1, hw.2, or_imp, forall_and, optional_eq_all_live]
      | virtualMutLoan α₀ α w τ_f τs =>
          have hw := ih (sizeOf w) (by
            simp only [Value.virtualMutLoan.sizeOf_spec] at hsize
            omega) w rfl
          simp [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes, hw.1, hw.2]
      | fakeMutLoan α w =>
          have hw := ih (sizeOf w) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) w rfl
          simp [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes,
            hw.1, hw.2, or_imp, forall_and, optional_eq_all_live]
      | shrLoan vis ℓ α w =>
          have hw := ih (sizeOf w) (by
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            omega) w rfl
          simp [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes,
            hw.1, hw.2, or_imp, forall_and, optional_eq_all_live]
      | shrBorrow ℓ P α₀ τ₀ α τ =>
          simp [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes,
            optional_eq_all_live]
      | deadShrBorrow α τ inner =>
          cases inner with
          | none =>
              simp [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes,
                optional_eq_all_live]
          | some w =>
              have hw := ih (sizeOf w) (by
                simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hsize
                omega) w rfl
              simp [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes,
                hw.1, hw.2, or_imp, forall_and, optional_eq_all_live]
      | box w =>
          simpa only [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes] using
            ih (sizeOf w) (by
              simp only [Value.box.sizeOf_spec] at hsize
              omega) w rfl
      | adt T n? cons αs τs vs =>
          simp only [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes]
          apply Values.endingLifetimes_live_of
          intro w hw
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
          exact ih (sizeOf vs[i]) (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp only [Value.adt.sizeOf_spec] at hsize
            omega) vs[i] rfl
      | bot inner τ =>
          cases inner with
          | none =>
              simp [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes]
          | some w =>
              simpa only [Value.NoHardPendingIn, Value.noLifetimeFor, Value.endingLifetimes] using
                ih (sizeOf w) (by
                  simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec] at hsize
                  omega) w rfl

@[simp] theorem Value.hardCountIn_eq_zero_iff_noHard {Γ : BC.LftCtx} {v : Value} :
    v.hardCountIn Γ = 0 ↔ v.NoHardPendingIn Γ :=
  Value.hardCountIn_eq_zero.trans (Value.endingLifetimes_live Γ v).1.symm

@[simp] theorem Values.hardCountIn_eq_zero {Γ : BC.LftCtx} {vs : List Value} :
    Values.hardCountIn Γ vs = 0 ↔ Values.NoHardPendingIn Γ vs := by
  induction vs with
  | nil => simp [Values.hardCountIn, Values.NoHardPendingIn]
  | cons v vs ih =>
      simp [Values.hardCountIn, Values.NoHardPendingIn, ih]

theorem Values.NoHardPendingIn.get {Γ : BC.LftCtx} {vs : List Value}
    (h : Values.NoHardPendingIn Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].NoHardPendingIn Γ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

open Classical in
theorem Values.hardCountIn_eq_countP (Γ : BC.LftCtx) (vs : List Value) :
    Values.hardCountIn Γ vs =
      (Values.endingLifetimes true vs).countP (fun α => decide (¬ BC.LftLive Γ α)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [Values.hardCountIn, Values.endingLifetimes, List.countP_append, ih]
      rfl

open Classical in
private theorem option_countP_dead (Γ : BC.LftCtx) (α : Option Lifetime) :
    α.toList.countP (fun β => decide (¬ BC.LftLive Γ β)) =
      if ¬ BC.LftLiveOpt Γ α then 1 else 0 := by
  cases α with
  | none => simp [BC.LftLiveOpt]
  | some α =>
      by_cases hα : BC.LftLive Γ α
      · simp [BC.LftLiveOpt, hα]
      · simp [BC.LftLiveOpt, hα]

open Classical in
theorem Value.hardCountIn_eq (Γ : BC.LftCtx) (v : Value) :
    v.hardCountIn Γ = match v with
      | .lit _ => 0
      | .symbolic _ _ => 0
      | .ifThenElse _ _ w _ => w.hardCountIn Γ
      | .var _ w => w.hardCountIn Γ
      | .tuple vs => Values.hardCountIn Γ vs
      | .mutLoan _ _ α₀ α _ _ =>
          (if ¬ BC.LftLive Γ α₀ then 1 else 0) +
          (if ¬ BC.LftLive Γ α then 1 else 0)
      | .mutBorrow _ α₀ _ _ w =>
          (if ¬ BC.LftLive Γ α₀ then 1 else 0) + w.hardCountIn Γ
      | .deadMutBorrow _ _ _ none => 0
      | .deadMutBorrow _ _ _ (some w) => w.hardCountIn Γ
      | .cyclicMutLoan _ _ α _ _ => if ¬ BC.LftLiveOpt Γ α then 1 else 0
      | .cyclicMutBorrow _ _ _ _ w => w.hardCountIn Γ
      | .virtualMutLoan α₀ α w _ _ =>
          (if ¬ BC.LftLive Γ α₀ then 1 else 0) +
          (if ¬ BC.LftLive Γ α then 1 else 0) + w.hardCountIn Γ
      | .fakeMutLoan _ w => w.hardCountIn Γ
      | .shrLoan _ _ _ w => w.hardCountIn Γ
      | .shrBorrow _ _ α₀ _ _ _ => if ¬ BC.LftLive Γ α₀ then 1 else 0
      | .deadShrBorrow _ _ none => 0
      | .deadShrBorrow _ _ (some w) => w.hardCountIn Γ
      | .resLoan _ _ α₀ _ _ w _ β₀ _ _ _ =>
          (if ¬ BC.LftLive Γ α₀ then 1 else 0) + (if ¬ BC.LftLive Γ β₀ then 1 else 0) +
            (if ¬ BC.LftLive Γ β₀ then 1 else 0) + w.hardCountIn Γ
      | .resBorrow _ _ α₀ α _ _ β₀ _ _ =>
          (if ¬ BC.LftLive Γ α₀ then 1 else 0) + (if ¬ BC.LftLive Γ α then 1 else 0) +
            (if ¬ BC.LftLive Γ β₀ then 1 else 0)
      | .activatedResLoan _ _ _ _ _ w | .activatedResBorrow _ _ _ _ w => w.hardCountIn Γ
      | .cyclicResLoan _ _ β₀ β _ _ w =>
          (if ¬ BC.LftLive Γ β₀ then 1 else 0) + (if ¬ BC.LftLive Γ β then 1 else 0) +
            w.hardCountIn Γ
      | .cyclicResBorrow _ β₀ _ _ _ _ => if ¬ BC.LftLive Γ β₀ then 1 else 0
      | .box w => w.hardCountIn Γ
      | .adt _ _ _ _ _ vs => Values.hardCountIn Γ vs
      | .bot none _ => 0
      | .bot (some w) _ => w.hardCountIn Γ := by
  cases v with
  | resLoan =>
      simp [Value.hardCountIn, Value.endingLifetimes, List.countP_cons,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow =>
      simp [Value.hardCountIn, Value.endingLifetimes, List.countP_cons,
        Nat.add_comm, Nat.add_assoc]
  | lit | symbolic | ifThenElse => rfl
  | var => rfl
  | tuple vs => exact (Values.hardCountIn_eq_countP Γ vs).symm
  | mutLoan =>
      simp [Value.hardCountIn, Value.endingLifetimes, List.countP_cons, Nat.add_comm]
  | mutBorrow =>
      simp [Value.hardCountIn, Value.endingLifetimes, List.countP_cons, Nat.add_comm]
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => rfl
      | some w => rfl
  | cyclicMutLoan vis ℓ α τ_f τs => exact option_countP_dead Γ α
  | cyclicMutBorrow => rfl
  | virtualMutLoan =>
      simp [Value.hardCountIn, Value.endingLifetimes, List.countP_cons,
        Nat.add_comm, Nat.add_assoc]
  | fakeMutLoan => rfl
  | shrLoan => rfl
  | shrBorrow => simp [Value.hardCountIn, Value.endingLifetimes]
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => rfl
      | some w => rfl
  | box => rfl
  | adt T n? cons αs τs vs => exact (Values.hardCountIn_eq_countP Γ vs).symm
  | bot inner τ =>
      cases inner with
      | none => rfl
      | some w => rfl

section HardCountEquations

open Classical

@[simp] theorem Value.hardCountIn_lit :
    (Value.lit lv).hardCountIn Γ = 0 :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_symbolic :
    (Value.symbolic s lv).hardCountIn Γ = 0 :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_ifThenElse :
    (Value.ifThenElse s b v τ).hardCountIn Γ = v.hardCountIn Γ :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_var :
    (Value.var name v).hardCountIn Γ = v.hardCountIn Γ :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_tuple :
    (Value.tuple vs).hardCountIn Γ = Values.hardCountIn Γ vs :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_mutLoan :
    (Value.mutLoan vis ℓ α₀ α τ_f τs).hardCountIn Γ =
      (if ¬ BC.LftLive Γ α₀ then 1 else 0) +
      (if ¬ BC.LftLive Γ α then 1 else 0) :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_mutBorrow :
    (Value.mutBorrow ℓ α₀ α τ_p v).hardCountIn Γ =
      (if ¬ BC.LftLive Γ α₀ then 1 else 0) + v.hardCountIn Γ :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_deadMutBorrow_none :
    (Value.deadMutBorrow α τ_p τ_c none).hardCountIn Γ = 0 :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_deadMutBorrow_some :
    (Value.deadMutBorrow α τ_p τ_c (some v)).hardCountIn Γ = v.hardCountIn Γ :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_cyclicMutLoan :
    (Value.cyclicMutLoan vis ℓ α τ_f τs).hardCountIn Γ =
      if ¬ BC.LftLiveOpt Γ α then 1 else 0 :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_cyclicMutBorrow :
    (Value.cyclicMutBorrow ℓ β τ_p τ_c v).hardCountIn Γ = v.hardCountIn Γ :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_virtualMutLoan :
    (Value.virtualMutLoan α₀ α v τ_f τs).hardCountIn Γ =
      (if ¬ BC.LftLive Γ α₀ then 1 else 0) +
      (if ¬ BC.LftLive Γ α then 1 else 0) + v.hardCountIn Γ :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_fakeMutLoan :
    (Value.fakeMutLoan α v).hardCountIn Γ = v.hardCountIn Γ :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_shrLoan :
    (Value.shrLoan vis ℓ α v).hardCountIn Γ = v.hardCountIn Γ :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_shrBorrow :
    (Value.shrBorrow ℓ P α₀ τ₀ α τ).hardCountIn Γ =
      if ¬ BC.LftLive Γ α₀ then 1 else 0 :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_deadShrBorrow_none :
    (Value.deadShrBorrow α τ none).hardCountIn Γ = 0 :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_deadShrBorrow_some :
    (Value.deadShrBorrow α τ (some v)).hardCountIn Γ = v.hardCountIn Γ :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_box :
    (Value.box v).hardCountIn Γ = v.hardCountIn Γ :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_adt :
    (Value.adt T n? cons αs τs vs).hardCountIn Γ = Values.hardCountIn Γ vs :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_bot_none :
    (Value.bot none τ).hardCountIn Γ = 0 :=
  Value.hardCountIn_eq Γ _

@[simp] theorem Value.hardCountIn_bot_some :
    (Value.bot (some v) τ).hardCountIn Γ = v.hardCountIn Γ :=
  Value.hardCountIn_eq Γ _

end HardCountEquations

end BorrowCheck.LLBCA

end
