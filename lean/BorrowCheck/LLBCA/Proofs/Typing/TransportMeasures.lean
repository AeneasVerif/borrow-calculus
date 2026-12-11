module

public import BorrowCheck.LLBCA.Proofs.WellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

@[simp] theorem latestFuture_append_one (τ_f τ' : BC.Ty) (τs : List BC.Ty) :
    latestFuture τ_f (τs ++ [τ']) = τ' := by
  induction τs generalizing τ_f with
  | nil => rfl
  | cons τ τs ih => exact ih τ

noncomputable def bcValueWork (τ : BC.Ty) : Nat := 4 * (sizeOf τ + 1)

noncomputable def bcListWork : List BC.Ty → Nat
  | [] => 0
  | τ :: τs => bcValueWork τ + bcListWork τs

@[simp] theorem bcListWork_append_one (τs : List BC.Ty) (τ : BC.Ty) :
    bcListWork (τs ++ [τ]) = bcListWork τs + bcValueWork τ := by
  induction τs with
  | nil => simp [bcListWork]
  | cons τ' τs ih => simp only [List.cons_append, bcListWork, ih, Nat.add_assoc]

mutual
noncomputable def Value.transportWork : Value → Nat
  | .lit none lv => 1 + sizeOf lv
  | .lit (some (s, _)) lv => 1 + sizeOf s + sizeOf lv
  | .ifThenElse s b v _ τ => 1 + sizeOf s + sizeOf b + v.transportWork + sizeOf τ
  | .var name v => 1 + sizeOf name + v.transportWork
  | .tuple vs => 2 + Values.transportWork vs + vs.length
  | .mutLoan _ _ α₀ α f ts => 1 + 3 * sizeOf α₀ + 3 * sizeOf α + bcValueWork f + bcListWork ts
  | .mutBorrow _ α₀ α _ p v => 1 + 3 * sizeOf α₀ + 3 * sizeOf α + sizeOf p + v.transportWork
  | .deadMutBorrow α _ p _ c none => 1 + 3 * sizeOf α + sizeOf p + sizeOf c
  | .deadMutBorrow α _ p _ c (some v) =>
      1 + 3 * sizeOf α + sizeOf p + sizeOf c + v.transportWork
  | .cyclicMutLoan _ _ _ α f ts => 1 + 3 * sizeOf α + bcValueWork f + bcListWork ts
  | .cyclicMutBorrow _ _ β _ p _ c v => 1 + 3 * sizeOf β + sizeOf p + sizeOf c + v.transportWork
  | .pinnedMutBorrow _ α₀ β _ p c v =>
      1 + 3 * sizeOf α₀ + 3 * sizeOf β + sizeOf p + sizeOf c + v.transportWork
  | .virtualMutLoan α₀ α v f ts =>
      1 + 3 * sizeOf α₀ + 3 * sizeOf α + v.transportWork + bcValueWork f + bcListWork ts + ts.length
  | .fakeMutLoan α v | .shrLoan _ _ α v => 1 + 3 * sizeOf α + v.transportWork
  | .shrBorrow _ α₀ τ₀ α τ => 1 + 3 * sizeOf α₀ + sizeOf τ₀ + 3 * sizeOf α + sizeOf τ
  | .deadShrBorrow α _ τ none => 1 + 3 * sizeOf α + sizeOf τ
  | .deadShrBorrow α _ τ (some v) => 1 + 3 * sizeOf α + sizeOf τ + v.transportWork
  | .resLoan _ _ α₀ α p v _ β₀ β f ts =>
      1 + 3 * sizeOf α₀ + 3 * sizeOf α + 3 * sizeOf β₀ + 3 * sizeOf β +
        bcValueWork p + v.transportWork + bcValueWork f + bcListWork ts
  | .resBorrow _ _ α₀ α p ts β₀ β _ f =>
      1 + 3 * sizeOf α₀ + 3 * sizeOf α + 3 * sizeOf β₀ + 3 * sizeOf β +
        bcValueWork p + bcListWork ts + bcValueWork f
  | .activatedResLoan α p c β f v =>
      1 + 3 * sizeOf α + sizeOf p + sizeOf c + 3 * sizeOf β + sizeOf f + v.transportWork
  | .activatedResBorrow α p β f v =>
      1 + 3 * sizeOf α + sizeOf p + 3 * sizeOf β + sizeOf f + v.transportWork
  | .cyclicResLoan _ _ _ β₀ β f ts v =>
      1 + 3 * sizeOf β₀ + 3 * sizeOf β + bcValueWork f + bcListWork ts + v.transportWork
  | .cyclicResBorrow _ _ β₀ β _ f p ts =>
      1 + 3 * sizeOf β₀ + 3 * sizeOf β + bcValueWork f + bcValueWork p + bcListWork ts
  | .box v => 1 + v.transportWork
  | .adt T n _ αs ts vs _ _ _ =>
      3 + sizeOf T + sizeOf n + 3 * sizeOf (αs.map Prod.fst) + bcListWork ts +
        Values.transportWork vs + vs.length
  | .variants T n ts vs V =>
      3 + sizeOf T + sizeOf n + bcListWork ts + 3 * sizeOf V + Values.transportWork vs + vs.length
  | .bot none τ => 1 + sizeOf τ
  | .bot (some v) τ => 1 + v.transportWork + sizeOf τ
  | .fnPtr _ τs τ_fn _ => 1 + bcListWork τs + bcValueWork τ_fn

noncomputable def Values.transportWork : List Value → Nat
  | [] => 0
  | v :: vs => v.transportWork + Values.transportWork vs
end

mutual
/-- Proof-only hard-ending classifier. Mandatory reservation lifetimes require
    activation/return; optional activated observers are normalized separately. -/
def Value.NoHardPending (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ _ => True
  | .ifThenElse _ _ v _ _ => v.NoHardPending Alpha
  | .var _ v => v.NoHardPending Alpha
  | .tuple vs => Values.NoHardPending Alpha vs
  | .mutLoan _ _ α₀ α _ _ => α₀ ∉ Alpha ∧ α ∉ Alpha
  | .mutBorrow _ α₀ _ _ _ v => α₀ ∉ Alpha ∧ v.NoHardPending Alpha
  | .deadMutBorrow _ _ _ _ _ none => True
  | .deadMutBorrow _ _ _ _ _ (some v) => v.NoHardPending Alpha
  | .cyclicMutLoan _ _ _ α _ _ => α ∉ Alpha.image some
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => v.NoHardPending Alpha
  | .pinnedMutBorrow _ α₀ _ _ _ _ v => α₀ ∉ Alpha ∧ v.NoHardPending Alpha
  | .virtualMutLoan α₀ α v _ _ => α₀ ∉ Alpha ∧ α ∉ Alpha ∧ v.NoHardPending Alpha
  | .fakeMutLoan _ v | .shrLoan _ _ _ v => v.NoHardPending Alpha
  | .shrBorrow _ α₀ _ _ _ => α₀ ∉ Alpha
  | .deadShrBorrow _ _ _ none => True
  | .deadShrBorrow _ _ _ (some v) => v.NoHardPending Alpha
  | .resLoan _ _ α₀ _ _ v _ β₀ _ _ _ =>
      α₀ ∉ Alpha ∧ β₀ ∉ Alpha ∧ β₀ ∉ Alpha ∧ v.NoHardPending Alpha
  | .resBorrow _ _ α₀ α _ _ β₀ _ _ _ => α₀ ∉ Alpha ∧ α ∉ Alpha ∧ β₀ ∉ Alpha
  | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v => v.NoHardPending Alpha
  | .cyclicResLoan _ _ _ β₀ β _ _ v => β₀ ∉ Alpha ∧ β ∉ Alpha ∧ v.NoHardPending Alpha
  | .cyclicResBorrow _ _ β₀ _ _ _ _ _ => β₀ ∉ Alpha
  | .box v => v.NoHardPending Alpha
  | .adt _ _ _ _ _ vs _ _ _ => Values.NoHardPending Alpha vs
  | .variants _ _ _ vs _ => Values.NoHardPending Alpha vs
  | .bot none _ => True
  | .bot (some v) _ => v.NoHardPending Alpha
  | .fnPtr .. => True

def Values.NoHardPending (Alpha : Finset Lifetime) : List Value → Prop
  | [] => True
  | v :: vs => v.NoHardPending Alpha ∧ Values.NoHardPending Alpha vs
end

mutual
/-- Pending reserved loans reserve the future-head charge at their immutable
    initial lifetime, so changing an observer cannot create termination work. -/
noncomputable def Value.hardCount (Alpha : Finset Lifetime) : Value → Nat
  | .lit _ _ => 0
  | .ifThenElse _ _ v _ _ => v.hardCount Alpha
  | .var _ v => v.hardCount Alpha
  | .tuple vs => Values.hardCount Alpha vs
  | .mutLoan _ _ α₀ α _ _ => (if α₀ ∈ Alpha then 1 else 0) + (if α ∈ Alpha then 1 else 0)
  | .mutBorrow _ α₀ _ _ _ v => (if α₀ ∈ Alpha then 1 else 0) + v.hardCount Alpha
  | .deadMutBorrow _ _ _ _ _ none => 0
  | .deadMutBorrow _ _ _ _ _ (some v) => v.hardCount Alpha
  | .cyclicMutLoan _ _ _ α _ _ => if α ∈ Alpha.image some then 1 else 0
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => v.hardCount Alpha
  | .pinnedMutBorrow _ α₀ _ _ _ _ v => (if α₀ ∈ Alpha then 1 else 0) + v.hardCount Alpha
  | .virtualMutLoan α₀ α v _ _ =>
      (if α₀ ∈ Alpha then 1 else 0) + (if α ∈ Alpha then 1 else 0) + v.hardCount Alpha
  | .fakeMutLoan _ v | .shrLoan _ _ _ v => v.hardCount Alpha
  | .shrBorrow _ α₀ _ _ _ => if α₀ ∈ Alpha then 1 else 0
  | .deadShrBorrow _ _ _ none => 0
  | .deadShrBorrow _ _ _ (some v) => v.hardCount Alpha
  | .resLoan _ _ α₀ _ _ v _ β₀ _ _ _ =>
      (if α₀ ∈ Alpha then 1 else 0) + (if β₀ ∈ Alpha then 1 else 0) +
        (if β₀ ∈ Alpha then 1 else 0) + v.hardCount Alpha
  | .resBorrow _ _ α₀ α _ _ β₀ _ _ _ =>
      (if α₀ ∈ Alpha then 1 else 0) + (if α ∈ Alpha then 1 else 0) + (if β₀ ∈ Alpha then 1 else 0)
  | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v => v.hardCount Alpha
  | .cyclicResLoan _ _ _ β₀ β _ _ v =>
      (if β₀ ∈ Alpha then 1 else 0) + (if β ∈ Alpha then 1 else 0) + v.hardCount Alpha
  | .cyclicResBorrow _ _ β₀ _ _ _ _ _ => if β₀ ∈ Alpha then 1 else 0
  | .box v => v.hardCount Alpha
  | .adt _ _ _ _ _ vs _ _ _ => Values.hardCount Alpha vs
  | .variants _ _ _ vs _ => Values.hardCount Alpha vs
  | .bot none _ => 0
  | .bot (some v) _ => v.hardCount Alpha
  | .fnPtr .. => 0

noncomputable def Values.hardCount (Alpha : Finset Lifetime) : List Value → Nat
  | [] => 0
  | v :: vs => v.hardCount Alpha + Values.hardCount Alpha vs
end

private theorem Values.hardCount_eq_zero_iff {Alpha : Finset Lifetime} {vs : List Value} :
    Values.hardCount Alpha vs = 0 ↔ ∀ i (hi : i < vs.length), vs[i].hardCount Alpha = 0 := by
  induction vs with
  | nil => simp [Values.hardCount]
  | cons v vs ih =>
      simp only [Values.hardCount, Nat.add_eq_zero_iff]
      constructor
      · rintro ⟨hv, hvs⟩ i hi
        cases i with
        | zero => exact hv
        | succ i => exact ih.mp hvs i (by simpa using hi)
      · intro h
        exact ⟨h 0 (by simp), ih.mpr (fun i hi => h (i + 1) (by simpa using hi))⟩

private theorem Values.noHardPending_iff {Alpha : Finset Lifetime} {vs : List Value} :
    Values.NoHardPending Alpha vs ↔ ∀ i (hi : i < vs.length), vs[i].NoHardPending Alpha := by
  induction vs with
  | nil => simp [Values.NoHardPending]
  | cons v vs ih =>
      constructor
      · intro h i hi
        cases i with
        | zero => exact h.1
        | succ i => exact ih.mp h.2 i (by simpa using hi)
      · intro h
        exact ⟨h 0 (by simp), ih.mpr (fun i hi => h (i + 1) (by simpa using hi))⟩

@[simp] private theorem pending_bit_zero (P : Prop) [Decidable P] :
    (if P then 1 else 0 : Nat) = 0 ↔ ¬ P := by
  by_cases h : P
  · simp [h]
  · simp [h]

@[simp] theorem Value.hardCount_eq_zero {Alpha : Finset Lifetime} :
    ∀ {v : Value}, v.hardCount Alpha = 0 ↔ v.NoHardPending Alpha := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | lit => simp [Value.hardCount, Value.NoHardPending]
      | var name w | cyclicMutBorrow ℓ Α_c β p₀ p c₀ c w | fakeMutLoan α w
      | shrLoan vis ℓ α w | activatedResLoan α p c β f w
      | activatedResBorrow α p β f w | box w | ifThenElse s b w τ_i_0 τ =>
          have hw := ih (sizeOf w) (by simp at hsize; omega) rfl
          simpa only [Value.hardCount, Value.NoHardPending] using hw
      | tuple vs =>
          rw [Value.hardCount, Value.NoHardPending, Values.hardCount_eq_zero_iff,
            Values.noHardPending_iff]
          apply forall_congr'
          intro i
          apply forall_congr'
          intro hi
          exact ih (sizeOf vs[i]) (by
            have hs := Value.getElem_size_lt vs i hi
            omega) rfl
      | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow =>
          simp [Value.hardCount, Value.NoHardPending, Nat.add_eq_zero_iff, and_assoc]
      | mutBorrow ℓ α₀ α p₀ p w | pinnedMutBorrow ℓ α₀ _ p₀ p c w | virtualMutLoan α₀ α w f ts
      | resLoan res ℓ α₀ α p w vis β₀ β f ts | cyclicResLoan vis ℓ Α_c β₀ β f ts w =>
          have hw := ih (sizeOf w) (by simp at hsize; omega) rfl
          simp [Value.hardCount, Value.NoHardPending, Nat.add_eq_zero_iff, hw, and_assoc]
      | fnPtr => simp [Value.hardCount, Value.NoHardPending]
      | deadMutBorrow α p₀ p c₀ c ov | deadShrBorrow α p c ov =>
          cases ov with
          | none => simp [Value.hardCount, Value.NoHardPending]
          | some w =>
              have hw := ih (sizeOf w) (by simp at hsize; omega) rfl
              simpa only [Value.hardCount, Value.NoHardPending] using hw
      | bot ov τ =>
          cases ov with
          | none => simp [Value.hardCount, Value.NoHardPending]
          | some w =>
              have hw := ih (sizeOf w) (by simp at hsize; omega) rfl
              simpa only [Value.hardCount, Value.NoHardPending] using hw
      | adt T tag cons αs ts vs =>
          rw [Value.hardCount, Value.NoHardPending, Values.hardCount_eq_zero_iff,
            Values.noHardPending_iff]
          apply forall_congr'
          intro i
          apply forall_congr'
          intro hi
          exact ih (sizeOf vs[i]) (by
            have hs := Values.getElem_sizeOf_lt vs i hi
            simp only [Value.adt.sizeOf_spec] at hsize
            omega) rfl
      | variants T tag ts vs V =>
          rw [Value.hardCount, Value.NoHardPending, Values.hardCount_eq_zero_iff,
            Values.noHardPending_iff]
          apply forall_congr'
          intro i
          apply forall_congr'
          intro hi
          exact ih (sizeOf vs[i]) (by
            have hs := Values.getElem_sizeOf_lt vs i hi
            simp only [Value.variants.sizeOf_spec] at hsize
            omega) rfl

@[simp] theorem Values.transportWork_append_one (vs : List Value) (v : Value) :
    Values.transportWork (vs ++ [v]) = Values.transportWork vs + v.transportWork := by
  induction vs with
  | nil => simp [Values.transportWork]
  | cons head tail ih => simp only [List.cons_append, Values.transportWork, ih, Nat.add_assoc]

theorem Values.NoHardPending.get {Alpha : Finset Lifetime} {vs : List Value}
    (h : Values.NoHardPending Alpha vs) (i : Nat) (hi : i < vs.length) :
    vs[i].NoHardPending Alpha := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

@[simp] theorem Values.hardCount_append_one {Alpha : Finset Lifetime} (vs : List Value) (v : Value) :
    Values.hardCount Alpha (vs ++ [v]) = Values.hardCount Alpha vs + v.hardCount Alpha := by
  induction vs with
  | nil => simp [Values.hardCount]
  | cons head tail ih => simp only [List.cons_append, Values.hardCount, ih, Nat.add_assoc]

theorem BC.Tys.ValidLifetimes.get {Γ : BC.LftCtx} {τs : List BC.Ty}
    (h : BC.Tys.ValidLifetimes Γ τs) (i : Nat) (hi : i < τs.length) :
    BC.Ty.ValidLifetimes Γ τs[i] :=
  h _ (List.getElem_mem hi)

end BorrowCheck.LLBCA

end
