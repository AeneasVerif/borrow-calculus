import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Work

namespace BorrowCheck.LLBCA

def Value.depth : Value → Nat
  | .lit _ => 1
  | .pair v₀ v₁ => 1 + v₀.depth + v₁.depth
  | .mutLoan .. => 1
  | .mutBorrow _ _ _ _ v => 1 + v.depth
  | .deadMutBorrow _ _ _ none => 1
  | .deadMutBorrow _ _ _ (some v) => 1 + v.depth
  | .virtualMutLoan _ _ v _ _ => 1 + v.depth
  | .fakeMutLoan _ v => 1 + v.depth
  | .shrLoan _ _ v => 1 + v.depth
  | .shrBorrow .. => 1
  | .deadShrBorrow _ _ none => 1
  | .deadShrBorrow _ _ (some v) => 1 + v.depth
  | .box v => 1 + v.depth
  | .bot none _ => 1
  | .bot (some v) _ => 1 + v.depth

noncomputable def Value.pendingCount
    (Alpha : Finset Lifetime) : Value → Nat
  | .lit _ => 0
  | .pair v₀ v₁ =>
      v₀.pendingCount Alpha + v₁.pendingCount Alpha
  | .mutLoan _ α₀ α _ _ =>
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
  | .virtualMutLoan α₀ α v _ _ =>
      (if α₀ ∈ Alpha then 1 else 0) +
      (if α ∈ Alpha then 1 else 0) +
      v.pendingCount Alpha
  | .fakeMutLoan α v =>
      (if BC.LftMem α Alpha then 1 else 0) +
      v.pendingCount Alpha
  | .shrLoan _ α v =>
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
  | .bot none _ => 0
  | .bot (some v) _ => v.pendingCount Alpha

noncomputable def Env.pendingCount
    (Alpha : Finset Lifetime) (Ω : Env) : Nat :=
  (Ω.bindings.map fun p => p.2.pendingCount Alpha).sum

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
    | pair v₀ v₁ =>
        rw [Value.pendingCount]
        simp only [Nat.add_eq_zero_iff]
        rw [ih v₀.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) rfl,
          ih v₁.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) rfl]
        rfl
    | mutLoan ℓ α₀ α τ_f τs =>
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
    | shrLoan ℓ α w =>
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

theorem Value.noLifetimeFor_noHardPending
    {Alpha : Finset Lifetime} :
    ∀ {v : Value}, v.noLifetimeFor Alpha →
      v.NoHardPending Alpha := by
  intro v hnone
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit => trivial
    | pair v₀ v₁ =>
        exact ⟨ih v₀.depth (by
            simp [Value.depth] at hdepth ⊢
            omega) hnone.1 rfl,
          ih v₁.depth (by
            simp [Value.depth] at hdepth ⊢
            omega) hnone.2 rfl⟩
    | mutLoan => exact hnone
    | mutBorrow ℓ α₀ α τ_p w =>
        exact ⟨hnone.1, ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone.2.2 rfl⟩
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none => trivial
        | some w =>
            change w.NoHardPending Alpha
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hnone.2 rfl
    | virtualMutLoan α₀ α w τ_f τs =>
        have hα₀ : α₀ ∉ Alpha := by
          simpa [BC.LftMem] using hnone.1
        exact ⟨hα₀, hnone.2.1, ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone.2.2 rfl⟩
    | fakeMutLoan α w =>
        change w.NoHardPending Alpha
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone.2 rfl
    | shrLoan ℓ α w =>
        change w.NoHardPending Alpha
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone.2 rfl
    | shrBorrow => exact hnone.1
    | deadShrBorrow α τ inner =>
        cases inner with
        | none => trivial
        | some w =>
            change w.NoHardPending Alpha
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hnone.2 rfl
    | box w =>
        change w.NoHardPending Alpha
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hnone rfl
    | bot inner τ =>
        cases inner with
        | none => trivial
        | some w =>
            change w.NoHardPending Alpha
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hnone rfl

inductive Value.PendingHead
    (Alpha : Finset Lifetime) (target : Value) : Prop where
  | mutLoanFixed :
      target = .mutLoan ℓ α₀ α τ_f τs →
      α₀ ∈ Alpha → PendingHead Alpha target
  | mutLoanCurrent :
      target = .mutLoan ℓ α₀ α τ_f τs →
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
      target = .shrLoan ℓ α v →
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

theorem Value.pendingCount_pos_ready_read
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
    | pair v₀ v₁ =>
        simp only [Value.pendingCount] at hpos
        by_cases h₀ : 0 < v₀.pendingCount Alpha
        · obtain ⟨Q, r, hr, hp, hf⟩ :=
            ih v₀.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) h₀ rfl
          exact ⟨.fst :: Q, r,
            .fieldFst rfl rfl hr, hp, hf⟩
        · have hz : v₀.pendingCount Alpha = 0 :=
            Nat.eq_zero_of_not_pos h₀
          obtain ⟨Q, r, hr, hp, hf⟩ :=
            ih v₁.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) (by simpa [hz] using hpos) rfl
          exact ⟨.snd :: Q, r,
            .fieldSnd rfl rfl hr, hp, hf⟩
    | mutLoan ℓ α₀ α τ_f τs =>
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
    | shrLoan ℓ α w =>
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
    (v : Value) (P : BC.PathElems) : Option Nat :=
  match P with
  | [] => some (v.pendingCount Alpha)
  | e :: P =>
      match v, e with
      | .box v, .deref => v.pendingCountAt Alpha P
      | .mutBorrow _ _ _ _ v, .deref =>
          v.pendingCountAt Alpha P
      | .deadMutBorrow _ _ _ (some v), .bot =>
          v.pendingCountAt Alpha P
      | .deadShrBorrow _ _ (some v), .bot =>
          v.pendingCountAt Alpha P
      | .virtualMutLoan _ _ v _ _, .loan =>
          v.pendingCountAt Alpha P
      | .fakeMutLoan _ v, .loan => v.pendingCountAt Alpha P
      | .bot (some v) _, .bot => v.pendingCountAt Alpha P
      | .shrLoan _ _ v, .loan => v.pendingCountAt Alpha P
      | .pair v₀ _, .fst => v₀.pendingCountAt Alpha P
      | .pair _ v₁, .snd => v₁.pendingCountAt Alpha P
      | _, _ => none

private theorem Read.pendingCountAt
    {Alpha : Finset Lifetime}
    {v old : Value} {P : BC.PathElems}
    (h : Read v P old) :
    v.pendingCountAt Alpha P =
      some (old.pendingCount Alpha) := by
  induction h with
  | base hP hv =>
      subst hP
      subst hv
      simp [Value.pendingCountAt]
  | derefBox hv hP hinner ih
  | derefMutBorrow hv hP hinner ih
  | deadMutBorrow hv hP hinner ih
  | deadShrBorrow hv hP hinner ih
  | virtualMutLoan hv hP hinner ih
  | fakeMutLoan hv hP hinner ih
  | bot hv hP hinner ih
  | shrLoan hv hP hinner ih
  | fieldFst hv hP hinner ih
  | fieldSnd hv hP hinner ih =>
      subst hv
      subst hP
      exact ih

private theorem Write.pendingCount_balance
    {Alpha : Finset Lifetime}
    {v new out : Value} {P : BC.PathElems}
    (h : Write v P new out) :
    out.pendingCount Alpha +
        (v.pendingCountAt Alpha P).getD 0 =
      v.pendingCount Alpha + new.pendingCount Alpha := by
  induction h with
  | base hP hout =>
      subst hP
      subst hout
      simp [Value.pendingCountAt, Nat.add_comm]
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | shrLoan hv hP hout hinner ih
  | fieldFst hv hP hout hinner ih
  | fieldSnd hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.pendingCount, Value.pendingCountAt]
      omega

theorem Value.pendingCount_write_lt
    {Alpha : Finset Lifetime}
    {v old new out : Value} {P : BC.PathElems}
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
    {Ω Ω' : Env} {π : BC.Path} {old new : Value}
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
    {Ω Ω' : Env} {π : BC.Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hlt : new.pendingCount Alpha <
      old.pendingCount Alpha) :
    Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  have hbalance :=
    Env.pendingCount_write_balance
      (Alpha := Alpha) hread hwrite
  omega

end BorrowCheck.LLBCA
