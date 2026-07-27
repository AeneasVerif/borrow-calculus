import BorrowCheck.LLBCA.Proofs.ReorganizationSubtype

namespace BorrowCheck.LLBCA

def Value.pendingCount (Alpha : Finset Lifetime) : Value → Nat
  | .lit _ => 0
  | .pair v₀ v₁ => v₀.pendingCount Alpha + v₁.pendingCount Alpha
  | .mutLoan _ α_s α _ _ =>
      (if α_s ∈ Alpha then 1 else 0) +
      (if α ∈ Alpha then 1 else 0)
  | .mutBorrow _ α _ v =>
      (if α ∈ Alpha then 1 else 0) + v.pendingCount Alpha
  | .virtualMutLoan α_s α v _ _ =>
      (if α_s ∈ Alpha then 1 else 0) +
      (if α ∈ Alpha then 1 else 0) + v.pendingCount Alpha
  | .shrLoan _ α v =>
      (if α ∈ Alpha then 1 else 0) + v.pendingCount Alpha
  | .shrBorrow _ _ α _ => if α ∈ Alpha then 1 else 0
  | .box v => v.pendingCount Alpha
  | .bot none _ => 0
  | .bot (some v) _ => v.pendingCount Alpha

def Env.pendingCount (Alpha : Finset Lifetime) (Ω : Env) : Nat :=
  Ω.bindings.foldl (fun n p => n + p.2.pendingCount Alpha) 0

@[simp] theorem Value.pendingCount_eq_zero {Alpha : Finset Lifetime} :
    ∀ {v : Value}, v.pendingCount Alpha = 0 ↔ v.noLifetimeFor Alpha := by
  intro v
  induction hdepth : v.depth using Nat.strong_induction_on generalizing v with
  | h n ih =>
    cases v with
    | lit => simp [Value.pendingCount, Value.noLifetimeFor]
    | pair v₀ v₁ =>
        rw [Value.pendingCount]
        simp only [Nat.add_eq_zero_iff]
        rw [ih v₀.depth (by simp [Value.depth] at hdepth ⊢; omega) rfl,
          ih v₁.depth (by simp [Value.depth] at hdepth ⊢; omega) rfl]
        rfl
    | mutLoan ℓ α_s α τ_s τ_f =>
        simp only [Value.pendingCount, Value.noLifetimeFor]
        by_cases hs : α_s ∈ Alpha <;> by_cases hα : α ∈ Alpha <;>
          simp [hs, hα]
    | mutBorrow ℓ α τ_p w =>
        have hi := ih w.depth
          (by simp [Value.depth] at hdepth ⊢; omega) rfl
        by_cases hα : α ∈ Alpha <;>
          simp [Value.pendingCount, Value.noLifetimeFor,
            Nat.add_eq_zero_iff, hα, hi]
    | virtualMutLoan α_s α w τ_s τ_f =>
        have hi := ih w.depth
          (by simp [Value.depth] at hdepth ⊢; omega) rfl
        by_cases hs : α_s ∈ Alpha <;> by_cases hα : α ∈ Alpha <;>
          simp [Value.pendingCount, Value.noLifetimeFor,
            Nat.add_eq_zero_iff, hs, hα, hi]
    | shrLoan ℓ α w =>
        have hi := ih w.depth
          (by simp [Value.depth] at hdepth ⊢; omega) rfl
        by_cases hα : α ∈ Alpha <;>
          simp [Value.pendingCount, Value.noLifetimeFor,
            Nat.add_eq_zero_iff, hα, hi]
    | shrBorrow ℓ P α τ =>
        simp only [Value.pendingCount, Value.noLifetimeFor]
        by_cases hα : α ∈ Alpha <;> simp [hα]
    | box w =>
        simp only [Value.pendingCount, Value.noLifetimeFor]
        exact ih w.depth (by simp [Value.depth] at hdepth ⊢; omega) rfl
    | bot inner τ =>
        cases inner with
        | none => simp [Value.pendingCount, Value.noLifetimeFor]
        | some w =>
            simp only [Value.pendingCount, Value.noLifetimeFor]
            exact ih w.depth (by simp [Value.depth] at hdepth ⊢; omega) rfl

private theorem pendingFold_eq_zero {Alpha : Finset Lifetime} :
    ∀ (bindings : List (TypedBinder × Value)) (n : Nat),
      bindings.foldl
          (fun n p => n + p.2.pendingCount Alpha) n = 0 ↔
        n = 0 ∧ ∀ p ∈ bindings, p.2.noLifetimeFor Alpha := by
  intro bindings
  induction bindings with
  | nil =>
      intro n
      simp
  | cons p ps ih =>
      intro n
      simp only [List.foldl_cons]
      rw [ih]
      constructor
      · rintro ⟨hsum, hall⟩
        have hn : n = 0 := (Nat.add_eq_zero_iff.mp hsum).1
        have hp : p.2.pendingCount Alpha = 0 :=
          (Nat.add_eq_zero_iff.mp hsum).2
        refine ⟨hn, ?_⟩
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Value.pendingCount_eq_zero.mp hp
        · exact hall q hq
      · rintro ⟨hn, hall⟩
        have hp : p.2.pendingCount Alpha = 0 :=
          Value.pendingCount_eq_zero.mpr (hall p (by simp))
        refine ⟨by simp [hn, hp], ?_⟩
        intro q hq
        exact hall q (by simp [hq])

@[simp] theorem Env.pendingCount_eq_zero {Alpha : Finset Lifetime}
    {Ω : Env} :
    Ω.pendingCount Alpha = 0 ↔ Ω.noLifetimeFor Alpha := by
  cases Ω with
  | mk bindings =>
      rw [Env.pendingCount, pendingFold_eq_zero]
      simp [Env.noLifetimeFor]

inductive Value.PendingHead (Alpha : Finset Lifetime) : Value → Prop where
  | mutLoanFixed : α_s ∈ Alpha →
      PendingHead Alpha (.mutLoan ℓ α_s α τ_s τ_f)
  | mutLoanCurrent : α ∈ Alpha →
      PendingHead Alpha (.mutLoan ℓ α_s α τ_s τ_f)
  | mutBorrow : α ∈ Alpha →
      PendingHead Alpha (.mutBorrow ℓ α τ_p v)
  | virtualMutLoanFixed : α_s ∈ Alpha →
      PendingHead Alpha (.virtualMutLoan α_s α v τ_s τ_f)
  | virtualMutLoanCurrent : α ∈ Alpha →
      PendingHead Alpha (.virtualMutLoan α_s α v τ_s τ_f)
  | shrLoan : α ∈ Alpha →
      PendingHead Alpha (.shrLoan ℓ α v)
  | shrBorrow : α ∈ Alpha →
      PendingHead Alpha (.shrBorrow ℓ P α τ)

theorem Value.pendingCount_pos_read {Alpha : Finset Lifetime} :
    ∀ {v : Value}, 0 < v.pendingCount Alpha →
      ∃ Q r, Read v Q r ∧ r.PendingHead Alpha := by
  intro v hpos
  induction hdepth : v.depth using Nat.strong_induction_on generalizing v with
  | h n ih =>
    cases v with
    | lit => simp [Value.pendingCount] at hpos
    | pair v₀ v₁ =>
        simp only [Value.pendingCount] at hpos
        by_cases h₀ : 0 < v₀.pendingCount Alpha
        · obtain ⟨Q, r, hr, hp⟩ :=
            ih v₀.depth (by simp [Value.depth] at hdepth ⊢; omega)
              h₀ rfl
          exact ⟨.fst :: Q, r, .fieldFst rfl rfl hr, hp⟩
        · obtain ⟨Q, r, hr, hp⟩ :=
            ih v₁.depth (by simp [Value.depth] at hdepth ⊢; omega)
              (by
                have hz : v₀.pendingCount Alpha = 0 :=
                  Nat.eq_zero_of_not_pos h₀
                simpa [hz] using hpos) rfl
          exact ⟨.snd :: Q, r, .fieldSnd rfl rfl hr, hp⟩
    | mutLoan ℓ α_s α τ_s τ_f =>
        simp only [Value.pendingCount] at hpos
        by_cases hs : α_s ∈ Alpha
        · exact ⟨[], _, .base rfl rfl, .mutLoanFixed hs⟩
        · by_cases hα : α ∈ Alpha
          · exact ⟨[], _, .base rfl rfl, .mutLoanCurrent hα⟩
          · simp [hs, hα] at hpos
    | mutBorrow ℓ α τ_p w =>
        simp only [Value.pendingCount] at hpos
        by_cases hα : α ∈ Alpha
        · exact ⟨[], _, .base rfl rfl, .mutBorrow hα⟩
        · simp [hα] at hpos
          obtain ⟨Q, r, hr, hp⟩ :=
            ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
              hpos rfl
          exact ⟨.deref :: Q, r, .derefMutBorrow rfl rfl hr, hp⟩
    | virtualMutLoan α_s α w τ_s τ_f =>
        simp only [Value.pendingCount] at hpos
        by_cases hs : α_s ∈ Alpha
        · exact ⟨[], _, .base rfl rfl, .virtualMutLoanFixed hs⟩
        · by_cases hα : α ∈ Alpha
          · exact ⟨[], _, .base rfl rfl, .virtualMutLoanCurrent hα⟩
          · simp [hs, hα] at hpos
            obtain ⟨Q, r, hr, hp⟩ :=
              ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
                hpos rfl
            exact ⟨.loan :: Q, r, .virtualMutLoan rfl rfl hr, hp⟩
    | shrLoan ℓ α w =>
        simp only [Value.pendingCount] at hpos
        by_cases hα : α ∈ Alpha
        · exact ⟨[], _, .base rfl rfl, .shrLoan hα⟩
        · simp [hα] at hpos
          obtain ⟨Q, r, hr, hp⟩ :=
            ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
              hpos rfl
          exact ⟨.loan :: Q, r, .shrLoan rfl rfl hr, hp⟩
    | shrBorrow ℓ P α τ =>
        simp only [Value.pendingCount] at hpos
        by_cases hα : α ∈ Alpha
        · exact ⟨[], _, .base rfl rfl, .shrBorrow hα⟩
        · simp [hα] at hpos
    | box w =>
        simp only [Value.pendingCount] at hpos
        obtain ⟨Q, r, hr, hp⟩ :=
          ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hpos rfl
        exact ⟨.deref :: Q, r, .derefBox rfl rfl hr, hp⟩
    | bot inner τ =>
        cases inner with
        | none => simp [Value.pendingCount] at hpos
        | some w =>
            simp only [Value.pendingCount] at hpos
            obtain ⟨Q, r, hr, hp⟩ :=
              ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
                hpos rfl
            exact ⟨.bot :: Q, r, .bot rfl rfl hr, hp⟩

theorem Env.pendingCount_pos_read {Alpha : Finset Lifetime} {Ω : Env}
    (hpos : 0 < Ω.pendingCount Alpha) :
    ∃ π r, EnvRead Ω π r ∧ r.PendingHead Alpha := by
  cases Ω with
  | mk bindings =>
    unfold Env.pendingCount at hpos
    induction bindings with
    | nil => simp at hpos
    | cons p ps ih =>
        simp only [List.foldl_cons] at hpos
        by_cases hp : 0 < p.2.pendingCount Alpha
        · obtain ⟨Q, r, hr, hs⟩ := Value.pendingCount_pos_read hp
          exact ⟨⟨0, Q⟩, r, EnvRead.base (by
            simp [Env.lookup]) hr, hs⟩
        · have hp0 : p.2.pendingCount Alpha = 0 := Nat.eq_zero_of_not_pos hp
          simp [hp0] at hpos
          have htail : 0 < ({ bindings := ps } : Env).pendingCount Alpha := by
            exact hpos
          obtain ⟨π, r, hr, hs⟩ := ih htail
          exact ⟨⟨π.pos + 1, π.projs⟩, r, by
            cases hr with
            | base hlook hread =>
                exact EnvRead.base (by
                  simpa [Env.lookup] using hlook) hread,
            hs⟩

end BorrowCheck.LLBCA
