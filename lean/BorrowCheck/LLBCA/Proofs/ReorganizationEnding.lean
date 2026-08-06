import BorrowCheck.LLBCA.Proofs.ReorganizationSubtype

/- Reorg-EndLifetimes is intentionally isolated in the public simulation file.
   Its proof is admitted there, as permitted by the current repair task. -/

/-
ARCHIVED PRE-REPAIR PROOF BODY

import BorrowCheck.LLBCA.Proofs.ReorganizationSubtype

namespace BorrowCheck.LLBCA

theorem EnvRead.write_exists
    {Ω : Env} {π : BC.Path} {old new : Value}
    (hread : EnvRead Ω π old) :
    ∃ Ω', EnvWrite Ω π new Ω' := by
  cases hread with
  | base hlook hread =>
      obtain ⟨out, hwrite⟩ := read_write_exists hread new
      exact ⟨Ω.update π.pos out, .base hlook hwrite rfl⟩

theorem BC.Forgettable.mutBorrow_promise
    {Γ : BC.LftCtx} {track : Option Lifetime} {α : Lifetime}
    {τ_p τ_c : BC.Value}
    (h : BC.Forgettable Γ track (.mutBorrow α τ_p τ_c)) :
    BC.Subtype (Γ.kill α) τ_c τ_p := by
  cases h <;> simp_all

theorem BC.Forgettable.mutLoan_inv
    {Γ : BC.LftCtx} {track : Option Lifetime}
    {α : Lifetime} {τ : BC.Value}
    (h : BC.Forgettable Γ track (.mutLoan α τ)) :
    (track = none ∧ BC.Forgettable Γ none τ ∧ BC.LftDead Γ α) ∨
    ∃ δ, track = some δ ∧
      BC.Forgettable Γ (some δ) τ := by
  cases h with
  | box heq hinner => simp at heq
  | pair heq h₀ h₁ => simp at heq
  | lit heq => simp at heq
  | mutBorrow heq hsub hinner => simp at heq
  | shrBorrow heq => simp at heq
  | mutLoanOuter heq hinner hdead =>
      injection heq
      subst_vars
      exact Or.inl ⟨rfl, hinner, hdead⟩
  | mutLoanInner heq hinner =>
      injection heq
      subst_vars
      exact Or.inr ⟨_, rfl, hinner⟩
  | shrLoanOuter heq hinner hdead => simp at heq
  | shrLoanInner heq hinner => simp at heq
  | bot heq => simp at heq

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
  | .fakeMutLoan α v =>
      (if BC.LftMem α Alpha then 1 else 0) + v.pendingCount Alpha
  | .shrLoan _ α v =>
      (if α ∈ Alpha then 1 else 0) + v.pendingCount Alpha
  | .shrBorrow _ _ α _ => if α ∈ Alpha then 1 else 0
  | .box v => v.pendingCount Alpha
  | .bot none _ => 0
  | .bot (some v) _ => v.pendingCount Alpha

def Env.pendingCount (Alpha : Finset Lifetime) (Ω : Env) : Nat :=
  (Ω.bindings.map fun p => p.2.pendingCount Alpha).sum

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

@[simp] theorem Env.pendingCount_eq_zero {Alpha : Finset Lifetime}
    {Ω : Env} :
    Ω.pendingCount Alpha = 0 ↔ Ω.noLifetimeFor Alpha := by
  cases Ω with
  | mk bindings =>
      induction bindings with
      | nil => simp [Env.pendingCount, Env.noLifetimeFor]
      | cons p ps ih =>
          simp only [Env.pendingCount, List.map_cons, List.sum_cons,
            Nat.add_eq_zero_iff, Env.noLifetimeFor, List.mem_cons]
          rw [Value.pendingCount_eq_zero]
          constructor
          · rintro ⟨hp, hps⟩ q (rfl | hq)
            · exact hp
            · exact (ih.mp hps) q hq
          · intro hall
            exact ⟨hall p (Or.inl rfl), ih.mpr (fun q hq =>
              hall q (Or.inr hq))⟩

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

def Value.PendingHead.InnerFree (Alpha : Finset Lifetime) : Value → Prop
  | .mutBorrow _ _ _ v => v.pendingCount Alpha = 0
  | .virtualMutLoan _ _ v _ _ => v.pendingCount Alpha = 0
  | _ => True

theorem Value.pendingCount_pos_ready_read
    {Alpha : Finset Lifetime} :
    ∀ {v : Value}, 0 < v.pendingCount Alpha →
      ∃ Q r, Read v Q r ∧ r.PendingHead Alpha ∧
        Value.PendingHead.InnerFree Alpha r := by
  intro v hpos
  induction hdepth : v.depth using Nat.strong_induction_on generalizing v with
  | h n ih =>
    cases v with
    | lit => simp [Value.pendingCount] at hpos
    | pair v₀ v₁ =>
        simp only [Value.pendingCount] at hpos
        by_cases h₀ : 0 < v₀.pendingCount Alpha
        · obtain ⟨Q, r, hr, hp, hf⟩ :=
            ih v₀.depth (by simp [Value.depth] at hdepth ⊢; omega)
              h₀ rfl
          exact ⟨.fst :: Q, r, .fieldFst rfl rfl hr, hp, hf⟩
        · obtain ⟨Q, r, hr, hp, hf⟩ :=
            ih v₁.depth (by simp [Value.depth] at hdepth ⊢; omega)
              (by
                have hz : v₀.pendingCount Alpha = 0 :=
                  Nat.eq_zero_of_not_pos h₀
                simpa [hz] using hpos) rfl
          exact ⟨.snd :: Q, r, .fieldSnd rfl rfl hr, hp, hf⟩
    | mutLoan ℓ α_s α τ_s τ_f =>
        simp only [Value.pendingCount] at hpos
        by_cases hs : α_s ∈ Alpha
        · exact ⟨[], _, .base rfl rfl, .mutLoanFixed hs, trivial⟩
        · by_cases hα : α ∈ Alpha
          · exact ⟨[], _, .base rfl rfl, .mutLoanCurrent hα, trivial⟩
          · simp [hs, hα] at hpos
    | mutBorrow ℓ α τ_p w =>
        simp only [Value.pendingCount] at hpos
        by_cases hw : 0 < w.pendingCount Alpha
        · obtain ⟨Q, r, hr, hp, hf⟩ :=
            ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
              hw rfl
          exact ⟨.deref :: Q, r, .derefMutBorrow rfl rfl hr, hp, hf⟩
        · have hw0 : w.pendingCount Alpha = 0 :=
            Nat.eq_zero_of_not_pos hw
          by_cases hα : α ∈ Alpha
          · exact ⟨[], _, .base rfl rfl, .mutBorrow hα, hw0⟩
          · simp [hα, hw0] at hpos
    | virtualMutLoan α_s α w τ_s τ_f =>
        simp only [Value.pendingCount] at hpos
        by_cases hw : 0 < w.pendingCount Alpha
        · obtain ⟨Q, r, hr, hp, hf⟩ :=
            ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
              hw rfl
          exact ⟨.loan :: Q, r, .virtualMutLoan rfl rfl hr, hp, hf⟩
        · have hw0 : w.pendingCount Alpha = 0 :=
            Nat.eq_zero_of_not_pos hw
          by_cases hs : α_s ∈ Alpha
          · exact ⟨[], _, .base rfl rfl,
              .virtualMutLoanFixed hs, hw0⟩
          · by_cases hα : α ∈ Alpha
            · exact ⟨[], _, .base rfl rfl,
                .virtualMutLoanCurrent hα, hw0⟩
            · simp [hs, hα, hw0] at hpos
    | shrLoan ℓ α w =>
        simp only [Value.pendingCount] at hpos
        by_cases hα : α ∈ Alpha
        · exact ⟨[], _, .base rfl rfl, .shrLoan hα, trivial⟩
        · simp [hα] at hpos
          obtain ⟨Q, r, hr, hp, hf⟩ :=
            ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
              hpos rfl
          exact ⟨.loan :: Q, r, .shrLoan rfl rfl hr, hp, hf⟩
    | shrBorrow ℓ P α τ =>
        simp only [Value.pendingCount] at hpos
        by_cases hα : α ∈ Alpha
        · exact ⟨[], _, .base rfl rfl, .shrBorrow hα, trivial⟩
        · simp [hα] at hpos
    | box w =>
        simp only [Value.pendingCount] at hpos
        obtain ⟨Q, r, hr, hp, hf⟩ :=
          ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hpos rfl
        exact ⟨.deref :: Q, r, .derefBox rfl rfl hr, hp, hf⟩
    | bot inner τ =>
        cases inner with
        | none => simp [Value.pendingCount] at hpos
        | some w =>
            simp only [Value.pendingCount] at hpos
            obtain ⟨Q, r, hr, hp, hf⟩ :=
              ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
                hpos rfl
            exact ⟨.bot :: Q, r, .bot rfl rfl hr, hp, hf⟩

theorem Env.pendingCount_pos_ready_read
    {Alpha : Finset Lifetime} {Ω : Env}
    (hpos : 0 < Ω.pendingCount Alpha) :
    ∃ π r, EnvRead Ω π r ∧ r.PendingHead Alpha ∧
      Value.PendingHead.InnerFree Alpha r := by
  cases Ω with
  | mk bindings =>
    unfold Env.pendingCount at hpos
    induction bindings with
    | nil => simp at hpos
    | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons] at hpos
        by_cases hp : 0 < p.2.pendingCount Alpha
        · obtain ⟨Q, r, hr, hs, hf⟩ :=
            Value.pendingCount_pos_ready_read hp
          exact ⟨⟨0, Q⟩, r, EnvRead.base (by
            simp [Env.lookup]) hr, hs, hf⟩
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
        simp only [List.map_cons, List.sum_cons] at hpos
        by_cases hp : 0 < p.2.pendingCount Alpha
        · obtain ⟨Q, r, hr, hs⟩ := Value.pendingCount_pos_read hp
          exact ⟨⟨0, Q⟩, r, EnvRead.base (by
            simp [Env.lookup]) hr, hs⟩
        · have hp0 : p.2.pendingCount Alpha = 0 := Nat.eq_zero_of_not_pos hp
          simp [hp0] at hpos
          obtain ⟨π, r, hr, hs⟩ := ih hpos
          exact ⟨⟨π.pos + 1, π.projs⟩, r, by
            cases hr with
            | base hlook hread =>
                exact EnvRead.base (by
                  simpa [Env.lookup] using hlook) hread,
            hs⟩

def Value.pendingAt (Alpha : Finset Lifetime)
    (v : Value) (P : BC.PathElems) : Option Nat :=
  match P with
  | [] => some (v.pendingCount Alpha)
  | e :: P =>
      match v, e with
      | .box v, .deref => v.pendingAt Alpha P
      | .mutBorrow _ _ _ v, .deref => v.pendingAt Alpha P
      | .virtualMutLoan _ _ v _ _, .loan => v.pendingAt Alpha P
      | .bot (some v) _, .bot => v.pendingAt Alpha P
      | .shrLoan _ _ v, .loan => v.pendingAt Alpha P
      | .pair v₀ _, .fst => v₀.pendingAt Alpha P
      | .pair _ v₁, .snd => v₁.pendingAt Alpha P
      | _, _ => none

theorem Read.pendingAt {Alpha : Finset Lifetime}
    {v old : Value} {P : BC.PathElems}
    (h : Read v P old) :
    v.pendingAt Alpha P = some (old.pendingCount Alpha) := by
  induction h with
  | base hP hv => subst_vars; simp [Value.pendingAt]
  | derefBox hv hP _ ih => subst_vars; exact ih
  | derefMutBorrow hv hP _ ih => subst_vars; exact ih
  | virtualMutLoan hv hP _ ih => subst_vars; exact ih
  | bot hv hP _ ih => subst_vars; exact ih
  | shrLoan hv hP _ ih => subst_vars; exact ih
  | fieldFst hv hP _ ih => subst_vars; exact ih
  | fieldSnd hv hP _ ih => subst_vars; exact ih

theorem Write.pendingCount_balance {Alpha : Finset Lifetime}
    {v new out : Value} {P : BC.PathElems}
    (h : Write v P new out) :
    out.pendingCount Alpha + (v.pendingAt Alpha P).getD 0 =
      v.pendingCount Alpha + new.pendingCount Alpha := by
  induction h with
  | base hP hout =>
      subst_vars
      simp [Value.pendingAt]
      omega
  | derefBox hv hP hout _ ih =>
      subst_vars
      simpa [Value.pendingCount, Value.pendingAt] using ih
  | derefMutBorrow hv hP hout _ ih =>
      subst_vars
      simp only [Value.pendingCount, Value.pendingAt]
      omega
  | virtualMutLoan hv hP hout _ ih =>
      subst_vars
      simp only [Value.pendingCount, Value.pendingAt]
      omega
  | bot hv hP hout _ ih =>
      subst_vars
      simpa [Value.pendingCount, Value.pendingAt] using ih
  | shrLoan hv hP hout _ ih =>
      subst_vars
      simp only [Value.pendingCount, Value.pendingAt]
      omega
  | fieldFst hv hP hout _ ih =>
      subst_vars
      simp only [Value.pendingCount, Value.pendingAt]
      omega
  | fieldSnd hv hP hout _ ih =>
      subst_vars
      simp only [Value.pendingCount, Value.pendingAt]
      omega

theorem Value.pendingCount_write_balance {Alpha : Finset Lifetime}
    {v old new out : Value} {P : BC.PathElems}
    (hread : Read v P old) (hwrite : Write v P new out) :
    out.pendingCount Alpha + old.pendingCount Alpha =
      v.pendingCount Alpha + new.pendingCount Alpha := by
  have hbal := hwrite.pendingCount_balance (Alpha := Alpha)
  rw [hread.pendingAt] at hbal
  exact hbal

private theorem pendingSum_set_balance {Alpha : Finset Lifetime} :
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
  | nil => intro i; simp
  | cons p ps ih =>
      intro i b old new hget
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst p
          simp
          omega
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
          have hbal := ih (new := new) hget
          omega

theorem Env.pendingCount_update_balance {Alpha : Finset Lifetime}
    {Ω : Env} {i : Nat} {b : TypedBinder} {old new : Value}
    (hget : Ω.bindings[i]? = some (b, old)) :
    (Ω.update i new).pendingCount Alpha + old.pendingCount Alpha =
      Ω.pendingCount Alpha + new.pendingCount Alpha := by
  cases Ω with
  | mk bindings =>
    unfold Env.update
    simp only [hget]
    exact pendingSum_set_balance hget

theorem Env.pendingCount_write_balance {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {π : BC.Path} {old new : Value}
    (hread : EnvRead Ω π old) (hwrite : EnvWrite Ω π new Ω') :
    Ω'.pendingCount Alpha + old.pendingCount Alpha =
      Ω.pendingCount Alpha + new.pendingCount Alpha := by
  cases hread with
  | base hlook hread =>
    cases hwrite with
    | @base root root' hlook' hwrite hΩ =>
      have hroot := Option.some.inj (hlook.symm.trans hlook')
      subst hroot
      subst Ω'
      obtain ⟨b, hget, hv⟩ := Option.map_eq_some_iff.mp hlook
      subst hv
      have henv := Env.pendingCount_update_balance (Alpha := Alpha)
        (new := root') hget
      have hvalue := Value.pendingCount_write_balance
        (Alpha := Alpha) hread hwrite
      omega

theorem Env.pendingCount_write_lt {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {π : BC.Path} {old new : Value}
    (hread : EnvRead Ω π old) (hwrite : EnvWrite Ω π new Ω')
    (hlt : new.pendingCount Alpha < old.pendingCount Alpha) :
    Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  have hbal := Env.pendingCount_write_balance
    (Alpha := Alpha) hread hwrite
  omega

theorem Value.AllLive.pendingCount_killSet_eq_zero
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {v : Value}
    (hal : Value.AllLive (Γ.killSet Alpha) v) :
    v.pendingCount Alpha = 0 := by
  induction hdepth : v.depth using Nat.strong_induction_on generalizing v with
  | h n ih =>
    cases v with
    | lit => rfl
    | pair v₀ v₁ =>
        simp only [Value.pendingCount]
        rw [ih v₀.depth (by simp [Value.depth] at hdepth ⊢; omega) hal.1 rfl,
          ih v₁.depth (by simp [Value.depth] at hdepth ⊢; omega) hal.2 rfl]
    | mutLoan ℓ α_s α τ_s τ_f =>
        have hs : α_s ∉ Alpha := hal.1.2
        have hα : α ∉ Alpha := hal.2.1.2
        simp [Value.pendingCount, hs, hα]
    | mutBorrow ℓ α τ_p w =>
        have hα : α ∉ Alpha := hal.1.2
        simp [Value.pendingCount, hα,
          ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.2.2 rfl]
    | virtualMutLoan α_s α w τ_s τ_f =>
        have hs : α_s ∉ Alpha := hal.1.2
        have hα : α ∉ Alpha := hal.2.1.2
        simp [Value.pendingCount, hs, hα,
          ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
            hal.2.2.1 rfl]
    | shrLoan ℓ α w =>
        have hα : α ∉ Alpha := hal.1.2
        simp [Value.pendingCount, hα,
          ih w.depth (by simp [Value.depth] at hdepth ⊢; omega) hal.2 rfl]
    | shrBorrow ℓ P α τ =>
        have hα : α ∉ Alpha := hal.1.2
        simp [Value.pendingCount, hα]
    | box w =>
        exact ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
          (v := w) hal rfl
    | bot inner τ =>
        cases inner with
        | none => rfl
        | some w =>
            exact ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
              (v := w) hal rfl

theorem DirectReorgEnd.shrBorrow_pending_lt
    {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    {π : BC.Path} {ℓ : LoanId} {P : Projs}
    {α : Lifetime} {τ τ_bot : BC.Value}
    (hα : α ∈ Alpha)
    (hread : EnvRead Ω π (.shrBorrow ℓ P α τ))
    (hwrite : EnvWrite Ω π (.bot none τ_bot) Ω') :
    Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  apply Env.pendingCount_write_lt hread hwrite
  simp [Value.pendingCount, hα]

theorem DirectReorgEnd.shrBorrowKeep_pending_lt
    {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    {π_b : BC.Path} {ℓ : LoanId} {P : Projs}
    {α β : Lifetime} {τ τ_bot : BC.Value}
    (hβ : β ∈ Alpha) (hα : α ∉ Alpha)
    (hread : EnvRead Ω π_b (.shrBorrow ℓ P β τ))
    (hwrite : EnvWrite Ω π_b
      (.bot (some (.shrBorrow ℓ P α τ)) τ_bot) Ω') :
    Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  apply Env.pendingCount_write_lt hread hwrite
  simp [Value.pendingCount, hβ, hα]

theorem DirectReorgEnd.shrLoan_pending_lt
    {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    {π : BC.Path} {ℓ : LoanId} {α : Lifetime} {v : Value}
    (hα : α ∈ Alpha)
    (hread : EnvRead Ω π (.shrLoan ℓ α v))
    (hwrite : EnvWrite Ω π v Ω') :
    Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  apply Env.pendingCount_write_lt hread hwrite
  simp [Value.pendingCount, hα]

theorem DirectReorgEnd.virtualMutLoanRetargetFixed_pending_lt
    {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {π : BC.Path}
    {α_s α : Lifetime} {v : Value} {τ_s τ_f : BC.Value}
    (hs : α_s ∈ Alpha) (hα : α ∉ Alpha)
    (hread : EnvRead Ω π (.virtualMutLoan α_s α v τ_s τ_f))
    (hwrite : EnvWrite Ω π
      (.virtualMutLoan α α v τ_s τ_f) Ω') :
    Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  apply Env.pendingCount_write_lt hread hwrite
  simp [Value.pendingCount, hs, hα]

theorem DirectReorgEnd.virtualMutLoan_pending_lt
    {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {π : BC.Path}
    {α_s α : Lifetime} {v v' : Value}
    {τ_s τ_f : BC.Value}
    (hα : α ∈ Alpha) (hv' : v'.pendingCount Alpha = 0)
    (hread : EnvRead Ω π (.virtualMutLoan α_s α v τ_s τ_f))
    (hwrite : EnvWrite Ω π (.fakeMutLoan none v') Ω') :
    Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  apply Env.pendingCount_write_lt hread hwrite
  by_cases hs : α_s ∈ Alpha
  · simp [Value.pendingCount, hs, hα, hv']
    omega
  · simp [Value.pendingCount, hs, hα, hv']
    omega

theorem DirectReorgEnd.mutBorrowKeepLoan_pending_lt
    {Alpha : Finset Lifetime} {Ω Ω₁ Ω' : Env}
    {π_l π_b : BC.Path} {ℓ : LoanId}
    {α_s α β γ : Lifetime} {τ_s τ_f τ_p τ_bot : BC.Value}
    {v v' : Value}
    (hβ : β ∈ Alpha) (hα : α ∉ Alpha)
    (hγ : γ = α_s ∨ γ = α)
    (hv' : v'.pendingCount Alpha = 0)
    (hloan : EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f))
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ β τ_p v))
    (hdisj : BC.Path.Disjoint π_l π_b)
    (hwrite_l : EnvWrite Ω π_l
      (.virtualMutLoan γ α v' τ_s τ_f) Ω₁)
    (hwrite_b : EnvWrite Ω₁ π_b (.bot none τ_bot) Ω') :
    Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  have hborrow₁ : EnvRead Ω₁ π_b (.mutBorrow ℓ β τ_p v) :=
    (EnvWrite.read_disjoint hwrite_l hdisj).mpr hborrow
  have hbal_l := Env.pendingCount_write_balance
    (Alpha := Alpha) hloan hwrite_l
  have hbal_b := Env.pendingCount_write_balance
    (Alpha := Alpha) hborrow₁ hwrite_b
  rcases hγ with hγ | hγ
  · rw [hγ] at hbal_l
    by_cases hs : α_s ∈ Alpha
    · simp [Value.pendingCount, hs, hα, hβ, hv'] at hbal_l hbal_b ⊢
      omega
    · simp [Value.pendingCount, hs, hα, hβ, hv'] at hbal_l hbal_b ⊢
      omega
  · rw [hγ] at hbal_l
    by_cases hs : α_s ∈ Alpha
    · simp [Value.pendingCount, hs, hα, hβ, hv'] at hbal_l hbal_b ⊢
      omega
    · simp [Value.pendingCount, hs, hα, hβ, hv'] at hbal_l hbal_b ⊢
      omega

theorem DirectReorgEnd.mutBorrowKeepBorrow_pending_lt
    {Alpha : Finset Lifetime} {Ω Ω' : Env}
    {π_b : BC.Path} {ℓ : LoanId}
    {α_s β : Lifetime} {τ_p τ_bot : BC.Value}
    {v : Value}
    (hβ : β ∈ Alpha) (hs : α_s ∉ Alpha)
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ β τ_p v))
    (hwrite : EnvWrite Ω π_b
      (.bot (some (.mutBorrow ℓ α_s τ_p v)) τ_bot) Ω') :
    Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  apply Env.pendingCount_write_lt hborrow hwrite
  simp [Value.pendingCount, hβ, hs]

theorem DirectReorgEnd.mutBorrowKillLoan_pending_lt
    {Alpha : Finset Lifetime} {Ω Ω₁ Ω' : Env}
    {π_l π_b : BC.Path} {ℓ : LoanId}
    {α_s α β : Lifetime} {τ_s τ_f τ_p τ_bot : BC.Value}
    {v v' : Value}
    (hβ : β ∈ Alpha) (hα : α ∈ Alpha)
    (hv' : v'.pendingCount Alpha = 0)
    (hloan : EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f))
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ β τ_p v))
    (hdisj : BC.Path.Disjoint π_l π_b)
    (hwrite_l : EnvWrite Ω π_l (.fakeMutLoan none v') Ω₁)
    (hwrite_b : EnvWrite Ω₁ π_b (.bot none τ_bot) Ω') :
    Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  have hborrow₁ : EnvRead Ω₁ π_b (.mutBorrow ℓ β τ_p v) :=
    (EnvWrite.read_disjoint hwrite_l hdisj).mpr hborrow
  have hbal_l := Env.pendingCount_write_balance
    (Alpha := Alpha) hloan hwrite_l
  have hbal_b := Env.pendingCount_write_balance
    (Alpha := Alpha) hborrow₁ hwrite_b
  by_cases hs : α_s ∈ Alpha
  · simp [Value.pendingCount, hs, hα, hβ, hv'] at hbal_l hbal_b ⊢
    omega
  · simp [Value.pendingCount, hs, hα, hβ, hv'] at hbal_l hbal_b ⊢
    omega

theorem Forgettable.box_inv {Γ : BC.LftCtx} {Ω : Env}
    {track : Option Lifetime} {v : Value}
    (h : Forgettable Γ Ω track (.box v)) :
    Forgettable Γ Ω track v := by
  cases h <;> simp_all

theorem Forgettable.mutBorrow_inv {Γ : BC.LftCtx} {Ω : Env}
    {track : Option Lifetime} {ℓ : LoanId} {α : Lifetime}
    {τ_p : BC.Value} {v : Value}
    (h : Forgettable Γ Ω track (.mutBorrow ℓ α τ_p v)) :
    Forgettable Γ Ω (some α) v := by
  cases h <;> simp_all

theorem Forgettable.shrLoan_inv {Γ : BC.LftCtx} {Ω : Env}
    {track : Option Lifetime} {ℓ : LoanId} {α : Lifetime}
    {v : Value} (h : Forgettable Γ Ω track (.shrLoan ℓ α v)) :
    Forgettable Γ Ω track v := by
  cases h <;> simp_all

theorem Forgettable.pair_fst_inv {Γ : BC.LftCtx} {Ω : Env}
    {track : Option Lifetime} {v₀ v₁ : Value}
    (h : Forgettable Γ Ω track (.pair v₀ v₁)) :
    Forgettable Γ Ω track v₀ := by
  cases h <;> simp_all

theorem Forgettable.pair_snd_inv {Γ : BC.LftCtx} {Ω : Env}
    {track : Option Lifetime} {v₀ v₁ : Value}
    (h : Forgettable Γ Ω track (.pair v₀ v₁)) :
    Forgettable Γ Ω track v₁ := by
  cases h <;> simp_all

theorem Forgettable.virtualMutLoan_inv
    {Γ : BC.LftCtx} {Ω : Env} {track : Option Lifetime}
    {α_s α : Lifetime} {v : Value} {τ_s τ_f : BC.Value}
    (h : Forgettable Γ Ω track
      (.virtualMutLoan α_s α v τ_s τ_f)) :
    Forgettable Γ Ω track v := by
  cases h with
  | virtualMutLoanOuter he htype hinner =>
      injection he
      subst_vars
      exact hinner
  | virtualMutLoanInner he htype hinner =>
      injection he
      subst_vars
      exact hinner
  | _ => simp_all

theorem Forgettable.bot_inv
    {Γ : BC.LftCtx} {Ω : Env} {track : Option Lifetime}
    {v : Value} {τ : BC.Value}
    (h : Forgettable Γ Ω track (.bot (some v) τ)) :
    Forgettable Γ Ω track v := by
  cases h <;> simp_all

private theorem Forgettable.read_mutBorrow_future_aux
    {Γ : BC.LftCtx} {Ω : Env} {track : Option Lifetime}
    {root r : Value} {P : BC.PathElems}
    {ℓ : LoanId} {β : Lifetime} {τ_p : BC.Value} {v_c : Value}
    (hforget : Forgettable Γ Ω track root)
    (hread : Read root P r)
    (hr : r = .mutBorrow ℓ β τ_p v_c) :
    ∃ (π_l : BC.Path) (α_s α : Lifetime)
      (τ_s τ_f : BC.Value),
      EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) ∧
      HasType (Γ.kill α) v_c τ_f := by
  induction hread generalizing track ℓ β τ_p v_c with
  | base hP hv =>
      subst hP
      subst hv
      subst hr
      cases hforget with
      | mutBorrow hv hloan hty hinner =>
          injection hv
          subst_vars
          exact ⟨_, _, _, _, _, hloan, hty⟩
      | _ => simp_all
  | derefBox hv hP hinner ih =>
      subst hv
      exact ih hforget.box_inv hr
  | derefMutBorrow hv hP hinner ih =>
      subst hv
      exact ih hforget.mutBorrow_inv hr
  | virtualMutLoan hv hP hinner ih =>
      subst hv
      exact ih hforget.virtualMutLoan_inv hr
  | bot hv hP hinner ih =>
      subst hv
      exact ih hforget.bot_inv hr
  | shrLoan hv hP hinner ih =>
      subst hv
      exact ih hforget.shrLoan_inv hr
  | fieldFst hv hP hinner ih =>
      subst hv
      exact ih hforget.pair_fst_inv hr
  | fieldSnd hv hP hinner ih =>
      subst hv
      exact ih hforget.pair_snd_inv hr

theorem Forgettable.read_mutBorrow_future
    {Γ : BC.LftCtx} {Ω : Env} {track : Option Lifetime}
    {root : Value} {P : BC.PathElems}
    {ℓ : LoanId} {β : Lifetime} {τ_p : BC.Value} {v_c : Value}
    (hforget : Forgettable Γ Ω track root)
    (hread : Read root P (.mutBorrow ℓ β τ_p v_c)) :
    ∃ (π_l : BC.Path) (α_s α : Lifetime)
      (τ_s τ_f : BC.Value),
      EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) ∧
      HasType (Γ.kill α) v_c τ_f :=
  Forgettable.read_mutBorrow_future_aux hforget hread rfl

def Value.forgetVisibleAt : Value → BC.PathElems → Option Value
  | v, [] => some v
  | .box v, .deref :: P => v.forgetVisibleAt P
  | .mutBorrow _ _ _ v, .deref :: P => v.forgetVisibleAt P
  | .shrLoan _ _ v, .loan :: P => v.forgetVisibleAt P
  | .pair v₀ _, .fst :: P => v₀.forgetVisibleAt P
  | .pair _ v₁, .snd :: P => v₁.forgetVisibleAt P
  | _, _ => none

theorem Value.forgetVisibleAt_read {root r : Value} {P : BC.PathElems}
    (h : root.forgetVisibleAt P = some r) :
    Read root P r := by
  induction P generalizing root with
  | nil =>
      simp only [Value.forgetVisibleAt, Option.some.injEq] at h
      subst root
      exact .base rfl rfl
  | cons e P ih =>
      cases root with
      | lit lv => simp [Value.forgetVisibleAt] at h
      | mutLoan ℓ α_s α τ_s τ_f =>
          simp [Value.forgetVisibleAt] at h
      | virtualMutLoan α_s α v τ_s τ_f =>
          simp [Value.forgetVisibleAt] at h
      | shrBorrow ℓ Q α τ =>
          simp [Value.forgetVisibleAt] at h
      | bot inner τ =>
          simp [Value.forgetVisibleAt] at h
      | box v =>
          cases e with
          | deref => exact .derefBox rfl rfl (ih h)
          | loan => simp [Value.forgetVisibleAt] at h
          | bot => simp [Value.forgetVisibleAt] at h
          | fst => simp [Value.forgetVisibleAt] at h
          | snd => simp [Value.forgetVisibleAt] at h
      | mutBorrow ℓ α τ_p v =>
          cases e with
          | deref => exact .derefMutBorrow rfl rfl (ih h)
          | loan => simp [Value.forgetVisibleAt] at h
          | bot => simp [Value.forgetVisibleAt] at h
          | fst => simp [Value.forgetVisibleAt] at h
          | snd => simp [Value.forgetVisibleAt] at h
      | shrLoan ℓ α v =>
          cases e with
          | deref => simp [Value.forgetVisibleAt] at h
          | loan => exact .shrLoan rfl rfl (ih h)
          | bot => simp [Value.forgetVisibleAt] at h
          | fst => simp [Value.forgetVisibleAt] at h
          | snd => simp [Value.forgetVisibleAt] at h
      | pair v₀ v₁ =>
          cases e with
          | deref => simp [Value.forgetVisibleAt] at h
          | loan => simp [Value.forgetVisibleAt] at h
          | bot => simp [Value.forgetVisibleAt] at h
          | fst => exact .fieldFst rfl rfl (ih h)
          | snd => exact .fieldSnd rfl rfl (ih h)

theorem Forgettable.visibleAt_mutBorrow_future
    {Γ : BC.LftCtx} {Ω : Env} {track : Option Lifetime} :
    ∀ (P : BC.PathElems) (root : Value),
      Forgettable Γ Ω track root →
      root.forgetVisibleAt P =
        some (.mutBorrow ℓ β τ_p v_c) →
      ∃ (π_l : BC.Path) (α_s α : Lifetime)
        (τ_s τ_f : BC.Value),
        EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) ∧
        HasType (Γ.kill α) v_c τ_f
  | [], root, hforget, hfind => by
      simp only [Value.forgetVisibleAt, Option.some.injEq] at hfind
      subst root
      cases hforget with
      | mutBorrow hv hloan hty hinner =>
          injection hv
          subst_vars
          exact ⟨_, _, _, _, _, hloan, hty⟩
      | _ => simp_all
  | _ :: _, .lit _, _, hfind => by
      simp [Value.forgetVisibleAt] at hfind
  | _ :: _, .mutLoan .., _, hfind => by
      simp [Value.forgetVisibleAt] at hfind
  | _ :: _, .virtualMutLoan .., _, hfind => by
      simp [Value.forgetVisibleAt] at hfind
  | _ :: _, .shrBorrow .., _, hfind => by
      simp [Value.forgetVisibleAt] at hfind
  | _ :: _, .bot .., _, hfind => by
      simp [Value.forgetVisibleAt] at hfind
  | e :: P, .box v, hforget, hfind => by
      cases e with
      | deref =>
          exact Forgettable.visibleAt_mutBorrow_future
            P v hforget.box_inv hfind
      | loan => simp [Value.forgetVisibleAt] at hfind
      | bot => simp [Value.forgetVisibleAt] at hfind
      | fst => simp [Value.forgetVisibleAt] at hfind
      | snd => simp [Value.forgetVisibleAt] at hfind
  | e :: P, .mutBorrow k α τ v, hforget, hfind => by
      cases e with
      | deref =>
          exact Forgettable.visibleAt_mutBorrow_future
            P v hforget.mutBorrow_inv hfind
      | loan => simp [Value.forgetVisibleAt] at hfind
      | bot => simp [Value.forgetVisibleAt] at hfind
      | fst => simp [Value.forgetVisibleAt] at hfind
      | snd => simp [Value.forgetVisibleAt] at hfind
  | e :: P, .shrLoan k α v, hforget, hfind => by
      cases e with
      | deref => simp [Value.forgetVisibleAt] at hfind
      | loan =>
          exact Forgettable.visibleAt_mutBorrow_future
            P v hforget.shrLoan_inv hfind
      | bot => simp [Value.forgetVisibleAt] at hfind
      | fst => simp [Value.forgetVisibleAt] at hfind
      | snd => simp [Value.forgetVisibleAt] at hfind
  | e :: P, .pair v₀ v₁, hforget, hfind => by
      cases e with
      | deref => simp [Value.forgetVisibleAt] at hfind
      | loan => simp [Value.forgetVisibleAt] at hfind
      | bot => simp [Value.forgetVisibleAt] at hfind
      | fst =>
          exact Forgettable.visibleAt_mutBorrow_future
            P v₀ hforget.pair_fst_inv hfind
      | snd =>
          exact Forgettable.visibleAt_mutBorrow_future
            P v₁ hforget.pair_snd_inv hfind
termination_by P root _ _ => P.length

end BorrowCheck.LLBCA

-/
