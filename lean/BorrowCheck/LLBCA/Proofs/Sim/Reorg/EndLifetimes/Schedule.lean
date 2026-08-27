import BorrowCheck.BC.Proofs.EndableSubst
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HardStep
import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture

namespace BorrowCheck.LLBCA

mutual
noncomputable def Value.hardCount
    (Alpha : Finset Lifetime) : Value → Nat
  | .lit _ => 0
  | .var _ v => v.hardCount Alpha
  | .tuple vs => Values.hardCount Alpha vs
  | .mutLoan _ _ α₀ α _ _ =>
      (if α₀ ∈ Alpha then 1 else 0) +
      (if α ∈ Alpha then 1 else 0)
  | .mutBorrow _ α₀ _ _ v =>
      (if α₀ ∈ Alpha then 1 else 0) +
      v.hardCount Alpha
  | .deadMutBorrow _ _ _ none => 0
  | .deadMutBorrow _ _ _ (some v) => v.hardCount Alpha
  | .cyclicMutLoan _ _ α _ _ =>
      if BC.LftMem α Alpha then 1 else 0
  | .cyclicMutBorrow _ _ _ _ v => v.hardCount Alpha
  | .virtualMutLoan α₀ α v _ _ =>
      (if α₀ ∈ Alpha then 1 else 0) +
      (if α ∈ Alpha then 1 else 0) +
      v.hardCount Alpha
  | .fakeMutLoan _ v => v.hardCount Alpha
  | .shrLoan _ _ v => v.hardCount Alpha
  | .shrBorrow _ _ α₀ _ _ _ =>
      if α₀ ∈ Alpha then 1 else 0
  | .deadShrBorrow _ _ none => 0
  | .deadShrBorrow _ _ (some v) => v.hardCount Alpha
  | .box v => v.hardCount Alpha
  | .adt _ _ _ _ _ vs => Values.hardCount Alpha vs
  | .bot none _ => 0
  | .bot (some v) _ => v.hardCount Alpha

noncomputable def Values.hardCount
    (Alpha : Finset Lifetime) : List Value → Nat
  | [] => 0
  | v :: vs => v.hardCount Alpha + Values.hardCount Alpha vs
end

noncomputable def Env.hardCount
    (Alpha : Finset Lifetime) (Ω : Env) : Nat :=
  (Ω.bindings.map fun p => p.2.hardCount Alpha).sum

private theorem Values.hardCount_pos
    {Alpha : Finset Lifetime} {vs : List Value}
    (hpos : 0 < Values.hardCount Alpha vs) :
    ∃ i, ∃ hi : i < vs.length, 0 < vs[i].hardCount Alpha := by
  induction vs with
  | nil => simp [Values.hardCount] at hpos
  | cons head tail ih =>
      simp only [Values.hardCount] at hpos
      by_cases hhead : 0 < head.hardCount Alpha
      · exact ⟨0, by simp, by simpa using hhead⟩
      · have htail : 0 < Values.hardCount Alpha tail := by omega
        obtain ⟨i, hi, hcomponent⟩ := ih htail
        exact ⟨i + 1, by simpa using hi, by
          simpa only [List.getElem_cons_succ] using hcomponent⟩

private theorem Values.hardCount_eq_zero_iff
    {Alpha : Finset Lifetime} {vs : List Value} :
    Values.hardCount Alpha vs = 0 ↔
      ∀ i (hi : i < vs.length), vs[i].hardCount Alpha = 0 := by
  induction vs with
  | nil =>
      simp [Values.hardCount]
  | cons head tail ih =>
      simp only [Values.hardCount, Nat.add_eq_zero_iff]
      constructor
      · rintro ⟨hhead, htail⟩ i hi
        cases i with
        | zero => exact hhead
        | succ i =>
            rw [List.getElem_cons_succ]
            exact ih.mp htail i (by simpa using hi)
      · intro hall
        constructor
        · exact hall 0 (by simp)
        · apply ih.mpr
          intro i hi
          have hsucc := hall (i + 1) (by simpa using hi)
          rw [List.getElem_cons_succ] at hsucc
          exact hsucc

private theorem Values.noHardPending_iff
    {Alpha : Finset Lifetime} {vs : List Value} :
    Values.NoHardPending Alpha vs ↔
      ∀ i (hi : i < vs.length), vs[i].NoHardPending Alpha := by
  induction vs with
  | nil =>
      simp [Values.NoHardPending]
  | cons head tail ih =>
      constructor
      · intro h i hi
        cases i with
        | zero => exact h.1
        | succ i =>
            rw [List.getElem_cons_succ]
            exact ih.mp h.2 i (by simpa using hi)
      · intro hall
        constructor
        · exact hall 0 (by simp)
        · apply ih.mpr
          intro i hi
          have hsucc := hall (i + 1) (by simpa using hi)
          rw [List.getElem_cons_succ] at hsucc
          exact hsucc

@[simp] theorem Value.hardCount_eq_zero
    {Alpha : Finset Lifetime} :
    ∀ {v : Value},
      v.hardCount Alpha = 0 ↔ v.NoHardPending Alpha := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit =>
        simp [Value.hardCount, Value.NoHardPending]
    | var name inner =>
        simpa [Value.hardCount, Value.NoHardPending] using
          ih (sizeOf inner) (by
            simp at hsize ⊢
            omega) rfl
    | tuple vs =>
        change Values.hardCount Alpha vs = 0 ↔
          Values.NoHardPending Alpha vs
        rw [Values.hardCount_eq_zero_iff,
          Values.noHardPending_iff]
        constructor
        · intro hzero i hi
          exact (ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) rfl).mp (hzero i hi)
        · intro hnone i hi
          exact (ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) rfl).mpr (hnone i hi)
    | mutLoan vis ℓ α₀ α τ_f τs =>
        by_cases hα₀ : α₀ ∈ Alpha
        · simp [Value.hardCount, Value.NoHardPending, hα₀]
        · by_cases hα : α ∈ Alpha
          · simp [Value.hardCount, Value.NoHardPending,
              hα₀, hα]
          · simp [Value.hardCount, Value.NoHardPending,
              hα₀, hα]
    | mutBorrow ℓ α₀ α τ_p w =>
        have hi := ih (sizeOf w) (by
          simp at hsize ⊢
          omega) rfl
        by_cases hα₀ : α₀ ∈ Alpha
        · simp [Value.hardCount, Value.NoHardPending, hα₀]
        · simp [Value.hardCount, Value.NoHardPending,
            hα₀, hi]
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none =>
            simp [Value.hardCount, Value.NoHardPending]
        | some w =>
            simpa [Value.hardCount, Value.NoHardPending] using
              ih (sizeOf w) (by
                simp at hsize ⊢
                omega) rfl
    | cyclicMutLoan vis ℓ α τ_f τs =>
        by_cases hα : BC.LftMem α Alpha
        · simp [Value.hardCount, Value.NoHardPending, hα]
        · simp [Value.hardCount, Value.NoHardPending, hα]
    | cyclicMutBorrow ℓ β τ_p τ_c w =>
        simpa [Value.hardCount, Value.NoHardPending] using
          ih (sizeOf w) (by
            simp at hsize ⊢
            omega) rfl
    | virtualMutLoan α₀ α w τ_f τs =>
        have hi := ih (sizeOf w) (by
          simp at hsize ⊢
          omega) rfl
        by_cases hα₀ : α₀ ∈ Alpha
        · simp [Value.hardCount, Value.NoHardPending, hα₀]
        · by_cases hα : α ∈ Alpha
          · simp [Value.hardCount, Value.NoHardPending,
              hα₀, hα]
          · simp [Value.hardCount, Value.NoHardPending,
              hα₀, hα, hi]
    | fakeMutLoan α w
    | shrLoan _ α w
    | box w =>
        simpa [Value.hardCount, Value.NoHardPending] using
          ih (sizeOf w) (by
            simp at hsize ⊢
            omega) rfl
    | shrBorrow ℓ P α₀ τ₀ α τ =>
        by_cases hα₀ : α₀ ∈ Alpha
        · simp [Value.hardCount, Value.NoHardPending, hα₀]
        · simp [Value.hardCount, Value.NoHardPending, hα₀]
    | deadShrBorrow α τ inner =>
        cases inner with
        | none =>
            simp [Value.hardCount, Value.NoHardPending]
        | some w =>
            simpa [Value.hardCount, Value.NoHardPending] using
              ih (sizeOf w) (by
                simp at hsize ⊢
                omega) rfl
    | bot inner τ =>
        cases inner with
        | none =>
            simp [Value.hardCount, Value.NoHardPending]
        | some w =>
            simpa [Value.hardCount, Value.NoHardPending] using
              ih (sizeOf w) (by
                simp at hsize ⊢
                omega) rfl
    | adt T n? cons αs τs vs =>
        change Values.hardCount Alpha vs = 0 ↔
          Values.NoHardPending Alpha vs
        rw [Values.hardCount_eq_zero_iff,
          Values.noHardPending_iff]
        constructor
        · intro hzero i hi
          exact (ih (sizeOf vs[i]) (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp at hsize
            omega) rfl).mp (hzero i hi)
        · intro hnone i hi
          exact (ih (sizeOf vs[i]) (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp at hsize
            omega) rfl).mpr (hnone i hi)

@[simp] theorem Env.hardCount_eq_zero
    {Alpha : Finset Lifetime} {Ω : Env} :
    Ω.hardCount Alpha = 0 ↔ Ω.AllNoHard Alpha := by
  cases Ω with
  | mk bindings =>
      induction bindings with
      | nil =>
          simp [Env.hardCount, Env.AllNoHard]
      | cons p ps ih =>
          simp only [Env.hardCount, List.map_cons,
            List.sum_cons, Nat.add_eq_zero_iff,
            Env.AllNoHard, List.mem_cons]
          rw [Value.hardCount_eq_zero]
          constructor
          · rintro ⟨hp, hps⟩ q (rfl | hq)
            · exact hp
            · exact (ih.mp hps) q hq
          · intro hall
            exact ⟨hall p (Or.inl rfl),
              ih.mpr (fun q hq => hall q (Or.inr hq))⟩

inductive Value.HardHead
    (Alpha : Finset Lifetime) (target : Value) : Prop where
  | mutLoanFixed :
      target = .mutLoan vis ℓ α₀ α τ_f τs →
      α₀ ∈ Alpha → HardHead Alpha target
  | mutLoanCurrent :
      target = .mutLoan vis ℓ α₀ α τ_f τs →
      α ∈ Alpha → HardHead Alpha target
  | mutBorrow :
      target = .mutBorrow ℓ α₀ α τ_p v →
      α₀ ∈ Alpha → HardHead Alpha target
  | virtualMutLoanFixed :
      target = .virtualMutLoan α₀ α v τ_f τs →
      α₀ ∈ Alpha → HardHead Alpha target
  | virtualMutLoanCurrent :
      target = .virtualMutLoan α₀ α v τ_f τs →
      α ∈ Alpha → HardHead Alpha target
  | shrBorrow :
      target = .shrBorrow ℓ P α₀ τ₀ α τ →
      α₀ ∈ Alpha → HardHead Alpha target
  /-- A cyclic mutable loan carries no initial lifetime, so the only pending
      obligation it can hold is its own current lifetime. -/
  | cyclicMutLoan :
      target = .cyclicMutLoan vis ℓ α τ_f τs →
      BC.LftMem α Alpha → HardHead Alpha target

def Value.HardHead.InnerNoHard
    (Alpha : Finset Lifetime) : Value → Prop
  | .mutBorrow _ _ _ _ v => v.NoHardPending Alpha
  | .virtualMutLoan _ _ v _ _ => v.NoHardPending Alpha
  | _ => True

theorem Value.hardCount_pos_ready_read
    {Alpha : Finset Lifetime} :
    ∀ {v : Value}, 0 < v.hardCount Alpha →
      ∃ Q r, Read v Q r ∧ r.HardHead Alpha ∧
        Value.HardHead.InnerNoHard Alpha r := by
  intro v hpos
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit =>
        simp [Value.hardCount] at hpos
    | var name inner =>
        simp only [Value.hardCount] at hpos
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf inner) (by
            simp only [Value.var.sizeOf_spec] at hsize
            omega) hpos rfl
        exact ⟨.var :: Q, r, .var rfl rfl hr, hh, hf⟩
    | tuple vs =>
        simp only [Value.hardCount] at hpos
        obtain ⟨i, hi, hcomponent⟩ :=
          Values.hardCount_pos hpos
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) hcomponent rfl
        exact ⟨.field i :: Q, r,
          .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr,
          hh, hf⟩
    | mutLoan vis ℓ α₀ α τ_f τs =>
        simp only [Value.hardCount] at hpos
        by_cases hα₀ : α₀ ∈ Alpha
        · exact ⟨[], _, .base rfl rfl,
            .mutLoanFixed rfl hα₀, trivial⟩
        · have hα : α ∈ Alpha := by
            by_contra hα
            simp [hα₀, hα] at hpos
          exact ⟨[], _, .base rfl rfl,
            .mutLoanCurrent rfl hα, trivial⟩
    | mutBorrow ℓ α₀ α τ_p w =>
        simp only [Value.hardCount] at hpos
        by_cases hw : 0 < w.hardCount Alpha
        · obtain ⟨Q, r, hr, hh, hf⟩ :=
            ih (sizeOf w) (by
              simp at hsize ⊢
              omega) hw rfl
          exact ⟨.deref :: Q, r,
            .derefMutBorrow rfl rfl hr, hh, hf⟩
        · have hw0 : w.hardCount Alpha = 0 :=
            Nat.eq_zero_of_not_pos hw
          have hα₀ : α₀ ∈ Alpha := by
            by_contra hα₀
            simp [hα₀, hw0] at hpos
          exact ⟨[], _, .base rfl rfl,
            .mutBorrow rfl hα₀,
            Value.hardCount_eq_zero.mp hw0⟩
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none =>
            simp [Value.hardCount] at hpos
        | some w =>
            obtain ⟨Q, r, hr, hh, hf⟩ :=
              ih (sizeOf w) (by
                simp at hsize ⊢
                omega) (by simpa [Value.hardCount] using hpos) rfl
            exact ⟨.bot :: Q, r,
              .deadMutBorrow rfl rfl hr, hh, hf⟩
    | cyclicMutLoan vis ℓ α τ_f τs =>
        have hα : BC.LftMem α Alpha := by
          by_contra hα
          simp [Value.hardCount, hα] at hpos
        exact ⟨[], _, .base rfl rfl,
          .cyclicMutLoan rfl hα, trivial⟩
    | cyclicMutBorrow ℓ β τ_p τ_c w =>
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf w) (by
            simp at hsize ⊢
            omega) (by simpa [Value.hardCount] using hpos) rfl
        exact ⟨.cycle :: Q, r,
          .cyclicMutBorrow rfl rfl hr, hh, hf⟩
    | virtualMutLoan α₀ α w τ_f τs =>
        simp only [Value.hardCount] at hpos
        by_cases hw : 0 < w.hardCount Alpha
        · obtain ⟨Q, r, hr, hh, hf⟩ :=
            ih (sizeOf w) (by
              simp at hsize ⊢
              omega) hw rfl
          exact ⟨.loan :: Q, r,
            .virtualMutLoan rfl rfl hr, hh, hf⟩
        · have hw0 : w.hardCount Alpha = 0 :=
            Nat.eq_zero_of_not_pos hw
          by_cases hα₀ : α₀ ∈ Alpha
          · exact ⟨[], _, .base rfl rfl,
              .virtualMutLoanFixed rfl hα₀,
              Value.hardCount_eq_zero.mp hw0⟩
          · have hα : α ∈ Alpha := by
              by_contra hα
              simp [hα₀, hα, hw0] at hpos
            exact ⟨[], _, .base rfl rfl,
              .virtualMutLoanCurrent rfl hα,
              Value.hardCount_eq_zero.mp hw0⟩
    | fakeMutLoan α w =>
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf w) (by
            simp at hsize ⊢
            omega) (by simpa [Value.hardCount] using hpos) rfl
        exact ⟨.loan :: Q, r,
          .fakeMutLoan rfl rfl hr, hh, hf⟩
    | shrLoan ℓ α w =>
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf w) (by
            simp at hsize ⊢
            omega) (by simpa [Value.hardCount] using hpos) rfl
        exact ⟨.loan :: Q, r,
          .shrLoan rfl rfl hr, hh, hf⟩
    | shrBorrow ℓ P α₀ τ₀ α τ =>
        have hα₀ : α₀ ∈ Alpha := by
          by_contra hα₀
          simp [Value.hardCount, hα₀] at hpos
        exact ⟨[], _, .base rfl rfl,
          .shrBorrow rfl hα₀, trivial⟩
    | deadShrBorrow α τ inner =>
        cases inner with
        | none =>
            simp [Value.hardCount] at hpos
        | some w =>
            obtain ⟨Q, r, hr, hh, hf⟩ :=
              ih (sizeOf w) (by
                simp at hsize ⊢
                omega) (by simpa [Value.hardCount] using hpos) rfl
            exact ⟨.bot :: Q, r,
              .deadShrBorrow rfl rfl hr, hh, hf⟩
    | box w =>
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf w) (by
            simp at hsize ⊢
            omega) (by simpa [Value.hardCount] using hpos) rfl
        exact ⟨.deref :: Q, r,
          .derefBox rfl rfl hr, hh, hf⟩
    | bot inner τ =>
        cases inner with
        | none =>
            simp [Value.hardCount] at hpos
        | some w =>
            obtain ⟨Q, r, hr, hh, hf⟩ :=
              ih (sizeOf w) (by
                simp at hsize ⊢
                omega) (by simpa [Value.hardCount] using hpos) rfl
            exact ⟨.bot :: Q, r,
              .bot rfl rfl hr, hh, hf⟩
    | adt T n? cons αs τs vs =>
        simp only [Value.hardCount] at hpos
        obtain ⟨i, hi, hcomponent⟩ :=
          Values.hardCount_pos hpos
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf vs[i]) (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp at hsize
            omega) hcomponent rfl
        exact ⟨.field i :: Q, r,
          .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr,
          hh, hf⟩

theorem Env.hardCount_pos_ready_read
    {Alpha : Finset Lifetime} {Ω : Env}
    (hpos : 0 < Ω.hardCount Alpha) :
    ∃ π r, EnvRead Ω π r ∧ r.HardHead Alpha ∧
      Value.HardHead.InnerNoHard Alpha r := by
  cases Ω with
  | mk bindings =>
      unfold Env.hardCount at hpos
      induction bindings with
      | nil =>
          simp at hpos
      | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons] at hpos
          by_cases hp : 0 < p.2.hardCount Alpha
          · obtain ⟨Q, r, hr, hh, hf⟩ :=
              Value.hardCount_pos_ready_read hp
            exact ⟨⟨0, Q⟩, r,
              EnvRead.base (by simp [Env.lookup]) hr, hh, hf⟩
          · have hp0 : p.2.hardCount Alpha = 0 :=
              Nat.eq_zero_of_not_pos hp
            simp [hp0] at hpos
            obtain ⟨π, r, hr, hh, hf⟩ := ih hpos
            exact ⟨⟨π.pos + 1, π.projs⟩, r, by
              cases hr with
              | base hlook hread =>
                  exact EnvRead.base (by
                    simpa [Env.lookup] using hlook) hread,
              hh, hf⟩

theorem Env.ReorgInvariant.pending_mutLoan_borrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l : BC.Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α τ_f τs))
    (hpending : α₀ ∈ Alpha ∨ α ∈ Alpha) :
    ∃ (π_b : BC.Path) (β : Option Lifetime)
      (τ_p : BC.Value) (v : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ β τ_p v) ∧
      (BC.Path.Disjoint π_l π_b ∨
        BC.Path.IsPrefix (π_b ++ [BC.PathElem.deref]) π_l) ∧
      α₀ ∈ Alpha := by
  obtain ⟨π_b, β₀, β, τ_p, v, hborrow, hrelated⟩ :=
    hinv.2.2.2.2.2.1.mlToMb hloan
  have hfixed : β₀ = α₀ := hrelated.1.symm
  subst β₀
  have hα₀ : α₀ ∈ Alpha := by
    rcases hpending with hα₀ | hα
    · exact hα₀
    · by_contra hα₀
      have hvalid :=
        hinv.2.2.2.1.read hloan
      have hα₀Live : BC.LftLive (Γ.killSet Alpha) α₀ :=
        ⟨hvalid.1, hα₀⟩
      have hle :=
        (hinv.2.2.2.2.2.1.readValue hloan).1
      have hαLive : BC.LftLive (Γ.killSet Alpha) α :=
        (BC.IsEndableLftGroup.killSet_wellFormed
          hinv.2.1 hinv.1).2 α₀ α hα₀Live hle
      exact hαLive.2 hα
  exact ⟨π_b, β, τ_p, v, hborrow,
    EnvRead.mutLoan_disjoint_or_inside hloan hborrow, hα₀⟩

noncomputable def Env.hardMutBorrowSetFor
    (Alpha : Finset Lifetime) (Ω : Env) : Finset LoanId := by
  classical
  exact Ω.loanSet.filter fun ℓ =>
    ∃ π α₀ α τ_p v,
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v) ∧
      α₀ ∈ Alpha

@[simp] theorem Env.mem_hardMutBorrowSetFor
    {Alpha : Finset Lifetime} {Ω : Env} {ℓ : LoanId} :
    ℓ ∈ Ω.hardMutBorrowSetFor Alpha ↔
      ∃ π α₀ α τ_p v,
        EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v) ∧
        α₀ ∈ Alpha := by
  classical
  constructor
  · intro h
    rw [Env.hardMutBorrowSetFor] at h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨π, α₀, α, τ_p, v, hread, hα₀⟩
    rw [Env.hardMutBorrowSetFor]
    apply Finset.mem_filter.mpr
    exact ⟨hread.loanSet_subset (by
        simp [Value.loanSet, Value.loans]),
      ⟨π, α₀, α, τ_p, v, hread, hα₀⟩⟩

private def BCValueEndableSource
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (τ : BC.Value) : Prop :=
  (∃ τ',
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) τ τ' ∧
    τ'.Endable D Δ.toBC Γ Alpha ∧
    τ'.AllLive Γ) ∨
  ∃ inside,
    BC.Forgettable D Δ.toBC (Γ.killSet Alpha) inside τ

private theorem BC.Values.AllLive.of_forall {Γ : BC.LftCtx}
    {τs : List BC.Value} (h : ∀ τ ∈ τs, BCValueAllLive Γ τ) :
    BC.Values.AllLive Γ τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (by simp), ih (fun σ hσ => h σ (by simp [hσ]))⟩

private theorem Values.Endable.get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value}
    (h : Values.Endable D Δ Γ Alpha vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].Endable D Δ Γ Alpha := by
  simp only [Values.Endable] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem Forgettable.tuple_get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {inside : Bool}
    {values : List Value}
    (h : Forgettable D Δ Γ inside (.tuple values))
    (i : Nat) (hi : i < values.length) :
    Forgettable D Δ Γ inside values[i] := by
  cases h with
  | var htarget hconstraint => cases htarget
  | tuple htarget hcomponents =>
      injection htarget
      subst_vars
      exact hcomponents i hi
  | lit htarget => cases htarget
  | mutBorrow htarget hto hsub hinner => cases htarget
  | mutBorrowEndable htarget hto hsub => cases htarget
  | deadMutBorrow htarget hinner => cases htarget
  | mutLoan htarget hinner => cases htarget
  | cyclicMutLoan htarget hinner => cases htarget
  | cyclicMutBorrow htarget hsub => cases htarget
  | virtualMutLoan htarget houter hinner => cases htarget
  | fakeMutLoan htarget hallow hinner => cases htarget
  | shrLoan htarget hallow hinner => cases htarget
  | shrBorrow htarget => cases htarget
  | deadShrBorrow htarget => cases htarget
  | box htarget hinner => cases htarget
  | bot htarget => cases htarget
  | adt =>
      simp_all

private theorem Forgettable.adt_get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {inside : Bool}
    {T : String} {n? : Option Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    {values : List Value}
    (h : Forgettable D Δ Γ inside
      (.adt T n? cons αs τs values))
    (i : Nat) (hi : i < values.length) :
    Forgettable D Δ Γ inside values[i] := by
  cases h with
  | adt htarget _ _ _ _ _ _ hfields =>
      injection htarget
      subst_vars
      exact hfields i hi
  | var htarget hconstraint => cases htarget
  | tuple htarget hcomponents => cases htarget
  | lit htarget => cases htarget
  | mutBorrow htarget hto hsub hinner => cases htarget
  | mutBorrowEndable htarget hto hsub => cases htarget
  | deadMutBorrow htarget hinner => cases htarget
  | mutLoan htarget hinner => cases htarget
  | cyclicMutLoan htarget hinner => cases htarget
  | cyclicMutBorrow htarget hsub => cases htarget
  | virtualMutLoan htarget houter hinner => cases htarget
  | fakeMutLoan htarget hallow hinner => cases htarget
  | shrLoan htarget hallow hinner => cases htarget
  | shrBorrow htarget => cases htarget
  | deadShrBorrow htarget => cases htarget
  | box htarget hinner => cases htarget
  | bot htarget => cases htarget

/-- An endable, live type is its own endable source. -/
private theorem BCValueEndableSource_of_endable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hend : τ.Endable D Δ.toBC Γ Alpha) (hlive : τ.AllLive Γ) :
    BCValueEndableSource D Δ Γ Alpha τ :=
  Or.inl ⟨τ, .refl rfl, hend, hlive⟩

private theorem BCValueEndableSource_of_forgettable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {inside : Bool} {τ : BC.Value}
    (h : BC.Forgettable D Δ.toBC (Γ.killSet Alpha) inside τ) :
    BCValueEndableSource D Δ Γ Alpha τ :=
  Or.inr ⟨inside, h⟩

private theorem BCValueEndableSource_mono (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {τ₀ τ₁ : BC.Value}
    (hwf₀ : BC.Value.WellFormed D Δ.toBC τ₀)
    (hsub : BC.Subtype D Δ.toBC (Γ.killSet Alpha) τ₀ τ₁)
    (hsource : BCValueEndableSource D Δ Γ Alpha τ₁) :
    BCValueEndableSource D Δ Γ Alpha τ₀ := by
  rcases hsource with
    ⟨τ₂, h₁₂, hend, hlive⟩ |
    ⟨inside, hforget⟩
  · exact Or.inl
      ⟨τ₂, BC.Subtype.trans hsub h₁₂, hend, hlive⟩
  · exact Or.inr
      ⟨inside, hsub.forgettable_left hD hwf₀ hforget⟩

private def BCValueChildSources
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime) :
    BC.Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs =>
      ∀ i (hi : i < τs.length),
        BCValueEndableSource D Δ Γ Alpha τs[i]
  | .mutBorrow _ τ_p τ_c =>
      BCValueEndableSource D Δ Γ Alpha τ_c ∨
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) τ_c τ_p
  | .shrBorrow _ _ => True
  | .mutLoan _ τ =>
      BCValueEndableSource D Δ Γ Alpha τ
  | .shrLoan _ τ =>
      BCValueEndableSource D Δ Γ Alpha τ
  | .box τ =>
      BCValueEndableSource D Δ Γ Alpha τ
  /- A folded ADT exposes no BC child directly: `BC.Access` never descends into
     one.  What a `Read` does reach are the *declared* field types at the ADT's
     type arguments, which is what an LLBCα field value is typed against. -/
  | .adt T βs τs' =>
      ∀ (n k : Nat) (hk : k < ((D.lookup T).fieldTypes n βs τs').length),
        BCValueEndableSource D Δ Γ Alpha ((D.lookup T).fieldTypes n βs τs')[k]
  | .cons _ _ _ _ υs =>
      ∀ k (hk : k < υs.length),
        BCValueEndableSource D Δ Γ Alpha υs[k]
  | .bot _ => True

private theorem fieldTypes_eq_nil {T_d : BC.TypeDecl} {n : Nat}
    (hn : T_d.constructors.length ≤ n)
    {αs : List (Option Lifetime)} {τs : List BC.Value} :
    T_d.fieldTypes n αs τs = [] := by
  simp [BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
    List.getElem?_eq_none hn]

private theorem BCValueChildSources_of_forgettable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {inside : Bool} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwfτ : BC.Value.WellFormed D Δ.toBC τ)
    (hforget :
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) inside τ) :
    BCValueChildSources D Δ Γ Alpha τ := by
  cases hforget with
  | var htarget hconstraint hmono =>
      subst_vars
      trivial
  | box htarget hinner =>
      subst_vars
      exact BCValueEndableSource_of_forgettable hinner
  | tuple htarget hcomponents =>
      subst_vars
      intro i hi
      exact BCValueEndableSource_of_forgettable
        (hcomponents i hi)
  | lit htarget =>
      subst_vars
      trivial
  | mutBorrow htarget hsub hinner =>
      subst_vars
      exact Or.inl
        (BCValueEndableSource_of_forgettable hinner)
  | mutBorrowEndable htarget hsub =>
      subst_vars
      exact Or.inr hsub
  | shrBorrow htarget =>
      subst_vars
      trivial
  | mutLoan htarget hinner hallow =>
      subst_vars
      exact BCValueEndableSource_of_forgettable hinner
  | shrLoan htarget hinner hallow =>
      subst_vars
      exact BCValueEndableSource_of_forgettable hinner
  | bot htarget =>
      subst_vars
      trivial
  | adt htarget _ hlenτ hclause _ hlft hvars =>
      subst_vars
      obtain ⟨⟨hmemT, _, _⟩, hargs⟩ := BC.Value.WellFormed.adt_iff.mp hwfτ
      intro n k hk
      exact BCValueEndableSource_of_forgettable
        (BC.TypeDecl.fieldTypes_forgettable hD hmemT hclause hlenτ.symm hargs
          hlft hvars n (List.getElem_mem hk))
  | struct htarget _ _ hone hτf hfields =>
      subst_vars
      intro n k hk
      match n with
      | 0 => exact BCValueEndableSource_of_forgettable (hfields k hk)
      | m + 1 =>
          rw [fieldTypes_eq_nil (by omega)] at hk
          simp at hk
  | cons htarget _ _ _ _ hfields =>
      subst_vars
      intro k hk
      exact BCValueEndableSource_of_forgettable (hfields k hk)

/-- **A type that is itself endable and live has endable-source children.**

    This is the base of the development: it is the old `Subtype-Refl` case of
    `BCValueEndableSource_childSources`, extracted now that reflexivity is no
    longer a rule. -/
private theorem endable_live_childSources {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {τ : BC.Value} (hwfS : BC.Value.WellFormed D Δ.toBC τ)
    (hend : τ.Endable D Δ.toBC Γ Alpha) (hlive : τ.AllLive Γ) :
    BCValueChildSources D Δ Γ Alpha τ := by
      cases τ with
      | lit =>
          trivial
      | var =>
          trivial
      | tuple τs =>
          simp only [BC.Value.Endable] at hend
          intro i hi
          exact Or.inl ⟨τs[i], .refl rfl,
            BC.Values.EndableAll.get hend i hi,
            BC.Values.AllLive.get hlive i hi⟩
      | mutBorrow α τ_p τ_c =>
          simp only [BC.Value.Endable] at hend
          by_cases hpending :
              α = none ∨ BC.LftMem α Alpha
          · exact Or.inr (by
              simpa [hpending] using hend)
          · exact Or.inl (Or.inl
              ⟨τ_c, .refl rfl,
                by simpa [hpending] using hend,
                hlive.2.2⟩)
      | shrBorrow =>
          trivial
      | mutLoan α τ =>
          simp only [BC.Value.Endable] at hend
          exact Or.inl ⟨τ, .refl rfl, hend, hlive.2⟩
      | shrLoan α τ =>
          simp only [BC.Value.Endable] at hend
          exact Or.inl ⟨τ, .refl rfl, hend, hlive.2⟩
      | box τ =>
          simp only [BC.Value.Endable] at hend
          exact Or.inl ⟨τ, .refl rfl, hend, hlive⟩
      | bot =>
          trivial
      | adt T αs τs =>
          simp only [BC.Value.Endable] at hend
          obtain ⟨⟨hmemT, hlenα, hlenτ⟩, _⟩ :=
            BC.Value.WellFormed.adt_iff.mp hwfS
          intro n k hk
          exact Or.inl ⟨_, .refl rfl,
            BC.TypeDecl.fieldTypes_endable hD hmemT hlenα hend.1
              (fun hg _ _ => BC.TyVarForget.tyArg
                (hD T hmemT).1.2.2.2.2.1 hlenτ (hend.2.2 hg))
              (fun _ => BC.Values.EndableSel.tyArg hend.2.1) n
              (List.getElem_mem hk),
            BC.TypeDecl.fieldTypes_allLive hlive.1 hlive.2 n
              (List.getElem_mem hk)⟩
      | cons T n αs τs υs =>
          simp only [BC.Value.Endable] at hend
          intro k hk
          exact Or.inl ⟨υs[k], .refl rfl,
            BC.Values.EndableAll.get hend k hk,
            BC.Values.AllLive.get hlive.2.2 k hk⟩

/-! ### Closing `BCValueChildSources` under loan unwrapping

`BCValueEndableSource` composes along subtyping (`BCValueEndableSource_mono`)
but does not decompose; `BCValueChildSources` decomposes but does not compose.
Their conjunction is still not preserved by `Subtype-MutableLoan-Same` and
`-SharedLoan-Right`, which unwrap the *target* from `loan α τ'` to `τ'`: the
target's own child clause is `BCValueEndableSource τ'`, and the induction
hypothesis wants `BCValueChildSources τ'`.

`BCValueDeepSources` closes the predicate under exactly that unwrapping, and is
what makes the transport compositional — `Subtype-Trans` composes because the
*conclusion* is deep too. -/

private def BCValueDeepSources
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime) :
    BC.Value → Prop
  | .mutLoan α τ =>
      BCValueChildSources D Δ Γ Alpha (.mutLoan α τ) ∧
        BCValueDeepSources D Δ Γ Alpha τ
  | .shrLoan α τ =>
      BCValueChildSources D Δ Γ Alpha (.shrLoan α τ) ∧
        BCValueDeepSources D Δ Γ Alpha τ
  | τ => BCValueChildSources D Δ Γ Alpha τ

/-- The reflexive unwrapping. -/
private theorem BCValueDeepSources.childSources {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {τ : BC.Value}, BCValueDeepSources D Δ Γ Alpha τ →
      BCValueChildSources D Δ Γ Alpha τ := by
  intro τ h
  match τ with
  | .mutLoan _ _ => exact h.1
  | .shrLoan _ _ => exact h.1
  | .lit _ | .var _ | .tuple _ | .mutBorrow .. | .shrBorrow ..
  | .box _ | .adt .. | .cons .. | .bot _ => exact h

/-- A loan payload is below the loan, so anything the loan is below, the payload
    is below too. -/
private theorem BC.Subtype.le_mutLoan {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (α : Option Lifetime) (τ : BC.Value) :
    BC.Subtype D Δ.toBC Γ τ (.mutLoan α τ) :=
  .mutLoanSame rfl rfl (.refl rfl)

private theorem BC.Subtype.le_shrLoan {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (α : Option Lifetime) (τ : BC.Value) :
    BC.Subtype D Δ.toBC Γ τ (.shrLoan α τ) :=
  .shrLoanRight rfl rfl (.refl rfl)

/-- **Entry**: an endable, live type is deeply sourced.  Both `Endable` and
    `AllLive` are transparent through loan wrappers. -/
private theorem endable_live_deepSources {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Value}, BC.Value.WellFormed D Δ.toBC τ →
      τ.Endable D Δ.toBC Γ Alpha → τ.AllLive Γ →
      BCValueDeepSources D Δ Γ Alpha τ := by
  intro τ
  induction τ using BC.Value.induct with
  | mutLoan α τ ih =>
      intro hwf hend hlive
      rw [BC.Value.WellFormed.mutLoan_iff] at hwf
      simp only [BC.Value.Endable] at hend
      simp only [BC.Value.AllLive] at hlive
      exact ⟨endable_live_childSources hD (by
          simpa only [BC.Value.WellFormed.mutLoan_iff] using hwf)
          (by simpa only [BC.Value.Endable] using hend)
          (by simpa only [BC.Value.AllLive] using hlive),
        ih hwf hend hlive.2⟩
  | shrLoan α τ ih =>
      intro hwf hend hlive
      rw [BC.Value.WellFormed.shrLoan_iff] at hwf
      simp only [BC.Value.Endable] at hend
      simp only [BC.Value.AllLive] at hlive
      exact ⟨endable_live_childSources hD (by
          simpa only [BC.Value.WellFormed.shrLoan_iff] using hwf)
          (by simpa only [BC.Value.Endable] using hend)
          (by simpa only [BC.Value.AllLive] using hlive),
        ih hwf hend hlive.2⟩
  | lit _ | var _ | tuple _ _ | mutBorrow _ _ _ _ _ | shrBorrow _ _ _
  | box _ _ | adt _ _ _ _ | cons _ _ _ _ _ _ _ | bot _ _ =>
      intro hwf hend hlive
      exact endable_live_childSources hD hwf hend hlive

/-- A forgettable type is deeply sourced: `Forgettable-MutableLoan` and
    `-SharedLoan` carry forgettability of the payload. -/
private theorem BCValueDeepSources_of_forgettable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Value} {inside : Bool}, BC.Value.WellFormed D Δ.toBC τ →
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) inside τ →
      BCValueDeepSources D Δ Γ Alpha τ := by
  intro τ
  induction τ using BC.Value.induct with
  | mutLoan α τ ih =>
      intro inside hwf hforget
      rw [BC.Value.WellFormed.mutLoan_iff] at hwf
      cases hforget
      case mutLoan hinner hallow heq =>
          injection heq with hα hτ
          subst hα; subst hτ
          exact ⟨BCValueChildSources_of_forgettable hD
            (by simpa only [BC.Value.WellFormed.mutLoan_iff] using hwf)
            (BC.Forgettable.mutLoan rfl hinner hallow),
            ih hwf hinner⟩
      case var | box | tuple | lit | mutBorrow | mutBorrowEndable
      | shrBorrow | shrLoan | bot | adt | cons | struct => simp_all
  | shrLoan α τ ih =>
      intro inside hwf hforget
      rw [BC.Value.WellFormed.shrLoan_iff] at hwf
      cases hforget
      case shrLoan hinner hallow heq =>
          injection heq with hα hτ
          subst hα; subst hτ
          exact ⟨BCValueChildSources_of_forgettable hD
            (by simpa only [BC.Value.WellFormed.shrLoan_iff] using hwf)
            (BC.Forgettable.shrLoan rfl hinner hallow),
            ih hwf hinner⟩
      case var | box | tuple | lit | mutBorrow | mutBorrowEndable
      | shrBorrow | mutLoan | bot | adt | cons | struct => simp_all
  | lit _ | var _ | tuple _ _ | mutBorrow _ _ _ _ _ | shrBorrow _ _ _
  | box _ _ | adt _ _ _ _ | cons _ _ _ _ _ _ _ | bot _ _ =>
      intro inside hwf hforget
      exact BCValueChildSources_of_forgettable hD hwf hforget

set_option maxHeartbeats 1000000 in
/-- **Deep sourcing is preserved by going down a subtyping.**

    The conclusion is deep as well as the hypothesis; that is what makes
    `Subtype-Trans` a plain composition, and what lets
    `Subtype-MutableLoan-Same` and `-SharedLoan-Right` hand the unwrapped
    target to the induction hypothesis. -/
private theorem BCValueDeepSources_of_subtype {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {source target : BC.Value}
    (hsub : BC.Subtype D Δ.toBC (Γ.killSet Alpha) source target) :
    BCValueEndableSource D Δ Γ Alpha target →
    BCValueDeepSources D Δ Γ Alpha target →
    BC.Value.WellFormed D Δ.toBC source →
    BCValueDeepSources D Δ Γ Alpha source := by
  apply BC.Subtype.rec (t := hsub)
    (motive_1 := fun ctx source target _ =>
      ctx = Γ.killSet Alpha →
      BCValueEndableSource D Δ Γ Alpha target →
      BCValueDeepSources D Δ Γ Alpha target →
      BC.Value.WellFormed D Δ.toBC source →
      BCValueDeepSources D Δ Γ Alpha source)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ => True)
  case refl =>
      intros
      subst_vars
      trivial
  case transRule =>
      intro Γ₀ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hctx hes hds hwfS
      subst Γ₀
      have hwfMid : BC.Value.WellFormed D Δ.toBC v₁ :=
        (BC.Subtype.wellFormed_iff hD h₀).mp hwfS
      exact ih₀ rfl
        (BCValueEndableSource_mono hD hwfMid h₁ hes)
        (ih₁ rfl hes hds hwfMid) hwfS
  case mutBorrow =>
      intro Γ₀ source target α β τ_p τ'_p τ_c τ'_c
        hsource htarget hle hpromise hcurrent
        ihPromise ihCurrent hctx hes hds hwfS
      subst Γ₀; subst source; subst target
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormed.mutBorrow_iff] at hwfS
      rcases hcs with hsrc | hsub'
      · exact Or.inl (BCValueEndableSource_mono hD hwfS.2.2 hcurrent hsrc)
      · exact Or.inr (BC.Subtype.trans hcurrent
          (BC.Subtype.trans hsub' hpromise))
  case shrBorrow =>
      intros
      subst_vars
      trivial
  case mutLoan =>
      intro Γ₀ source target α β τ τ' hsource htarget hle hinner ih
        hctx hes hds hwfS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormed.mutLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono hD hwfS hinner hcs,
        ih rfl hcs hdeep hwfS⟩
  case shrLoan =>
      intro Γ₀ source target α β τ τ' hsource htarget hle hinner ih
        hctx hes hds hwfS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormed.shrLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono hD hwfS hinner hcs,
        ih rfl hcs hdeep hwfS⟩
  case box =>
      intro Γ₀ source target τ τ' hsource htarget hinner ih
        hctx hes hds hwfS
      subst Γ₀; subst source; subst target
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormed.box_iff] at hwfS
      exact BCValueEndableSource_mono hD hwfS hinner hcs
  case tuple =>
      intro Γ₀ source target τs τs' hsource htarget hlen hcomponents ih
        hctx hes hds hwfS
      subst Γ₀; subst source; subst target
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormed.tuple_iff] at hwfS
      intro i hi
      exact BCValueEndableSource_mono hD (hwfS _ (List.getElem_mem hi))
        (hcomponents i hi) (hcs i (by omega))
  case bot =>
      intro Γ₀ source target τ τ_b hsource htarget hforget hcompat ihForget
        hctx hes hds hwfS
      subst Γ₀; subst source
      exact BCValueDeepSources_of_forgettable hD hwfS hforget
  case mutBorrowDeadRight =>
      intro Γ₀ source target α τ_p τ_c htarget hdead hforget
        hcompatPromise hcompat ihForget hctx hes hds hwfS
      subst Γ₀
      exact BCValueDeepSources_of_forgettable hD hwfS hforget
  case shrBorrowDeadRight =>
      intro Γ₀ source target α τ htarget hdead hforget hcompat ihForget
        hctx hes hds hwfS
      subst Γ₀
      exact BCValueDeepSources_of_forgettable hD hwfS hforget
  case mutLoanRight =>
      intro Γ₀ source target α τ τ' hsource htarget hinner hforget
        ihInner ihForget hctx hes hds hwfS
      subst Γ₀; subst source
      exact BCValueDeepSources_of_forgettable hD hwfS hforget
  case mutLoanDeadLeft =>
      intro Γ₀ source target α τ τ' hsource htarget hdead hinner ih
        hctx hes hds hwfS
      subst Γ₀; subst source; subst target
      rw [BC.Value.WellFormed.mutLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono hD hwfS hinner hes,
        ih rfl hes hds hwfS⟩
  case shrLoanDeadLeft =>
      intro Γ₀ source target α τ τ' hsource htarget hdead hinner ih
        hctx hes hds hwfS
      subst Γ₀; subst source; subst target
      rw [BC.Value.WellFormed.shrLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono hD hwfS hinner hes,
        ih rfl hes hds hwfS⟩
  case mutLoanSame =>
      intro Γ₀ source target α τ τ' hsource htarget hinner ih
        hctx hes hds hwfS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      simp only [BCValueChildSources] at hcs
      exact ih rfl hcs hdeep hwfS
  case shrLoanRight =>
      intro Γ₀ source target α τ τ' hsource htarget hinner ih
        hctx hes hds hwfS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      simp only [BCValueChildSources] at hcs
      exact ih rfl hcs hdeep hwfS
  case adt =>
      intro Γ₀ source target T αs αs' τs τs' hsource htarget hlenα hlft
        hlenτ hargs ihArgs hctx hes hds hwfS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      have hview : BC.Subtype D Δ.toBC (Γ.killSet Alpha)
          (.adt T αs τs) (.adt T αs' τs') :=
        .adt rfl rfl hlenα hlft hlenτ hargs
      have hwfTarget : BC.Value.WellFormed D Δ.toBC (.adt T αs' τs') :=
        (hview.wellFormed_iff hD).mp hwfS
      obtain ⟨⟨hmemT, _, hlenτd⟩, hargsWf⟩ :=
        BC.Value.WellFormed.adt_iff.mp hwfS
      obtain ⟨⟨_, hlenαd', hlenτd'⟩, hargsWf'⟩ :=
        BC.Value.WellFormed.adt_iff.mp hwfTarget
      have hok : BC.SubstWfOk D (D.lookup T) Δ.toBC τs τs' :=
        ⟨hD, hlenτd, hlenτd', hargsWf, hargsWf',
          List.ext_getElem (by simpa using hlenτ) (fun j h₀ h₁ => by
            simp only [List.length_map] at h₀ h₁
            simp only [List.getElem_map]
            exact (hargs j h₀).toShape)⟩
      intro n k hk
      have hk' : k < ((D.lookup T).fieldTypes n αs' τs').length := by
        simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
      exact BCValueEndableSource_mono hD
        (BC.TypeDecl.fieldTypes_wellFormed hD hwfS k hk)
        (BC.TypeDecl.fieldTypes_subtype (hD T hmemT).1 (hD T hmemT).2.2.1
          (hD T hmemT).2.1 hok hlenα hlft hlenτ hargs k hk)
        (hcs n k hk')
  case cons =>
      intro Γ₀ source target T n αs αs' τs τs' υs υs' hsource htarget
        hview hlen hcomponents ihView ihComponents hctx hes hds hwfS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormed.cons_iff] at hwfS
      intro k hk
      exact BCValueEndableSource_mono hD (hwfS.2.2 _ (List.getElem_mem hk))
        (hcomponents k hk) (hcs k (by omega))
  case consAdt =>
      intro Γ₀ source target T n αs αs' τs τs' υs τf hsource htarget
        hview hn hτf hlenυ hcomponents ihView ihComponents hctx hes hds hwfS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormed.cons_iff] at hwfS
      intro k hk
      exact BCValueEndableSource_mono hD (hwfS.2.2 _ (List.getElem_mem hk))
        (hcomponents k hk) (hcs n k (by omega))
  case adtStruct =>
      intro Γ₀ source target T αs αs' τs τs' υs τf hsource htarget hone hview
        hτf hlenυ hcomponents ihView ihComponents hctx hes hds hwfS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      intro n k hk
      by_cases hn0 : n = 0
      · subst hn0
        have hkυ : k < υs.length := by omega
        exact BCValueEndableSource_mono hD
          (BC.TypeDecl.fieldTypes_wellFormed hD hwfS k hk)
          (hcomponents k hk) (hcs k hkυ)
      · rw [fieldTypes_eq_nil (by omega)] at hk
        exact absurd hk (by simp)
  case covariant | contravariant | invariant => intros; trivial
  /- The remaining alternatives are `Forgettable`'s, which shares constructor
     names with `Subtype`; the third motive is `True`. -/
  case var | box | tuple | lit | mutBorrow | mutBorrowEndable | shrBorrow
  | mutLoan | shrLoan | bot | adt | cons | struct => intros; trivial
  case a => rfl

private theorem BCValueEndableSource_childSources {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwfτ : BC.Value.WellFormed D Δ.toBC τ)
    (hsource : BCValueEndableSource D Δ Γ Alpha τ) :
    BCValueChildSources D Δ Γ Alpha τ := by
  rcases hsource with ⟨target, hsub, hend, hlive⟩ | ⟨inside, hforget⟩
  · have hwfTarget : BC.Value.WellFormed D Δ.toBC target :=
      (BC.Subtype.wellFormed_iff hD hsub).mp hwfτ
    exact (BCValueDeepSources_of_subtype hD hsub
      (BCValueEndableSource_of_endable hend hlive)
      (endable_live_deepSources hD hwfTarget hend hlive) hwfτ).childSources
  · exact BCValueChildSources_of_forgettable hD hwfτ hforget

private theorem BCValueEndableSource_mutBorrow_current {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    (hD : D.WellFormed)
    (hwf : BC.Value.WellFormed D Δ.toBC (.mutBorrow α τ_p τ_c))
    (hsource :
      BCValueEndableSource D Δ Γ Alpha
        (.mutBorrow α τ_p τ_c)) :
    BCValueEndableSource D Δ Γ Alpha τ_c ∨
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) τ_c τ_p := by
  exact BCValueEndableSource_childSources hD hwf hsource

/-! ### The pending-mutable-borrow variant

`BCValueEndableSource_pending_mutBorrow` picks one side of
`BCValueChildSources`'s mutable-borrow disjunction, so it is not a corollary of
`BCValueEndableSource_childSources`.  It gets its own — much smaller — deep
predicate: `Value.Endable`'s own mutable-borrow clause is *pending-aware*, and
what survives subtyping is its `Γ'`-dead form, because
`Γ' ⊢ β ≤ α` and `Γ' ⊢ dead(α)` give `Γ' ⊢ dead(β)` outright (`Lft-Le-Dead`).
Every other head carries no information, which is what keeps the induction
short. -/

/-- Killing an already-dead lifetime is a no-op. -/
private theorem killDead_eq_self {Γ₀ : BC.LftCtx} (h : LftCtxWellFormed Γ₀)
    {α : Option Lifetime} (hdead : BC.LftDead Γ₀ α) : Γ₀.kill α = Γ₀ := by
  cases α with
  | none => rfl
  | some a =>
      have hnl : ¬ BC.LftLive Γ₀ a := h.not_live_of_dead hdead
      cases Γ₀ with
      | mk live frozen constraints =>
          simp only [BC.LftCtx.kill, BC.LftCtx.mk.injEq]
          exact ⟨Set.sdiff_singleton_eq_self hnl,
            Set.sdiff_singleton_eq_self (fun hm => hnl (h.1 hm)), trivial⟩

private def BCValueDeadBorrow
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime) :
    BC.Value → Prop
  | .mutBorrow α τ_p τ_c =>
      BC.LftDead (Γ.killSet Alpha) α →
        BC.Subtype D Δ.toBC (Γ.killSet Alpha) τ_c τ_p
  | .mutLoan _ τ => BCValueDeadBorrow D Δ Γ Alpha τ
  | .shrLoan _ τ => BCValueDeadBorrow D Δ Γ Alpha τ
  | _ => True

/-- Entry: this is where `Value.Endable`'s pending form is converted into the
    `Γ'`-dead form, using that a value's lifetimes are live in `Γ`. -/
private theorem endable_live_deadBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ : LftCtxWellFormed Γ) (hgroup : BC.IsEndableLftGroup Γ Alpha) :
    ∀ {τ : BC.Value}, τ.Endable D Δ.toBC Γ Alpha → τ.AllLive Γ →
      BCValueDeadBorrow D Δ Γ Alpha τ := by
  intro τ
  induction τ using BC.Value.induct with
  | mutBorrow α τ_p τ_c _ _ =>
      intro hend hlive hdead
      simp only [BC.Value.AllLive] at hlive
      have hpending : α = none ∨ BC.LftMem α Alpha := by
        cases α with
        | none => exact Or.inl rfl
        | some a =>
            exact Or.inr (BC.IsEndableLftGroup.mem_of_dead_killSet
              hgroup hΓ hlive.1 hdead)
      simpa [BC.Value.Endable, hpending] using hend
  | mutLoan α τ ih =>
      intro hend hlive
      simp only [BC.Value.Endable] at hend
      simp only [BC.Value.AllLive] at hlive
      exact ih hend hlive.2
  | shrLoan α τ ih =>
      intro hend hlive
      simp only [BC.Value.Endable] at hend
      simp only [BC.Value.AllLive] at hlive
      exact ih hend hlive.2
  | lit _ | var _ | tuple _ _ | shrBorrow _ _ _ | box _ _
  | adt _ _ _ _ | cons _ _ _ _ _ _ _ | bot _ _ =>
      intro _ _
      trivial

/-- A forgettable type is dead-borrow sound: `Forgettable-MutableBorrow` states
    its subtyping premise at `Γ'.kill α`, which a dead `α` collapses to `Γ'`. -/
private theorem BCValueDeadBorrow_of_forgettable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ' : LftCtxWellFormed (Γ.killSet Alpha)) :
    ∀ {τ : BC.Value} {inside : Bool},
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) inside τ →
      BCValueDeadBorrow D Δ Γ Alpha τ := by
  intro τ
  induction τ using BC.Value.induct with
  | mutBorrow α τ_p τ_c _ _ =>
      intro inside hforget hdead
      cases hforget
      case mutBorrow hsub _ heq =>
          injection heq with hα hp hc
          subst hα; subst hp; subst hc
          rwa [killDead_eq_self hΓ' hdead] at hsub
      case mutBorrowEndable hsub heq =>
          injection heq with hα hp hc
          subst hα; subst hp; subst hc
          exact hsub
      case var | box | tuple | lit | shrBorrow | mutLoan | shrLoan
      | bot | adt | cons | struct => simp_all
  | mutLoan α τ ih =>
      intro inside hforget
      cases hforget
      case mutLoan hinner _ heq =>
          injection heq with hα hτ
          subst hα; subst hτ
          exact ih hinner
      case var | box | tuple | lit | mutBorrow | mutBorrowEndable
      | shrBorrow | shrLoan | bot | adt | cons | struct => simp_all
  | shrLoan α τ ih =>
      intro inside hforget
      cases hforget
      case shrLoan hinner _ heq =>
          injection heq with hα hτ
          subst hα; subst hτ
          exact ih hinner
      case var | box | tuple | lit | mutBorrow | mutBorrowEndable
      | shrBorrow | mutLoan | bot | adt | cons | struct => simp_all
  | lit _ | var _ | tuple _ _ | shrBorrow _ _ _ | box _ _
  | adt _ _ _ _ | cons _ _ _ _ _ _ _ | bot _ _ =>
      intro _ _
      trivial

set_option maxHeartbeats 1000000 in
/-- **Dead-borrow soundness is preserved by going down a subtyping.** -/
private theorem BCValueDeadBorrow_of_subtype {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ' : LftCtxWellFormed (Γ.killSet Alpha))
    {source target : BC.Value}
    (hsub : BC.Subtype D Δ.toBC (Γ.killSet Alpha) source target) :
    BCValueDeadBorrow D Δ Γ Alpha target →
    BCValueDeadBorrow D Δ Γ Alpha source := by
  apply BC.Subtype.rec (t := hsub)
    (motive_1 := fun ctx source target _ =>
      ctx = Γ.killSet Alpha →
      BCValueDeadBorrow D Δ Γ Alpha target →
      BCValueDeadBorrow D Δ Γ Alpha source)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ => True)
  case transRule =>
      intro Γ₀ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hctx hd
      subst Γ₀
      exact ih₀ rfl (ih₁ rfl hd)
  case mutBorrow =>
      intro Γ₀ source target α β τ_p τ'_p τ_c τ'_c hsource htarget hle
        hpromise hcurrent ihPromise ihCurrent hctx hd
      subst Γ₀; subst source; subst target
      intro hdead
      exact BC.Subtype.trans hcurrent
        (BC.Subtype.trans (hd (BC.LftDead.leDead hdead hle)) hpromise)
  case mutLoan | shrLoan =>
      intro Γ₀ source target α β τ τ' hsource htarget hle hinner ih hctx hd
      subst Γ₀; subst source; subst target
      exact ih rfl hd
  case mutLoanDeadLeft | shrLoanDeadLeft =>
      intro Γ₀ source target α τ τ' hsource htarget hdead hinner ih hctx hd
      subst Γ₀; subst source; subst target
      exact ih rfl hd
  case mutLoanSame | shrLoanRight =>
      intro Γ₀ source target α τ τ' hsource htarget hinner ih hctx hd
      subst Γ₀; subst source; subst target
      exact ih rfl hd
  case bot =>
      intro Γ₀ source target τ τ_b hsource htarget hforget hcompat ihForget
        hctx hd
      subst Γ₀; subst source
      exact BCValueDeadBorrow_of_forgettable hΓ' hforget
  case mutBorrowDeadRight =>
      intro Γ₀ source target α τ_p τ_c htarget hdead hforget hcompatPromise
        hcompat ihForget hctx hd
      subst Γ₀
      exact BCValueDeadBorrow_of_forgettable hΓ' hforget
  case shrBorrowDeadRight =>
      intro Γ₀ source target α τ htarget hdead hforget hcompat ihForget hctx hd
      subst Γ₀
      exact BCValueDeadBorrow_of_forgettable hΓ' hforget
  case mutLoanRight =>
      intro Γ₀ source target α τ τ' hsource htarget hinner hforget ihInner
        ihForget hctx hd
      subst Γ₀; subst source
      exact BCValueDeadBorrow_of_forgettable hΓ' hforget
  /- Every remaining source head carries no dead-borrow information.
     `Subtype-Refl` included: a reflexive step relates a mutable borrow to
     itself, and its clause is an implication whose conclusion is its own
     hypothesis. -/
  case refl =>
      intro Γ₀ source target heq hctx hd
      subst Γ₀; subst heq
      exact hd
  case shrBorrow | box | tuple | adt | cons | consAdt | adtStruct =>
      intros
      subst_vars
      trivial
  case covariant | contravariant | invariant => intros; trivial
  case var | box | tuple | lit | mutBorrow | mutBorrowEndable | shrBorrow
  | mutLoan | shrLoan | bot | adt | cons | struct => intros; trivial
  case a => rfl

private theorem BCValueEndableSource_pending_mutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ : LftCtxWellFormed Γ)
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    (hpending : α = none ∨ BC.LftMem α Alpha)
    (hwf : BC.Value.WellFormed D Δ.toBC (.mutBorrow α τ_p τ_c))
    (hsource :
      BCValueEndableSource D Δ Γ Alpha
        (.mutBorrow α τ_p τ_c)) :
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) τ_c τ_p := by
  have hΓ' : LftCtxWellFormed (Γ.killSet Alpha) :=
    BC.IsEndableLftGroup.killSet_wellFormed hgroup hΓ
  have hdead : BC.LftDead (Γ.killSet Alpha) α := by
    rcases hpending with rfl | hpending
    · exact BC.LftDead.empty
    · cases α with
      | none => exact BC.LftDead.empty
      | some a => exact BC.LftDead.mem (fun hlive => hlive.2 hpending)
  rcases hsource with ⟨target, hsub, hend, hlive⟩ | ⟨inside, hforget⟩
  · exact BCValueDeadBorrow_of_subtype hΓ' hsub
      (endable_live_deadBorrow hΓ hgroup hend hlive) hdead
  · exact BCValueDeadBorrow_of_forgettable hΓ' hforget hdead

private theorem Env.ReorgInvariant.mutBorrow_current_pending {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : BC.Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ α₀ α τ_p v))
    (hα₀ : α₀ ∈ Alpha) :
    α = none ∨ BC.LftMem α Alpha := by
  cases α with
  | none =>
      exact Or.inl rfl
  | some β =>
      right
      simp only [BC.LftMem]
      have htargetWf :=
        hinv.2.2.2.2.2.1.readValue hread
      have htargetValid :=
        hinv.2.2.2.1.read hread
      by_contra hβ
      have hβLive : BC.LftLive (Γ.killSet Alpha) β :=
        ⟨htargetValid.2.1, hβ⟩
      have hα₀Live :=
        (BC.IsEndableLftGroup.killSet_wellFormed
          hinv.2.1 hinv.1).2 β α₀
          hβLive htargetWf.1
      exact hα₀Live.2 hα₀

private inductive Value.EndableEvidence
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (v : Value) : Prop where
  | endable : ∀ {source : Value},
      v = source →
      source.Endable D Δ Γ Alpha →
      EndableEvidence D Δ Γ Alpha v
  | forgettable : ∀ {source : Value}
      {inside : Bool},
      v = source →
      Forgettable D Δ (Γ.killSet Alpha) inside source →
      EndableEvidence D Δ Γ Alpha v
  | source : ∀ {source : Value},
      v = source →
      BCValueEndableSource D Δ Γ Alpha source.toBC →
      EndableEvidence D Δ Γ Alpha v

private theorem Value.EndableEvidence.of_hasType (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {v : Value} {τ_p τ_f : BC.Value}
    (hwfv : v.WellFormed D Δ (Γ.killSet Alpha))
    (htype : HasType D Δ (Γ.killSet Alpha) v τ_p)
    (hfuture : BC.Subtype D Δ.toBC (Γ.killSet Alpha) τ_p τ_f)
    (hsource : BCValueEndableSource D Δ Γ Alpha τ_f) :
    v.EndableEvidence D Δ Γ Alpha := by
  obtain ⟨τ_v, hto, hsub⟩ := htype
  have hsub' :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) v.toBC τ_f := by
    rw [hto.toBC_eq]
    exact BC.Subtype.trans hsub hfuture
  exact .source rfl
    (BCValueEndableSource_mono hD hwfv.toBC hsub' hsource)

private def EndableTargetShape
    (ℓ : LoanId) (target : Value) : Prop :=
  (∃ α₀ α τ_p current,
    target = .mutBorrow ℓ α₀ α τ_p current) ∨
  ∃ vis α₀ α τ_f τs,
    target = .mutLoan vis ℓ α₀ α τ_f τs

private def EndableTargetFact
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (ℓ : LoanId) (target : Value) : Prop :=
  (∃ α₀ α τ_p current,
    target = .mutBorrow ℓ α₀ α τ_p current ∧
    ((α = none ∨ BC.LftMem α Alpha) →
      HasType D Δ (Γ.killSet Alpha) current τ_p)) ∨
  ∃ vis α₀ α τ_f τs,
    target = .mutLoan vis ℓ α₀ α τ_f τs ∧
    BCValueEndableSource D Δ Γ Alpha τ_f

/-- **A field of a folded ADT inherits the ADT's endable-source evidence.**

    BC sees a folded LLBCα ADT as `T⟨βs, τs'⟩` and has no projection into it, so
    the link between the ADT and its LLBCα field values goes through the
    *declared* field types: `Value.WellFormed` types `vs[i]` against
    `(D.lookup T).fieldTypes n βs τs'` whenever the value is not seen as a
    constructor application, and `BCValueChildSources` carries the endable-source
    evidence of the folded ADT down to those same field types. -/
private theorem BCValueEndableSource_foldedAdt_field {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {T : String} {n? : Option Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    {vs : List Value} {i : Nat}
    (hD : D.WellFormed)
    (hwf : Value.WellFormed D Δ (Γ.killSet Alpha)
      (.adt T n? cons αs τs vs))
    (hcons : cons = false) (hi : i < vs.length)
    (hsource : BCValueEndableSource D Δ Γ Alpha (.adt T αs τs)) :
    BCValueEndableSource D Δ Γ Alpha vs[i].toBC := by
  obtain ⟨⟨_, _, _, n, _, _, hfields⟩, hwfvs, hwfAdt⟩ := hwf
  obtain ⟨hlenf, _, hhas⟩ := hfields _ rfl
  have hiField : i < ((D.lookup T).fieldTypes n αs τs).length := by
    rw [← hlenf]; exact hi
  obtain ⟨τ₀, hto, hsub⟩ := hhas hcons i hi hiField
  refine BCValueEndableSource_mono hD
    (Values.WellFormed.get hwfvs i hi).toBC (hto.toBC_eq ▸ hsub) ?_
  exact BCValueEndableSource_childSources hD hwfAdt hsource n i hiField

private theorem Env.ReorgInvariant.read_endableTarget {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {source target : Value} {π : BC.Path}
    (henv : EnvRead Ω π source)
    (hwf : source.WellFormed D Δ (Γ.killSet Alpha))
    (hvalid : source.AllValidLifetimes Γ)
    (hevidence : source.EndableEvidence D Δ Γ Alpha)
    {P : BC.PathElems} (hread : Read source P target)
    {ℓ : LoanId} (hshape : EndableTargetShape ℓ target)
    (hpred : ∀ {k : LoanId}, BorrowDep Ω k ℓ →
      ∀ {π_l : BC.Path} {vis : Bool} {α₀ α : Lifetime}
        {τ_f : BC.Value} {τs : List BC.Value},
        EnvRead Ω π_l (.mutLoan vis k α₀ α τ_f τs) →
        BCValueEndableSource D Δ Γ Alpha τ_f) :
    EndableTargetFact D Δ Γ Alpha ℓ target := by
  induction hread generalizing π with
  | base hP htarget =>
      subst_vars
      rcases hshape with
        ⟨α₀, α, τ_p, current, heq⟩ |
        ⟨vis, α₀, α, τ_f, τs, heq⟩
      · subst_vars
        left
        refine ⟨α₀, α, τ_p, current, rfl, ?_⟩
        intro hpending
        cases hevidence with
        | endable heq hend =>
            subst_vars
            simpa [Value.Endable, hpending] using hend
        | forgettable heq hforget =>
            subst_vars
            have hsource :
                BCValueEndableSource D Δ Γ Alpha
                  (.mutBorrow α τ_p current.toBC) := by
              exact BCValueEndableSource_of_forgettable
                (by simpa [Value.toBC] using hforget.toBC)
            have hsub :=
              BCValueEndableSource_pending_mutBorrow
                hinv.1 hinv.2.1 hpending
                (by simpa only [Value.toBC] using hwf.toBC) hsource
            exact ⟨current.toBC, ToBC.total (v := current)
              (Value.WellFormed.consIndexed _ hwf.2.2.1), hsub⟩
        | source heq hsource =>
            subst_vars
            have hsource' :
                BCValueEndableSource D Δ Γ Alpha
                  (.mutBorrow α τ_p current.toBC) := by
              simpa [Value.toBC] using hsource
            have hsub :=
              BCValueEndableSource_pending_mutBorrow
                hinv.1 hinv.2.1 hpending
                (by simpa only [Value.toBC] using hwf.toBC) hsource'
            exact ⟨current.toBC, ToBC.total (v := current)
              (Value.WellFormed.consIndexed _ hwf.2.2.1), hsub⟩
      · subst_vars
        right
        refine ⟨vis, α₀, α, τ_f, τs, rfl, ?_⟩
        have hlatest :
            BCValueEndableSource D Δ Γ Alpha
              (latestFuture τ_f τs) := by
          cases hevidence with
          | endable heq hend =>
              subst_vars
              simp only [Value.Endable] at hend
              exact Or.inl
                ⟨latestFuture τ_f τs, .refl rfl,
                  hend,
                  BC.Value.AllLive.latestFuture
                    hvalid.2.2.1 hvalid.2.2.2⟩
          | forgettable heq hforget =>
              subst_vars
              cases vis with
              | true =>
                  /- `ToBc-MutLoan-Visible`: BC sees the loan wrapper, so the
                     future view's evidence is the wrapper's child evidence. -/
                  have hwhole :
                      BCValueEndableSource D Δ Γ Alpha
                        (.mutLoan (some α)
                          (latestFuture τ_f τs)) :=
                    BCValueEndableSource_of_forgettable
                      (by simpa [Value.toBC] using hforget.toBC)
                  simpa [BCValueChildSources] using
                    BCValueEndableSource_childSources
                      hinv.2.2.2.2.2.1.declsWf
                      (by simpa only [Value.toBC] using hwf.toBC) hwhole
              | false =>
                  /- `ToBc-MutLoan-Hidden`: BC sees the future view itself. -/
                  exact BCValueEndableSource_of_forgettable
                    (by simpa [Value.toBC] using hforget.toBC)
          | source heq hsource =>
              subst_vars
              cases vis with
              | true =>
                  have hwhole :
                      BCValueEndableSource D Δ Γ Alpha
                        (.mutLoan (some α)
                          (latestFuture τ_f τs)) := by
                    simpa [Value.toBC] using hsource
                  simpa [BCValueChildSources] using
                    BCValueEndableSource_childSources
                      hinv.2.2.2.2.2.1.declsWf
                      (by simpa only [Value.toBC] using hwf.toBC) hwhole
              | false =>
                  simpa [Value.toBC] using hsource
        exact BCValueEndableSource_mono hinv.2.2.2.2.2.1.declsWf
          hwf.2.2.2.1
          (hwf.2.2.1.baseToLatest hinv.2.2.2.2.2.1.declsWf
            hwf.2.2.2.1) hlatest
  | var hvalue hP hinner ih =>
      subst_vars
      obtain ⟨_, _, hwfInner, _, hfrozen, _⟩ := hwf
      have henv' := henv.append
        (Read.var rfl rfl (Read.base rfl rfl))
      refine ih henv' hwfInner hvalid ?_ hshape
      exact .endable rfl
        (Value.Endable.of_wellFormed_frozen
          (fun γ hmem => by
            change γ ∈ Γ.frozen \ (Alpha : Set Lifetime) at hmem
            exact hmem.1)
          hwfInner hfrozen hinv.2.1)
  | derefBox hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.derefBox rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf hvalid ?_ hshape
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            exact .endable rfl (by
              simpa only [Value.Endable] using hend)
        | forgettable heq hforget =>
            subst_vars
            cases hforget with
            | box htarget hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hforgetInner
            | _ => simp_all
        | source heq hsource =>
            subst_vars
            exact .source rfl (by
              simpa [Value.toBC, BCValueChildSources] using
                BCValueEndableSource_childSources hinv.2.2.2.2.2.1.declsWf
                   (by simpa only [Value.toBC] using hwf.toBC) hsource)
  | @derefMutBorrow v target k α₀ α τ_p current
      projs Pi hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
      have hdep : BorrowDep Ω k ℓ := by
        rcases hshape with
          ⟨β₀, β, σ_p, current, heq⟩ |
          ⟨vis, β₀, β, σ_f, σs, heq⟩
        · exact BorrowDep.mutBorrow henv (heq ▸ hinner)
        · exact BorrowDep.mutLoan henv (heq ▸ hinner)
      obtain ⟨π_l, vis_l, β₀, β, τ_f, τs, hloan,
          hdisjoint, hrelated⟩ :=
        hinv.2.2.2.2.2.1.mbToMl henv
      have hfuture : BCValueEndableSource D Δ Γ Alpha τ_f :=
        hpred hdep hloan
      refine ih henv' hwf.2.2.1 hvalid.2.2.2 ?_ hshape
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            by_cases hpending :
                α = none ∨ BC.LftMem α Alpha
            · have htype :
                  HasType D Δ (Γ.killSet Alpha) current τ_p := by
                simpa [Value.Endable, hpending] using hend
              exact Value.EndableEvidence.of_hasType hinv.2.2.2.2.2.1.declsWf
                hwf.2.2.1 htype hrelated.2 hfuture
            · exact .endable rfl (by
                simpa [Value.Endable, hpending] using hend)
        | forgettable heq hforget =>
            subst_vars
            cases hforget with
            | mutBorrow htarget hto hsub hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hforgetInner
            | mutBorrowEndable htarget hto hsub =>
                injection htarget
                subst_vars
                exact Value.EndableEvidence.of_hasType hinv.2.2.2.2.2.1.declsWf
                  hwf.2.2.1 ⟨_, hto, hsub⟩ hrelated.2 hfuture
            | _ => simp_all
        | source heq hsource =>
            subst_vars
            have hwhole :
                BCValueEndableSource D Δ Γ Alpha
                  (.mutBorrow α τ_p current.toBC) := by
              simpa [Value.toBC] using hsource
            rcases BCValueEndableSource_mutBorrow_current hinv.2.2.2.2.2.1.declsWf
               (by simpa only [Value.toBC] using hwf.toBC) hwhole with
              hcurrentSource | hcurrentSubtype
            · exact .source rfl hcurrentSource
            · exact Value.EndableEvidence.of_hasType hinv.2.2.2.2.2.1.declsWf
                hwf.2.2.1
                ⟨current.toBC, ToBC.total (v := current)
              (Value.WellFormed.consIndexed _ hwf.2.2.1),
                  hcurrentSubtype⟩
                hrelated.2 hfuture
  | deadMutBorrow hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.deadMutBorrow rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.2.2.2.2.1 hvalid.2.2.2
        (.forgettable rfl hwf.2.2.2.1)
        hshape
  | deadShrBorrow hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.deadShrBorrow rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.2.2.2.1 hvalid.2.2
        (.forgettable rfl hwf.2.2.1)
        hshape
  | virtualMutLoan hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.1 hvalid.2.2.1
        (.forgettable rfl hwf.2.2.2.2.1)
        hshape
  | fakeMutLoan hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf hvalid.2 ?_ hshape
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            exact .endable rfl (by
              simpa only [Value.Endable] using hend)
        | forgettable heq hforget =>
            subst_vars
            cases hforget with
            | fakeMutLoan htarget hallow hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hforgetInner
            | _ => simp_all
        | source heq hsource =>
            subst_vars
            exact .source rfl (by
              simpa [Value.toBC, BCValueChildSources] using
                BCValueEndableSource_childSources hinv.2.2.2.2.2.1.declsWf
                   (by simpa only [Value.toBC] using hwf.toBC) hsource)
  | bot hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.bot rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.2.2.1 hvalid
        (.forgettable rfl hwf.1)
        hshape
  | shrLoan hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf hvalid.2 ?_ hshape
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            exact .endable rfl (by
              simpa only [Value.Endable] using hend)
        | forgettable heq hforget =>
            subst_vars
            cases hforget with
            | shrLoan htarget hallow hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hforgetInner
            | _ => simp_all
        | source heq hsource =>
            subst_vars
            exact .source rfl (by
              simpa [Value.toBC, BCValueChildSources] using
                BCValueEndableSource_childSources hinv.2.2.2.2.2.1.declsWf
                   (by simpa only [Value.toBC] using hwf.toBC) hsource)
  | @fieldTuple _ _ component values index _ Q
      hvalue hlookup hP hinner ih =>
      subst hvalue
      have henv' := henv.append
        (Read.fieldTuple rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hwfComponent := Values.WellFormed.get hwf index hi
      have hvalidComponent :=
        Values.AllValidLifetimes.get hvalid index hi
      rw [hget] at hwfComponent hvalidComponent
      refine ih henv' hwfComponent hvalidComponent ?_ hshape
      · cases hevidence with
        | endable heq hend =>
            have hendTuple :
                (Value.tuple values).Endable
                  D Δ Γ Alpha :=
              heq.symm ▸ hend
            simp only [Value.Endable] at hendTuple
            exact .endable rfl
              (by
                have hcomponent :=
                  Values.Endable.get hendTuple index hi
                rwa [hget] at hcomponent)
        | forgettable heq hforget =>
            have hforgetTuple := heq.symm ▸ hforget
            have hforgetComponent :=
              hforgetTuple.tuple_get index hi
            rw [hget] at hforgetComponent
            exact .forgettable rfl hforgetComponent
        | source heq hsource =>
            have hsourceTuple :
                BCValueEndableSource D Δ Γ Alpha
                  (Value.tuple values).toBC :=
              heq.symm ▸ hsource
            exact .source rfl
              (by
                have hs :=
                  BCValueEndableSource_childSources hinv.2.2.2.2.2.1.declsWf
                     (by simpa only [Value.toBC] using hwf.toBC) hsourceTuple
                simp only [Value.toBC, BCValueChildSources] at hs
                have hcomponentSource :=
                  hs index (by simpa using hi)
                simpa only [List.getElem_map, hget] using
                  hcomponentSource)
  | @fieldAdt _ _ component T n? consFlag αs τs values index _ Q
      hvalue hlookup hP hinner ih =>
      subst hvalue
      have henv' := henv.append
        (Read.fieldAdt rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hwfComponent := Values.WellFormed.get hwf.2.1 index hi
      have hvalidComponent :=
        Values.AllValidLifetimes.get hvalid.2.2 index hi
      rw [hget] at hwfComponent hvalidComponent
      refine ih henv' hwfComponent hvalidComponent ?_ hshape
      · cases hevidence with
        | endable heq hend =>
            have hendAdt :
                (Value.adt T n? consFlag αs τs values).Endable
                  D Δ Γ Alpha :=
              heq.symm ▸ hend
            cases consFlag with
            | false =>
                simp only [Value.Endable] at hendAdt
                obtain ⟨⟨hmemT, _, _, n, hn, _, hfields⟩,
                    _, hwfAdt⟩ := hwf
                have hfieldData := hfields
                  ((D.lookup T).fieldTypes n αs τs) rfl
                have hiField :
                    index < ((D.lookup T).fieldTypes n αs τs).length := by
                  rw [← hfieldData.1]
                  exact hi
                have htype :=
                  hfieldData.2.2 rfl index hi hiField
                rw [hget] at htype
                obtain ⟨⟨_, hlenβ, hlenτ⟩, _⟩ :=
                  BC.Value.WellFormed.adt_iff.mp hwfAdt
                have hendBC :
                    (BC.Value.adt T αs τs).Endable
                      D Δ.toBC Γ Alpha :=
                  hendAdt
                simp only [BC.Value.Endable] at hendBC
                have hendField :=
                  BC.TypeDecl.fieldTypes_endable
                    hinv.2.2.2.2.2.1.declsWf hmemT hlenβ
                    hendBC.1
                    (fun hg _ _ =>
                      BC.TyVarForget.tyArg
                        (hinv.2.2.2.2.2.1.declsWf T hmemT).1.2.2.2.2.1
                        hlenτ (hendBC.2.2 hg))
                    (fun _ => BC.Values.EndableSel.tyArg hendBC.2.1)
                    n (List.getElem_mem hiField)
                have hliveField :=
                  BC.TypeDecl.fieldTypes_allLive
                    hvalid.1
                    (BC.Values.AllLive.of_forall hvalid.2.1) n
                    (List.getElem_mem hiField)
                exact Value.EndableEvidence.of_hasType
                  hinv.2.2.2.2.2.1.declsWf hwfComponent htype
                  (.refl rfl)
                  (Or.inl ⟨_, .refl rfl, hendField, hliveField⟩)
            | true =>
                simp only [Value.Endable] at hendAdt
                exact .endable rfl
                  (by
                    have hcomponent :=
                      hendAdt values[index] (List.getElem_mem hi)
                    rwa [hget] at hcomponent)
        | forgettable heq hforget =>
            have hforgetAdt := heq.symm ▸ hforget
            have hcomponent :=
              Forgettable.adt_get hforgetAdt index hi
            rw [hget] at hcomponent
            exact .forgettable rfl hcomponent
        | source heq hsource =>
            have hsourceAdt :
                BCValueEndableSource D Δ Γ Alpha
                  (Value.adt T n? consFlag αs τs values).toBC :=
              heq.symm ▸ hsource
            refine .source rfl ?_
            have hunfold :
                ∀ (n : Nat),
                  n? = some n → consFlag = true →
                  BCValueEndableSource D Δ Γ Alpha component.toBC := by
              intro n hn hcons
              subst hn
              subst hcons
              simp only [Value.toBC] at hsourceAdt
              have hs :=
                BCValueEndableSource_childSources hinv.2.2.2.2.2.1.declsWf
                  (by simpa only [Value.toBC] using hwf.toBC) hsourceAdt
              simp only [BCValueChildSources] at hs
              have hcomponentSource :=
                hs index (by simpa using hi)
              simpa only [List.getElem_map, hget] using
                hcomponentSource
            cases n? with
            | none =>
                exact absurd hwf.1.2.2.2 (by simp)
            | some n =>
                cases consFlag with
                | false =>
                    simp only [Value.toBC] at hsourceAdt
                    simpa only [hget] using
                      BCValueEndableSource_foldedAdt_field
                        hinv.2.2.2.2.2.1.declsWf hwf rfl hi hsourceAdt
                | true => exact hunfold n rfl rfl

private theorem Env.ReorgInvariant.pending_mutBorrow_hasFutureType {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : BC.Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ α₀ α τ_p v))
    (hα₀ : α₀ ∈ Alpha)
    {π_l : BC.Path} {vis : Bool} {α_l : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hloan : EnvRead Ω π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs)) :
    HasType D Δ (Γ.killSet Alpha) v τ_f := by
  let T := {k : LoanId // k ∈ Ω.loanSet}
  let r : T → T → Prop :=
    fun source target => BorrowDep Ω source target
  letI : IsTrans T r := {
    trans := fun _ _ _ h₀ h₁ => h₀.trans h₁
  }
  letI : Std.Irrefl r := {
    irrefl := fun k hcycle =>
      hinv.2.2.2.2.2.2.2 k k.property hcycle
  }
  have hwellFounded : WellFounded r :=
    Finite.wellFounded_of_trans_of_irrefl r
  let Fact : T → Prop := fun id =>
    (∀ {π_b : BC.Path} {α₀ : Lifetime}
        {α : Option Lifetime} {τ_p : BC.Value}
        {current : Value},
        EnvRead Ω π_b
          (.mutBorrow id α₀ α τ_p current) →
        α₀ ∈ Alpha →
        ∀ {π_l : BC.Path} {vis : Bool} {β₀ β : Lifetime}
          {τ_f : BC.Value} {τs : List BC.Value},
          EnvRead Ω π_l
            (.mutLoan vis id β₀ β τ_f τs) →
          HasType D Δ (Γ.killSet Alpha) current τ_f) ∧
    (∀ {π_l : BC.Path} {vis : Bool} {α₀ α : Lifetime}
        {τ_f : BC.Value} {τs : List BC.Value},
        EnvRead Ω π_l
          (.mutLoan vis id α₀ α τ_f τs) →
        BCValueEndableSource D Δ Γ Alpha τ_f)
  have hfact : ∀ id, Fact id := by
    intro id
    apply hwellFounded.induction id
    intro current ih
    have readFact :
        ∀ {π : BC.Path} {target : Value},
          EnvRead Ω π target →
          EndableTargetShape current target →
          EndableTargetFact D Δ Γ Alpha current target := by
      intro π target htarget hshape
      cases htarget with
      | @base root hlook hinner =>
          obtain ⟨binding, hget, hroot⟩ :=
            Option.map_eq_some_iff.mp hlook
          have hmem : binding ∈ Ω.bindings :=
            List.mem_of_getElem? hget
          have hrootRead :
              EnvRead Ω ⟨π.pos, []⟩ root :=
            EnvRead.base hlook (Read.base rfl rfl)
          have hrootWf :=
            hinv.2.2.2.2.2.1.readValue hrootRead
          have hrootValid :=
            hinv.2.2.2.1.read hrootRead
          have hall : Endable D Δ Γ Alpha Ω :=
            hinv.2.2.1
          have hanon :
              Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω :=
            hinv.2.2.2.2.2.2.1
          have hevidence :
              root.EndableEvidence D Δ Γ Alpha := by
            obtain ⟨binder, root'⟩ := binding
            change root' = root at hroot
            subst root'
            cases binder with
            | mk binder ty =>
                cases binder with
                | named x =>
                    have hend :=
                      hall (⟨.named x, ty⟩, root) hmem
                    exact .endable rfl
                      (by simpa [Endable] using hend)
                | anon =>
                    have hforget :=
                      hanon (b := ⟨.anon, ty⟩)
                        (v := root) hmem rfl
                    exact .forgettable rfl hforget
          apply hinv.read_endableTarget hrootRead
            hrootWf hrootValid hevidence hinner hshape
          intro k hdep π_l vis α₀ α τ_f τs hloan
          have hk : k ∈ Ω.loanSet :=
            hdep.source_mem_acyclic
          exact (ih ⟨k, hk⟩ hdep).2 hloan
    constructor
    · intro π_b α₀ α τ_p currentValue
        hborrow hα₀ π_l vis β₀ β τ_f τs hloan
      have htarget :=
        readFact hborrow
          (Or.inl ⟨α₀, α, τ_p, currentValue, rfl⟩)
      have hpromise :
          HasType D Δ (Γ.killSet Alpha) currentValue τ_p := by
        rcases htarget with
          ⟨α'₀, α', τ'_p, current', heq, htype⟩ |
          ⟨vis', α'₀, α', τ'_f, τs', heq, hsource⟩
        · injection heq
          subst_vars
          exact htype
            (hinv.mutBorrow_current_pending hborrow hα₀)
        · simp at heq
      obtain ⟨π'_b, α'_₀, α', τ'_p, current',
          hborrow', hdisjoint, hrelated⟩ :=
        hinv.2.2.2.2.2.1.mlToMb hloan
      have hpath :=
        hinv.2.2.2.2.2.1.mbUnique hborrow hborrow'
      subst π'_b
      have hvalue := EnvRead.det hborrow hborrow'
      injection hvalue
      subst_vars
      obtain ⟨τ_v, hto, hsub⟩ := hpromise
      exact ⟨τ_v, hto,
        BC.Subtype.trans
          hsub hrelated.2⟩
    · intro π_l vis α₀ α τ_f τs hloan
      have htarget :=
        readFact hloan
          (Or.inr ⟨vis, α₀, α, τ_f, τs, rfl⟩)
      rcases htarget with
        ⟨α'₀, α', τ'_p, current', heq, htype⟩ |
        ⟨vis', α'₀, α', τ'_f, τs', heq, hsource⟩
      · simp at heq
      · injection heq
        subst_vars
        exact hsource
  have hℓ : ℓ ∈ Ω.loanSet :=
    hread.loanSet_subset (by
      simp [Value.loanSet, Value.loans])
  exact (hfact ⟨ℓ, hℓ⟩).1 hread hα₀ hloan

inductive Env.HardReady
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω : Env) : Prop where
  | shrBorrow : ∀ {π : BC.Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
      α₀ ∈ Alpha →
      HardReady D Δ Γ Alpha Ω
  | virtualMutLoan : ∀ {π : BC.Path} {α₀ α : Lifetime}
      {v : Value} {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs) →
      α₀ ∈ Alpha →
      v.NoHardPending Alpha →
      HardReady D Δ Γ Alpha Ω
  | mutBorrow : ∀ {π : BC.Path} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p : BC.Value} {v : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v) →
      α₀ ∈ Alpha →
      (∀ {π_l : BC.Path} {vis : Bool} {α_l : Lifetime}
        {τ_f : BC.Value} {τs : List BC.Value},
        EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
        HasType D Δ (Γ.killSet Alpha) v τ_f) →
      v.NoHardPending Alpha →
      HardReady D Δ Γ Alpha Ω

theorem Env.ReorgInvariant.ready_of_hardMutBorrowSet {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hne : (Ω.hardMutBorrowSetFor Alpha).Nonempty) :
    Env.HardReady D Δ Γ Alpha Ω := by
  obtain ⟨ℓ, hℓ, hleaf⟩ :=
    hinv.2.2.2.2.2.2.2.exists_leaf hne
  obtain ⟨π, α₀, α, τ_p, v, hborrow, hα₀⟩ :=
    Env.mem_hardMutBorrowSetFor.mp hℓ
  by_cases hv : 0 < v.hardCount Alpha
  · obtain ⟨Q, r, hread, hhead, hinner⟩ :=
      Value.hardCount_pos_ready_read hv
    have henv : EnvRead Ω (π ++ (.deref :: Q)) r :=
      hborrow.append (.derefMutBorrow rfl rfl hread)
    cases hhead with
    | @mutLoanFixed vis' ℓ' α'₀ α' τ'_f τs' hr hfixed =>
        subst hr
        obtain ⟨π_b, β, τ'_p, v', hborrow',
            hdisj, hβ⟩ :=
          hinv.pending_mutLoan_borrow henv (Or.inl hfixed)
        have hk : ℓ' ∈ Ω.hardMutBorrowSetFor Alpha :=
          Env.mem_hardMutBorrowSetFor.mpr
            ⟨π_b, α'₀, β, τ'_p, v', hborrow', hβ⟩
        exact (hleaf ℓ' hk
          (BorrowDep.mutLoan hborrow hread)).elim
    | @mutLoanCurrent vis' ℓ' α'₀ α' τ'_f τs' hr hcurrent =>
        subst hr
        obtain ⟨π_b, β, τ'_p, v', hborrow',
            hdisj, hβ⟩ :=
          hinv.pending_mutLoan_borrow henv (Or.inr hcurrent)
        have hk : ℓ' ∈ Ω.hardMutBorrowSetFor Alpha :=
          Env.mem_hardMutBorrowSetFor.mpr
            ⟨π_b, α'₀, β, τ'_p, v', hborrow', hβ⟩
        exact (hleaf ℓ' hk
          (BorrowDep.mutLoan hborrow hread)).elim
    | @mutBorrow ℓ' α'₀ α' τ'_p v' hr hfixed =>
        subst hr
        have hk : ℓ' ∈ Ω.hardMutBorrowSetFor Alpha :=
          Env.mem_hardMutBorrowSetFor.mpr
            ⟨π ++ (.deref :: Q), α'₀, α',
              τ'_p, v', henv, hfixed⟩
        exact (hleaf ℓ' hk
          (BorrowDep.mutBorrow hborrow hread)).elim
    | @virtualMutLoanFixed α'₀ α' v' τ'_f τs' hr hfixed =>
        subst hr
        exact .virtualMutLoan henv hfixed hinner
    | @virtualMutLoanCurrent α'₀ α' v' τ'_f τs' hr hcurrent =>
        subst hr
        have hvalid := hinv.2.2.2.1.read henv
        have hfixed : α'₀ ∈ Alpha := by
          by_contra hnot
          have hlive : BC.LftLive (Γ.killSet Alpha) α'₀ :=
            ⟨hvalid.1, hnot⟩
          have hle :=
            (hinv.2.2.2.2.2.1.readValue henv).2.1
          have hlive' :=
            (BC.IsEndableLftGroup.killSet_wellFormed
              hinv.2.1 hinv.1).2 α'₀ α' hlive hle
          exact hlive'.2 hcurrent
        exact .virtualMutLoan henv hfixed hinner
    | @shrBorrow ℓ' P' α'₀ τ'₀ α' τ' hr hfixed =>
        subst hr
        exact .shrBorrow henv hfixed
  · have hzero : v.hardCount Alpha = 0 :=
      Nat.eq_zero_of_not_pos hv
    have hhard :=
      Value.hardCount_eq_zero.mp hzero
    have hfuture : ∀ {π_l : BC.Path} {vis : Bool} {α_l : Lifetime}
        {τ_f : BC.Value} {τs : List BC.Value},
        EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
        HasType D Δ (Γ.killSet Alpha) v τ_f := by
      intro π_l vis α_l τ_f τs hloan
      exact hinv.pending_mutBorrow_hasFutureType
        hborrow hα₀ hloan
    exact .mutBorrow hborrow hα₀ hfuture hhard

theorem Env.ReorgInvariant.exists_hardReady {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hpos : 0 < Ω.hardCount Alpha) :
    Env.HardReady D Δ Γ Alpha Ω := by
  by_cases hne : (Ω.hardMutBorrowSetFor Alpha).Nonempty
  · exact hinv.ready_of_hardMutBorrowSet hne
  · obtain ⟨π, r, hread, hhead, hinner⟩ :=
      Env.hardCount_pos_ready_read hpos
    cases hhead with
    | @mutLoanFixed vis' ℓ' α'₀ α' τ'_f τs' hr hfixed =>
        subst hr
        obtain ⟨π_b, β, τ_p, v, hborrow, hdisj, hα₀⟩ :=
          hinv.pending_mutLoan_borrow hread (Or.inl hfixed)
        exact (hne ⟨ℓ', Env.mem_hardMutBorrowSetFor.mpr
          ⟨π_b, α'₀, β, τ_p, v, hborrow, hα₀⟩⟩).elim
    | @mutLoanCurrent vis' ℓ' α'₀ α' τ'_f τs' hr hcurrent =>
        subst hr
        obtain ⟨π_b, β, τ_p, v, hborrow, hdisj, hα₀⟩ :=
          hinv.pending_mutLoan_borrow hread (Or.inr hcurrent)
        exact (hne ⟨ℓ', Env.mem_hardMutBorrowSetFor.mpr
          ⟨π_b, α'₀, β, τ_p, v, hborrow, hα₀⟩⟩).elim
    | @mutBorrow ℓ' α'₀ α' τ'_p v' hr hfixed =>
        subst hr
        exact (hne ⟨ℓ', Env.mem_hardMutBorrowSetFor.mpr
          ⟨π, α'₀, α', τ'_p, v', hread, hfixed⟩⟩).elim
    | @virtualMutLoanFixed α'₀ α' v' τ'_f τs' hr hfixed =>
        subst hr
        exact .virtualMutLoan hread hfixed hinner
    | @virtualMutLoanCurrent α'₀ α' v' τ'_f τs' hr hcurrent =>
        subst hr
        have hvalid := hinv.2.2.2.1.read hread
        have hfixed : α'₀ ∈ Alpha := by
          by_contra hnot
          have hlive : BC.LftLive (Γ.killSet Alpha) α'₀ :=
            ⟨hvalid.1, hnot⟩
          have hle :=
            (hinv.2.2.2.2.2.1.readValue hread).2.1
          have hlive' :=
            (BC.IsEndableLftGroup.killSet_wellFormed
              hinv.2.1 hinv.1).2 α'₀ α' hlive hle
          exact hlive'.2 hcurrent
        exact .virtualMutLoan hread hfixed hinner
    | @shrBorrow ℓ' P' α'₀ τ'₀ α' τ' hr hfixed =>
        subst hr
        exact .shrBorrow hread hfixed

theorem Env.HardReady.perform {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hready : Env.HardReady D Δ Γ Alpha Ω)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow Alpha) :
    ∃ Ω',
      ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow Alpha ∧
      Ω'.pendingCount Alpha < Ω.pendingCount Alpha ∧
      BC.Env.EndLifetimes D Alpha Ω'.toBC Ω'_r := by
  cases hready with
  | shrBorrow hread hα₀ =>
      exact (hnosb hread hα₀).elim
  | virtualMutLoan hread hα₀ hhard =>
      obtain ⟨Ω', v, α, hsteps, hread',
          hvalid, hnone, hlt, htarget, hinv', hnosb'⟩ :=
        hinv.end_virtualMutLoan hread hα₀ hhard hnosb
      exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩
  | mutBorrow hread hα₀ hfuture hhard =>
      rcases hinv.end_mutBorrow hread hα₀ hfuture hhard hnosb with
        ⟨π_l, Ω', v, α, τ_p, τ_c,
          hsteps, hborrow, hloan, hvalid, hnone, hlt,
          htarget, hinv', hnosb'⟩ |
        ⟨Ω', ℓ, τ_p, τ_c, v_c,
          hsteps, hborrow, hvalid, hlt, htarget, hinv', hnosb'⟩
      · exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩
      · exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩

theorem Env.ReorgInvariant.runHard {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow Alpha) :
    ∃ Ω',
      ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow Alpha ∧
      Ω'.AllNoHard Alpha := by
  induction hmeasure : Ω.pendingCount Alpha using
      Nat.strong_induction_on generalizing Ω with
  | h n ih =>
    by_cases hzero : Ω.hardCount Alpha = 0
    · exact ⟨Ω, .refl, hinv, hnosb,
        Env.hardCount_eq_zero.mp hzero⟩
    · have hpos : 0 < Ω.hardCount Alpha :=
        Nat.pos_of_ne_zero hzero
      have hready := hinv.exists_hardReady hpos
      obtain ⟨Ω₁, hsteps, hinv₁, hnosb₁,
          hlt, htarget⟩ :=
        hready.perform hinv hnosb
      obtain ⟨Ω', hrest, hinv', hnosb', hhard'⟩ :=
        ih (Ω₁.pendingCount Alpha) (by omega)
          hinv₁ hnosb₁ rfl
      exact ⟨Ω', hsteps.trans hrest,
        hinv', hnosb', hhard'⟩

end BorrowCheck.LLBCA
