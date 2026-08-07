import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HardStep

namespace BorrowCheck.LLBCA

noncomputable def Value.hardCount
    (Alpha : Finset Lifetime) : Value → Nat
  | .lit _ => 0
  | .pair v₀ v₁ =>
      v₀.hardCount Alpha + v₁.hardCount Alpha
  | .mutLoan _ α₀ α _ _ =>
      (if α₀ ∈ Alpha then 1 else 0) +
      (if α ∈ Alpha then 1 else 0)
  | .mutBorrow _ α₀ _ _ v =>
      (if α₀ ∈ Alpha then 1 else 0) +
      v.hardCount Alpha
  | .deadMutBorrow _ _ _ none => 0
  | .deadMutBorrow _ _ _ (some v) => v.hardCount Alpha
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
  | .bot none _ => 0
  | .bot (some v) _ => v.hardCount Alpha

noncomputable def Env.hardCount
    (Alpha : Finset Lifetime) (Ω : Env) : Nat :=
  (Ω.bindings.map fun p => p.2.hardCount Alpha).sum

@[simp] theorem Value.hardCount_eq_zero
    {Alpha : Finset Lifetime} :
    ∀ {v : Value},
      v.hardCount Alpha = 0 ↔ v.NoHardPending Alpha := by
  intro v
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit =>
        simp [Value.hardCount, Value.NoHardPending]
    | pair v₀ v₁ =>
        rw [Value.hardCount]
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
        · simp [Value.hardCount, Value.NoHardPending, hα₀]
        · by_cases hα : α ∈ Alpha
          · simp [Value.hardCount, Value.NoHardPending,
              hα₀, hα]
          · simp [Value.hardCount, Value.NoHardPending,
              hα₀, hα]
    | mutBorrow ℓ α₀ α τ_p w =>
        have hi := ih w.depth (by
          simp [Value.depth] at hdepth ⊢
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
              ih w.depth (by
                simp [Value.depth] at hdepth ⊢
                omega) rfl
    | virtualMutLoan α₀ α w τ_f τs =>
        have hi := ih w.depth (by
          simp [Value.depth] at hdepth ⊢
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
          ih w.depth (by
            simp [Value.depth] at hdepth ⊢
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
              ih w.depth (by
                simp [Value.depth] at hdepth ⊢
                omega) rfl
    | bot inner τ =>
        cases inner with
        | none =>
            simp [Value.hardCount, Value.NoHardPending]
        | some w =>
            simpa [Value.hardCount, Value.NoHardPending] using
              ih w.depth (by
                simp [Value.depth] at hdepth ⊢
                omega) rfl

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
      target = .mutLoan ℓ α₀ α τ_f τs →
      α₀ ∈ Alpha → HardHead Alpha target
  | mutLoanCurrent :
      target = .mutLoan ℓ α₀ α τ_f τs →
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
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit =>
        simp [Value.hardCount] at hpos
    | pair v₀ v₁ =>
        simp only [Value.hardCount] at hpos
        by_cases h₀ : 0 < v₀.hardCount Alpha
        · obtain ⟨Q, r, hr, hh, hf⟩ :=
            ih v₀.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) h₀ rfl
          exact ⟨.fst :: Q, r,
            .fieldFst rfl rfl hr, hh, hf⟩
        · have hz : v₀.hardCount Alpha = 0 :=
            Nat.eq_zero_of_not_pos h₀
          have h₁ : 0 < v₁.hardCount Alpha := by omega
          obtain ⟨Q, r, hr, hh, hf⟩ :=
            ih v₁.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) h₁ rfl
          exact ⟨.snd :: Q, r,
            .fieldSnd rfl rfl hr, hh, hf⟩
    | mutLoan ℓ α₀ α τ_f τs =>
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
            ih w.depth (by
              simp [Value.depth] at hdepth ⊢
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
              ih w.depth (by
                simp [Value.depth] at hdepth ⊢
                omega) (by simpa [Value.hardCount] using hpos) rfl
            exact ⟨.bot :: Q, r,
              .deadMutBorrow rfl rfl hr, hh, hf⟩
    | virtualMutLoan α₀ α w τ_f τs =>
        simp only [Value.hardCount] at hpos
        by_cases hw : 0 < w.hardCount Alpha
        · obtain ⟨Q, r, hr, hh, hf⟩ :=
            ih w.depth (by
              simp [Value.depth] at hdepth ⊢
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
          ih w.depth (by
            simp [Value.depth] at hdepth ⊢
            omega) (by simpa [Value.hardCount] using hpos) rfl
        exact ⟨.loan :: Q, r,
          .fakeMutLoan rfl rfl hr, hh, hf⟩
    | shrLoan ℓ α w =>
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih w.depth (by
            simp [Value.depth] at hdepth ⊢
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
              ih w.depth (by
                simp [Value.depth] at hdepth ⊢
                omega) (by simpa [Value.hardCount] using hpos) rfl
            exact ⟨.bot :: Q, r,
              .deadShrBorrow rfl rfl hr, hh, hf⟩
    | box w =>
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih w.depth (by
            simp [Value.depth] at hdepth ⊢
            omega) (by simpa [Value.hardCount] using hpos) rfl
        exact ⟨.deref :: Q, r,
          .derefBox rfl rfl hr, hh, hf⟩
    | bot inner τ =>
        cases inner with
        | none =>
            simp [Value.hardCount] at hpos
        | some w =>
            obtain ⟨Q, r, hr, hh, hf⟩ :=
              ih w.depth (by
                simp [Value.depth] at hdepth ⊢
                omega) (by simpa [Value.hardCount] using hpos) rfl
            exact ⟨.bot :: Q, r,
              .bot rfl rfl hr, hh, hf⟩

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

private theorem Env.WellFormed.readValue
    {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormed Γ Ω)
    {π : BC.Path} {v : Value} (hread : EnvRead Ω π v) :
    v.WellFormed Γ := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hv⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hroot := hwf.bindingsWf p
        (List.mem_of_getElem? hp)
      rw [hv] at hroot
      exact hroot.read hinner

theorem Env.ReorgInvariant.pending_mutLoan_borrow
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant Γ Alpha Ω'_r Ω)
    {π_l : BC.Path} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hloan : EnvRead Ω π_l (.mutLoan ℓ α₀ α τ_f τs))
    (hpending : α₀ ∈ Alpha ∨ α ∈ Alpha) :
    ∃ (π_b : BC.Path) (β : Option Lifetime)
      (τ_p : BC.Value) (v : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ β τ_p v) ∧
      BC.Path.Disjoint π_l π_b ∧
      α₀ ∈ Alpha := by
  obtain ⟨π_b, β₀, β, τ_p, v, hborrow,
      hdisj, hrelated⟩ :=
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
  exact ⟨π_b, β, τ_p, v, hborrow, hdisj, hα₀⟩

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

private theorem Env.ReorgInvariant.pending_mutBorrow_hasType
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant Γ Alpha Ω'_r Ω)
    {π : BC.Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ α₀ α τ_p v))
    (hα₀ : α₀ ∈ Alpha)
    (hhard : v.NoHardPending Alpha)
    (hleaf : ∀ k ∈ Ω.hardMutBorrowSetFor Alpha,
      ¬ BorrowDep Ω ℓ k) :
    HasType (Γ.killSet Alpha) v τ_p := by
  sorry

inductive Env.HardReady
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω : Env) : Prop where
  | shrBorrow : ∀ {π : BC.Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
      α₀ ∈ Alpha →
      HardReady Γ Alpha Ω
  | virtualMutLoan : ∀ {π : BC.Path} {α₀ α : Lifetime}
      {v : Value} {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs) →
      α₀ ∈ Alpha →
      v.NoHardPending Alpha →
      HardReady Γ Alpha Ω
  | mutBorrow : ∀ {π : BC.Path} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p : BC.Value} {v : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v) →
      α₀ ∈ Alpha →
      HasType (Γ.killSet Alpha) v τ_p →
      v.NoHardPending Alpha →
      HardReady Γ Alpha Ω

theorem Env.ReorgInvariant.ready_of_hardMutBorrowSet
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant Γ Alpha Ω'_r Ω)
    (hne : (Ω.hardMutBorrowSetFor Alpha).Nonempty) :
    Env.HardReady Γ Alpha Ω := by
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
    | @mutLoanFixed ℓ' α'₀ α' τ'_f τs' hr hfixed =>
        subst hr
        obtain ⟨π_b, β, τ'_p, v', hborrow',
            hdisj, hβ⟩ :=
          hinv.pending_mutLoan_borrow henv (Or.inl hfixed)
        have hk : ℓ' ∈ Ω.hardMutBorrowSetFor Alpha :=
          Env.mem_hardMutBorrowSetFor.mpr
            ⟨π_b, α'₀, β, τ'_p, v', hborrow', hβ⟩
        exact (hleaf ℓ' hk
          (BorrowDep.mutLoan hborrow hread)).elim
    | @mutLoanCurrent ℓ' α'₀ α' τ'_f τs' hr hcurrent =>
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
    have htyped :=
      hinv.pending_mutBorrow_hasType
        hborrow hα₀ hhard hleaf
    exact .mutBorrow hborrow hα₀ htyped hhard

theorem Env.ReorgInvariant.exists_hardReady
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant Γ Alpha Ω'_r Ω)
    (hpos : 0 < Ω.hardCount Alpha) :
    Env.HardReady Γ Alpha Ω := by
  by_cases hne : (Ω.hardMutBorrowSetFor Alpha).Nonempty
  · exact hinv.ready_of_hardMutBorrowSet hne
  · obtain ⟨π, r, hread, hhead, hinner⟩ :=
      Env.hardCount_pos_ready_read hpos
    cases hhead with
    | @mutLoanFixed ℓ' α'₀ α' τ'_f τs' hr hfixed =>
        subst hr
        obtain ⟨π_b, β, τ_p, v, hborrow, hdisj, hα₀⟩ :=
          hinv.pending_mutLoan_borrow hread (Or.inl hfixed)
        exact (hne ⟨ℓ', Env.mem_hardMutBorrowSetFor.mpr
          ⟨π_b, α'₀, β, τ_p, v, hborrow, hα₀⟩⟩).elim
    | @mutLoanCurrent ℓ' α'₀ α' τ'_f τs' hr hcurrent =>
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

theorem Env.HardReady.perform
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hready : Env.HardReady Γ Alpha Ω)
    (hinv : Env.ReorgInvariant Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow Alpha) :
    ∃ Ω',
      ReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' ∧
      Env.ReorgInvariant Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow Alpha ∧
      Ω'.pendingCount Alpha < Ω.pendingCount Alpha ∧
      BC.Env.EndLifetimes Alpha Ω'.toBC Ω'_r := by
  cases hready with
  | shrBorrow hread hα₀ =>
      exact (hnosb hread hα₀).elim
  | virtualMutLoan hread hα₀ hhard =>
      obtain ⟨Ω', v, α, hsteps, hread',
          hvalid, hnone, hlt, htarget, hinv', hnosb'⟩ :=
        hinv.end_virtualMutLoan hread hα₀ hhard hnosb
      exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩
  | mutBorrow hread hα₀ htyped hhard =>
      obtain ⟨π_l, Ω', v, α, τ_p, τ_c,
          hsteps, hborrow, hloan, hvalid, hnone, hlt,
          htarget, hinv', hnosb'⟩ :=
        hinv.end_mutBorrow hread hα₀ htyped hhard hnosb
      exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩

theorem Env.ReorgInvariant.runHard
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow Alpha) :
    ∃ Ω',
      ReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' ∧
      Env.ReorgInvariant Γ Alpha Ω'_r Ω' ∧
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
