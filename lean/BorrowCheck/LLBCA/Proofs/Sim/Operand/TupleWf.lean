/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand.TupleWf — `wf_pair_of_stack`.

  The tuple operand rule holds the first component `v₁` as an anonymous binding while evaluating
  the second, so the second operand's result environment is
  `consAnon v₂ (consAnon v₁ Ω)` — two anonymous bindings stacked over `Ω`. The tuple result value
  is `pair v₁ v₂`, whose well-formedness is `WellFormed (consAnon (pair v₁ v₂) Ω)`. These two
  environments have the *same* loan/borrow structure (two separate anon bindings vs. one anon pair
  binding), so `Env.WellFormedAndLive` transfers between them.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Invariant
import BorrowCheck.LLBCA.Proofs.Sim.EnvLemmas
import BorrowCheck.LLBCA.Proofs.Path

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

/-- Correspondence between a path into `consAnon (pair v₁ v₂) Ω` (the pair form) and a path into
    `consAnon v₂ (consAnon v₁ Ω)` (the stacked form). Position 0 splits into `fst`→position 1
    (`v₁`) and `snd`→position 0 (`v₂`); positions `k+1` shift to `k+2`. -/
def PairStackCorr (σp σs : Path) : Prop :=
  (∃ Q, σp = ⟨0, PathElem.fst :: Q⟩ ∧ σs = ⟨1, Q⟩) ∨
  (∃ Q, σp = ⟨0, PathElem.snd :: Q⟩ ∧ σs = ⟨0, Q⟩) ∨
  (∃ k Q, σp = ⟨k + 1, Q⟩ ∧ σs = ⟨k + 2, Q⟩)

theorem pairStackCorr_isPrefix {σp σs σp' σs' : Path}
    (h : PairStackCorr σp σs) (h' : PairStackCorr σp' σs')
    (hpre : Path.IsPrefix σp σp') : Path.IsPrefix σs σs' := by
  simp only [Path.IsPrefix] at hpre ⊢
  obtain ⟨hpos, hproj⟩ := hpre
  rcases h with ⟨Q, rfl, rfl⟩ | ⟨Q, rfl, rfl⟩ | ⟨k, Q, rfl, rfl⟩ <;>
    rcases h' with ⟨Q', rfl, rfl⟩ | ⟨Q', rfl, rfl⟩ | ⟨k', Q', rfl, rfl⟩ <;>
    simp_all [List.cons_prefix_cons]

theorem pairStackCorr_disj {σp σs σp' σs' : Path}
    (h : PairStackCorr σp σs) (h' : PairStackCorr σp' σs')
    (hd : Path.Disjoint σs σs') : Path.Disjoint σp σp' := by
  simp only [Path.Disjoint] at hd ⊢
  exact ⟨fun hp => hd.1 (pairStackCorr_isPrefix h h' hp),
         fun hp => hd.2 (pairStackCorr_isPrefix h' h hp)⟩

/-- `σs` determines `σp` (the correspondence is injective in its first argument). -/
theorem pairStackCorr_inj {σp σp' σs : Path}
    (h : PairStackCorr σp σs) (h' : PairStackCorr σp' σs) : σp = σp' := by
  rcases h with ⟨Q, rfl, rfl⟩ | ⟨Q, rfl, rfl⟩ | ⟨k, Q, rfl, rfl⟩ <;>
    rcases h' with ⟨Q', he, hs⟩ | ⟨Q', he, hs⟩ | ⟨k', Q', he, hs⟩ <;>
    simp_all

theorem PairStackCorr.append {σp σs : Path}
    (h : PairStackCorr σp σs) (e : PathElem) :
    PairStackCorr (σp ++ [e]) (σs ++ [e]) := by
  rcases h with ⟨Q, rfl, rfl⟩ | ⟨Q, rfl, rfl⟩ | ⟨k, Q, rfl, rfl⟩
  · exact Or.inl ⟨Q ++ [e], rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨Q ++ [e], rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨k, Q ++ [e], rfl, rfl⟩)

/-- A read of the pair form is either the whole pair (at `⟨0, []⟩`) or corresponds to a read of
    the stacked form. -/
theorem envRead_pair_to_stack {v₁ v₂ r : Value} {Ω : Env} {σp : Path}
    (h : EnvRead (Env.consAnon (.pair v₁ v₂) Ω) σp r) :
    (σp = ⟨0, []⟩ ∧ r = .pair v₁ v₂) ∨
    ∃ σs, PairStackCorr σp σs ∧ EnvRead (Env.consAnon v₂ (Env.consAnon v₁ Ω)) σs r := by
  obtain ⟨pos, projs⟩ := σp
  cases pos with
  | zero =>
      rw [consAnon_envRead_zero] at h
      cases h with
      | base hp he => subst hp; subst he; exact Or.inl ⟨rfl, rfl⟩
      | fieldFst hv0 hpr hrd =>
          injection hv0 with e1 e2; subst e1; subst e2; subst hpr
          refine Or.inr ⟨⟨1, _⟩, Or.inl ⟨_, rfl, rfl⟩, ?_⟩
          rw [consAnon_envRead_succ, consAnon_envRead_zero]; exact hrd
      | fieldSnd hv0 hpr hrd =>
          injection hv0 with e1 e2; subst e1; subst e2; subst hpr
          refine Or.inr ⟨⟨0, _⟩, Or.inr (Or.inl ⟨_, rfl, rfl⟩), ?_⟩
          rw [consAnon_envRead_zero]; exact hrd
      | derefBox hv0 _ _ => simp at hv0
      | derefMutBorrow hv0 _ _ => simp at hv0
      | virtualMutLoan hv0 _ _ => simp at hv0
      | bot hv0 _ _ => simp at hv0
      | shrLoan hv0 _ _ => simp at hv0
  | succ k =>
      rw [consAnon_envRead_succ] at h
      refine Or.inr ⟨⟨k + 2, projs⟩, Or.inr (Or.inr ⟨k, projs, rfl, rfl⟩), ?_⟩
      rw [consAnon_envRead_succ, consAnon_envRead_succ]; exact h

/-- Every read of the stacked form corresponds to a read of the pair form. -/
theorem envRead_stack_to_pair {v₁ v₂ r : Value} {Ω : Env} {σs : Path}
    (h : EnvRead (Env.consAnon v₂ (Env.consAnon v₁ Ω)) σs r) :
    ∃ σp, PairStackCorr σp σs ∧ EnvRead (Env.consAnon (.pair v₁ v₂) Ω) σp r := by
  obtain ⟨pos, projs⟩ := σs
  cases pos with
  | zero =>
      rw [consAnon_envRead_zero] at h
      refine ⟨⟨0, PathElem.snd :: projs⟩, Or.inr (Or.inl ⟨_, rfl, rfl⟩), ?_⟩
      rw [consAnon_envRead_zero]; exact Read.fieldSnd rfl rfl h
  | succ k =>
      cases k with
      | zero =>
          rw [consAnon_envRead_succ, consAnon_envRead_zero] at h
          refine ⟨⟨0, PathElem.fst :: projs⟩, Or.inl ⟨_, rfl, rfl⟩, ?_⟩
          rw [consAnon_envRead_zero]; exact Read.fieldFst rfl rfl h
      | succ j =>
          rw [consAnon_envRead_succ, consAnon_envRead_succ] at h
          refine ⟨⟨j + 1, projs⟩, Or.inr (Or.inr ⟨j, projs, rfl, rfl⟩), ?_⟩
          rw [consAnon_envRead_succ]; exact h

theorem PlaceEval.stack_to_pair {Γ : LftCtx} {v₁ v₂ w w' : Value} {Ω : Env}
    {σp σs σs' : Path} {P : Projs} {k : Capa}
    (hcorr : PairStackCorr σp σs)
    (h : PlaceEval Γ (Env.consAnon v₂ (Env.consAnon v₁ Ω))
      σs w P k w' σs') :
    ∃ σp', PairStackCorr σp' σs' ∧
      PlaceEval Γ (Env.consAnon (.pair v₁ v₂) Ω) σp w P k w' σp' := by
  induction h generalizing σp with
  | base hP hv =>
      exact ⟨σp, hcorr, PlaceEval.base hP hv⟩
  | derefBox hv hP _ ih =>
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .deref)
      exact ⟨σp', hcorr', PlaceEval.derefBox hv hP hpe⟩
  | derefMutBorrow hv hP hk _ ih =>
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .deref)
      refine ⟨σp', hcorr', PlaceEval.derefMutBorrow hv hP ?_ hpe⟩
      rcases hk with hk | hk | hk
      · exact Or.inl hk
      · exact Or.inr (Or.inl hk)
      · exact Or.inr (Or.inr hk)
  | derefMutBorrowDerefCapa hv hP hk hread hle _ ih =>
      obtain ⟨π_l', _, hread'⟩ := envRead_stack_to_pair hread
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .deref)
      exact ⟨σp', hcorr',
        PlaceEval.derefMutBorrowDerefCapa hv hP hk hread' hle hpe⟩
  | derefShrBorrow hv hread hPk hk _ ih =>
      obtain ⟨π_l, hcorr_l, hread_l⟩ := envRead_stack_to_pair hread
      obtain ⟨σp', hcorr', hpe⟩ := ih hcorr_l
      exact ⟨σp', hcorr',
        PlaceEval.derefShrBorrow hv hread_l hPk hk hpe⟩
  | enterSharedLoan hv hk _ ih =>
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .loan)
      exact ⟨σp', hcorr', PlaceEval.enterSharedLoan hv hk hpe⟩
  | enterVirtualMutLoan hv hk _ ih =>
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .loan)
      exact ⟨σp', hcorr', PlaceEval.enterVirtualMutLoan hv hk hpe⟩
  | enterVirtualBottom hv _ ih =>
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .bot)
      exact ⟨σp', hcorr', PlaceEval.enterVirtualBottom hv hpe⟩
  | fieldFst hv hP _ ih =>
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .fst)
      exact ⟨σp', hcorr', PlaceEval.fieldFst hv hP hpe⟩
  | fieldSnd hv hP _ ih =>
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .snd)
      exact ⟨σp', hcorr', PlaceEval.fieldSnd hv hP hpe⟩

theorem SharedSubtypeVT.stack_to_pair {Γ : LftCtx} {v₁ v₂ v : Value}
    {Ω : Env} {τ : BC.Value}
    (h : SharedSubtypeVT Γ (Env.consAnon v₂ (Env.consAnon v₁ Ω)) v τ) :
    SharedSubtypeVT Γ (Env.consAnon (.pair v₁ v₂) Ω) v τ := by
  generalize hΩ' : Env.consAnon v₂ (Env.consAnon v₁ Ω) = Ω' at h
  induction h generalizing Ω with
  | lit hv hτ hty => exact .lit hv hτ hty
  | pair hv hτ _ _ ih₁ ih₂ => exact .pair hv hτ (ih₁ hΩ') (ih₂ hΩ')
  | mutBorrow hv hτ hEl hge hc _ ih =>
      rw [← hΩ'] at hEl
      obtain ⟨_, _, hEl'⟩ := envRead_stack_to_pair hEl
      exact .mutBorrow hv hτ hEl' hge hc (ih hΩ')
  | shrBorrow hv hτ hEl hpe _ hle ih =>
      rw [← hΩ'] at hEl hpe
      obtain ⟨π_l, hcorr_l, hEl'⟩ := envRead_stack_to_pair hEl
      obtain ⟨π', hcorr', hpe'⟩ := hpe.stack_to_pair hcorr_l
      exact .shrBorrow hv hτ hEl' hpe' (ih hΩ') hle
  | mutLoan hv hτ hle hs => exact .mutLoan hv hτ hle hs
  | virtualMutLoan hv hτ hle hs => exact .virtualMutLoan hv hτ hle hs
  | virtualMutLoanSkip hv _ ih => exact .virtualMutLoanSkip hv (ih hΩ')
  | virtualMutLoanDeadLeft hv hd hs => exact .virtualMutLoanDeadLeft hv hd hs
  | mutBorrowDeadRight hτ _ hd hc ih =>
      exact .mutBorrowDeadRight hτ (ih hΩ') hd hc
  | shrBorrowDeadRight hτ _ hd hc ih =>
      exact .shrBorrowDeadRight hτ (ih hΩ') hd hc
  | shrLoan hv hτ hle _ ih => exact .shrLoan hv hτ hle (ih hΩ')
  | box hv hτ _ ih => exact .box hv hτ (ih hΩ')
  | botBot hv hτ hc => exact .botBot hv hτ hc
  | botEnter hv _ ih => exact .botEnter hv (ih hΩ')
  | bot hτ _ hc ih => exact .bot hτ (ih hΩ') hc
  | mutLoanDeadLeft hv hd hs => exact .mutLoanDeadLeft hv hd hs
  | shrLoanLeft hv _ ih => exact .shrLoanLeft hv (ih hΩ')
  | mutLoanRight hτ _ ih => exact .mutLoanRight hτ (ih hΩ')
  | shrLoanDeadRight hτ hd _ ih => exact .shrLoanDeadRight hτ hd (ih hΩ')

theorem Value.PartialMutBorrowLinked.pair_of_stack
    {Γ : LftCtx} {Ω : Env} {v v₁ v₂ : Value}
    (h : v.PartialMutBorrowLinked Γ
      (Env.consAnon v₂ (Env.consAnon v₁ Ω))) :
    v.PartialMutBorrowLinked Γ (Env.consAnon (.pair v₁ v₂) Ω) := by
  intro Q ℓ β τ_p v_c hread
  obtain ⟨σs, α_s, α, τ_s, τ_f, hloan, hle⟩ := h hread
  obtain ⟨σp, hcorr, hloan'⟩ := envRead_stack_to_pair hloan
  exact ⟨σp, α_s, α, τ_s, τ_f, hloan', hle⟩

theorem PartialSubtypeVT.pair_of_stack
    {Γ : LftCtx} {Ω : Env} {v v₁ v₂ : Value} {τ : BC.Value}
    (h : PartialSubtypeVT Γ
      (Env.consAnon v₂ (Env.consAnon v₁ Ω)) v τ) :
    PartialSubtypeVT Γ (Env.consAnon (.pair v₁ v₂) Ω) v τ := by
  apply h.mapEnv
  exact {
    mutLoan := fun hread => by
      obtain ⟨σp, hcorr, hread'⟩ := envRead_stack_to_pair hread
      exact ⟨σp, hread'⟩
    shrLoanPlace := fun hread hplace => by
      obtain ⟨σp, hcorr, hread'⟩ := envRead_stack_to_pair hread
      obtain ⟨σp', hcorr', hplace'⟩ :=
        PlaceEval.stack_to_pair hcorr hplace
      exact ⟨σp, σp', hread', hplace'⟩
  }

theorem PartialForgettable.pair_of_stack
    {Γ : LftCtx} {Ω : Env} {v v₁ v₂ : Value}
    {track : Option Lifetime}
    (h : PartialForgettable Γ
      (Env.consAnon v₂ (Env.consAnon v₁ Ω)) track v) :
    PartialForgettable Γ (Env.consAnon (.pair v₁ v₂) Ω) track v := by
  apply h.mapEnv
  exact {
    mutLoan := fun hread => by
      obtain ⟨σp, hcorr, hread'⟩ := envRead_stack_to_pair hread
      exact ⟨σp, hread'⟩
    shrLoanPlace := fun hread hplace => by
      obtain ⟨σp, hcorr, hread'⟩ := envRead_stack_to_pair hread
      obtain ⟨σp', hcorr', hplace'⟩ :=
        PlaceEval.stack_to_pair hcorr hplace
      exact ⟨σp, σp', hread', hplace'⟩
  }

theorem Env.VirtualBottomPartiallyForgettable.pair_of_stack
    {Γ : LftCtx} {Ω : Env} {v₁ v₂ : Value}
    (h : Env.VirtualBottomPartiallyForgettable Γ
      (Env.consAnon v₂ (Env.consAnon v₁ Ω))) :
    Env.VirtualBottomPartiallyForgettable Γ
      (Env.consAnon (.pair v₁ v₂) Ω) := by
  intro σp v τ hread
  rcases envRead_pair_to_stack hread with hroot | ⟨σs, hcorr, hread'⟩
  · simp_all
  · exact (h hread').pair_of_stack

/-- A read of the pair form that yields a value which is *not* the whole pair corresponds to a
    read of the stacked form (helper specialising `envRead_pair_to_stack` for loan/borrow reads,
    which never read to the bare pair). -/
theorem envRead_pair_to_stack' {v₁ v₂ r : Value} {Ω : Env} {σp : Path}
    (h : EnvRead (Env.consAnon (.pair v₁ v₂) Ω) σp r) (hr : r ≠ .pair v₁ v₂) :
    ∃ σs, PairStackCorr σp σs ∧ EnvRead (Env.consAnon v₂ (Env.consAnon v₁ Ω)) σs r := by
  rcases envRead_pair_to_stack h with ⟨_, he⟩ | h' 
  · exact absurd he hr
  · exact h'

/-- `Env.WellFormedAndLive` transfers from the stacked form to the pair form. -/
theorem wf_pair_of_stack {Γ : LftCtx} {v₁ v₂ : Value} {Ω : Env}
    (hwf : Env.WellFormedAndLive Γ (Env.consAnon v₂ (Env.consAnon v₁ Ω))) :
    Env.WellFormedAndLive Γ (Env.consAnon (.pair v₁ v₂) Ω) := by
  have hmap :
      (Env.consAnon v₂ (Env.consAnon v₁ Ω)).MutLoansInto
        (Env.consAnon (.pair v₁ v₂) Ω) := by
    constructor
    · intro π_l ℓ α_s α τ_s τ_f hloan
      obtain ⟨π_l', _, hloan'⟩ := envRead_stack_to_pair hloan
      exact ⟨π_l', hloan'⟩
    · ext ℓ
      simp [Env.loanSet, Env.loans, Env.consAnon, Value.loans,
        or_left_comm]
    · intro Γ v τ h
      exact h.stack_to_pair
  -- `Value.WellFormed`/`AllLive` of the two components (bindings 0 and 1 of the stacked form).
  have hwt₂ : Value.WellFormed Γ (Env.consAnon v₂ (Env.consAnon v₁ Ω)) v₂ :=
    hwf.bindingsWf _ (List.mem_cons_self)
  have hwt₁ : Value.WellFormed Γ (Env.consAnon v₂ (Env.consAnon v₁ Ω)) v₁ :=
    hwf.bindingsWf _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hal₂ : Value.AllLive Γ v₂ :=
    hwf.allLive _ (List.mem_cons_self)
  have hal₁ : Value.AllLive Γ v₁ :=
    hwf.allLive _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine { lftWf := hwf.lftWf, bindingsWf := ?_, mlToMb := ?_, mbToMl := ?_,
           borrowPromiseCompat := ?_, allLive := ?_, mlUnique := ?_, mbUnique := ?_,
           slUnique := ?_, sbToSl := ?_ }
  · -- bindingsWf
    intro q hq
    simp only [Env.consAnon, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Value.WellFormed.pair rfl (hwt₁.mapEnv hmap) (hwt₂.mapEnv hmap)
    · exact (hwf.bindingsWf q (by
        simp only [Env.consAnon, List.mem_cons]
        exact Or.inr (Or.inr hq))).mapEnv hmap
  · -- mlToMb
    intro π_l ℓ0 α_s0 α0 τ_s0 τ_f0 hread
    obtain ⟨σs, hcorr, hread_s⟩ := envRead_pair_to_stack' hread (by simp)
    obtain ⟨π_b, β, τ_p, v_cur, τ_c, hEb, htc, hdisj, hrel⟩ := hwf.mlToMb hread_s
    obtain ⟨π_b', hcorr_b, hEb'⟩ := envRead_stack_to_pair hEb
    exact ⟨π_b', β, τ_p, v_cur, τ_c, hEb', htc, pairStackCorr_disj hcorr hcorr_b hdisj, hrel⟩
  · -- mbToMl
    intro π_b ℓ0 β0 τ_p0 v_cur hread
    obtain ⟨σs, hcorr, hread_s⟩ := envRead_pair_to_stack' hread (by simp)
    obtain ⟨π_l, α_s0, α0, τ_s0, τ_f0, τ_c0, hEl, htc0, hdisj, hrel⟩ :=
      hwf.mbToMl hread_s
    obtain ⟨π_l', hcorr_l, hEl'⟩ := envRead_stack_to_pair hEl
    exact ⟨π_l', α_s0, α0, τ_s0, τ_f0, τ_c0, hEl', htc0,
      pairStackCorr_disj hcorr_l hcorr hdisj, hrel⟩
  · -- borrowPromiseCompat
    intro π ℓ0 β0 τ_p0 v_cur hread
    obtain ⟨σs, _, hread_s⟩ := envRead_pair_to_stack' hread (by simp)
    exact hwf.borrowPromiseCompat hread_s
  · -- allLive
    intro q hq
    simp only [Env.consAnon, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨hal₁, hal₂⟩
    · exact hwf.allLive q (by
        simp only [Env.consAnon, List.mem_cons]; exact Or.inr (Or.inr hq))
  · -- mlUnique
    intro π π' ℓ0 α_s0 α0 α_s0' α0' τ_s0 τ_f0 τ_s0' τ_f0' hr hr'
    obtain ⟨σs, hc, hr_s⟩ := envRead_pair_to_stack' hr (by simp)
    obtain ⟨σs', hc', hr_s'⟩ := envRead_pair_to_stack' hr' (by simp)
    have := hwf.mlUnique hr_s hr_s'
    subst this
    exact pairStackCorr_inj hc' hc
  · -- mbUnique
    intro π π' ℓ0 β0 β0' τ_p0 τ_p0' u u' hr hr'
    obtain ⟨σs, hc, hr_s⟩ := envRead_pair_to_stack' hr (by simp)
    obtain ⟨σs', hc', hr_s'⟩ := envRead_pair_to_stack' hr' (by simp)
    have := hwf.mbUnique hr_s hr_s'
    subst this
    exact pairStackCorr_inj hc' hc
  · -- slUnique
    intro π π' ℓ0 α0 α0' u u' hr hr'
    obtain ⟨σs, hc, hr_s⟩ := envRead_pair_to_stack' hr (by simp)
    obtain ⟨σs', hc', hr_s'⟩ := envRead_pair_to_stack' hr' (by simp)
    have heq := hwf.slUnique hr_s hr_s'
    subst heq
    exact pairStackCorr_inj hc' hc
  · -- sbToSl
    intro π_b ℓ0 P α0 τ_b hread
    obtain ⟨σs, hcorr, hread_s⟩ := envRead_pair_to_stack' hread (by simp)
    obtain ⟨π_l, π', β0, v_l, v', hEl, hdisj, hle, hpe, hsub⟩ :=
      hwf.sbToSl hread_s
    obtain ⟨π_l', hcorr_l, hEl'⟩ := envRead_stack_to_pair hEl
    obtain ⟨π'', hcorr', hpe'⟩ := hpe.stack_to_pair hcorr_l
    exact ⟨π_l', π'', β0, v_l, v', hEl',
      pairStackCorr_disj hcorr_l hcorr hdisj, hle, hpe',
      ⟨hsub.1.stack_to_pair, hsub.2⟩⟩

/-- `VmlTyped` transfers from the two-binding held stack to the corresponding held pair. -/
theorem Env.VmlTyped.pair_of_stack {Γ : LftCtx} {v₁ v₂ : Value} {Ω : Env}
    (hvml : Env.VmlTyped Γ (Env.consAnon v₂ (Env.consAnon v₁ Ω))) :
    Env.VmlTyped Γ (Env.consAnon (.pair v₁ v₂) Ω) := by
  intro π α_s α v τ_s τ_f hread
  obtain ⟨σs, _, hread_s⟩ := envRead_pair_to_stack' hread (by simp)
  have hmap :
      (Env.consAnon v₂ (Env.consAnon v₁ Ω)).MutLoansInto
        (Env.consAnon (.pair v₁ v₂) Ω) := by
    constructor
    · intro π_l ℓ α_s' α' τ_s' τ_f' hloan
      obtain ⟨π_l', _, hloan'⟩ := envRead_stack_to_pair hloan
      exact ⟨π_l', hloan'⟩
    · ext ℓ
      simp [Env.loanSet, Env.loans, Env.consAnon, Value.loans,
        or_left_comm]
    · intro Γ v τ h
      exact h.stack_to_pair
  exact (hvml hread_s).mapEnv hmap
/-
  intro π α_s α v τ_s τ_f hread
  obtain ⟨σs, _, hread_s⟩ := envRead_pair_to_stack' hread (by simp)
  exact hvml hread_s

-/
theorem Env.VmlLinked.pair_of_stack {Γ : LftCtx} {v₁ v₂ : Value} {Ω : Env}
    (hvml : Env.VmlLinked Γ (Env.consAnon v₂ (Env.consAnon v₁ Ω))) :
    Env.VmlLinked Γ (Env.consAnon (.pair v₁ v₂) Ω) := by
  intro π α_s α v τ_s τ_f hread
  obtain ⟨σs, _, hread_s⟩ := envRead_pair_to_stack' hread (by simp)
  exact hvml hread_s

end BorrowCheck.LLBCA
