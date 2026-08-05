/-
  BorrowCheck.LLBCA.Proofs.Sim.Helpers — Fully-proved helper lemmas for the forward simulation.

  Small, fully-proved helper lemmas about reads, loans, and path disjointness, culminating in
  `wf_consAnon_loanFree`: prepending a *loan-free* value as an anonymous binding preserves the
  `Env.WellFormedAndLive` invariant. This file is `sorry`-free; the remaining hard obligations stay
  documented beside the public simulation theorems that depend on them.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Contracts
import BorrowCheck.LLBCA.Proofs.Sim.EnvLemmas
import BorrowCheck.LLBCA.Proofs.Path

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems Proj LftLive LftLe LftDead)

/-! ### Fully-proved helpers -/

/-- Reading a literal value: the path must be empty and the result is the literal itself. -/
theorem Read.lit_eq {lv : Literal} {projs : PathElems} {r : Value}
    (h : Read (.lit lv) projs r) : projs = [] ∧ r = .lit lv := by
  cases h with
  | base hp he => exact ⟨hp, he⟩
  | derefBox he0 _ _ => simp at he0
  | derefMutBorrow he0 _ _ => simp at he0
  | virtualMutLoan he0 _ _ => simp at he0
  | bot he0 _ _ => simp at he0
  | shrLoan he0 _ _ => simp at he0
  | fieldFst he0 _ _ => simp at he0
  | fieldSnd he0 _ _ => simp at he0

/-- The loan ids of a read sub-value are among those of the value read from. -/
theorem Read.loans_subset {v : Value} {projs : PathElems} {r : Value}
    (h : Read v projs r) : ∀ ℓ ∈ r.loans, ℓ ∈ v.loans := by
  induction h with
  | base _ he => subst he; exact fun ℓ hℓ => hℓ
  | derefBox he0 _ _ ih =>
      subst he0; intro ℓ hℓ; simp only [Value.loans]; exact ih ℓ hℓ
  | derefMutBorrow he0 _ _ ih =>
      subst he0; intro ℓ hℓ; simp only [Value.loans, List.mem_cons]; exact Or.inr (ih ℓ hℓ)
  | virtualMutLoan he0 _ _ ih =>
      subst he0; intro ℓ hℓ; simp only [Value.loans]; exact ih ℓ hℓ
  | bot he0 _ _ ih =>
      subst he0; intro ℓ hℓ; simp only [Value.loans]; exact ih ℓ hℓ
  | shrLoan he0 _ _ ih =>
      subst he0; intro ℓ hℓ; simp only [Value.loans, List.mem_cons]; exact Or.inr (ih ℓ hℓ)
  | fieldFst he0 _ _ ih =>
      subst he0; intro ℓ hℓ; simp only [Value.loans, List.mem_append]; exact Or.inl (ih ℓ hℓ)
  | fieldSnd he0 _ _ ih =>
      subst he0; intro ℓ hℓ; simp only [Value.loans, List.mem_append]; exact Or.inr (ih ℓ hℓ)

/-- A loan-free value never reads to a mutable loan. -/
theorem Read.loanFree_ne_mutLoan {v : Value} {projs : PathElems}
    {ℓ α_s α τ_s τ_f}
    (hv : v.loans = []) (h : Read v projs (.mutLoan ℓ α_s α τ_s τ_f)) : False := by
  have := h.loans_subset ℓ (by simp [Value.loans])
  rw [hv] at this; exact absurd this (by simp)

/-- A loan-free value never reads to a mutable borrow. -/
theorem Read.loanFree_ne_mutBorrow {v : Value} {projs : PathElems} {ℓ β τ_p vc}
    (hv : v.loans = []) (h : Read v projs (.mutBorrow ℓ β τ_p vc)) : False := by
  have := h.loans_subset ℓ (by simp [Value.loans])
  rw [hv] at this; exact absurd this (by simp)

/-- A loan-free value never reads to a shared loan. -/
theorem Read.loanFree_ne_shrLoan {v : Value} {projs : PathElems} {ℓ α vi}
    (hv : v.loans = []) (h : Read v projs (.shrLoan ℓ α vi)) : False := by
  have := h.loans_subset ℓ (by simp [Value.loans])
  rw [hv] at this; exact absurd this (by simp)

/-- A loan-free value never reads to a shared borrow. -/
theorem Read.loanFree_ne_shrBorrow {v : Value} {projs : PathElems} {ℓ P α τ}
    (hv : v.loans = []) (h : Read v projs (.shrBorrow ℓ P α τ)) : False := by
  have := h.loans_subset ℓ (by simp [Value.loans])
  rw [hv] at this; exact absurd this (by simp)

theorem allLive_of_read {Γ : LftCtx} {w r : Value} {P : PathElems}
    (hal : Value.AllLive Γ w) (hr : Read w P r) : Value.AllLive Γ r := by
  induction hr with
  | base _ hv => subst hv; exact hal
  | derefBox he0 _ _ ih => subst he0; exact ih hal
  | derefMutBorrow he0 _ _ ih => subst he0; exact ih hal.2.2
  | virtualMutLoan he0 _ _ ih => subst he0; exact ih hal.2.2.1
  | bot he0 _ _ ih => subst he0; exact ih hal
  | shrLoan he0 _ _ ih => subst he0; exact ih hal.2
  | fieldFst he0 _ _ ih => subst he0; exact ih hal.1
  | fieldSnd he0 _ _ ih => subst he0; exact ih hal.2

theorem Env.WellFormedAndLive.allLive_read {Γ : LftCtx} {Ω : Env}
    {π : Path} {v : Value}
    (hwf : Env.WellFormedAndLive Γ Ω) (hread : EnvRead Ω π v) :
    Value.AllLive Γ v := by
  cases hread with
  | base hlook hr =>
      obtain ⟨q, hq, hval⟩ := Option.map_eq_some_iff.mp hlook
      have hal := hwf.allLive q (List.mem_of_getElem? hq)
      rw [hval] at hal
      exact allLive_of_read hal hr

/-- Path disjointness is invariant under shifting both positions by one (used by `consAnon`). -/
theorem Path.disjoint_succ {i j : Nat} {pi pj : PathElems} :
    BC.Path.Disjoint ⟨i + 1, pi⟩ ⟨j + 1, pj⟩ ↔ BC.Path.Disjoint ⟨i, pi⟩ ⟨j, pj⟩ := by
  unfold BC.Path.Disjoint BC.Path.IsPrefix
  simp

theorem SharedSubtypeVT.consAnon {Γ : LftCtx} {Ω : Env} {v : Value}
    {τ : BC.Value} (h : SharedSubtypeVT Γ Ω v τ) (v₀ : Value) :
    SharedSubtypeVT Γ (Env.consAnon v₀ Ω) v τ := by
  induction h with
  | lit hv hτ hty => exact .lit hv hτ hty
  | pair hv hτ _ _ ih₁ ih₂ => exact .pair hv hτ ih₁ ih₂
  | mutBorrow hv hτ hEl hge hc _ ih =>
      exact .mutBorrow hv hτ
        ((consAnon_envRead_succ (v := v₀)).mpr hEl) hge hc ih
  | shrBorrow hv hτ hEl hpe _ hle ih =>
      exact .shrBorrow hv hτ
        ((consAnon_envRead_succ (v := v₀)).mpr hEl)
        (by simpa [shiftPath] using hpe.consAnon (v₀ := v₀))
        ih hle
  | mutLoan hv hτ hle hs => exact .mutLoan hv hτ hle hs
  | virtualMutLoan hv hτ hle hs => exact .virtualMutLoan hv hτ hle hs
  | virtualMutLoanSkip hv _ ih => exact .virtualMutLoanSkip hv ih
  | virtualMutLoanDeadLeft hv hd hs => exact .virtualMutLoanDeadLeft hv hd hs
  | mutBorrowDeadRight hτ _ hd hc ih =>
      exact .mutBorrowDeadRight hτ ih hd hc
  | shrBorrowDeadRight hτ _ hd hc ih =>
      exact .shrBorrowDeadRight hτ ih hd hc
  | shrLoan hv hτ hle _ ih => exact .shrLoan hv hτ hle ih
  | box hv hτ _ ih => exact .box hv hτ ih
  | botBot hv hτ hc => exact .botBot hv hτ hc
  | botEnter hv _ ih => exact .botEnter hv ih
  | bot hτ _ hc ih => exact .bot hτ ih hc
  | mutLoanDeadLeft hv hd hs => exact .mutLoanDeadLeft hv hd hs
  | shrLoanLeft hv _ ih => exact .shrLoanLeft hv ih
  | mutLoanRight hτ _ ih => exact .mutLoanRight hτ ih
  | shrLoanDeadRight hτ hd _ ih => exact .shrLoanDeadRight hτ hd ih

/-- A read of a loan/borrow value in `consAnon v0 Ω` with `v0` loan-free must occur at a shifted
    position (the anonymous binding at position 0 is loan-free, so contributes no loans). -/
theorem consAnon_loanFree_read_succ {v0 : Value} {Ω : Env} {pos : Nat} {pj : PathElems} {r : Value}
    (hlf : v0.loans = []) (hnl : r.loans ≠ [])
    (h : EnvRead (Env.consAnon v0 Ω) ⟨pos, pj⟩ r) :
    ∃ i, pos = i + 1 ∧ EnvRead Ω ⟨i, pj⟩ r := by
  cases pos with
  | zero =>
      rw [consAnon_envRead_zero] at h
      exfalso
      have hex : ∃ ℓ, ℓ ∈ r.loans := by
        cases hh : r.loans with
        | nil => exact absurd hh hnl
        | cons a t => exact ⟨a, by simp⟩
      obtain ⟨ℓ, hℓ⟩ := hex
      have := h.loans_subset ℓ hℓ
      rw [hlf] at this; simp at this
  | succ i =>
      rw [consAnon_envRead_succ] at h
      exact ⟨i, rfl, h⟩

theorem Env.mutLoansInto_consAnon {v₀ : Value} {Ω : Env}
    (hlf : v₀.loans = []) :
    Ω.MutLoansInto (Env.consAnon v₀ Ω) := by
  constructor
  · intro π ℓ α_s α τ_s τ_f hread
    cases π with
    | mk pos projs =>
        exact ⟨⟨pos + 1, projs⟩,
          (consAnon_envRead_succ (v := v₀)).2 hread⟩
  · simp [Env.loanSet, Env.loans, Env.consAnon, hlf]
  · intro Γ v τ h
    exact h.consAnon v₀

def tailPath : Path → Path
  | ⟨0, P⟩ => ⟨0, P⟩
  | ⟨i + 1, P⟩ => ⟨i, P⟩

@[simp]
theorem tailPath_append (π : Path) (e : PathElem) :
    tailPath (π ++ [e]) = tailPath π ++ [e] := by
  obtain ⟨i, P⟩ := π
  cases i <;> rfl

theorem PlaceEval.tail_consAnon_loanFree {Γ : LftCtx} {v₀ : Value} {Ω : Env}
    {π π' : Path} {v v' : Value} {P : Projs} {k : Capa}
    (hlf : v₀.loans = [])
    (h : PlaceEval Γ (Env.consAnon v₀ Ω) π v P k v' π') :
    PlaceEval Γ Ω (tailPath π) v P k v' (tailPath π') :=
  h.mapEnv tailPath tailPath_append
    (fun {π} {ℓ} {α} {v} hread => by
      obtain ⟨pos, projs⟩ := π
      obtain ⟨i, hpos, hread'⟩ :=
        consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hread
      cases pos with
      | zero => omega
      | succ j =>
          injection hpos with hji
          subst i
          exact hread')
    (fun {π} {ℓ} {α_s} {α} {τ_s} {τ_f} hread => by
      obtain ⟨pos, projs⟩ := π
      obtain ⟨i, hpos, hread'⟩ :=
        consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hread
      cases pos with
      | zero => omega
      | succ j =>
          injection hpos with hji
          subst i
          exact hread')

theorem SharedSubtypeVT.tail_consAnon_loanFree {Γ : LftCtx} {Ω : Env}
    {v₀ v : Value} {τ : BC.Value}
    (hlf : v₀.loans = [])
    (h : SharedSubtypeVT Γ (Env.consAnon v₀ Ω) v τ) :
    SharedSubtypeVT Γ Ω v τ := by
  generalize hΩ' : Env.consAnon v₀ Ω = Ω' at h
  induction h generalizing Ω with
  | lit hv hτ hty => exact .lit hv hτ hty
  | pair hv hτ _ _ ih₁ ih₂ => exact .pair hv hτ (ih₁ hΩ') (ih₂ hΩ')
  | mutBorrow hv hτ hEl hge hc _ ih =>
      rw [← hΩ'] at hEl
      obtain ⟨_, _, hEl'⟩ :=
        consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hEl
      exact .mutBorrow hv hτ hEl' hge hc (ih hΩ')
  | @shrBorrow _ _ _ _ _ _ _ _ _ π _ _ _ hv hτ hEl hpe _ hle ih =>
      rw [← hΩ'] at hEl hpe
      obtain ⟨pos, projs⟩ := π
      obtain ⟨i, hpos, hEl'⟩ :=
        consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hEl
      subst pos
      exact .shrBorrow hv hτ hEl'
        (by simpa [tailPath] using hpe.tail_consAnon_loanFree hlf)
        (ih hΩ') hle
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

theorem Env.mutLoansInto_tail_loanFree {v₀ : Value} {Ω : Env}
    (hlf : v₀.loans = []) :
    (Env.consAnon v₀ Ω).MutLoansInto Ω := by
  constructor
  · intro π ℓ α_s α τ_s τ_f hread
    obtain ⟨i, hpos, hread'⟩ :=
      consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hread
    cases π
    subst hpos
    exact ⟨⟨i, _⟩, hread'⟩
  · simp [Env.loanSet, Env.loans, Env.consAnon, hlf]
  · intro Γ v τ h
    exact h.tail_consAnon_loanFree hlf

theorem Value.PartialMutBorrowLinked.tail_consAnon_loanFree
    {Γ : LftCtx} {Ω : Env} {v₀ v : Value}
    (hlf : v₀.loans = [])
    (h : v.PartialMutBorrowLinked Γ (Env.consAnon v₀ Ω)) :
    v.PartialMutBorrowLinked Γ Ω := by
  intro Q ℓ β τ_p v_c hread
  obtain ⟨π_l, α_s, α, τ_s, τ_f, hloan, hle⟩ := h hread
  obtain ⟨i, hπ, hloan'⟩ :=
    consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hloan
  exact ⟨⟨i, π_l.projs⟩, α_s, α, τ_s, τ_f, hloan', hle⟩

theorem PartialSubtypeVT.tail_consAnon_loanFree
    {Γ : LftCtx} {Ω : Env} {v₀ v : Value} {τ : BC.Value}
    (hlf : v₀.loans = [])
    (h : PartialSubtypeVT Γ (Env.consAnon v₀ Ω) v τ) :
    PartialSubtypeVT Γ Ω v τ := by
  apply h.mapEnv
  exact {
    mutLoan := fun hread => by
      obtain ⟨i, hpos, hread'⟩ :=
        consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hread
      exact ⟨⟨i, _⟩, hread'⟩
    shrLoanPlace := fun {Δ} {π} {π'} {ℓ} {α} {β}
        {v_l} {v'} {P} hread hplace => by
      obtain ⟨i, hpos, hread'⟩ :=
        consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hread
      obtain ⟨pos, projs⟩ := π
      simp only at hpos
      subst pos
      exact ⟨⟨i, projs⟩, tailPath π',
        hread', by simpa [tailPath] using
          hplace.tail_consAnon_loanFree hlf⟩
  }

theorem PartialForgettable.tail_consAnon_loanFree
    {Γ : LftCtx} {Ω : Env} {v₀ v : Value}
    {track : Option Lifetime}
    (hlf : v₀.loans = [])
    (h : PartialForgettable Γ (Env.consAnon v₀ Ω) track v) :
    PartialForgettable Γ Ω track v := by
  apply h.mapEnv
  exact {
    mutLoan := fun hread => by
      obtain ⟨i, hpos, hread'⟩ :=
        consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hread
      exact ⟨⟨i, _⟩, hread'⟩
    shrLoanPlace := fun {Δ} {π} {π'} {ℓ} {α} {β}
        {v_l} {v'} {P} hread hplace => by
      obtain ⟨i, hpos, hread'⟩ :=
        consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hread
      obtain ⟨pos, projs⟩ := π
      simp only at hpos
      subst pos
      exact ⟨⟨i, projs⟩, tailPath π',
        hread', by simpa [tailPath] using
          hplace.tail_consAnon_loanFree hlf⟩
  }

theorem Env.VirtualBottomPartiallyForgettable.tail_consAnon_loanFree
    {Γ : LftCtx} {Ω : Env} {v₀ : Value}
    (hlf : v₀.loans = [])
    (h : Env.VirtualBottomPartiallyForgettable Γ (Env.consAnon v₀ Ω)) :
    Env.VirtualBottomPartiallyForgettable Γ Ω := by
  intro π v τ hread
  exact (h ((consAnon_envRead_succ (v := v₀)).mpr hread))
    |>.tail_consAnon_loanFree hlf

/-- **Preservation under prepending a loan-free binding.** If `Ω` is well-formed and `v0` is a
    well-typed, all-live, loan-free value, then `consAnon v0 Ω` is well-formed. Used for operand
    results that introduce no new loans/borrows (e.g. literals, tuples of such). -/
theorem wf_consAnon_loanFree {Γ : LftCtx} {v0 : Value} {Ω : Env}
    (hwf : Env.WellFormedAndLive Γ Ω) (hlf : v0.loans = [])
    (hwt : Value.WellFormed Γ Ω v0) (hal : Value.AllLive Γ v0) :
    Env.WellFormedAndLive Γ (Env.consAnon v0 Ω) := by
  refine
    { lftWf := hwf.lftWf
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      borrowPromiseCompat := ?_
      allLive := ?_
      mlUnique := ?_
      mbUnique := ?_
      slUnique := ?_
      sbToSl := ?_ }
  · -- bindingsWf
    intro p hp
    simp only [Env.consAnon, List.mem_cons] at hp
    rcases hp with hp | hp
    · subst hp
      exact hwt.mapEnv (Env.mutLoansInto_consAnon hlf)
    · exact (hwf.bindingsWf p hp).mapEnv
        (Env.mutLoansInto_consAnon hlf)
  · -- mlToMb
    rintro π_l ℓ α_s α τ_s τ_f h
    obtain ⟨π_l, ppl⟩ := π_l
    obtain ⟨il, rfl, h'⟩ := consAnon_loanFree_read_succ hlf (by simp [Value.loans]) h
    obtain ⟨π_b, β, τ_p, v_cur, τ_c, hEb, hTo, hDisj, hRel⟩ := hwf.mlToMb h'
    obtain ⟨ib, ppb⟩ := π_b
    refine ⟨⟨ib + 1, ppb⟩, β, τ_p, v_cur, τ_c, ?_, hTo, ?_, hRel⟩
    · exact (consAnon_envRead_succ (v := v0)).mpr hEb
    · exact (Path.disjoint_succ).mpr hDisj
  · -- mbToMl
    rintro π_b ℓ β τ_p v_cur h
    obtain ⟨π_b, ppb⟩ := π_b
    obtain ⟨ib, rfl, h'⟩ := consAnon_loanFree_read_succ hlf (by simp [Value.loans]) h
    obtain ⟨π_l, α_s, α, τ_s, τ_f, τ_c, hEl, hTo, hDisj, hRel⟩ :=
      hwf.mbToMl h'
    obtain ⟨il, ppl⟩ := π_l
    refine ⟨⟨il + 1, ppl⟩, α_s, α, τ_s, τ_f, τ_c, ?_, hTo, ?_, hRel⟩
    · exact (consAnon_envRead_succ (v := v0)).mpr hEl
    · exact (Path.disjoint_succ).mpr hDisj
  · -- borrowPromiseCompat
    rintro π ℓ β τ_p v_cur h
    obtain ⟨π, pp⟩ := π
    obtain ⟨i, rfl, h'⟩ := consAnon_loanFree_read_succ hlf (by simp [Value.loans]) h
    exact hwf.borrowPromiseCompat h'
  · -- allLive
    intro p hp
    simp only [Env.consAnon, List.mem_cons] at hp
    rcases hp with hp | hp
    · subst hp; exact hal
    · exact hwf.allLive p hp
  · -- mlUnique
    rintro π π' ℓ α_s α α'_s α' τ_s τ_f τ'_s τ'_f h h'
    obtain ⟨pi, pp⟩ := π; obtain ⟨pi', pp'⟩ := π'
    obtain ⟨i, rfl, hh⟩ := consAnon_loanFree_read_succ hlf (by simp [Value.loans]) h
    obtain ⟨i', rfl, hh'⟩ := consAnon_loanFree_read_succ hlf (by simp [Value.loans]) h'
    have := hwf.mlUnique hh hh'
    simp only [Path.mk.injEq] at this ⊢
    exact ⟨congrArg (· + 1) this.1, this.2⟩
  · -- mbUnique
    rintro π π' ℓ β β' τ_p τ_p' v v' h h'
    obtain ⟨pi, pp⟩ := π; obtain ⟨pi', pp'⟩ := π'
    obtain ⟨i, rfl, hh⟩ := consAnon_loanFree_read_succ hlf (by simp [Value.loans]) h
    obtain ⟨i', rfl, hh'⟩ := consAnon_loanFree_read_succ hlf (by simp [Value.loans]) h'
    have := hwf.mbUnique hh hh'
    simp only [Path.mk.injEq] at this ⊢
    exact ⟨congrArg (· + 1) this.1, this.2⟩
  · -- slUnique
    rintro π π' ℓ α α' v v' h h'
    obtain ⟨pi, pp⟩ := π; obtain ⟨pi', pp'⟩ := π'
    obtain ⟨i, rfl, hh⟩ :=
      consAnon_loanFree_read_succ hlf (by simp [Value.loans]) h
    obtain ⟨i', rfl, hh'⟩ :=
      consAnon_loanFree_read_succ hlf (by simp [Value.loans]) h'
    have heq := hwf.slUnique hh hh'
    simp only [Path.mk.injEq] at heq ⊢
    exact ⟨congrArg (· + 1) heq.1, heq.2⟩
  · -- sbToSl
    rintro π_b ℓ P α τ_b h
    obtain ⟨π_b, ppb⟩ := π_b
    obtain ⟨ib, rfl, h'⟩ := consAnon_loanFree_read_succ hlf (by simp [Value.loans]) h
    obtain ⟨π_l, π', β, v_l, v', hEl, hDisj, hLe, hPlace, hSub⟩ :=
      hwf.sbToSl h'
    obtain ⟨il, ppl⟩ := π_l
    refine ⟨⟨il + 1, ppl⟩, shiftPath π', β, v_l, v', ?_, ?_, hLe, ?_,
      ⟨hSub.1.consAnon v0, hSub.2⟩⟩
    · exact (consAnon_envRead_succ (v := v0)).mpr hEl
    · exact (Path.disjoint_succ).mpr hDisj
    · simpa [shiftPath] using hPlace.consAnon (v₀ := v0)

/-- **Preservation under dropping a loan-free binding** (converse of `wf_consAnon_loanFree`).
    If `consAnon v0 Ω` is well-formed and `v0` is loan-free, then `Ω` is well-formed. -/
theorem wf_tail_loanFree {Γ : LftCtx} {v0 : Value} {Ω : Env}
    (h : Env.WellFormedAndLive Γ (Env.consAnon v0 Ω)) (hlf : v0.loans = []) :
    Env.WellFormedAndLive Γ Ω := by
  refine
    { lftWf := h.lftWf
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      borrowPromiseCompat := ?_
      allLive := ?_
      mlUnique := ?_
      mbUnique := ?_
      slUnique := ?_
      sbToSl := ?_ }
  · intro p hp
    exact (h.bindingsWf p (by
      simp only [Env.consAnon, List.mem_cons]
      exact Or.inr hp)).mapEnv
        (Env.mutLoansInto_tail_loanFree hlf)
  · rintro ⟨pl, ppl⟩ ℓ α_s α τ_s τ_f hread
    obtain ⟨π_b, β, τ_p, v_cur, τ_c, hEb, hTo, hDisj, hRel⟩ :=
      h.mlToMb ((consAnon_envRead_succ (v := v0)).mpr hread)
    obtain ⟨ib, ppb⟩ := π_b
    obtain ⟨jb, rfl, hEb'⟩ := consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hEb
    exact ⟨⟨jb, ppb⟩, β, τ_p, v_cur, τ_c, hEb', hTo, (Path.disjoint_succ).mp hDisj, hRel⟩
  · rintro ⟨pb, ppb⟩ ℓ β τ_p v_cur hread
    obtain ⟨π_l, α_s, α, τ_s, τ_f, τ_c, hEl, hTo, hDisj, hRel⟩ :=
      h.mbToMl ((consAnon_envRead_succ (v := v0)).mpr hread)
    obtain ⟨il, ppl⟩ := π_l
    obtain ⟨jl, rfl, hEl'⟩ := consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hEl
    exact ⟨⟨jl, ppl⟩, α_s, α, τ_s, τ_f, τ_c, hEl', hTo,
      (Path.disjoint_succ).mp hDisj, hRel⟩
  · rintro ⟨pp, ppp⟩ ℓ β τ_p v_cur hread
    exact h.borrowPromiseCompat ((consAnon_envRead_succ (v := v0)).mpr hread)
  · intro p hp
    exact h.allLive p (by simp only [Env.consAnon, List.mem_cons]; exact Or.inr hp)
  · rintro ⟨pi, pp⟩ ⟨pi', pp'⟩ ℓ α_s α α'_s α' τ_s τ_f τ'_s τ'_f hr hr'
    have := h.mlUnique ((consAnon_envRead_succ (v := v0)).mpr hr)
      ((consAnon_envRead_succ (v := v0)).mpr hr')
    simp only [Path.mk.injEq, Nat.add_right_cancel_iff] at this ⊢; exact this
  · rintro ⟨pi, pp⟩ ⟨pi', pp'⟩ ℓ β β' τ_p τ_p' v v' hr hr'
    have := h.mbUnique ((consAnon_envRead_succ (v := v0)).mpr hr)
      ((consAnon_envRead_succ (v := v0)).mpr hr')
    simp only [Path.mk.injEq, Nat.add_right_cancel_iff] at this ⊢; exact this
  · rintro ⟨pi, pp⟩ ⟨pi', pp'⟩ ℓ α α' v v' hr hr'
    have heq := h.slUnique ((consAnon_envRead_succ (v := v0)).mpr hr)
      ((consAnon_envRead_succ (v := v0)).mpr hr')
    simp only [Path.mk.injEq, Nat.add_right_cancel_iff] at heq ⊢
    exact heq
  · rintro ⟨pb, ppb⟩ ℓ P α τ_b hread
    obtain ⟨π_l, π', β, v_l, v', hEl, hDisj, hLe, hPlace, hSub⟩ :=
      h.sbToSl ((consAnon_envRead_succ (v := v0)).mpr hread)
    obtain ⟨il, ppl⟩ := π_l
    obtain ⟨jl, rfl, hEl'⟩ := consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hEl
    exact ⟨⟨jl, ppl⟩, tailPath π', β, v_l, v', hEl',
      (Path.disjoint_succ).mp hDisj, hLe,
      hPlace.tail_consAnon_loanFree hlf,
      ⟨hSub.1.tail_consAnon_loanFree hlf, hSub.2⟩⟩

/-- The prepended value in a well-formed `(v, Ω)` pair is all-live. -/
theorem WellFormedVal.allLive_val {Γ : LftCtx} {v : Value} {Ω : Env}
    (h : WellFormedVal Γ v Ω) : Value.AllLive Γ v :=
  h.allLive (⟨.anon, .bot (.lit .bool)⟩, v) (by simp [Env.consAnon])

/-- The lifetime context of a well-formed `(v, Ω)` pair is well-formed. -/
theorem WellFormedVal.lftWf {Γ : LftCtx} {v : Value} {Ω : Env}
    (h : WellFormedVal Γ v Ω) : LftCtxWellFormed Γ := Env.WellFormedAndLive.lftWf h

/-- Dropping a loan-free held value: `(v0, Ω)` well-formed with `v0` loan-free ⇒ `Ω` well-formed. -/
theorem WellFormedVal.tail_loanFree {Γ : LftCtx} {v0 : Value} {Ω : Env}
    (h : WellFormedVal Γ v0 Ω) (hlf : v0.loans = []) : Env.WellFormedAndLive Γ Ω :=
  wf_tail_loanFree h hlf

/-! ### Preservation under wrapping the held value in a `box`

`boxShift` reindexes a path when the position-0 value is wrapped in a `box`: paths into that
value gain a leading `deref`; other positions are unchanged. It is a read-preserving,
disjointness-preserving relabeling, which lets `wf_consAnon_box` reuse the invariant fields of
the unwrapped environment uniformly. -/

/-- Reindex a path for a position-0 `box` wrapper. -/
def boxShift : Path → Path
  | ⟨0, pj⟩ => ⟨0, PathElem.deref :: pj⟩
  | ⟨i + 1, pj⟩ => ⟨i + 1, pj⟩

theorem boxShift_disjoint {π₁ π₂ : Path} :
    BC.Path.Disjoint (boxShift π₁) (boxShift π₂) ↔ BC.Path.Disjoint π₁ π₂ := by
  obtain ⟨p1, pj1⟩ := π₁; obtain ⟨p2, pj2⟩ := π₂
  cases p1 with
  | zero =>
      cases p2 with
      | zero => simp [boxShift, BC.Path.Disjoint, BC.Path.IsPrefix, List.cons_prefix_cons]
      | succ j => simp [boxShift, BC.Path.Disjoint, BC.Path.IsPrefix]
  | succ i =>
      cases p2 with
      | zero => simp [boxShift, BC.Path.Disjoint, BC.Path.IsPrefix]
      | succ j => simp [boxShift, BC.Path.Disjoint, BC.Path.IsPrefix]

/-- A non-box read in the box-wrapped environment comes from a `boxShift`-image of a read in the
    unwrapped environment. -/
theorem boxShift_read_input {v : Value} {Ω : Env} {π : Path} {r : Value}
    (h : EnvRead (Env.consAnon (.box v) Ω) π r) (hne : ∀ w, r ≠ .box w) :
    ∃ π', π = boxShift π' ∧ EnvRead (Env.consAnon v Ω) π' r := by
  obtain ⟨p, pj⟩ := π
  cases p with
  | zero =>
      rw [consAnon_envRead_zero] at h
      cases h with
      | base _ he => exact absurd he (hne v)
      | derefBox he0 hp hr =>
          injection he0 with hv0; subst hv0; subst hp
          exact ⟨⟨0, _⟩, rfl, (consAnon_envRead_zero).mpr hr⟩
      | derefMutBorrow he0 _ _ => simp at he0
      | virtualMutLoan he0 _ _ => simp at he0
      | bot he0 _ _ => simp at he0
      | shrLoan he0 _ _ => simp at he0
      | fieldFst he0 _ _ => simp at he0
      | fieldSnd he0 _ _ => simp at he0
  | succ i =>
      rw [consAnon_envRead_succ] at h
      exact ⟨⟨i + 1, pj⟩, rfl, (consAnon_envRead_succ (v := v)).mpr h⟩

/-- A read in the unwrapped environment lifts to its `boxShift`-image in the box-wrapped one. -/
theorem boxShift_read_output {v : Value} {Ω : Env} {π' : Path} {r : Value}
    (h : EnvRead (Env.consAnon v Ω) π' r) :
    EnvRead (Env.consAnon (.box v) Ω) (boxShift π') r := by
  obtain ⟨p, pj⟩ := π'
  cases p with
  | zero =>
      rw [consAnon_envRead_zero] at h
      simp only [boxShift]
      exact EnvRead.base (by simp) (Read.derefBox rfl rfl h)
  | succ i =>
      simp only [boxShift]
      rw [consAnon_envRead_succ] at h
      exact (consAnon_envRead_succ (v := .box v)).mpr h

@[simp]
theorem boxShift_append (π : Path) (e : PathElem) :
    boxShift (π ++ [e]) = boxShift π ++ [e] := by
  obtain ⟨i, P⟩ := π
  cases i <;> rfl

theorem PlaceEval.boxShift {Γ : LftCtx} {v : Value} {Ω : Env}
    {π π' : Path} {w w' : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ (Env.consAnon v Ω) π w P k w' π') :
    PlaceEval Γ (Env.consAnon (.box v) Ω) (boxShift π) w P k w'
      (boxShift π') :=
  h.mapEnv _root_.BorrowCheck.LLBCA.boxShift boxShift_append
    boxShift_read_output boxShift_read_output

theorem PlaceEval.unboxShift {Γ : LftCtx} {v : Value} {Ω : Env}
    {π ρ ρ' : Path} {w w' : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ (Env.consAnon (.box v) Ω) ρ w P k w' ρ')
    (hρ : ρ = _root_.BorrowCheck.LLBCA.boxShift π) :
    ∃ π', ρ' = _root_.BorrowCheck.LLBCA.boxShift π' ∧
      PlaceEval Γ (Env.consAnon v Ω) π w P k w' π' := by
  induction h generalizing π with
  | base hP hv =>
      exact ⟨π, hρ, .base hP hv⟩
  | derefBox hv hP _ ih =>
      obtain ⟨π', hπ', hinner⟩ := ih (by
        rw [hρ, boxShift_append])
      exact ⟨π', hπ', .derefBox hv hP hinner⟩
  | derefMutBorrow hv hP hallow _ ih =>
      obtain ⟨π', hπ', hinner⟩ := ih (by
        rw [hρ, boxShift_append])
      exact ⟨π', hπ', .derefMutBorrow hv hP hallow hinner⟩
  | derefMutBorrowDerefCapa hv hP hk hread hle _ ih =>
      obtain ⟨π_l, hπ_l, hread'⟩ :=
        boxShift_read_input hread (by simp)
      obtain ⟨π', hπ', hinner⟩ := ih (by
        rw [hρ, boxShift_append])
      exact ⟨π', hπ', .derefMutBorrowDerefCapa
        hv hP hk hread' hle hinner⟩
  | derefShrBorrow hv hread hPk hallow _ ih =>
      obtain ⟨π_l, hπ_l, hread'⟩ :=
        boxShift_read_input hread (by simp)
      obtain ⟨π', hπ', hinner⟩ := ih hπ_l
      exact ⟨π', hπ', .derefShrBorrow hv hread' hPk hallow hinner⟩
  | enterSharedLoan hv hk _ ih =>
      obtain ⟨π', hπ', hinner⟩ := ih (by
        rw [hρ, boxShift_append])
      exact ⟨π', hπ', .enterSharedLoan hv hk hinner⟩
  | enterVirtualMutLoan hv hallow _ ih =>
      obtain ⟨π', hπ', hinner⟩ := ih (by
        rw [hρ, boxShift_append])
      exact ⟨π', hπ', .enterVirtualMutLoan hv hallow hinner⟩
  | enterVirtualBottom hv _ ih =>
      obtain ⟨π', hπ', hinner⟩ := ih (by
        rw [hρ, boxShift_append])
      exact ⟨π', hπ', .enterVirtualBottom hv hinner⟩
  | fieldFst hv hP _ ih =>
      obtain ⟨π', hπ', hinner⟩ := ih (by
        rw [hρ, boxShift_append])
      exact ⟨π', hπ', .fieldFst hv hP hinner⟩
  | fieldSnd hv hP _ ih =>
      obtain ⟨π', hπ', hinner⟩ := ih (by
        rw [hρ, boxShift_append])
      exact ⟨π', hπ', .fieldSnd hv hP hinner⟩

theorem SharedSubtypeVT.boxShift {Γ : LftCtx} {v w : Value} {Ω : Env}
    {τ : BC.Value}
    (h : SharedSubtypeVT Γ (Env.consAnon v Ω) w τ) :
    SharedSubtypeVT Γ (Env.consAnon (.box v) Ω) w τ := by
  generalize hΩ' : Env.consAnon v Ω = Ω' at h
  induction h generalizing Ω with
  | lit hv hτ hty => exact .lit hv hτ hty
  | pair hv hτ _ _ ih₁ ih₂ => exact .pair hv hτ (ih₁ hΩ') (ih₂ hΩ')
  | mutBorrow hv hτ hEl hge hc _ ih =>
      rw [← hΩ'] at hEl
      exact .mutBorrow hv hτ (boxShift_read_output hEl) hge hc (ih hΩ')
  | shrBorrow hv hτ hEl hpe _ hle ih =>
      rw [← hΩ'] at hEl hpe
      exact .shrBorrow hv hτ (boxShift_read_output hEl) hpe.boxShift
        (ih hΩ') hle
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

theorem SharedSubtypeVT.unboxShift {Γ : LftCtx} {v w : Value} {Ω : Env}
    {τ : BC.Value}
    (h : SharedSubtypeVT Γ (Env.consAnon (.box v) Ω) w τ) :
    SharedSubtypeVT Γ (Env.consAnon v Ω) w τ := by
  generalize hΩ' : Env.consAnon (.box v) Ω = Ω' at h
  induction h generalizing Ω with
  | lit hv hτ hty => exact .lit hv hτ hty
  | pair hv hτ _ _ ih₁ ih₂ => exact .pair hv hτ (ih₁ hΩ') (ih₂ hΩ')
  | mutBorrow hv hτ hEl hge hc _ ih =>
      rw [← hΩ'] at hEl
      obtain ⟨π, _, hEl'⟩ := boxShift_read_input hEl (by simp)
      exact .mutBorrow hv hτ hEl' hge hc (ih hΩ')
  | shrBorrow hv hτ hEl hpe _ hle ih =>
      rw [← hΩ'] at hEl hpe
      obtain ⟨π, _, hEl'⟩ := boxShift_read_input hEl (by simp)
      obtain ⟨π', _, hpe'⟩ := hpe.unboxShift (by assumption)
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

theorem Value.PartialMutBorrowLinked.boxShift
    {Γ : LftCtx} {Ω : Env} {v w : Value}
    (h : w.PartialMutBorrowLinked Γ (Env.consAnon v Ω)) :
    w.PartialMutBorrowLinked Γ (Env.consAnon (.box v) Ω) := by
  unfold Value.PartialMutBorrowLinked at h ⊢
  intro Q ℓ β τ_p v_c hread
  obtain ⟨π_l, α_s, α, τ_s, τ_f, hloan, hle⟩ :=
    h (Q := Q) (ℓ := ℓ) (β := β) (τ_p := τ_p)
      (v_c := v_c) hread
  exact ⟨_root_.BorrowCheck.LLBCA.boxShift π_l, α_s, α, τ_s, τ_f,
    boxShift_read_output hloan, hle⟩

theorem PartialSubtypeVT.boxShift
    {Γ : LftCtx} {Ω : Env} {v w : Value} {τ : BC.Value}
    (h : PartialSubtypeVT Γ (Env.consAnon v Ω) w τ) :
    PartialSubtypeVT Γ (Env.consAnon (.box v) Ω) w τ := by
  apply h.mapEnv
  exact {
    mutLoan := fun hread =>
      ⟨_root_.BorrowCheck.LLBCA.boxShift _,
        boxShift_read_output hread⟩
    shrLoanPlace := fun hread hplace =>
      ⟨_root_.BorrowCheck.LLBCA.boxShift _,
        _root_.BorrowCheck.LLBCA.boxShift _,
        boxShift_read_output hread,
        hplace.boxShift⟩
  }

theorem PartialForgettable.boxShift
    {Γ : LftCtx} {Ω : Env} {v w : Value}
    {track : Option Lifetime}
    (h : PartialForgettable Γ (Env.consAnon v Ω) track w) :
    PartialForgettable Γ (Env.consAnon (.box v) Ω) track w := by
  apply h.mapEnv
  exact {
    mutLoan := fun hread =>
      ⟨_root_.BorrowCheck.LLBCA.boxShift _,
        boxShift_read_output hread⟩
    shrLoanPlace := fun hread hplace =>
      ⟨_root_.BorrowCheck.LLBCA.boxShift _,
        _root_.BorrowCheck.LLBCA.boxShift _,
        boxShift_read_output hread,
        hplace.boxShift⟩
  }

theorem Env.VirtualBottomPartiallyForgettable.box_of_held
    {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.VirtualBottomPartiallyForgettable Γ (Env.consAnon v Ω)) :
    Env.VirtualBottomPartiallyForgettable Γ
      (Env.consAnon (.box v) Ω) := by
  intro π w τ hread
  obtain ⟨π', hπ, hread'⟩ := boxShift_read_input hread (by simp)
  exact (h hread').boxShift

theorem Env.mutLoansInto_consAnon_box {v : Value} {Ω : Env} :
    (Env.consAnon v Ω).MutLoansInto (Env.consAnon (.box v) Ω) := by
  constructor
  · intro π ℓ α_s α τ_s τ_f hread
    exact ⟨boxShift π, boxShift_read_output hread⟩
  · simp [Env.loanSet, Env.loans, Env.consAnon, Value.loans]
  · intro Γ w τ h
    exact h.boxShift

theorem Env.mutLoansInto_unbox_consAnon {v : Value} {Ω : Env} :
    (Env.consAnon (.box v) Ω).MutLoansInto (Env.consAnon v Ω) := by
  constructor
  · intro π ℓ α_s α τ_s τ_f hread
    obtain ⟨π', hπ, hread'⟩ :=
      boxShift_read_input hread (by simp)
    exact ⟨π', hread'⟩
  · simp [Env.loanSet, Env.loans, Env.consAnon, Value.loans]
  · intro Γ w τ h
    exact h.unboxShift

/-- **Preservation under boxing the held value.** If `(v, Ω)` is well-formed, so is `(box v, Ω)`
    (a box is a pointer indirection: it adds no loan/borrow relationships). -/
theorem wf_consAnon_box {Γ : LftCtx} {v : Value} {Ω : Env}
    (h : Env.WellFormedAndLive Γ (Env.consAnon v Ω)) :
    Env.WellFormedAndLive Γ (Env.consAnon (.box v) Ω) := by
  have hhead : (⟨.anon, .bot (.lit .bool)⟩, v) ∈ (Env.consAnon v Ω).bindings := by
    simp [Env.consAnon]
  refine
    { lftWf := h.lftWf
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      borrowPromiseCompat := ?_
      allLive := ?_
      mlUnique := ?_
      mbUnique := ?_
      slUnique := ?_
      sbToSl := ?_ }
  · intro p hp
    simp only [Env.consAnon, List.mem_cons] at hp
    rcases hp with hp | hp
    · subst hp
      exact Value.WellFormed.box rfl
        ((h.bindingsWf _ hhead).mapEnv
          Env.mutLoansInto_consAnon_box)
    · exact (h.bindingsWf p (by
        simp only [Env.consAnon, List.mem_cons]
        exact Or.inr hp)).mapEnv
          Env.mutLoansInto_consAnon_box
  · rintro π_l ℓ α_s α τ_s τ_f hread
    obtain ⟨π_l', hπl, hread'⟩ := boxShift_read_input hread (by intro w hc; simp at hc)
    obtain ⟨π_b', β, τ_p, v_cur, τ_c, hEb, hTo, hDisj, hRel⟩ := h.mlToMb hread'
    exact ⟨boxShift π_b', β, τ_p, v_cur, τ_c, boxShift_read_output hEb, hTo,
      hπl ▸ boxShift_disjoint.mpr hDisj, hRel⟩
  · rintro π_b ℓ β τ_p v_cur hread
    obtain ⟨π_b', hπb, hread'⟩ := boxShift_read_input hread (by intro w hc; simp at hc)
    obtain ⟨π_l', α_s, α, τ_s, τ_f, τ_c, hEl, hTo, hDisj, hRel⟩ :=
      h.mbToMl hread'
    exact ⟨boxShift π_l', α_s, α, τ_s, τ_f, τ_c,
      boxShift_read_output hEl, hTo,
      hπb ▸ boxShift_disjoint.mpr hDisj, hRel⟩
  · rintro π ℓ β τ_p v_cur hread
    obtain ⟨π', _, hread'⟩ := boxShift_read_input hread (by intro w hc; simp at hc)
    exact h.borrowPromiseCompat hread'
  · intro p hp
    simp only [Env.consAnon, List.mem_cons] at hp
    rcases hp with hp | hp
    · subst hp; exact h.allLive (⟨.anon, .bot (.lit .bool)⟩, v) hhead
    · exact h.allLive p (by simp only [Env.consAnon, List.mem_cons]; exact Or.inr hp)
  · rintro π π' ℓ α_s α α'_s α' τ_s τ_f τ'_s τ'_f hr hr'
    obtain ⟨π₁, hπ₁, hr₁⟩ := boxShift_read_input hr (by intro w hc; simp at hc)
    obtain ⟨π₂, hπ₂, hr₂⟩ := boxShift_read_input hr' (by intro w hc; simp at hc)
    subst hπ₁; subst hπ₂; exact congrArg boxShift (h.mlUnique hr₁ hr₂)
  · rintro π π' ℓ β β' τ_p τ_p' w w' hr hr'
    obtain ⟨π₁, hπ₁, hr₁⟩ := boxShift_read_input hr (by intro w hc; simp at hc)
    obtain ⟨π₂, hπ₂, hr₂⟩ := boxShift_read_input hr' (by intro w hc; simp at hc)
    subst hπ₁; subst hπ₂; exact congrArg boxShift (h.mbUnique hr₁ hr₂)
  · rintro π π' ℓ α α' w w' hr hr'
    obtain ⟨π₁, hπ₁, hr₁⟩ :=
      boxShift_read_input hr (by intro x hc; simp at hc)
    obtain ⟨π₂, hπ₂, hr₂⟩ :=
      boxShift_read_input hr' (by intro x hc; simp at hc)
    subst hπ₁; subst hπ₂
    exact congrArg boxShift (h.slUnique hr₁ hr₂)
  · rintro π_b ℓ P α τ_b hread
    obtain ⟨π_b', hπb, hread'⟩ := boxShift_read_input hread (by intro w hc; simp at hc)
    obtain ⟨π_l', π', β, v_l, v', hEl, hDisj, hLe, hPlace, hSub⟩ :=
      h.sbToSl hread'
    exact ⟨boxShift π_l', boxShift π', β, v_l, v',
      boxShift_read_output hEl, hπb ▸ boxShift_disjoint.mpr hDisj,
      hLe, hPlace.boxShift, ⟨hSub.1.boxShift, hSub.2⟩⟩

/-- Inversion of subtyping into a literal type: the subtype is either the literal itself or a
    loan under a dead lifetime. -/
theorem subtype_lit_right_inv {Γ : LftCtx} {σ : BC.Value} {L : BC.Literal.Ty}
    (h : BC.Subtype Γ σ (.lit L)) :
    σ = .lit L ∨ (∃ α τ, σ = .mutLoan α τ ∧ LftDead Γ α)
             ∨ (∃ α τ, σ = .shrLoan α τ ∧ LftDead Γ α) := by
  cases h with
  | refl he => exact Or.inl he
  | mutBorrow _ hb _ _ _ => simp at hb
  | shrBorrow _ hb _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | shrLoan _ hb _ _ => simp at hb
  | box _ hb _ => simp at hb
  | pair _ hb _ _ => simp at hb
  | bot _ hb _ _ => simp at hb
  | mutBorrowDeadRight hb _ _ _ => simp at hb
  | shrBorrowDeadRight hb _ _ _ => simp at hb
  | mutLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inl ⟨_, _, hv0, hdead⟩)
  | shrLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inr ⟨_, _, hv0, hdead⟩)
  | mutLoanRight _ hb _ => simp at hb
  | shrLoanRight _ hb _ => simp at hb

/-- Under a well-formed lifetime context, a live lifetime cannot be dead. -/
theorem lftDead_not_live {Γ : LftCtx} (hwf : LftCtxWellFormed Γ) {α : Lifetime}
    (hdead : LftDead Γ α) : ¬ LftLive Γ α := by
  induction hdead with
  | mem hn => exact hn
  | leDead _ hle ih => intro hlive; exact ih (hwf.2 _ _ hlive hle)

/-- **Canonical forms for literals.** Under the state invariant (all lifetimes in `v` live and
    a well-formed lifetime context), a value of literal type is a literal value. The invariant is
    essential: without it, a mutable/shared loan under a *dead* lifetime would subtype a literal
    type (via `Subtype.{mut,shr}LoanDeadLeft`), so `HasType` alone is too weak. -/
theorem canonical_forms_lit {Γ : LftCtx} {Ω : Env}
    {v : Value} {L : BC.Literal.Ty}
    (hwf : LftCtxWellFormed Γ) (hal : Value.AllLive Γ v)
    (ht : HasType Γ Ω v (.lit L)) :
    ∃ lv : Literal, v = .lit lv ∧ lv.ty = L := by
  cases ht with
  | intro hsub hto =>
    cases hto
    case lit hv hτ =>
      injection hτ with hL
      cases hsub
      case refl he =>
        subst_vars
        exact ⟨_, rfl, rfl⟩
      case mutBorrow => simp_all
      case shrBorrow => simp_all
      case mutLoan => simp_all
      case virtualMutLoan => simp_all
      case shrLoan => simp_all
      case box => simp_all
      case pair => simp_all
      case bot => simp_all
      case botBotEmpty => simp_all
      case botBotSameValue => simp_all
      case botBotValue => simp_all
      case mutLoanRight => simp_all
      case shrLoanRight => simp_all
    case pair => simp_all
    case mutLoan => simp_all
    case mutBorrow => simp_all
    case virtualMutLoan => simp_all
    case shrLoan => simp_all
    case shrBorrow => simp_all
    case box => simp_all
    case bot => simp_all
/-
  obtain ⟨τ_v, hto, hsub⟩ := ht
  rcases subtype_lit_right_inv hsub with heq | ⟨α, τ, hml, hdead⟩ | ⟨α, τ, hsl, hdead⟩
  · -- τ_v = .lit L : the only value converting to a literal type is a literal value
    subst heq
    cases hto with
    | lit hv hτ => exact ⟨_, hv, BC.Value.lit.inj hτ.symm⟩
    | pair _ hτ _ _ => simp at hτ
    | mutLoan _ hτ => simp at hτ
    | mutBorrow _ _ hτ => simp at hτ
    | virtualMutLoan _ hτ => simp at hτ
    | shrLoan _ _ hτ => simp at hτ
    | shrBorrow _ hτ => simp at hτ
    | box _ _ hτ => simp at hτ
    | bot _ hτ => simp at hτ
  · -- τ_v = .mutLoan α τ with α dead : contradicts liveness
    subst hml; exfalso
    cases hto with
    | mutLoan hv hτ =>
        subst hv
        injection hτ with hα _
        subst hα
        exact lftDead_not_live hwf hdead hal.2.1
    | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
    | pair _ hτ _ _ => simp at hτ
    | mutBorrow _ _ hτ => simp at hτ
    | virtualMutLoan hv hτ =>
        subst hv; injection hτ with hα _; subst hα
        exact lftDead_not_live hwf hdead hal.2.1
    | shrLoan _ _ hτ => simp at hτ
    | shrBorrow _ hτ => simp at hτ
    | box _ _ hτ => simp at hτ
    | bot _ hτ => simp at hτ
  · -- τ_v = .shrLoan α τ with α dead : contradicts liveness
    subst hsl; exfalso
    cases hto with
    | shrLoan hv _ hτ => subst hv; injection hτ with hα _; subst hα; exact lftDead_not_live hwf hdead hal.1
    | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
    | pair _ hτ _ _ => simp at hτ
    | mutLoan _ hτ => simp at hτ
    | mutBorrow _ _ hτ => simp at hτ
    | virtualMutLoan _ hτ => simp at hτ
    | shrBorrow _ hτ => simp at hτ
    | box _ _ hτ => simp at hτ
    | bot _ hτ => simp at hτ
-/

end BorrowCheck.LLBCA
