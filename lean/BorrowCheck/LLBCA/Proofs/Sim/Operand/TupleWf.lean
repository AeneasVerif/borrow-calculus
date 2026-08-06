import BorrowCheck.LLBCA.Proofs.Sim.Invariant
import BorrowCheck.LLBCA.Proofs.Sim.EnvLemmas
import BorrowCheck.LLBCA.Proofs.Path

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

def PairStackCorr (σp σs : Path) : Prop :=
  (∃ Q, σp = ⟨0, PathElem.fst :: Q⟩ ∧ σs = ⟨1, Q⟩) ∨
  (∃ Q, σp = ⟨0, PathElem.snd :: Q⟩ ∧ σs = ⟨0, Q⟩) ∨
  (∃ k Q, σp = ⟨k + 1, Q⟩ ∧ σs = ⟨k + 2, Q⟩)

theorem pairStackCorr_isPrefix {σp σs σp' σs' : Path}
    (h : PairStackCorr σp σs) (h' : PairStackCorr σp' σs')
    (hpre : Path.IsPrefix σp σp') : Path.IsPrefix σs σs' := by
  simp only [Path.IsPrefix] at hpre ⊢
  obtain ⟨hpos, hproj⟩ := hpre
  rcases h with ⟨Q, rfl, rfl⟩ | ⟨Q, rfl, rfl⟩ | ⟨k, Q, rfl, rfl⟩
  · rcases h' with ⟨Q', rfl, rfl⟩ | ⟨Q', rfl, rfl⟩ | ⟨k', Q', rfl, rfl⟩
    · simp_all
    · simp_all
    · simp_all
  · rcases h' with ⟨Q', rfl, rfl⟩ | ⟨Q', rfl, rfl⟩ | ⟨k', Q', rfl, rfl⟩
    · simp_all
    · simp_all
    · simp_all
  · rcases h' with ⟨Q', rfl, rfl⟩ | ⟨Q', rfl, rfl⟩ | ⟨k', Q', rfl, rfl⟩
    · simp_all
    · simp_all
    · simp_all

theorem pairStackCorr_disj {σp σs σp' σs' : Path}
    (h : PairStackCorr σp σs) (h' : PairStackCorr σp' σs')
    (hd : Path.Disjoint σs σs') : Path.Disjoint σp σp' := by
  simp only [Path.Disjoint] at hd ⊢
  exact ⟨fun hp => hd.1 (pairStackCorr_isPrefix h h' hp),
    fun hp => hd.2 (pairStackCorr_isPrefix h' h hp)⟩

theorem pairStackCorr_inj {σp σp' σs : Path}
    (h : PairStackCorr σp σs) (h' : PairStackCorr σp' σs) :
    σp = σp' := by
  rcases h with ⟨Q, rfl, rfl⟩ | ⟨Q, rfl, rfl⟩ | ⟨k, Q, rfl, rfl⟩
  · rcases h' with ⟨Q', he, hs⟩ | ⟨Q', he, hs⟩ | ⟨k', Q', he, hs⟩
    · simp_all
    · simp_all
    · simp_all
  · rcases h' with ⟨Q', he, hs⟩ | ⟨Q', he, hs⟩ | ⟨k', Q', he, hs⟩
    · simp_all
    · simp_all
    · simp_all
  · rcases h' with ⟨Q', he, hs⟩ | ⟨Q', he, hs⟩ | ⟨k', Q', he, hs⟩
    · simp_all
    · simp_all
    · simp_all

theorem PairStackCorr.append {σp σs : Path}
    (h : PairStackCorr σp σs) (e : PathElem) :
    PairStackCorr (σp ++ [e]) (σs ++ [e]) := by
  rcases h with ⟨Q, rfl, rfl⟩ | ⟨Q, rfl, rfl⟩ | ⟨k, Q, rfl, rfl⟩
  · exact Or.inl ⟨Q ++ [e], rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨Q ++ [e], rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨k, Q ++ [e], rfl, rfl⟩)

theorem envRead_pair_to_stack {v₁ v₂ r : Value} {Ω : Env} {σp : Path}
    (h : EnvRead (Env.consAnon (.pair v₁ v₂) Ω) σp r) :
    (σp = ⟨0, []⟩ ∧ r = .pair v₁ v₂) ∨
    ∃ σs, PairStackCorr σp σs ∧
      EnvRead (Env.consAnon v₂ (Env.consAnon v₁ Ω)) σs r := by
  obtain ⟨pos, projs⟩ := σp
  cases pos with
  | zero =>
      rw [consAnon_envRead_zero] at h
      cases h with
      | base hp he =>
          subst hp
          subst he
          exact Or.inl ⟨rfl, rfl⟩
      | fieldFst hv0 hpr hrd =>
          injection hv0 with e1 e2
          subst e1
          subst e2
          subst hpr
          refine Or.inr ⟨⟨1, _⟩, Or.inl ⟨_, rfl, rfl⟩, ?_⟩
          rw [consAnon_envRead_succ, consAnon_envRead_zero]
          exact hrd
      | fieldSnd hv0 hpr hrd =>
          injection hv0 with e1 e2
          subst e1
          subst e2
          subst hpr
          refine Or.inr ⟨⟨0, _⟩, Or.inr (Or.inl ⟨_, rfl, rfl⟩), ?_⟩
          rw [consAnon_envRead_zero]
          exact hrd
      | derefBox hv0 _ _ => simp at hv0
      | derefMutBorrow hv0 _ _ => simp at hv0
      | deadMutBorrow hv0 _ _ => simp at hv0
      | deadShrBorrow hv0 _ _ => simp at hv0
      | virtualMutLoan hv0 _ _ => simp at hv0
      | fakeMutLoan hv0 _ _ => simp at hv0
      | bot hv0 _ _ => simp at hv0
      | shrLoan hv0 _ _ => simp at hv0
  | succ k =>
      rw [consAnon_envRead_succ] at h
      refine Or.inr
        ⟨⟨k + 2, projs⟩, Or.inr (Or.inr ⟨k, projs, rfl, rfl⟩), ?_⟩
      rw [consAnon_envRead_succ, consAnon_envRead_succ]
      exact h

theorem envRead_stack_to_pair {v₁ v₂ r : Value} {Ω : Env} {σs : Path}
    (h : EnvRead (Env.consAnon v₂ (Env.consAnon v₁ Ω)) σs r) :
    ∃ σp, PairStackCorr σp σs ∧
      EnvRead (Env.consAnon (.pair v₁ v₂) Ω) σp r := by
  obtain ⟨pos, projs⟩ := σs
  cases pos with
  | zero =>
      rw [consAnon_envRead_zero] at h
      refine ⟨⟨0, PathElem.snd :: projs⟩,
        Or.inr (Or.inl ⟨_, rfl, rfl⟩), ?_⟩
      rw [consAnon_envRead_zero]
      exact Read.fieldSnd rfl rfl h
  | succ k =>
      cases k with
      | zero =>
          rw [consAnon_envRead_succ, consAnon_envRead_zero] at h
          refine ⟨⟨0, PathElem.fst :: projs⟩,
            Or.inl ⟨_, rfl, rfl⟩, ?_⟩
          rw [consAnon_envRead_zero]
          exact Read.fieldFst rfl rfl h
      | succ j =>
          rw [consAnon_envRead_succ, consAnon_envRead_succ] at h
          refine ⟨⟨j + 1, projs⟩,
            Or.inr (Or.inr ⟨j, projs, rfl, rfl⟩), ?_⟩
          rw [consAnon_envRead_succ]
          exact h

theorem PlaceEval.stack_to_pair {Γ : LftCtx} {v₁ v₂ w w' : Value}
    {Ω : Env} {σp σs σs' : Path} {P : Projs} {k : Capa}
    (hcorr : PairStackCorr σp σs)
    (h : PlaceEval Γ (Env.consAnon v₂ (Env.consAnon v₁ Ω))
      σs w P k w' σs') :
    ∃ σp', PairStackCorr σp' σs' ∧
      PlaceEval Γ (Env.consAnon (.pair v₁ v₂) Ω)
        σp w P k w' σp' := by
  induction h generalizing σp with
  | base hP hv =>
      exact ⟨σp, hcorr, .base hP hv⟩
  | derefBox hv hP _ ih =>
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .deref)
      exact ⟨σp', hcorr', .derefBox hv hP hpe⟩
  | derefMutBorrow hv hP hk _ ih =>
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .deref)
      exact ⟨σp', hcorr', .derefMutBorrow hv hP hk hpe⟩
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .deref)
      exact ⟨σp', hcorr', .derefMutBorrowDerefCapa hv hP hk hle hpe⟩
  | derefShrBorrow hv hread hPk hk _ ih =>
      obtain ⟨π_l, hcorr_l, hread_l⟩ := envRead_stack_to_pair hread
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr_l.append .loan)
      exact ⟨σp', hcorr',
        .derefShrBorrow hv hread_l hPk hk hpe⟩
  | enterDeadMutBorrow hv hk _ ih =>
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .bot)
      exact ⟨σp', hcorr', .enterDeadMutBorrow hv hk hpe⟩
  | enterDeadShrBorrow hv hk _ ih =>
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .bot)
      exact ⟨σp', hcorr', .enterDeadShrBorrow hv hk hpe⟩
  | enterSharedLoan hv hk _ ih =>
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .loan)
      exact ⟨σp', hcorr', .enterSharedLoan hv hk hpe⟩
  | enterVirtualMutLoan hv hk _ ih =>
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .loan)
      exact ⟨σp', hcorr', .enterVirtualMutLoan hv hk hpe⟩
  | enterFakeMutLoan hv hk _ ih =>
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .loan)
      exact ⟨σp', hcorr', .enterFakeMutLoan hv hk hpe⟩
  | enterVirtualBottom hv _ ih =>
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .bot)
      exact ⟨σp', hcorr', .enterVirtualBottom hv hpe⟩
  | fieldFst hv hP _ ih =>
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .fst)
      exact ⟨σp', hcorr', .fieldFst hv hP hpe⟩
  | fieldSnd hv hP _ ih =>
      obtain ⟨σp', hcorr', hpe⟩ := ih (hcorr.append .snd)
      exact ⟨σp', hcorr', .fieldSnd hv hP hpe⟩

theorem envRead_pair_to_stack' {v₁ v₂ r : Value} {Ω : Env} {σp : Path}
    (h : EnvRead (Env.consAnon (.pair v₁ v₂) Ω) σp r)
    (hr : r ≠ .pair v₁ v₂) :
    ∃ σs, PairStackCorr σp σs ∧
      EnvRead (Env.consAnon v₂ (Env.consAnon v₁ Ω)) σs r := by
  rcases envRead_pair_to_stack h with hwhole | hstack
  · exact absurd hwhole.2 hr
  · exact hstack

theorem wf_pair_of_stack {Γ : LftCtx} {v₁ v₂ : Value} {Ω : Env}
    (hwf : Env.WellFormedAndLive Γ
      (Env.consAnon v₂ (Env.consAnon v₁ Ω))) :
    Env.WellFormedAndLive Γ (Env.consAnon (.pair v₁ v₂) Ω) := by
  have hwt₂ : Value.WellFormed Γ v₂ :=
    hwf.bindingsWf _ List.mem_cons_self
  have hwt₁ : Value.WellFormed Γ v₁ :=
    hwf.bindingsWf _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hal₂ : Value.AllValidLifetimes Γ v₂ :=
    hwf.allLive _ List.mem_cons_self
  have hal₁ : Value.AllValidLifetimes Γ v₁ :=
    hwf.allLive _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine
    { lftWf := hwf.lftWf
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      mlUnique := ?_
      mbUnique := ?_
      slUnique := ?_
      sbToSl := ?_
      allLive := ?_ }
  · intro q hq
    simp only [Env.consAnon, List.mem_cons] at hq
    rcases hq with hq | hq
    · subst hq
      exact ⟨hwt₁, hwt₂⟩
    · exact hwf.bindingsWf q (by
        simp only [Env.consAnon, List.mem_cons]
        exact Or.inr (Or.inr hq))
  · intro π_l ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨σs, hcorr, hread_s⟩ :=
      envRead_pair_to_stack' hread (by simp)
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur, hEb, hdisj, hrel⟩ :=
      hwf.mlToMb hread_s
    obtain ⟨π_b', hcorr_b, hEb'⟩ := envRead_stack_to_pair hEb
    exact ⟨π_b', α_b₀, α_b, τ_p, v_cur, hEb',
      pairStackCorr_disj hcorr hcorr_b hdisj, hrel⟩
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hread
    obtain ⟨σs, hcorr, hread_s⟩ :=
      envRead_pair_to_stack' hread (by simp)
    obtain ⟨π_l, α_l₀, α_l, τ_f, τs, hEl, hdisj, hrel⟩ :=
      hwf.mbToMl hread_s
    obtain ⟨π_l', hcorr_l, hEl'⟩ := envRead_stack_to_pair hEl
    exact ⟨π_l', α_l₀, α_l, τ_f, τs, hEl',
      pairStackCorr_disj hcorr_l hcorr hdisj, hrel⟩
  · intro π π' ℓ α₀ α α'₀ α' τ_f τ'_f τs τs' hr hr'
    obtain ⟨σs, hc, hr_s⟩ := envRead_pair_to_stack' hr (by simp)
    obtain ⟨σs', hc', hr_s'⟩ := envRead_pair_to_stack' hr' (by simp)
    have heq := hwf.mlUnique hr_s hr_s'
    subst heq
    exact pairStackCorr_inj hc' hc
  · intro π π' ℓ α₀ α'₀ α α' τ_p τ'_p u u' hr hr'
    obtain ⟨σs, hc, hr_s⟩ := envRead_pair_to_stack' hr (by simp)
    obtain ⟨σs', hc', hr_s'⟩ := envRead_pair_to_stack' hr' (by simp)
    have heq := hwf.mbUnique hr_s hr_s'
    subst heq
    exact pairStackCorr_inj hc' hc
  · intro π π' ℓ α α' u u' hr hr'
    obtain ⟨σs, hc, hr_s⟩ := envRead_pair_to_stack' hr (by simp)
    obtain ⟨σs', hc', hr_s'⟩ := envRead_pair_to_stack' hr' (by simp)
    have heq := hwf.slUnique hr_s hr_s'
    subst heq
    exact pairStackCorr_inj hc' hc
  · intro π_b ℓ P α₀ τ₀ α τ hread
    obtain ⟨σs, hcorr, hread_s⟩ :=
      envRead_pair_to_stack' hread (by simp)
    obtain ⟨π_l, π', β, v_l, v', hEl, hdisj, hle, hpe, hsub⟩ :=
      hwf.sbToSl hread_s
    obtain ⟨π_l', hcorr_l, hEl'⟩ := envRead_stack_to_pair hEl
    obtain ⟨π'', hcorr', hpe'⟩ :=
      hpe.stack_to_pair (hcorr_l.append .loan)
    exact ⟨π_l', π'', β, v_l, v', hEl',
      pairStackCorr_disj hcorr_l hcorr hdisj, hle, hpe', hsub⟩
  · intro q hq
    simp only [Env.consAnon, List.mem_cons] at hq
    rcases hq with hq | hq
    · subst hq
      exact ⟨hal₁, hal₂⟩
    · exact hwf.allLive q (by
        simp only [Env.consAnon, List.mem_cons]
        exact Or.inr (Or.inr hq))

end BorrowCheck.LLBCA

