import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Pending
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Lift
import BorrowCheck.LLBCA.Proofs.RetargetLinks
import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique

namespace BorrowCheck.LLBCA

private theorem Forgettable.mutLoan_future
    {Γ : BC.LftCtx} {track : Option Lifetime} {inside : Bool}
    {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : Forgettable Γ track inside
      (.mutLoan ℓ α₀ α τ_f τs)) :
    BC.Forgettable Γ track inside
      (.mutLoan (some α) (latestFuture τ_f τs)) := by
  cases h with
  | mutLoan heq hfuture =>
      injection heq
      subst_vars
      exact hfuture
  | lit heq => simp at heq
  | pair heq _ _ => simp at heq
  | mutBorrow heq _ _ _ => simp at heq
  | deadMutBorrow heq _ => simp at heq
  | virtualMutLoan heq _ _ => simp at heq
  | fakeMutLoan heq _ _ => simp at heq
  | shrLoan heq _ _ => simp at heq
  | shrBorrow heq => simp at heq
  | deadShrBorrow heq => simp at heq
  | box heq _ => simp at heq
  | bot heq => simp at heq

private theorem Forgettable.virtualMutLoan_future
    {Γ : BC.LftCtx} {track : Option Lifetime} {inside : Bool}
    {α₀ α : Lifetime} {v : Value}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : Forgettable Γ track inside
      (.virtualMutLoan α₀ α v τ_f τs)) :
    BC.Forgettable Γ track inside
      (.mutLoan (some α) (latestFuture τ_f τs)) := by
  cases h with
  | virtualMutLoan heq hfuture hinner =>
      injection heq
      subst_vars
      exact hfuture
  | lit heq => simp at heq
  | pair heq _ _ => simp at heq
  | mutBorrow heq _ _ _ => simp at heq
  | deadMutBorrow heq _ => simp at heq
  | mutLoan heq _ => simp at heq
  | fakeMutLoan heq _ _ => simp at heq
  | shrLoan heq _ _ => simp at heq
  | shrBorrow heq => simp at heq
  | deadShrBorrow heq => simp at heq
  | box heq _ => simp at heq
  | bot heq => simp at heq

theorem Env.WellFormed.wellFormed_read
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

private theorem Env.AllValidLifetimes.read
    {Γ : BC.LftCtx} {Ω : Env}
    (hall : Env.AllValidLifetimes Γ Ω)
    {π : BC.Path} {v : Value} (hread : EnvRead Ω π v) :
    v.AllValidLifetimes Γ := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hv⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hroot := hall p (List.mem_of_getElem? hp)
      rw [hv] at hroot
      exact hroot.read hinner

theorem Value.AllValidLifetimes.mutLoansLive_killSet
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {v : Value}, v.AllValidLifetimes Γ →
      v.noLifetimeFor Alpha →
      v.MutLoansLive (Γ.killSet Alpha) := by
  intro v hall hnone
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit =>
        trivial
    | pair v₀ v₁ =>
        exact ⟨ih v₀.depth (by
            simp [Value.depth] at hdepth ⊢
            omega) hall.1 hnone.1 rfl,
          ih v₁.depth (by
            simp [Value.depth] at hdepth ⊢
            omega) hall.2 hnone.2 rfl⟩
    | mutLoan ℓ α₀ α τ_f τs =>
        exact ⟨hall.2.1, hnone.2⟩
    | mutBorrow ℓ α₀ α τ_p w =>
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2.2.2 hnone.2.2 rfl
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none => trivial
        | some w =>
            change w.MutLoansLive (Γ.killSet Alpha)
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall.2.2.2 hnone.2 rfl
    | virtualMutLoan α₀ α w τ_f τs =>
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2.2.1 hnone.2.2 rfl
    | fakeMutLoan α w =>
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2 hnone.2 rfl
    | shrLoan ℓ α w =>
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2 hnone.2 rfl
    | shrBorrow =>
        trivial
    | deadShrBorrow α τ inner =>
        cases inner with
        | none => trivial
        | some w =>
            change w.MutLoansLive (Γ.killSet Alpha)
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall.2.2 hnone.2 rfl
    | box w =>
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall hnone rfl
    | bot inner τ =>
        cases inner with
        | none => trivial
        | some w =>
            change w.MutLoansLive (Γ.killSet Alpha)
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall hnone rfl

theorem Value.AllValidLifetimes.mutLoansLive_killSet_of_noHard
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {v : Value}, v.AllValidLifetimes Γ →
      v.NoHardPending Alpha →
      v.MutLoansLive (Γ.killSet Alpha) := by
  intro v hall hhard
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit =>
        trivial
    | pair v₀ v₁ =>
        exact ⟨ih v₀.depth (by
            simp [Value.depth] at hdepth ⊢
            omega) hall.1 hhard.1 rfl,
          ih v₁.depth (by
            simp [Value.depth] at hdepth ⊢
            omega) hall.2 hhard.2 rfl⟩
    | mutLoan ℓ α₀ α τ_f τs =>
        exact ⟨hall.2.1, hhard.2⟩
    | mutBorrow ℓ α₀ α τ_p w =>
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2.2.2 hhard.2 rfl
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none => trivial
        | some w =>
            change w.MutLoansLive (Γ.killSet Alpha)
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall.2.2.2 hhard rfl
    | virtualMutLoan α₀ α w τ_f τs =>
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2.2.1 hhard.2.2 rfl
    | fakeMutLoan α w =>
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2 hhard rfl
    | shrLoan ℓ α w =>
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2 hhard rfl
    | shrBorrow =>
        trivial
    | deadShrBorrow α τ inner =>
        cases inner with
        | none => trivial
        | some w =>
            change w.MutLoansLive (Γ.killSet Alpha)
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall.2.2 hhard rfl
    | box w =>
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall hhard rfl
    | bot inner τ =>
        cases inner with
        | none => trivial
        | some w =>
            change w.MutLoansLive (Γ.killSet Alpha)
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall hhard rfl

private theorem BC.LftCtx.killSet_kill_pending
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime}
    (hα : α = none ∨ BC.LftMem α Alpha) :
    (Γ.killSet Alpha).kill α = Γ.killSet Alpha := by
  cases α with
  | none => rfl
  | some α =>
      have hmem : α ∈ Alpha := by
        rcases hα with hnone | hmem
        · simp at hnone
        · exact hmem
      cases Γ
      simp [BC.LftCtx.killSet, BC.LftCtx.kill, hmem]

theorem Forgettable.mutBorrow_info
    {Γ : BC.LftCtx} {track : Option Lifetime} {inside : Bool}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hforget : Forgettable Γ track inside
      (.mutBorrow ℓ α₀ α τ_p v_c)) :
    ∃ τ_c,
      ToBC v_c τ_c ∧
      BC.Subtype (Γ.kill α) τ_c τ_p ∧
      Forgettable Γ α true v_c := by
  generalize htarget :
    Value.mutBorrow ℓ α₀ α τ_p v_c = target at hforget
  cases hforget with
  | mutBorrow hv hto hsub hinner =>
      have heq := htarget.trans hv
      injection heq
      subst_vars
      exact ⟨_, hto, hsub, hinner⟩
  | lit hv => simp_all
  | pair hv _ _ => simp_all
  | deadMutBorrow hv _ => simp_all
  | mutLoan hv _ => simp_all
  | virtualMutLoan hv _ _ => simp_all
  | fakeMutLoan hv _ _ => simp_all
  | shrLoan hv _ _ => simp_all
  | shrBorrow hv => simp_all
  | deadShrBorrow hv => simp_all
  | box hv _ => simp_all
  | bot hv => simp_all

structure SequenceLinks
    (Γ : BC.LftCtx) (Λ : Finset LoanId)
    (source target : Value) : Prop where
  mutLoanTargets : source.MutLoanTargets Γ target
  mutLoanOrigins : source.MutLoanOrigins Γ target
  mutBorrowTargets : source.MutBorrowTargets Γ target
  mutBorrowOrigins : source.MutBorrowOrigins target
  sharedLoanTargets : source.SharedLoanTargets Γ target
  sharedLoanOriginsOrFresh :
    source.SharedLoanOriginsOrFresh Λ target
  sharedBorrowOrigins : source.SharedBorrowOrigins Γ target

private theorem subtypedValSequence.links
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value} {τs : List BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hseq : subtypedValSequence Γ Λ source τs target) :
    SequenceLinks Γ Λ source target := by
  obtain ⟨vl, hlen, hfirst, hlast, hsubs, htos⟩ :=
    subtypedValSequence.exists_chain hseq
  exact {
    mutLoanTargets := Value.MutLoanTargets.chain
      hfirst hlast (fun i hi => (hsubs i hi).mutLoanTargets)
    mutLoanOrigins := Value.MutLoanOrigins.chain
      hfirst hlast (fun i hi => (hsubs i hi).mutLoanOrigins)
    mutBorrowTargets := Value.MutBorrowTargets.chain
      hfirst hlast (fun i hi => (hsubs i hi).mutBorrowTargets)
    mutBorrowOrigins := Value.MutBorrowOrigins.chain
      hfirst hlast (fun i hi => (hsubs i hi).mutBorrowOrigins)
    sharedLoanTargets := Value.SharedLoanTargets.chain
      hfirst hlast
        (fun i hi => (hsubs i hi).sharedLoanTargets hΓ)
    sharedLoanOriginsOrFresh :=
      Value.SharedLoanOriginsOrFresh.chain
        hfirst hlast
          (fun i hi => (hsubs i hi).sharedLoanOriginsOrFresh)
    sharedBorrowOrigins := Value.SharedBorrowOrigins.chain
      hfirst hlast (fun i hi => (hsubs i hi).sharedBorrowOrigins)
  }

def RestoredSequence
    (Γ Δ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (source : Value)
    (τ_f : BC.Value) (τs : List BC.Value) : Prop :=
  ∃ value,
    subtypedValSequence Γ Ω.loanSet source
      (τ_f :: τs) value ∧
    ToBC value (latestFuture τ_f τs) ∧
    value.WellFormed Γ ∧
    value.MutLoansLive Γ ∧
    value.AllValidLifetimes Δ ∧
    value.NoHardPending Alpha ∧
    (∀ hidden, value.AllEndable Δ Alpha hidden) ∧
    SequenceLinks Γ Ω.loanSet source value ∧
    value.transportWork ≤
      source.transportWork +
        bcValueWork τ_f + bcListWork τs

theorem Env.ReorgInvariant.restore_mutBorrow
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant Γ Alpha Ω'_r Ω)
    {π_b : BC.Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p v_c))
    (hα₀ : α₀ ∈ Alpha)
    (hhard : v_c.NoHardPending Alpha) :
    ∃ π_l α_l τ_f τs,
      EnvRead Ω π_l (.mutLoan ℓ α₀ α_l τ_f τs) ∧
      BC.Path.Disjoint π_l π_b ∧
      RestoredSequence (Γ.killSet Alpha) Γ Alpha Ω v_c τ_f τs := by
  obtain ⟨π_l, α_l₀, α_l, τ_f, τs,
      hloan, hdisj, hrel⟩ := hinv.2.2.2.2.2.1.mbToMl hborrow
  have hfixed : α_l₀ = α₀ := hrel.1
  subst α_l₀
  have hαPending : α = none ∨ BC.LftMem α Alpha := by
    cases α with
    | none => exact Or.inl rfl
    | some β =>
        by_cases hβ : β ∈ Alpha
        · exact Or.inr hβ
        · have hvalid :=
            hinv.2.2.2.1.read hborrow
          have hβlive : BC.LftLive (Γ.killSet Alpha) β :=
            ⟨hvalid.2.1, hβ⟩
          have hborrowWf :=
            hinv.2.2.2.2.2.1.wellFormed_read hborrow
          have hfixedDead :=
            BC.LftCtx.dead_killSet (Γ := Γ) hα₀
          have hβdead : BC.LftDead
              (Γ.killSet Alpha) (some β) :=
            .leDead hfixedDead hborrowWf.1
          exfalso
          exact (BC.IsEndableLftGroup.killSet_wellFormed
            hinv.2.1 hinv.1).not_live_of_dead hβdead hβlive
  have hforget :=
    hinv.2.2.1.read_mutBorrow hborrow hαPending
  obtain ⟨τ_c, hto_c, hcurrent, hforget_c⟩ :=
    hforget.mutBorrow_info
  have hkill :
      (Γ.killSet Alpha).kill α = Γ.killSet Alpha :=
    BC.LftCtx.killSet_kill_pending hαPending
  rw [hkill] at hcurrent
  have hseq :
      subtypeSequence (Γ.killSet Alpha)
        τ_c (τ_f :: τs) :=
    ⟨BC.Subtype.trans hcurrent hrel.2,
      (hinv.2.2.2.2.2.1.wellFormed_read hloan).2⟩
  have hvalueWf :=
    (hinv.2.2.2.2.2.1.wellFormed_read hborrow).2.2
  have hvalueValid :=
    (hinv.2.2.2.1.read hborrow).2.2.2
  have hmutLive :=
    hvalueValid.mutLoansLive_killSet_of_noHard hhard
  have hroot :=
    hborrow.append
      (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
  obtain ⟨v_f, hsequence, hto_f, hwf_f, hml_f, hwork,
      hvalid_f, hclean_f⟩ :=
    transportSubtypeSequenceBackward
      (BC.IsEndableLftGroup.killSet_wellFormed
        hinv.2.1 hinv.1)
      (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet)
      Finset.Subset.rfl hroot.loanSet_subset
      hmutLive hvalueWf hto_c hseq
  have hkillWf :=
    BC.IsEndableLftGroup.killSet_wellFormed
      hinv.2.1 hinv.1
  have hloanValid :=
    hinv.2.2.2.1.read hloan
  have hvalidOut : v_f.AllValidLifetimes Γ :=
    hvalid_f hvalueValid (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hloanValid.2.2.1
      · exact hloanValid.2.2.2 t ht)
  have hcleanOut : v_f.NoHardPending Alpha :=
    hclean_f Alpha hhard
      (fun δ hδ => BC.LftCtx.dead_killSet hδ)
  obtain ⟨hiddenLoan, hloanEndable, hloanForgettable⟩ :=
    Env.ReorgInvariant.read_allEndable hinv hloan
  have hlatestEndable :
      (latestFuture τ_f τs).recAllEndable Γ Alpha := by
    cases hiddenLoan with
    | false =>
        have hall := hloanEndable rfl
        exact latestFuture.recAllEndable
          (hall τ_f (by simp))
          (fun τ hτ => hall τ (by simp [hτ]))
    | true =>
        obtain ⟨track, inside, hforget⟩ :=
          hloanForgettable rfl
        exact BC.Value.recAllEndable_of_forgettable
          (BC.Value.AllLive.latestFuture
            hloanValid.2.2.1 hloanValid.2.2.2)
          (BC.Forgettable.mutLoan_inner hforget.mutLoan_future)
  have hendableOut :
      ∀ hidden, v_f.AllEndable Γ Alpha hidden := by
    intro hidden
    exact Value.AllEndable.of_source
      hinv.1 hinv.2.1 hwf_f hvalidOut
      (Or.inl ⟨_, hto_f, hlatestEndable⟩) hidden
  exact ⟨π_l, α_l, τ_f, τs, hloan, hdisj,
    ⟨v_f, hsequence, by
        simpa [latestFuture] using hto_f,
      hwf_f, hml_f, hvalidOut, hcleanOut, hendableOut,
      hsequence.links hkillWf, by
        simp only [bcListWork] at hwork ⊢
        omega⟩⟩

theorem Env.ReorgInvariant.restore_virtualMutLoan
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant Γ Alpha Ω'_r Ω)
    {π : BC.Path} {α₀ α : Lifetime}
    {v : Value} {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π
      (.virtualMutLoan α₀ α v τ_f τs))
    (hα₀ : α₀ ∈ Alpha)
    (hhard : v.NoHardPending Alpha) :
    RestoredSequence (Γ.killSet Alpha) Γ Alpha Ω v τ_f τs := by
  have hwf :=
    hinv.2.2.2.2.2.1.wellFormed_read hread
  obtain ⟨τ_v, hto_v, hsub_v⟩ := hwf.2.2.1
  have hkill :
      (Γ.killSet Alpha).kill (some α₀) =
        Γ.killSet Alpha :=
    BC.LftCtx.killSet_kill_pending (Or.inr hα₀)
  rw [hkill] at hsub_v
  have hseq :
      subtypeSequence (Γ.killSet Alpha)
        τ_v (τ_f :: τs) :=
    ⟨hsub_v, hwf.2.2.2.1⟩
  have hvalid :=
    hinv.2.2.2.1.read hread
  have hmutLive :=
    hvalid.2.2.1.mutLoansLive_killSet_of_noHard hhard
  have hroot :=
    hread.append
      (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨v_f, hsequence, hto_f, hwf_f, hml_f, hwork,
      hvalid_f, hclean_f⟩ :=
    transportSubtypeSequenceBackward
      (BC.IsEndableLftGroup.killSet_wellFormed
        hinv.2.1 hinv.1)
      (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet)
      Finset.Subset.rfl hroot.loanSet_subset
      hmutLive hwf.1 hto_v hseq
  have hkillWf :=
    BC.IsEndableLftGroup.killSet_wellFormed
      hinv.2.1 hinv.1
  have hvalidOut : v_f.AllValidLifetimes Γ :=
    hvalid_f hvalid.2.2.1 (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hvalid.2.2.2.1
      · exact hvalid.2.2.2.2 t ht)
  have hcleanOut : v_f.NoHardPending Alpha :=
    hclean_f Alpha hhard
      (fun δ hδ => BC.LftCtx.dead_killSet hδ)
  obtain ⟨hiddenVml, hvmlEndable, hvmlForgettable⟩ :=
    Env.ReorgInvariant.read_allEndable hinv hread
  have hlatestEndable :
      (latestFuture τ_f τs).recAllEndable Γ Alpha := by
    cases hiddenVml with
    | false =>
        have hall := hvmlEndable.2 rfl
        exact latestFuture.recAllEndable
          (hall τ_f (by simp))
          (fun τ hτ => hall τ (by simp [hτ]))
    | true =>
        obtain ⟨track, inside, hforget⟩ :=
          hvmlForgettable rfl
        exact BC.Value.recAllEndable_of_forgettable
          (BC.Value.AllLive.latestFuture
            hvalid.2.2.2.1 hvalid.2.2.2.2)
          (BC.Forgettable.mutLoan_inner
            hforget.virtualMutLoan_future)
  have hendableOut :
      ∀ hidden, v_f.AllEndable Γ Alpha hidden := by
    intro hidden
    exact Value.AllEndable.of_source
      hinv.1 hinv.2.1 hwf_f hvalidOut
      (Or.inl ⟨_, hto_f, hlatestEndable⟩) hidden
  exact ⟨v_f, hsequence, by
      simpa [latestFuture] using hto_f,
    hwf_f, hml_f, hvalidOut, hcleanOut, hendableOut,
    hsequence.links hkillWf, by
      simp only [bcListWork] at hwork ⊢
      omega⟩

end BorrowCheck.LLBCA
