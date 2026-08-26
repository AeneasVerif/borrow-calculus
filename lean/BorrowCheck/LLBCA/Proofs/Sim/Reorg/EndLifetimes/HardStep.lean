import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.PreserveHard
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.PreserveGiveBack
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.TransformVirtualToFake
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Restore
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LocalCleanup

namespace BorrowCheck.LLBCA

private theorem BC.Value.EndLifetimes.shrBorrow_none_left
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    {τ target : BC.Value}
    (hmem : BC.LftMem α Alpha)
    (h : BC.Value.EndLifetimes D Alpha
      (.shrBorrow α τ) target) :
    BC.Value.EndLifetimes D Alpha
      (.shrBorrow none τ) target := by
  cases h with
  | var hsource htarget => cases hsource
  | shrBorrowDead hsource htarget hmem' hinner =>
      injection hsource
      subst_vars
      exact .shrBorrowLive rfl rfl
        (by simp [BC.LftMem]) hinner
  | shrBorrowLive hsource htarget hnot hinner =>
      injection hsource
      subst_vars
      exact (hnot hmem).elim
  | lit hsource htarget => cases hsource
  | tuple hsource htarget hlen hcomponents => cases hsource
  | mutBorrowDead hsource htarget hmem' hp hc => cases hsource
  | mutBorrowLive hsource htarget hnot hp hc => cases hsource
  | mutLoanDead hsource htarget hmem' hinner => cases hsource
  | mutLoanLive hsource htarget hnot hinner => cases hsource
  | shrLoanDead hsource htarget hmem' hinner => cases hsource
  | shrLoanLive hsource htarget hnot hinner => cases hsource
  | box hsource htarget hinner => cases hsource
  | bot hsource htarget => cases hsource
  | adt =>
      simp_all
  | cons =>
      simp_all

private theorem BC.Value.EndLifetimes.mutLoan_none_left
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    {τ target : BC.Value}
    (hmem : BC.LftMem α Alpha)
    (h : BC.Value.EndLifetimes D Alpha
      (.mutLoan α τ) target) :
    BC.Value.EndLifetimes D Alpha
      (.mutLoan none τ) target := by
  cases h with
  | var hsource htarget => cases hsource
  | mutLoanDead hsource htarget hmem' hinner =>
      injection hsource
      subst_vars
      exact .mutLoanLive rfl rfl
        (by simp [BC.LftMem]) hinner
  | mutLoanLive hsource htarget hnot hinner =>
      injection hsource
      subst_vars
      exact (hnot hmem).elim
  | lit hsource htarget => cases hsource
  | tuple hsource htarget hlen hcomponents => cases hsource
  | mutBorrowDead hsource htarget hmem' hp hc => cases hsource
  | mutBorrowLive hsource htarget hnot hp hc => cases hsource
  | shrBorrowDead hsource htarget hmem' hinner => cases hsource
  | shrBorrowLive hsource htarget hnot hinner => cases hsource
  | shrLoanDead hsource htarget hmem' hinner => cases hsource
  | shrLoanLive hsource htarget hnot hinner => cases hsource
  | box hsource htarget hinner => cases hsource
  | bot hsource htarget => cases hsource
  | adt =>
      simp_all
  | cons =>
      simp_all

private theorem BC.Value.EndLifetimes.mutBorrow_none_left
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    {τ_p τ_c target : BC.Value}
    (hmem : BC.LftMem α Alpha)
    (h : BC.Value.EndLifetimes D Alpha
      (.mutBorrow α τ_p τ_c) target) :
    BC.Value.EndLifetimes D Alpha
      (.mutBorrow none τ_p τ_c) target := by
  cases h with
  | var hsource htarget => cases hsource
  | mutBorrowDead hsource htarget hmem' hp hc =>
      injection hsource
      subst_vars
      exact .mutBorrowLive rfl rfl
        (by simp [BC.LftMem]) hp hc
  | mutBorrowLive hsource htarget hnot hp hc =>
      injection hsource
      subst_vars
      exact (hnot hmem).elim
  | lit hsource htarget => cases hsource
  | tuple hsource htarget hlen hcomponents => cases hsource
  | shrBorrowDead hsource htarget hmem' hinner => cases hsource
  | shrBorrowLive hsource htarget hnot hinner => cases hsource
  | mutLoanDead hsource htarget hmem' hinner => cases hsource
  | mutLoanLive hsource htarget hnot hinner => cases hsource
  | shrLoanDead hsource htarget hmem' hinner => cases hsource
  | shrLoanLive hsource htarget hnot hinner => cases hsource
  | box hsource htarget hinner => cases hsource
  | bot hsource htarget => cases hsource
  | adt =>
      simp_all
  | cons =>
      simp_all

def ShrBorrowEndResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω'_r : BC.Env) (π : BC.Path) : Prop :=
  ∃ env τ,
    ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω env ∧
    EnvRead env π (.deadShrBorrow none τ none) ∧
    Env.AllValidLifetimes Γ env ∧
    env.pendingCount Alpha < Ω.pendingCount Alpha ∧
    BC.Env.EndLifetimes D Alpha env.toBC Ω'_r

theorem Env.ReorgInvariant.end_shrBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : BC.Path} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ : BC.Value}
    (hread : EnvRead Ω π
      (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hα₀ : α₀ ∈ Alpha) :
    ShrBorrowEndResult D Δ Γ Alpha Ω Ω'_r π := by
  obtain ⟨Ω', hwrite⟩ :=
    hread.write_exists (new := .deadShrBorrow none τ none)
  have hvalid := hinv.2.2.2.1.read hread
  have hnewValid :
      (Value.deadShrBorrow none τ none).AllValidLifetimes Γ :=
    ⟨trivial, hvalid.2.2.2⟩
  have hbalance :=
    Env.pendingCount_write_balance
      (Alpha := Alpha) hread hwrite
  have holdPos :
      0 < (Value.shrBorrow ℓ P α₀ τ₀ α τ).pendingCount Alpha := by
    simp only [Value.pendingCount, hα₀, ↓reduceIte]
    omega
  have hnewZero :
      (Value.deadShrBorrow none τ none).pendingCount Alpha = 0 := by
    rfl
  obtain ⟨Ω_r, hto, hend⟩ :=
    hinv.2.2.2.2.1
  rw [← hto] at hend
  have hαPending : α = none ∨ BC.LftMem α Alpha := by
    cases α with
    | none =>
        exact Or.inl rfl
    | some β =>
        by_cases hβ : β ∈ Alpha
        · exact Or.inr hβ
        · have hvalid := hinv.2.2.2.1.read hread
          have hβLive : BC.LftLive
              (Γ.killSet Alpha) β :=
            ⟨hvalid.2.2.1, hβ⟩
          have hfixedDead :=
            BC.LftCtx.dead_killSet (Γ := Γ) hα₀
          have hβDead : BC.LftDead
              (Γ.killSet Alpha) (some β) :=
            .leDead hfixedDead
              (hinv.2.2.2.2.2.1.wellFormed_read hread).1
          exact (BC.IsEndableLftGroup.killSet_wellFormed
            hinv.2.1 hinv.1).not_live_of_dead
              hβDead hβLive |>.elim
  have htarget :
      BC.Env.EndLifetimes D Alpha Ω'.toBC Ω'_r :=
    BC.Env.EndLifetimes.write_left_llbca
      hend hread hwrite (by
        intro target hold
        rcases hαPending with hnone | hmem
        · subst α
          simpa [Value.toBC, BC.Value.EndLifetimes]
            using hold
        · have hold' :
              BC.Value.EndLifetimes D Alpha
                (.shrBorrow α τ) target := by
            simpa only [Value.toBC] using hold
          simpa only [Value.toBC] using
            BC.Value.EndLifetimes.shrBorrow_none_left hmem hold')
  exact ⟨Ω', τ, ReorgEnd.single
      (.shrBorrowKill hread
        (BC.LftCtx.dead_killSet hα₀) hwrite),
    hwrite.read_written,
    hwrite.allValid hinv.2.2.2.1 hread hnewValid, by
      rw [hnewZero] at hbalance
      omega,
    htarget⟩

def VmlEndResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω'_r : BC.Env) (π : BC.Path) : Prop :=
  ∃ env value lifetime,
    ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω env ∧
    EnvRead env π (Value.fakeMutLoan lifetime value) ∧
    Env.AllValidLifetimes Γ env ∧
    (Value.fakeMutLoan lifetime value).noLifetimeFor Alpha ∧
    env.pendingCount Alpha < Ω.pendingCount Alpha ∧
    BC.Env.EndLifetimes D Alpha env.toBC Ω'_r ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r env ∧
    env.NoHardShrBorrow Alpha

theorem Env.ReorgInvariant.end_virtualMutLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : BC.Path} {α₀ α : Lifetime}
    {v : Value} {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π
      (.virtualMutLoan α₀ α v τ_f τs))
    (hα₀ : α₀ ∈ Alpha)
    (hhard : v.NoHardPending Alpha)
    (hnosb : Ω.NoHardShrBorrow Alpha) :
    VmlEndResult D Δ Γ Alpha Ω Ω'_r π := by
  obtain ⟨v_r, hsequence, hto_r, hwf_r, hml_r,
      hvalid_r, hhard_r, hlinks_r⟩ :=
    hinv.restore_virtualMutLoan hread hα₀ hhard
  have hendable_r :
      (Value.virtualMutLoan α₀ α v τ_f τs).Endable
        D Δ Γ Alpha →
      (Value.fakeMutLoan none v_r).Endable
        D Δ Γ Alpha := by
    intro hold
    have hv : v_r.Endable D Δ Γ Alpha :=
      Value.Endable.of_toBC hto_r
        (fun γ hmem => by
          change γ ∈ Γ.frozen \ (Alpha : Set Lifetime) at hmem
          exact hmem.1) hwf_r hinv.2.1 (by
        simpa only [Value.Endable] using hold)
    simpa only [Value.Endable] using hv
  obtain ⟨v_c, hclean, hvalid_c, hhard_c, hnone_c⟩ :=
    Value.simpleEndRun hvalid_r hhard_r
  obtain ⟨Ω_r, hto, hend⟩ :=
    hinv.2.2.2.2.1
  rw [← hto] at hend
  by_cases hα : α ∈ Alpha
  · let α' : Option Lifetime := none
    obtain ⟨Ω₁, hwrite⟩ :=
      hread.write_exists (new := .fakeMutLoan α' v_r)
    have hstep : DirectReorgEnd D Δ
        (Γ.killSet Alpha) Alpha Ω Ω₁ :=
      .virtualMutLoan hread
        (BC.LftCtx.dead_killSet hα₀)
        (Or.inr ⟨BC.LftCtx.dead_killSet hα, rfl⟩)
        hsequence hwrite
    have hroot₁ : EnvRead Ω₁ π (.fakeMutLoan α' v_r) :=
      hwrite.read_written
    have hwrapped :
        SimpleValueEnd (Γ.killSet Alpha) Alpha
          (.fakeMutLoan α' v_r) (.fakeMutLoan α' v_c) :=
      hclean.fakeMutLoan
    obtain ⟨Ω₂, hcleanEnv, hroot₂, hbalanceClean⟩ :=
      hwrapped.lift hroot₁
    have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ := by
      have hnew :
          (Value.fakeMutLoan α' v_r).AllValidLifetimes Γ :=
        ⟨trivial, hvalid_r⟩
      exact hwrite.allValid hinv.2.2.2.1 hread hnew
    have hvalid₂ := hcleanEnv.allValid hvalid₁
    have hbalanceFirst :=
      Env.pendingCount_write_balance
        (Alpha := Alpha) hread hwrite
    have holdPos :
        0 < (Value.virtualMutLoan α₀ α v τ_f τs).pendingCount Alpha := by
      simp only [Value.pendingCount, hα₀, ↓reduceIte]
      omega
    have hfinalZero :
        (Value.fakeMutLoan α' v_c).pendingCount Alpha = 0 :=
      Value.pendingCount_eq_zero.mpr
        (by
          simp only [Value.noLifetimeFor]
          exact ⟨by simp [α', BC.LftMem], hnone_c⟩)
    have htarget₁ :
        BC.Env.EndLifetimes D Alpha Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
          intro target hold
          simp only [Value.toBC]
          rw [hto_r.toBC_eq]
          have hmem : BC.LftMem (some α) Alpha := by
            simpa [BC.LftMem] using hα
          have hold' :
              BC.Value.EndLifetimes D Alpha
                (.mutLoan (some α) (latestFuture τ_f τs))
                target := by
            simpa only [Value.toBC] using hold
          simpa [α', hα, Value.toBC] using
            BC.Value.EndLifetimes.mutLoan_none_left hmem hold')
    have htarget₂ :=
      hcleanEnv.endTarget htarget₁
    have hsourceWf :=
      hinv.2.2.2.2.2.1.wellFormed_read hread
    have hlocalTransform :=
      Value.EndTransform.virtualMutLoan_fakeMutLoan_general
        hinv.2.2.2.2.2.1.declsWf
        (BC.IsEndableLftGroup.killSet_wellFormed
          hinv.2.1 hinv.1)
        hsourceWf hwf_r hsequence hto_r hlinks_r
        (BC.LftLe.deadLe .empty)
    obtain ⟨hinv₁, hnosb₁⟩ :=
      hinv.preserve_end_write hnosb hread hwrite
        hlocalTransform hendable_r (by
          intro hfrozen
          simp only [Value.Frozen] at hfrozen
          exact (hfrozen.1.2 hα₀).elim) hvalid₁ htarget₁
    obtain ⟨hinv₂, hnosb₂⟩ :=
      hcleanEnv.preserve hinv₁ hnosb₁
    exact ⟨Ω₂, v_c, α',
      (ReorgEnd.single hstep).trans hcleanEnv.toReorgEnd,
      hroot₂, hvalid₂, by
        simp only [Value.noLifetimeFor]
        exact ⟨by simp [α', BC.LftMem], hnone_c⟩, by
        rw [hfinalZero] at hbalanceClean
        omega,
      htarget₂, hinv₂, hnosb₂
    ⟩
  · let α' : Option Lifetime := some α
    have hαlive : BC.LftLive (Γ.killSet Alpha) α :=
      ⟨(hinv.2.2.2.1.read hread).2.1, hα⟩
    obtain ⟨Ω₁, hwrite⟩ :=
      hread.write_exists (new := .fakeMutLoan α' v_r)
    have hstep : DirectReorgEnd D Δ
        (Γ.killSet Alpha) Alpha Ω Ω₁ :=
      .virtualMutLoan hread
        (BC.LftCtx.dead_killSet hα₀)
        (Or.inl ⟨hαlive, rfl⟩)
        hsequence hwrite
    have hroot₁ : EnvRead Ω₁ π (.fakeMutLoan α' v_r) :=
      hwrite.read_written
    have hwrapped :
        SimpleValueEnd (Γ.killSet Alpha) Alpha
          (.fakeMutLoan α' v_r) (.fakeMutLoan α' v_c) :=
      hclean.fakeMutLoan
    obtain ⟨Ω₂, hcleanEnv, hroot₂, hbalanceClean⟩ :=
      hwrapped.lift hroot₁
    have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ := by
      have hnew :
          (Value.fakeMutLoan α' v_r).AllValidLifetimes Γ :=
        ⟨(hinv.2.2.2.1.read hread).2.1, hvalid_r⟩
      exact hwrite.allValid hinv.2.2.2.1 hread hnew
    have hvalid₂ := hcleanEnv.allValid hvalid₁
    have hbalanceFirst :=
      Env.pendingCount_write_balance
        (Alpha := Alpha) hread hwrite
    have holdPos :
        0 < (Value.virtualMutLoan α₀ α v τ_f τs).pendingCount Alpha := by
      simp only [Value.pendingCount, hα₀, ↓reduceIte]
      omega
    have hα'mem : ¬ BC.LftMem α' Alpha := by
      simpa [α', BC.LftMem] using hα
    have hfinalZero :
        (Value.fakeMutLoan α' v_c).pendingCount Alpha = 0 :=
      Value.pendingCount_eq_zero.mpr (by
        simp only [Value.noLifetimeFor]
        exact ⟨hα'mem, hnone_c⟩)
    have htarget₁ :
        BC.Env.EndLifetimes D Alpha Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
          intro target hold
          simp only [Value.toBC]
          rw [hto_r.toBC_eq]
          simpa [α', hα, Value.toBC] using hold)
    have htarget₂ :=
      hcleanEnv.endTarget htarget₁
    have hsourceWf :=
      hinv.2.2.2.2.2.1.wellFormed_read hread
    have hlocalTransform :=
      Value.EndTransform.virtualMutLoan_fakeMutLoan_general
        hinv.2.2.2.2.2.1.declsWf
        (BC.IsEndableLftGroup.killSet_wellFormed
          hinv.2.1 hinv.1)
        hsourceWf hwf_r hsequence hto_r hlinks_r
        (BC.LftLe.refl rfl)
    obtain ⟨hinv₁, hnosb₁⟩ :=
      hinv.preserve_end_write hnosb hread hwrite
        hlocalTransform (fun hold => by
          simpa only [Value.Endable] using
            hendable_r hold) (by
          intro hfrozen
          simp only [Value.Frozen] at hfrozen
          exact (hfrozen.1.2 hα₀).elim) hvalid₁ htarget₁
    obtain ⟨hinv₂, hnosb₂⟩ :=
      hcleanEnv.preserve hinv₁ hnosb₁
    exact ⟨Ω₂, v_c, α',
      (ReorgEnd.single hstep).trans hcleanEnv.toReorgEnd,
      hroot₂, hvalid₂, by
        simp only [Value.noLifetimeFor]
        exact ⟨hα'mem, hnone_c⟩, by
        rw [hfinalZero] at hbalanceClean
        omega,
      htarget₂, hinv₂, hnosb₂
    ⟩

def MutBorrowEndResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω'_r : BC.Env)
    (π_b π_l : BC.Path) : Prop :=
  ∃ env value lifetime τ_p τ_c,
    ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω env ∧
    EnvRead env π_b (.deadMutBorrow none τ_p τ_c none) ∧
    /- `ReorgEnd-MutableBorrow-Kill` gives the restored value back wrapped in a
       fake mutable loan only when the ended loan was visible; a hidden loan is
       absent from the BC view, so the bare value is written instead. -/
    (EnvRead env π_l (.fakeMutLoan lifetime value) ∨
      (lifetime = none ∧ EnvRead env π_l value)) ∧
    Env.AllValidLifetimes Γ env ∧
    (Value.fakeMutLoan lifetime value).noLifetimeFor Alpha ∧
    env.pendingCount Alpha < Ω.pendingCount Alpha ∧
    BC.Env.EndLifetimes D Alpha env.toBC Ω'_r ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r env ∧
    env.NoHardShrBorrow Alpha

theorem Env.ReorgInvariant.end_mutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b : BC.Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p v))
    (hα₀ : α₀ ∈ Alpha)
    (hfuture : ∀ {vis : Bool} {π_l : BC.Path} {α_l : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      HasType D Δ (Γ.killSet Alpha) v τ_f)
    (hhard : v.NoHardPending Alpha)
    (hnosb : Ω.NoHardShrBorrow Alpha) :
    ∃ π_l,
      MutBorrowEndResult D Δ Γ Alpha Ω Ω'_r π_b π_l := by
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj,
      v_r, hsequence, hto_r, hwf_r, hml_r,
      hvalid_r, hhard_r, hlinks_r⟩ :=
    hinv.restore_mutBorrow hborrow hfuture hhard
  have hendable_r :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ Γ Alpha →
      v_r.Endable D Δ Γ Alpha := by
    intro hold
    simp only [Value.Endable] at hold
    exact Value.Endable.of_toBC hto_r
      (fun γ hmem => by
        change γ ∈ Γ.frozen \ (Alpha : Set Lifetime) at hmem
        exact hmem.1) hwf_r hinv.2.1 hold
  obtain ⟨v_c, hclean, hvalid_c, hhard_c, hnone_c⟩ :=
    Value.simpleEndRun hvalid_r hhard_r
  let τ_c := v.toBC
  obtain ⟨Ω_r, hto, hend⟩ :=
    hinv.2.2.2.2.1
  rw [← hto] at hend
  have hαPending : α = none ∨ BC.LftMem α Alpha := by
    cases α with
    | none =>
        exact Or.inl rfl
    | some β =>
        by_cases hβ : β ∈ Alpha
        · exact Or.inr hβ
        · have hvalid :=
            hinv.2.2.2.1.read hborrow
          have hβLive : BC.LftLive
              (Γ.killSet Alpha) β :=
            ⟨hvalid.2.1, hβ⟩
          have hfixedDead :=
            BC.LftCtx.dead_killSet (Γ := Γ) hα₀
          have hβDead : BC.LftDead
              (Γ.killSet Alpha) (some β) :=
            .leDead hfixedDead
              (hinv.2.2.2.2.2.1.wellFormed_read hborrow).1
          exact (BC.IsEndableLftGroup.killSet_wellFormed
            hinv.2.1 hinv.1).not_live_of_dead
              hβDead hβLive |>.elim
  by_cases hα_l : α_l ∈ Alpha
  · let α'_l : Option Lifetime := none
    obtain ⟨Ω₁, hwrite_b⟩ :=
      hborrow.write_exists
        (new := .deadMutBorrow none τ_p τ_c none)
    have hloan₁ : EnvRead Ω₁ π_l
        (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    obtain ⟨Ω₂, hwrite_l⟩ :=
      hloan₁.write_exists
        (new := if vis then Value.fakeMutLoan α'_l v_r else v_r)
    have hstep : DirectReorgEnd D Δ
        (Γ.killSet Alpha) Alpha Ω Ω₂ :=
      .mutBorrowKill hborrow hloan hdisj.symm
        (BC.LftCtx.dead_killSet hα₀)
        (Or.inr ⟨BC.LftCtx.dead_killSet hα_l, rfl⟩)
        (ToBC.total (v := v) (by
          have h' := Value.WellFormed.consIndexed _
            (Env.WellFormed.readValue hinv.2.2.2.2.2.1 hborrow).2.2.1
          exact h')) hwrite_b hsequence hwrite_l
    have hroot₂ : EnvRead Ω₂ π_l
        (if vis then Value.fakeMutLoan α'_l v_r else v_r) :=
      hwrite_l.read_written
    have hwrapped :
        SimpleValueEnd (Γ.killSet Alpha) Alpha
          (if vis then Value.fakeMutLoan α'_l v_r else v_r)
          (if vis then Value.fakeMutLoan α'_l v_c else v_c) := by
      cases vis with
      | true =>
          show SimpleValueEnd (Γ.killSet Alpha) Alpha
            (Value.fakeMutLoan α'_l v_r) (Value.fakeMutLoan α'_l v_c)
          exact hclean.fakeMutLoan
      | false =>
          show SimpleValueEnd (Γ.killSet Alpha) Alpha v_r v_c
          exact hclean
    have hborrow₂ : EnvRead Ω₂ π_b
        (.deadMutBorrow none τ_p τ_c none) :=
      (EnvWrite.read_disjoint hwrite_l hdisj).mpr
        hwrite_b.read_written
    obtain ⟨Ω₃, hcleanEnv, hroot₃, hborrow₃,
        hbalanceClean⟩ :=
      SimpleValueEnd.lift_disjoint
        hroot₂ hborrow₂ hdisj hwrapped
    have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ := by
      have hold := hinv.2.2.2.1.read hborrow
      have hnew :
          (Value.deadMutBorrow none τ_p τ_c none).AllValidLifetimes Γ :=
        ⟨trivial, hold.2.2.1,
          toBC_allLive hold.2.2.2 (ToBC.total (v := v) (by
          have h' := Value.WellFormed.consIndexed _
            (Env.WellFormed.readValue hinv.2.2.2.2.2.1 hborrow).2.2.1
          exact h'))⟩
      exact hwrite_b.allValid hinv.2.2.2.1 hborrow hnew
    have hvalid₂ : Env.AllValidLifetimes Γ Ω₂ := by
      have hnew :
          (if vis then Value.fakeMutLoan α'_l v_r else v_r).AllValidLifetimes
            Γ := by
        cases vis with
        | true =>
            show (Value.fakeMutLoan α'_l v_r).AllValidLifetimes Γ
            exact ⟨trivial, hvalid_r⟩
        | false =>
            show v_r.AllValidLifetimes Γ
            exact hvalid_r
      exact hwrite_l.allValid hvalid₁ hloan₁ hnew
    have hvalid₃ := hcleanEnv.allValid hvalid₂
    have hbalanceBorrow :=
      Env.pendingCount_write_balance
        (Alpha := Alpha) hborrow hwrite_b
    have hdeadZero :
        (Value.deadMutBorrow none τ_p τ_c none).pendingCount Alpha = 0 := by
      rfl
    rw [hdeadZero] at hbalanceBorrow
    have hbalanceLoan :=
      Env.pendingCount_write_balance
        (Alpha := Alpha) hloan₁ hwrite_l
    have hborrowPos :
        0 < (Value.mutBorrow ℓ α₀ α τ_p v).pendingCount Alpha := by
      simp only [Value.pendingCount, hα₀, ↓reduceIte]
      omega
    have hloanPos :
        0 < (Value.mutLoan vis ℓ α₀ α_l τ_f τs).pendingCount Alpha := by
      simp only [Value.pendingCount, hα₀, hα_l, ↓reduceIte]
      omega
    have hnone_w :
        (if vis then Value.fakeMutLoan α'_l v_c else v_c).noLifetimeFor
          Alpha := by
      cases vis with
      | true =>
          show (Value.fakeMutLoan α'_l v_c).noLifetimeFor Alpha
          simp only [Value.noLifetimeFor]
          exact ⟨by simp [α'_l, BC.LftMem], hnone_c⟩
      | false =>
          show v_c.noLifetimeFor Alpha
          exact hnone_c
    have hfakeZero :
        (if vis then Value.fakeMutLoan α'_l v_c else v_c).pendingCount
          Alpha = 0 :=
      Value.pendingCount_eq_zero.mpr hnone_w
    have htarget₁ :
        BC.Env.EndLifetimes D Alpha Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hborrow hwrite_b (by
          intro target hold
          rcases hαPending with hnone | hmem
          · subst α
            simpa [τ_c, Value.toBC,
              BC.Value.EndLifetimes] using hold
          · have hold' :
                BC.Value.EndLifetimes D Alpha
                  (.mutBorrow α τ_p v.toBC) target := by
              simpa only [τ_c, Value.toBC] using hold
            simpa [τ_c, Value.toBC] using
              BC.Value.EndLifetimes.mutBorrow_none_left hmem hold')
    have htarget₂ :
        BC.Env.EndLifetimes D Alpha Ω₂.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        htarget₁ hloan₁ hwrite_l (by
          intro target hold
          cases vis with
          | true =>
              /- `ToBc-MutLoan-Visible`: the loan is a mutable loan in the BC
                 view, and so is the fake mutable loan given back, so
                 `End-MutableLoan-Dead` relates the two. -/
              show BC.Value.EndLifetimes D Alpha
                (Value.fakeMutLoan α'_l v_r).toBC target
              simp only [Value.toBC]
              rw [hto_r.toBC_eq]
              have hmem : BC.LftMem (some α_l) Alpha := by
                simpa [BC.LftMem] using hα_l
              have hold' :
                  BC.Value.EndLifetimes D Alpha
                    (.mutLoan (some α_l) (latestFuture τ_f τs))
                    target := by
                simpa only [Value.toBC] using hold
              simpa [α'_l, hα_l, Value.toBC] using
                BC.Value.EndLifetimes.mutLoan_none_left hmem hold'
          | false =>
              /- `ToBc-MutLoan-Hidden`: the loan is absent from the BC view, and
                 the bare value written back converts to exactly the loan's own
                 BC image `latestFuture τ_f τ̄s`, so the BC end point does not
                 move at all. -/
              show BC.Value.EndLifetimes D Alpha v_r.toBC target
              rw [hto_r.toBC_eq]
              simpa only [Value.toBC] using hold)
    have htarget₃ :=
      hcleanEnv.endTarget htarget₂
    obtain ⟨hinv₂, hnosb₂⟩ :=
      hinv.preserve_giveBack hnosb
        hborrow hloan hdisj hα₀ hαPending
        (ToBC.total (v := v) (by
          have h' := Value.WellFormed.consIndexed _
            (Env.WellFormed.readValue hinv.2.2.2.2.2.1 hborrow).2.2.1
          exact h')) hwrite_b hsequence hto_r
        hwf_r hendable_r hlinks_r
        (BC.LftLe.deadLe .empty) hwrite_l
        hvalid₂ htarget₂
    obtain ⟨hinv₃, hnosb₃⟩ :=
      hcleanEnv.preserve hinv₂ hnosb₂
    exact ⟨π_l, Ω₃, v_c, α'_l, τ_p, τ_c,
      (ReorgEnd.single hstep).trans hcleanEnv.toReorgEnd,
      hborrow₃, by
        cases vis with
        | true =>
            exact Or.inl hroot₃
        | false =>
            exact Or.inr ⟨rfl, hroot₃⟩,
      hvalid₃, by
        simp only [Value.noLifetimeFor]
        exact ⟨by simp [α'_l, BC.LftMem], hnone_c⟩, by
        rw [hfakeZero] at hbalanceClean
        omega,
      htarget₃, hinv₃, hnosb₃⟩
  · let α'_l : Option Lifetime := some α_l
    have hα_l_live : BC.LftLive (Γ.killSet Alpha) α_l :=
      ⟨(hinv.2.2.2.1.read hloan).2.1, hα_l⟩
    /- The loan is visible here: a hidden loan's current lifetime is dead by
       well-formedness in `Γ ∖ Alpha`, while `α_l ∉ Alpha` keeps it live there. -/
    have hvisible : vis = true := by
      cases vis with
      | true => rfl
      | false =>
          exact ((BC.IsEndableLftGroup.killSet_wellFormed
            hinv.2.1 hinv.1).not_live_of_dead
              ((hinv.2.2.2.2.2.1.wellFormed_read hloan).2.1 rfl)
              hα_l_live).elim
    subst hvisible
    obtain ⟨Ω₁, hwrite_b⟩ :=
      hborrow.write_exists
        (new := .deadMutBorrow none τ_p τ_c none)
    have hloan₁ : EnvRead Ω₁ π_l
        (.mutLoan true ℓ α₀ α_l τ_f τs) :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    obtain ⟨Ω₂, hwrite_l⟩ :=
      hloan₁.write_exists (new := .fakeMutLoan α'_l v_r)
    have hstep : DirectReorgEnd D Δ
        (Γ.killSet Alpha) Alpha Ω Ω₂ :=
      .mutBorrowKill hborrow hloan hdisj.symm
        (BC.LftCtx.dead_killSet hα₀)
        (Or.inl ⟨hα_l_live, rfl⟩)
        (ToBC.total (v := v) (by
          have h' := Value.WellFormed.consIndexed _
            (Env.WellFormed.readValue hinv.2.2.2.2.2.1 hborrow).2.2.1
          exact h')) hwrite_b hsequence hwrite_l
    have hroot₂ : EnvRead Ω₂ π_l (.fakeMutLoan α'_l v_r) :=
      hwrite_l.read_written
    have hwrapped := hclean.fakeMutLoan (α := α'_l)
    have hborrow₂ : EnvRead Ω₂ π_b
        (.deadMutBorrow none τ_p τ_c none) :=
      (EnvWrite.read_disjoint hwrite_l hdisj).mpr
        hwrite_b.read_written
    obtain ⟨Ω₃, hcleanEnv, hroot₃, hborrow₃,
        hbalanceClean⟩ :=
      SimpleValueEnd.lift_disjoint
        hroot₂ hborrow₂ hdisj hwrapped
    have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ := by
      have hold := hinv.2.2.2.1.read hborrow
      have hnew :
          (Value.deadMutBorrow none τ_p τ_c none).AllValidLifetimes Γ :=
        ⟨trivial, hold.2.2.1,
          toBC_allLive hold.2.2.2 (ToBC.total (v := v) (by
          have h' := Value.WellFormed.consIndexed _
            (Env.WellFormed.readValue hinv.2.2.2.2.2.1 hborrow).2.2.1
          exact h'))⟩
      exact hwrite_b.allValid hinv.2.2.2.1 hborrow hnew
    have hvalid₂ : Env.AllValidLifetimes Γ Ω₂ := by
      have hnew :
          (Value.fakeMutLoan α'_l v_r).AllValidLifetimes Γ :=
        ⟨(hinv.2.2.2.1.read hloan).2.1, hvalid_r⟩
      exact hwrite_l.allValid hvalid₁ hloan₁ hnew
    have hvalid₃ := hcleanEnv.allValid hvalid₂
    have hbalanceBorrow :=
      Env.pendingCount_write_balance
        (Alpha := Alpha) hborrow hwrite_b
    have hdeadZero :
        (Value.deadMutBorrow none τ_p τ_c none).pendingCount Alpha = 0 := by
      rfl
    rw [hdeadZero] at hbalanceBorrow
    have hbalanceLoan :=
      Env.pendingCount_write_balance
        (Alpha := Alpha) hloan₁ hwrite_l
    have hborrowPos :
        0 < (Value.mutBorrow ℓ α₀ α τ_p v).pendingCount Alpha := by
      simp only [Value.pendingCount, hα₀, ↓reduceIte]
      omega
    have hloanPos :
        0 < (Value.mutLoan true ℓ α₀ α_l τ_f τs).pendingCount Alpha := by
      simp only [Value.pendingCount, hα₀, ↓reduceIte]
      omega
    have hα'mem : ¬ BC.LftMem α'_l Alpha := by
      simpa [α'_l, BC.LftMem] using hα_l
    have hfakeZero :
        (Value.fakeMutLoan α'_l v_c).pendingCount Alpha = 0 :=
      Value.pendingCount_eq_zero.mpr (by
        simp only [Value.noLifetimeFor]
        exact ⟨hα'mem, hnone_c⟩)
    have htarget₁ :
        BC.Env.EndLifetimes D Alpha Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hborrow hwrite_b (by
          intro target hold
          rcases hαPending with hnone | hmem
          · subst α
            simpa [τ_c, Value.toBC,
              BC.Value.EndLifetimes] using hold
          · have hold' :
                BC.Value.EndLifetimes D Alpha
                  (.mutBorrow α τ_p v.toBC) target := by
              simpa only [τ_c, Value.toBC] using hold
            simpa [τ_c, Value.toBC] using
              BC.Value.EndLifetimes.mutBorrow_none_left hmem hold')
    have htarget₂ :
        BC.Env.EndLifetimes D Alpha Ω₂.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        htarget₁ hloan₁ hwrite_l (by
          intro target hold
          simp only [Value.toBC]
          rw [hto_r.toBC_eq]
          simpa [α'_l, hα_l, Value.toBC] using hold)
    have htarget₃ :=
      hcleanEnv.endTarget htarget₂
    obtain ⟨hinv₂, hnosb₂⟩ :=
      hinv.preserve_giveBack hnosb
        hborrow hloan hdisj hα₀ hαPending
        (ToBC.total (v := v) (by
          have h' := Value.WellFormed.consIndexed _
            (Env.WellFormed.readValue hinv.2.2.2.2.2.1 hborrow).2.2.1
          exact h')) hwrite_b hsequence hto_r
        hwf_r hendable_r hlinks_r
        (BC.LftLe.refl rfl) hwrite_l
        hvalid₂ htarget₂
    obtain ⟨hinv₃, hnosb₃⟩ :=
      hcleanEnv.preserve hinv₂ hnosb₂
    exact ⟨π_l, Ω₃, v_c, α'_l, τ_p, τ_c,
      (ReorgEnd.single hstep).trans hcleanEnv.toReorgEnd,
      hborrow₃, Or.inl hroot₃, hvalid₃, by
        simp only [Value.noLifetimeFor]
        exact ⟨hα'mem, hnone_c⟩, by
        rw [hfakeZero] at hbalanceClean
        omega,
      htarget₃, hinv₃, hnosb₃⟩

end BorrowCheck.LLBCA
