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


/-- The result of `ReorgEnd-MutableBorrow-Cyclic`: no value is given back, so
    there is no `π_l` to speak of and no restored value.  What the schedule
    needs is exactly the common core — a `ReorgEnd` sequence, a strictly smaller
    pending count, the BC end point, and the invariant. -/
def MutBorrowCyclicResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω'_r : BC.Env)
    (π_b : BC.Path) : Prop :=
  ∃ env ℓ τ_p τ_c v_c,
    ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω env ∧
    EnvRead env π_b (.cyclicMutBorrow ℓ none τ_p τ_c v_c) ∧
    Env.AllValidLifetimes Γ env ∧
    env.pendingCount Alpha < Ω.pendingCount Alpha ∧
    BC.Env.EndLifetimes D Alpha env.toBC Ω'_r ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r env ∧
    env.NoHardShrBorrow Alpha

/-- **KNOWN GAP** — the cross-value obligations of `Env.WellFormed` for the one
    environment write that *creates* a cyclic pair
    (`ReorgEnd-MutableBorrow-Cyclic`).

    See `reports/BLOCKERS-cyclic-pair-creation.md`.

    The statement is *believed true*, and it is discharged **by construction**:

    * `cmlToCmb` / `cmbToCml`: the freshly written cyclic mutable loan sits at
      `π_b ++ (.cycle :: P_l)` in `Ω₁` and the freshly written cyclic mutable
      borrow at `π_b`, both carrying the identifier `ℓ`, and `hfuture` types the
      retained value `v'_c` at the loan's base future type `τ_f`.  Every *other*
      cyclic pair is transported unchanged, because a `Write` neither creates
      nor destroys a constructor away from its own path.
    * `loanUnique` / `borrowUnique`: the write neither creates nor destroys an
      identifier — `ℓ` moves from a `(mutLoan, mutBorrow)` pair to a
      `(cyclicMutLoan, cyclicMutBorrow)` pair at *related* paths (the loan stays
      at the same position inside the borrowed value, only reached through
      `cycle` instead of `deref`), and both `PathElems.branches` and
      `PathElems.borrowTrace` treat `cycle` exactly as `deref`.
    * `mlToMb` / `mbToMl`: the only mutable loan and mutable borrow that
      disappear are `ℓ`'s own pair, and they disappear together.
    * `sbToSl`: no shared loan or shared borrow is touched, and place evaluation
      reaches the retained value through `PlaceProj-CyclicMutableLoan`.
    * `NoHardShrBorrow`: no shared borrow is created.

    What is missing is *machinery*: every existing environment-level transport
    family (`Env.RootEndTransform`, `Env.SharedTransform`, `Value.EndTransform`)
    presupposes that the local step is a `Subtype`/end step, which
    `ReorgEnd-MutableBorrow-Cyclic` deliberately is **not** — it is the one rule
    that turns a `(ML, MB)` pair into a `(CML, CMB)` pair.  A dedicated
    `Env.CyclicPairCreated` transport family is needed. -/
private theorem Env.cyclicPairCreated_wellFormed {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ : Env} {π_b : BC.Path} {P_l : BC.PathElems}
    {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {α α'_l : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value} {v v'_c : Value}
    (_hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω)
    (_hnosb : Ω.NoHardShrBorrow Alpha)
    (_hbindings : ∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha))
    (_hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p v))
    (_hloan : EnvRead Ω (π_b ++ (BC.PathElem.deref :: P_l))
      (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (_hfuture : HasType D Δ (Γ.killSet Alpha) v'_c τ_f)
    (_hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ α'_l τ_f τs) v'_c)
    (_hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ none τ_p τ_c v'_c) Ω₁) :
    Env.WellFormed D Δ (Γ.killSet Alpha) Ω₁ ∧
      Ω₁.NoHardShrBorrow Alpha := by
  sorry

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
    (∃ π_l,
      MutBorrowEndResult D Δ Γ Alpha Ω Ω'_r π_b π_l) ∨
    MutBorrowCyclicResult D Δ Γ Alpha Ω Ω'_r π_b := by
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hdichotomy,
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
  by_cases hdisj : BC.Path.Disjoint π_l π_b
  case neg =>
    /- **`ReorgEnd-MutableBorrow-Cyclic`.**  The mutable loan does not sit
       beside its borrow but strictly *inside* it, so the borrowed value cannot
       be given back: the pair becomes cyclic instead.  The whole rule is a
       **single** environment write at `π_b`; the loan is turned into a cyclic
       mutable loan at the *value* level, before the environment ever sees a
       cyclic mutable borrow. -/
    refine Or.inr ?_
    have hinside : BC.Path.IsPrefix (π_b ++ [BC.PathElem.deref]) π_l :=
      hdichotomy.resolve_left hdisj
    have hprefix : BC.Path.IsPrefix π_b π_l :=
      ⟨hinside.1, List.IsPrefix.trans ⟨[BC.PathElem.deref], rfl⟩ hinside.2⟩
    have hne : π_l ≠ π_b := by
      intro heq
      subst π_l
      have hvalue := EnvRead.det hborrow hloan
      simp at hvalue
    obtain ⟨P_l, hπ_l, hreadInner⟩ :=
      hborrow.mutBorrow_prefix_inner hloan hprefix hne
    have hD := hinv.2.2.2.2.2.1.declsWf
    have hloanWf := hinv.2.2.2.2.2.1.wellFormed_read hloan
    have hborrowWf := hinv.2.2.2.2.2.1.wellFormed_read hborrow
    have hborrowValid := hinv.2.2.2.1.read hborrow
    have hvWf : v.WellFormed D Δ (Γ.killSet Alpha) := hborrowWf.2.2.1
    /- The live/dead split on the loan's current lifetime, identical to the
       `-Kill` branch. -/
    obtain ⟨α'_l, hsplit, hα'notmem, hα'le⟩ :
        ∃ α'_l : Option Lifetime,
          ((BC.LftLive (Γ.killSet Alpha) α_l ∧ α'_l = some α_l) ∨
            (BC.LftDead (Γ.killSet Alpha) (some α_l) ∧ α'_l = none)) ∧
          ¬ BC.LftMem α'_l Alpha ∧
          BC.LftLe (Γ.killSet Alpha) α'_l (some α_l) := by
      by_cases hα_l : α_l ∈ Alpha
      · exact ⟨none, Or.inr ⟨BC.LftCtx.dead_killSet hα_l, rfl⟩,
          by simp [BC.LftMem], BC.LftLe.deadLe .empty⟩
      · exact ⟨some α_l,
          Or.inl ⟨⟨(hinv.2.2.2.1.read hloan).2.1, hα_l⟩, rfl⟩,
          by simpa [BC.LftMem] using hα_l, BC.LftLe.refl rfl⟩
    /- Step 1: rewrite the loan into a cyclic mutable loan *inside* `v`. -/
    obtain ⟨v'_c, hwriteInner⟩ :=
      read_write_exists hreadInner (.cyclicMutLoan vis ℓ α'_l τ_f τs)
    have hcmlWf :
        (Value.cyclicMutLoan vis ℓ α'_l τ_f τs).WellFormed
          D Δ (Γ.killSet Alpha) := by
      refine ⟨?_, hloanWf.2.2.1, hloanWf.2.2.2.1, hloanWf.2.2.2.2⟩
      intro hhidden
      exact BC.LftDead.leDead (hloanWf.2.1 hhidden) hα'le
    have hcmlEnd :
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable D Δ Γ Alpha →
        (Value.cyclicMutLoan vis ℓ α'_l τ_f τs).Endable D Δ Γ Alpha := by
      intro h
      simpa only [Value.Endable] using h
    have hcmlFrozen :
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Frozen (Γ.killSet Alpha) →
        (Value.cyclicMutLoan vis ℓ α'_l τ_f τs).Frozen (Γ.killSet Alpha) := by
      intro hfrozen
      simp only [Value.Frozen] at hfrozen
      exact (hfrozen.1.2 hα₀).elim
    have hcmlSub :
        BC.Subtype D Δ.toBC (Γ.killSet Alpha)
          (Value.cyclicMutLoan vis ℓ α'_l τ_f τs).toBC
          (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact .mutLoan rfl rfl hα'le (.refl rfl)
      | false =>
          simp only [Value.toBC]
          exact .refl rfl
    have hpres :=
      Value.endWrite_preserves (hidden := true) (Alpha := Alpha)
        hD hvWf (by simp) hreadInner hwriteInner
        hcmlWf hcmlEnd hcmlFrozen hcmlSub
    have hv'Wf : v'_c.WellFormed D Δ (Γ.killSet Alpha) := hpres.wellFormed
    have hloanValid := hinv.2.2.2.1.read hloan
    have hα'Live : BC.LftLiveOpt Γ α'_l := by
      rcases hsplit with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hloanValid.2.1
      · trivial
    have hv'Valid : v'_c.AllValidLifetimes Γ :=
      Value.AllLive.write hborrowValid.2.2.2 hwriteInner
        ⟨hα'Live, hloanValid.2.2.1, hloanValid.2.2.2⟩
    have hto_c : ToBC v'_c v'_c.toBC :=
      ToBC.total (v := v'_c) (Value.WellFormed.consIndexed _ hv'Wf)
    /- Step 2: the single environment write that creates the pair. -/
    obtain ⟨Ω₁, hwrite_b⟩ :=
      hborrow.write_exists
        (new := .cyclicMutBorrow ℓ none τ_p v'_c.toBC v'_c)
    have hstep : DirectReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω Ω₁ :=
      .mutBorrowCyclic hborrow (hπ_l ▸ hloan)
        (BC.LftCtx.dead_killSet hα₀) hsplit hwriteInner hto_c hwrite_b
    /- The stored types and the well-formedness of the new value. -/
    have hdeadCurrent : BC.LftDead (Γ.killSet Alpha) α := by
      rcases hαPending with hnone | hmem
      · subst α
        exact .empty
      · cases α with
        | none => simp [BC.LftMem] at hmem
        | some α => exact BC.LftCtx.dead_killSet hmem
    have hcmbSub :
        BC.Subtype D Δ.toBC (Γ.killSet Alpha)
          (Value.cyclicMutBorrow ℓ none τ_p v'_c.toBC v'_c).toBC
          (Value.mutBorrow ℓ α₀ α τ_p v).toBC := by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hdeadCurrent) (.refl rfl)
        hpres.subtype
    have hcurrentCompat : BC.Compat D v.toBC τ_p := by
      obtain ⟨σ, htoσ, hcompatσ⟩ := hborrowWf.2.1
      rw [htoσ.toBC_eq]
      exact hcompatσ
    have hretainedCompat : BC.Compat D v'_c.toBC τ_p :=
      BC.Compat.trans (hpres.subtype.toCompat hD hv'Wf.toBC) hcurrentCompat
    have hcmbWf :
        (Value.cyclicMutBorrow ℓ none τ_p v'_c.toBC v'_c).WellFormed
          D Δ (Γ.killSet Alpha) :=
      ⟨hretainedCompat.symm, .empty,
        ⟨v'_c.toBC, hto_c, BC.Compat.refl rfl⟩, hv'Wf,
        hborrowWf.2.2.2, hv'Wf.toBC⟩
    have hcmbEnd :
        (Value.mutBorrow ℓ α₀ α τ_p v).Endable D Δ Γ Alpha →
        (Value.cyclicMutBorrow ℓ none τ_p v'_c.toBC v'_c).Endable
          D Δ Γ Alpha := by
      intro hold
      simp only [Value.Endable] at hold ⊢
      rw [if_pos hαPending] at hold
      obtain ⟨σ, htoσ, hsubσ⟩ := hold
      rw [← htoσ.toBC_eq] at hsubσ
      simpa [BC.Value.Endable] using
        BC.Subtype.trans hpres.subtype hsubσ
    have hcmbFrozen :
        (Value.mutBorrow ℓ α₀ α τ_p v).Frozen (Γ.killSet Alpha) →
        (Value.cyclicMutBorrow ℓ none τ_p v'_c.toBC v'_c).Frozen
          (Γ.killSet Alpha) := by
      intro hfrozen
      simp only [Value.Frozen] at hfrozen
      rcases hαPending with hnone | hmem
      · subst α
        exact hfrozen.2.1.elim
      · cases α with
        | none => simp [BC.LftMem] at hmem
        | some α => exact (hfrozen.2.1.2 hmem).elim
    have hlocal :=
      hwrite_b.endWrite_preserves hD
        hinv.2.2.2.2.2.1.bindingsWf hinv.2.2.1
        hinv.2.2.2.2.2.2 hborrow
        hcmbWf (fun hold => hcmbEnd hold) hcmbFrozen hcmbSub
    /- Lifetime validity. -/
    have hcmbValid :
        (Value.cyclicMutBorrow ℓ none τ_p v'_c.toBC v'_c).AllValidLifetimes Γ :=
      ⟨trivial, hborrowValid.2.2.1,
        toBC_allLive hv'Valid hto_c, hv'Valid⟩
    have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ :=
      hwrite_b.allValid hinv.2.2.2.1 hborrow hcmbValid
    /- The pending count strictly decreases: the borrow's own `α₀` and the
       loan's `α₀` both go, and the cyclic loan's lifetime is not pending. -/
    have hinnerLt : v'_c.pendingCount Alpha < v.pendingCount Alpha := by
      refine Value.pendingCount_write_lt hreadInner hwriteInner ?_
      simp only [Value.pendingCount, hα₀, ↓reduceIte]
      have : ¬ BC.LftMem α'_l Alpha := hα'notmem
      simp only [this, ↓reduceIte]
      omega
    have hlt : Ω₁.pendingCount Alpha < Ω.pendingCount Alpha := by
      refine Env.pendingCount_write_lt hborrow hwrite_b ?_
      simp only [Value.pendingCount, hα₀, ↓reduceIte, BC.LftMem]
      omega
    /- The BC step is the same `End-MutableBorrow` the `-Kill` branch takes. -/
    have hcmlSameEnd : ∀ {target : BC.Value},
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC.EndLifetimes D Alpha target →
        (Value.cyclicMutLoan vis ℓ α'_l τ_f τs).toBC.EndLifetimes
          D Alpha target := by
      intro target hold
      cases vis with
      | false =>
          simpa only [Value.toBC] using hold
      | true =>
          rcases hsplit with ⟨hlive, rfl⟩ | ⟨hdead, rfl⟩
          · simpa only [Value.toBC] using hold
          · have hmem : BC.LftMem (some α_l) Alpha := by
              by_contra hnot
              exact (BC.IsEndableLftGroup.killSet_wellFormed
                hinv.2.1 hinv.1).not_live_of_dead hdead
                ⟨(hinv.2.2.2.1.read hloan).2.1, by
                  simpa [BC.LftMem] using hnot⟩
            have hold' :
                BC.Value.EndLifetimes D Alpha
                  (.mutLoan (some α_l) (latestFuture τ_f τs)) target := by
              simpa only [Value.toBC] using hold
            simpa only [Value.toBC] using
              BC.Value.EndLifetimes.mutLoan_none_left hmem hold'
    have htarget₁ :
        BC.Env.EndLifetimes D Alpha Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hborrow hwrite_b (by
          intro target hold
          have hold' :
              BC.Value.EndLifetimes D Alpha
                (.mutBorrow none τ_p v.toBC) target := by
            rcases hαPending with hnone | hmem
            · subst α
              simpa only [Value.toBC] using hold
            · exact BC.Value.EndLifetimes.mutBorrow_none_left hmem
                (by simpa only [Value.toBC] using hold)
          cases hold' with
          | mutBorrowDead hsource htarget hmem hp hc =>
              injection hsource with hαx hpx hcx
              subst hαx
              simp [BC.LftMem] at hmem
          | mutBorrowLive hsource htarget hnot hp hc =>
              injection hsource with hαx hpx hcx
              subst hαx
              subst hpx
              subst hcx
              simp only [Value.toBC]
              exact .mutBorrowLive rfl htarget hnot hp
                (BC.Value.EndLifetimes.write_left_llbca
                  hc hreadInner hwriteInner hcmlSameEnd)
          | var hsource _ => cases hsource
          | lit hsource _ => cases hsource
          | tuple hsource _ _ _ => cases hsource
          | shrBorrowDead hsource _ _ _ => cases hsource
          | shrBorrowLive hsource _ _ _ => cases hsource
          | mutLoanDead hsource _ _ _ => cases hsource
          | mutLoanLive hsource _ _ _ => cases hsource
          | shrLoanDead hsource _ _ _ => cases hsource
          | shrLoanLive hsource _ _ _ => cases hsource
          | box hsource _ _ => cases hsource
          | bot hsource _ => cases hsource
          | adt => simp_all
          | cons => simp_all)
    obtain ⟨hwf₁, hnosb₁⟩ :=
      Env.cyclicPairCreated_wellFormed hinv.2.2.2.2.2.1 hnosb
        hlocal.bindingsWf hborrow (hπ_l ▸ hloan)
        (by
          obtain ⟨σ, htoσ, hsubσ⟩ := hfuture hloan
          exact ⟨v'_c.toBC, hto_c,
            BC.Subtype.trans hpres.subtype
              (by rw [htoσ.toBC_eq]; exact hsubσ)⟩)
        hwriteInner hwrite_b
    exact ⟨Ω₁, ℓ, τ_p, v'_c.toBC, v'_c,
      ReorgEnd.single hstep, hwrite_b.read_written,
      hvalid₁, hlt, htarget₁,
      ⟨hinv.1, hinv.2.1, hlocal.endable, hvalid₁,
        ⟨Ω₁.toBC, rfl, htarget₁⟩, hwf₁, hlocal.anonDroppable⟩,
      hnosb₁⟩
  refine Or.inl ?_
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
