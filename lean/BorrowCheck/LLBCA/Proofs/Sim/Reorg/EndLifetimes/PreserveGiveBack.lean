module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.TransformGiveBackSharedEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.PreserveHard

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Resurrected from the deleted `TransformGiveBackAcyclic.lean`: a give-back
    creates no shared borrow, so it cannot create a *hard* one either. -/
private theorem Env.giveBack_noHardShrBorrow {Δ : TyVarCtx}
    {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime} {α_b β : Option Lifetime}
    {τ_p τ_c : BC.Value} {source target : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (hnosb : Ω.NoHardShrBorrow Alpha) :
    Ω₂.NoHardShrBorrow Alpha := by
  intro π ℓ P γ₀ σ₀ γ σ hread
  obtain ⟨π₀, δ, θ, hsource, _, _, _⟩ :=
    Env.giveBack_shrBorrowOrigin hborrow hwrite_b hwrite_l hlinks hread
  exact hnosb hsource

structure Env.GiveBackLocalPreserves
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) : Prop where
  bindingsWf :
    ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha)
  endable : Endable D Δ Γ Alpha Ω
  anonDroppable :
    Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω

private theorem Env.ReorgInvariant.preserve_giveBack_local {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
    {current restored : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p current))
    (hloan : EnvRead Ω π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hα₀ : α₀ ∈ Alpha)
    (hαPending : α = none ∨ BC.LftMem α Alpha)
    (htoCurrent : ToBC current τ_c)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    (htoRestored :
      ToBC restored (latestFuture τ_f τs))
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha))
    (hrestoredEndable :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ Γ Alpha →
      restored.Endable D Δ Γ Alpha)
    (hα_l : BC.LftLe (Γ.killSet Alpha) α'_l (some α_l))
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α'_l restored else restored) Ω₂) :
    (∀ p ∈ Ω₁.bindings,
      p.2.WellFormed D Δ (Γ.killSet Alpha)) ∧
    Env.GiveBackLocalPreserves D Δ Γ Alpha Ω₂ ∧
    EndWriteData D Δ Γ Alpha
      (.mutBorrow ℓ α₀ α τ_p current)
      (.deadMutBorrow none τ_p τ_c none) ∧
    EndWriteData D Δ Γ Alpha
      (.mutLoan vis ℓ α₀ α_l τ_f τs)
      (if vis then Value.fakeMutLoan α'_l restored else restored) := by
  have hborrowWf :=
    hinv.2.2.2.2.2.1.wellFormed_read hborrow
  obtain ⟨σ, htoσ, hcompatσ⟩ := hborrowWf.2.1
  have hcurrentCompat :
      BC.Compat D current.toBC τ_p := by
    rw [htoσ.toBC_eq]
    exact hcompatσ
  have hpromiseCompat :
      BC.Compat D τ_p τ_c := by
    rw [← htoCurrent.toBC_eq]
    exact hcurrentCompat.symm
  have hdeadCurrent :
      BC.LftDead (Γ.killSet Alpha) α := by
    rcases hαPending with hnone | hmem
    · subst α
      exact .empty
    · cases α with
      | none => simp [BC.LftMem] at hmem
      | some α => exact BC.LftCtx.dead_killSet hmem
  have hdeadWf :
      (Value.deadMutBorrow none τ_p τ_c none).WellFormed
        D Δ (Γ.killSet Alpha) :=
    ⟨hpromiseCompat, .empty, hborrowWf.2.2.2,
      htoCurrent.toBC_eq ▸ hborrowWf.2.2.1.toBC⟩
  have hdeadEnd :
      (Value.mutBorrow ℓ α₀ α τ_p current).Endable D Δ Γ Alpha →
      (Value.deadMutBorrow none τ_p τ_c none).Endable
        D Δ Γ Alpha := by
    /- A dead mutable borrow records the endability of its BC projection
       `mut_borrow ∅ τ_p τ_c`: the give-back is the borrow's own (its lifetime is
       pending), and the recursive half is the retained value's endability read
       through `Value.Endable.toBC`. -/
    intro hborrowEnd
    simp only [Value.Endable, BC.Value.Endable] at hborrowEnd ⊢
    obtain ⟨σ', hto', hsub'⟩ := hborrowEnd.1 hαPending
    refine ⟨fun _ => ?_, ?_⟩
    · rw [← htoCurrent.toBC_eq, hto'.toBC_eq]
      exact hsub'
    · exact htoCurrent.toBC_eq ▸ hborrowEnd.2.toBC hborrowWf.2.2.1
  have hborrowBack :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha)
        (Value.deadMutBorrow none τ_p τ_c none).toBC
        (Value.mutBorrow ℓ α₀ α τ_p current).toBC := by
    simp only [Value.toBC]
    rw [htoCurrent.toBC_eq]
    exact .mutBorrow rfl rfl (.deadLe hdeadCurrent)
      (.refl rfl) (.refl rfl)
  have hlocal₁ :=
    hwrite_b.endWrite_preserves hinv.2.2.2.2.2.1.declsWf
      hinv.2.2.2.2.2.1.bindingsWf
      hinv.2.2.1
      hinv.2.2.2.2.2.2
      hborrow hdeadWf
      hdeadEnd
      (by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen
        rcases hαPending with hnone | hmem
        · subst α
          exact hfrozen.2.1.elim
        · cases α with
          | none => simp [BC.LftMem] at hmem
          | some α => exact (hfrozen.2.1.2 hmem).elim)
      hborrowBack
  have hloan₁ : EnvRead Ω₁ π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
    (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
  have hfakeWf :
      (if vis then Value.fakeMutLoan α'_l restored else restored).WellFormed
        D Δ (Γ.killSet Alpha) := by
    cases vis with
    | true => exact hrestoredWf
    | false => exact hrestoredWf
  have hfakeEnd :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ Γ Alpha →
      (if vis then Value.fakeMutLoan α'_l restored else restored).Endable
        D Δ Γ Alpha := by
    intro hold
    cases vis with
    | true =>
        show (Value.fakeMutLoan α'_l restored).Endable D Δ Γ Alpha
        simpa only [Value.Endable] using hrestoredEndable hold
    | false =>
        exact hrestoredEndable hold
  have hloanBack :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha)
        (if vis then Value.fakeMutLoan α'_l restored else restored).toBC
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
    cases vis with
    | true =>
        show BC.Subtype D Δ.toBC (Γ.killSet Alpha)
          (Value.fakeMutLoan α'_l restored).toBC _
        simp only [Value.toBC]
        rw [htoRestored.toBC_eq]
        exact .mutLoan rfl rfl hα_l (.refl rfl)
    | false =>
        /- ToBc-MutLoan-Hidden: the loan has vanished from the BC view, and
           `ReorgEnd-MutableBorrow-Kill` writes back the bare restored value,
           whose BC image is exactly the loan's own latest future view. -/
        show BC.Subtype D Δ.toBC (Γ.killSet Alpha) restored.toBC _
        simp only [Value.toBC]
        rw [htoRestored.toBC_eq]
        exact .refl rfl
  have hloanFrozen :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Frozen (Γ.killSet Alpha) →
      (if vis then Value.fakeMutLoan α'_l restored else restored).Frozen
        (Γ.killSet Alpha) := by
    intro hfrozen
    simp only [Value.Frozen] at hfrozen
    exact (hfrozen.1.2 hα₀).elim
  have hborrowFrozen :
      (Value.mutBorrow ℓ α₀ α τ_p current).Frozen (Γ.killSet Alpha) →
      (Value.deadMutBorrow none τ_p τ_c none).Frozen (Γ.killSet Alpha) := by
    intro hfrozen
    simp only [Value.Frozen] at hfrozen
    rcases hαPending with hnone | hmem
    · subst α
      exact hfrozen.2.1.elim
    · cases α with
      | none => simp [BC.LftMem] at hmem
      | some α => exact (hfrozen.2.1.2 hmem).elim
  have hlocal₂ :=
    hwrite_l.endWrite_preserves hinv.2.2.2.2.2.1.declsWf
      hlocal₁.bindingsWf hlocal₁.endable
      hlocal₁.anonDroppable hloan₁
      hfakeWf hfakeEnd hloanFrozen
      hloanBack
  exact ⟨hlocal₁.bindingsWf,
    ⟨hlocal₂.bindingsWf, hlocal₂.endable,
      hlocal₂.anonDroppable⟩,
    ⟨hdeadWf, hdeadEnd, hborrowFrozen, hborrowBack⟩,
    ⟨hfakeWf, hfakeEnd, hloanFrozen, hloanBack⟩⟩

theorem Env.ReorgInvariant.preserve_giveBack {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow Alpha)
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
    {current restored : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p current))
    (hloan : EnvRead Ω π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hα₀ : α₀ ∈ Alpha)
    (hαPending : α = none ∨ BC.LftMem α Alpha)
    (htoCurrent : ToBC current τ_c)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    (hsequence : subtypedValSequence D Δ
      (Γ.killSet Alpha) Ω.loanSet current
      (τ_f :: τs) restored)
    (htoRestored :
      ToBC restored (latestFuture τ_f τs))
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha))
    (hrestoredEndable :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ Γ Alpha →
      restored.Endable D Δ Γ Alpha)
    (hlinks : SequenceLinks D Δ
      (Γ.killSet Alpha) Ω.loanSet current restored)
    (hα_l :
      BC.LftLe (Γ.killSet Alpha) α'_l (some α_l))
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α'_l restored else restored) Ω₂)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂)
    (hend₂ : BC.Env.EndLifetimes D Alpha Ω₂.toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω₂ ∧
      Ω₂.NoHardShrBorrow Alpha := by
  obtain ⟨hbindings₁, hlocal₂, hdata_b, hdata_l⟩ :=
    hinv.preserve_giveBack_local hborrow hloan hdisj hα₀ hαPending
      htoCurrent hwrite_b htoRestored hrestoredWf
      hrestoredEndable hα_l hwrite_l
  have hkillWf :=
    BC.IsEndableLftGroup.killSet_wellFormed
      hinv.2.1 hinv.1
  have hsourceWf :=
    hinv.2.2.2.2.2.1.wellFormed_read hborrow
  have hloanWf :=
    hinv.2.2.2.2.2.1.wellFormed_read hloan
  have hdeadWf :
      (Value.deadMutBorrow none τ_p τ_c none).WellFormed
        D Δ (Γ.killSet Alpha) := by
    obtain ⟨σ, htoσ, hcompatσ⟩ := hsourceWf.2.1
    have hcurrentCompat :
        BC.Compat D current.toBC τ_p := by
      rw [htoσ.toBC_eq]
      exact hcompatσ
    have hpromiseCompat : BC.Compat D τ_p τ_c := by
      rw [← htoCurrent.toBC_eq]
      exact hcurrentCompat.symm
    exact ⟨hpromiseCompat, .empty, hsourceWf.2.2.2,
      htoCurrent.toBC_eq ▸ hsourceWf.2.2.1.toBC⟩
  have hborrowShared :=
    Value.SharedTransform.returnMutBorrow hinv.2.2.2.2.2.1.declsWf hkillWf
      (BC.LftCtx.dead_killSet hα₀)
      htoCurrent hsourceWf hdeadWf
  have hloanShared :=
    Value.SharedTransform.returnMutLoan (β := α'_l) (vis_l := vis)
      hinv.2.2.2.2.2.1.declsWf hkillWf
      hloanWf hsourceWf.2.2.1 hrestoredWf
      hsequence htoRestored
  have htargetRootWf_b : ∀ {root out : Value},
      Ω.lookup π_b.pos = some root →
      Write root π_b.projs
        (.deadMutBorrow none τ_p τ_c none) out →
      out.WellFormed D Δ (Γ.killSet Alpha) := by
    intro root out hlook hwrite
    have hgenerated :
        EnvWrite Ω π_b
          (.deadMutBorrow none τ_p τ_c none)
          (Ω.update π_b.pos out) :=
      .base hlook hwrite rfl
    have henv : Ω.update π_b.pos out = Ω₁ :=
      EnvWrite.det hgenerated hwrite_b
    apply Env.wellFormed_read_of_bindings hbindings₁
    rw [← henv]
    exact EnvRead.base (π := ⟨π_b.pos, []⟩)
      (Env.lookup_update_self hlook)
      (.base rfl rfl)
  have htargetRootWf_l : ∀ {root out : Value},
      Ω₁.lookup π_l.pos = some root →
      Write root π_l.projs
        (if vis then Value.fakeMutLoan α'_l restored else restored) out →
      out.WellFormed D Δ (Γ.killSet Alpha) := by
    intro root out hlook hwrite
    have hgenerated :
        EnvWrite Ω₁ π_l
          (if vis then Value.fakeMutLoan α'_l restored else restored)
          (Ω₁.update π_l.pos out) :=
      .base hlook hwrite rfl
    have henv : Ω₁.update π_l.pos out = Ω₂ :=
      EnvWrite.det hgenerated hwrite_l
    apply Env.wellFormed_read_of_bindings hlocal₂.bindingsWf
    rw [← henv]
    exact EnvRead.base (π := ⟨π_l.pos, []⟩)
      (Env.lookup_update_self hlook)
      (.base rfl rfl)
  have hsharedTransform :=
    Env.SharedTransform.giveBack
      hinv.2.2.2.2.2.1 hbindings₁
      hborrow hloan hdisj hwrite_b hwrite_l
      hborrowShared hloanShared hlinks
      htargetRootWf_b htargetRootWf_l
  have hshrLive : ∀ {π π' : Path} {k : LoanId} {P : Projs}
      {γ₀ : Lifetime} {σ₀ : BC.Value}
      {γ γ' : Option Lifetime} {σ σ' : BC.Value},
      EnvRead Ω π (.shrBorrow k P γ₀ σ₀ γ σ) →
      EnvRead Ω₂ π' (.shrBorrow k P γ₀ σ₀ γ' σ') →
      BC.LftLive (Γ.killSet Alpha) γ₀ := by
    intro π π' k P γ₀ σ₀ γ γ' σ σ' hread hread'
    have hvalid := hinv.2.2.2.1.read hread
    exact ⟨hvalid.1, hnosb hread⟩
  have hsourceSharedUnique : current.SharedLoanUnique := by
    intro Q Q' k γ γ' inner inner' hread hread'
    have hpath :=
      hinv.2.2.2.2.2.1.slUnique
        (hborrow.append (.derefMutBorrow rfl rfl hread))
        (hborrow.append (.derefMutBorrow rfl rfl hread'))
    have hp := congrArg Path.projs hpath
    have hp' := List.append_cancel_left (as := π_b.projs) hp
    exact List.cons.inj hp' |>.2
  have htargetSharedUnique : restored.SharedLoanUnique :=
    hsequence.sharedLoanUnique hsourceSharedUnique
  have hwf₂ : Env.WellFormed D Δ (Γ.killSet Alpha) Ω₂ := {
    declsWf := hinv.2.2.2.2.2.1.declsWf
    tyVarsConcrete := hinv.2.2.2.2.2.1.tyVarsConcrete
    tyVarsFrozen := hinv.2.2.2.2.2.1.tyVarsFrozen
    tyVarsCopy := hinv.2.2.2.2.2.1.tyVarsCopy
    tyVarsMove := hinv.2.2.2.2.2.1.tyVarsMove
    tyVarsForget := hinv.2.2.2.2.2.1.tyVarsForget
    bindingsWf := hlocal₂.bindingsWf
    mlToMb := Env.giveBack_mlToMb
      hinv.2.2.2.2.2.1
      hborrow hloan hdisj hwrite_b hwrite_l hlinks
    mbToMl := Env.giveBack_mbToMl
      hinv.2.2.2.2.2.1
      hborrow hloan hdisj hwrite_b hwrite_l hlinks
    cmlToCmb := Env.giveBack_cmlToCmb
      hinv.2.2.2.2.2.1.declsWf hinv.2.2.2.2.2.1
      hbindings₁ hlocal₂.bindingsWf
      hborrow hloan hdisj hwrite_b hdata_b hwrite_l hdata_l hlinks
    cmbToCml := Env.giveBack_cmbToCml
      hinv.2.2.2.2.2.1.declsWf hinv.2.2.2.2.2.1
      hbindings₁ hlocal₂.bindingsWf
      hborrow hloan hdisj hwrite_b hdata_b hwrite_l hdata_l hlinks
    loanUnique := Env.giveBack_loanUnique
      hinv.2.2.2.2.2.1 Finset.Subset.rfl hborrow hdisj
      hwrite_b hwrite_l hlinks htargetSharedUnique
    borrowUnique := Env.giveBack_borrowUnique
      hinv.2.2.2.2.2.1 hborrow hdisj
      hwrite_b hwrite_l hlinks
    sbToSl := hsharedTransform.sbToSl hkillWf
      hinv.2.2.2.2.2.1 hshrLive
  }
  have hnosb₂ : Ω₂.NoHardShrBorrow Alpha :=
    Env.giveBack_noHardShrBorrow (Alpha := Alpha)
      hborrow hwrite_b hwrite_l hlinks hnosb
  exact ⟨⟨hinv.1, hinv.2.1, hlocal₂.endable,
    hvalid₂, ⟨Ω₂.toBC, rfl, hend₂⟩,
    hwf₂, hlocal₂.anonDroppable⟩,
    hnosb₂⟩

end BorrowCheck.LLBCA

end
