module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Typing.WeakViewWellFormed
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBackSharedEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveHard
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.ReturnReservedPairs
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ReservedEndpointTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenInvWrite

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Resurrected from the deleted `TransformGiveBackAcyclic.lean`: a give-back
    creates no shared borrow, so it cannot create a *hard* one either. -/
private theorem Env.giveBack_noHardShrBorrow {Δ : TyVarCtx}
    {Γ' : BC.LftCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime} {α_b β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {source target : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p_0 τ_p source))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₁) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (hnosb : Ω.NoHardShrBorrow Γ') :
    Ω₂.NoHardShrBorrow Γ' := by
  intro π ℓ γ₀ σ₀ γ σ hread
  obtain ⟨π₀, δ, θ, hsource, _, _, _⟩ :=
    Env.giveBack_shrBorrowOrigin hborrow hwrite_b hwrite_l hlinks hread
  exact hnosb hsource

structure Env.GiveBackLocalPreserves
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) : Prop where
  bindingsWf :
    ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true
  endable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Ω
  anonDroppable :
    Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω

/-- Inversion of `Forgettable-MutableLoan` at a concrete mutable loan. -/
private theorem Forgettable.mutLoan_inv {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : Forgettable D Δ Γ μ Α Y inside (.mutLoan vis ℓ α₀ α τ_f τs)) :
    chainForget D Δ Γ μ Α Y inside
      (.mutLoan (some α) (latestFuture τ_f τs)) := by
  cases h with
  | mutLoan htarget hbc =>
      injection htarget with _ _ _ hα hτf hτs
      subst hα
      subst hτf
      subst hτs
      exact hbc
  | var hv | lit hv | deadMutBorrow hv | cyclicMutLoan hv | cyclicMutBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
  | resBorrow hv | activatedResBorrow hv | cyclicResBorrow hv | resLoan hv
  | activatedResLoan hv | cyclicResLoan hv | box hv | bot hv | fnPtr hv | tuple hv
  | mutBorrow hv | adt hv | ifThenElse hv | ghost hv => cases hv

/-- Inversion of BC's `ExtForgettable-MutableLoan`. -/
private theorem BC.ExtForgettable.mutLoan_inv {Δ : BC.TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool}
    {β : Option Lifetime} {τ : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.mutLoan β τ)) :
    BC.ExtForgettable D Δ Γ.seal μ Α inside τ ∧ (inside = true ∨ BC.LftDead Γ.ctx β) := by
  cases h with
  | mutLoan htarget _ hinner hallow =>
      injection htarget with hβ hτ
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ
      subst hτ
      exact ⟨hinner, hallow⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | shrLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

/-- A lifetime that is frozen or hidden in the ambient context survives the
    ending of `Alpha`. -/
theorem Env.ReorgInvariant.frozenOrHidden_not_dead {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {α : Lifetime}
    (hdead : BC.LftDead (Γ.killSet Alpha) (some α))
    (hlive : BC.LftLive Γ.frozenOrHidden α) : False := by
  rcases Finset.mem_union.mp hlive with hfrozen | hhidden
  · exact hdead.not_live (hinv.group.frozen_live hfrozen)
  · exact hdead.not_live
      (Finset.mem_inter.mp (LftCtx.hidden_subset_killSet hhid hhidden)).2

private theorem Env.ReorgInvariant.preserve_giveBack_local_dead {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {current restored : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p current))
    (hloan : EnvRead Ω π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hα₀ : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hαPending : BC.LftDead (Γ.killSet Alpha) α)
    (htoCurrent : current.toBC = τ_c)
    (htoCore : (current.sharedCore D) = τ_c_0)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂) Ω₁)
    (htoRestored :
      restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true)
    (hrestoredEndable :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hα_l : BC.LftLe (Γ.killSet Alpha) α'_l (some α_l))
    (hα'_l : α'_l = some α_l ∨ α'_l = none)
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α'_l restored else restored) Ω₂)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂)
    (hret : current.hiddenOf ≤ (ηr₂ : Multiset Lifetime))
    (hretSub : (ηr₂ : Multiset Lifetime).toFinset ⊆ current.hiddenOf.toFinset)
    (hrestoredM : restored.hiddenAdtM = current.hiddenAdtM)
    (hrestoredRet : restored.retained.toFinset ⊆ current.hiddenOf.toFinset)
    (hdeadForget : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p current) →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside
        (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂)) :
    (∀ p ∈ Ω₁.bindings,
      p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true) ∧
    Env.GiveBackLocalPreserves D Δ Γ Alpha Ω₂ ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂).toBC
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).toBC ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (if vis then Value.fakeMutLoan α'_l restored else restored).toBC
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
  have hborrowWf :=
    Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
  have hcurrentCompat :
      BC.Compat D current.toBC τ_p := hborrowWf.2.1
  have hpromiseCompat :
      BC.Compat D τ_p τ_c := by
    rw [← htoCurrent]
    exact hcurrentCompat.symm
  have hD := hinv.wellFormed.declsWf
  have hcoreShared : Pin D Δ (.ext (Γ.killSet Alpha)) ∅ .sharedStrict τ_c_0 τ_c := by
    rw [← htoCore, ← htoCurrent]
    exact Value.sharedCore_toBC hinv.wellFormed.declsWf hborrowWf.2.2.2.1
  have hwfc : BC.Value.WellFormed D Δ.toBC τ_c :=
    htoCurrent ▸ (hborrowWf.2.2.2.1.weak hinv.wellFormed.declsWf).toBCWF
  have hdeadWf : ∀ {Α : BC.LftSet},
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂).WellFormed
        D Δ (Γ.killSet Alpha) Α true :=
    ⟨hpromiseCompat, .empty, hborrowWf.2.2.2.2, hwfc, hborrowWf.2.2.1, hcoreShared,
      htoCore ▸ (hborrowWf.2.2.2.1.weak hinv.wellFormed.declsWf).sharedCore_wf
        hinv.wellFormed.declsWf⟩
  have hdeadEnd :
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).Endable D Δ (Γ.killSet Alpha) →
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂).Endable
        D Δ (Γ.killSet Alpha) := by
    /- A dead mutable borrow records the endability of its BC projection
       `mut_borrow ∅ τ_p τ_c`: the give-back is the borrow's own (its lifetime is
       pending), and the recursive half is the retained value's endability read
       through `Value.Endable.toBC`. -/
    intro hborrowEnd
    simp only [Value.Endable] at hborrowEnd ⊢
    refine .mutBorrow (α := none) rfl (fun _ => ?_) ?_
    · rw [← htoCurrent]
      exact hborrowEnd.1 hαPending
    · exact htoCurrent ▸ hborrowEnd.2.toBC hborrowWf.2.2.2.1
  have hborrowBack :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂).toBC
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).toBC := by
    simp only [Value.toBC]
    rw [htoCurrent]
    exact .mutBorrow rfl rfl (.deadLe hαPending) (.refl rfl) (.refl rfl)
  have hborrowOrigin :
      BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂).toBC
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).toBC := by
    simp only [Value.toBC]
    rw [htoCurrent]
    exact BCOriginStep.mutBorrow_ge (.deadLe hαPending) (BCOriginStep.refl rfl)
  have hbval := hinv.allValid.read hborrow
  have hcurVal : current.AllValidLifetimes Γ := hbval.2.2.2.2
  have hdeadVal : (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂).AllValidLifetimes Γ :=
    ⟨trivial, hbval.2.2.1, hbval.2.2.2.1, htoCore ▸ Value.sharedCore_allLive hcurVal,
      htoCurrent ▸ toBC_allLive (hborrowWf.2.2.2.1.weak hinv.wellFormed.declsWf) hcurVal rfl⟩
  have hdeadGrows : Value.HiddenGrows (.mutBorrow ℓ α₀ α τ_p_0 τ_p current)
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂) :=
    .of_retained (by simp only [Value.hiddenAdt])
      (by simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hret)
  have hleaf_b : Value.EndWriteLeaf D Δ (Γ.killSet Alpha)
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p current) (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂) := by
    obtain ⟨_, hbWf⟩ := hinv.wellFormed.wellFormed_read hborrow
    exact Value.EndWriteLeaf.mutBorrow_deadMutBorrow hD (hbWf.weak hD) hdeadGrows.le
      (hinv.read_hiddenOf_live hhid hborrow) hborrowOrigin
      (Value.newBC_of_subset (by
        intro x hx
        simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union, htoCurrent] at hx ⊢
        rcases hx with (hx | hx) | hx
        · simp at hx
        · exact Or.inl (Or.inr hx)
        · exact Or.inr hx))
  have hlocal₁ :=
    hwrite_b.endWrite_preserves hinv.wellFormed.declsWf
      hinv.wellFormed.bindingsWf
      hinv.endable
      hinv.anonDroppable
      hborrow hdeadWf
      hdeadForget
      hdeadEnd
      (fun h => absurd h.1 hα₀.not_live)
      (fun h _ => absurd h hα₀.not_live)
      (by
        intro hfrozen
        simp only [Value.FrozenValue, Value.Frozen] at hfrozen
        exact (hα₀.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hfrozen.1)).elim)
      hborrowBack hborrowOrigin hinv.allValid hdeadVal
      (.of_retained (by simp only [Value.hiddenAdt])
        (by simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hret))
      (Value.fresh_of_hiddenAdt_eq_empty (by simp only [Value.hiddenAdt]))
      (Value.newBC_of_subset (by
        intro x hx
        simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union, htoCurrent] at hx ⊢
        rcases hx with (hx | hx) | hx
        · simp at hx
        · exact Or.inl (Or.inr hx)
        · exact Or.inr hx))
      (hinv.hiddenOf_live hhid) hleaf_b
      (EnvRead.growAlong_of_distinct hborrow hwrite_b hinv.hiddenInv.hiddenDistinct
        (by simp only [Value.hiddenAdtM]; exact Multiset.zero_le _) hdeadGrows.le)
  have hloan₁ : EnvRead Ω₁ π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
    (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
  /- The borrow write is at a path disjoint from the loan's, so it does not
     move the loan position's descent index: the index `restore_mutBorrow_at`
     computed in `Ω` is the one the loan write asks about in `Ω₁`. -/
  have halpha : Ω₁.alphaAt (Γ.killSet Alpha) π_l = Ω.alphaAt (Γ.killSet Alpha) π_l :=
    Env.alphaAt_write_disjoint hwrite_b hdisj.symm
  have hfakeWf :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).WellFormed
        D Δ (Γ.killSet Alpha) (Ω₁.alphaAt (Γ.killSet Alpha) π_l) true →
      (if vis then Value.fakeMutLoan α'_l restored else restored).WellFormed
        D Δ (Γ.killSet Alpha) (Ω₁.alphaAt (Γ.killSet Alpha) π_l) true := by
    intro _
    rw [halpha]
    cases vis with
    | true => exact hrestoredWf
    | false => exact hrestoredWf
  have hfakeEnd :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ (Γ.killSet Alpha) →
      (if vis then Value.fakeMutLoan α'_l restored else restored).Endable
        D Δ (Γ.killSet Alpha) := by
    intro hold
    cases vis with
    | true =>
        show (Value.fakeMutLoan α'_l restored).Endable D Δ (Γ.killSet Alpha)
        simpa only [Value.Endable] using hrestoredEndable hold
    | false =>
        exact hrestoredEndable hold
  have hloanBack :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (if vis then Value.fakeMutLoan α'_l restored else restored).toBC
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
    cases vis with
    | true =>
        show BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
          (Value.fakeMutLoan α'_l restored).toBC _
        simp only [Value.toBC]
        rw [htoRestored]
        exact .mutLoan rfl rfl hα_l (.refl rfl)
    | false =>
        /- `toBC`'s hidden-ML case: the loan has vanished from the BC view, and
           `ReorgEnd-MutableBorrow-Kill` writes back the bare restored value,
           whose BC image is exactly the loan's own latest future view. -/
        show BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ restored.toBC _
        simp only [Value.toBC]
        rw [htoRestored]
        exact .refl rfl
  have hloanOrigin :
      BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅
        (if vis then Value.fakeMutLoan α'_l restored else restored).toBC
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
    cases vis with
    | true =>
        show BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅ (Value.fakeMutLoan α'_l restored).toBC _
        simp only [Value.toBC]
        rw [htoRestored]
        exact BCOriginStep.mutLoan_le hα_l
    | false =>
        show BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅ restored.toBC _
        simp only [Value.toBC]
        rw [htoRestored]
        exact BCOriginStep.refl rfl
  have hloanFrozen :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).FrozenValue (Γ.killSet Alpha) →
      (if vis then Value.fakeMutLoan α'_l restored else restored).FrozenValue
        (Γ.killSet Alpha) := by
    intro hfrozen
    simp only [Value.FrozenValue, Value.Frozen] at hfrozen
    exact (hα₀.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hfrozen.1)).elim
  have hborrowFrozen :
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).FrozenValue (Γ.killSet Alpha) →
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂).FrozenValue (Γ.killSet Alpha) := by
    intro hfrozen
    simp only [Value.FrozenValue, Value.Frozen] at hfrozen
    exact (hα₀.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hfrozen.1)).elim
  /- **The give-back's forgettability obligation.** The restored value is only
     well formed at the loan position's descent index, so a transport at an
     unrelated index `Α'` needs `ForgetSide`. All three of its disjuncts are
     usable here: a retargeting into `Α'` feeds the transport; the
     source loan is *not* frozen, since its initial lifetime is target-dead;
     and the remaining disjunct is
     literally `Value.WellFormed.change_alpha`'s premise at
     `allowDead = true`. -/
  have hnewVal := hvalid₂.read hwrite_l.read_written
  have hrestoredVal : restored.AllValidLifetimes Γ := by
    cases vis with
    | true => exact hnewVal.2
    | false => exact hnewVal
  have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ :=
    EnvWrite.allValid hinv.allValid hborrow hdeadVal hwrite_b
  have hrestoredHid : restored.HiddenDistinct ∧
      ∀ x ∈ restored.hiddenAdt, x ∉ Ω₁.hiddenAdt := by
    have hcur : current.HiddenDistinct :=
      (hinv.hiddenInv.hiddenDistinct.read hborrow).read (.derefMutBorrow rfl rfl (.base rfl rfl))
    refine ⟨by
      show restored.hiddenAdtM.Nodup
      rw [hrestoredM]
      exact hcur, fun x hx => ?_⟩
    have hxc : x ∈ current.hiddenAdt := by
      rw [← Value.mem_hiddenAdtM, ← hrestoredM, Value.mem_hiddenAdtM]
      exact hx
    exact hwrite_b.notMem_hiddenAdt_of_replaced hinv.hiddenInv.hiddenDistinct hborrow
      (by simpa only [Value.hiddenAdt] using hxc) (by simp only [Value.hiddenAdt]; simp)
  have hrestoredHidden : ∀ a ∈ restored.hiddenOf, a ∈ (Γ.killSet Alpha).hidden :=
    Value.hiddenOf_mem_of_hiddenAdtM_eq hrestoredM
      (fun _ ha => Multiset.mem_toFinset.mp (hrestoredRet (Multiset.mem_toFinset.mpr ha)))
      (Read.hiddenOf_mem (fun _ ha => hinv.read_hiddenOf_live hhid hborrow
        (Multiset.mem_toFinset.mpr ha)) (.derefMutBorrow rfl rfl (.base rfl rfl)))
  have hloanForget : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool},
      ForgetSide Γ Alpha Y'.toFinset (Ω₁.alphaAt (Γ.killSet Alpha) π_l) Α'
        (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      LftMultiset.ShiftLe Y Y' (Value.mutLoan vis ℓ α₀ α_l τ_f τs).hiddenOf
        (if vis then Value.fakeMutLoan α'_l restored else restored).hiddenOf →
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).hiddenOf ≤ Y →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside
        (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y' inside
        (if vis then Value.fakeMutLoan α'_l restored else restored) := by
    intro μ Α' Y Y' inside hside hsh _ hf
    have _hcf := Forgettable.mutLoan_inv hf
    /- TODO(exadt-w3): invert `chain_forget` of `mutLoan α_l latest(τ_f, τ⃗)` (`_hcf`) at a
       mutable-loan head: the chain from the loan image keeps a mutable loan of lifetime `α_l`
       (`chainForget.mutLoan_dead` gives the deadness), and the BC forgettability of the
       future type `latest(τ_f, τ⃗)` itself (not of the chain's target) is needed here.
       Deferred until w4's `HasTypeY.forgetA` / `ChainTransportW` (TransportHasTypeForget.lean) is
       complete: the restored value's forgettability is to come from a `chain_forget` of its image
       through them. -/
    obtain ⟨hbcInner, hallow⟩ :
        BC.ExtForgettable D Δ.toBC (BC.ExtLftCtx.ext (Γ.killSet Alpha)).seal μ Α' inside
            (latestFuture τ_f τs) ∧
          (inside = true ∨ BC.LftDead (BC.ExtLftCtx.ext (Γ.killSet Alpha)).ctx (some α_l)) :=
      sorry
    have hY : restored.hiddenOf ≤ Y' := by
      have hcov := hsh.cover (by
        simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Finset.empty_val, add_zero]
        exact Multiset.zero_le _)
      cases vis with
      | true => simpa only [↓reduceIte, Value.hiddenOf, Value.hiddenAdt, Value.retained] using hcov
      | false => simpa only [Bool.false_eq_true, ↓reduceIte] using hcov
    have hrestoredForget :
        Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y' inside restored := by
      rcases hside with hins | hfrozen | hretarget
      · rw [halpha] at hins
        exact transportForgettableBackward_budget_w hinv.wellFormed.declsWf hrestoredWf hins hY
          hrestoredHid.1 hrestoredHidden htoRestored hbcInner
      · simp only [Value.FrozenValue, Value.Frozen] at hfrozen
        exact (hα₀.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hfrozen.1)).elim
      · rw [halpha] at hretarget
        exact transportForgettableBackward_budget hinv.wellFormed.declsWf
          (hrestoredWf.change_alpha_core (.of_kept hretarget)) hY hrestoredHid.1
          hrestoredHidden htoRestored hbcInner
    have hallow' : inside = true ∨ BC.LftDead (Γ.killSet Alpha) α'_l :=
      hallow.imp id (fun h => h.leDead hα_l)
    cases vis with
    | true => exact .fakeMutLoan rfl hallow' hrestoredForget
    | false => exact hrestoredForget
  have hΩ₁D : Ω₁.HiddenListsDistinct :=
    hwrite_b.hiddenListsDistinct hborrow hinv.hiddenInv.hiddenDistinct
      (by simp only [Value.hiddenAdtM]; exact Multiset.zero_le _)
  have hΩ₂D : Ω₂.HiddenListsDistinct :=
    EnvWrite.hiddenListsDistinct₂ hwrite_b hborrow hwrite_l hloan₁ hinv.hiddenInv.hiddenDistinct
      (by
        cases vis with
        | true => simp only [↓reduceIte, Value.hiddenAdtM, hrestoredM, zero_add, add_zero, le_refl]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenAdtM, hrestoredM, zero_add,
              add_zero, le_refl])
  have hleaf_l : Value.EndWriteLeaf D Δ (Γ.killSet Alpha) (.mutLoan vis ℓ α₀ α_l τ_f τs)
      (if vis then Value.fakeMutLoan α'_l restored else restored) := by
    /- TODO(exadt-w3): the leaf obligations of ReorgEnd-MutableBorrow-Kill's give-back, in a
       context `Γ'` with `LeafCtx`: a positional typing of the loan `ML(ℓ, α₀, α_l, τ_f, τ⃗)`
       (HasType-Exact / -Tail / -Bot: it has no structural typing) gives one of the restored
       value (`FML(α'_l, v)` if visible, `v` otherwise) at the funding raised by `hidden(v)`,
       whose image `latest(τ_f, τ⃗)` is the loan's future (HasType-Exact owning `own(v)` and
       HasType-Tail along the BC-origin step `hloanOrigin`, the rest of `hidden(v)` funded by the
       raise); and the loan's forgettability (`chain_forget` at the loan head) gives the restored
       value's, as `hloanForget` does in `ext(kill(Γ, Α))` (same open inversion of
       `chain_forget` at a mutable-loan head).
       Deferred until w4's `HasTypeY.forgetA` / `ChainTransportW` (TransportHasTypeForget.lean) is
       complete: the restored value's forgettability is to come from a `chain_forget` of its image
       through them. -/
    sorry
  have hlocal₂ :=
    hwrite_l.endWrite_preserves_transport_side
      hinv.wellFormed.declsWf
      hlocal₁.bindingsWf hlocal₁.endable
      hlocal₁.anonDroppable hloan₁
      (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        exact hfakeWf) (fun hs hsh hc _ hf => hloanForget hs hsh hc hf) hfakeEnd
      (fun h => absurd h.1 hα₀.not_live) (fun h _ => absurd h.1 hα₀.not_live) hloanFrozen
      hloanBack hloanOrigin hvalid₁ hnewVal
      (.of_noHidden (by simp only [Value.hiddenAdt]) (by simp only [Value.retained]))
      (fun x hx hΩ => by
        cases vis with
        | true =>
            exact absurd hΩ (hrestoredHid.2 x
              (by simpa only [↓reduceIte, Value.hiddenAdt] using hx))
        | false =>
            exact absurd hΩ (hrestoredHid.2 x (by simpa only [Bool.false_eq_true, ↓reduceIte] using hx)))
      (Value.newBC_of_subset (by
        intro x hx
        cases vis with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, htoRestored] at hx ⊢
            exact hx
        | true =>
            simp only [↓reduceIte, Value.toBC, htoRestored, BC.Value.lifetimes,
              Finset.mem_union] at hx ⊢
            rcases hx with hx | hx
            · refine Or.inl ?_
              rcases hα'_l with h | h
              · rw [h] at hx
                simpa using hx
              · rw [h] at hx
                simp at hx
            · exact Or.inr hx))
      (hwrite_b.hiddenOf_subset_of_le hborrow (hinv.hiddenOf_live hhid) (by
        simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Finset.empty_val,
          zero_add] using hretSub)) hleaf_l
      (EnvRead.growAlong_of_envDistinct hloan₁ hwrite_l hΩ₁D hΩ₂D
        (by simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Finset.empty_val, add_zero]
            exact Multiset.zero_le _))
  exact ⟨hlocal₁.bindingsWf,
    ⟨hlocal₂.bindingsWf, hlocal₂.endable,
      hlocal₂.anonDroppable⟩,
    hborrowBack, hloanBack⟩

/-- Seed-specialized local preservation, retaining the original finite
    pending-field condition independently of target-context scheduling. -/
private theorem Env.ReorgInvariant.preserve_giveBack_local {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {current restored : Value}
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p current))
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hα₀ : α₀ ∈ Alpha)
    (hαPending : α = none ∨ ∃ β ∈ Alpha, α = some β)
    (htoCurrent : current.toBC = τ_c)
    (htoCore : (current.sharedCore D) = τ_c_0)
    (hwrite_b : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₄) Ω₁)
    (htoRestored : restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true)
    (hrestoredEndable :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hα_l : BC.LftLe (Γ.killSet Alpha) α'_l (some α_l))
    (hα'_l : α'_l = some α_l ∨ α'_l = none)
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α'_l restored else restored) Ω₂)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂)
    (hret : current.hiddenOf ≤ (ηr₄ : Multiset Lifetime))
    (hretSub : (ηr₄ : Multiset Lifetime).toFinset ⊆ current.hiddenOf.toFinset)
    (hrestoredM : restored.hiddenAdtM = current.hiddenAdtM)
    (hrestoredRet : restored.retained.toFinset ⊆ current.hiddenOf.toFinset) :
    (∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true) ∧
    Env.GiveBackLocalPreserves D Δ Γ Alpha Ω₂ ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₄).toBC
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).toBC ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (if vis then Value.fakeMutLoan α'_l restored else restored).toBC
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
  have hdead : BC.LftDead (Γ.killSet Alpha) α := by
    rcases hαPending with rfl | ⟨β, hβ, rfl⟩
    · exact .empty
    · exact BC.LftCtx.dead_killSet hβ
  exact hinv.preserve_giveBack_local_dead hhid hborrow hloan hdisj
    (BC.LftCtx.dead_killSet hα₀) hdead htoCurrent htoCore hwrite_b htoRestored
    hrestoredWf hrestoredEndable hα_l hα'_l hwrite_l hvalid₂ hret hretSub hrestoredM hrestoredRet
    (fun _ => .deadMutBorrow rfl (fun _ h => by cases h))

theorem Env.ReorgInvariant.preserve_giveBack_dead {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {current restored : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p current))
    (hloan : EnvRead Ω π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hα₀ : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hαPending : BC.LftDead (Γ.killSet Alpha) α)
    (htoCurrent : current.toBC = τ_c)
    (htoCore : (current.sharedCore D) = τ_c_0)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₆) Ω₁)
    (hsequence : subtypedValSequence D Δ
      (.ext (Γ.killSet Alpha)) (Ω.alphaAt (Γ.killSet Alpha) π_l) Ω.loanSet current
      (τ_f :: τs) restored)
    (htoRestored :
      restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true)
    (hrestoredEndable :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hlinks : SequenceLinks D Δ
      (Γ.killSet Alpha) Ω.loanSet current restored)
    (hα_l :
      BC.LftLe (Γ.killSet Alpha) α'_l (some α_l))
    (hα'_l : α'_l = some α_l ∨ α'_l = none)
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α'_l restored else restored) Ω₂)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂)
    (hend₂ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₂.toBC Ω'_r)
    (hret : current.hiddenOf ≤ (ηr₆ : Multiset Lifetime))
    (hretSub : (ηr₆ : Multiset Lifetime).toFinset ⊆ current.hiddenOf.toFinset)
    (hrestoredRet : restored.retained.toFinset ⊆ current.hiddenOf.toFinset) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω₂ ∧
      Ω₂.NoHardShrBorrow (Γ.killSet Alpha) := by
  have hD : D.WellFormed := hinv.wellFormed.declsWf
  obtain ⟨hbindings₁, hlocal₂, hdata_b, hdata_l⟩ :=
    hinv.preserve_giveBack_local_dead hhid hborrow hloan hdisj hα₀ hαPending
      htoCurrent htoCore hwrite_b htoRestored hrestoredWf
      hrestoredEndable hα_l hα'_l hwrite_l hvalid₂ hret hretSub hsequence.hiddenAdtM_eq
      hrestoredRet
      (fun _ => .deadMutBorrow rfl (fun _ h => by cases h))
  /- Neither write can touch an outer frame: both initial anchors are
     target-dead, whereas endability keeps every source-frozen name live.
     See `doc/Proofs/llbca.typ`, § Environments. -/
  have hfrozen₁ : Env.OuterFramesFrozen Γ Ω₁ :=
    hinv.outerFrozen.envWrite hborrow hwrite_b
      (fun hold => (hinv.frozenOrHidden_not_dead hhid hα₀ hold.1).elim)
  have hloanRead₁ : EnvRead Ω₁ π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
    (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
  have hfrozen₂ : Env.OuterFramesFrozen Γ Ω₂ :=
    hfrozen₁.envWrite hloanRead₁ hwrite_l
      (fun hold => (hinv.frozenOrHidden_not_dead hhid hα₀ hold.1).elim)
  have hsourceWf :=
    Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow
  have hloanWf :=
    Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan
  have hdeadWf : ∀ {Α : BC.LftSet},
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₆).WellFormed
        D Δ (Γ.killSet Alpha) Α true := by
    intro Α
    have hcurrentCompat :
        BC.Compat D current.toBC τ_p := hsourceWf.2.1
    have hpromiseCompat : BC.Compat D τ_p τ_c := by
      rw [← htoCurrent]
      exact hcurrentCompat.symm
    have hcoreShared : Pin D Δ (.ext (Γ.killSet Alpha)) ∅ .sharedStrict τ_c_0 τ_c := by
      rw [← htoCore, ← htoCurrent]
      exact Value.sharedCore_toBC hinv.wellFormed.declsWf hsourceWf.2.2.2.1
    have hwfc : BC.Value.WellFormed D Δ.toBC τ_c :=
      htoCurrent ▸ (hsourceWf.2.2.2.1.weak hinv.wellFormed.declsWf).toBCWF
    exact ⟨hpromiseCompat, .empty, hsourceWf.2.2.2.2, hwfc, hsourceWf.2.2.1, hcoreShared,
      htoCore ▸ (hsourceWf.2.2.2.1.weak hinv.wellFormed.declsWf).sharedCore_wf
        hinv.wellFormed.declsWf⟩
  have hborrowShared :=
    Value.SharedTransform.returnMutBorrow hinv.wellFormed.declsWf
      hα₀
      htoCurrent htoCore hsourceWf hdeadWf
  have hloanShared :=
    Value.SharedTransform.returnMutLoan (β := α'_l) (vis_l := vis)
      hinv.wellFormed.declsWf
      hloanWf
      (hsourceWf.2.2.2.1.change_alpha_core
        fun _ hβ => Or.inl (BC.LftSet.dead_of_mem_filterLe hα₀ hβ)) hrestoredWf
      hsequence htoRestored
  have htargetRootWf_b : ∀ {root out : Value},
      Ω.lookup π_b.pos = some root →
      Write root π_b.projs
        (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₆) out →
      ∃ Α : BC.LftSet, out.WellFormed D Δ (Γ.killSet Alpha) Α true := by
    intro root out hlook hwrite
    have hgenerated :
        EnvWrite Ω π_b
          (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₆)
          (Ω.update π_b.pos out) :=
      .base hlook hwrite rfl
    have henv : Ω.update π_b.pos out = Ω₁ :=
      EnvWrite.det hgenerated hwrite_b
    have hreadOut : EnvRead Ω₁ ⟨π_b.pos, []⟩ out := by
      rw [← henv]
      exact EnvRead.base (π := ⟨π_b.pos, []⟩)
        (Env.lookup_update_self hlook)
        (.base rfl rfl)
    exact ⟨_, Env.wellFormed_read_at hbindings₁ hreadOut⟩
  have htargetRootWf_l : ∀ {root out : Value},
      Ω₁.lookup π_l.pos = some root →
      Write root π_l.projs
        (if vis then Value.fakeMutLoan α'_l restored else restored) out →
      ∃ Α : BC.LftSet, out.WellFormed D Δ (Γ.killSet Alpha) Α true := by
    intro root out hlook hwrite
    have hgenerated :
        EnvWrite Ω₁ π_l
          (if vis then Value.fakeMutLoan α'_l restored else restored)
          (Ω₁.update π_l.pos out) :=
      .base hlook hwrite rfl
    have henv : Ω₁.update π_l.pos out = Ω₂ :=
      EnvWrite.det hgenerated hwrite_l
    have hreadOut : EnvRead Ω₂ ⟨π_l.pos, []⟩ out := by
      rw [← henv]
      exact EnvRead.base (π := ⟨π_l.pos, []⟩)
        (Env.lookup_update_self hlook)
        (.base rfl rfl)
    exact ⟨_, Env.wellFormed_read_at hlocal₂.bindingsWf hreadOut⟩
  have hsharedTransform :=
    Env.SharedTransform.giveBack
      hinv.wellFormed hbindings₁
      hborrow hloan hdisj hwrite_b hwrite_l
      hborrowShared hloanShared hlinks
      htargetRootWf_b htargetRootWf_l
  have hshrLive : ∀ {π π' : Path} {k : LoanId}
      {γ₀ : Lifetime} {σ₀ : BC.Value}
      {γ γ' : Option Lifetime} {σ σ' : BC.Value},
      EnvRead Ω π (.shrBorrow k γ₀ σ₀ γ σ) →
      EnvRead Ω₂ π' (.shrBorrow k γ₀ σ₀ γ' σ') →
      BC.LftLive (Γ.killSet Alpha) γ₀ := by
    intro π π' k γ₀ σ₀ γ γ' σ σ' hread hread'
    exact hnosb hread
  have hsourceSharedUnique : current.SharedLoanUnique := by
    intro Q Q' visQ visQ' k γ γ' inner inner' hread hread'
    have hpath :=
      hinv.wellFormed.slUnique
        (hborrow.append (.derefMutBorrow rfl rfl hread))
        (hborrow.append (.derefMutBorrow rfl rfl hread'))
    have hp := congrArg Path.projs hpath
    have hp' := List.append_cancel_left (as := π_b.projs) hp
    exact List.cons.inj hp' |>.2
  have htargetSharedUnique : restored.SharedLoanUnique :=
    hsequence.sharedLoanUnique hsourceSharedUnique
  have hreserved := Env.returnReservedTransport (edge := .deref)
    hborrow hloan rfl (fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    rfl (fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    hdisj hwrite_b hwrite_l hdata_b hdata_l
    (hlinks.returned_reservedRecords vis α'_l)
    (Env.AnnotationsWf.of_wellFormed hinv.wellFormed.bindingsWf)
    (Env.AnnotationsWf.of_wellFormed hbindings₁)
    (fun q hq => (hinv.wellFormed.bindingsWf q hq).weak hinv.wellFormed.declsWf)
    (fun q hq => (hbindings₁ q hq).weak hinv.wellFormed.declsWf)
    hinv.wellFormed.declsWf
  have hcontents : Ω₂.CyclicContents D Δ (Γ.killSet Alpha) := by
    -- TODO(exadt-w3): the content conjuncts of `Env.WellFormed` (P-SHV) after giving back a mutable borrow (its loan is replaced by the returned value):
    -- a retained value (of a cyclic mutable borrow / cyclic reserved loan) containing a written
    -- place is rewritten, and its typing at the loan's base future type / borrow's promised type
    -- needs a typing transport along the writes (as `Env.RootEndTransform.cmbContent`).
    sorry
  have hreservedPairs := hreserved.reservedPairs hinv.wellFormed.reservedPairs hcontents.2
  obtain ⟨symbolOrigin, conditionalOrigin⟩ :=
    hwrite_b.returnedSymbolicOrigins hwrite_l
      (hborrow.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
      hsequence.subtypeSteps
  have hwf₂ : Env.WellFormed D Δ (Γ.killSet Alpha) Ω₂ true := {
    declsWf := hinv.wellFormed.declsWf
    tyVarsWf := hinv.wellFormed.tyVarsWf
    bindingsWf := hlocal₂.bindingsWf
    symbolicAgreement := fun hr hr' => by
      obtain ⟨ρ, vis₀, lv₀, hs, he⟩ := symbolOrigin hr
      obtain ⟨ρ', vis₁, lv₁, hs', he'⟩ := symbolOrigin hr'
      exact he.trans ((hinv.wellFormed.symbolicAgreement hs hs').trans he'.symm)
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨ρ, vis₀, lv₀, hs, he⟩ := symbolOrigin hr
      obtain ⟨ρ', child₀, pin₀, other₀, hs'⟩ := conditionalOrigin hr'
      exact he.trans (hinv.wellFormed.symbolicConditionalAgreement hs hs')
    conditionalAgreement := fun hr hr' => by
      obtain ⟨ρ, child₀, pin₀, other₀, hs⟩ := conditionalOrigin hr
      obtain ⟨ρ', child₁, pin₁, other₁, hs'⟩ := conditionalOrigin hr'
      exact hinv.wellFormed.conditionalAgreement hs hs'
    rlToRb := hreservedPairs.rlToRb
    rbToRl := hreservedPairs.rbToRl
    crlToCrb := hreservedPairs.crlToCrb
    crbToCrl := hreservedPairs.crbToCrl
    cmbContent := hcontents.1
    crlContent := hcontents.2
    mlToMb := Env.giveBack_mlToMb
      hinv.wellFormed
      hborrow hloan hdisj hwrite_b hwrite_l hlinks
    mbToMl := Env.giveBack_mbToMl
      hinv.wellFormed
      hborrow hloan hdisj hwrite_b hwrite_l hlinks
    cmlToCmb := Env.giveBack_cmlToCmb
      hinv.wellFormed.declsWf hinv.wellFormed
      hbindings₁ hlocal₂.bindingsWf
      hborrow hloan hdisj hwrite_b hdata_b hwrite_l hdata_l hlinks hret
    cmbToCml := Env.giveBack_cmbToCml
      hinv.wellFormed.declsWf hinv.wellFormed
      hbindings₁ hlocal₂.bindingsWf
      hborrow hloan hdisj hwrite_b hdata_b hwrite_l hdata_l hlinks hret
    loanUnique := Env.giveBack_loanUnique
      hinv.wellFormed Finset.Subset.rfl hborrow hdisj
      hwrite_b hwrite_l hlinks htargetSharedUnique
    borrowUnique := Env.giveBack_borrowUnique
      hinv.wellFormed hborrow hdisj
      hwrite_b hwrite_l hlinks
    sbToSl := hsharedTransform.sbToSl
      hinv.wellFormed hshrLive
  }
  have hnosb₂ : Ω₂.NoHardShrBorrow (Γ.killSet Alpha) :=
    Env.giveBack_noHardShrBorrow (Γ' := Γ.killSet Alpha)
      hborrow hwrite_b hwrite_l hlinks hnosb
  have hborrowCur : π_b.pos < Ω.curFrame.bindings.length := by
    by_contra hout
    have hfrozen := Env.frozenLifetimes_of_envRead_not_curFrame
      hinv.outerFrozen hborrow hout
    exact hinv.frozenOrHidden_not_dead hhid hα₀ hfrozen.1
  have hloanCur : π_l.pos < Ω.curFrame.bindings.length := by
    by_contra hout
    have hfrozen := Env.frozenLifetimes_of_envRead_not_curFrame
      hinv.outerFrozen hloan hout
    exact hinv.frozenOrHidden_not_dead hhid hα₀ hfrozen.1
  have hpairs₂ : Env.CyclicPairsSameFrame Ω₂ :=
    Env.CyclicPairsSameFrame.envWrite₂
      hinv.cyclicPairsSameFrame hinv.wellFormed hwf₂ hwrite_b hwrite_l
      (Or.inl ⟨hborrowCur, hloanCur⟩)
  exact ⟨⟨hinv.group, hlocal₂.endable,
    hvalid₂, hfrozen₂, ⟨Ω₂.toBC, rfl, hend₂⟩,
    hwf₂, hlocal₂.anonDroppable, hpairs₂,
    Env.CyclicResPairsUnderVar.transfer_two_writes hinv.cyclicResPairsUnderVar hinv.wellFormed hwf₂
      hborrow hwrite_b ((hwrite_b.read_disjoint hdisj.symm).mpr hloan) hwrite_l
      (hinv.wellFormed.envRead_no_var_of_not_frozen hborrow
        (fun hf => hα₀.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hf.1)))
      (hinv.wellFormed.envRead_no_var_of_not_frozen hloan
        (fun hf => hα₀.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hf.1)))
      (by simp only [Call.varPayloads]) (by simp only [Call.varPayloads])
      (by cases vis with
          | false | true => simpa only [Bool.false_eq_true, ↓reduceIte, Call.varPayloads]
              using Call.sequence_varPayloads hsequence),
    Env.BorrowDepAcyclic.giveBack hinv.borrowDepAcyclic hborrow rfl hloan rfl hdisj.symm
      hwrite_b hsequence hwrite_l,
    (by
      have hcurSub : current.hiddenOf.toFinset ⊆ Γ.hidden := by
        have h := hborrow.hiddenOf_subset.trans hinv.hiddenInv.hiddenSub
        simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using h
      have hnewL : (if vis then Value.fakeMutLoan α'_l restored else restored).hiddenOf =
          restored.hiddenOf ∧
          (if vis then Value.fakeMutLoan α'_l restored else restored).hiddenAdtM =
          restored.hiddenAdtM := by
        cases vis with
        | false => exact ⟨rfl, rfl⟩
        | true =>
            simp only [↓reduceIte, Value.hiddenOf, Value.hiddenAdt, Value.retained,
              Value.hiddenAdtM, and_self]
      have hsub : Ω₂.hiddenOf.toFinset ⊆ Γ.hidden := by
        refine hwrite_b.hiddenOf_toFinset_subset₂ hborrow hwrite_l hloanRead₁
          hinv.hiddenInv.hiddenSub ?_ ?_
        case refine_1 =>
          intro x hx
          simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Finset.empty_val,
            zero_add] at hx
          exact hcurSub (hretSub hx)
        case refine_2 =>
          rw [hnewL.1]
          exact (hsequence.hiddenOf_toFinset_subset hrestoredRet).trans hcurSub
      have hdistinct : Ω₂.HiddenListsDistinct := by
        refine hwrite_b.hiddenListsDistinct₂ hborrow hwrite_l hloanRead₁
          hinv.hiddenInv.hiddenDistinct ?_
        rw [hnewL.2, hsequence.hiddenAdtM_eq]
        simp only [Value.hiddenAdtM, zero_add, add_zero, le_refl]
      have hrest : Env.CyclicSetsCoveredAt (Γ.killSet Alpha) Ω₂ ∧ Ω₂.TransportHiddenFree := by
        -- TODO(exadt-w3): the cyclic-set coverage and the transport hidden-freeness after a
        -- give-back (ReorgEnd-MutableBorrow-Kill): the borrowed value moves from `π_b ++ [deref]`
        -- to the loan's position `π_l`, subtyped to the loan's future views. The subtyped
        -- interior is handled by `Env.HeadReadsBackFree` (HiddenInvSubtype) once the BC side of
        -- the restoration is given (`Value.HeadReadsBackFree … restored … current`, as at
        -- `end_virtualMutLoan_dead_checked`); what that does not give is the pairs whose content
        -- *encloses* `π_l` (e.g. a reborrow `B` of the loan's place): their content gains
        -- `hidden_adt(current)`, and the clause needs `B`'s loan views and the rest of `B`'s
        -- content image to avoid it — not implied by `Env.TransportHiddenFree` (no invariant
        -- scopes hidden lifetimes to their value); the moved anchors also need the restored
        -- value's cyclic covers to be live in `toBC(Γ)` (WF gives liveness only).
        exact sorry
      have hcurRB : current.HiddenRBs (Γ.killSet Alpha) := (hinv.hiddenInv.hiddenRBs.read hborrow).of_read
        (Read.cons_iff.mpr ⟨current,
          (rfl : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).childAt .deref = some current),
          .base rfl rfl⟩)
      have hresOk : restored.RBsHiddenOk (Γ.killSet Alpha) := by
        -- TODO(exadt-w3): needs the future-view L-RB conjunct of hidden_wf (being added to the
        -- reference), at the reserved borrows of the latest stored view (`toBC` of the restored
        -- value); its reserved borrows at BC-hidden positions also need the transport to keep them.
        exact sorry
      have hresOkβ : restored.RBsHiddenBorrowOk (Γ.killSet Alpha) := by
        -- TODO(exadt-w3): the borrow-lifetime clause of L-RB for the restored reserved borrows
        -- whose `α₀` is hidden (`Γ ⊢ dead(β') ∨ α₀ ≤ β'`): not given by the future-view L-RB
        -- conjunct (hidden-implication parts only); decision pending.
        exact sorry
      have hresRB : restored.HiddenRBs (Γ.killSet Alpha) := hsequence.hiddenRBs hcurRB hresOk hresOkβ
      have hnewRB : (if vis then Value.fakeMutLoan α'_l restored else restored).HiddenRBs
          (Γ.killSet Alpha) := by
        cases vis with
        | false => exact hresRB
        | true => exact Value.HiddenRBs.fakeMutLoan hresRB
      exact ⟨hsub, hdistinct, hrest.1, hrest.2,
        (hinv.hiddenInv.hiddenRBs.write Value.HiddenRBs.deadMutBorrow hwrite_b).write hnewRB
          hwrite_l,
        -- TODO(exadt-w3): `ReorgHiddenInv.futureViews` after a give-back: needs the restoration tracking
        -- (restored reserved borrows against the views).
        sorry⟩)⟩,
    hnosb₂⟩

/-- The original seed-specialized give-back contract. The target-death entry
    point additionally handles cascaded predecessors without seed membership. -/
theorem Env.ReorgInvariant.preserve_giveBack {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {current restored : Value}
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p current))
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hα₀ : α₀ ∈ Alpha)
    (hαPending : α = none ∨ ∃ β ∈ Alpha, α = some β)
    (htoCurrent : current.toBC = τ_c)
    (htoCore : (current.sharedCore D) = τ_c_0)
    (hwrite_b : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₇) Ω₁)
    (hsequence : subtypedValSequence D Δ
      (.ext (Γ.killSet Alpha)) (Ω.alphaAt (Γ.killSet Alpha) π_l) Ω.loanSet current
      (τ_f :: τs) restored)
    (htoRestored : restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true)
    (hrestoredEndable :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hlinks : SequenceLinks D Δ (Γ.killSet Alpha) Ω.loanSet current restored)
    (hα_l : BC.LftLe (Γ.killSet Alpha) α'_l (some α_l))
    (hα'_l : α'_l = some α_l ∨ α'_l = none)
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α'_l restored else restored) Ω₂)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂)
    (hend₂ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₂.toBC Ω'_r)
    (hret : current.hiddenOf ≤ (ηr₇ : Multiset Lifetime))
    (hretSub : (ηr₇ : Multiset Lifetime).toFinset ⊆ current.hiddenOf.toFinset)
    (hrestoredRet : restored.retained.toFinset ⊆ current.hiddenOf.toFinset) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω₂ ∧
      Ω₂.NoHardShrBorrow (Γ.killSet Alpha) := by
  have hdead : BC.LftDead (Γ.killSet Alpha) α := by
    rcases hαPending with rfl | ⟨β, hβ, rfl⟩
    · exact .empty
    · exact BC.LftCtx.dead_killSet hβ
  exact hinv.preserve_giveBack_dead hhid hnosb hborrow hloan hdisj
    (BC.LftCtx.dead_killSet hα₀) hdead htoCurrent htoCore hwrite_b hsequence
    htoRestored hrestoredWf hrestoredEndable hlinks hα_l hα'_l hwrite_l hvalid₂ hend₂ hret hretSub
    hrestoredRet

end BorrowCheck.LLBCA

end
