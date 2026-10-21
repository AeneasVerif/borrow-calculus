module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBackSharedEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveHard
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.ReturnReservedPairs
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ReservedEndpointTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins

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
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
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
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) : Prop where
  bindingsWf :
    ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true
  endable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Ω
  anonDroppable :
    Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω

/-- Inversion of `ForgettableMixed-MutableLoan`. -/
private theorem ForgettableMixed.mutLoan_inv {Δ : TyVarCtx} {Γ : LftCtx} {ε : Polarity}
    {G : Finset Lifetime} {Α : BC.LftSet} {inside : Bool} {β : Option Lifetime} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G ε Α inside (.mutLoan β τ)) :
    ForgettableMixed D Δ Γ G ε Α inside τ ∧ (inside = true ∨ BC.LftDead Γ β) := by
  cases h with
  | mutLoan htarget hinner hallow =>
      injection htarget with hβ hτ
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ
      subst hτ
      exact ⟨hinner, hallow⟩
  | _ => simp only [reduceCtorEq] at *

/-- Inversion of `Forgettable-MutableLoan` at a concrete mutable loan. -/
private theorem Forgettable.mutLoan_inv {Δ : TyVarCtx} {Γ : LftCtx} {ε : Polarity}
    {Α : BC.LftSet} {inside vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : ForgettablePol D Δ Γ ε Α inside (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ForgettableGhostPol D Δ Γ ε Α inside
      (.mutLoan (some α) (latestFuture τ_f τs)) := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | mutLoan htarget hbc =>
      injection htarget with _ _ _ hα hτf hτs
      subst hα
      subst hτf
      subst hτs
      exact hbc
  | var htarget hconstraint => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hlenα hlenτ hidx hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget


/-- Inversion of BC's `Forgettable-MutableLoan`. -/
private theorem BC.Forgettable.mutLoan_inv {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option Lifetime} {τ : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside (.mutLoan β τ)) :
    BC.Forgettable D Δ Γ Α inside τ ∧ (inside = true ∨ BC.LftDead Γ β) := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv => cases hv
  | mutLoan htarget hinner hallow =>
      injection htarget with hβ hτ
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ
      subst hτ
      exact ⟨hinner, hallow⟩
  | var htarget hconstraint => simp at htarget
  | box htarget hinner => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | lit htarget => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | shrLoan htarget hinner hallow => simp at htarget
  | adt htarget hd hlenα hlenτ hlft hvars => simp at htarget
  | cons htarget hlenα hlenτ hn hlenυ hfields => simp at htarget
  | struct htarget hlenα hlenτ hone hfields hfieldsF => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget

private theorem Env.ReorgInvariant.preserve_giveBack_local_dead {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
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
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    (htoRestored :
      restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true)
    (hrestoredEndable :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hα_l : BC.LftLe (Γ.killSet Alpha) α'_l (some α_l))
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α'_l restored else restored) Ω₂)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂) :
    (∀ p ∈ Ω₁.bindings,
      p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true) ∧
    Env.GiveBackLocalPreserves D Δ Γ Alpha Ω₂ ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).toBC
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).toBC ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (if vis then Value.fakeMutLoan α'_l restored else restored).toBC
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
  have hborrowWf :=
    Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow
  have hcurrentCompat :
      BC.Compat D current.toBC τ_p := hborrowWf.2.1
  have hpromiseCompat :
      BC.Compat D τ_p τ_c := by
    rw [← htoCurrent]
    exact hcurrentCompat.symm
  have hcoreShared : SharedSubtypeCore D Δ (Γ.killSet Alpha) τ_c_0 τ_c := by
    rw [← htoCore, ← htoCurrent]
    exact Value.sharedCore_core_toBC hinv.wellFormed.declsWf hborrowWf.2.2.2.1
  have hcoreWf : BC.Value.WellFormed D Δ.toBC τ_c_0 := by
    rw [← htoCore]
    exact Value.sharedCore_wf hinv.wellFormed.declsWf hborrowWf.2.2.2.1
  have hwfc : BC.Value.WellFormed D Δ.toBC τ_c :=
    htoCurrent ▸ (hborrowWf.2.2.2.1.weak hinv.wellFormed.declsWf).toBCWF
  have hdeadWf : ∀ {Α : BC.LftSet},
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).WellFormed
        D Δ (Γ.killSet Alpha) Α true :=
    ⟨hpromiseCompat, .empty, hborrowWf.2.2.2.2, hwfc, hborrowWf.2.2.1, hcoreShared, hcoreWf⟩
  have hdeadEnd :
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).Endable D Δ (Γ.killSet Alpha) →
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).Endable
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
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).toBC
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).toBC := by
    simp only [Value.toBC]
    rw [htoCurrent]
    exact .mutBorrow rfl rfl (.deadLe hαPending)
      (.refl rfl) (.refl rfl)
  have hbval := hinv.allValid.read hborrow
  have hcurVal : current.AllValidLifetimes Γ := hbval.2.2.2.2
  have hdeadVal : (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).AllValidLifetimes Γ :=
    ⟨trivial, hbval.2.2.1, hbval.2.2.2.1, htoCore ▸ Value.sharedCore_allLive hcurVal,
      htoCurrent ▸ toBC_allLive (hborrowWf.2.2.2.1.weak hinv.wellFormed.declsWf) hcurVal rfl⟩
  have hlocal₁ :=
    hwrite_b.endWrite_preserves hinv.wellFormed.declsWf
      hinv.wellFormed.bindingsWf
      hinv.endable
      hinv.anonDroppable
      hborrow hdeadWf
      hdeadEnd
      (fun h _ => absurd h hα₀.not_live)
      (by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen
        exact (hα₀.not_live ((Γ.killSet Alpha).frozenLive hfrozen.1)).elim)
      hborrowBack hinv.allValid hdeadVal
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
  have hloanFrozen :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Frozen (Γ.killSet Alpha) →
      (if vis then Value.fakeMutLoan α'_l restored else restored).Frozen
        (Γ.killSet Alpha) := by
    intro hfrozen
    simp only [Value.Frozen] at hfrozen
    exact (hα₀.not_live ((Γ.killSet Alpha).frozenLive hfrozen.1)).elim
  have hborrowFrozen :
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).Frozen (Γ.killSet Alpha) →
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).Frozen (Γ.killSet Alpha) := by
    intro hfrozen
    simp only [Value.Frozen] at hfrozen
    exact (hα₀.not_live ((Γ.killSet Alpha).frozenLive hfrozen.1)).elim
  /- **The give-back's forgettability obligation.** The restored value is only
     well formed at the loan position's descent index, so a transport at an
     unrelated index `Α'` needs `ForgetSide`. All three of its disjuncts are
     usable here: at `inside = true` the forgettability index is inert; the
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
  have hloanForget : ∀ {ε : Polarity} {Α' : BC.LftSet} {inside : Bool},
      (ε = .circ ∨ ε = .pm (Γ.killSet Alpha)) →
      ForgetSide Γ Alpha (Ω₁.alphaAt (Γ.killSet Alpha) π_l) Α' inside
        (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      ForgettablePol D Δ (Γ.killSet Alpha) ε Α' inside
        (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      ForgettablePol D Δ (Γ.killSet Alpha) ε Α' inside
        (if vis then Value.fakeMutLoan α'_l restored else restored) := by
    intro ε Α' inside hε hside hf
    obtain ⟨hbcInner, hallow⟩ :=
      ForgettableMixed.mutLoan_inv (β := some α_l) (Forgettable.mutLoan_inv hf)
    have hrestoredForget :
        ForgettablePol D Δ (Γ.killSet Alpha) ε Α' inside restored := by
      rcases hside with hins | hfrozen | hretarget
      · subst hins
        have h₀ :
            ForgettablePol D Δ (Γ.killSet Alpha) ε (Ω.alphaAt (Γ.killSet Alpha) π_l) true restored :=
          transportForgettableBackwardPol hε hinv.wellFormed.declsWf hrestoredWf hrestoredVal
            htoRestored hbcInner.change_alpha_inside
        exact h₀.change_alpha (fun _ _ => Or.inl rfl)
      · simp only [Value.Frozen] at hfrozen
        exact (hα₀.not_live ((Γ.killSet Alpha).frozenLive hfrozen.1)).elim
      · rw [halpha] at hretarget
        exact transportForgettableBackwardPol hε hinv.wellFormed.declsWf
          (hrestoredWf.change_alpha
            (fun β hβ => hretarget β hβ)) hrestoredVal
          htoRestored hbcInner
    have hallow' : inside = true ∨ BC.LftDead (Γ.killSet Alpha) α'_l :=
      hallow.imp id (fun h => h.leDead hα_l)
    cases vis with
    | true => exact .fakeMutLoan rfl hallow' hrestoredForget
    | false => exact hrestoredForget
  have hlocal₂ :=
    hwrite_l.endWrite_preserves_transport_side
      hinv.wellFormed.declsWf
      hlocal₁.bindingsWf hlocal₁.endable
      hlocal₁.anonDroppable hloan₁
      (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        exact hfakeWf) hloanForget hfakeEnd
      (fun h _ => absurd h.1 hα₀.not_live) hloanFrozen
      hloanBack hvalid₁ hnewVal
  exact ⟨hlocal₁.bindingsWf,
    ⟨hlocal₂.bindingsWf, hlocal₂.endable,
      hlocal₂.anonDroppable⟩,
    hborrowBack, hloanBack⟩

/-- Seed-specialized local preservation, retaining the original finite
    pending-field condition independently of target-context scheduling. -/
private theorem Env.ReorgInvariant.preserve_giveBack_local {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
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
    (hwrite_b : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    (htoRestored : restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true)
    (hrestoredEndable :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hα_l : BC.LftLe (Γ.killSet Alpha) α'_l (some α_l))
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α'_l restored else restored) Ω₂)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂) :
    (∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true) ∧
    Env.GiveBackLocalPreserves D Δ Γ Alpha Ω₂ ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).toBC
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).toBC ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (if vis then Value.fakeMutLoan α'_l restored else restored).toBC
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
  have hdead : BC.LftDead (Γ.killSet Alpha) α := by
    rcases hαPending with rfl | ⟨β, hβ, rfl⟩
    · exact .empty
    · exact BC.LftCtx.dead_killSet hβ
  exact hinv.preserve_giveBack_local_dead hborrow hloan hdisj
    (BC.LftCtx.dead_killSet hα₀) hdead htoCurrent htoCore hwrite_b htoRestored
    hrestoredWf hrestoredEndable hα_l hwrite_l hvalid₂

theorem Env.ReorgInvariant.preserve_giveBack_dead {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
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
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    (hsequence : subtypedValSequence D Δ
      (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) Ω.loanSet current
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
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α'_l restored else restored) Ω₂)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂)
    (hend₂ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₂.toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω₂ ∧
      Ω₂.NoHardShrBorrow (Γ.killSet Alpha) := by
  obtain ⟨hbindings₁, hlocal₂, hdata_b, hdata_l⟩ :=
    hinv.preserve_giveBack_local_dead hborrow hloan hdisj hα₀ hαPending
      htoCurrent htoCore hwrite_b htoRestored hrestoredWf
      hrestoredEndable hα_l hwrite_l hvalid₂
  /- Neither write can touch an outer frame: both initial anchors are
     target-dead, whereas endability keeps every source-frozen name live.
     See `doc/Proofs/llbca.typ`, § Environments. -/
  have hfrozen₁ : Env.OuterFramesFrozen Γ Ω₁ :=
    hinv.outerFrozen.envWrite hborrow hwrite_b
      (fun hold => (hα₀.not_live (hinv.group.frozen_live hold.1)).elim)
  have hloanRead₁ : EnvRead Ω₁ π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
    (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
  have hfrozen₂ : Env.OuterFramesFrozen Γ Ω₂ :=
    hfrozen₁.envWrite hloanRead₁ hwrite_l
      (fun hold => (hα₀.not_live (hinv.group.frozen_live hold.1)).elim)
  have hsourceWf :=
    Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow
  have hloanWf :=
    Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan
  have hdeadWf : ∀ {Α : BC.LftSet},
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).WellFormed
        D Δ (Γ.killSet Alpha) Α true := by
    intro Α
    have hcurrentCompat :
        BC.Compat D current.toBC τ_p := hsourceWf.2.1
    have hpromiseCompat : BC.Compat D τ_p τ_c := by
      rw [← htoCurrent]
      exact hcurrentCompat.symm
    have hcoreShared : SharedSubtypeCore D Δ (Γ.killSet Alpha) τ_c_0 τ_c := by
      rw [← htoCore, ← htoCurrent]
      exact Value.sharedCore_core_toBC hinv.wellFormed.declsWf hsourceWf.2.2.2.1
    have hcoreWf : BC.Value.WellFormed D Δ.toBC τ_c_0 := by
      rw [← htoCore]
      exact Value.sharedCore_wf hinv.wellFormed.declsWf hsourceWf.2.2.2.1
    have hwfc : BC.Value.WellFormed D Δ.toBC τ_c :=
      htoCurrent ▸ (hsourceWf.2.2.2.1.weak hinv.wellFormed.declsWf).toBCWF
    exact ⟨hpromiseCompat, .empty, hsourceWf.2.2.2.2, hwfc, hsourceWf.2.2.1, hcoreShared,
      hcoreWf⟩
  have hborrowShared :=
    Value.SharedTransform.returnMutBorrow hinv.wellFormed.declsWf
      hα₀
      htoCurrent htoCore hsourceWf hdeadWf
  have hloanShared :=
    Value.SharedTransform.returnMutLoan (β := α'_l) (vis_l := vis)
      hinv.wellFormed.declsWf
      hloanWf
      (hsourceWf.2.2.2.1.change_alpha
        fun _ hβ => Or.inl (BC.LftSet.dead_of_mem_filterLe hα₀ hβ)) hrestoredWf
      hsequence htoRestored
  have htargetRootWf_b : ∀ {root out : Value},
      Ω.lookup π_b.pos = some root →
      Write root π_b.projs
        (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) out →
      ∃ Α : BC.LftSet, out.WellFormed D Δ (Γ.killSet Alpha) Α true := by
    intro root out hlook hwrite
    have hgenerated :
        EnvWrite Ω π_b
          (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c)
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
    hdisj hwrite_b hwrite_l hdata_b
    hdata_l
    (hlinks.returned_reservedRecords vis α'_l)
  have hreservedPairs := hreserved.reservedPairs hinv.wellFormed.reservedPairs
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
    mlToMb := Env.giveBack_mlToMb
      hinv.wellFormed
      hborrow hloan hdisj hwrite_b hwrite_l hlinks
    mbToMl := Env.giveBack_mbToMl
      hinv.wellFormed
      hborrow hloan hdisj hwrite_b hwrite_l hlinks
    cmlToCmb := Env.giveBack_cmlToCmb
      hinv.wellFormed.declsWf hinv.wellFormed
      hbindings₁
      hborrow hloan hdisj hwrite_b hdata_b hwrite_l hdata_l hlinks
    cmbToCml := Env.giveBack_cmbToCml
      hinv.wellFormed.declsWf hinv.wellFormed
      hbindings₁
      hborrow hloan hdisj hwrite_b hdata_b hwrite_l hdata_l hlinks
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
    exact hα₀.not_live (hinv.group.frozen_live hfrozen.1)
  have hloanCur : π_l.pos < Ω.curFrame.bindings.length := by
    by_contra hout
    have hfrozen := Env.frozenLifetimes_of_envRead_not_curFrame
      hinv.outerFrozen hloan hout
    exact hα₀.not_live (hinv.group.frozen_live hfrozen.1)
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
        (fun hf => hα₀.not_live ((Γ.killSet Alpha).frozenLive hf.1)))
      (hinv.wellFormed.envRead_no_var_of_not_frozen hloan
        (fun hf => hα₀.not_live ((Γ.killSet Alpha).frozenLive hf.1)))
      (by simp only [Call.varPayloads]) (by simp only [Call.varPayloads])
      (by cases vis with
          | false | true => simpa only [Bool.false_eq_true, ↓reduceIte, Call.varPayloads]
              using Call.sequence_varPayloads hsequence),
    Env.BorrowDepAcyclic.giveBack hinv.borrowDepAcyclic hborrow rfl hloan rfl hdisj.symm
      hwrite_b hsequence hwrite_l⟩,
    hnosb₂⟩

/-- The original seed-specialized give-back contract. The target-death entry
    point additionally handles cascaded predecessors without seed membership. -/
theorem Env.ReorgInvariant.preserve_giveBack {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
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
    (hwrite_b : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    (hsequence : subtypedValSequence D Δ
      (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) Ω.loanSet current
      (τ_f :: τs) restored)
    (htoRestored : restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true)
    (hrestoredEndable :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hlinks : SequenceLinks D Δ (Γ.killSet Alpha) Ω.loanSet current restored)
    (hα_l : BC.LftLe (Γ.killSet Alpha) α'_l (some α_l))
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α'_l restored else restored) Ω₂)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂)
    (hend₂ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₂.toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω₂ ∧
      Ω₂.NoHardShrBorrow (Γ.killSet Alpha) := by
  have hdead : BC.LftDead (Γ.killSet Alpha) α := by
    rcases hαPending with rfl | ⟨β, hβ, rfl⟩
    · exact .empty
    · exact BC.LftCtx.dead_killSet hβ
  exact hinv.preserve_giveBack_dead hnosb hborrow hloan hdisj
    (BC.LftCtx.dead_killSet hα₀) hdead htoCurrent htoCore hwrite_b hsequence
    htoRestored hrestoredWf hrestoredEndable hlinks hα_l hwrite_l hvalid₂ hend₂

end BorrowCheck.LLBCA

end
