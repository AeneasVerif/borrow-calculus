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
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) : Prop where
  bindingsWf :
    ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true
  endable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Ω
  anonDroppable :
    Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω

/-- Inversion of `Forgettable-MutableLoan` at a concrete mutable loan. -/
private theorem Forgettable.mutLoan_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : Forgettable D Δ Γ Α inside (.mutLoan vis ℓ α₀ α τ_f τs)) :
    BC.Forgettable D Δ.toBC Γ Α inside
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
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
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

/-- Seed-specialized local preservation, retaining the original finite
    pending-field condition independently of target-context scheduling. -/
private theorem Env.ReorgInvariant.preserve_giveBack_local {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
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
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

/-- The original seed-specialized give-back contract. The target-death entry
    point additionally handles cascaded predecessors without seed membership. -/
theorem Env.ReorgInvariant.preserve_giveBack {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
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
