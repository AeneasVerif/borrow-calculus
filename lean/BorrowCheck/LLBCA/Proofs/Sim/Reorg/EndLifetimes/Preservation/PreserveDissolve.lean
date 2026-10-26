module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupProvenance

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformDissolveShared
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveGiveBack
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins

@[expose] public section

/-! # Invariant preservation across `ReorgEnd-CyclicMutableBorrow`

`Env.ReorgInvariant.preserve_dissolve` is to the dissolve what
`Env.ReorgInvariant.preserve_giveBack` (`PreserveGiveBack.lean`) is to
`ReorgEnd-MutableBorrow-Kill`. The two writes are literally the same values, so
the local half is a close copy; the `sbToSl` field of `Env.WellFormed` is the
one that differs — it is `Env.dissolve_sbToSl` instead of
`Env.SharedTransform.sbToSl`, and **no `Value.SharedTransform` or
`Env.SharedTransform` is constructed anywhere on the dissolve path**.

## The frozenness obligation at the loan's path

`EnvWrite.endWrite_preserves` demands, of every reorganization write,
`hnewFrozen : old.Frozen (Γ.killSet Α) → new.Frozen (Γ.killSet Α)`. For
`ReorgEnd-MutableBorrow-Kill` (`doc/Proofs/llbca.typ`) this is *vacuous*: the
source is `ML vis ℓ α₀ α_l τ_f τs` with a target-dead initial anchor, that is,
`¬ LftLive (Γ.killSet Α) α₀`, possibly a killed predecessor outside `Α`.
`Value.Frozen` would demand `α₀ ∈ (Γ.killSet Α).frozen`, contradicting the
target context's intrinsic `frozen ⊆ live`.

A cyclic mutable loan has **no** fixed lifetime, so that route does not exist,
and for a *visible* one the obligation reduces to `restored.Frozen (Γ.killSet Α)`,
which is not derivable: `Value.Frozen` is not preserved by `Subtype` (a mutable borrow
may become a dead one with `α = ∅`, and `LftFrozenOpt Γ none = False`), the
partner cyclic mutable borrow is never `Frozen` so nothing constrains `v_c`, and
`Value.toBC` erases the lifetimes of hidden loans so a frozen-deep BC image says
nothing either.

This is why `Value.Frozen` of a cyclic mutable loan is `False`
(`Proofs/Frozen.lean`): both halves of the obligation are then vacuous, exactly
as both halves of the give-back's are. It is discharged below by
`simp only [Value.Frozen]`. -/

namespace BorrowCheck.LLBCA

open private ReturnObservation ReturnObservation.At Value.returnObservations
  Value.returnObservations_read SubtypeSteps.returnObservations EnvWrite.returnObservation_origin
  ReturnObservation.symbolic_at ReturnObservation.conditional_at
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins

variable {D : BC.DeclCtx}

private theorem dissolveFrozenOpt_not_dead
    {Γ : LftCtx} {α : Option Lifetime}
    (hfrozen : BC.LftFrozenOpt Γ.hiddenAsFrozen α)
    (hdead : BC.LftDead Γ α) : False := by
  cases α with
  | none => exact hfrozen
  | some α =>
      exact hdead.not_live (Γ.hiddenAsFrozen.frozenLive hfrozen)

/-- Inversion of `Forgettable-CyclicMutableLoan`. -/
private theorem Forgettable.cyclicMutLoan_inv {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : Forgettable D Δ Γ μ Α inside (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    BC.ExtForgettable D Δ.toBC Γ μ Α inside (.mutLoan α (latestFuture τ_f τs)) := by
  cases h with
  | cyclicMutLoan htarget hbc =>
      injection htarget with hvis hℓ hA hα hf hs
      subst hvis
      subst hℓ
      subst hA
      subst hα
      subst hf
      subst hs
      exact hbc
  | var hv | lit hv | deadMutBorrow hv | mutLoan hv | cyclicMutBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
  | resBorrow hv | activatedResBorrow hv | cyclicResBorrow hv | resLoan hv
  | activatedResLoan hv | cyclicResLoan hv | box hv | bot hv | fnPtr hv | tuple hv
  | mutBorrow hv | adt hv | ifThenElse hv => cases hv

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
      subst hβ hτ
      exact ⟨hinner, hallow⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | shrLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

/-- Extended subtyping survives enlarging the set of the lifetimes that may be bound. -/
private theorem extSubtype_withExists_mono {Δ : BC.TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {X : Finset Lifetime} {a b : BC.Value}
    (h : BC.ExtSubtype D Δ Γ Α m a b) (hX : Γ.exists ⊆ X) (hY : Disjoint X Γ.consumed) :
    BC.ExtSubtype D Δ (Γ.withExists X) Α m a b := by
  -- TODO(exadt-w3): weakening of extended subtyping by the bindable set: induction on
  -- `h`; the `-Exists`/`Cons-Adt` rules draw their bound lifetimes from `Γ.exists ⊆ X`,
  -- the splits `Γ = ⊎ Γ⃗` give the additional lifetimes `X \ Γ.exists` to one component,
  -- and sealing forgets the bindable set (the extra lifetimes are not consumed, `hY`).
  sorry

/-- The local half of `preserve_dissolve`: the two writes preserve
    `bindingsWf`, `Endable` and `AnonDroppable`, and produce the two
    `EndWriteData` bundles that the invariant transports consume. -/
private theorem Env.ReorgInvariant.preserve_dissolve_local_dead {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α_l β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c restored : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l
      (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hβPending : BC.LftDead (Γ.killSet Alpha) β)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    (htoRestored : restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true)
    (hrestoredEndable :
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).Endable D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hrestoredNoHard : restored.NoHardPendingIn (Γ.killSet Alpha))
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α_l restored else restored) Ω₂)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂) :
    (∀ p ∈ Ω₁.bindings,
      p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true) ∧
    Env.GiveBackLocalPreserves D Δ Γ Alpha Ω₂ ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).toBC
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).toBC ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (if vis then Value.fakeMutLoan α_l restored else restored).toBC
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).toBC := by
  have hborrowWf :=
    Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
  have hdeadWf : ∀ {Α : BC.LftSet},
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).WellFormed
        D Δ (Γ.killSet Alpha) Α true :=
    ⟨hborrowWf.1, .empty, hborrowWf.2.2.2.2.1, hborrowWf.2.2.2.2.2⟩
  have hdeadEnd :
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).Endable D Δ (Γ.killSet Alpha) →
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).Endable D Δ (Γ.killSet Alpha) := by
    intro hborrowEnd
    simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at hborrowEnd ⊢
    rw [BC.Value.Endable_mutBorrow] at hborrowEnd ⊢
    exact ⟨fun _ => hborrowEnd.1 hβPending, hborrowEnd.2⟩
  have hborrowBack :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).toBC
        (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.deadLe hborrowWf.2.1) (.refl rfl) (.refl rfl)
  have hborrowFrozen :
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).FrozenValue (Γ.killSet Alpha) →
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).FrozenValue (Γ.killSet Alpha) := by
    intro hfrozen
    simp only [Value.FrozenValue, Value.Frozen] at hfrozen
    exact (dissolveFrozenOpt_not_dead hfrozen.1 hborrowWf.2.1).elim
  have hbval := hinv.allValid.read hborrow
  have hdeadVal : (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).AllValidLifetimes Γ :=
    ⟨trivial, hbval.2.2.1, hbval.2.2.2.1, hbval.2.2.2.2.1, hbval.2.2.2.2.2.1⟩
  have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ :=
    EnvWrite.allValid hinv.allValid hborrow hdeadVal hwrite_b
  have hnewVal := hvalid₂.read hwrite_l.read_written
  have hrestoredVal : restored.AllValidLifetimes Γ := by
    cases vis with
    | true => exact hnewVal.2
    | false => exact hnewVal
  have hlocal₁ :=
    hwrite_b.endWrite_preserves hinv.wellFormed.declsWf
      hinv.wellFormed.bindingsWf
      hinv.endable
      hinv.anonDroppable
      hborrow hdeadWf hdeadEnd (fun _ => trivial)
      (fun _ _ => Value.NoHardPendingIn.hardCovered trivial) hborrowFrozen hborrowBack
      hinv.allValid hdeadVal
  have hloan₁ : EnvRead Ω₁ π_l
      (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs) :=
    (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
  /- The borrow write is at a path disjoint from the loan's, so it does not move
     the loan position's descent index: the index `restore_cyclicMutBorrow_at`
     computed in `Ω` is the one the loan write asks about in `Ω₁`. -/
  have halpha : Ω₁.alphaAt (Γ.killSet Alpha) π_l = Ω.alphaAt (Γ.killSet Alpha) π_l :=
    Env.alphaAt_write_disjoint hwrite_b hdisj.symm
  have hfakeWf :
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).WellFormed
        D Δ (Γ.killSet Alpha) (Ω₁.alphaAt (Γ.killSet Alpha) π_l) true →
      (if vis then Value.fakeMutLoan α_l restored else restored).WellFormed
        D Δ (Γ.killSet Alpha) (Ω₁.alphaAt (Γ.killSet Alpha) π_l) true := by
    intro _
    rw [halpha]
    cases vis with
    | true => exact hrestoredWf
    | false => exact hrestoredWf
  /- **The dissolve's forgettability obligation**, the exact analogue of the
     give-back's (`PreserveGiveBack.lean`): the restored value is only well
     formed at the loan position's descent index, so a transport at an unrelated
     index needs `ForgetSide`. The `Frozen` disjunct is refuted outright — a
     cyclic mutable loan is never frozen. -/
  have hloanForget : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Α_c : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Ω₁.alphaAt (Γ.killSet Alpha) π_l) Α' inside
        (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs) →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' inside
        (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs) →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' inside
        (if vis then Value.fakeMutLoan α_l restored else restored) := by
    intro μ Α' A inside hside hf
    obtain ⟨hbcInner, hallow⟩ :=
      BC.ExtForgettable.mutLoan_inv (Forgettable.cyclicMutLoan_inv hf)
    rw [BC.ExtLftCtx.seal_ext] at hbcInner
    have hrestoredForget :
        Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' inside restored := by
      rcases hside with hins | hfrozen | hretarget
      · subst hins
        have h₀ :
            Forgettable D Δ (.ext (Γ.killSet Alpha)) μ (Ω.alphaAt (Γ.killSet Alpha) π_l) true restored :=
          transportForgettableBackward hinv.wellFormed.declsWf hrestoredWf hrestoredVal
            htoRestored hbcInner.change_alpha_inside
        exact h₀.change_alpha (fun _ _ => Or.inl rfl)
      · exact hfrozen.elim
      · rw [halpha] at hretarget
        exact transportForgettableBackward hinv.wellFormed.declsWf
          (hrestoredWf.change_alpha_core (.of_kept hretarget)) hrestoredVal
          htoRestored hbcInner
    cases vis with
    | true => exact .fakeMutLoan rfl hallow hrestoredForget
    | false => exact hrestoredForget
  have hfakeEnd :
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).Endable D Δ (Γ.killSet Alpha) →
      (if vis then Value.fakeMutLoan α_l restored else restored).Endable
        D Δ (Γ.killSet Alpha) := by
    intro hold
    cases vis with
    | true =>
        show (Value.fakeMutLoan α_l restored).Endable D Δ (Γ.killSet Alpha)
        simpa only [Value.Endable] using hrestoredEndable hold
    | false =>
        exact hrestoredEndable hold
  have hloanBack :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (if vis then Value.fakeMutLoan α_l restored else restored).toBC
        (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).toBC := by
    cases vis with
    | true =>
        show BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
          (Value.fakeMutLoan α_l restored).toBC _
        simp only [Value.toBC]
        rw [htoRestored]
        exact .refl rfl
    | false =>
        show BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ restored.toBC _
        simp only [Value.toBC]
        rw [htoRestored]
        exact .refl rfl
  have hloanFrozen :
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).FrozenValue (Γ.killSet Alpha) →
      (if vis then Value.fakeMutLoan α_l restored else restored).FrozenValue
        (Γ.killSet Alpha) := by
    intro hfrozen
    simp only [Value.FrozenValue, Value.Frozen] at hfrozen
  have hfakeNoHard :
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).NoHardPendingIn (Γ.killSet Alpha) →
      (if vis then Value.fakeMutLoan α_l restored else restored).NoHardPendingIn
        (Γ.killSet Alpha) := by
    intro _
    cases vis with
    | true => exact hrestoredNoHard
    | false => exact hrestoredNoHard
  have hfakeCovered :
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).HardHeadLive (Γ.killSet Alpha) →
      (∀ e c, (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).childAt e = some c →
        c.HardCovered D Δ (Γ.killSet Alpha)) →
      (if vis then Value.fakeMutLoan α_l restored else restored).HardCovered D Δ
        (Γ.killSet Alpha) := by
    intro _ _
    have hn : (if vis then Value.fakeMutLoan α_l restored else restored).NoHardPendingIn
        (Γ.killSet Alpha) := by
      cases vis with
      | true => exact hrestoredNoHard
      | false => exact hrestoredNoHard
    exact hn.hardCovered
  have hlocal₂ :=
    hwrite_l.endWrite_preserves_transport_side
      hinv.wellFormed.declsWf
      hlocal₁.bindingsWf hlocal₁.endable
      hlocal₁.anonDroppable hloan₁
      (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        exact hfakeWf) hloanForget hfakeEnd hfakeNoHard hfakeCovered hloanFrozen hloanBack
      hvalid₁ hnewVal
  exact ⟨hlocal₁.bindingsWf,
    ⟨hlocal₂.bindingsWf, hlocal₂.endable, hlocal₂.anonDroppable⟩,
    hborrowBack, hloanBack⟩

private theorem Env.ReorgInvariant.preserve_dissolve_local {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α_l β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c restored : Value}
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hβPending : β = none ∨ ∃ b ∈ Alpha, β = some b)
    (hwrite_b : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    (htoRestored : restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true)
    (hrestoredEndable :
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).Endable D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hrestoredNoHard : restored.NoHardPendingIn (Γ.killSet Alpha))
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α_l restored else restored) Ω₂)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂) :
    (∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true) ∧
    Env.GiveBackLocalPreserves D Δ Γ Alpha Ω₂ ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).toBC
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).toBC ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (if vis then Value.fakeMutLoan α_l restored else restored).toBC
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).toBC := by
  have hdead : BC.LftDead (Γ.killSet Alpha) β := by
    rcases hβPending with rfl | ⟨b, hb, rfl⟩
    · exact .empty
    · exact BC.LftCtx.dead_killSet hb
  exact hinv.preserve_dissolve_local_dead hborrow hloan hdisj hdead
    hwrite_b htoRestored hrestoredWf hrestoredEndable hrestoredNoHard hwrite_l hvalid₂

/-- **W6** — `Env.ReorgInvariant` and `NoHardShrBorrow` survive one
    `ReorgEnd-CyclicMutableBorrow` step. -/
theorem Env.ReorgInvariant.preserve_dissolve {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α_l β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c restored : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l
      (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    (hsequence : subtypedValSequence D Δ
      (.ext (Γ.killSet Alpha)) (Ω.alphaAt (Γ.killSet Alpha) π_l) Ω.loanSet v_c
      (τ_f :: τs) restored)
    (htoRestored : restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true)
    (hrestoredEndable :
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).Endable D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hrestoredNoHard : restored.NoHardPendingIn (Γ.killSet Alpha))
    (hlinks : SequenceLinks D Δ (Γ.killSet Alpha) Ω.loanSet v_c restored)
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α_l restored else restored) Ω₂)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂)
    /- **The one lifetime-ending step whose preservation of the *outer frames
       are frozen* invariant is not available locally.** Unlike
       `ReorgEnd-MutableBorrow-Kill`, which carries a target-dead initial anchor on
       *both* the borrow and the loan and can therefore never fire on a frozen
       value, `ReorgEnd-CyclicMutableBorrow` is guarded only on the borrow side
       (target death of β, and `β = ∅` is compatible with source-frozen lifetimes), while
       the value it writes back into the cyclic *loan* is derived from the
       borrow's retained value. The caller supplies the conclusion;
       `Env.ReorgInvariant.dissolve` discharges it by splitting on the loan's
       frame: inside the current frame the write is invisible to the invariant
       (`Env.OuterFramesFrozen.envWrite_of_lt`), and outside it
       `Env.CyclicPairsSameFrame` puts the partner borrow outside too, so
       `Env.ReorgInvariant.restore_cyclicMutBorrow_at` hands back a *frozen*
       restored value. See `doc/Proofs/llbca.typ`, § Environments. -/
    (hfrozen₂ : Env.OuterFramesFrozen Γ Ω₂)
    (hend₂ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₂.toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω₂ ∧
      Ω₂.NoHardShrBorrow (Γ.killSet Alpha) := by
  have hborrowWf :=
    Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
  have hβPending : BC.LftDead (Γ.killSet Alpha) β := hborrowWf.2.1
  obtain ⟨hbindings₁, hlocal₂, hdata_b, hdata_l⟩ :=
    hinv.preserve_dissolve_local_dead hborrow hloan hdisj hβPending
      hwrite_b htoRestored hrestoredWf hrestoredEndable hrestoredNoHard hwrite_l hvalid₂
  have hnewVal₂ := hvalid₂.read hwrite_l.read_written
  have hrestoredVal₂ : restored.AllValidLifetimes Γ := by
    cases vis with
    | true => exact hnewVal₂.2
    | false => exact hnewVal₂
  have hcorr :=
    Env.DissolveCorrEnv.dissolve hinv.wellFormed
      hborrow hloan hdisj hwrite_b hwrite_l hlinks
  have hdata : Value.DissolveData D Δ (Γ.killSet Alpha) Ω.loanSet ℓ τ_f τs
      v_c restored (Ω.alphaAt (Γ.killSet Alpha) π_l) true :=
    { retainedWf := ⟨_, hborrowWf.2.2.2.1⟩
      restoredWf := hrestoredWf
      sequence := hsequence
      restoredToBC := htoRestored
      restoredFrozen := by
        intro vis' A' α' hfrozen
        simp only [Value.FrozenValue, Value.Frozen] at hfrozen }
  have hshrLive : ∀ {π π' : Path} {k : LoanId}
      {γ₀ : Lifetime} {σ₀ : BC.Value}
      {γ γ' : Option Lifetime} {σ σ' : BC.Value},
      EnvRead Ω π (.shrBorrow k γ₀ σ₀ γ σ) →
      EnvRead Ω₂ π' (.shrBorrow k γ₀ σ₀ γ' σ') →
      BC.LftLive (Γ.killSet Alpha) γ₀ := by
    intro π π' k γ₀ σ₀ γ γ' σ σ' hread hread'
    exact hnosb hread
  have hsourceSharedUnique : v_c.SharedLoanUnique := by
    intro Q Q' visQ visQ' k γ γ' inner inner' hread hread'
    have hpath :=
      hinv.wellFormed.slUnique
        (hborrow.append (.cyclicMutBorrow rfl rfl hread))
        (hborrow.append (.cyclicMutBorrow rfl rfl hread'))
    have hp := congrArg Path.projs hpath
    have hp' := List.append_cancel_left (as := π_b.projs) hp
    exact List.cons.inj hp' |>.2
  have htargetSharedUnique : restored.SharedLoanUnique :=
    hsequence.sharedLoanUnique hsourceSharedUnique
  have hreserved := Env.returnReservedTransport (edge := .cycle)
    hborrow hloan rfl (fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    rfl (fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    hdisj hwrite_b hwrite_l hdata_b hdata_l
    (hlinks.returned_reservedRecords vis α_l)
    (Env.AnnotationsWf.of_wellFormed hinv.wellFormed.bindingsWf)
    (Env.AnnotationsWf.of_wellFormed hbindings₁)
  have hreservedPairs := hreserved.reservedPairs hinv.wellFormed.reservedPairs
  have hmidOrigin : ∀ {ρ v} {a : ReturnObservation}, EnvRead Ω₁ ρ v → a.At v →
      ∃ σ w, EnvRead Ω σ w ∧ a.At w := by
    apply EnvWrite.returnObservation_origin hwrite_b (fun hr ha => ⟨_, _, hr, ha⟩)
    intro a ha
    simp only [Value.returnObservations, List.not_mem_nil] at ha
  have horigin : ∀ {ρ v} {a : ReturnObservation}, EnvRead Ω₂ ρ v → a.At v →
      ∃ σ w, EnvRead Ω σ w ∧ a.At w := by
    apply EnvWrite.returnObservation_origin hwrite_l hmidOrigin
    intro a ha
    have ha' : a ∈ restored.returnObservations := by
      cases vis with
      | false => simpa only [Bool.false_eq_true, if_false] using ha
      | true => simpa only [if_true, Value.returnObservations] using ha
    obtain ⟨P, w, hr, hm⟩ := Value.returnObservations_read
      (SubtypeSteps.returnObservations hsequence.subtypeSteps ha')
    exact ⟨π_b ++ (.cycle :: P), w, hborrow.append (.cyclicMutBorrow rfl rfl hr), hm⟩
  have hsymOrigin {ρ s visible lv} (hr : EnvRead Ω₂ ρ (.lit (some (s, visible)) lv)) :
      ∃ ρ₀ visible₀ lv₀, EnvRead Ω ρ₀ (.lit (some (s, visible₀)) lv₀) ∧ lv.lit = lv₀.lit := by
    obtain ⟨ρ₀, w, hs, ha⟩ := horigin (a := .symbolic s lv.lit) hr ⟨rfl, rfl⟩
    obtain ⟨visible₀, lv₀, rfl, he⟩ := ReturnObservation.symbolic_at ha
    exact ⟨ρ₀, visible₀, lv₀, hs, he⟩
  have hcondOrigin {ρ s b child pin other} (hr : EnvRead Ω₂ ρ (.ifThenElse s b child pin other)) :
      ∃ ρ₀ child₀ pin₀ other₀, EnvRead Ω ρ₀ (.ifThenElse s b child₀ pin₀ other₀) := by
    obtain ⟨ρ₀, w, hs, ha⟩ := horigin (a := .conditional s b) hr ⟨rfl, rfl⟩
    obtain ⟨child₀, pin₀, other₀, rfl⟩ := ReturnObservation.conditional_at ha
    exact ⟨ρ₀, child₀, pin₀, other₀, hs⟩
  have hwf₂ : Env.WellFormed D Δ (Γ.killSet Alpha) Ω₂ true := {
    declsWf := hinv.wellFormed.declsWf
    tyVarsWf := hinv.wellFormed.tyVarsWf
    bindingsWf := hlocal₂.bindingsWf
    symbolicAgreement := fun hr hr' => by
      obtain ⟨ρ, visible, lv, hs, he⟩ := hsymOrigin hr
      obtain ⟨ρ', visible', lv', hs', he'⟩ := hsymOrigin hr'
      exact he.trans ((hinv.wellFormed.symbolicAgreement hs hs').trans he'.symm)
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨ρ, visible, lv, hs, he⟩ := hsymOrigin hr
      obtain ⟨ρ', child, pin, other, hs'⟩ := hcondOrigin hr'
      exact he.trans (hinv.wellFormed.symbolicConditionalAgreement hs hs')
    conditionalAgreement := fun hr hr' => by
      obtain ⟨ρ, child, pin, other, hs⟩ := hcondOrigin hr
      obtain ⟨ρ', child', pin', other', hs'⟩ := hcondOrigin hr'
      exact hinv.wellFormed.conditionalAgreement hs hs'
    rlToRb := hreservedPairs.rlToRb
    rbToRl := hreservedPairs.rbToRl
    crlToCrb := hreservedPairs.crlToCrb
    crbToCrl := hreservedPairs.crbToCrl
    mlToMb := Env.dissolve_mlToMb hinv.wellFormed
      hborrow hloan hdisj hwrite_b hwrite_l hlinks
    mbToMl := Env.dissolve_mbToMl hinv.wellFormed
      hborrow hloan hdisj hwrite_b hwrite_l hlinks
    cmlToCmb := Env.dissolve_cmlToCmb hinv.wellFormed.declsWf
      hinv.wellFormed hbindings₁
      hborrow hloan hdisj hwrite_b hdata_b hwrite_l hdata_l hlinks
    cmbToCml := Env.dissolve_cmbToCml hinv.wellFormed.declsWf
      hinv.wellFormed hbindings₁
      hborrow hloan hdisj hwrite_b hdata_b hwrite_l hdata_l hlinks
    loanUnique := Env.dissolve_loanUnique hinv.wellFormed
      Finset.Subset.rfl hborrow hdisj hwrite_b hwrite_l hlinks
      htargetSharedUnique
    borrowUnique := Env.dissolve_borrowUnique hinv.wellFormed
      hborrow hdisj hwrite_b hwrite_l hlinks
    sbToSl := Env.dissolve_sbToSl hinv.wellFormed hcorr hloan hdata hinv.allValid
      hrestoredVal₂ hshrLive
  }
  have hnosb₂ : Ω₂.NoHardShrBorrow (Γ.killSet Alpha) :=
    Env.dissolve_noHardShrBorrow (Γ' := Γ.killSet Alpha)
      hborrow hwrite_b hwrite_l hlinks hnosb
  /- The dissolved pair is itself the witness that the two written places lie on
     the same side of the frame boundary. -/
  have hpairs₂ : Env.CyclicPairsSameFrame Ω₂ := by
    have hsame := hinv.cyclicPairsSameFrame.1 hloan hborrow
    refine Env.CyclicPairsSameFrame.envWrite₂
      hinv.cyclicPairsSameFrame hinv.wellFormed hwf₂ hwrite_b hwrite_l ?_
    by_cases hπ : π_l.pos < Ω.curFrame.bindings.length
    case pos => exact Or.inl ⟨hsame.mp hπ, hπ⟩
    case neg => exact Or.inr ⟨fun hb => hπ (hsame.mpr hb), hπ⟩
  exact ⟨⟨hinv.group, hlocal₂.endable,
    hvalid₂, hfrozen₂, ⟨Ω₂.toBC, rfl, hend₂⟩,
    hwf₂, hlocal₂.anonDroppable, hpairs₂,
    Env.CyclicResPairsUnderVar.transfer_two_writes hinv.cyclicResPairsUnderVar hinv.wellFormed hwf₂
      hborrow hwrite_b ((hwrite_b.read_disjoint hdisj.symm).mpr hloan) hwrite_l
      (hinv.wellFormed.envRead_no_var_of_not_frozen hborrow (by
        intro hf
        have hb := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
        exact dissolveFrozenOpt_not_dead hf.1 hb.2.1))
      (hinv.wellFormed.envRead_no_var_of_not_frozen hloan (fun hf => hf))
      (by simp only [Call.varPayloads]) (by simp only [Call.varPayloads])
      (by cases vis with
          | false | true => simpa only [Bool.false_eq_true, ↓reduceIte, Call.varPayloads]
              using Call.sequence_varPayloads hsequence),
    Env.BorrowDepAcyclic.giveBack hinv.borrowDepAcyclic hborrow rfl hloan rfl hdisj.symm
      hwrite_b hsequence hwrite_l,
    (by
      -- TODO(exadt-w3): `Env.ReorgHiddenInv Γ Alpha` of the target environment after
      -- ReorgEnd-CyclicMutableBorrow (dissolving a cyclic pair):
      -- `hidden(Ω') ⊆ hidden(Γ)`, the cyclic sets covered at their anchor indices
      -- (`Env.CyclicSetsCoveredAt`), and the transport hidden-freeness of the restoration
      -- pairs (`Env.TransportHiddenFree`).
      exact sorry)⟩,
    hnosb₂⟩

/-- Local binding preservation for the two real reserved-resolution writes.
    Closed source payloads rule out a disjoint resolution beneath a Var. -/
theorem Env.ReorgInvariant.preserve_cyclicResBorrow_local {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value}
    {current out : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hto : out.toBC = latestFuture p ts_b)
    (hwout : out.WellFormed D Δ (Γ.killSet Alpha)
      (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b)) true)
    (hwLoan : EnvWrite Ω π_l (.mutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b_0 f_b out) Ω₂)
    (hnoVar : PathElem.var ∉ π_b.projs)
    (houtNoHard : BC.LftLive (Γ.killSet Alpha) β₀ → out.NoHardPendingIn (Γ.killSet Alpha))
    (houtVal : out.AllValidLifetimes Γ) :
    Env.EndWritePreserves D Δ Γ Alpha Ω₂ true := by
  classical
  have hD := hinv.wellFormed.declsWf
  have hlLoan := hinv.allValid.read hloan
  have hlBorrow := hinv.allValid.read hborrow
  have hlNewLoan : (Value.mutLoan vis ℓ β₀ β_l f_l ts_l).AllValidLifetimes Γ :=
    ⟨hlLoan.1, hlLoan.2.1, hlLoan.2.2.2.2.1, hlLoan.2.2.2.2.2⟩
  have hlNewBorrow : (Value.mutBorrow ℓ β₀ β_b f_b_0 f_b out).AllValidLifetimes Γ :=
    ⟨hlBorrow.1, hlBorrow.2.1, hlBorrow.2.2.2.1, hlBorrow.2.2.2.2.1, houtVal⟩
  have hl₁ : Env.AllValidLifetimes Γ Ω₁ := hwLoan.allValid hinv.allValid hloan hlNewLoan
  have hlocal₁ : Env.EndWritePreserves D Δ Γ Alpha Ω₁ true := by
    refine EnvWrite.endWrite_preserves_transport_side hD hinv.wellFormed.bindingsWf
      hinv.endable hinv.anonDroppable hloan hwLoan ?_ ?_ ?_ ?_ ?_ ?_ ?_ hinv.allValid
      hlNewLoan
    · intro mode hm hw
      exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2⟩
    · intro μ Α inside hside hf
      cases hf with
      | ifThenElse hv => cases hv
      | cyclicResLoan hv hf => cases hv; exact .mutLoan rfl hf
      | lit hv | var hv | tuple hv | box hv | adt hv | bot hv
      | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | mutLoan hv | cyclicMutLoan hv
      | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
    · intro he
      simpa only [Value.Endable] using he
    · intro hn
      exact ⟨hn.1, hn.2.1⟩
    · intro hh _
      exact Value.NoHardPendingIn.hardCovered ⟨hh.1, hh.2⟩
    · intro hf
      exact ⟨hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2⟩
    · cases vis with
      | false => exact .refl (by simp only [Value.toBC])
      | true => exact .refl (by simp only [Value.toBC]; rfl)
  have hrBorrow := (EnvWrite.read_disjoint hwLoan hdisj).mpr hborrow
  refine EnvWrite.endWrite_preserves_transport_var hD hlocal₁.bindingsWf
    hlocal₁.endable hlocal₁.anonDroppable hrBorrow hwBorrow ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl₁ hlNewBorrow
  · intro mode hm hw
    obtain rfl := hm rfl
    refine ⟨hw.1, ?_, hw.2.2.2.1, ?_, hw.2.2.2.2.2.1⟩
    · simpa only [CompatType, hto] using hw.2.2.1.symm
    · rw [Env.alphaAt_write_disjoint hwLoan hdisj]
      exact hwout
  · intro μ Α inside hside hf
    cases hf with
    | ifThenElse hv => cases hv
    | cyclicResBorrow hv hf =>
        cases hv
        cases hf with
        | symbolic hv | ifThenElse hv => cases hv
        | mutBorrow hv _ hs hc =>
            injection hv with hβ hp hc'
            rw [BC.LftVar.monadLift_inj] at hβ
            subst hβ hp hc'
            apply Forgettable.mutBorrow rfl
            · rw [hto]
              exact extSubtype_withExists_mono hs
                (by simp only [BC.ExtLftCtx.kill, BC.ExtLftCtx.ext, Finset.empty_inter,
                  Finset.empty_subset])
                (by simp only [BC.ExtLftCtx.kill, BC.ExtLftCtx.ext, Finset.disjoint_empty_right])
            · exact (transportForgettableBackward hD hwout houtVal hto
                hc.change_alpha_inside).change_alpha (fun _ _ => .inl rfl)
        | lit hv | var hv | tuple hv | box hv | adt hv | cons hv | consExists hv | struct hv
        | bot hv | shrBorrow hv | mutLoan hv | shrLoan hv | resLoan hv | resBorrow hv
        | fnPtr hv => cases hv
    | lit hv | var hv | tuple hv | box hv | adt hv | bot hv
    | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | mutLoan hv | cyclicMutLoan hv
    | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
    | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
    | cyclicResLoan hv | fnPtr hv => cases hv
  · intro he
    simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at he ⊢
    rw [BC.Value.Endable_mutBorrow] at he
    refine ⟨?_, Value.Endable.of_toBC hto ?_ hwout hinv.group he.2⟩
    · intro hd
      simpa only [HasType, hto] using he.1 hd
    · intro α ha
      change α ∈ (Γ.killSet Alpha).frozen at ha
      exact (Finset.mem_filter.mp ha).1
  · intro hn
    exact ⟨hn, houtNoHard hn⟩
  · intro hh _
    exact Value.NoHardPendingIn.hardCovered ⟨hh, houtNoHard hh⟩
  · intro hvar hf
    exact (hnoVar hvar).elim
  · exact .refl (by simp only [Value.toBC, hto])

end BorrowCheck.LLBCA

end
