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
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : Forgettable D Δ Γ μ Α Y inside (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    chainForget D Δ Γ μ Α Y inside (.mutLoan α (latestFuture τ_f τs)) := by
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
      subst hβ hτ
      exact ⟨hinner, hallow⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | shrLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

/-- Extended subtyping in a context whose bindable set is replaced by an equal one.

    Enlarging the bindable set is not sound in general: a bindable lifetime is forbidden, so
    e.g. `cons(&η u32) ≤ cons(&η u32)` (ExtSubtype-Refl in `Γ`) is not derivable in
    `Γ[exists := {η}]`, and a split into no component (a field-less constructor) needs an
    empty bindable set. The statement is therefore restricted to `X = Γ.exists`. -/
private theorem extSubtype_withExists_mono {Δ : BC.TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {X : Finset Lifetime} {a b : BC.Value}
    (h : BC.ExtSubtype D Δ Γ Α m a b) (hX : X = Γ.exists) :
    BC.ExtSubtype D Δ (Γ.withExists X) Α m a b := by
  subst hX
  exact h

/-- The local half of `preserve_dissolve`: the two writes preserve
    `bindingsWf`, `Endable` and `AnonDroppable`, and produce the two
    `EndWriteData` bundles that the invariant transports consume. -/
private theorem Env.ReorgInvariant.preserve_dissolve_local_dead {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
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
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₁) Ω₁)
    (htoRestored : restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true)
    (hrestoredEndable :
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).Endable D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hrestoredNoHard : restored.NoHardPendingIn (Γ.killSet Alpha))
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α_l restored else restored) Ω₂)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂)
    (hret : v_c.hiddenOf ≤ (ηr₁ : Multiset Lifetime))
    (hretSub : (ηr₁ : Multiset Lifetime).toFinset ⊆ v_c.hiddenOf.toFinset)
    (hrestoredM : restored.hiddenAdtM = v_c.hiddenAdtM)
    (hrestoredRet : restored.retained.toFinset ⊆ v_c.hiddenOf.toFinset) :
    (∀ p ∈ Ω₁.bindings,
      p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true) ∧
    Env.GiveBackLocalPreserves D Δ Γ Alpha Ω₂ ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₁).toBC
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).toBC ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (if vis then Value.fakeMutLoan α_l restored else restored).toBC
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).toBC := by
  have hborrowWf :=
    Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
  have hdeadWf : ∀ {Α : BC.LftSet},
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₁).WellFormed
        D Δ (Γ.killSet Alpha) Α true :=
    ⟨hborrowWf.1, .empty, hborrowWf.2.2.2.2.1, hborrowWf.2.2.2.2.2⟩
  have hdeadEnd :
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).Endable D Δ (Γ.killSet Alpha) →
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₁).Endable D Δ (Γ.killSet Alpha) := by
    intro hborrowEnd
    simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at hborrowEnd ⊢
    rw [BC.Value.Endable_mutBorrow] at hborrowEnd ⊢
    exact ⟨fun _ => hborrowEnd.1 hβPending, hborrowEnd.2⟩
  have hborrowBack :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₁).toBC
        (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.deadLe hborrowWf.2.1) (.refl rfl) (.refl rfl)
  have hborrowOrigin :
      BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₁).toBC
        (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).toBC := by
    simp only [Value.toBC]
    exact BCOriginStep.mutBorrow_ge (.deadLe hborrowWf.2.1) (BCOriginStep.refl rfl)
  have hborrowFrozen :
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).FrozenValue (Γ.killSet Alpha) →
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₁).FrozenValue (Γ.killSet Alpha) := by
    intro hfrozen
    simp only [Value.FrozenValue, Value.Frozen] at hfrozen
    exact (dissolveFrozenOpt_not_dead hfrozen.1 hborrowWf.2.1).elim
  have hbval := hinv.allValid.read hborrow
  have hdeadVal : (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₁).AllValidLifetimes Γ :=
    ⟨trivial, hbval.2.2.1, hbval.2.2.2.1, hbval.2.2.2.2.1, hbval.2.2.2.2.2.1⟩
  have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ :=
    EnvWrite.allValid hinv.allValid hborrow hdeadVal hwrite_b
  have hnewVal := hvalid₂.read hwrite_l.read_written
  have hrestoredVal : restored.AllValidLifetimes Γ := by
    cases vis with
    | true => exact hnewVal.2
    | false => exact hnewVal
  have hdeadGrows : Value.HiddenGrows (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₁) :=
    .of_retained (by simp only [Value.hiddenAdt])
      (by simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hret)
  have hnewBC_b : ∀ x ∈ (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₁).toBC.lifetimes,
      x ∈ (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).toBC.lifetimes ∨
        x ∉ (Γ.killSet Alpha).hidden :=
    Value.newBC_of_subset (by
      intro x hx
      simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · simp at hx
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx)
  have hleaf_b : Value.EndWriteLeaf D Δ (Γ.killSet Alpha)
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₁) :=
    Value.EndWriteLeaf.of_step hinv.wellFormed.declsWf (hborrowWf.weak hinv.wellFormed.declsWf)
      hdeadGrows.le
      (by
        simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Value.own, Finset.empty_val,
          zero_add, Multiset.coe_toList]
        refine Multiset.le_iff_count.mpr fun x => ?_
        simp only [Multiset.count_sub, Multiset.count_add]
        omega)
      (by
        -- TODO(exadt-w3): CMB → DMB under own-list typing (Q2). A cyclic mutable borrow now has
        -- a structural rule (HasType-CyclicMutableBorrow), so `Value.EndWriteLeaf.of_step` does
        -- not apply; needed: a dedicated leaf as `Value.EndWriteLeaf.mutBorrow_deadMutBorrow`,
        -- turning HasType-CyclicMutableBorrow into HasType-Tail over HasType-Exact of the dead
        -- borrow along its chain, funded by `Y₂ ⊆ hidden(v_c) ≤ ηr₁`.
        sorry)
      (hinv.read_hiddenOf_live hhid hborrow) hborrowOrigin hnewBC_b
      (fun _ _ => .deadMutBorrow rfl (fun _ h => by cases h))
  have hlocal₁ :=
    hwrite_b.endWrite_preserves hinv.wellFormed.declsWf
      hinv.wellFormed.bindingsWf
      hinv.endable
      hinv.anonDroppable
      hborrow hdeadWf (fun _ => Forgettable.deadMutBorrow_of_ext)
      hdeadEnd (fun _ => trivial)
      (fun _ _ => Value.NoHardPendingIn.hardCovered trivial) hborrowFrozen hborrowBack
      hborrowOrigin
      hinv.allValid hdeadVal
      (.of_retained (by simp only [Value.hiddenAdt])
        (by simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hret))
      (Value.fresh_of_hiddenAdt_eq_empty (by simp only [Value.hiddenAdt]))
      (Value.newBC_of_subset (by
        intro x hx
        simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
        rcases hx with (hx | hx) | hx
        · simp at hx
        · exact Or.inl (Or.inr hx)
        · exact Or.inr hx))
      (hinv.hiddenOf_live hhid) hleaf_b
      (EnvRead.growAlong_of_distinct hborrow hwrite_b hinv.hiddenInv.hiddenDistinct
        (by simp only [Value.hiddenAdtM]; exact Multiset.zero_le _) hdeadGrows.le)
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
  have hrestoredHid : restored.HiddenDistinct ∧
      ∀ x ∈ restored.hiddenAdt, x ∉ Ω₁.hiddenAdt := by
    have hcur : v_c.HiddenDistinct :=
      (hinv.hiddenInv.hiddenDistinct.read hborrow).read (.cyclicMutBorrow rfl rfl (.base rfl rfl))
    refine ⟨by
      show restored.hiddenAdtM.Nodup
      rw [hrestoredM]
      exact hcur, fun x hx => ?_⟩
    have hxc : x ∈ v_c.hiddenAdt := by
      rw [← Value.mem_hiddenAdtM, ← hrestoredM, Value.mem_hiddenAdtM]
      exact hx
    exact hwrite_b.notMem_hiddenAdt_of_replaced hinv.hiddenInv.hiddenDistinct hborrow
      (by simpa only [Value.hiddenAdt] using hxc) (by simp only [Value.hiddenAdt]; simp)
  have hrestoredHidden : ∀ a ∈ restored.hiddenOf, a ∈ (Γ.killSet Alpha).hidden :=
    Value.hiddenOf_mem_of_hiddenAdtM_eq hrestoredM
      (fun _ ha => Multiset.mem_toFinset.mp (hrestoredRet (Multiset.mem_toFinset.mpr ha)))
      (Read.hiddenOf_mem (fun _ ha => hinv.read_hiddenOf_live hhid hborrow
        (Multiset.mem_toFinset.mpr ha)) (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
  have hloanForget : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool},
      ForgetSide Γ Alpha Y'.toFinset (Ω₁.alphaAt (Γ.killSet Alpha) π_l) Α'
        (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs) →
      LftMultiset.ShiftLe Y Y' (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).hiddenOf
        (if vis then Value.fakeMutLoan α_l restored else restored).hiddenOf →
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).hiddenOf ≤ Y →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside
        (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs) →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y' inside
        (if vis then Value.fakeMutLoan α_l restored else restored) := by
    intro μ Α' Y Y' inside hside hsh _ hf
    have _hcf := Forgettable.cyclicMutLoan_inv hf
    /- TODO(exadt-w3): invert `chain_forget` of `mutLoan α_l latest(τ_f, τ⃗)` (`_hcf`) at a
       mutable-loan head: the BC forgettability of the future type `latest(τ_f, τ⃗)` itself (not
       of the chain's target) and the guard of ExtForgettable-MutableLoan.
       Deferred until w4's `HasTypeY.forgetA` / `ChainTransportW` (TransportHasTypeForget.lean) is
       complete: the restored value's forgettability is to come from a `chain_forget` of its image
       through them. -/
    obtain ⟨hbcInner, hallow⟩ :
        BC.ExtForgettable D Δ.toBC (BC.ExtLftCtx.ext (Γ.killSet Alpha)) μ Α' inside
            (latestFuture τ_f τs) ∧
          (inside = true ∨ BC.LftDead (BC.ExtLftCtx.ext (Γ.killSet Alpha)).ctx α_l) :=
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
      · exact hfrozen.elim
      · rw [halpha] at hretarget
        exact transportForgettableBackward_budget hinv.wellFormed.declsWf
          (hrestoredWf.change_alpha_core (.of_kept hretarget)) hY hrestoredHid.1
          hrestoredHidden htoRestored hbcInner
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
  have hloanOrigin :
      BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅
        (if vis then Value.fakeMutLoan α_l restored else restored).toBC
        (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).toBC := by
    cases vis with
    | true =>
        show BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅ (Value.fakeMutLoan α_l restored).toBC _
        simp only [Value.toBC]
        rw [htoRestored]
        exact BCOriginStep.refl rfl
    | false =>
        show BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅ restored.toBC _
        simp only [Value.toBC]
        rw [htoRestored]
        exact BCOriginStep.refl rfl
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
  have hleaf_l : Value.EndWriteLeaf D Δ (Γ.killSet Alpha) (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs)
      (if vis then Value.fakeMutLoan α_l restored else restored) := by
    /- TODO(exadt-w3): the leaf obligations of ReorgEnd-CyclicMutableBorrow's give-back, in a
       context `Γ'` with `LeafCtx`: a positional typing of the cyclic loan
       `CML(ℓ, Α_c, α_l, τ_f, τ⃗)` (HasType-Exact / -Tail / -Bot) gives one of the restored value
       (`FML(α_l, v)` if visible, `v` otherwise) at the funding raised by `hidden(v)` (whose image
       `latest(τ_f, τ⃗)` is the loan's future, along the BC-origin step `hloanOrigin`); and the
       cyclic loan's forgettability gives the restored value's, as `hloanForget` does in
       `ext(kill(Γ, Α))`.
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
        exact hfakeWf) (fun hs hsh hc _ hf => hloanForget hs hsh hc hf) hfakeEnd hfakeNoHard hfakeCovered hloanFrozen hloanBack
        hloanOrigin
      hvalid₁ hnewVal
      (.of_noHidden (by simp only [Value.hiddenAdt]) (by simp only [Value.retained]))
      (fun x hx hΩ => by
        cases vis with
        | true =>
            exact absurd hΩ (hrestoredHid.2 x
              (by simpa only [↓reduceIte, Value.hiddenAdt] using hx))
        | false =>
            exact absurd hΩ (hrestoredHid.2 x (by simpa only [Bool.false_eq_true, ↓reduceIte] using hx)))
      (Value.newBC_of_subset (by
        cases vis with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, htoRestored]
            exact subset_rfl
        | true =>
            simp only [↓reduceIte, Value.toBC, htoRestored]
            exact subset_rfl))
      (hwrite_b.hiddenOf_subset_of_le hborrow (hinv.hiddenOf_live hhid) (by
        simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Finset.empty_val,
          zero_add] using hretSub)) hleaf_l
      (EnvRead.growAlong_of_envDistinct hloan₁ hwrite_l hΩ₁D hΩ₂D
        (by simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Finset.empty_val, add_zero]
            exact Multiset.zero_le _))
  exact ⟨hlocal₁.bindingsWf,
    ⟨hlocal₂.bindingsWf, hlocal₂.endable, hlocal₂.anonDroppable⟩,
    hborrowBack, hloanBack⟩

private theorem Env.ReorgInvariant.preserve_dissolve_local {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α_l β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c restored : Value}
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hβPending : β = none ∨ ∃ b ∈ Alpha, β = some b)
    (hwrite_b : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₃) Ω₁)
    (htoRestored : restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true)
    (hrestoredEndable :
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).Endable D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hrestoredNoHard : restored.NoHardPendingIn (Γ.killSet Alpha))
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α_l restored else restored) Ω₂)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂)
    (hret : v_c.hiddenOf ≤ (ηr₃ : Multiset Lifetime))
    (hretSub : (ηr₃ : Multiset Lifetime).toFinset ⊆ v_c.hiddenOf.toFinset)
    (hrestoredM : restored.hiddenAdtM = v_c.hiddenAdtM)
    (hrestoredRet : restored.retained.toFinset ⊆ v_c.hiddenOf.toFinset) :
    (∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true) ∧
    Env.GiveBackLocalPreserves D Δ Γ Alpha Ω₂ ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₃).toBC
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).toBC ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (if vis then Value.fakeMutLoan α_l restored else restored).toBC
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).toBC := by
  have hdead : BC.LftDead (Γ.killSet Alpha) β := by
    rcases hβPending with rfl | ⟨b, hb, rfl⟩
    · exact .empty
    · exact BC.LftCtx.dead_killSet hb
  exact hinv.preserve_dissolve_local_dead hhid hborrow hloan hdisj hdead
    hwrite_b htoRestored hrestoredWf hrestoredEndable hrestoredNoHard hwrite_l hvalid₂ hret hretSub
    hrestoredM hrestoredRet

/-- **W6** — `Env.ReorgInvariant` and `NoHardShrBorrow` survive one
    `ReorgEnd-CyclicMutableBorrow` step. -/
theorem Env.ReorgInvariant.preserve_dissolve {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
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
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v_c.hiddenOf.toList) Ω₁)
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
    (hend₂ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₂.toBC Ω'_r)
    (hrestoredRet : restored.retained.toFinset ⊆ v_c.hiddenOf.toFinset) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω₂ ∧
      Ω₂.NoHardShrBorrow (Γ.killSet Alpha) := by
  have hborrowWf :=
    Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
  have hβPending : BC.LftDead (Γ.killSet Alpha) β := hborrowWf.2.1
  obtain ⟨hbindings₁, hlocal₂, hdata_b, hdata_l⟩ :=
    hinv.preserve_dissolve_local_dead hhid hborrow hloan hdisj hβPending
      hwrite_b htoRestored hrestoredWf hrestoredEndable hrestoredNoHard hwrite_l hvalid₂
      (Multiset.coe_toList _).symm.le (by rw [Multiset.coe_toList])
      hsequence.hiddenAdtM_eq hrestoredRet
  have hnewVal₂ := hvalid₂.read hwrite_l.read_written
  have hrestoredVal₂ : restored.AllValidLifetimes Γ := by
    cases vis with
    | true => exact hnewVal₂.2
    | false => exact hnewVal₂
  have hcorr :=
    Env.DissolveCorrEnv.dissolve hinv.wellFormed
      hborrow hloan hdisj hwrite_b hwrite_l hlinks
  /- The dissolve moves the hidden lists of `v_c` (the cyclic mutable borrow's retained
     value, whose hidden lists become retained ones) to the restored value, which has the
     same (`subtypedValSequence.hiddenAdtM_eq`): the ADT hidden lists of `Ω₂` are those of
     `Ω`, pairwise distinct by E1. -/
  have hnodup₂ : Ω₂.hiddenAdtM.Nodup := by
    have hloanW : EnvRead Ω₁ π_l (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs) :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    have h₁ := hwrite_b.hiddenAdtM_add hborrow
    have h₂ := hwrite_l.hiddenAdtM_add hloanW
    have hnew : (if vis then Value.fakeMutLoan α_l restored else restored).hiddenAdtM =
        v_c.hiddenAdtM := by
      rw [← hsequence.hiddenAdtM_eq]
      cases vis with
      | false => rfl
      | true => simp only [↓reduceIte, Value.hiddenAdtM]
    simp only [Value.hiddenAdtM, add_zero] at h₁ h₂
    rw [hnew] at h₂
    have heq : Ω₂.hiddenAdtM = Ω.hiddenAdtM := by
      rw [h₂, h₁]
    rw [heq]
    exact hinv.hiddenInv.hiddenDistinct.nodup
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
    (fun q hq => (hinv.wellFormed.bindingsWf q hq).weak hinv.wellFormed.declsWf)
    (fun q hq => (hbindings₁ q hq).weak hinv.wellFormed.declsWf)
    hinv.wellFormed.declsWf
  have hcontents : Ω₂.CyclicContents D Δ (Γ.killSet Alpha) := by
    -- TODO(exadt-w3): the content conjuncts of `Env.WellFormed` (P-SHV) after dissolving a cyclic mutable pair (its loan is replaced by the restored value):
    -- a retained value (of a cyclic mutable borrow / cyclic reserved loan) containing a written
    -- place is rewritten, and its typing at the loan's base future type / borrow's promised type
    -- needs a typing transport along the writes (as `Env.RootEndTransform.cmbContent`).
    sorry
  have hreservedPairs := hreserved.reservedPairs hinv.wellFormed.reservedPairs hcontents.2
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
    cmbContent := hcontents.1
    crlContent := hcontents.2
    mlToMb := Env.dissolve_mlToMb hinv.wellFormed
      hborrow hloan hdisj hwrite_b hwrite_l hlinks
    mbToMl := Env.dissolve_mbToMl hinv.wellFormed
      hborrow hloan hdisj hwrite_b hwrite_l hlinks
    cmlToCmb := Env.dissolve_cmlToCmb hinv.wellFormed.declsWf
      hinv.wellFormed hbindings₁ hlocal₂.bindingsWf
      hborrow hloan hdisj hwrite_b hdata_b hwrite_l hdata_l hlinks
      (Multiset.coe_toList _).symm.le
    cmbToCml := Env.dissolve_cmbToCml hinv.wellFormed.declsWf
      hinv.wellFormed hbindings₁ hlocal₂.bindingsWf
      hborrow hloan hdisj hwrite_b hdata_b hwrite_l hdata_l hlinks
      (Multiset.coe_toList _).symm.le
    loanUnique := Env.dissolve_loanUnique hinv.wellFormed
      Finset.Subset.rfl hborrow hdisj hwrite_b hwrite_l hlinks
      htargetSharedUnique
    borrowUnique := Env.dissolve_borrowUnique hinv.wellFormed
      hborrow hdisj hwrite_b hwrite_l hlinks
    sbToSl := Env.dissolve_sbToSl hinv.wellFormed hcorr hloan hdata hinv.allValid
      hrestoredVal₂ hnodup₂ hshrLive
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
      have hloanW : EnvRead Ω₁ π_l (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs) :=
        (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
      have hcurSub : v_c.hiddenOf.toFinset ⊆ Γ.hidden := by
        have h := hborrow.hiddenOf_subset.trans hinv.hiddenInv.hiddenSub
        simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using h
      have hnewL : (if vis then Value.fakeMutLoan α_l restored else restored).hiddenOf =
          restored.hiddenOf := by
        cases vis with
        | false => rfl
        | true => simp only [↓reduceIte, Value.hiddenOf, Value.hiddenAdt, Value.retained]
      have hsub : Ω₂.hiddenOf.toFinset ⊆ Γ.hidden := by
        refine hwrite_b.hiddenOf_toFinset_subset₂ hborrow hwrite_l hloanW
          hinv.hiddenInv.hiddenSub ?_ ?_
        case refine_1 =>
          intro x hx
          simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Finset.empty_val,
            zero_add, Multiset.coe_toList] at hx
          exact hcurSub hx
        case refine_2 =>
          rw [hnewL]
          exact (hsequence.hiddenOf_toFinset_subset hrestoredRet).trans hcurSub
      have hrest : Env.CyclicSetsCoveredAt (Γ.killSet Alpha) Ω₂ ∧ Ω₂.TransportHiddenFree := by
        -- TODO(exadt-w3): the cyclic-set coverage and the transport hidden-freeness after
        -- ReorgEnd-CyclicMutableBorrow (dissolving a cyclic pair): the retained value moves from
        -- `π_b ++ [cycle]` to the loan's position `π_l`, subtyped to the loan's future views. The
        -- subtyped interior is handled by `Env.HeadReadsBackFree` (HiddenInvSubtype) given the BC
        -- side of the restoration; not handled: the pairs whose content encloses `π_l` gain
        -- `hidden_adt(v_c)` in their content, which their views / content image must avoid (no
        -- invariant gives it), and the moved anchors (`Α_c` ↦ the loan's index) need covers live
        -- in `toBC(Γ)` (WF gives liveness only).
        exact sorry
      exact ⟨hsub, Env.HiddenListsDistinct.of_nodup hnodup₂, hrest.1, hrest.2,
            (by
              have hvc : v_c.HiddenRBs (Γ.killSet Alpha) :=
                (hinv.hiddenInv.hiddenRBs.read hborrow).of_read
                  (.cyclicMutBorrow rfl rfl (.base rfl rfl))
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
              have hres : restored.HiddenRBs (Γ.killSet Alpha) := hsequence.hiddenRBs hvc hresOk hresOkβ
              have hnewL : (if vis then Value.fakeMutLoan α_l restored else restored).HiddenRBs
                  (Γ.killSet Alpha) := by
                cases vis with
                | false => exact hres
                | true => exact Value.HiddenRBs.fakeMutLoan hres
              exact (hinv.hiddenInv.hiddenRBs.write Value.HiddenRBs.deadMutBorrow hwrite_b).write
                hnewL hwrite_l),
            -- TODO(exadt-w3): `ReorgHiddenInv.futureViews` after a dissolve: needs the restoration tracking
            -- (restored reserved borrows against the views).
            sorry⟩)⟩,
    hnosb₂⟩

/-- Local binding preservation for the two real reserved-resolution writes.
    Closed source payloads rule out a disjoint resolution beneath a Var. -/
theorem Env.ReorgInvariant.preserve_cyclicResBorrow_local {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value}
    {current out : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hto : out.toBC = latestFuture p ts_b)
    (hwout : out.WellFormed D Δ (Γ.killSet Alpha)
      (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b)) true)
    (hwLoan : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b_0 f_b out) Ω₂)
    (hnoVar : PathElem.var ∉ π_b.projs)
    (houtNoHard : BC.LftLive (Γ.killSet Alpha) β₀ → out.NoHardPendingIn (Γ.killSet Alpha))
    (houtVal : out.AllValidLifetimes Γ)
    (hgrowLoan : Value.HiddenGrows (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current)
      (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList))
    (houtM : out.hiddenAdtM = current.hiddenAdtM) :
    Env.EndWritePreserves D Δ Γ Alpha Ω₂ true := by
  classical
  have hD := hinv.wellFormed.declsWf
  have hlLoan := hinv.allValid.read hloan
  have hlBorrow := hinv.allValid.read hborrow
  have hlNewLoan : (Value.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l)
      current.hiddenOf.toList).AllValidLifetimes Γ := by
    simpa only [Value.AllValidLifetimes] using
      (show (Value.mutLoan vis ℓ β₀ β_l f_l ts_l).AllValidLifetimes Γ from
        ⟨hlLoan.1, hlLoan.2.1, hlLoan.2.2.2.2.1, hlLoan.2.2.2.2.2⟩)
  have hlNewBorrow : (Value.mutBorrow ℓ β₀ β_b f_b_0 f_b out).AllValidLifetimes Γ :=
    ⟨hlBorrow.1, hlBorrow.2.1, hlBorrow.2.2.2.1, hlBorrow.2.2.2.2.1, houtVal⟩
  have hl₁ : Env.AllValidLifetimes Γ Ω₁ := hwLoan.allValid hinv.allValid hloan hlNewLoan
  have hleafLoan : Value.EndWriteLeaf D Δ (Γ.killSet Alpha)
      (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current)
      (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) := by
    obtain ⟨_, hwfL⟩ := hinv.wellFormed.wellFormed_read hloan
    refine Value.EndWriteLeaf.of_step hD (hwfL.weak hD) hgrowLoan.le ?_ trivial
      (hinv.read_hiddenOf_live hhid hloan) ?_ ?_ ?_
    · simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Value.own, Multiset.coe_toList]
      refine Multiset.le_iff_count.mpr fun x => ?_
      simp only [Multiset.count_sub, Multiset.count_add]
      omega
    · cases vis with
      | false => exact BCOriginStep.refl (by simp only [Value.toBC])
      | true => exact BCOriginStep.refl (by simp only [Value.toBC]; rfl)
    · refine Value.newBC_of_subset ?_
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact subset_rfl
      | true =>
          simp only [Value.toBC]
          exact subset_rfl
    · intro Γ' μ Α Y U inside _ hf
      cases hf with
      | cyclicResLoan hv hcf =>
          cases hv
          exact .ghost rfl (.mutLoan rfl hcf)
      | lit hv | var hv | tuple hv | box hv | adt hv | bot hv
      | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | mutLoan hv | cyclicMutLoan hv
      | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResBorrow hv | fnPtr hv | ghost hv | ifThenElse hv => cases hv
  have hlocal₁ : Env.EndWritePreserves D Δ Γ Alpha Ω₁ true := by
    refine EnvWrite.endWrite_preserves_transport_side hD hinv.wellFormed.bindingsWf
      hinv.endable hinv.anonDroppable hloan hwLoan ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hinv.allValid
      hlNewLoan hgrowLoan (Value.fresh_of_hiddenAdt_eq_empty (by simp only [Value.hiddenAdt]))
      (Value.newBC_of_subset (by
        cases vis with
        | false =>
            simp only [Value.toBC]
            exact subset_rfl
        | true =>
            simp only [Value.toBC]
            exact subset_rfl))
      (hinv.hiddenOf_live hhid) hleafLoan
      (EnvRead.growAlong_of_distinct hloan hwLoan hinv.hiddenInv.hiddenDistinct
        (by simp only [Value.hiddenAdtM]; exact Multiset.zero_le _) hgrowLoan.le)
    · intro mode hm hw
      exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2⟩
    · intro μ Α Y Y' inside hside hsh _ _ hf
      cases hf with
      | ifThenElse hv => cases hv
      | cyclicResLoan hv hf =>
          cases hv
          exact .ghost rfl (.mutLoan rfl (hf.mono_budget (hsh.mono hgrowLoan.le)))
      | lit hv | var hv | tuple hv | box hv | adt hv | bot hv
      | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | mutLoan hv | cyclicMutLoan hv
      | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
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
    · cases vis with
      | false => exact BCOriginStep.refl (by simp only [Value.toBC])
      | true => exact BCOriginStep.refl (by simp only [Value.toBC]; rfl)
  have hrBorrow := (EnvWrite.read_disjoint hwLoan hdisj).mpr hborrow
  have houtHid : out.HiddenDistinct ∧ ∀ x ∈ out.hiddenAdt, x ∉ Ω₁.hiddenAdt := by
    have hcur : current.HiddenDistinct :=
      (hinv.hiddenInv.hiddenDistinct.read hloan).read (.cyclicResLoan rfl rfl (.base rfl rfl))
    refine ⟨by
      show out.hiddenAdtM.Nodup
      rw [houtM]
      exact hcur, fun x hx => ?_⟩
    have hxc : x ∈ current.hiddenAdt := by
      rw [← Value.mem_hiddenAdtM, ← houtM, Value.mem_hiddenAdtM]
      exact hx
    exact hwLoan.notMem_hiddenAdt_of_replaced hinv.hiddenInv.hiddenDistinct hloan
      (by simpa only [Value.hiddenAdt] using hxc) (by simp only [Value.hiddenAdt]; simp)
  have hΩ₁D : Ω₁.HiddenListsDistinct :=
    hwLoan.hiddenListsDistinct hloan hinv.hiddenInv.hiddenDistinct
      (by simp only [Value.hiddenAdtM]; exact Multiset.zero_le _)
  have hΩ₂D : Ω₂.HiddenListsDistinct :=
    EnvWrite.hiddenListsDistinct₂ hwLoan hloan hwBorrow hrBorrow hinv.hiddenInv.hiddenDistinct
      (by simp only [Value.hiddenAdtM, houtM, zero_add, add_zero, le_refl])
  have hleafBorrow : Value.EndWriteLeaf D Δ (Γ.killSet Alpha)
      (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b) (.mutBorrow ℓ β₀ β_b f_b_0 f_b out) := by
    /- The written value has the cyclic reserved borrow's image, so the positional typings
       follow from `Value.EndWriteLeaf.of_step` (HasType-Exact funded by `hidden(out)`). -/
    obtain ⟨_, hwfB⟩ := hinv.wellFormed.wellFormed_read hborrow
    have h0 : (Value.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b).hiddenOf = 0 := by
      simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
    refine Value.EndWriteLeaf.of_step hD (hwfB.weak hD) (by rw [h0]; exact Multiset.zero_le _)
      (by
        rw [h0]
        simp only [Value.own, Multiset.coe_nil, tsub_zero, zero_add]
        exact le_rfl)
      trivial (by rw [h0]; simp) (BCOriginStep.refl (by simp only [Value.toBC, hto]))
      (Value.newBC_of_subset (by
        simp only [Value.toBC, hto]
        exact subset_rfl)) ?_
    intro Γ' μ Α Y U inside _ hf
    cases hf with
    | cyclicResBorrow hv hcf =>
        cases hv
        /- TODO(exadt-w3): Forgettable-MutableBorrow of `MB(ℓ, β₀, β_b, τ_(f,0), τ_f, out)` in the
           leaf context `Γ'` (consuming hidden lifetimes of `kill(Γ, Α)`), at the budget raised by
           `hidden(out)`, from `hcf`, the `chain_forget` of the image
           `mutBorrow β_b τ_f latest(τ_p, τ⃗)`: invert the chain at the mutable-borrow head and
           transport the content's forgettability back to `out` (`ChainTransportA.mutBorrow`,
           TransportChainForgetA.lean). Deferred until w4's `ChainTransportA` covers every value
           form and leaf contexts. -/
        exact (fun _ => sorry) hcf
    | lit hv | var hv | tuple hv | box hv | adt hv | bot hv
    | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | mutLoan hv | cyclicMutLoan hv
    | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
    | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
    | cyclicResLoan hv | fnPtr hv | ghost hv | ifThenElse hv => cases hv
  refine EnvWrite.endWrite_preserves_transport_var hD hlocal₁.bindingsWf
    hlocal₁.endable hlocal₁.anonDroppable hrBorrow hwBorrow ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl₁ hlNewBorrow
    (.of_noHidden (by simp only [Value.hiddenAdt]) (by simp only [Value.retained]))
    (fun x hx hΩ => absurd hΩ (houtHid.2 x (by simpa only [Value.hiddenAdt] using hx)))
    (Value.newBC_of_subset (by
      simp only [Value.toBC, hto]
      exact subset_rfl))
    (hwLoan.hiddenOf_subset_of_le hloan (hinv.hiddenOf_live hhid) (by
      intro x hx
      simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Finset.empty_val, zero_add,
        Multiset.coe_toList, Multiset.mem_toFinset] at hx ⊢
      exact hx)) hleafBorrow
    (EnvRead.growAlong_of_envDistinct hrBorrow hwBorrow hΩ₁D hΩ₂D
      (by simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Finset.empty_val, add_zero]
          exact Multiset.zero_le _))
  · intro mode hm hw
    obtain rfl := hm rfl
    refine ⟨hw.1, ?_, hw.2.2.2.1, ?_, hw.2.2.2.2.2.1⟩
    · simpa only [CompatType, hto] using hw.2.2.1.symm
    · rw [Env.alphaAt_write_disjoint hwLoan hdisj]
      exact hwout
  · intro μ Α Y Y' inside hside hsh _ _ hf
    cases hf with
    | ifThenElse hv => cases hv
    | cyclicResBorrow hv hf =>
        cases hv
        /- TODO(exadt-w3): Forgettable-MutableBorrow of the resolved borrow from the leaf premise
           `chain_forget` of `mutBorrow β_b f_b latest(p, τ⃗)`: invert the chain at a mutable-borrow
           head (ExtForgettable-MutableBorrow after the chain: the typing of the current type in
           `kill(Γ, β)` and the forgettability of the current), then rebuild with
           `Chain.of_ext` and `transportForgettableBackward_budget` for `out`. -/
        exact (fun _ => sorry) hf
    | lit hv | var hv | tuple hv | box hv | adt hv | bot hv
    | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | mutLoan hv | cyclicMutLoan hv
    | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
    | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
    | cyclicResLoan hv | fnPtr hv | ghost hv => cases hv
  · intro he
    simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at he ⊢
    rw [BC.Value.Endable_mutBorrow] at he
    refine ⟨?_, Value.Endable.of_toBC hto ?_ (fun hγ => (Γ.killSet Alpha).hiddenLive hγ) hwout
      hinv.group he.2⟩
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
  · exact BCOriginStep.refl (by simp only [Value.toBC, hto])

end BorrowCheck.LLBCA

end
