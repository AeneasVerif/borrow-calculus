module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupProvenance

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformDissolveShared
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveGiveBack
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

/-! # Invariant preservation across `ReorgEnd-CyclicMutableBorrow`

`Env.ReorgInvariant.preserve_dissolve` is to the dissolve what
`Env.ReorgInvariant.preserve_giveBack_dead` (`PreserveGiveBack.lean`) is to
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
    {Γ : BC.LftCtx} {α : Option Lifetime}
    (hfrozen : BC.LftFrozenOpt Γ α)
    (hdead : BC.LftDead Γ α) : False := by
  cases α with
  | none => exact hfrozen
  | some α =>
      exact hdead.not_live (Γ.frozenLive hfrozen)

/-- Inversion of `Forgettable-CyclicMutableLoan`. -/
private theorem Forgettable.cyclicMutLoan_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : Forgettable D Δ Γ Α inside (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    BC.Forgettable D Δ.toBC Γ Α inside (.mutLoan α (latestFuture τ_f τs)) := by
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
  | _ => simp_all

/-- A write keeps the validity of an environment, once the context is extended by the hidden
    lifetimes of the source environment (the write may drop hidden lists). -/
private theorem EnvWrite.allValid_extendHidden {Γv : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {new : Value} (hval : Env.AllValidLifetimes Γv Ω)
    (hnew : new.AllValidLifetimes (Γv.extend Ω.hidden [])) (hw : EnvWrite Ω π new Ω') :
    Env.AllValidLifetimes (Γv.extend Ω.hidden []) Ω' := by
  cases hw with
  | @base root out hl hwv hΩ =>
      subst hΩ
      obtain ⟨⟨b, r⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hl
      simp only at hv
      subst hv
      have hmono : ∀ {v : Value}, v.AllValidLifetimes (Γv.extend Ω.hidden []) →
          v.AllValidLifetimes ((Γv.extend Ω.hidden []).extend (Ω.update π.pos out).hidden []) :=
        fun h => Value.AllValidLifetimes.monoLive (fun _ ha => BC.LftCtx.live_extend_nil ha) h
      intro p hp
      rw [Env.bindings_update _ _ _ hget] at hp
      rcases List.mem_or_eq_of_mem_set hp with hp | rfl
      · exact Value.AllValidLifetimes.hctx_iff.mpr <| hmono (Value.AllValidLifetimes.hctx_iff.mp (hval p hp))
      · exact Value.AllValidLifetimes.hctx_iff.mpr <| hmono
          ((Value.AllValidLifetimes.hctx_iff.mp (hval _ (List.mem_of_getElem? hget))).write hwv hnew)

/-- The local half of `preserve_dissolve`, decided in a context `Ξ` (in the phase,
    `kill(Γ, Α) ∪ {hidden(Ω), ∅}`): the well-formedness of the bindings after each of the two
    writes, and the BC subtypings of the written values. -/
private theorem Env.preserve_dissolve_local_dead {Δ : TyVarCtx}
    {Ξ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    (hD : D.WellFormed)
    (hbindings : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Ξ ∅ true)
    (hall : Env.EndableOrNoHard D Δ Ξ Ξ Ω) (hdrop : Env.AnonDroppable D Δ Ξ Ω)
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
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
    (htoRestored : restored.toBC = latestFuture τ_f τs)
    (hrestoredWf : restored.WellFormed D Δ Ξ (Ω.alphaAt Ξ π_l) true)
    (hrestoredHL : restored.HiddenLive Ξ) (hrestoredAD : restored.AnchorsDead Ξ)
    (hrestoredEndable :
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).Endable D Δ Ξ → restored.Endable D Δ Ξ)
    (hrestoredNoHard : restored.NoHardPendingIn Ξ)
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α_l restored else restored) Ω₂)
    (hnewVal : (if vis then Value.fakeMutLoan α_l restored else restored).AllValidLifetimes
      (Γv.extend Ω.hidden []))
    (hhidΞ : ∀ x ∈ Ω.hidden, x ∈ Ξ.live) :
    (∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ Ξ ∅ true) ∧
    (∀ p ∈ Ω₂.bindings, p.2.WellFormed D Δ Ξ ∅ true) ∧
    Env.EndableOrNoHard D Δ Ξ Ξ Ω₂ ∧ Env.AnonDroppable D Δ Ξ Ω₂ ∧
    BC.Subtype D Δ.toBC Ξ ∅
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).toBC
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).toBC ∧
    BC.Subtype D Δ.toBC Ξ ∅
      (if vis then Value.fakeMutLoan α_l restored else restored).toBC
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).toBC := by
  have hk0 : Ξ.killSet ∅ = Ξ := BC.LftCtx.killSet_empty Ξ
  have hborrowWf := Env.wellFormed_read_at hbindings hborrow hD
  have hβPending : BC.LftDead Ξ β := hborrowWf.2.1
  have hdeadWf : ∀ {Α : BC.LftSet},
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).WellFormed D Δ Ξ Α true :=
    ⟨hborrowWf.1, .empty, hborrowWf.2.2.2.2.1, hborrowWf.2.2.2.2.2⟩
  have hdeadEnd :
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).Endable D Δ Ξ →
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).Endable D Δ Ξ := by
    intro hborrowEnd
    simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at hborrowEnd ⊢
    rw [BC.Value.Endable_mutBorrow] at hborrowEnd ⊢
    exact ⟨fun _ => hborrowEnd.1 hβPending, hborrowEnd.2⟩
  have hborrowBack :
      BC.Subtype D Δ.toBC Ξ ∅
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).toBC
        (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.deadLe hβPending) (.refl rfl) (.refl rfl)
  have hborrowFrozen :
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).Frozen Ξ →
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).Frozen Ξ := by
    intro hfrozen
    simp only [Value.Frozen] at hfrozen
    exact (dissolveFrozenOpt_not_dead hfrozen.1 hβPending).elim
  have hbval := hval.read hborrow
  have hdeadVal : (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).AllValidLifetimes
      (Γv.extend Ω.hidden []) :=
    ⟨trivial, hbval.2.2.1, hbval.2.2.2.1, hbval.2.2.2.2.1, hbval.2.2.2.2.2.1⟩
  have hdeadNoHard : (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).NoHardPendingIn Ξ := trivial
  have hpres₁ := hwrite_b.endWrite_preserves_transport_side (Γ := Ξ) (Alpha := ∅) (Γh := Ξ) hD
      (EndFieldCtx.self _) (by rw [hk0]; exact hbindings) (by rw [hk0]; exact hall)
      (by rw [hk0]; exact hdrop) hborrow
      (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        rw [hk0]
        exact fun _ => hdeadWf)
      (fun {_} hΓe {_} {_} _ hf => hΓe.liftForget (allowDead := true) hD
        (by rw [hk0]; exact hdeadWf (Α := ∅)) hdeadVal hborrowWf
        (by rw [hk0]; exact hborrowBack) (fun _ h => by simp [Value.hidden] at h)
        (by simp [Value.AnchorsDead]) hf)
      (by rw [hk0]; exact hdeadEnd) (fun _ => hdeadNoHard)
      (fun _ _ => hdeadNoHard.hardCovered) hborrowBack (fun h _ => (h trivial).elim)
      (by rw [hk0]; exact hborrowFrozen)
      (fun hΓe => (by rw [hk0]; exact hborrowBack :
        BC.Subtype D Δ.toBC (Ξ.killSet ∅) ∅ _ _).mono hΓe.ctxLe) hval hdeadVal
      (by rw [hk0]; exact hhidΞ)
  have hbindings₁ : ∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ Ξ ∅ true := by
    have h := hpres₁.bindingsWf
    rwa [hk0] at h
  have hall₁ : Env.EndableOrNoHard D Δ Ξ Ξ Ω₁ := by
    have h : Env.EndableOrNoHard D Δ (Ξ.killSet ∅) Ξ Ω₁ := fun {_} {_} hm => hpres₁.endable hm
    rwa [hk0] at h
  have hdrop₁ : Env.AnonDroppable D Δ Ξ Ω₁ := by
    have h : Env.AnonDroppable D Δ (Ξ.killSet ∅) Ω₁ :=
      fun {_} {_} hm hb => hpres₁.anonDroppable hm hb
    rwa [hk0] at h
  have hloan₁ : EnvRead Ω₁ π_l (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs) :=
    (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
  /- The borrow write is at a path disjoint from the loan's, so it does not move
     the loan position's descent index. -/
  have halpha : Ω₁.alphaAt Ξ π_l = Ω.alphaAt Ξ π_l :=
    Env.alphaAt_write_disjoint hwrite_b hdisj.symm
  have hrestoredVal : restored.AllValidLifetimes (Γv.extend Ω.hidden []) := by
    cases vis with
    | true => exact hnewVal.2
    | false => exact hnewVal
  have hvalid₁ : Env.AllValidLifetimes (Γv.extend Ω.hidden []) Ω₁ :=
    EnvWrite.allValid_extendHidden hval hdeadVal hwrite_b
  /- **The dissolve's forgettability obligation**, the exact analogue of the
     give-back's (`PreserveGiveBack.lean`): the restored value is only well
     formed at the loan position's descent index, so a transport at an unrelated
     index needs `ForgetSide`. The `Frozen` disjunct is refuted outright — a
     cyclic mutable loan is never frozen. -/
  have hloanForget : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Ξ.killSet ∅) (Ξ.killSet ∅) Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Ξ ∅ (Ω₁.alphaAt Ξ π_l) Α' inside
        (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs) →
      Forgettable D Δ Γe Α' inside (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs) →
      Forgettable D Δ Γe Α' inside
        (if vis then Value.fakeMutLoan α_l restored else restored) := by
    intro Γe hΓe Α' inside hside hf
    have hle : BC.Ctx.Le Ξ Γe := hk0 ▸ hΓe.ctxLe
    have hHLE : restored.HiddenLive Γe := by
      have h := hΓe.hiddenLive (v := restored)
      rw [hk0] at h
      exact h hrestoredHL
    have hADE : restored.AnchorsDead Γe := by
      have h := hΓe.anchorsDead (v := restored)
      rw [hk0] at h
      exact h hrestoredAD
    have hrestoredWfE : restored.WellFormed D Δ Γe (Ω.alphaAt Ξ π_l) true :=
      hrestoredWf.mono hD hle (fun _ hx => by rw [hΓe.2.1, hk0]; exact hx) nofun
        (fun η hη _ => hHLE η hη)
    simp only [ForgetSide, hk0] at hside
    have hloanWf := Env.wellFormed_read_at hbindings hloan hD
    obtain ⟨hbcInner, hallow⟩ :=
      bcForgettable_mutLoanLatest_inside_inv hD hloanWf.2.2.2.1 hloanWf.2.2.2.2
        (Forgettable.cyclicMutLoan_inv hf)
    have hrestoredForget : Forgettable D Δ Γe Α' inside restored := by
      rcases hside with hins | hfrozen | hretarget
      · subst hins
        have h₀ : Forgettable D Δ Γe (Ω.alphaAt Ξ π_l) true restored :=
          transportForgettableBackward (hanc := hADE) (hHL := hHLE) hD hrestoredWfE hrestoredVal
            htoRestored hbcInner.change_alpha_inside
        exact h₀.change_alpha_inside
      · exact hfrozen.elim
      · rw [halpha] at hretarget
        exact transportForgettableBackward (hanc := hADE) (hHL := hHLE) hD
          (hrestoredWfE.change_alpha (hHL := hHLE) (fun β hβ => (hretarget β hβ).imp hle.lftDead
            fun ⟨γ, hγ, hl⟩ => ⟨γ, hγ, hle.lftLe hl⟩)) hrestoredVal
          htoRestored hbcInner
    cases vis with
    | true => exact .fakeMutLoan rfl hallow hrestoredForget
    | false => exact hrestoredForget
  have hfakeWf :
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).WellFormed D Δ Ξ (Ω₁.alphaAt Ξ π_l) true →
      (if vis then Value.fakeMutLoan α_l restored else restored).WellFormed
        D Δ Ξ (Ω₁.alphaAt Ξ π_l) true := by
    intro _
    rw [halpha]
    cases vis with
    | true => exact hrestoredWf
    | false => exact hrestoredWf
  have hfakeEnd :
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).Endable D Δ Ξ →
      (if vis then Value.fakeMutLoan α_l restored else restored).Endable D Δ Ξ := by
    intro hold
    cases vis with
    | true =>
        show (Value.fakeMutLoan α_l restored).Endable D Δ Ξ
        simpa only [Value.Endable] using hrestoredEndable hold
    | false =>
        exact hrestoredEndable hold
  have hloanBack :
      BC.Subtype D Δ.toBC Ξ ∅
        (if vis then Value.fakeMutLoan α_l restored else restored).toBC
        (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).toBC := by
    cases vis with
    | true =>
        show BC.Subtype D Δ.toBC Ξ ∅ (Value.fakeMutLoan α_l restored).toBC _
        simp only [Value.toBC]
        rw [htoRestored]
        exact .refl rfl
    | false =>
        show BC.Subtype D Δ.toBC Ξ ∅ restored.toBC _
        simp only [Value.toBC]
        rw [htoRestored]
        exact .refl rfl
  have hloanFrozen :
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).Frozen Ξ →
      (if vis then Value.fakeMutLoan α_l restored else restored).Frozen Ξ := by
    intro hfrozen
    simp only [Value.Frozen] at hfrozen
  have hhid₁ : ∀ x ∈ Ω₁.hidden, x ∈ Ξ.live := fun x hx => hhidΞ x (by
    have h := ((hwrite_b.hidden_perm hborrow).mem_iff (a := x)).1
      (List.mem_append.2 (Or.inl hx))
    simpa [Value.hidden] using h)
  have hnewNoHard : (if vis then Value.fakeMutLoan α_l restored else restored).NoHardPendingIn Ξ := by
    cases vis with
    | true => exact hrestoredNoHard
    | false => exact hrestoredNoHard
  have hpres₂ := hwrite_l.endWrite_preserves_transport_side (Γ := Ξ) (Alpha := ∅) (Γh := Ξ) hD
      (EndFieldCtx.self _) (by rw [hk0]; exact hbindings₁) (by rw [hk0]; exact hall₁)
      (by rw [hk0]; exact hdrop₁) hloan₁
      (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        rw [hk0]
        exact hfakeWf)
      (fun {_} hΓe {_} {_} hside hf =>
        hloanForget hΓe (by simpa only [ForgetSide, hk0] using hside) hf)
      (by rw [hk0]; exact hfakeEnd) (fun _ => hnewNoHard)
      (fun _ _ => hnewNoHard.hardCovered) hloanBack (fun h _ => (h trivial).elim)
      (by rw [hk0]; exact hloanFrozen)
      (fun hΓe => (by rw [hk0]; exact hloanBack :
        BC.Subtype D Δ.toBC (Ξ.killSet ∅) ∅ _ _).mono hΓe.ctxLe) hvalid₁
      (Value.AllValidLifetimes.monoLive (fun _ ha => BC.LftCtx.live_extend_nil ha) hnewVal)
      (by rw [hk0]; exact hhid₁)
  have hbindings₂ : ∀ p ∈ Ω₂.bindings, p.2.WellFormed D Δ Ξ ∅ true := by
    have h := hpres₂.bindingsWf
    rwa [hk0] at h
  have hall₂ : Env.EndableOrNoHard D Δ Ξ Ξ Ω₂ := by
    have h : Env.EndableOrNoHard D Δ (Ξ.killSet ∅) Ξ Ω₂ := fun {_} {_} hm => hpres₂.endable hm
    rwa [hk0] at h
  have hdrop₂ : Env.AnonDroppable D Δ Ξ Ω₂ := by
    have h : Env.AnonDroppable D Δ (Ξ.killSet ∅) Ω₂ :=
      fun {_} {_} hm hb => hpres₂.anonDroppable hm hb
    rwa [hk0] at h
  exact ⟨hbindings₁, hbindings₂, hall₂, hdrop₂, hborrowBack, hloanBack⟩

/-- **W6** — `Env.ReorgInvariant` and `NoHardShrBorrow` survive one
    `ReorgEnd-CyclicMutableBorrow` step. As every `ReorgEnd` step of `Reorg-EndLifetimes`, it
    decides deadness in `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}`: its premises and the local facts of
    the written values are given in `Ξ`, the BC ending of the target in `kill(Γ, Α)`; endability
    and droppability are transported in `Ξ` and lowered
    (`Env.EndableOrNoHard.of_hctx_eq`). -/
theorem Env.ReorgInvariant.preserve_dissolve {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω))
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
    (hsequence : subtypedValSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω)
      (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l) Ω.loanSet v_c
      (τ_f :: τs) restored)
    (htoRestored : restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l) true)
    (hrestoredEndable :
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).Endable
        D Δ (Env.hctx (Γ.killSet Alpha) Ω) →
      restored.Endable D Δ (Env.hctx (Γ.killSet Alpha) Ω))
    (hrestoredNoHard : restored.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω))
    (hlinks : SequenceLinks D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω.loanSet v_c restored)
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α_l restored else restored) Ω₂)
    (hstep : DirectReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω₂)
    (hac : v_c.ACKept restored)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂)
    /- **The one lifetime-ending step whose preservation of the *outer frames
       are frozen* invariant is not available locally.** Unlike
       `ReorgEnd-MutableBorrow-Kill`, which carries a target-dead initial anchor on
       *both* the borrow and the loan and can therefore never fire on a frozen
       value, `ReorgEnd-CyclicMutableBorrow` is guarded only on the borrow side
       (target death of β, and `β = ∅` is compatible with source-frozen lifetimes), while
       the value it writes back into the cyclic *loan* is derived from the
       borrow's retained value. The caller supplies the conclusion;
       `Env.ReorgInvariant.dissolve` discharges it from
       `Env.ReorgInvariant.restore_cyclicMutBorrow_at`. See `doc/Proofs/llbca.typ`,
       § Environments. -/
    (hend₂ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₂.toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω₂ ∧
      Ω₂.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω₂) := by
  have hD : D.WellFormed := hinv.wellFormed.declsWf
  have hcontained : Env.ContainedStep (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω₂ :=
    .giveBack hborrow hwrite_b ⟨trivial, fun _ => trivial⟩
      ((EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan) hwrite_l id hsequence hac (by
        cases vis with
        | true => exact ⟨id, id⟩
        | false => exact ⟨id, id⟩)
  obtain ⟨hhidMem, hhw'⟩ :=
    Env.HiddenWfEnd.directReorgEnd_selfref_hctx hstep hcontained hinv.hiddenWf
  have hX := Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha
  have hctx : Env.hctx (Γ.killSet Alpha) Ω₂ = Env.hctx (Γ.killSet Alpha) Ω :=
    id (ReorgEnd.hctx_eq (.single hstep))
  have hliveΞ : ∀ x ∈ Ω.hidden, x ∈ (Env.hctx (Γ.killSet Alpha) Ω).live :=
    fun x hx => (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx)
  have hΞΞ : Env.hctx (Env.hctx (Γ.killSet Alpha) Ω) Ω = Env.hctx (Γ.killSet Alpha) Ω :=
    Env.hctx_idem _ _
  have hclΞ : BC.Ctx.Le (Env.hctx (Env.hctx (Γ.killSet Alpha) Ω) Ω)
      (Env.hctx (Γ.killSet Alpha) Ω) :=
    Env.hctx_le_of_eq (Env.hctx_idem _ _)
  have hwfΞ : Env.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω true :=
    hinv.wellFormed.congr_hctx (Env.hctx_idem _ _).symm
      (TyVarCtx.WellFormed.hctx_of_declsWf hinv.wellFormed.declsWf hX hinv.wellFormed.tyVarsWf)
  have hnewVal : (if vis then Value.fakeMutLoan α_l restored else restored).AllValidLifetimes
      (Γ.extend Ω.hidden []) := by
    have h := hvalid₂.read hwrite_l.read_written
    rwa [BC.LftCtx.extend_nil_congr Γ hhidMem] at h
  have hrestoredVal : restored.AllValidLifetimes (Γ.extend Ω.hidden []) := by
    cases vis with
    | true => exact hnewVal.2
    | false => exact hnewVal
  have hvalΩ : Env.AllValidLifetimes (Γ.extend Ω.hidden []) Ω := by
    have h := hinv.allValid
    unfold Env.AllValidLifetimes at h ⊢
    simp only [Value.AllValidLifetimes.hctx_iff] at h ⊢
    exact fun p hp =>
      Value.AllValidLifetimes.monoLive (fun _ ha => BC.LftCtx.live_extend_nil ha) (h p hp)
  have hrestoredHL : restored.HiddenLive (Env.hctx (Γ.killSet Alpha) Ω) := fun η hη => by
    rw [hsequence.hidden_eq] at hη
    exact hborrow.hiddenLive_hctx _ η hη
  have hrestoredAD : restored.AnchorsDead (Env.hctx (Γ.killSet Alpha) Ω) :=
    hsequence.anchorsDead
      (Value.AnchorsDead.hctx_iff_hctx.mp (hborrow.anchorsContained hinv.hiddenWf.2.2.2.2).1)
  obtain ⟨hbindings₁, hbindings₂, hallΞ₂, hdropΞ₂, hdata_b, hdata_l⟩ :=
    Env.preserve_dissolve_local_dead hD hinv.wellFormed.bindingsWf hinv.endableOrNoHardΞ
      hinv.anonDroppable hinv.allValid
      hborrow hloan hdisj hwrite_b htoRestored hrestoredWf hrestoredHL hrestoredAD
      hrestoredEndable hrestoredNoHard hwrite_l hnewVal hliveΞ
  have hborrowWf := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hD
  have hcorr :=
    Env.DissolveCorrEnv.dissolve hwfΞ hborrow hloan hdisj hwrite_b hwrite_l hlinks
  have hdata : Value.DissolveData D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω.loanSet ℓ τ_f τs
      v_c restored (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l) true :=
    { retainedWf := ⟨_, hborrowWf.2.2.2.1⟩
      retainedHL := fun η hη => hborrow.hiddenLive_hctx _ η hη
      restoredWf := hrestoredWf
      restoredHL := hrestoredHL
      restoredAD := hrestoredAD
      sequence := hsequence
      restoredToBC := htoRestored
      restoredFrozen := by
        intro vis' A' α' hfrozen
        simp only [Value.Frozen] at hfrozen }
  have hshrLive : ∀ {π π' : Path} {k : LoanId}
      {γ₀ : Lifetime} {σ₀ : BC.Value}
      {γ γ' : Option Lifetime} {σ σ' : BC.Value},
      EnvRead Ω π (.shrBorrow k γ₀ σ₀ γ σ) →
      EnvRead Ω₂ π' (.shrBorrow k γ₀ σ₀ γ' σ') →
      BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) γ₀ := by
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
  have hreservedPairs := hreserved.reservedPairs (by
    have h := hwfΞ.reservedPairs_hctx
    simpa only [hΞΞ] using h)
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
    declsWf := hD
    tyVarsWf := hinv.wellFormed.tyVarsWf
    bindingsWf := by simp only [hctx]; exact hbindings₂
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
    rlToRbH := by simp only [hctx]; exact hreservedPairs.rlToRb
    rbToRlH := by simp only [hctx]; exact hreservedPairs.rbToRl
    crlToCrbH := by simp only [hctx]; exact hreservedPairs.crlToCrb
    crbToCrlH := by simp only [hctx]; exact hreservedPairs.crbToCrl
    mlToMbH := by
      simp only [hctx]
      exact Env.dissolve_mlToMb hwfΞ hclΞ hborrow hloan hdisj hwrite_b hwrite_l hlinks
    mbToMlH := by
      simp only [hctx]
      exact Env.dissolve_mbToMl hwfΞ hclΞ hborrow hloan hdisj hwrite_b hwrite_l hlinks
    cmlToCmbH := by
      simp only [hctx]
      intro π' vis' ℓ' Α' γ τ_f' τs' hr
      have h := Env.dissolve_cmlToCmb (Γ := Env.hctx (Γ.killSet Alpha) Ω) (Alpha := ∅)
        hD (by rw [BC.LftCtx.killSet_empty]; exact hwfΞ) (by rw [BC.LftCtx.killSet_empty]; exact hclΞ)
        (by rw [BC.LftCtx.killSet_empty]; exact hbindings₁)
        hborrow hloan hdisj hwrite_b (by rw [BC.LftCtx.killSet_empty]; exact hdata_b) hwrite_l
        (by rw [BC.LftCtx.killSet_empty]; exact hdata_l)
        (by rw [BC.LftCtx.killSet_empty]; exact hlinks) hr
      rwa [BC.LftCtx.killSet_empty] at h
    cmbToCmlH := by
      simp only [hctx]
      intro π' ℓ' Α' γ θ_p_0 θ_p θ_c_0 θ_c v_c' hr
      have h := Env.dissolve_cmbToCml (Γ := Env.hctx (Γ.killSet Alpha) Ω) (Alpha := ∅)
        hD (by rw [BC.LftCtx.killSet_empty]; exact hwfΞ) (by rw [BC.LftCtx.killSet_empty]; exact hclΞ)
        (by rw [BC.LftCtx.killSet_empty]; exact hbindings₁)
        hborrow hloan hdisj hwrite_b (by rw [BC.LftCtx.killSet_empty]; exact hdata_b) hwrite_l
        (by rw [BC.LftCtx.killSet_empty]; exact hdata_l)
        (by rw [BC.LftCtx.killSet_empty]; exact hlinks) hr
      rwa [BC.LftCtx.killSet_empty] at h
    loanUnique := Env.dissolve_loanUnique hwfΞ
      Finset.Subset.rfl hborrow hdisj hwrite_b hwrite_l hlinks
      htargetSharedUnique
    borrowUnique := Env.dissolve_borrowUnique hwfΞ
      hborrow hdisj hwrite_b hwrite_l hlinks
    sbToSlH := by
      simp only [hctx]
      exact Env.dissolve_sbToSl hwfΞ hcorr hloan hdata hvalΩ hrestoredVal hshrLive
        (Env.hctx_idem _ _)
  }
  have hnosb₂ : Ω₂.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω₂) := by
    rw [hctx]
    exact Env.dissolve_noHardShrBorrow hborrow hwrite_b hwrite_l hlinks hnosb
  have hendable₂ : Env.EndableOrNoHard D Δ (Env.hctx (Γ.killSet Alpha) Ω₂)
      (Env.hctx (Γ.killSet Alpha) Ω₂) Ω₂ :=
    Env.EndableOrNoHard.of_hctx_eq hctx hallΞ₂
  have hdrop₂ : Env.AnonDroppable D Δ (Env.hctx (Γ.killSet Alpha) Ω₂) Ω₂ := by
    rw [hctx]
    exact hdropΞ₂
  have hnb := hinv.wellFormed.envRead_no_var_of_not_frozen_hctx hborrow
    (fun hf => dissolveFrozenOpt_not_dead hf.1 hborrowWf.2.1)
  have hnl := hinv.wellFormed.envRead_no_var_of_not_frozen_hctx hloan (fun hf => hf)
  exact ⟨Env.ReorgInvariant.PreFlip.toReorgV
    (hvf := hinv.varFrozen.two_writes hborrow hwrite_b hwrite_l hnb hnl
      (by simp only [Call.varPayloads]) (by cases vis with
          | false | true => simpa only [Bool.false_eq_true, ↓reduceIte, Call.varPayloads]
              using Call.sequence_varPayloads hsequence)) ⟨hinv.group, hendable₂,
    hvalid₂, ⟨Ω₂.toBC, rfl, hend₂⟩,
    hwf₂, hdrop₂,
    Env.CyclicResPairsUnderVar.transfer_two_writes hinv.cyclicResPairsUnderVar hinv.wellFormed hwf₂
      hborrow hwrite_b ((hwrite_b.read_disjoint hdisj.symm).mpr hloan) hwrite_l hnb hnl
      (by simp only [Call.varPayloads]) (by simp only [Call.varPayloads])
      (by cases vis with
          | false | true => simpa only [Bool.false_eq_true, ↓reduceIte, Call.varPayloads]
              using Call.sequence_varPayloads hsequence),
    Env.BorrowDepAcyclic.giveBack hinv.borrowDepAcyclic hborrow rfl hloan rfl hdisj.symm
      hwrite_b hsequence hwrite_l, hhw',
    by
      have h := Env.dissolve_pinnedLinksAt (Γ := Env.hctx (Γ.killSet Alpha) Ω) (Alpha := ∅)
        hD (by rw [BC.LftCtx.killSet_empty]; exact hwfΞ)
        (by rw [BC.LftCtx.killSet_empty]; exact hbindings₁)
        hborrow hloan hdisj hwrite_b (by rw [BC.LftCtx.killSet_empty]; exact hdata_b) hwrite_l
        (by rw [BC.LftCtx.killSet_empty]; exact hdata_l)
        (by rw [BC.LftCtx.killSet_empty]; exact hlinks) hwf₂.borrowUnique
        (by rw [BC.LftCtx.killSet_empty]; exact hinv.pinnedLinks.at_hctx)
      rw [BC.LftCtx.killSet_empty, ← hctx] at h
      exact h.toPinnedLinks_hctx, hstep.anchorsAcyclicW hinv.anchorsAcyclic⟩,
    hnosb₂⟩

/-- Local binding preservation for the two real reserved-resolution writes, decided in
    `kill(Γ, Α)` (in the phase, instantiated at `Γ := kill(Γ, Α) ∪ {hidden(Ω), ∅}`, `Α := ∅`).
    Closed source payloads rule out a disjoint resolution beneath a Var. -/
theorem Env.preserve_cyclicResBorrow_local {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω₁ Ω₂ : Env}
    (hD : D.WellFormed) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hbindings : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true)
    {Γh : BC.LftCtx} (hall : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Γh Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω)
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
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
    (houtVal : out.AllValidLifetimes (Γv.extend Ω.hidden []))
    (hhidK : ∀ x ∈ Ω.hidden, x ∈ (Γ.killSet Alpha).live)
    (houtHL : out.HiddenLive (Γ.killSet Alpha)) (houtAD : out.AnchorsDead (Γ.killSet Alpha))
    (houtNoHard : BC.LftLive Γh β₀ → out.NoHardPendingIn Γh) :
    (∀ q ∈ Ω₂.bindings, q.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true) ∧
      Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Γh Ω₂ ∧
      Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω₂ := by
  classical
  have hlLoan := hval.read hloan
  have hlBorrow := hval.read hborrow
  have hlNewLoan : (Value.mutLoan vis ℓ β₀ β_l f_l ts_l).AllValidLifetimes
      (Γv.extend Ω.hidden []) :=
    ⟨hlLoan.1, hlLoan.2.1, hlLoan.2.2.2.2.1, hlLoan.2.2.2.2.2⟩
  have hlNewBorrow : (Value.mutBorrow ℓ β₀ β_b f_b_0 f_b out).AllValidLifetimes
      (Γv.extend Ω.hidden []) :=
    ⟨hlBorrow.1, hlBorrow.2.1, hlBorrow.2.2.2.1, hlBorrow.2.2.2.2.1, houtVal⟩
  have hl₁ : Env.AllValidLifetimes (Γv.extend Ω.hidden []) Ω₁ :=
    EnvWrite.allValid_extendHidden hval hlNewLoan hwLoan
  have hpres₁ := hwLoan.endWrite_preserves_transport_side hD (EndFieldCtx.self _) hbindings
      hall hdrop hloan ?wf₁ ?forget₁ ?end₁ (fun h => ⟨h.1, h.2.1⟩)
      (fun hh _ => .node hh fun e c hc => by simp [Value.childAt] at hc) ?back₁
      (fun _ hk => (hk.elim rfl).elim) ?frozen₁ ?sub₁ hval hlNewLoan hhidK
  case back₁ =>
    cases vis with
    | false => exact .refl (by simp only [Value.toBC])
    | true => exact .refl (by simp only [Value.toBC]; rfl)
  case wf₁ =>
    intro mode hm hw
    exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2⟩
  case forget₁ =>
    intro Γe hΓe Α inside hside hf
    cases hf with
    | ifThenElse hv => cases hv
    | cyclicResLoan hv hf => cases hv; exact .mutLoan rfl hf
    | lit hv | var hv | tuple hv | box hv | adt hv | bot hv
    | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv | mutLoan hv | cyclicMutLoan hv
    | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
    | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
    | cyclicResBorrow hv | fnPtr hv => cases hv
  case end₁ =>
    intro he
    simpa only [Value.Endable] using he
  case frozen₁ =>
    intro hf
    exact ⟨hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2⟩
  case sub₁ =>
    intro Γe hΓe
    cases vis with
    | false => exact .refl (by simp only [Value.toBC])
    | true => exact .refl (by simp only [Value.toBC]; rfl)
  have hbindings₁ := hpres₁.bindingsWf
  have hrBorrow := (EnvWrite.read_disjoint hwLoan hdisj).mpr hborrow
  have hhid₁ : ∀ x ∈ Ω₁.hidden, x ∈ (Γ.killSet Alpha).live := fun x hx => hhidK x (by
    have h := ((hwLoan.hidden_perm hloan).mem_iff (a := x)).1
      (List.mem_append.2 (Or.inl hx))
    simpa [Value.hidden] using h)
  have hmb : ∀ {hk : Value.KillStepCovered D Δ Γh
      (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b)},
      (Value.mutBorrow ℓ β₀ β_b f_b_0 f_b out).HardCovered D Δ Γh := by
    intro hk
    rcases hk with ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, heq, hk, hf⟩
    injection heq with _ _ hb₀ _ _ hf' hp' hts'
    subst hb₀ hf' hp' hts'
    exact .killStep rfl (by rw [hto]; exact hk) (.forgettable (by rw [hto]; exact hf))
  have hpres₂ := hwBorrow.endWrite_preserves_transport_var hD (EndFieldCtx.self _) hbindings₁
      (fun {_} {_} hm => hpres₁.endable hm) (fun {_} {_} hm hb => hpres₁.anonDroppable hm hb)
      hrBorrow ?wf₂ ?forget₂ ?end₂ (fun h => ⟨h, houtNoHard h⟩)
      (fun hh _ => .node hh fun e c hc => by
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact (houtNoHard hh).hardCovered
        | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
      (.refl (by simp only [Value.toBC, hto])) (fun _ hk => hmb (hk := hk)) ?frozen₂ ?sub₂
      hl₁ (Value.AllValidLifetimes.monoLive (fun _ ha => BC.LftCtx.live_extend_nil ha) hlNewBorrow)
      hhid₁
  case wf₂ =>
    intro mode hm hw
    obtain rfl := hm rfl
    refine ⟨hw.1, ?_, hw.2.2.2.1, ?_, hw.2.2.2.2.2.1⟩
    · simpa only [CompatType, hto] using hw.2.2.1.symm
    · rw [Env.alphaAt_write_disjoint hwLoan hdisj]
      exact hwout
  case forget₂ =>
    intro Γe hΓe Α inside hside hf
    cases hf with
    | ifThenElse hv => cases hv
    | cyclicResBorrow hv hf =>
        cases hv
        have hbw := Env.wellFormed_read_at hbindings hborrow hD
        have hbw' := hbw.toBC.toWF hbw.toBC_closed
        simp only [Value.toBC] at hbw'
        obtain ⟨hs, hc⟩ := hf.mutBorrow_inv hD hbw'
        apply Forgettable.mutBorrow rfl
        · simpa only [HasType, hto] using hs
        · have houtVal' : out.AllValidLifetimes (Γv.extend Ω.hidden []) := houtVal
          exact (transportForgettableBackward (hHL := hΓe.hiddenLive houtHL)
            (hanc := hΓe.anchorsDead houtAD) hD
            (Value.WellFormed.mono (allowDead := true) hD hΓe.ctxLe (fun _ hx => hΓe.2.1 ▸ hx)
              (fun h => absurd h (by simp)) hwout (fun η _ hl => hΓe.2.2.1 η hl)) houtVal' hto
            hc.change_alpha_inside).change_alpha_inside
    | lit hv | var hv | tuple hv | box hv | adt hv | bot hv
    | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv | mutLoan hv | cyclicMutLoan hv
    | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
    | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
    | cyclicResLoan hv | fnPtr hv => cases hv
  case end₂ =>
    intro he
    simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at he ⊢
    rw [BC.Value.Endable_mutBorrow] at he
    refine ⟨?_, Value.Endable.of_toBC hto ?_ hwout hgroup he.2⟩
    · intro hd
      simpa only [HasType, hto] using he.1 hd
    · intro α ha
      change α ∈ (Γ.killSet Alpha).frozen at ha
      exact (Finset.mem_filter.mp ha).1
  case frozen₂ =>
    intro hvar
    exact (hnoVar hvar).elim
  case sub₂ =>
    intro Γe hΓe
    exact .refl (by simp only [Value.toBC, hto])
  exact ⟨hpres₂.bindingsWf, fun {_} {_} hm => hpres₂.endable hm,
    fun {_} {_} hm hb => hpres₂.anonDroppable hm hb⟩

end BorrowCheck.LLBCA

end
