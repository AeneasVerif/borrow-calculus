module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Typing.WeakViewWellFormed
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBackSharedEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveHard
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.ReturnReservedPairs
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ReservedEndpointTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Resurrected from the deleted `TransformGiveBackAcyclic.lean`: a give-back
    creates no shared borrow, so it cannot create a *hard* one either. -/
private theorem Env.giveBack_noHardShrBorrow {Δ : TyVarCtx}
    {Γ' : BC.LftCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {source target b : Value}
    (hborrow : EnvRead Ω π_b b)
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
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
    ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Γ.kill Alpha) ∅ true
  endable : Env.EndableOrNoHard D Δ (Γ.kill Alpha) (Env.hctx (Γ.kill Alpha) Ω) Ω
  anonDroppable :
    Env.AnonDroppable D Δ (Γ.kill Alpha) Ω

/-- Inversion of `Forgettable-MutableLoan` at a concrete mutable loan. -/
private theorem Forgettable.mutLoan_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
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
  | pinnedMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hlenα hlenτ hidx hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget
  | variants htarget => simp at htarget


/-- A write keeps the validity of an environment, once the context is extended by the hidden
    lifetimes of the source environment (the write may drop hidden lists). -/
private theorem EnvWrite.allValid_extend {Γv : BC.LftCtx} {Ω Ω' : Env} {π : Path}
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

/-- The facts on the dead borrow written by `ReorgEnd-MutableBorrow-Kill`, decided in a
    context `Ξ`: well-formedness, endability, BC subtyping against the ended borrow, and validity. -/
private theorem Env.giveBack_mutBorrow_facts {Δ : TyVarCtx}
    {Ξ : BC.LftCtx} {Ω : Env}
    (hD : D.WellFormed)
    (hbindings : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Ξ ∅ true)
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {current : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p current))
    (hαPending : BC.LftDead Ξ α)
    (htoCurrent : current.toBC = τ_c)
    (htoCore : (current.sharedCore D) = τ_c_0) :
    (∀ {Α : BC.LftSet},
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).WellFormed D Δ Ξ Α true) ∧
    ((Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).Endable D Δ Ξ →
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).Endable D Δ Ξ) ∧
    BC.Subtype D Δ.toBC Ξ ∅
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).toBC
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).toBC ∧
    (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).AllValidLifetimes
      (Γv.extend Ω.hidden []) ∧
    (∀ {Γe : BC.LftCtx}, BC.Ctx.Le Ξ Γe → ∀ {Α : BC.LftSet} {inside : Bool},
      Forgettable D Δ Γe Α inside (.mutBorrow ℓ α₀ α τ_p_0 τ_p current) →
      Forgettable D Δ Γe Α inside (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none)) := by
  have hk0 : Ξ.kill ∅ = Ξ := BC.LftCtx.killSet_empty Ξ
  have hborrowWf := Env.wellFormed_read_at hbindings hborrow hD
  have hcurrentCompat :
      BC.Compat D current.toBC τ_p := hborrowWf.2.1
  have hpromiseCompat :
      BC.Compat D τ_p τ_c := by
    rw [← htoCurrent]
    exact hcurrentCompat.symm
  have hcoreShared : BC.SharedSubtype D Δ.toBC Ξ τ_c_0 τ_c := by
    rw [← htoCore, ← htoCurrent]
    exact Value.sharedCore_toBC hD hborrowWf.2.2.2.1
  have hwfc : BC.Ty.WellFormed D Δ.toBC τ_c :=
    htoCurrent ▸ (hborrowWf.2.2.2.1.weak hD).toBCWF
  have hdeadWf : ∀ {Α : BC.LftSet},
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).WellFormed
        D Δ Ξ Α true :=
    ⟨hpromiseCompat, .emptyDead rfl, hborrowWf.2.2.2.2, hwfc, hborrowWf.2.2.1, hcoreShared,
      htoCore ▸ (hborrowWf.2.2.2.1.weak hD).sharedCore_wf
        hD, trivial⟩
  have hdeadEnd :
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).Endable D Δ Ξ →
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).Endable
        D Δ Ξ := by
    /- A dead mutable borrow records the endability of its BC projection
       `mut_borrow ∅ τ_p τ_c`: the give-back is the borrow's own (its lifetime is
       pending), and the recursive half is the retained value's endability read
       through `Value.Endable.toBC`. -/
    intro hborrowEnd
    simp only [Value.Endable] at hborrowEnd ⊢
    refine .mutBorrow (α := none) rfl (fun _ => ?_) ?_
    · rw [← htoCurrent]
      exact hborrowEnd.1 hαPending
    · have h := Value.Endable.toBC (Γ := Ξ) (Alpha := ∅) hborrowWf.2.2.2.1
        (by rw [hk0]; exact hborrowEnd.2)
      rw [hk0] at h
      exact htoCurrent ▸ h
  have hborrowBack :
      BC.Subtype D Δ.toBC Ξ ∅
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).toBC
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).toBC := by
    simp only [Value.toBC]
    rw [htoCurrent]
    exact .mutBorrow rfl rfl (.deadLe hαPending) (.refl) (.refl)
  have hbval := hval.read hborrow
  have hcurVal : current.AllValidLifetimes (Γv.extend Ω.hidden []) := hbval.2.2.2.2
  have hdeadVal : (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).AllValidLifetimes
      (Γv.extend Ω.hidden []) :=
    ⟨(Or.inl rfl), hbval.2.2.1, hbval.2.2.2.1, htoCore ▸ Value.sharedCore_allLive hcurVal,
      htoCurrent ▸ toBC_allLive (hborrowWf.2.2.2.1.weak hD) hcurVal rfl⟩
  refine ⟨hdeadWf, hdeadEnd, hborrowBack, hdeadVal, fun hle _ _ hf => ?_⟩
  -- Forgettable-DeadMutableBorrow keeps the subtyping half of Forgettable-MutableBorrow
  have hsub := (Forgettable.mutBorrow_inv hf).1
  rw [BC.LftCtx.kill_eq_of_dead (hle.lftDead hαPending), htoCurrent] at hsub
  exact .deadMutBorrow rfl (by rwa [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)])

/-- The facts on the dead borrow written by `ReorgEnd-PinnedMutableBorrow-Kill`: as for
    `Env.giveBack_mutBorrow_facts`, with the pinned content type `τ_c` (BC already sees the pinned
    borrow as the dead one). -/
theorem Env.giveBack_pinnedMutBorrow_facts {Δ : TyVarCtx}
    {Ξ : BC.LftCtx} {Ω : Env}
    (hD : D.WellFormed)
    (hbindings : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Ξ ∅ true)
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {current : Value}
    (hborrow : EnvRead Ω π_b
      (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c current)) :
    (∀ {Α : BC.LftSet},
      (Value.deadMutBorrow none τ_p_0 τ_p (current.sharedCore D) τ_c none).WellFormed D Δ Ξ Α true) ∧
    ((Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c current).Endable D Δ Ξ →
      (Value.deadMutBorrow none τ_p_0 τ_p (current.sharedCore D) τ_c none).Endable D Δ Ξ) ∧
    BC.Subtype D Δ.toBC Ξ ∅
      (Value.deadMutBorrow none τ_p_0 τ_p (current.sharedCore D) τ_c none).toBC
      (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c current).toBC ∧
    (Value.deadMutBorrow none τ_p_0 τ_p (current.sharedCore D) τ_c none).AllValidLifetimes
      (Γv.extend Ω.hidden []) ∧
    (∀ {Γe : BC.LftCtx}, BC.Ctx.Le Ξ Γe → ∀ {Α : BC.LftSet} {inside : Bool},
      Forgettable D Δ Γe Α inside (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c current) →
      Forgettable D Δ Γe Α inside
        (.deadMutBorrow none τ_p_0 τ_p (current.sharedCore D) τ_c none)) := by
  have hw := Env.wellFormed_read_at hbindings hborrow hD
  have hcoreWf : BC.Ty.WellFormed D Δ.toBC (current.sharedCore D) :=
    (hw.2.2.2.1.weak hD).sharedCore_wf hD
  have hcoreShared : BC.SharedSubtype D Δ.toBC Ξ (current.sharedCore D) τ_c :=
    BC.SharedSubtype.trans hD hcoreWf (Value.sharedCore_toBC hD hw.2.2.2.1) hw.2.2.1.toShared
  have hbval := hval.read hborrow
  have hdead : BC.LftDead Ξ β_c := hw.2.2.2.2.2.2
  refine ⟨⟨hw.2.1, (.emptyDead rfl), hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.1, hcoreShared, hcoreWf, trivial⟩, ?_, ?_,
    ⟨BC.LftValid_none, hbval.2.2.1, hbval.2.2.2.1, Value.sharedCore_allLive hbval.2.2.2.2.2,
      hbval.2.2.2.2.1⟩, fun hle _ _ hf => ?_⟩
  · intro holdEnd
    simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at holdEnd ⊢
    obtain ⟨hdβ, hc⟩ := BC.Ty.Endable_mutBorrow.mp holdEnd
    exact BC.Ty.Endable_mutBorrow.mpr ⟨fun _ => hdβ hdead, hc⟩
  · simpa only [Value.toBC] using
      BC.SubtypeM.mutBorrow rfl rfl (.deadLe hdead) (.reflOld rfl) (.reflOld rfl)
  · -- Forgettable-DeadMutableBorrow keeps the subtyping half of Forgettable-PinnedMutableBorrow
    have hsub := (Forgettable.pinnedMutBorrow_inv hf).1
    rw [BC.LftCtx.kill_eq_of_dead (hle.lftDead hdead)] at hsub
    exact .deadMutBorrow rfl (by rwa [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)])

/-- The content of a given-back borrow read during Reorg-EndLifetimes has its hidden lifetimes
    live and its fold anchors dead in `kill(Γ, Α) ∪ {hidden(Ω), ∅}` once the borrow's initial
    lifetime is dead there. -/
theorem Value.GiveBackBorrow.content_fold {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {current b : Value}
    (hb : Value.GiveBackBorrow ℓ α₀ τ_p_0 τ_p current b) (hborrow : EnvRead Ω π b)
    (hhw : Env.HiddenWfEnd Γ Alpha Ω)
    (hα₀ : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀)) :
    current.HiddenLive (Env.hctx (Γ.kill Alpha) Ω) ∧
      current.AnchorsDead (Env.hctx (Γ.kill Alpha) Ω) := by
  cases hb with
  | mutBorrow α =>
      exact ⟨hborrow.hiddenLive_hctx _, Value.AnchorsDead.hctx_iff_hctx.mp
        (hborrow.mutBorrow_anchorsDead hhw.2.2.2.2 (Iff.rfl.mp hα₀))⟩
  | pinned τ_c =>
      exact ⟨hborrow.hiddenLive_hctx _, Value.AnchorsDead.hctx_iff_hctx.mp
        (hborrow.pinnedMutBorrow_anchorsDead hhw.2.2.2.2 (Iff.rfl.mp hα₀))⟩

/-- The local facts of a give-back, decided in a context `Ξ` (in the phase,
    `kill(Γ, Α) ∪ {hidden(Ω), ∅}`): the well-formedness of the bindings after each of the two
    writes, and the BC subtypings of the written values. The given-back borrow is ordinary or
    pinned; the facts on the dead borrow written over it are hypotheses. -/
private theorem Env.preserve_giveBack_local_dead {Δ : TyVarCtx}
    {Ξ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    (hD : D.WellFormed)
    (hbindings : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Ξ ∅ true)
    (hall : Env.EndableOrNoHard D Δ Ξ Ξ Ω) (hdrop : Env.AnonDroppable D Δ Ξ Ω)
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {current restored b : Value}
    (hborrow : EnvRead Ω π_b b)
    (hb : Value.GiveBackBorrow ℓ α₀ τ_p_0 τ_p current b)
    (hloan : EnvRead Ω π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hα₀ : BC.LftDead Ξ (some α₀))
    (hdeadWf : ∀ {Α : BC.LftSet},
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).WellFormed D Δ Ξ Α true)
    (hdeadEnd : b.Endable D Δ Ξ →
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).Endable D Δ Ξ)
    (hborrowBack : BC.Subtype D Δ.toBC Ξ ∅
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).toBC b.toBC)
    (hdeadVal : (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).AllValidLifetimes
      (Γv.extend Ω.hidden []))
    (hdeadForget : ∀ {Γe : BC.LftCtx}, BC.Ctx.Le Ξ Γe → ∀ {Α : BC.LftSet} {inside : Bool},
      Forgettable D Δ Γe Α inside b →
      Forgettable D Δ Γe Α inside (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (htoRestored :
      restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ Ξ (Ω.alphaAt Ξ π_l) true)
    (hrestoredHL : restored.HiddenLive Ξ) (hrestoredAD : restored.AnchorsDead Ξ)
    (hrestoredEndable :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ Ξ →
      restored.Endable D Δ Ξ)
    (hα_l : BC.LftLe Ξ α'_l (some α_l))
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α'_l restored else restored) Ω₂)
    (hnewVal : (if vis then Value.fakeMutLoan α'_l restored else restored).AllValidLifetimes
      (Γv.extend Ω.hidden []))
    (hhidΞ : ∀ x ∈ Ω.hidden, x ∈ Ξ.live) :
    (∀ p ∈ Ω₁.bindings,
      p.2.WellFormed D Δ Ξ ∅ true) ∧
    (∀ p ∈ Ω₂.bindings,
      p.2.WellFormed D Δ Ξ ∅ true) ∧
    Env.EndableOrNoHard D Δ Ξ Ξ Ω₂ ∧ Env.AnonDroppable D Δ Ξ Ω₂ ∧
    BC.Subtype D Δ.toBC Ξ ∅
      (if vis then Value.fakeMutLoan α'_l restored else restored).toBC
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
  have hk0 : Ξ.kill ∅ = Ξ := BC.LftCtx.killSet_empty Ξ
  have hborrowWf := Env.wellFormed_read_at hbindings hborrow hD
  have hborrowFrozen₀ :
      b.Frozen Ξ →
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).Frozen Ξ :=
    fun hfrozen => (hb.not_frozen hα₀ hfrozen).elim
  have hdeadNoHard : (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).NoHardPendingIn Ξ := trivial
  have hpres₁ := hwrite_b.endWrite_preserves_transport_side (Γ := Ξ) (Alpha := ∅) (Γh := Ξ) hD
      (EndFieldCtx.self _) (by rw [hk0]; exact hbindings) (by rw [hk0]; exact hall)
      (by rw [hk0]; exact hdrop) hborrow
      (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        rw [hk0]
        exact fun _ => hdeadWf)
      (fun {_} hΓe {_} {_} _ hf => hdeadForget hΓe.ctxLe_empty hf)
      (by rw [hk0]; exact hdeadEnd) (fun _ => hdeadNoHard)
      (fun _ _ => hdeadNoHard.hardCovered) hborrowBack (fun _ _ => hdeadNoHard.hardCovered)
      (by rw [hk0]; exact hborrowFrozen₀)
      (fun hΓe => (by rw [hk0]; exact hborrowBack :
        BC.Subtype D Δ.toBC (Ξ.kill ∅) ∅ _ _).mono hΓe.ctxLe) hval hdeadVal
      (by rw [hk0]; exact hhidΞ)
  have hbindings₁ : ∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ Ξ ∅ true := by
    have h := hpres₁.bindingsWf
    rwa [hk0] at h
  have hall₁ : Env.EndableOrNoHard D Δ Ξ Ξ Ω₁ := by
    have h : Env.EndableOrNoHard D Δ (Ξ.kill ∅) Ξ Ω₁ := fun {_} {_} hm => hpres₁.endable hm
    rwa [hk0] at h
  have hdrop₁ : Env.AnonDroppable D Δ Ξ Ω₁ := by
    have h : Env.AnonDroppable D Δ (Ξ.kill ∅) Ω₁ :=
      fun {_} {_} hm hb => hpres₁.anonDroppable hm hb
    rwa [hk0] at h
  have hloan₁ : EnvRead Ω₁ π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
    (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
  /- The borrow write is at a path disjoint from the loan's, so it does not
     move the loan position's descent index: the index `restore_mutBorrow_at`
     computed in `Ω` is the one the loan write asks about in `Ω₁`. -/
  have halpha : Ω₁.alphaAt Ξ π_l = Ω.alphaAt Ξ π_l :=
    Env.alphaAt_write_disjoint hwrite_b hdisj.symm
  have hfakeWf :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).WellFormed
        D Δ Ξ (Ω₁.alphaAt Ξ π_l) true →
      (if vis then Value.fakeMutLoan α'_l restored else restored).WellFormed
        D Δ Ξ (Ω₁.alphaAt Ξ π_l) true := by
    intro _
    rw [halpha]
    cases vis with
    | true => exact hrestoredWf
    | false => exact hrestoredWf
  have hfakeEnd :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ Ξ →
      (if vis then Value.fakeMutLoan α'_l restored else restored).Endable
        D Δ Ξ := by
    intro hold
    cases vis with
    | true =>
        show (Value.fakeMutLoan α'_l restored).Endable D Δ Ξ
        simpa only [Value.Endable] using hrestoredEndable hold
    | false =>
        exact hrestoredEndable hold
  have hloanBack :
      BC.Subtype D Δ.toBC Ξ ∅
        (if vis then Value.fakeMutLoan α'_l restored else restored).toBC
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
    cases vis with
    | true =>
        show BC.Subtype D Δ.toBC Ξ ∅
          (Value.fakeMutLoan α'_l restored).toBC _
        simp only [Value.toBC]
        rw [htoRestored]
        exact .mutLoan rfl rfl hα_l (.refl)
    | false =>
        /- `toBC`'s hidden-ML case: the loan has vanished from the BC view, and
           `ReorgEnd-MutableBorrow-Kill` writes back the bare restored value,
           whose BC image is exactly the loan's own latest future view. -/
        show BC.Subtype D Δ.toBC Ξ ∅ restored.toBC _
        simp only [Value.toBC]
        rw [htoRestored]
        exact .refl
  have hloanFrozen :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Frozen Ξ →
      (if vis then Value.fakeMutLoan α'_l restored else restored).Frozen
        Ξ := by
    intro hfrozen
    simp only [Value.Frozen] at hfrozen
    exact (hα₀.not_live (Ξ.frozenLive hfrozen.1)).elim
  /- **The give-back's forgettability obligation.** The restored value is only
     well formed at the loan position's descent index, so a transport at an
     unrelated index `Α'` needs `ForgetSide`. All three of its disjuncts are
     usable here: at `inside = true` the forgettability index is inert; the
     source loan is *not* frozen, since its initial lifetime is target-dead;
     and the remaining disjunct is
     literally `Value.WellFormed.change_alpha`'s premise at
     `allowDead = true`. -/
  have hrestoredVal : restored.AllValidLifetimes (Γv.extend Ω.hidden []) := by
    cases vis with
    | true => exact hnewVal.2
    | false => exact hnewVal
  have hvalid₁ : Env.AllValidLifetimes (Γv.extend Ω.hidden []) Ω₁ :=
    EnvWrite.allValid_extend hval hdeadVal hwrite_b
  have hloanForget : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Ξ.kill ∅) (Ξ.kill ∅) Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Ξ ∅ (Ω₁.alphaAt Ξ π_l) Α' inside
        (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      Forgettable D Δ Γe Α' inside
        (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      Forgettable D Δ Γe Α' inside
        (if vis then Value.fakeMutLoan α'_l restored else restored) := by
    intro Γe hΓe Α' inside hside hf
    have hle : BC.Ctx.Le Ξ Γe := hk0 ▸ hΓe.ctxLe
    simp only [ForgetSide, hk0] at hside
    have hloanWf := Env.wellFormed_read_at hbindings hloan hD
    obtain ⟨hbcInner, hallow⟩ :=
      bcForgettable_mutLoanLatest_inside_inv (α := some α_l) hD
        hloanWf.2.2.2.1 hloanWf.2.2.2.2 (Forgettable.mutLoan_inv hf)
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
    have hrestoredForget :
        Forgettable D Δ Γe Α' inside restored := by
      rcases hside with hins | hfrozen | hretarget
      · subst hins
        have h₀ :
            Forgettable D Δ Γe (Ω.alphaAt Ξ π_l) true restored :=
          transportForgettableBackward (hanc := hADE) (hHL := hHLE) hD hrestoredWfE hrestoredVal
            htoRestored hbcInner.change_alpha_inside
        exact h₀.change_alpha_inside
      · simp only [Value.Frozen] at hfrozen
        exact (hα₀.not_live (Ξ.frozenLive hfrozen.1)).elim
      · rw [halpha] at hretarget
        exact transportForgettableBackward (hanc := hADE) (hHL := hHLE) hD
          (hrestoredWfE.change_alpha (hHL := hHLE)
            (fun β hβ => (hretarget β hβ).imp hle.lftDead
              fun ⟨γ, hγ, hl⟩ => ⟨γ, hγ, hle.lftLe hl⟩)) hrestoredVal
          htoRestored hbcInner
    have hallow' : inside = true ∨ BC.LftDead Γe α'_l :=
      hallow.imp id (fun h => h.leDead (hle.lftLe hα_l))
    cases vis with
    | true => exact .fakeMutLoan rfl hallow' hrestoredForget
    | false => exact hrestoredForget
  have hhid₁ : ∀ x ∈ Ω₁.hidden, x ∈ Ξ.live := fun x hx => hhidΞ x (by
    have h := ((hwrite_b.hidden_perm hborrow).mem_iff (a := x)).1
      (List.mem_append.2 (Or.inl hx))
    simpa [Value.hidden] using h)
  have hloanDying : ¬ (Value.mutLoan vis ℓ α₀ α_l τ_f τs).HardHeadLive Ξ :=
    fun h => hα₀.not_live h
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
      (by rw [hk0]; exact hfakeEnd)
      (fun h => (hloanDying h.hardHeadLive).elim) (fun h _ => (hloanDying h).elim) hloanBack
      (fun _ hk => (hk.elim rfl).elim) (by rw [hk0]; exact hloanFrozen)
      (fun hΓe => (by rw [hk0]; exact hloanBack :
        BC.Subtype D Δ.toBC (Ξ.kill ∅) ∅ _ _).mono hΓe.ctxLe) hvalid₁
      (Value.AllValidLifetimes.monoLive (fun _ ha => BC.LftCtx.live_extend_nil ha) hnewVal)
      (by rw [hk0]; exact hhid₁)
  have hbindings₂ : ∀ p ∈ Ω₂.bindings, p.2.WellFormed D Δ Ξ ∅ true := by
    have h := hpres₂.bindingsWf
    rwa [hk0] at h
  have hall₂ : Env.EndableOrNoHard D Δ Ξ Ξ Ω₂ := by
    have h : Env.EndableOrNoHard D Δ (Ξ.kill ∅) Ξ Ω₂ := fun {_} {_} hm => hpres₂.endable hm
    rwa [hk0] at h
  have hdrop₂ : Env.AnonDroppable D Δ Ξ Ω₂ := by
    have h : Env.AnonDroppable D Δ (Ξ.kill ∅) Ω₂ :=
      fun {_} {_} hm hb => hpres₂.anonDroppable hm hb
    rwa [hk0] at h
  exact ⟨hbindings₁, hbindings₂, hall₂, hdrop₂, hloanBack⟩

/-- A give-back (`ReorgEnd-MutableBorrow-Kill` or `ReorgEnd-PinnedMutableBorrow-Kill`) preserves
    the phase invariant, given the facts on the written dead borrow. As every
    `ReorgEnd` step of `Reorg-EndLifetimes`, it decides deadness in
    `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}`: its premises and the local facts of the written values are
    given in `Ξ`, the BC ending of the target in `kill(Γ, Α)`; endability and droppability are
    transported in `Ξ` (`Env.EndableOrNoHard.of_hctx_eq`). -/
theorem Env.ReorgInvariant.preserve_giveBack_dead_of {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω))
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {current restored b : Value}
    (hborrow : EnvRead Ω π_b b)
    (hb : Value.GiveBackBorrow ℓ α₀ τ_p_0 τ_p current b)
    (hloan : EnvRead Ω π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hα₀ : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀))
    (hfacts :
      (∀ {Α : BC.LftSet}, (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).WellFormed D Δ
        (Env.hctx (Γ.kill Alpha) Ω) Α true) ∧
      (b.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) →
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).Endable D Δ
          (Env.hctx (Γ.kill Alpha) Ω)) ∧
      BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).toBC b.toBC ∧
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).AllValidLifetimes
        (Γ.extend Ω.hidden []) ∧
      (∀ {Γe : BC.LftCtx}, BC.Ctx.Le (Env.hctx (Γ.kill Alpha) Ω) Γe →
        ∀ {Α : BC.LftSet} {inside : Bool}, Forgettable D Δ Γe Α inside b →
        Forgettable D Δ Γe Α inside (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none)))
    (htoCore : (current.sharedCore D) = τ_c_0)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hsequence : subtypedValSequence D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π_l) Ω.loanSet current
      (τ_f :: τs) restored)
    (htoRestored :
      restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π_l) true)
    (hrestoredEndable :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ (Env.hctx (Γ.kill Alpha) Ω) →
      restored.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω))
    (hlinks : SequenceLinks D Δ
      (Env.hctx (Γ.kill Alpha) Ω) Ω.loanSet current restored)
    (hα_l :
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α'_l (some α_l))
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α'_l restored else restored) Ω₂)
    (hstep : DirectReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω₂)
    (hac : current.ACKept restored)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂)
    (hend₂ : BC.Env.EndLifetimes D (Γ.kill Alpha) Ω₂.toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω₂ ∧
      Ω₂.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω₂) := by
  have hD : D.WellFormed := hinv.wellFormed.declsWf
  have hcontained : Env.ContainedStep (Env.hctx (Γ.kill Alpha) Ω) Ω Ω₂ :=
    .giveBack hborrow hwrite_b ⟨trivial, fun _ => trivial⟩
      ((EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan) hwrite_l
      (fun hc => by
        cases hb with
        | mutBorrow α =>
            have h := hc.1
            rw [BC.LftCtx.kill_eq_of_dead hα₀] at h
            exact ⟨h, hc.2⟩
        | pinned τ_c' =>
            have h := hc.1
            rw [BC.LftCtx.kill_eq_of_dead hα₀] at h
            exact ⟨h, hc.2⟩)
      hsequence hac (by
        cases vis with
        | true => exact ⟨id, id⟩
        | false => exact ⟨id, id⟩)
  obtain ⟨hhidMem, hhw'⟩ :=
    Env.HiddenWfEnd.directReorgEnd_selfref_hctx hstep hcontained hinv.hiddenWf
  have hX := Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha
  have hctx : Env.hctx (Γ.kill Alpha) Ω₂ = Env.hctx (Γ.kill Alpha) Ω :=
    id (ReorgEnd.hctx_eq (.single hstep))
  have hliveΞ : ∀ x ∈ Ω.hidden, x ∈ (Env.hctx (Γ.kill Alpha) Ω).live :=
    fun x hx => (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx)
  have hΞΞ : Env.hctx (Env.hctx (Γ.kill Alpha) Ω) Ω = Env.hctx (Γ.kill Alpha) Ω :=
    Env.hctx_idem _ _
  have hclΞ : BC.Ctx.Le (Env.hctx (Env.hctx (Γ.kill Alpha) Ω) Ω)
      (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_of_eq (Env.hctx_idem _ _)
  have hwfΞ : Env.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω true :=
    hinv.wellFormed.congr_hctx (Env.hctx_idem _ _).symm
      (TyVarCtx.WellFormed.hctx_of_declsWf hinv.wellFormed.declsWf hX hinv.wellFormed.tyVarsWf)
  have hα₀k : BC.LftDead (Γ.kill Alpha) (some α₀) := BC.LftDead.of_extend_nil (BC.LftDead.hctx_iff.mp hα₀)
  have hnewVal : (if vis then Value.fakeMutLoan α'_l restored else restored).AllValidLifetimes
      (Γ.extend Ω.hidden []) := by
    have h := hvalid₂.read hwrite_l.read_written
    rwa [BC.LftCtx.extend_nil_congr Γ hhidMem] at h
  obtain ⟨hdeadWf, hdeadEnd, hdata_b, hdeadVal, hdeadForget⟩ := hfacts
  obtain ⟨hcurHL, hcurAD⟩ := hb.content_fold hborrow hinv.hiddenWf hα₀
  have hrestoredHL : restored.HiddenLive (Env.hctx (Γ.kill Alpha) Ω) := by
    intro η hη
    rw [hsequence.hidden_eq] at hη
    exact hcurHL η hη
  obtain ⟨hbindings₁, hbindings₂, hallΞ₂, hdropΞ₂, hdata_l⟩ :=
    Env.preserve_giveBack_local_dead hD hinv.wellFormed.bindingsWf hinv.endableOrNoHardΞ
      hinv.anonDroppable hinv.allValid
      hborrow hb hloan hdisj hα₀ hdeadWf hdeadEnd hdata_b hdeadVal hdeadForget hwrite_b htoRestored
      hrestoredWf hrestoredHL (hsequence.anchorsDead hcurAD) hrestoredEndable hα_l hwrite_l hnewVal hliveΞ
  have hsourceWf := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow
  have hloanWf := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan
  have hborrowShared :=
    Value.SharedTransform.returnBorrow hD hα₀ hb
      (hdata_b.toCompatRec hD (hdeadWf (Α := ∅)).toBC (hdeadWf (Α := ∅)).toBC_closed).toShape
      htoCore hsourceWf hdeadWf
  have hloanShared :=
    Value.SharedTransform.returnMutLoan (β := α'_l) (vis_l := vis) hD hloanWf
      ((hb.content_wf hsourceWf).change_alpha (hHL := hcurHL)
        fun _ hβ => Or.inl (BC.LftSet.dead_of_mem_filterLe hα₀ hβ)) hcurHL hrestoredWf
      hsequence htoRestored
  have htargetRootWf_b : ∀ {root out : Value},
      Ω.lookup π_b.pos = some root →
      Write root π_b.projs
        (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) out →
      ∃ Α : BC.LftSet, out.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) Α true := by
    intro root out hlook hwrite
    have henv : Ω.update π_b.pos out = Ω₁ := EnvWrite.det (.base hlook hwrite rfl) hwrite_b
    have hreadOut : EnvRead Ω₁ ⟨π_b.pos, []⟩ out := by
      rw [← henv]
      exact EnvRead.base (π := ⟨π_b.pos, []⟩) (Env.lookup_update_self hlook) (.base rfl rfl)
    exact ⟨_, Env.wellFormed_read_at hbindings₁ hreadOut⟩
  have htargetRootWf_l : ∀ {root out : Value},
      Ω₁.lookup π_l.pos = some root →
      Write root π_l.projs
        (if vis then Value.fakeMutLoan α'_l restored else restored) out →
      ∃ Α : BC.LftSet, out.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) Α true := by
    intro root out hlook hwrite
    have henv : Ω₁.update π_l.pos out = Ω₂ := EnvWrite.det (.base hlook hwrite rfl) hwrite_l
    have hreadOut : EnvRead Ω₂ ⟨π_l.pos, []⟩ out := by
      rw [← henv]
      exact EnvRead.base (π := ⟨π_l.pos, []⟩) (Env.lookup_update_self hlook) (.base rfl rfl)
    exact ⟨_, Env.wellFormed_read_at hbindings₂ hreadOut⟩
  have hsharedTransform :=
    Env.SharedTransform.giveBack hwfΞ (Env.hctx_idem _ _) hbindings₁
      hborrow hloan hdisj hwrite_b hwrite_l
      hborrowShared hloanShared hlinks
      htargetRootWf_b htargetRootWf_l
  have hshrLive : ∀ {π π' : Path} {k : LoanId}
      {γ₀ : Lifetime} {σ₀ : BC.Ty}
      {γ γ' : Option Lifetime} {σ σ' : BC.Ty},
      EnvRead Ω π (.shrBorrow k γ₀ σ₀ γ σ) →
      EnvRead Ω₂ π' (.shrBorrow k γ₀ σ₀ γ' σ') →
      BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) γ₀ := by
    intro π π' k γ₀ σ₀ γ γ' σ σ' hread hread'
    exact hnosb hread
  have hsourceSharedUnique : current.SharedLoanUnique := by
    intro Q Q' visQ visQ' k γ γ' inner inner' hread hread'
    have hpath :=
      hinv.wellFormed.slUnique
        (hborrow.append (hb.read_deref hread))
        (hborrow.append (hb.read_deref hread'))
    have hp := congrArg Path.projs hpath
    have hp' := List.append_cancel_left (as := π_b.projs) hp
    exact List.cons.inj hp' |>.2
  have htargetSharedUnique : restored.SharedLoanUnique :=
    hsequence.sharedLoanUnique hsourceSharedUnique
  have hreserved := Env.returnReservedTransport (edge := .deref)
    hborrow hloan (by cases hb with | mutBorrow | pinned => rfl) hb.childAt
    rfl (fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    hdisj hwrite_b hwrite_l hdata_b hdata_l
    (hlinks.returned_reservedRecords vis α'_l)
    (Env.AnnotationsWf.of_wellFormed hinv.wellFormed.bindingsWf)
    (Env.AnnotationsWf.of_wellFormed hbindings₁)
  have hreservedPairs := hreserved.reservedPairs (by
    have h := hwfΞ.reservedPairs_hctx
    simpa only [hΞΞ] using h)
  obtain ⟨symbolOrigin, conditionalOrigin⟩ :=
    hwrite_b.returnedSymbolicOrigins hwrite_l
      (hborrow.append (hb.read_deref (.base rfl rfl)))
      hsequence.subtypeSteps
  have hwf₂ : Env.WellFormed D Δ (Γ.kill Alpha) Ω₂ true := {
    declsWf := hD
    tyVarsWf := hinv.wellFormed.tyVarsWf
    bindingsWf := by simp only [hctx]; exact hbindings₂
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
    rlToRbH := by simp only [hctx]; exact hreservedPairs.rlToRb
    rbToRlH := by simp only [hctx]; exact hreservedPairs.rbToRl
    crlToCrbH := by simp only [hctx]; exact hreservedPairs.crlToCrb
    crbToCrlH := by simp only [hctx]; exact hreservedPairs.crbToCrl
    mlToMbH := by
      simp only [hctx]
      exact Env.giveBack_mlToMb hwfΞ hclΞ hborrow hloan hdisj hwrite_b hwrite_l hlinks
    mbToMlH := by
      simp only [hctx]
      exact Env.giveBack_mbToMl hwfΞ hclΞ hborrow hloan hdisj hwrite_b hwrite_l hlinks
    cmlToCmbH := by
      simp only [hctx]
      intro π' vis' ℓ' Α_c γ τ_f' τs' hr
      have h := Env.giveBack_cmlToCmb (Γ := Env.hctx (Γ.kill Alpha) Ω) (Alpha := ∅)
        hD (by rw [BC.LftCtx.killSet_empty]; exact hwfΞ) (by rw [BC.LftCtx.killSet_empty]; exact hclΞ)
        (by rw [BC.LftCtx.killSet_empty]; exact hbindings₁)
        hborrow hloan hdisj hwrite_b (by rw [BC.LftCtx.killSet_empty]; exact hdata_b) hwrite_l
        (by rw [BC.LftCtx.killSet_empty]; exact hdata_l)
        (by rw [BC.LftCtx.killSet_empty]; exact hlinks) hb hr
      rwa [BC.LftCtx.killSet_empty] at h
    cmbToCmlH := by
      simp only [hctx]
      intro π' ℓ' Α_c γ θ_p_0 θ_p θ_c_0 θ_c v_c hr
      have h := Env.giveBack_cmbToCml (Γ := Env.hctx (Γ.kill Alpha) Ω) (Alpha := ∅)
        hD (by rw [BC.LftCtx.killSet_empty]; exact hwfΞ) (by rw [BC.LftCtx.killSet_empty]; exact hclΞ)
        (by rw [BC.LftCtx.killSet_empty]; exact hbindings₁)
        hborrow hloan hdisj hwrite_b (by rw [BC.LftCtx.killSet_empty]; exact hdata_b) hwrite_l
        (by rw [BC.LftCtx.killSet_empty]; exact hdata_l)
        (by rw [BC.LftCtx.killSet_empty]; exact hlinks) hb hr
      rwa [BC.LftCtx.killSet_empty] at h
    loanUnique := Env.giveBack_loanUnique
      hwfΞ Finset.Subset.rfl hborrow hdisj
      hwrite_b hwrite_l hlinks htargetSharedUnique
    borrowUnique := Env.giveBack_borrowUnique
      hwfΞ hborrow hdisj
      hwrite_b hwrite_l hlinks
    sbToSlH := by
      simp only [hctx]
      exact hsharedTransform.sbToSl hwfΞ hclΞ hshrLive
  }
  have hnosb₂ : Ω₂.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω₂) := by
    rw [hctx]
    exact Env.giveBack_noHardShrBorrow hborrow hb hwrite_b hwrite_l hlinks hnosb
  have hendable₂ : Env.EndableOrNoHard D Δ (Env.hctx (Γ.kill Alpha) Ω₂)
      (Env.hctx (Γ.kill Alpha) Ω₂) Ω₂ :=
    Env.EndableOrNoHard.of_hctx_eq hctx hallΞ₂
  have hdrop₂ : Env.AnonDroppable D Δ (Env.hctx (Γ.kill Alpha) Ω₂) Ω₂ := by
    rw [hctx]
    exact hdropΞ₂
  exact ⟨Env.ReorgInvariant.PreFlip.toReorgV
    (hvf := hinv.varFrozen.two_writes hborrow hwrite_b hwrite_l
      ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).envRead_no_var hborrow (hb.not_frozen hα₀k))
      ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).envRead_no_var hloan
        (fun hf => hα₀k.not_live ((Γ.kill Alpha).frozenLive hf.1)))
      (by simp only [Call.varPayloads])
      (by
        cases hb with
        | mutBorrow | pinned =>
          cases vis with
          | false | true =>
            simpa only [Bool.false_eq_true, ↓reduceIte, Call.varPayloads]
              using Call.sequence_varPayloads hsequence)) ⟨hinv.group, hendable₂,
    hvalid₂, ⟨Ω₂.toBC, rfl, hend₂⟩,
    hwf₂, hdrop₂,
    Env.CyclicResPairsUnderVar.transfer_two_writes hinv.cyclicResPairsUnderVar hinv.wellFormed hwf₂
      hborrow hwrite_b ((hwrite_b.read_disjoint hdisj.symm).mpr hloan) hwrite_l
      ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).envRead_no_var hborrow (hb.not_frozen hα₀k))
      ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).envRead_no_var hloan
        (fun hf => hα₀k.not_live ((Γ.kill Alpha).frozenLive hf.1)))
      (by simp only [Call.varPayloads]) (by simp only [Call.varPayloads])
      (by
        cases hb with
        | mutBorrow | pinned =>
          cases vis with
          | false | true =>
            simpa only [Bool.false_eq_true, ↓reduceIte, Call.varPayloads]
              using Call.sequence_varPayloads hsequence),
    Env.BorrowDepAcyclic.giveBack hinv.borrowDepAcyclic hborrow (by cases hb with | mutBorrow | pinned => rfl) hloan rfl
      hdisj.symm
      hwrite_b hsequence hwrite_l, hhw',
    by
      have h := Env.giveBack_pinnedLinksAt (Γ := Env.hctx (Γ.kill Alpha) Ω) (Alpha := ∅)
        hD (by rw [BC.LftCtx.killSet_empty]; exact hwfΞ)
        (by rw [BC.LftCtx.killSet_empty]; exact hbindings₁)
        hborrow hloan hdisj hwrite_b (by rw [BC.LftCtx.killSet_empty]; exact hdata_b) hwrite_l
        (by rw [BC.LftCtx.killSet_empty]; exact hdata_l)
        (by rw [BC.LftCtx.killSet_empty]; exact hlinks) hwf₂.borrowUnique
        (by rw [BC.LftCtx.killSet_empty]; exact hinv.pinnedLinks.at_hctx)
      rw [BC.LftCtx.killSet_empty, ← hctx] at h
      exact h.toPinnedLinks_hctx, hstep.anchorsAcyclicW hinv.anchorsAcyclic, hstep.upWfPair hinv.upWf⟩,
    hnosb₂⟩

/-- A give-back (`ReorgEnd-MutableBorrow-Kill`) preserves the phase invariant. As every
    `ReorgEnd` step of `Reorg-EndLifetimes`, it decides deadness in
    `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}`: its premises and the local facts of the written values are
    given in `Ξ`, the BC ending of the target in `kill(Γ, Α)`; endability and droppability are
    transported in `Ξ` and lowered (`Env.ReorgInvariant.preserve_giveBack_dead_of`). -/
theorem Env.ReorgInvariant.preserve_giveBack_dead {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω))
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {current restored : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p current))
    (hloan : EnvRead Ω π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hα₀ : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀))
    (hαPending : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α)
    (htoCurrent : current.toBC = τ_c)
    (htoCore : (current.sharedCore D) = τ_c_0)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hsequence : subtypedValSequence D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π_l) Ω.loanSet current
      (τ_f :: τs) restored)
    (htoRestored :
      restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π_l) true)
    (hrestoredEndable :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ (Env.hctx (Γ.kill Alpha) Ω) →
      restored.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω))
    (hlinks : SequenceLinks D Δ
      (Env.hctx (Γ.kill Alpha) Ω) Ω.loanSet current restored)
    (hα_l :
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α'_l (some α_l))
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α'_l restored else restored) Ω₂)
    (hstep : DirectReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω₂)
    (hac : current.ACKept restored)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂)
    (hend₂ : BC.Env.EndLifetimes D (Γ.kill Alpha) Ω₂.toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω₂ ∧
      Ω₂.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω₂) :=
  hinv.preserve_giveBack_dead_of hnosb hborrow (.mutBorrow α) hloan hdisj hα₀
    (Env.giveBack_mutBorrow_facts hinv.wellFormed.declsWf hinv.wellFormed.bindingsWf hinv.allValid
      hborrow hαPending htoCurrent htoCore)
    htoCore hwrite_b hsequence htoRestored hrestoredWf hrestoredEndable hlinks hα_l hwrite_l
    hstep hac hvalid₂ hend₂

end BorrowCheck.LLBCA

end
