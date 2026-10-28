/-
  BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype — LLBCα well-formedness is
  preserved by LLBCα subtyping.

  `Value.WellFormed.subtype_of_le` transports `Value.WellFormed` along a
  `Subtype` step together with a lifetime-context weakening `BC.Ctx.Le`, and
  `Value.WellFormed.subtype` is its ambient-context specialisation. This is a
  statement about well-formedness only; the shared-view preservation theorems
  that also travel along `Subtype` live in
  `Typing/SharedViewPreservation.lean`, which imports this module.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.BC.Proofs.ExtMonoGen
public import BorrowCheck.LLBCA.Proofs.Typing.StrictIslands

@[expose] public section

namespace BorrowCheck.LLBCA


/-- `subtypeSequence.wellFormedL` for closed well-formedness. -/
theorem subtypeSequence.wellFormed {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    (hD : D.WellFormed) {τ_f : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    (hwf : BC.Value.WellFormed D Δ.toBC τ_f) :
    ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ := by
  induction τs generalizing τ_f with
  | nil => intro τ hτ; simp at hτ
  | cons τ₀ τs ih =>
      intro τ hτ
      have hwf₀ : BC.Value.WellFormed D Δ.toBC τ₀ := hseq.1.wf_fwd hD hwf
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact hwf₀
      · exact ih hseq.2 hwf₀ τ hmem

/-- `CompatType.wellFormedL_target` for closed well-formed layouts. -/
theorem CompatType.wellFormedLayout_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead) (hcompat : CompatType D v τ) :
    BC.Value.WellFormedLayout D Δ.toBC τ :=
  BC.Compat.wfLayout_fwd hcompat hD (hwf.weak hD).toBCWF.toLayout

private theorem BC.Ctx.Le.trans {Γ Γ' Γ'' : BC.LftCtx}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ'' : BC.Ctx.Le Γ' Γ'') :
    BC.Ctx.Le Γ Γ'' :=
  ⟨fun c hc => hΓ'Γ''.lftLe (hΓΓ'.1 c hc),
    fun x hdead => hΓ'Γ''.lftDead (hΓΓ'.2 x hdead)⟩
private theorem Values.WellFormed.of_get {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].WellFormed D Δ Γ Α allowDead) :
    Values.WellFormed D Δ Γ Α vs allowDead := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨by
          convert h 0 (by simp) using 1
          simp only [List.getElem_cons_zero],
        ih (fun i hi => by
          convert h (i + 1)
            (by simpa using Nat.succ_lt_succ hi) using 1
          simp only [List.getElem_cons_succ])⟩

/-- A justification against `Α` retargets to one against `Αw`. -/
private theorem retarget_through {Γ : BC.LftCtx} {α : Option Lifetime} {Α Αw : BC.LftSet}
    (hret : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Αw, BC.LftLe Γ β γ)
    (h : BC.LftDead Γ α ∨ ∃ γ ∈ Α, BC.LftLe Γ α γ) :
    BC.LftDead Γ α ∨ ∃ γ ∈ Αw, BC.LftLe Γ α γ := by
  rcases h with hd | ⟨γ, hγ, hle⟩
  · exact Or.inl hd
  · rcases hret γ hγ with hd | ⟨δ, hδ, hle'⟩
    · exact Or.inl (hd.leDead hle)
    · exact Or.inr ⟨δ, hδ, BC.LftLe.trans hle hle'⟩

/-- Retargeting survives killing a lifetime. -/
private theorem retarget_kill {Γ : BC.LftCtx} {μ : Option Lifetime} {Α Αw : BC.LftSet}
    (hret : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Αw, BC.LftLe Γ β γ) :
    ∀ β ∈ Α, BC.LftDead (Γ.kill μ) β ∨ ∃ γ ∈ Αw, BC.LftLe (Γ.kill μ) β γ := by
  intro β hβ
  have hle := BC.Ctx.Le.kill_self Γ μ
  rcases hret β hβ with hd | ⟨γ, hγ, hβγ⟩
  · exact Or.inl (hle.lftDead hd)
  · exact Or.inr ⟨γ, hγ, hle.lftLe hβγ⟩

/-- A derivation index `Α` retargeting (in `Γ'`) to a well-formedness index
    `Αw` makes the derivation's filter in `Γ` retarget to the well-formedness
    filter in `Γ'`. -/
theorem BC.LftSet.filterLe_ctxLe_retarget_to {Γ Γ' : BC.LftCtx} (hΓ : BC.Ctx.Le Γ Γ')
    {μ : Option Lifetime} {Α Αw : BC.LftSet}
    (hret : ∀ β ∈ Α, BC.LftDead Γ' β ∨ ∃ γ ∈ Αw, BC.LftLe Γ' β γ) :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α,
      BC.LftDead Γ' β ∨ ∃ γ ∈ BC.LftSet.filterLe Γ' μ Αw, BC.LftLe Γ' β γ := by
  intro β hβ
  rcases BC.LftSet.filterLe_ctxLe_retarget hΓ β hβ with hd | ⟨γ, hγ, hle⟩
  · exact Or.inl hd
  · rcases BC.LftSet.filterLe_retarget hret γ hγ with hd | ⟨δ, hδ, hle'⟩
    · exact Or.inl (hd.leDead hle)
    · exact Or.inr ⟨δ, hδ, BC.LftLe.trans hle hle'⟩

/-- Keeping the lifetimes (up to dead ones) extends to a common inserted lifetime. -/
private theorem kept_insert {Γ : BC.LftCtx} {α : Option Lifetime} {Α Αw : BC.LftSet}
    (hret : ∀ β ∈ Α, BC.LftDead Γ β ∨ β ∈ Αw) :
    ∀ β ∈ insert α Α, BC.LftDead Γ β ∨ β ∈ insert α Αw := by
  intro β hβ
  rcases Finset.mem_insert.mp hβ with rfl | hβ
  · exact Or.inr (Finset.mem_insert_self _ _)
  · exact (hret β hβ).imp_right Finset.mem_insert_of_mem

/-- Keeping the lifetimes (up to dead ones) is a retargeting. -/
private theorem kept_weak {Γ : BC.LftCtx} {Α Αw : BC.LftSet}
    (hret : ∀ β ∈ Α, BC.LftDead Γ β ∨ β ∈ Αw) :
    ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Αw, BC.LftLe Γ β γ :=
  (AlphaRetargetHidden.of_kept (S := ∅) hret).weak

/-- A derivation index `Α` kept (up to dead lifetimes, in `Γ'`) in a well-formedness
    index `Αw` makes the derivation's filter in `Γ` kept in the well-formedness filter
    in `Γ'`. -/
theorem BC.LftSet.filterLe_ctxLe_kept_to {Γ Γ' : BC.LftCtx} (hΓ : BC.Ctx.Le Γ Γ')
    {μ : Option Lifetime} {Α Αw : BC.LftSet}
    (hret : ∀ β ∈ Α, BC.LftDead Γ' β ∨ β ∈ Αw) :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α,
      BC.LftDead Γ' β ∨ β ∈ BC.LftSet.filterLe Γ' μ Αw := by
  intro β hβ
  rcases BC.LftSet.filterLe_ctxLe hΓ β hβ with hmem | hdead
  · obtain ⟨hl, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hmem
    rcases hret γ hγ with hd | hγw
    · exact Or.inl (hd.leDead hβγ)
    · exact Or.inr (BC.LftSet.mem_filterLe.mpr ⟨hl, hle, γ, hγw, hβγ⟩)
  · exact Or.inl hdead

/-- A pinned relation extended by a step binding nothing. -/
private theorem Pin.tail_ext {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b c : BC.Value} (h : Pin D Δ (.ext Γ₀) Α m a b)
    (hs : BC.ExtSubtype D Δ.toBC (.ext Γ₀) Α m b c) : Pin D Δ (.ext Γ₀) Α m a c :=
  Relation.ReflTransGen.tail h ⟨∅, by rw [Chain.empty_ctx]; exact hs⟩

/-- **A regular chain in `ext(Γ)` is a pinned relation in `shared-strict` in a one-way
    weakening `Γ'`**: each step binding `X` is a `shared-strict` step
    (`ExtSubtype.regular_to_shared`) carried to `⟨Γ', X, ∅⟩` by the shared-mode branch of
    `BC.ExtSubtype.mono_gen` (no cone condition). -/
theorem Chain.toPin_mono {Δ : TyVarCtx} (hD : D.WellFormed) {Γ Γ' : BC.LftCtx}
    (hle : BC.Ctx.Le Γ Γ') {Y : LftMultiset} {Α : BC.LftSet} {a b : BC.Value}
    (hw : BC.Value.WellFormed D Δ.toBC a) (h : Chain D Δ (.ext Γ) Y Α .regular a b) :
    Pin D Δ (.ext Γ') Α .sharedStrict a b := by
  have H := Chain.induction_ext
    (P := fun c => BC.Value.WellFormed D Δ.toBC c ∧ Pin D Δ (.ext Γ') Α .sharedStrict a c) h
    ⟨hw, Relation.ReflTransGen.refl⟩ (fun X _ a' b' hab hP => by
      have hwb := hab.wf_fwd hD hP.1
      have hstep := BC.ExtSubtype.mono_gen.1
        (BC.ExtSubtype.regular_to_shared BC.ExtSubtypeMode.isShared_sharedStrict hab) hD hP.1 hwb
        ⟨Γ', X, ∅⟩ Α .sharedStrict
        ⟨hle, subset_rfl, subset_rfl, subset_rfl, fun _ _ h => absurd h (Finset.notMem_empty _)⟩
        (Or.inl BC.ExtSubtypeMode.isShared_sharedStrict) (fun _ hβ => Or.inl hβ) (.refl _)
        (fun _ hm => by cases hm)
      exact ⟨hwb, Relation.ReflTransGen.tail hP.2 ⟨X, by rw [Chain.ext_ctx]; exact hstep⟩⟩)
  exact H.2

/-- `Value.WellFormed.subtype_of_le` with the derivation's index `Α` decoupled
    from the well-formedness index `Αw`: every lifetime of `Α` need only be dead or
    kept in `Αw` in the weaker context. (A mere retargeting `β ≤ γ ∈ Αw` is not
    enough: the justifier of a hidden target loan in `Α` could be retargeted to a
    lifetime hidden in the payload, which its `has_type` premises may not use.) -/
theorem Value.WellFormed.subtype_of_le_retarget {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ : BC.LftCtx} {Γ' : LftCtx} {Α Αw : BC.LftSet} {Λ : Finset LoanId}
    {v v' : Value} (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (hret : ∀ β ∈ Α, BC.LftDead Γ' β ∨ β ∈ Αw)
    (hwf : v.WellFormed D Δ Γ' Αw true)
    (hsub : Subtype D Δ (.ext Γ) Α Λ v v') :
    v'.WellFormed D Δ Γ' Αw true := by
  /- The derivation's index `Α` and the well-formedness index are decoupled:
     behind a borrow the derivation filters in `Γ` while well-formedness filters
     in `Γ'`, so only keeping (up to dead lifetimes) from the former to the latter
     survives. -/
  /- The typings `has_type` and the LLBCα forgettability premises bind lifetimes, and only
     transport between mutually weakening contexts (`HasType.mono`, `Forgettable.mono`):
     hence the reverse weakening `hΓ'Γ`. -/
  revert Αw
  suffices H : (BC.ExtLftCtx.ext Γ : BC.ExtLftCtx) = .ext Γ → ∀ Αw : BC.LftSet,
      (∀ β ∈ Α, BC.LftDead Γ' β ∨ β ∈ Αw) →
      v.WellFormed D Δ Γ' Αw true → v'.WellFormed D Δ Γ' Αw true from H rfl
  apply Subtype.rec (t := hsub)
    (motive := fun Α _ v v' _ => (BC.ExtLftCtx.ext Γ : BC.ExtLftCtx) = BC.ExtLftCtx.ext Γ →
      ∀ Αw : BC.LftSet,
      (∀ β ∈ Α, BC.LftDead Γ' β ∨ β ∈ Αw) →
      v.WellFormed D Δ Γ' Αw true → v'.WellFormed D Δ Γ' Αw true)
  case refl =>
    intros
    subst_vars
    assumption
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ hΓx Αw hret hwf
    clear hΓx
    exact ih₁₂ rfl Αw hret (ih₀₁ rfl Αw hret hwf)
  case literalValue | symbolicElim | symbolicSubtype =>
    intros
    subst_vars
    trivial
  case fnPtr =>
    intro Α Λ v v' f τs τ_fn τ'_fn τ_fn_0 n' C' τs' τ' hv hv' hshape hs hΓx Αw hret hwf
    clear hΓx
    subst hv; subst hv'
    obtain ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ'', hτ0, hsig, hwfτ, hwfs, hsym, hvalid, hmove,
      hforget, hfresh, hpin, hw0, -⟩ := hwf
    exact ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ'', hτ0, hsig,
      hs.wf_fwd hD hwfτ, hwfs, hsym, hvalid, hmove, hforget, hfresh,
      (by
        -- TODO(exadt-w3): the well-formedness pin `Γ' ⊢ τ_fn_0 ≤^& τ'_fn` is PLAIN BC shared
        -- subtyping, the premise of `Subtype-FnPtr` is EXTENDED regular subtyping
        -- `ext(Γ) ⊢ τ_fn ≤ τ'_fn`. Needs either the metatheory "extended regular subtyping in
        -- `ext(Γ)` between function-pointer-shaped types is plain shared subtyping" (a derivation
        -- may cross loans: `-MutableLoan-Right` / `-Dead-Left`, `-ReservedLoan-Dead-Right` /
        -- `-Activate`, so it is mutual with `ExtForgettable` → `BC.Forgettable` on such types),
        -- or the pin stated with extended subtyping (`ext(Γ) ⊢ τ_fn_0 ≤_shared-strict τ_fn`, as
        -- `SharedSubtype-FnPtr` reads it; then `regular_to_shared`, `mono_ext`, `trans_ext`):
        -- a well-formedness change, decision D-FNPIN (exadt-par-w2.md, session 12).
        sorry),
      hw0, _, _, _, _, hshape⟩
  case ifThenElse =>
    intro Α Λ source target v v' s b τ_i_0 τ τ' hv hv' hinner ht ih hΓx Αw hret hwf
    clear hΓx
    subst source; subst target
    have hinnerWf := ih rfl Αw hret hwf.1
    exact ⟨hinnerWf, ht.wf_fwd hD hwf.2.1,
      (hwf.2.2.1.subtype hD hinner hwf.1 hinnerWf).compat
        (ht.toCompatRec hD hwf.2.1.toL),
      Pin.tail_ext hwf.2.2.2.1 (((ht.regular_to_shared BC.ExtSubtypeMode.isShared_sharedStrict
        ).shared_change_alpha BC.ExtSubtypeMode.isShared_sharedStrict ∅).mono_ext hD hΓΓ'
          hwf.2.1),
      hwf.2.2.2.2⟩
  case mutBorrow =>
    intro Α Λ v v' ℓ α₀ α β τ_p_0 τ_p τ'_p v_c v'_c
      hv hv' hα hpromise hsubInner ih hΓx Αw hret hwf
    clear hΓx
    rw [BC.ExtLftCtx.seal_ext] at hpromise
    subst v
    subst v'
    rcases hwf with ⟨hlft, hcompat, hpin, hwfInner, hwfP⟩
    have hwfP' := hpromise.wf_bwd hD hwfP
    have hwfOut := ih rfl _ (BC.LftSet.filterLe_ctxLe_kept_to hΓΓ' hret) hwfInner
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe hα) hlft,
      (hcompat.subtype hD hsubInner hwfInner hwfOut).compat
        (BC.Compat.symm (hpromise.toCompatRec hD hwfP'.toL)),
      BC.ExtSubtype.trans_ext (hpromise.mono_ext hD hΓΓ' hwfP') hpin, hwfOut, hwfP'⟩
  case deadMutBorrow =>
    intro Α Λ v v' α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c ηs
      hv hv' hα hpromise hcurrent hΓx Αw hret hwf
    clear hΓx
    rw [BC.ExtLftCtx.seal_ext] at hpromise
    subst v
    subst v'
    obtain ⟨hpc, hdead, hwfP, hwfC, hsub, hshr, hwfC₀⟩ := hwf
    have hwfP' := hpromise.wf_bwd hD hwfP
    have hwfC' : BC.Value.WellFormed D Δ.toBC τ'_c :=
      hcurrent.wf_fwd hD hwfC
    exact ⟨BC.Compat.trans (hpromise.toCompatRec hD hwfP'.toL)
        (BC.Compat.trans hpc (hcurrent.toCompatRec hD hwfC.toL)),
      BC.LftDead.leDead hdead (hΓΓ'.lftLe hα), hwfP', hwfC',
      BC.ExtSubtype.trans_ext (hpromise.mono_ext hD hΓΓ' hwfP') hsub,
      Relation.ReflTransGen.trans hshr (Chain.toPin_mono hD hΓΓ' hwfC hcurrent),
      hwfC₀⟩
  case shrBorrow =>
    intro Α Λ v v' ℓ α₀ τ₀ α β τ τ'
      hv hv' hα hshared hΓx Αw hret hwf
    clear hΓx
    rw [BC.ExtLftCtx.seal_ext] at hshared
    subst v
    subst v'
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe hα) hwf.1,
      (by
        -- TODO(exadt-w3): FALSE as stated (decision D-SBVIEW, exadt-par-w2.md, session 12):
        -- the view `τ₀ ≤ τ` is in `shared-exists(α)`, the premise `τ ≤ τ'` in
        -- `shared-exists(β)` with `β < α`. For a struct `S` with one existential `η` and field
        -- `&η u32`: `S ≤_{shared-exists(α)} cons(S, &α u32)` (`-Adt-Struct-View`) and
        -- `cons(S, &α u32) ≤_{shared-exists(β)} cons(S, &α u32)` (refl), but
        -- `S ≤_{shared-exists(β)} cons(S, &α u32)` is underivable (the view instantiates `η`
        -- at `β`, and `&β u32 ≤ &α u32` needs `β ≥ α`). Needs the well-formedness clause
        -- of shared borrows restated (e.g. at the borrow level, `&α₀ τ₀ ≤ &α τ`, which
        -- composes with the rule's step by ExtSubtype-SharedBorrow and ExtSubtype-Trans).
        sorry),
      hwf.2.2.1,
      hshared.wf_fwd hD hwf.2.2.2⟩
  case deadShrBorrow =>
    intro Α Λ v v' α β τ₀ τ τ' hv hv' hα hshared hΓx Αw hret hwf
    clear hΓx
    rw [BC.ExtLftCtx.seal_ext] at hshared
    subst v
    subst v'
    exact ⟨BC.LftDead.leDead hwf.1 (hΓΓ'.lftLe hα),
      hshared.wf_fwd hD hwf.2.1,
      (by
        -- TODO(exadt-w3): FALSE as stated, as for `shrBorrow` (decision D-SBVIEW,
        -- exadt-par-w2.md, session 12): the `shared-exists(α)` view does not compose with the
        -- `shared-exists(β)` premise when `β < α`.
        sorry), hwf.2.2.2⟩
  case mutLoan =>
    intro Α Λ v v' vis vis' ℓ α₀ α β τ_f τs τs'
      hv hv' hα hprefix hseq hdead hΓx Αw hret hwf
    clear hΓx
    subst v
    subst v'
    exact ⟨BC.LftLe.trans hwf.1 (hΓΓ'.lftLe hα),
      fun hvis => hΓΓ'.lftDead (hdead hvis),
      (hseq.mono_ext hD hΓΓ' hwf.2.2.2.1).retarget_alpha (kept_weak hret), hwf.2.2.2.1,
      subtypeSequence.wellFormed hD hseq hwf.2.2.2.1⟩
  case cyclicMutLoan =>
    /- Subtype-CyclicMutableLoan mirrors Subtype-MutableLoan, minus the initial
       lifetime: a cyclic loan has none, so there is no `LftLe` conjunct to
       transport. -/
    intro Α Λ v v' vis vis' ℓ Α_c α β τ_f τs τs'
      hv hv' hα hprefix hseq hdead hΓx Αw hret hwf
    clear hΓx
    subst v
    subst v'
    exact ⟨fun hvis => hΓΓ'.lftDead (hdead hvis), hwf.2.1,
      (hseq.mono_ext hD hΓΓ' hwf.2.2.2.1).retarget_alpha (kept_weak hret), hwf.2.2.2.1,
      subtypeSequence.wellFormed hD hseq hwf.2.2.2.1⟩
  case cyclicMutBorrow =>
    /- Subtype-CyclicMutableBorrow mirrors Subtype-DeadMutableBorrow: the
       promise moves contravariantly, the current type covariantly, and the
       retained value is subtyped and typed at the new current type. -/
    intro Α Λ v v' ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c v'_c
      hv hv' hα hpromise hcurrent hcontent htype ih hΓx Αw hret hwf
    clear hΓx
    rw [BC.ExtLftCtx.seal_ext] at hpromise
    subst v
    subst v'
    obtain ⟨hpc, hdead, -, hwfInner, hwfP, hwfC, hsub, hshr, hwfC₀⟩ := hwf
    have hwfInner' : v'_c.WellFormed D Δ Γ' Α_c true :=
      ih rfl Α_c (fun _ hβ => Or.inr hβ) hwfInner
    have hwfP' := hpromise.wf_bwd hD hwfP
    have hwfC' : BC.Value.WellFormed D Δ.toBC τ'_c :=
      hcurrent.wf_fwd hD hwfC
    exact ⟨BC.Compat.trans (hpromise.toCompatRec hD hwfP'.toL)
        (BC.Compat.trans hpc (hcurrent.toCompatRec hD hwfC.toL)),
      BC.LftDead.leDead hdead (hΓΓ'.lftLe hα),
      htype.mono hΓΓ' hΓ'Γ,
      hwfInner', hwfP', hwfC',
      BC.ExtSubtype.trans_ext (hpromise.mono_ext hD hΓΓ' hwfP') hsub,
      Pin.tail_ext hshr ((hcurrent.regular_to_shared BC.ExtSubtypeMode.isShared_sharedStrict
        ).mono_ext hD hΓΓ' hwfC),
      hwfC₀⟩
  case virtualMutLoan =>
    intro Α Λ v v' v_inner v'_inner α₀ α β τ_f
      τs τs' hv hv' hα hprefix hsubInner hseq hbase
      hforget ih hΓx Αw hret hwf
    clear hΓx
    subst v
    subst v'
    exact ⟨ih rfl Αw hret hwf.1,
      BC.LftLe.trans hwf.2.1 (hΓΓ'.lftLe hα),
      (by
        have hb : HasType D Δ (Γ.kill (some α₀)) Α v'_inner τ_f := by
          exact HasType.of_kill_ctx hbase
        have hb' : HasType D Δ (Γ'.kill (some α₀)).toLftCtx Α v'_inner τ_f := by
          rw [LftCtx.kill_toLftCtx]
          exact hb.mono (hΓΓ'.kill _) (hΓ'Γ.kill _)
        refine hb'.retarget_alpha_hidden (fun _ hγ => Multiset.mem_toFinset.mpr hγ)
          (AlphaRetargetHidden.of_kept fun γ hγ => ?_)
        rcases hret γ hγ with hd | hm
        · left
          rw [LftCtx.kill_toLftCtx]
          exact (BC.Ctx.Le.kill_self _ _).lftDead hd
        · exact Or.inr hm),
      (hseq.mono_ext hD hΓΓ' hwf.2.2.2.2.2.1).retarget_alpha (kept_weak hret),
      hforget.mono hΓΓ' hΓ'Γ,
      hwf.2.2.2.2.2.1,
      subtypeSequence.wellFormed hD hseq hwf.2.2.2.2.2.1⟩
  case fakeMutLoan =>
    intro Α Λ v v' v_inner v'_inner α β
      hv hv' hα hsubInner ih hΓx Αw hret hwf
    clear hΓx
    subst v
    subst v'
    exact ih rfl Αw hret hwf
  case fakeMutLoanDeadLeft =>
    intro Α Λ v v' v_inner α hv hdead hsubInner ih hΓx Αw hret hwf
    clear hΓx
    subst v
    exact ih rfl Αw hret hwf
  case shrLoan =>
    intro Α Λ v v' v_inner v'_inner vis vis' ℓ α β
      hv hv' hα hvisible hhidden hsubInner ih hΓx Αw hret hwf
    clear hΓx
    subst v
    subst v'
    try simp only [BC.LftVar.monadLift_eq_ofOpt] at hα hhidden
    /- The source's own hiding justification is needed only for an unchanged hidden
       loan; otherwise `hhidden` supplies the target's obligation verbatim. -/
    obtain ⟨hwfJ, hwfInner⟩ := hwf
    have hhidden' : vis' = false → (vis = false ∧ β = α) ∨
        BC.LftDead Γ' (β) ∨
          ∃ γ ∈ Αw, BC.LftLe Γ' (β) γ := fun hvis =>
      (hhidden hvis).imp_right (fun h => retarget_through (kept_weak hret)
        (h.imp hΓΓ'.lftDead (fun ⟨γ, hγ, hle, _⟩ => ⟨γ, hγ, hΓΓ'.lftLe hle⟩)))
    cases vis with
    | true =>
        cases vis' with
        | true =>
            /- Widen the source payload's index by `β`, subtype, then drop `α` from the
               target payload's index: `α ≤ β`, and `β` is `α` or not hidden in it. -/
            have hwf₁ : v_inner.WellFormed D Δ Γ' (insert α (insert β Αw)) true :=
              hwfInner.mono_alpha (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
            have hret₁ : ∀ x ∈ insert β Α,
                BC.LftDead Γ' x ∨ x ∈ insert α (insert β Αw) := fun x hx =>
              (kept_insert hret x hx).imp_right Finset.mem_insert_of_mem
            refine ⟨by simp, (ih rfl _ hret₁ hwf₁).change_alpha_core (fun x hx => ?_)⟩
            rcases Finset.mem_insert.mp hx with hxα | hx
            · rw [hxα]
              rcases hvisible rfl with hβα | hnotHidden
              · exact Or.inr (Or.inl (hβα ▸ Finset.mem_insert_self _ _))
              · exact Or.inr (Or.inr ⟨β, Finset.mem_insert_self _ _,
                  fun a ha hm => hnotHidden a ha (Multiset.mem_toFinset.mp hm),
                  hΓΓ'.lftLe hα⟩)
            · exact Or.inr (Or.inl hx)
        | false =>
            /- Subtype at `α :: Αw`, then drop `α` from the target payload's index: the
               rule's justifier `γ ∈ Α` of the hidden target loan is kept in `Αw` (or
               dead) and not hidden in the target payload. -/
            have hret₁ : ∀ x ∈ Α, BC.LftDead Γ' x ∨ x ∈ insert α Αw := fun x hx =>
              (hret x hx).imp_right Finset.mem_insert_of_mem
            have hjust : BC.LftDead Γ' (β) ∨ ∃ γ ∈ Αw, BC.LftLe Γ' (β) γ := by
              rcases hhidden' rfl with ⟨hbad, -⟩ | h
              · cases hbad
              · exact h
            refine ⟨fun _ => hiddenJustify rfl hjust,
              (ih rfl _ hret₁ hwfInner).change_alpha_core (fun x hx => ?_)⟩
            rcases Finset.mem_insert.mp hx with hxα | hx
            · rw [hxα]
              rcases hhidden rfl with ⟨hbad, -⟩ | hdead | ⟨γ, hγ, hle, hnotHidden⟩
              · cases hbad
              · exact Or.inl ((hΓΓ'.lftDead hdead).leDead (hΓΓ'.lftLe hα))
              · have hαγ : BC.LftLe Γ' α γ := BC.LftLe.trans (hΓΓ'.lftLe hα) (hΓΓ'.lftLe hle)
                rcases hret γ hγ with hdeadγ | hγw
                · exact Or.inl (hdeadγ.leDead hαγ)
                · exact Or.inr (Or.inr ⟨γ, hγw,
                    fun a ha hm => hnotHidden a ha (Multiset.mem_toFinset.mp hm), hαγ⟩)
            · exact Or.inr (Or.inl hx)
    | false =>
        cases vis' with
        | true =>
            exact ⟨by simp, ih rfl _ (kept_insert hret)
              (hwfInner.mono_alpha (Finset.subset_insert _ _))⟩
        | false =>
            refine ⟨fun _ => ?_, ih rfl Αw hret hwfInner⟩
            rcases hhidden' rfl with ⟨-, hβα⟩ | h
            · rw [hβα]
              exact hwfJ rfl
            · exact hiddenJustify rfl h
  case shrLoanDeadLeft =>
    intro Α Λ v v' v_inner vis ℓ α hv hdead hsubInner ih hΓx Αw hret hwf
    clear hΓx
    subst v
    try simp only [BC.LftVar.monadLift_eq_ofOpt] at hdead
    refine ih rfl Αw hret ?_
    obtain ⟨-, hwfInner⟩ := hwf
    cases vis with
    | false => exact hwfInner
    | true =>
        refine hwfInner.change_alpha_core (.of_kept fun γ hγ => ?_)
        rcases Finset.mem_insert.mp hγ with rfl | hγ
        · exact Or.inl (hΓΓ'.lftDead hdead)
        · exact Or.inr hγ
  case box =>
    intro Α Λ v v' v_inner v'_inner hv hv' hsubInner ih hΓx Αw hret hwf
    clear hΓx
    subst v
    subst v'
    exact ih rfl Αw hret hwf
  case tuple =>
    intro Α Λ v v' vs vs' hv hv' hlen hsubs ih hΓx Αw hret hwf
    clear hΓx
    subst v
    subst v'
    exact Values.WellFormed.of_get (fun i hi =>
      ih i (by grind) rfl Αw hret (Values.WellFormed.get hwf i (by grind)))
  case bot =>
    intro Α Λ v v' v_inner v'_inner τ_b hv hv' hsubInner
      hforget hcompat ih hΓx Αw hret hwf
    clear hΓx
    subst v
    subst v'
    have hin := ih rfl Αw hret hwf
    exact ⟨(hforget.mono hΓΓ' hΓ'Γ).change_alpha_core (.of_kept hret)
        Forgettable.witnessCover_forbidden Forgettable.witnessCover_budget
        Forgettable.witnessCover_hidden, hcompat, hin,
      BC.Compat.wf_fwd hcompat hD (hin.weak hD).toBCWF⟩
  case botBotEmpty =>
    intros
    subst_vars
    rename_i hc _ _ _ _
    exact hc.wf_fwd hD (by assumption)
  case botBotValue =>
    intro Α Λ v v' v_inner w_inner τ τ' hv hv' hcompat hsubInner
      hforget hinnerCompat ih hΓx Αw hret hwf
    clear hΓx
    subst v
    subst v'
    exact ⟨(hforget.mono hΓΓ' hΓ'Γ).change_alpha_core (.of_kept hret)
        Forgettable.witnessCover_forbidden Forgettable.witnessCover_budget
        Forgettable.witnessCover_hidden, hinnerCompat, ih rfl Αw hret hwf.2.2.1,
      hcompat.wf_fwd hD hwf.2.2.2⟩
  case virtualMutLoanRight =>
    intro Α Λ v v' v_inner v'_inner α τ_f τs
      hv hv' hlive hsubInner hforget hbase hseq ih hΓx Αw hret hwf
    clear hΓx
    subst v
    subst v'
    have hwfF : BC.Value.WellFormed D Δ.toBC τ_f :=
      hbase.wf_fwd hD
        ((ih rfl Αw hret hwf).weak hD).toBCWF
    exact ⟨ih rfl Αw hret hwf, BC.LftLe.refl rfl,
      (by
        have hb : HasType D Δ (Γ.kill (some α)) Α v'_inner τ_f := by
          exact HasType.of_kill_ctx hbase
        have hb' : HasType D Δ (Γ'.kill (some α)).toLftCtx Α v'_inner τ_f := by
          rw [LftCtx.kill_toLftCtx]
          exact hb.mono (hΓΓ'.kill _) (hΓ'Γ.kill _)
        refine hb'.retarget_alpha_hidden (fun _ hγ => Multiset.mem_toFinset.mpr hγ)
          (AlphaRetargetHidden.of_kept fun γ hγ => ?_)
        rcases hret γ hγ with hd | hm
        · left
          rw [LftCtx.kill_toLftCtx]
          exact (BC.Ctx.Le.kill_self _ _).lftDead hd
        · exact Or.inr hm),
      (hseq.mono_ext hD hΓΓ' hwfF).retarget_alpha (kept_weak hret),
      hforget.mono hΓΓ' hΓ'Γ,
      hwfF,
      subtypeSequence.wellFormed hD hseq hwfF⟩
  case fakeMutLoanRight =>
    intro Α Λ v v' v_inner v'_inner α hv hv' hsubInner ih hΓx Αw hret hwf
    clear hΓx
    subst v
    subst v'
    exact ih rfl Αw hret hwf
  case shrLoanRight =>
    intro Α Λ v v' v_inner v'_inner vis ℓ α hv hv' hfresh
      _hvalueFresh hhidden hsubInner ih hΓx Αw hret hwf
    clear hΓx
    subst v
    subst v'
    cases vis with
    | false =>
        refine ⟨fun hvis => ?_, ih rfl Αw hret hwf⟩
        obtain ⟨β, hβ, hle⟩ := hhidden hvis
        exact hiddenJustify rfl
          (retarget_through (kept_weak hret) (Or.inr ⟨β, hβ, hΓΓ'.lftLe hle⟩))
    | true =>
        exact ⟨fun hvis => absurd hvis (by simp),
          ih rfl _ (kept_insert hret) (hwf.mono_alpha (Finset.subset_insert _ _))⟩
  case virtualMutLoanDeadLeft =>
    intro Α Λ v v' v_inner α₀ α τ_f τ_seq vl
      hv hdead hlen hfirst hlast hsubs htos ih hΓx Αw hret hwf
    clear hΓx
    subst v
    have hchain : ∀ i, (hi : i ≤ (τ_f :: τ_seq).length) →
        (vl.get ⟨i, by rw [hlen]; omega⟩).WellFormed D Δ Γ' Αw true := by
      intro i hi
      induction i with
      | zero =>
          simpa [hfirst] using hwf.1
      | succ i ihIndex =>
          exact ih i (Nat.lt_of_succ_le hi) rfl Αw hret
            (ihIndex (Nat.le_of_succ_le hi))
    have hlastWf :=
      hchain (τ_f :: τ_seq).length (Nat.le_refl _)
    simpa only [List.get_eq_getElem, hlast] using hlastWf
  case adt =>
    intro Α Λ v v' T n cons cons' αs αs' τs τs' vs vs' ηs
      hv hv' hshape hshape' hlenττ' hcompatτ hbcsub hlen hfieldsub hfieldTypes ih hΓx Αw hret hwf
    clear hΓx
    subst v
    subst v'
    obtain ⟨⟨T_d, hd, _, hlenα, hlenτ, hnlt, hconsη, hctor⟩, hvsWf, hargs⟩ := hwf
    have hηsrc : ηs = [] ∨ ηs.length = (T_d.ctorExists n).length := by
      cases cons with
      | true => exact hconsη rfl
      | false => exact Or.inr ((hctor _ rfl).2.2 rfl).2.1
    have hwfs : ∀ j (hj : j < τs'.length), BC.Value.WellFormed D Δ.toBC τs'[j] := fun j hj =>
      (hcompatτ j (by omega)).wf_fwd hD (hargs _ (List.getElem_mem (by omega)))
    have hlenα' : ∀ lfts, αs' = some lfts → lfts.length = T_d.lifetimes.length := by
      intro lfts he
      have hc : cons' = false := by
        cases cons' with
        | false => rfl
        | true => simp [he] at hshape'
      obtain ⟨Td, lfts', he', hd', hl, _⟩ := hfieldTypes hc
      obtain rfl := hd.unique hd'
      have hh : lfts = lfts' := Option.some.inj (he.symm.trans he')
      simpa only [hh] using hl
    have hargs' : ∀ τ ∈ τs', BC.Value.WellFormed D Δ.toBC τ := by
      intro τ hτ
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact hwfs j hj
    have hwfAdt' : BC.Value.WellFormedLayout D Δ.toBC
        (.adt T ((αs'.getD (List.replicate T_d.lifetimes.length none)).map BC.LftVar.ofOpt)
          τs') := by
      refine BC.Value.WellFormedLayout.adt_iff.mpr
        ⟨⟨T_d, hd, ?_, hlenτ.symm.trans hlenττ'⟩, fun τ hτ => (hargs' τ hτ).toLayout, ?_⟩
      · cases αs' with
        | none => simp
        | some lfts => simpa using (hlenα' lfts rfl).symm
      · intro α hα
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα
        cases a <;> trivial
    have hshapes : τs.map BC.Value.shape = τs'.map BC.Value.shape := by
      apply List.ext_getElem
      · simpa only [List.length_map] using hlenττ'
      · intro j hj hj'
        simpa only [List.getElem_map] using (hcompatτ j (by simpa using hj)).toShape
    have hvs'Wf : Values.WellFormed D Δ Γ' Αw vs' true :=
      Values.WellFormed.of_get (fun k hk =>
        ih k (by omega) rfl Αw hret (Values.WellFormed.get hvsWf k (by omega)))
    simp only [Value.WellFormed]
    refine ⟨⟨T_d, hd, hshape', hlenα',
      hlenττ'.symm.trans hlenτ, ?_⟩,
      hvs'Wf, hargs'⟩
    refine ⟨hnlt, fun _ => hηsrc, fun τf' hτf' => ?_⟩
    -- the declared field types at the source arguments have the same shapes
    -- as those at the target arguments
    set τf := T_d.fieldTypes n (αs.getD (List.replicate T_d.lifetimes.length none)) τs
      (ηs.map some) with hτfDef
    have hshapesf :=
      BC.TypeDecl.fieldTypes_shape (T_d := T_d) (n := n)
        (αs := αs.getD (List.replicate T_d.lifetimes.length none)) (γs := ηs.map some)
        hshapes hτf'
    obtain ⟨hlenvs, hcompat, _⟩ := hctor τf hτfDef.symm
    have hlenf : τf.length = τf'.length :=
      BC.Values.shape_map_length hshapesf
    refine ⟨by omega, fun k hk hk' => ?_, fun hconsFalse => ?_⟩
    · -- `CompatType` only constrains shapes, and both steps preserve them
      have hkSource : k < vs.length := by omega
      have hkf : k < τf.length := by omega
      have hcompatSource : CompatType D vs[k] τf[k] :=
        hcompat k hkSource hkf
      have hwfSource := Values.WellFormed.get hvsWf k hkSource
      have hcompatTarget : CompatType D vs'[k] τf[k] :=
        hcompatSource.subtype hD (hfieldsub k hkSource) hwfSource
          (Values.WellFormed.get hvs'Wf k (by omega))
      have hwfτf' : ∀ k (hk : k < τf'.length),
          BC.Value.WellFormedLayout D Δ.toBC τf'[k] := by
        subst hτf'
        exact BC.TypeDecl.fieldTypes_wellFormedLayout hD hd hwfAdt' (n := n)
      have hwfτfk := CompatType.wellFormedLayout_target hD hwfSource hcompatSource
      exact hcompatTarget.compat
        (BC.Compat.ofShapeRec hwfτfk.toL (hwfτf' k hk').toL (hwfτfk.closed _)
          ((hwfτf' k hk').closed _)
          (BC.Values.shape_map_getElem hshapesf k hkf hk'))
    · obtain ⟨T_d', lfts, he, hd', _, _, hη, hhas⟩ := hfieldTypes hconsFalse
      obtain rfl := hd.unique hd'
      refine ⟨⟨lfts, he⟩, hη, fun k hk hk' => ?_⟩
      subst αs'
      simp only [Option.getD_some] at hτf'
      exact ((hhas τf' hτf' k hk hk').mono hΓΓ' hΓ'Γ).retarget_alpha_hidden
        (fun _ hγ => Multiset.mem_toFinset.mpr hγ) (AlphaRetargetHidden.of_kept hret)
  case resLoan =>
    intro Α Λ v v' c c' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts'
      hv hv' ha hb hp hi hpre hs hd hf ht hvis ih hΓx Αw hret hwf
    clear hΓx
    rw [BC.ExtLftCtx.seal_ext] at hp
    subst v; subst v'
    have hstep : Subtype D Δ (.ext Γ) Α Λ
        (.resLoan res ℓ α₀ α p c vis β₀ β f ts)
        (.resLoan res' ℓ α₀ α' p' c' vis' β₀ β' f ts') :=
      .resLoan rfl rfl ha hb hp hi hpre hs hd hf ht hvis
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe ha) hwf.1,
      BC.LftLe.trans hwf.2.1 (hΓΓ'.lftLe hb), hwf.2.2.1,
      ih rfl _ (BC.LftSet.filterLe_ctxLe_kept_to hΓΓ' hret) hwf.2.2.2.1, hstatic.2.1,
      hstatic.2.2.1, (hs.mono_ext hD hΓΓ' hstatic.2.2.2.2.1).retarget_alpha (kept_weak hret),
      fun hv => ⟨hΓΓ'.lftDead (hd hv), (ht hv).mono hΓΓ' hΓ'Γ,
        (hf hv).mono hΓΓ' hΓ'Γ⟩,
      fun hv => hΓΓ'.lftDead (hvis hv),
      hstatic.2.2.2.1, hstatic.2.2.2.2.1, fun τ hτ => (hstatic.2.2.2.2.2 τ hτ).1⟩
  case resBorrow =>
    intro Α Λ v v' res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hv hv' ha hb hpre hs hf hres hΓx Αw
      hret hwf
    clear hΓx
    rw [BC.ExtLftCtx.seal_ext] at hf
    subst v; subst v'
    have hstep : Subtype D Δ (.ext Γ) Α Λ
        (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f) (.resBorrow res' ℓ α₀ α' p ts' β₀ β' f₀ f') :=
      .resBorrow rfl rfl ha hb hpre hs hf hres
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    have hcurrent := (weak_latestFuture hstatic.2.1.toL (fun _x _h => ⟨(hstatic.2.2.2.2.2 _x _h).1.toL, (hstatic.2.2.2.2.2 _x _h).2⟩)).2
    exact ⟨BC.LftLe.trans hwf.1 (hΓΓ'.lftLe ha),
      BC.LftLe.trans (hΓΓ'.lftLe hb) hwf.2.1, hwf.2.2.1,
      fun hr => hΓΓ'.lftDead (hres hr),
      (hs.mono_ext hD hΓΓ' hstatic.2.1).retarget_alpha
        (kept_weak (BC.LftSet.filterLe_ctxLe_kept_to hΓΓ' hret)),
      hcurrent.symm.trans hstatic.1,
      BC.ExtSubtype.trans_ext (hf.mono_ext hD hΓΓ' hstatic.2.2.1) hwf.2.2.2.2.2.2.1,
      hstatic.2.1, hstatic.2.2.1, fun τ hτ => (hstatic.2.2.2.2.2 τ hτ).1⟩
  case cyclicResLoan =>
    intro Α Λ v v' c c' vis vis' ℓ Α_c β₀ β β' f ts ts' hv hv' hb hpre hs hd hcontent ih hΓx Αw
      hret hwf
    clear hΓx
    subst v; subst v'
    have hcwf : c'.WellFormed D Δ Γ' Α_c true :=
      ih rfl Α_c (fun _ hβ => Or.inr hβ) hwf.2.2.2.1
    have hcf : Forgettable₀ D Δ (.ext Γ') ∅ true c' := by
      /- TODO(exadt-w3): FALSE as stated (decision D-CRLFORGET, exadt-par-w2.md, session 12):
         the stored `Forgettable₀ (ext Γ') ∅ true c` of the retained content is not carried
         along the content step `c ≤ c'` of Subtype-CyclicReservedLoan. Counterexample:
         `c = MB(ℓ', α₀, α, u32, u32, 42)` (forgettable: `u32 ≤ u32`) and, by
         Subtype-MutableBorrow over Subtype-Bot, `c' = MB(ℓ', α₀, α, u32, u32, ⊥(42) u32)`,
         whose Forgettable-MutableBorrow premise `⊥ u32 ≤ u32` is underivable. Needs a premise
         `Forgettable₀ … v'_c` in Subtype-CyclicReservedLoan (as Subtype-VirtualMutableLoan
         has) or the Lean-only well-formedness conjunct dropped or weakened. -/
      sorry
    exact ⟨BC.LftLe.trans hwf.1 (hΓΓ'.lftLe hb),
      fun hv => hΓΓ'.lftDead (hd hv),
      (hs.mono_ext hD hΓΓ' hwf.2.2.2.2.2.1).retarget_alpha (kept_weak hret), hcwf,
      hcf, hwf.2.2.2.2.2.1, subtypeSequence.wellFormed hD hs hwf.2.2.2.2.2.1⟩
  case cyclicResBorrow =>
    intro Α Λ v v' ℓ Α_c β₀ β β' f₀ f f' p ts ts' hv hv' hb hpre hf hs hΓx Αw hret hwf
    clear hΓx
    rw [BC.ExtLftCtx.seal_ext] at hf
    subst v; subst v'
    have hstep : Subtype D Δ (.ext Γ) Α Λ
        (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) (.cyclicResBorrow ℓ Α_c β₀ β' f₀ f' p ts') :=
      .cyclicResBorrow rfl rfl hb hpre hf hs
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    have himage := hstatic.toBC
    simp only [Value.toBC, BC.Value.WellFormedL.mutBorrow_iff] at himage
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe hb) hwf.1, hwf.2.1, himage.1,
      BC.ExtSubtype.trans_ext (hf.mono_ext hD hΓΓ' hstatic.2.1) hwf.2.2.2.1,
      (hs.mono_ext hD hΓΓ' hstatic.2.2.2.2.1).retarget_alpha
        (kept_weak (BC.LftSet.filterLe_ctxLe_kept_to hΓΓ' hret)),
      hstatic.2.1, hstatic.2.2.2.2.1, fun τ hτ => (hstatic.2.2.2.2.2 τ hτ).1⟩
  case activatedResLoan =>
    intro Α Λ v v' l l' α α' β β' p p' c c' f f' ηs hv hv' hs hd hi ht ih hΓx Αw hret hwf
    clear hΓx
    subst v; subst v'
    exact ⟨hΓΓ'.lftDead hd, hs.wf_fwd hD hwf.2.1,
      ih rfl Αw hret hwf.2.2.1, (ht.mono hΓΓ' hΓ'Γ).retarget_alpha_hidden
        (fun _ hγ => Multiset.mem_toFinset.mpr hγ) (AlphaRetargetHidden.of_kept hret)⟩
  case activatedResBorrow =>
    intro Α Λ v v' b b' α α' β β' p p' f f' hv hv' hs hi ht ih hΓx Αw hret hwf
    clear hΓx
    subst v; subst v'
    exact ⟨hs.wf_fwd hD hwf.1, ih rfl Αw hret hwf.2.1, (ht.mono hΓΓ' hΓ'Γ).retarget_alpha_hidden
        (fun _ hγ => Multiset.mem_toFinset.mpr hγ) (AlphaRetargetHidden.of_kept hret)⟩
  case activatedResLoanLeft =>
    intro Α Λ v v' l α β p c f ηs X v₀ hv hv' hX hf hd hi ht ih hΓx Αw hret hwf
    clear hΓx
    subst v; subst v'
    exact ih rfl Αw hret hwf.2.2.1
  case ghost =>
    intro Α Λ v v' v₀ v'₀ ηs hv hv' hi ih hΓx Αw hret hwf
    clear hΓx
    subst v; subst v'
    exact ih rfl Αw hret hwf
  case activatedResBorrowLeft =>
    intro Α Λ v v' b α β p f hv hd hi ht ih hΓx Αw hret hwf
    clear hΓx
    subst v
    exact ih rfl Αw hret hwf.2.1
  case activatedResLoanRight =>
    intro Α Λ v v' α β p c f ηs hv hd hpc hcf ht hΓx Αw hret hwf
    clear hΓx
    subst v'
    have hstep : Subtype D Δ (.ext Γ) Α Λ v (.activatedResLoan α p c β f v ηs) :=
      .activatedResLoanRight rfl hd hpc hcf ht
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    exact ⟨hΓΓ'.lftDead hd, hstatic.1, hwf, (ht.mono hΓΓ' hΓ'Γ).retarget_alpha_hidden
        (fun _ hγ => Multiset.mem_toFinset.mpr hγ) (AlphaRetargetHidden.of_kept hret)⟩
  case activatedResBorrowRight =>
    intro Α Λ v v' α β p f hv ht hΓx Αw hret hwf
    clear hΓx
    subst v'
    have hstep : Subtype D Δ (.ext Γ) Α Λ v (.activatedResBorrow α p β f v) :=
      .activatedResBorrowRight rfl ht
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    exact ⟨hstatic.1, hwf, (ht.mono hΓΓ' hΓ'Γ).retarget_alpha_hidden
        (fun _ hγ => Multiset.mem_toFinset.mpr hγ) (AlphaRetargetHidden.of_kept hret)⟩

/-- **LLBCα subtyping preserves well-formedness, in the permissive mode.**

    The conclusion is pinned at `allowDead = true` and cannot be stated at the
    default mode: `Subtype-SharedLoan` may hide a shared loan justified by
    `LftDead Γ β` alone, and `Subtype-SharedLoan-Dead-Left` drops a *visible*
    enclosing shared loan of a dead lifetime, moving the payload from
    `insert α Α` back to `Α`. Both steps destroy an `∃ γ ∈ Α` justification and
    replace it by deadness, which is exactly what `allowDead = false` forbids.
    The hypothesis is left generic in the mode, since the permissive mode is
    implied by either (`Value.WellFormed.to_allowDead`). -/
theorem Value.WellFormed.subtype_of_le {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ : BC.LftCtx} {Γ' : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (hwf : v.WellFormed D Δ Γ' Α allowDead)
    (hsub : Subtype D Δ (.ext Γ) Α Λ v v') :
    v'.WellFormed D Δ Γ' Α true :=
  Value.WellFormed.subtype_of_le_retarget hD hΓΓ' hΓ'Γ
    (fun _ hβ => Or.inr hβ) hwf.to_allowDead hsub

/-- The ambient-context specialisation of `Value.WellFormed.subtype_of_le`; like
    it, its conclusion is in the permissive mode. -/
theorem Value.WellFormed.subtype {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hsub : Subtype D Δ (.ext Γ) Α Λ v v') :
    v'.WellFormed D Δ Γ Α true :=
  Value.WellFormed.subtype_of_le hD (BC.Ctx.Le.refl _) (BC.Ctx.Le.refl _) hwf hsub

/-- LLBCα subtyping preserves the recorded well-formedness of retained CRL contents: a
    content step of Subtype-CyclicReservedLoan runs at the stored set `Α_c`. -/
theorem Subtype.strictIslands {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed)
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} (hs : Subtype D Δ (.ext Γ) Α Λ v v') :
    v.StrictIslands D Δ Γ → v'.StrictIslands D Δ Γ := by
  apply Subtype.rec (t := hs)
    (motive := fun _ _ v v' _ => v.StrictIslands D Δ Γ → v'.StrictIslands D Δ Γ)
  case literalValue => intros; subst_vars; trivial
  case symbolicElim => intros; subst_vars; trivial
  case symbolicSubtype => intros; subst_vars; trivial
  case ifThenElse =>
      intros; rename_i he₀ he₁ hv ht ih h
      subst he₀; subst he₁
      exact ih h
  case fnPtr => intros; subst_vars; assumption
  case refl => intros; subst_vars; assumption
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ h
    exact ih₁ (ih₀ h)
  case mutBorrow | fakeMutLoan | shrLoan | box | activatedResLoan | activatedResBorrow | ghost =>
    intros
    subst_vars
    rename_i ih h
    exact ih h
  case cyclicMutBorrow | deadMutBorrow | shrBorrow | deadShrBorrow | mutLoan
  | cyclicMutLoan | resBorrow | cyclicResBorrow | botBotEmpty =>
    intros
    subst_vars
    trivial
  case cyclicResLoan =>
    intro Α Λ v v' c c' vis vis' ℓ Α_c β₀ β β' f ts ts' hv hv' hb hpre hseq hd hcontent _ih h
    subst v; subst v'
    exact h.subtype hD hcontent
  case resLoan | virtualMutLoan | bot | botBotValue | virtualMutLoanRight =>
    intros
    subst_vars
    rename_i ih h
    exact ih h
  case activatedResLoanLeft | activatedResBorrowLeft | fakeMutLoanDeadLeft
  | shrLoanDeadLeft | fakeMutLoanRight =>
    intros
    subst_vars
    rename_i ih h
    exact ih h
  case activatedResLoanRight | activatedResBorrowRight =>
    intros
    subst_vars
    assumption
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target inner α₀ α f ts vs hv hd hlen hfirst hlast hs ht ih h
    subst source
    have hchain : ∀ i (hi : i < vs.length), vs[i].StrictIslands D Δ Γ := by
      intro i
      induction i with
      | zero => intro hi; rw [hfirst]; exact h
      | succ i ihi => intro hi; exact ih i (by omega) (ihi (by omega))
    have hh := hchain (f :: ts).length (by omega)
    rwa [hlast] at hh
  case tuple =>
    intro Α Λ source target vs vs' hv hv' hlen hs ih h
    subst source; subst target
    apply Values.StrictIslands.of_get
    intro i hi
    exact ih i (by omega) (Values.StrictIslands.get h i (by omega))
  case adt =>
    intro Α Λ source target T n cons cons' αs αs' ts ts' vs vs' ηs
      hv hv' hshape hshape' hlenT hc ht hlen hs hf ih h
    subst source; subst target
    apply Values.StrictIslands.of_get
    intro i hi
    exact ih i (by omega) (Values.StrictIslands.get h i (by omega))
  case shrLoanRight =>
    intro Α Λ v v' inner inner' vis ℓ α hv hv' hfresh hfreshv hh hi ih h
    subst v; subst v'
    exact ih h

end BorrowCheck.LLBCA

end
