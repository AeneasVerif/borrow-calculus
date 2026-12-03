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

public import BorrowCheck.LLBCA.Proofs.Typing.VariantsTransport
public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- `subtypeSequence.wellFormedL` for closed well-formedness. -/
theorem subtypeSequence.wellFormed {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    (hD : D.WellFormed) {τ_f : BC.Ty} {τs : List BC.Ty}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    (hwf : BC.Ty.WellFormed D Δ.toBC τ_f) :
    ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ := by
  induction τs generalizing τ_f with
  | nil => intro τ hτ; simp at hτ
  | cons τ₀ τs ih =>
      intro τ hτ
      have hwf₀ : BC.Ty.WellFormed D Δ.toBC τ₀ := hseq.1.wf_fwd hD hwf
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact hwf₀
      · exact ih hseq.2 hwf₀ τ hmem

/-- `CompatType.wellFormedL_target` for closed well-formed layouts. -/
theorem CompatType.wellFormedLayout_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Ty}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead) (hcompat : CompatType D v τ) :
    BC.Ty.WellFormedLayout D Δ.toBC τ :=
  BC.Compat.wfLayout_fwd hcompat hD (hwf.weak hD).toBCWF.toLayout

private theorem BC.Ctx.Le.trans {Γ Γ' Γ'' : LftCtx}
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

/-- Retargeting extends to a common inserted lifetime. -/
private theorem retarget_insert {Γ : LftCtx} {α : Option Lifetime} {Α Αw : BC.LftSet}
    (hret : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Αw, BC.LftLe Γ β γ) :
    ∀ β ∈ insert α Α, BC.LftDead Γ β ∨ ∃ γ ∈ insert α Αw, BC.LftLe Γ β γ := by
  intro β hβ
  rcases Finset.mem_insert.mp hβ with rfl | hβ
  · exact Or.inr ⟨β, Finset.mem_insert_self _ _, BC.LftLe.refl⟩
  · rcases hret β hβ with hd | ⟨γ, hγ, hle⟩
    · exact Or.inl hd
    · exact Or.inr ⟨γ, Finset.mem_insert_of_mem hγ, hle⟩

/-- A justification against `Α` retargets to one against `Αw`. -/
private theorem retarget_through {Γ : LftCtx} {α : Option Lifetime} {Α Αw : BC.LftSet}
    (hret : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Αw, BC.LftLe Γ β γ)
    (h : BC.LftDead Γ α ∨ ∃ γ ∈ Α, BC.LftLe Γ α γ) :
    BC.LftDead Γ α ∨ ∃ γ ∈ Αw, BC.LftLe Γ α γ := by
  rcases h with hd | ⟨γ, hγ, hle⟩
  · exact Or.inl hd
  · rcases hret γ hγ with hd | ⟨δ, hδ, hle'⟩
    · exact Or.inl (hd.leDead hle)
    · exact Or.inr ⟨δ, hδ, BC.LftLe.trans hle hle'⟩

/-- Retargeting survives killing a lifetime. -/
private theorem retarget_kill {Γ : LftCtx} {μ : Option Lifetime} {Α Αw : BC.LftSet}
    (hret : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Αw, BC.LftLe Γ β γ) :
    ∀ β ∈ Α, BC.LftDead (Γ.killOpt μ) β ∨ ∃ γ ∈ Αw, BC.LftLe (Γ.killOpt μ) β γ := by
  intro β hβ
  have hle := BC.Ctx.Le.kill_self Γ μ
  rcases hret β hβ with hd | ⟨γ, hγ, hβγ⟩
  · exact Or.inl (hle.lftDead hd)
  · exact Or.inr ⟨γ, hγ, hle.lftLe hβγ⟩

/-- A derivation index `Α` retargeting (in `Γ'`) to a well-formedness index
    `Αw` makes the derivation's filter in `Γ` retarget to the well-formedness
    filter in `Γ'`. -/
theorem BC.LftSet.filterLe_ctxLe_retarget_to {Γ Γ' : LftCtx} (hΓ : BC.Ctx.Le Γ Γ')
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

/-- `Value.WellFormed.subtype_of_le` with the derivation's index `Α` decoupled
    from the well-formedness index `Αw`: `Α` need only retarget into `Αw` in
    the weaker context. -/
theorem Value.WellFormed.subtype_of_le_retarget {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' : LftCtx} {Α Αw : BC.LftSet} {Λ : Finset LoanId}
    {v v' : Value} (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hret : ∀ β ∈ Α, BC.LftDead Γ' β ∨ ∃ γ ∈ Αw, BC.LftLe Γ' β γ)
    (hwf : v.WellFormed D Δ Γ' Αw true)
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v'.WellFormed D Δ Γ' Αw true := by
  /- The derivation's index `Α` and the well-formedness index are decoupled:
     behind a borrow the derivation filters in `Γ` while well-formedness filters
     in `Γ'`, so only a retargeting from the former to the latter survives. -/
  revert Αw
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Α _ v v' _ => ∀ Αw : BC.LftSet,
      (∀ β ∈ Α, BC.LftDead Γ' β ∨ ∃ γ ∈ Αw, BC.LftLe Γ' β γ) →
      v.WellFormed D Δ Γ' Αw true → v'.WellFormed D Δ Γ' Αw true)
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intros
    subst_vars
    assumption
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ Αw hret hwf
    exact ih₁₂ Αw hret (ih₀₁ Αw hret hwf)
  case literalValue | symbolicElim | symbolicSubtype =>
    intros
    subst_vars
    trivial
  case fnPtr =>
    intro Α Λ v v' f τs τ_fn τ'_fn τ_fn_0 n' C' τs' τ' hv hv' hshape hs Αw hret hwf
    subst hv; subst hv'
    obtain ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ'', hτ0, hsig, hwfτ, hwfs, hsym, hvalid, hmove,
      hforget, hfresh, hpin, hw0, -⟩ := hwf
    have hs' := (hs.mono hΓΓ').toSharedRec
    exact ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ'', hτ0, hsig,
      hs.wf_fwd hD hwfτ, hwfs, hsym, hvalid, hmove, hforget, hfresh,
      BC.SubtypeM.trans hpin hs', hw0, _, _, _, _, hshape⟩
  case fnPtr => intros; trivial
  case ifThenElse =>
    intro Α Λ source target v v' s b τ_i_0 τ τ' hv hv' hinner ht ih Αw hret hwf
    subst source; subst target
    have hinnerWf := ih Αw hret hwf.1
    exact ⟨hinnerWf, ht.wf_fwd hD hwf.2.1,
      (hwf.2.2.1.subtype hD hinner hwf.1 hinnerWf).compat
        (ht.toCompatRec hD hwf.2.1.toL),
      BC.SubtypeM.trans hwf.2.2.2.1
        ((ht.mono hΓΓ').toSharedRec), hwf.2.2.2.2⟩
  case mutBorrow =>
    intro Α Λ v v' ℓ α₀ α β τ_p_0 τ_p τ'_p v_c v'_c
      hv hv' hα hpromise hsubInner ih Αw hret hwf
    subst v
    subst v'
    rcases hwf with ⟨hlft, hcompat, hpin, hwfInner, hwfP⟩
    have hwfP' := hpromise.wf_bwd hD hwfP
    have hwfOut := ih _ (BC.LftSet.filterLe_ctxLe_retarget_to hΓΓ' hret) hwfInner
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe hα) hlft,
      (hcompat.subtype hD hsubInner hwfInner hwfOut).compat
        (BC.Compat.symm (hpromise.toCompatRec hD hwfP'.toL)),
      (hpromise.mono hΓΓ').trans hpin, hwfOut, hwfP'⟩
  case deadMutBorrow =>
    intro Α Λ v v' α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v?
      hv hv' hα hpromise hcurrent Αw hret hwf
    subst v
    subst v'
    obtain ⟨hpc, hdead, hwfP, hwfC, hsub, hshr, hwfC₀, hrest⟩ :=
      Value.WellFormed.deadMutBorrow_iff.mp hwf
    have hwfP' := hpromise.wf_bwd hD hwfP
    have hwfC' : BC.Ty.WellFormed D Δ.toBC τ'_c :=
      hcurrent.wf_fwd hD hwfC
    refine Value.WellFormed.deadMutBorrow_iff.mpr ⟨BC.Compat.trans (hpromise.toCompatRec hD hwfP'.toL)
        (BC.Compat.trans hpc (hcurrent.toCompatRec hD hwfC.toL)),
      BC.LftDead.leDead hdead (hΓΓ'.lftLe hα), hwfP', hwfC',
      BC.Subtype.trans (hpromise.mono hΓΓ') hsub,
      BC.SubtypeM.trans hshr ((hcurrent.mono hΓΓ').toSharedRec),
      hwfC₀, ?_⟩
    cases v? with
    | none => trivial
    | some w =>
        obtain ⟨hforget, hct, hwfW⟩ := hrest
        exact ⟨hforget, hct.compat (.mutBorrow rfl rfl
          (BC.Compat.symm (hpromise.toCompatRec hD hwfP'.toL))
          (hcurrent.toCompatRec hD hwfC.toL)), hwfW⟩
  case deadMutBorrowValue =>
    intro Α Λ v v' v_inner w_inner α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c
      hv hv' hα hpromise hcurrent hsubInner hforget hinnerCompat ih _ Αw hret hwf
    subst v
    subst v'
    obtain ⟨hpc, hdead, hwfP, hwfC, hsub, hshr, hwfC₀, hrest⟩ :=
      Value.WellFormed.deadMutBorrow_iff.mp hwf
    obtain ⟨-, -, hwfV⟩ := hrest
    have hwfP' := hpromise.wf_bwd hD hwfP
    have hwfC' : BC.Ty.WellFormed D Δ.toBC τ'_c :=
      hcurrent.wf_fwd hD hwfC
    exact Value.WellFormed.deadMutBorrow_iff.mpr ⟨BC.Compat.trans (hpromise.toCompatRec hD hwfP'.toL)
        (BC.Compat.trans hpc (hcurrent.toCompatRec hD hwfC.toL)),
      BC.LftDead.leDead hdead (hΓΓ'.lftLe hα), hwfP', hwfC',
      BC.Subtype.trans (hpromise.mono hΓΓ') hsub,
      BC.SubtypeM.trans hshr ((hcurrent.mono hΓΓ').toSharedRec),
      hwfC₀, (hforget.mono hΓΓ').retarget_alpha hret, hinnerCompat, ih Αw hret hwfV⟩
  case shrBorrow =>
    intro Α Λ v v' ℓ α₀ τ₀ α β τ τ'
      hv hv' hα hshared Αw hret hwf
    subst v
    subst v'
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe hα) hwf.1,
      BC.SubtypeM.trans hwf.2.1 (hshared.mono hΓΓ'),
      hwf.2.2.1,
      hshared.wf_fwd hD hwf.2.2.2⟩
  case deadShrBorrow =>
    intro Α Λ v v' α β τ₀ τ τ' v? hv hv' hα hshared Αw hret hwf
    subst v
    subst v'
    obtain ⟨hdead, hwfT, hshr, hwfT₀, hrest⟩ := Value.WellFormed.deadShrBorrow_iff.mp hwf
    refine Value.WellFormed.deadShrBorrow_iff.mpr ⟨BC.LftDead.leDead hdead (hΓΓ'.lftLe hα),
      hshared.wf_fwd hD hwfT,
      BC.SubtypeM.trans hshr (hshared.mono hΓΓ'), hwfT₀, ?_⟩
    cases v? with
    | none => trivial
    | some w =>
        obtain ⟨hforget, hct, hwfW⟩ := hrest
        exact ⟨hforget, hct.compat (.shrBorrow rfl rfl (hshared.toCompatRec hD hwfT.toL)),
          hwfW⟩
  case deadShrBorrowValue =>
    intro Α Λ v v' v_inner w_inner α β τ₀ τ τ'
      hv hv' hα hshared hsubInner hforget hinnerCompat ih _ Αw hret hwf
    subst v
    subst v'
    obtain ⟨hdead, hwfT, hshr, hwfT₀, hrest⟩ := Value.WellFormed.deadShrBorrow_iff.mp hwf
    obtain ⟨-, -, hwfV⟩ := hrest
    exact Value.WellFormed.deadShrBorrow_iff.mpr ⟨BC.LftDead.leDead hdead (hΓΓ'.lftLe hα),
      hshared.wf_fwd hD hwfT,
      BC.SubtypeM.trans hshr (hshared.mono hΓΓ'), hwfT₀,
      (hforget.mono hΓΓ').retarget_alpha hret, hinnerCompat, ih Αw hret hwfV⟩
  case mutLoan =>
    intro Α Λ v v' vis vis' ℓ α₀ α β τ_f τs τs'
      hv hv' hα hprefix hseq hdead Αw hret hwf
    subst v
    subst v'
    exact ⟨BC.LftLe.trans hwf.1 (hΓΓ'.lftLe hα),
      fun hvis => hΓΓ'.lftDead (hdead hvis),
      (hseq.mono hΓΓ').retarget_alpha hret, hwf.2.2.2.1,
      subtypeSequence.wellFormed hD hseq hwf.2.2.2.1⟩
  case cyclicMutLoan =>
    /- Subtype-CyclicMutableLoan mirrors Subtype-MutableLoan, minus the initial
       lifetime: a cyclic loan has none, so there is no `LftLe` conjunct to
       transport. -/
    intro Α Λ v v' vis vis' ℓ Α_c α β τ_f τs τs'
      hv hv' hα hprefix hseq hdead Αw hret hwf
    subst v
    subst v'
    exact ⟨fun hvis => hΓΓ'.lftDead (hdead hvis), hwf.2.1,
      (hseq.mono hΓΓ').retarget_alpha hret, hwf.2.2.2.1,
      subtypeSequence.wellFormed hD hseq hwf.2.2.2.1⟩
  case cyclicMutBorrow =>
    /- Subtype-CyclicMutableBorrow mirrors Subtype-DeadMutableBorrow: the
       promise moves contravariantly, the current type covariantly, and the
       retained value is left fixed, so `v_c ≤ τ_c ≤ τ'_c` survives. -/
    intro Α Λ v v' ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hv hv' hα hpromise hcurrent Αw hret hwf
    subst v
    subst v'
    obtain ⟨hpc, hdead, hsubV, hwfInner, hwfP, hwfC, hsub, hshr, hwfC₀⟩ := hwf
    have hwfP' := hpromise.wf_bwd hD hwfP
    have hwfC' : BC.Ty.WellFormed D Δ.toBC τ'_c :=
      hcurrent.wf_fwd hD hwfC
    exact ⟨BC.Compat.trans (hpromise.toCompatRec hD hwfP'.toL)
        (BC.Compat.trans hpc (hcurrent.toCompatRec hD hwfC.toL)),
      BC.LftDead.leDead hdead (hΓΓ'.lftLe hα),
      BC.Subtype.trans hsubV (hcurrent.mono hΓΓ'),
      hwfInner, hwfP', hwfC',
      BC.Subtype.trans (hpromise.mono hΓΓ') hsub,
      BC.SubtypeM.trans hshr ((hcurrent.mono hΓΓ').toSharedRec),
      hwfC₀⟩
  case virtualMutLoan =>
    intro Α Λ v v' v_inner v'_inner α₀ α β τ_f
      τs τs' hv hv' hα hprefix hsubInner hseq hbase
      hforget ih _ Αw hret hwf
    subst v
    subst v'
    exact ⟨ih Αw hret hwf.1,
      BC.LftLe.trans hwf.2.1 (hΓΓ'.lftLe hα),
      (hbase.mono (hΓΓ'.kill (some α₀))).retarget_alpha (retarget_kill hret),
      (hseq.mono hΓΓ').retarget_alpha hret, (hforget.mono hΓΓ').change_alpha_inside,
      hwf.2.2.2.2.2.1,
      subtypeSequence.wellFormed hD hseq hwf.2.2.2.2.2.1⟩
  case fakeMutLoan =>
    intro Α Λ v v' v_inner v'_inner α β
      hv hv' hα hsubInner ih Αw hret hwf
    subst v
    subst v'
    exact ih Αw hret hwf
  case fakeMutLoanDeadLeft =>
    intro Α Λ v v' v_inner α hv hdead hsubInner ih Αw hret hwf
    subst v
    exact ih Αw hret hwf
  case shrLoan =>
    intro Α Λ v v' v_inner v'_inner vis vis' ℓ α β
      hv hv' hα hhidden hsubInner ih Αw hret hwf
    subst v
    subst v'
    try simp only [BC.LftVar.monadLift_eq_ofOpt] at hα hhidden
    /- The source's own hiding justification is never needed: the rule states
       its side condition on the target alone, so `hhidden` supplies the
       target's obligation verbatim whenever `vis' = false`. -/
    obtain ⟨-, hwfInner⟩ := hwf
    have hhidden' : vis' = false →
        BC.LftDead Γ' (β) ∨
          ∃ γ ∈ Αw, BC.LftLe Γ' (β) γ := fun hvis =>
      retarget_through hret ((hhidden hvis).imp hΓΓ'.lftDead
        (fun ⟨γ, hγ, hle⟩ => ⟨γ, hγ, hΓΓ'.lftLe hle⟩))
    cases vis with
    | true =>
        cases vis' with
        | true =>
            refine ⟨by simp, ih _ (retarget_insert hret)
              (hwfInner.relax_alpha (fun γ hγ => ?_))⟩
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact ⟨β, Finset.mem_insert_self _ _, hΓΓ'.lftLe hα⟩
            · exact ⟨γ, Finset.mem_insert_of_mem hγ, BC.LftLe.refl⟩
        | false =>
            refine ⟨fun _ => hiddenJustify rfl (hhidden' rfl),
              ih _ hret (hwfInner.change_alpha (fun γ hγ => ?_))⟩
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · rcases hhidden' rfl with hdead | ⟨γ₀, hγ₀, hle₀⟩
              · exact Or.inl (hdead.leDead (hΓΓ'.lftLe hα))
              · exact Or.inr ⟨γ₀, hγ₀, BC.LftLe.trans (hΓΓ'.lftLe hα) hle₀⟩
            · exact Or.inr ⟨γ, hγ, BC.LftLe.refl⟩
    | false =>
        cases vis' with
        | true =>
            exact ⟨by simp, ih _ (retarget_insert hret)
              (hwfInner.mono_alpha (Finset.subset_insert _ _))⟩
        | false =>
            exact ⟨fun _ => hiddenJustify rfl (hhidden' rfl),
                ih Αw hret hwfInner⟩
  case shrLoanDeadLeft =>
    intro Α Λ v v' v_inner vis ℓ α hv hdead hsubInner ih Αw hret hwf
    subst v
    try simp only [BC.LftVar.monadLift_eq_ofOpt] at hdead
    refine ih Αw hret ?_
    obtain ⟨-, hwfInner⟩ := hwf
    cases vis with
    | false => exact hwfInner
    | true =>
        refine hwfInner.change_alpha (fun γ hγ => ?_)
        rcases Finset.mem_insert.mp hγ with rfl | hγ
        · exact Or.inl (hΓΓ'.lftDead hdead)
        · exact Or.inr ⟨γ, hγ, BC.LftLe.refl⟩
  case box =>
    intro Α Λ v v' v_inner v'_inner hv hv' hsubInner ih Αw hret hwf
    subst v
    subst v'
    exact ih Αw hret hwf
  case tuple =>
    intro Α Λ v v' vs vs' hv hv' hlen hsubs ih Αw hret hwf
    subst v
    subst v'
    exact Values.WellFormed.of_get (fun i hi =>
      ih i (by grind) Αw hret (Values.WellFormed.get hwf i (by grind)))
  case bot =>
    intro Α Λ v v' v_inner v'_inner τ_b hv hv' hsubInner
      hforget hcompat ih _ Αw hret hwf
    subst v
    subst v'
    have hin := ih Αw hret hwf
    exact ⟨(hforget.mono hΓΓ').retarget_alpha hret, hcompat, hin,
      BC.Compat.wf_fwd hcompat hD (hin.weak hD).toBCWF⟩
  case mutBorrowDeadRight =>
    intro Α Λ v v' v'_inner α τ_p τ_c hv' hdead hsubInner hforget hpc hct ih _ Αw hret hwf
    subst v'
    have hin := ih Αw hret hwf
    have hwfB := (BC.Ty.WellFormed.mutBorrow_iff.mp
      (BC.Compat.wf_fwd hct hD (hin.weak hD).toBCWF))
    exact ⟨hpc, hΓΓ'.lftDead hdead, hwfB.2.1, hwfB.2.2.1, .refl, .refl, hwfB.2.2.1,
      (hforget.mono hΓΓ').retarget_alpha hret, hct, hin⟩
  case shrBorrowDeadRight =>
    intro Α Λ v v' v'_inner α τ hv' hdead hsubInner hforget hct ih _ Αw hret hwf
    subst v'
    have hin := ih Αw hret hwf
    have hwfB := (BC.Ty.WellFormed.shrBorrow_iff.mp
      (BC.Compat.wf_fwd hct hD (hin.weak hD).toBCWF))
    exact ⟨hΓΓ'.lftDead hdead, hwfB.1, .refl, hwfB.1,
      (hforget.mono hΓΓ').retarget_alpha hret, hct, hin⟩
  case botBotEmpty =>
    intros
    subst_vars
    rename_i hc _ _ _
    exact hc.wf_fwd hD (by assumption)
  case botBotValue =>
    intro Α Λ v v' v_inner w_inner τ τ' hv hv' hcompat hsubInner
      hforget hinnerCompat ih _ Αw hret hwf
    subst v
    subst v'
    exact ⟨(hforget.mono hΓΓ').retarget_alpha hret, hinnerCompat, ih Αw hret hwf.2.2.1,
      hcompat.wf_fwd hD hwf.2.2.2⟩
  case virtualMutLoanRight =>
    intro Α Λ v v' v_inner v'_inner α τ_f τs
      hv hv' hlive hsubInner hforget hbase hseq ih _ Αw hret hwf
    subst v
    subst v'
    have hwfF : BC.Ty.WellFormed D Δ.toBC τ_f :=
      hbase.wf_fwd hD
        ((ih Αw hret hwf).weak hD).toBCWF
    exact ⟨ih Αw hret hwf, BC.LftLe.refl,
      (hbase.mono (hΓΓ'.kill (some α))).retarget_alpha (retarget_kill hret),
      (hseq.mono hΓΓ').retarget_alpha hret, (hforget.mono hΓΓ').change_alpha_inside,
      hwfF,
      subtypeSequence.wellFormed hD hseq hwfF⟩
  case fakeMutLoanRight =>
    intro Α Λ v v' v_inner v'_inner α hv hv' hsubInner ih Αw hret hwf
    subst v
    subst v'
    exact ih Αw hret hwf
  case shrLoanRight =>
    intro Α Λ v v' v_inner v'_inner vis ℓ α hv hv' hfresh
      _hvalueFresh hhidden hsubInner ih Αw hret hwf
    subst v
    subst v'
    cases vis with
    | false =>
        refine ⟨fun hvis => ?_, ih Αw hret hwf⟩
        obtain ⟨β, hβ, hle⟩ := hhidden hvis
        exact hiddenJustify rfl (retarget_through hret (Or.inr ⟨β, hβ, hΓΓ'.lftLe hle⟩))
    | true =>
        exact ⟨fun hvis => absurd hvis (by simp),
          ih _ (retarget_insert hret) (hwf.mono_alpha (Finset.subset_insert _ _))⟩
  case virtualMutLoanDeadLeft =>
    intro Α Λ v v' v_inner α₀ α τ_f τ_seq vl
      hv hdead hlen hfirst hlast hsubs htos ih Αw hret hwf
    subst v
    have hchain : ∀ i, (hi : i ≤ (τ_f :: τ_seq).length) →
        (vl.get ⟨i, by rw [hlen]; omega⟩).WellFormed D Δ Γ' Αw true := by
      intro i hi
      induction i with
      | zero =>
          simpa [hfirst] using hwf.1
      | succ i ihIndex =>
          exact ih i (Nat.lt_of_succ_le hi) Αw hret
            (ihIndex (Nat.le_of_succ_le hi))
    have hlastWf :=
      hchain (τ_f :: τ_seq).length (Nat.le_refl _)
    simpa only [List.get_eq_getElem, hlast] using hlastWf
  case adt =>
    intro Α Λ v v' T n cons cons' αs αs' τs τs' vs vs'
      hv hv' hshape hshape' hlenττ' hcompatτ hbcsub hlen hfieldsub hfieldTypes ih Αw hret hwf
    subst v
    subst v'
    obtain ⟨⟨T_d, hd, _, hlenα, hlenτ, hnlt, hctor⟩, hvsWf, hargs⟩ := hwf
    have hwfs : ∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ.toBC τs'[j] := fun j hj =>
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
    have hargs' : ∀ τ ∈ τs', BC.Ty.WellFormed D Δ.toBC τ := by
      intro τ hτ
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact hwfs j hj
    have hwfAdt' : BC.Ty.WellFormedLayout D Δ.toBC
        (.adt T ((αs'.getD (List.replicate T_d.lifetimes.length none)).map BC.LftVar.ofOpt)
          τs') := by
      refine BC.Ty.WellFormedLayout.adt_iff.mpr
        ⟨⟨T_d, hd, ?_, hlenτ.symm.trans hlenττ'⟩, fun τ hτ => (hargs' τ hτ).toLayout, ?_⟩
      · cases αs' with
        | none => simp
        | some lfts => simpa using (hlenα' lfts rfl).symm
      · intro α hα
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα
        cases a <;> trivial
    have hshapes : τs.map BC.Ty.shape = τs'.map BC.Ty.shape := by
      apply List.ext_getElem
      · simpa only [List.length_map] using hlenττ'
      · intro j hj hj'
        simpa only [List.getElem_map] using (hcompatτ j (by simpa using hj)).toShape
    have hvs'Wf : Values.WellFormed D Δ Γ' Αw vs' true :=
      Values.WellFormed.of_get (fun k hk =>
        ih k (by omega) Αw hret (Values.WellFormed.get hvsWf k (by omega)))
    simp only [Value.WellFormed]
    refine ⟨⟨T_d, hd, hshape', hlenα',
      hlenττ'.symm.trans hlenτ, ?_⟩,
      hvs'Wf, hargs'⟩
    refine ⟨hnlt, fun τf' hτf' => ?_⟩
    -- the declared field types at the source arguments have the same shapes
    -- as those at the target arguments
    set τf := T_d.fieldTypes n (αs.getD (List.replicate T_d.lifetimes.length none)) τs with hτfDef
    have hshapesf :=
      BC.TypeDecl.fieldTypes_shape (T_d := T_d) (n := n)
        (αs := αs.getD (List.replicate T_d.lifetimes.length none)) hshapes hτf'
    obtain ⟨hlenvs, hcompat, _⟩ := hctor τf hτfDef.symm
    have hlenf : τf.length = τf'.length :=
      BC.Tys.shape_map_length hshapesf
    refine ⟨by omega, fun k hk hk' => ?_, fun hconsFalse k hk hk' => ?_⟩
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
          BC.Ty.WellFormedLayout D Δ.toBC τf'[k] := by
        subst hτf'
        exact BC.TypeDecl.fieldTypes_wellFormedLayout hD hd hwfAdt' (n := n)
      have hwfτfk := CompatType.wellFormedLayout_target hD hwfSource hcompatSource
      exact hcompatTarget.compat
        (BC.Compat.ofShapeRec hwfτfk.toL (hwfτf' k hk').toL (hwfτfk.closed _)
          ((hwfτf' k hk').closed _)
          (BC.Tys.shape_map_getElem hshapesf k hkf hk'))
    · obtain ⟨T_d', lfts, he, hd', _, _, hhas⟩ := hfieldTypes hconsFalse
      obtain rfl := hd.unique hd'
      subst αs'
      simp only [Option.getD_some] at hτf'
      subst hτf'
      have hk'' : k < (T_d.ctor n).fields.length := by
        simpa only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.length_map] using hk'
      have hsub := hhas _ rfl k hk hk''
      simp only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.getElem_map]
      exact (BC.Subtype.mono hΓΓ' hsub).retarget_alpha hret
  case variants =>
    intro Α Λ v v' T T_d n τs τs' vs vs' V V' σ hv hv' hT₀ hlenτ₀ harity₀ hτs₀ hVV₀ hV'₀
      hnone' hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hfieldsub ih Αw hret hwf
    subst v; subst v'
    obtain ⟨hnone, ⟨Td, hd, hn, hV, hf⟩, hvsWf⟩ := hwf
    obtain rfl : T_d = Td := hT₀.unique hd
    subst hσ₀
    have hV' := BC.Ty.WellFormed.variants_subtype_retarget hD hV hT₀ hn hnone hlenτ₀ hτs₀ hVV₀
      hlenμ₀ hμ₀ hlnew₀ hcnew₀
    obtain ⟨hh, hcl⟩ := hV.variants_header hd
    obtain ⟨hh', hcl'⟩ := hV'.variants_header hd
    have hshapes : τs.map BC.Ty.shape = τs'.map BC.Ty.shape := by
      refine List.ext_getElem (by simp [hlenτ₀]) fun i hi hi' => ?_
      simp only [List.getElem_map]
      exact (hτs₀ i (by simpa using hi)).toShape
    have hvs'Wf : Values.WellFormed D Δ Γ' Αw vs' true :=
      Values.WellFormed.of_get (fun k hk =>
        ih k (by omega) Αw hret (Values.WellFormed.get hvsWf k (by omega)))
    refine ⟨hnone', ⟨T_d, hd, hn, hV', fun τf he => ?_⟩, hvs'Wf⟩
    subst τf
    exact Values.fields_retarget hD hd hh hh' hshapes hcl hcl' (hf _ rfl) hlen
      (fun i hi _ => ((hfieldsub i hi).weak_compat hD
        ((Values.WellFormed.get hvsWf i hi).weak hD)).2)
  case consVariants =>
    intro Α Λ v v' T T_d n τs vs vs' V hv hv' hT hn hV hnone hlen hfieldsub ih Αw hret hwf
    subst v; subst v'
    obtain ⟨⟨Td, hd, -, -, hτlen, -, hctor⟩, hvsWf, hargs⟩ := hwf
    obtain rfl := hd.unique hT
    simp only [Option.getD_none] at hctor
    obtain ⟨hlenf, hcompat, -⟩ := hctor _ rfl
    have hVwf := BC.Ty.WellFormed.variants_singleton_decl hD hd hτlen.symm hargs hV.symm hnone hn
    obtain ⟨hh, hcl⟩ := hVwf.variants_header hd
    have hvs'Wf : Values.WellFormed D Δ Γ' Αw vs' true :=
      Values.WellFormed.of_get (fun k hk =>
        ih k (by omega) Αw hret (Values.WellFormed.get hvsWf k (by omega)))
    refine ⟨hnone n, ⟨Td, hd, hn, hVwf, fun τf he => ?_⟩, hvs'Wf⟩
    subst τf
    exact Values.fields_retarget hD hd hh hh rfl hcl hcl ⟨hlenf, hcompat⟩ hlen
      (fun i hi _ => ((hfieldsub i hi).weak_compat hD
        ((Values.WellFormed.get hvsWf i hi).weak hD)).2)
  case variantsCons =>
    intro Α Λ v v' T T_d n τs vs vs' V hv hv' hT hn hV hlen hfieldsub ih Αw hret hwf
    subst v; subst v'
    obtain ⟨-, ⟨Td, hd, hn₀, hVwf, hf⟩, hvsWf⟩ := hwf
    obtain rfl := hd.unique hT
    obtain ⟨-, ⟨T_d', hd', hτlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
    obtain rfl := hd.unique hd'
    obtain ⟨hh, hcl⟩ := hVwf.variants_header hd
    have hvs'Wf : Values.WellFormed D Δ Γ' Αw vs' true :=
      Values.WellFormed.of_get (fun k hk =>
        ih k (by omega) Αw hret (Values.WellFormed.get hvsWf k (by omega)))
    refine ⟨⟨Td, hd, by simp, by simp, hτlen.symm, hn, ?_⟩, hvs'Wf,
      fun t ht => hVwf.variants_inv.1 t ht⟩
    simp only [Option.getD_none]
    intro τf he
    subst τf
    obtain ⟨hlenf, hcompat⟩ := Values.fields_retarget hD hd hh hh rfl hcl hcl (hf _ rfl) hlen
      (fun i hi _ => ((hfieldsub i hi).weak_compat hD
        ((Values.WellFormed.get hvsWf i hi).weak hD)).2)
    exact ⟨hlenf, hcompat, fun hc => by cases hc⟩
  case variantsAdt =>
    intro Α Λ v v' T T_d n τs τs' αs' σ vs vs' V hv hv' hlenτ hcompatτ hlen hfieldsub hT hα
      hn hσ htyped ih Αw hret hwf
    subst v; subst v'
    obtain ⟨-, ⟨Td, hd, hn₀, hVwf, hf⟩, hvsWf⟩ := hwf
    obtain rfl := hd.unique hT
    obtain ⟨-, ⟨T_d', hd', hτlen', -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
    obtain rfl := hd.unique hd'
    obtain ⟨hh, hcl⟩ := hVwf.variants_header hd
    have hargs' : ∀ τ ∈ τs', BC.Ty.WellFormed D Δ.toBC τ := by
      intro τ hτ
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact (hcompatτ j (by omega)).wf_fwd hD (hVwf.variants_inv.1 _ (List.getElem_mem (by omega)))
    have hh' : (BC.Ty.adt T (αs'.map BC.LftVar.ofOpt) τs').WellFormedL D Δ.toBC :=
      BC.Ty.WellFormedL.adt_iff.mpr
        ⟨⟨Td, hd, by simpa using hα.symm, by omega⟩, fun t h => (hargs' t h).toL⟩
    have hshapes : τs.map BC.Ty.shape = τs'.map BC.Ty.shape := by
      apply List.ext_getElem
      · simpa only [List.length_map] using hlenτ
      · intro j hj hj'
        simpa only [List.getElem_map] using (hcompatτ j (by simpa using hj)).toShape
    have hvs'Wf : Values.WellFormed D Δ Γ' Αw vs' true :=
      Values.WellFormed.of_get (fun k hk =>
        ih k (by omega) Αw hret (Values.WellFormed.get hvsWf k (by omega)))
    refine ⟨⟨Td, hd, by simp, fun as he => ?_, by omega, hn, ?_⟩, hvs'Wf, hargs'⟩
    · cases he
      exact hα
    · simp only [Option.getD_some]
      intro τf he
      subst τf
      obtain ⟨hlenf, hcompat⟩ := Values.fields_retarget hD hd hh hh' hshapes hcl
        (fun t h => (hargs' t h).closed) (hf _ rfl) hlen
        (fun i hi _ => ((hfieldsub i hi).weak_compat hD
          ((Values.WellFormed.get hvsWf i hi).weak hD)).2)
      refine ⟨hlenf, hcompat, fun _ k hk hk' => ?_⟩
      subst hσ
      have hk'' : k < (Td.ctor n).fields.length := by
        simpa only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.length_map] using hk'
      have hsub := htyped k hk hk''
      simp only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.getElem_map]
      exact (BC.Subtype.mono hΓΓ' hsub).retarget_alpha hret
  case lit => intros; trivial
  case resLoan =>
    intro Α Λ v v' c c' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts'
      hv hv' ha hb hp hi hpre hs hd hf ht hvis ih ihf Αw hret hwf
    subst v; subst v'
    have hstep : Subtype D Δ Γ Α Λ
        (.resLoan res ℓ α₀ α p c vis β₀ β f ts)
        (.resLoan res' ℓ α₀ α' p' c' vis' β₀ β' f ts') :=
      .resLoan rfl rfl ha hb hp hi hpre hs hd hf ht hvis
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe ha) hwf.1,
      BC.LftLe.trans hwf.2.1 (hΓΓ'.lftLe hb), hwf.2.2.1,
      ih _ (BC.LftSet.filterLe_ctxLe_retarget_to hΓΓ' hret) hwf.2.2.2.1, hstatic.2.1,
      hstatic.2.2.1, (hs.mono hΓΓ').retarget_alpha hret,
      fun hv => ⟨hΓΓ'.lftDead (hd hv), (ht hv).mono hΓΓ', (hf hv).mono hΓΓ'⟩,
      fun hv => hΓΓ'.lftDead (hvis hv),
      hstatic.2.2.2.1, hstatic.2.2.2.2.1, fun τ hτ => (hstatic.2.2.2.2.2 τ hτ).1⟩
  case resBorrow =>
    intro Α Λ v v' res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hv hv' ha hb hpre hs hf hres Αw
      hret hwf
    subst v; subst v'
    have hstep : Subtype D Δ Γ Α Λ
        (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f) (.resBorrow res' ℓ α₀ α' p ts' β₀ β' f₀ f') :=
      .resBorrow rfl rfl ha hb hpre hs hf hres
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    have hcurrent := (weak_latestFuture hstatic.2.1.toL (fun _x _h => ⟨(hstatic.2.2.2.2.2 _x _h).1.toL, (hstatic.2.2.2.2.2 _x _h).2⟩)).2
    exact ⟨BC.LftLe.trans hwf.1 (hΓΓ'.lftLe ha),
      BC.LftLe.trans (hΓΓ'.lftLe hb) hwf.2.1, hwf.2.2.1,
      fun hr => hΓΓ'.lftDead (hres hr),
      (hs.mono hΓΓ').retarget_alpha (BC.LftSet.filterLe_ctxLe_retarget_to hΓΓ' hret),
      hcurrent.symm.trans hstatic.1, (hf.mono hΓΓ').trans hwf.2.2.2.2.2.2.1,
      hstatic.2.1, hstatic.2.2.1, fun τ hτ => (hstatic.2.2.2.2.2 τ hτ).1⟩
  case cyclicResLoan =>
    intro Α Λ v v' c vis vis' ℓ Α_c β₀ β β' f ts ts' hv hv' hb hpre hs hd Αw hret hwf
    subst v; subst v'
    exact ⟨BC.LftLe.trans hwf.1 (hΓΓ'.lftLe hb),
      fun hv => hΓΓ'.lftDead (hd hv), (hs.mono hΓΓ').retarget_alpha hret, hwf.2.2.2.1,
      hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, subtypeSequence.wellFormed hD hs hwf.2.2.2.2.2.1⟩
  case cyclicResBorrow =>
    intro Α Λ v v' ℓ Α_c β₀ β β' f₀ f f' p ts ts' hv hv' hb hpre hf hs Αw hret hwf
    subst v; subst v'
    have hstep : Subtype D Δ Γ Α Λ
        (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) (.cyclicResBorrow ℓ Α_c β₀ β' f₀ f' p ts') :=
      .cyclicResBorrow rfl rfl hb hpre hf hs
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    have himage := hstatic.toBC
    simp only [Value.toBC, BC.Ty.WellFormedL.mutBorrow_iff] at himage
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe hb) hwf.1, hwf.2.1, himage.1,
      (hf.mono hΓΓ').trans hwf.2.2.2.1,
      (hs.mono hΓΓ').retarget_alpha (BC.LftSet.filterLe_ctxLe_retarget_to hΓΓ' hret),
      hstatic.2.1, hstatic.2.2.2.2.1, fun τ hτ => (hstatic.2.2.2.2.2 τ hτ).1⟩
  case activatedResLoan =>
    intro Α Λ v v' l l' α α' β β' p p' c c' f f' hv hv' hs hd hi ht ih Αw hret hwf
    subst v; subst v'
    exact ⟨hΓΓ'.lftDead hd, hs.wf_fwd hD hwf.2.1,
      ih Αw hret hwf.2.2.1, (ht.mono hΓΓ').retarget_alpha hret⟩
  case activatedResBorrow =>
    intro Α Λ v v' b b' α α' β β' p p' f f' hv hv' hs hi ht ih Αw hret hwf
    subst v; subst v'
    exact ⟨hs.wf_fwd hD hwf.1, ih Αw hret hwf.2.1, (ht.mono hΓΓ').retarget_alpha hret⟩
  case activatedResLoanLeft =>
    intro Α Λ v v' l α β p c f hv hf hd hi ht ih Αw hret hwf
    subst v
    exact ih Αw hret hwf.2.2.1
  case activatedResBorrowLeft =>
    intro Α Λ v v' b α β p f hv hd hi ht ih Αw hret hwf
    subst v
    exact ih Αw hret hwf.2.1
  case activatedResLoanRight =>
    intro Α Λ v v' α β p c f hv hd hpc hcf ht Αw hret hwf
    subst v'
    have hstep : Subtype D Δ Γ Α Λ v (.activatedResLoan α p c β f v) :=
      .activatedResLoanRight rfl hd hpc hcf ht
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    exact ⟨hΓΓ'.lftDead hd, hstatic.1, hwf, (ht.mono hΓΓ').retarget_alpha hret⟩
  case activatedResBorrowRight =>
    intro Α Λ v v' α β p f hv ht Αw hret hwf
    subst v'
    have hstep : Subtype D Δ Γ Α Λ v (.activatedResBorrow α p β f v) :=
      .activatedResBorrowRight rfl ht
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    exact ⟨hstatic.1, hwf, (ht.mono hΓΓ').retarget_alpha hret⟩
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case adt => intros; trivial
  case variants => intros; trivial
  case ifThenElse => intros; trivial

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
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hwf : v.WellFormed D Δ Γ' Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v'.WellFormed D Δ Γ' Α true :=
  Value.WellFormed.subtype_of_le_retarget hD hΓΓ'
    (fun β hβ => Or.inr ⟨β, hβ, BC.LftLe.refl⟩) hwf.to_allowDead hsub

/-- The ambient-context specialisation of `Value.WellFormed.subtype_of_le`; like
    it, its conclusion is in the permissive mode. -/
theorem Value.WellFormed.subtype {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v'.WellFormed D Δ Γ Α true :=
  Value.WellFormed.subtype_of_le hD (BC.Ctx.Le.refl Γ) hwf hsub

end BorrowCheck.LLBCA

end
