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

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- `subtypeSequence.wellFormedL` for closed well-formedness. -/
theorem subtypeSequence.wellFormed {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet}
    (hD : D.WellFormed) {τ_f : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    (hwf : BC.Value.WellFormed D Δ.toBC τ_f) :
    ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ := by
  induction τs generalizing τ_f with
  | nil => intro τ hτ; simp at hτ
  | cons τ₀ τs ih =>
      intro τ hτ
      have hwf₀ : BC.Value.WellFormed D Δ.toBC τ₀ := hseq.1.pkill.wf_fwd hD hwf
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact hwf₀
      · exact ih hseq.2 hwf₀ τ hmem

/-- `CompatType.wellFormedL_target` for closed well-formedness. -/
theorem CompatType.wellFormed_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead) (hcompat : CompatType D v τ) :
    BC.Value.WellFormed D Δ.toBC τ :=
  BC.Compat.wf_fwd hcompat hD (hwf.weak hD).toBCWF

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

/-- Retargeting extends to a common inserted lifetime. -/
private theorem retarget_insert {Γ : BC.LftCtx} {α : Option Lifetime} {Α Αw : BC.LftSet}
    (hret : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Αw, BC.LftLe Γ β γ) :
    ∀ β ∈ insert α Α, BC.LftDead Γ β ∨ ∃ γ ∈ insert α Αw, BC.LftLe Γ β γ := by
  intro β hβ
  rcases Finset.mem_insert.mp hβ with rfl | hβ
  · exact Or.inr ⟨β, Finset.mem_insert_self _ _, BC.LftLe.refl rfl⟩
  · rcases hret β hβ with hd | ⟨γ, hγ, hle⟩
    · exact Or.inl hd
    · exact Or.inr ⟨γ, Finset.mem_insert_of_mem hγ, hle⟩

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

/-- `Value.WellFormed.subtype_of_le` with the derivation's index `Α` decoupled
    from the well-formedness index `Αw`: `Α` need only retarget into `Αw` in
    the weaker context. -/
theorem Value.WellFormed.subtype_of_le_retarget {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' : LLBCA.LftCtx} {Α Αw : BC.LftSet} {Λ : Finset LoanId}
    {v v' : Value} (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts) (hgh : Γ.ghosts ⊆ Γ'.ghosts)
    (hret : ∀ β ∈ Α, BC.LftDead Γ' β ∨ ∃ γ ∈ Αw, BC.LftLe Γ' β γ)
    (hwf : v.WellFormed D Δ Γ' Αw true)
    (hsub : Subtype D Δ Γ Α Λ v v') (hA : AnchorT Γ Γ' := by anchorT_tac) :
    v'.WellFormed D Δ Γ' Αw true := by
  /- The derivation's index `Α` and the well-formedness index are decoupled:
     behind a borrow the derivation filters in `Γ` while well-formedness filters
     in `Γ'`, so only a retargeting from the former to the latter survives. -/
  revert Αw
  replace hA : AnchorT Γ Γ' := hA
  revert hΓΓ' hg hO1 hgh hA
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Γ Α _ v v' _ => BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le Γ.killGhosts Γ'.killGhosts →
      TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts → Γ.ghosts ⊆ Γ'.ghosts → AnchorT Γ Γ' →
      ∀ Αw : BC.LftSet,
      (∀ β ∈ Α, BC.LftDead Γ' β ∨ ∃ γ ∈ Αw, BC.LftLe Γ' β γ) →
      v.WellFormed D Δ Γ' Αw true → v'.WellFormed D Δ Γ' Αw true)
    (motive_2 := fun _ _ _ _ _ _ => True)
  case refl =>
    intros
    subst_vars
    assumption
  case transRule =>
    intro Γ Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ hΓΓ' hg hO1 hgh hA Αw hret hwf
    exact ih₁₂ hΓΓ' hg hO1 hgh hA Αw hret (ih₀₁ hΓΓ' hg hO1 hgh hA Αw hret hwf)
  case literalValue | symbolicElim | symbolicSubtype =>
    intros
    subst_vars
    trivial
  case fnPtr =>
    intro Γ Α Λ v v' f τs τ_fn τ'_fn τ_fn_0 n' C' τs' τ' hv hv' hshape hs hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst hv; subst hv'
    obtain ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ'', hτ0, hpin0, -, -, hwfs, hsym, hvalid, hmove,
      hforget, hcallc, hfresh, hw0, -⟩ := hwf
    exact ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ'', hτ0, hpin0, hs.mono hD hΓΓ' hg hO1 hgh (fun h => nomatch h),
      (Pin.wf hD hf hlτ hwfs hs).1, hwfs, hsym, hvalid, hmove, hforget, hcallc, hfresh, hw0,
      _, _, _, _, hshape⟩
  case fnPtr => intros; trivial
  case ifThenElse =>
    intro Γ Α Λ source target v v' s b τ_i_0 τ τ' hv hv' hinner ht ih hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst source; subst target
    have hinnerWf := ih hΓΓ' hg hO1 hgh hA Αw hret hwf.1
    exact ⟨hinnerWf, ht.wf_fwd hD hwf.2.1,
      (hwf.2.2.1.subtype hD hinner hwf.1 hinnerWf).compat
        (ht.toCompatRec hD hwf.2.1.toL),
      SharedSubtypeMixed.transRule hwf.2.2.2.1
        ((ht.mono hΓΓ' hg).toSharedRec hD hwf.2.1.toL), hwf.2.2.2.2⟩
  case mutBorrow =>
    intro Γ Α Λ v v' ℓ α₀ α β τ_p_0 τ_p τ'_p v_c v'_c
      hv hv' hα hpromise hsubInner ih hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    subst v'
    have hpromise := hpromise.pkill
    rcases hwf with ⟨hlft, hcompat, hpin, hwfInner, hwfP⟩
    have hwfP' : BC.Value.WellFormed D Δ.toBC τ'_p :=
      hpromise.wf_bwd hD hwfP
    have hwfOut := ih hΓΓ' hg hO1 hgh hA _ (BC.LftSet.filterLe_ctxLe_retarget_to hΓΓ' hret) hwfInner
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe hα) hlft,
      (hcompat.subtype hD hsubInner hwfInner hwfOut).compat
        (BC.Compat.symm (hpromise.toCompatRec hD hwfP'.toL)),
      SubtypeMixed.transRule (hpromise.mono hΓΓ' hg) hpin, hwfOut, hwfP'⟩
  case deadMutBorrow =>
    intro Γ Α Λ v v' α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c
      hv hv' hα hpromise hcurrent hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    subst v'
    obtain ⟨hpc, hdead, hwfP, hwfC, hsub, hshr, hwfC₀⟩ := hwf
    have hwfP' : BC.Value.WellFormed D Δ.toBC τ'_p :=
      hpromise.wf_bwd hD hwfP
    have hwfC' : BC.Value.WellFormed D Δ.toBC τ'_c :=
      hcurrent.wf_fwd hD hwfC
    exact ⟨BC.Compat.trans (hpromise.toCompatRec hD hwfP'.toL)
        (BC.Compat.trans hpc (hcurrent.toCompatRec hD hwfC.toL)),
      BC.LftDead.leDead hdead (hΓΓ'.lftLe hα), hwfP', hwfC',
      SubtypeMixed.transRule (hpromise.mono hΓΓ' hg) hsub,
      hshr.transGhost ((hcurrent.mono hΓΓ' hg).toSharedRec hD hwfC.toL),
      hwfC₀⟩
  case shrBorrow =>
    intro Γ Α Λ v v' ℓ α₀ τ₀ α β τ τ'
      hv hv' hα hshared hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    subst v'
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe hα) hwf.1,
      SharedSubtypeMixed.transRule hwf.2.1 (hshared.transport_pm_le hΓΓ' hg hO1 hA),
      hwf.2.2.1,
      hshared.pkill.wf_fwd hD hwf.2.2.2⟩
  case deadShrBorrow =>
    intro Γ Α Λ v v' α β τ₀ τ τ' hv hv' hα hshared hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    subst v'
    exact ⟨BC.LftDead.leDead hwf.1 (hΓΓ'.lftLe hα),
      hshared.pkill.wf_fwd hD hwf.2.1,
      SharedSubtypeMixed.transRule hwf.2.2.1 (hshared.transport_pm_le hΓΓ' hg hO1 hA), hwf.2.2.2⟩
  case mutLoan =>
    intro Γ Α Λ v v' vis vis' ℓ α₀ α β τ_f τs τs'
      hv hv' hα hprefix hseq hdead hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    subst v'
    exact ⟨BC.LftLe.trans hwf.1 (hΓΓ'.lftLe hα),
      fun hvis => hΓΓ'.lftDead (hdead hvis),
      (hseq.mono hΓΓ' hg hO1).retarget_alpha hret, hwf.2.2.2.1,
      subtypeSequence.wellFormed hD hseq hwf.2.2.2.1⟩
  case cyclicMutLoan =>
    /- Subtype-CyclicMutableLoan mirrors Subtype-MutableLoan, minus the initial
       lifetime: a cyclic loan has none, so there is no `LftLe` conjunct to
       transport. -/
    intro Γ Α Λ v v' vis vis' ℓ Α_c α β τ_f τs τs'
      hv hv' hα hprefix hseq hdead hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    subst v'
    exact ⟨fun hvis => hΓΓ'.lftDead (hdead hvis), hwf.2.1,
      (hseq.mono hΓΓ' hg hO1).retarget_alpha hret, hwf.2.2.2.1,
      subtypeSequence.wellFormed hD hseq hwf.2.2.2.1⟩
  case cyclicMutBorrow =>
    /- Subtype-CyclicMutableBorrow: the promise moves contravariantly, the current type
       covariantly, and the retained value moves to `v'_c`, whose `±` typing against `τ'_c` is
       a premise of the rule (RC-12 item 7). -/
    intro Γ Α Λ v v' ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c v'_c
      hv hv' hα hpromise hcurrent hsubInner htype ih hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    subst v'
    obtain ⟨hpc, hdead, -, hwfInner, hwfP, hwfC, hsub, hshr, hwfC₀⟩ := hwf
    have hwfP' : BC.Value.WellFormed D Δ.toBC τ'_p :=
      hpromise.wf_bwd hD hwfP
    have hwfC' : BC.Value.WellFormed D Δ.toBC τ'_c :=
      hcurrent.wf_fwd hD hwfC
    exact ⟨BC.Compat.trans (hpromise.toCompatRec hD hwfP'.toL)
        (BC.Compat.trans hpc (hcurrent.toCompatRec hD hwfC.toL)),
      BC.LftDead.leDead hdead (hΓΓ'.lftLe hα),
      htype.transport_pm_le hΓΓ' hg (AlphaRetargetIn.refl _ _) hO1,
      ih hΓΓ' hg hO1 hgh hA Α_c (fun γ hγ => Or.inr ⟨γ, hγ, BC.LftLe.refl rfl⟩) hwfInner,
      hwfP', hwfC',
      SubtypeMixed.transRule (hpromise.mono hΓΓ' hg) hsub,
      hshr.transGhost ((hcurrent.mono hΓΓ' hg).toSharedRec hD hwfC.toL),
      hwfC₀⟩
  case virtualMutLoan =>
    intro Γ Α Λ v v' v_inner v'_inner α₀ α β τ_f
      τs τs' hv hv' hα hprefix hsubInner hseq hbase
      hforget ih _ hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    subst v'
    exact ⟨ih hΓΓ' hg hO1 hgh hA Αw hret hwf.1,
      BC.LftLe.trans hwf.2.1 (hΓΓ'.lftLe hα),
      SubtypeMixed.retarget_alpha_pm (SubtypeMixed.transport_pm_kill hbase (Γ' := Γ')
        hΓΓ' (LftCtx.killGhosts_kill_mono hg (some α₀)) (AlphaRetargetIn.refl _ _) hO1)
        (retarget_kill (μ := some α₀) hret),
      (hseq.mono hΓΓ' hg hO1).retarget_alpha hret, (hforget.transport_pm_le hΓΓ' hg hO1 hA).change_alpha (fun _ _ => Or.inl rfl),
      hwf.2.2.2.2.2.1,
      subtypeSequence.wellFormed hD hseq hwf.2.2.2.2.2.1⟩
  case fakeMutLoan =>
    intro Γ Α Λ v v' v_inner v'_inner α β
      hv hv' hα hsubInner ih hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    subst v'
    exact ih hΓΓ' hg hO1 hgh hA Αw hret hwf
  case fakeMutLoanDeadLeft =>
    intro Γ Α Λ v v' v_inner α hv hdead hsubInner ih hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    exact ih hΓΓ' hg hO1 hgh hA Αw hret hwf
  case shrLoan =>
    intro Γ Α Λ v v' v_inner v'_inner vis vis' ℓ α β
      hv hv' hα hhidden hsubInner ih hΓΓ' hg hO1 hgh hA Αw hret hwf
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
            refine ⟨by simp, ih hΓΓ' hg hO1 hgh hA _ (retarget_insert hret)
              (hwfInner.relax_alpha (fun γ hγ => ?_))⟩
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact ⟨β, Finset.mem_insert_self _ _, hΓΓ'.lftLe hα⟩
            · exact ⟨γ, Finset.mem_insert_of_mem hγ, BC.LftLe.refl rfl⟩
        | false =>
            refine ⟨fun _ => hiddenJustify rfl (hhidden' rfl),
              ih hΓΓ' hg hO1 hgh hA _ hret (hwfInner.change_alpha (fun γ hγ => ?_))⟩
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · rcases hhidden' rfl with hdead | ⟨γ₀, hγ₀, hle₀⟩
              · exact Or.inl (hdead.leDead (hΓΓ'.lftLe hα))
              · exact Or.inr ⟨γ₀, hγ₀, BC.LftLe.trans (hΓΓ'.lftLe hα) hle₀⟩
            · exact Or.inr ⟨γ, hγ, BC.LftLe.refl rfl⟩
    | false =>
        cases vis' with
        | true =>
            exact ⟨by simp, ih hΓΓ' hg hO1 hgh hA _ (retarget_insert hret)
              (hwfInner.mono_alpha (Finset.subset_insert _ _))⟩
        | false =>
            exact ⟨fun _ => hiddenJustify rfl (hhidden' rfl),
                ih hΓΓ' hg hO1 hgh hA Αw hret hwfInner⟩
  case shrLoanDeadLeft =>
    intro Γ Α Λ v v' v_inner vis ℓ α hv hdead hsubInner ih hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    try simp only [BC.LftVar.monadLift_eq_ofOpt] at hdead
    refine ih hΓΓ' hg hO1 hgh hA Αw hret ?_
    obtain ⟨-, hwfInner⟩ := hwf
    cases vis with
    | false => exact hwfInner
    | true =>
        refine hwfInner.change_alpha (fun γ hγ => ?_)
        rcases Finset.mem_insert.mp hγ with rfl | hγ
        · exact Or.inl (hΓΓ'.lftDead hdead)
        · exact Or.inr ⟨γ, hγ, BC.LftLe.refl rfl⟩
  case box =>
    intro Γ Α Λ v v' v_inner v'_inner hv hv' hsubInner ih hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    subst v'
    exact ih hΓΓ' hg hO1 hgh hA Αw hret hwf
  case tuple =>
    intro Γ Α Λ v v' vs vs' hv hv' hlen hsubs ih hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    subst v'
    exact Values.WellFormed.of_get (fun i hi =>
      ih i (by grind) hΓΓ' hg hO1 hgh hA Αw hret (Values.WellFormed.get hwf i (by grind)))
  case bot =>
    intro Γ Α Λ v v' v_inner v'_inner τ_b hv hv' hsubInner
      hforget hcompat ih _ hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    subst v'
    exact ⟨(hforget.transport_pm_le hΓΓ' hg hO1 hA).retarget_alpha hret, hcompat, ih hΓΓ' hg hO1 hgh hA Αw hret hwf,
      CompatType.wellFormed_target hD (ih hΓΓ' hg hO1 hgh hA Αw hret hwf) hcompat⟩
  case botBotEmpty =>
    intros
    subst_vars
    rename_i hcompat _ _ _ _ _ _ _ hwf
    exact (hcompat).wf_fwd hD hwf
  case botBotValue =>
    intro Γ Α Λ v v' v_inner w_inner τ τ' hv hv' hcompat hsubInner
      hforget hinnerCompat ih _ hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    subst v'
    exact ⟨(hforget.transport_pm_le hΓΓ' hg hO1 hA).retarget_alpha hret, hinnerCompat, ih hΓΓ' hg hO1 hgh hA Αw hret hwf.2.2.1,
      (hcompat).wf_fwd hD hwf.2.2.2⟩
  case virtualMutLoanRight =>
    intro Γ Α Λ v v' v_inner v'_inner α τ_f τs
      hv hv' hlive hsubInner hforget hbase hseq ih _ hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    subst v'
    have hwfF : BC.Value.WellFormed D Δ.toBC τ_f :=
      hbase.pkill.wf_fwd hD
        ((ih hΓΓ' hg hO1 hgh hA Αw hret hwf).weak hD).toBCWF
    exact ⟨ih hΓΓ' hg hO1 hgh hA Αw hret hwf, BC.LftLe.refl rfl,
      SubtypeMixed.retarget_alpha_pm (SubtypeMixed.transport_pm_kill hbase (Γ' := Γ')
        hΓΓ' (LftCtx.killGhosts_kill_mono hg (some α)) (AlphaRetargetIn.refl _ _) hO1)
        (retarget_kill (μ := some α) hret),
      (hseq.mono hΓΓ' hg hO1).retarget_alpha hret, (hforget.transport_pm_le hΓΓ' hg hO1 hA).change_alpha (fun _ _ => Or.inl rfl),
      hwfF,
      subtypeSequence.wellFormed hD hseq hwfF⟩
  case fakeMutLoanRight =>
    intro Γ Α Λ v v' v_inner v'_inner α hv hv' hsubInner ih hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    subst v'
    exact ih hΓΓ' hg hO1 hgh hA Αw hret hwf
  case shrLoanRight =>
    intro Γ Α Λ v v' v_inner v'_inner vis ℓ α hv hv' hfresh
      _hvalueFresh hhidden hsubInner ih hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    subst v'
    cases vis with
    | false =>
        refine ⟨fun hvis => ?_, ih hΓΓ' hg hO1 hgh hA Αw hret hwf⟩
        obtain ⟨β, hβ, hle⟩ := hhidden hvis
        exact hiddenJustify rfl (retarget_through hret (Or.inr ⟨β, hβ, hΓΓ'.lftLe hle⟩))
    | true =>
        exact ⟨fun hvis => absurd hvis (by simp),
          ih hΓΓ' hg hO1 hgh hA _ (retarget_insert hret) (hwf.mono_alpha (Finset.subset_insert _ _))⟩
  case virtualMutLoanDeadLeft =>
    intro Γ Α Λ v v' v_inner α₀ α τ_f τ_seq vl
      hv hdead hlen hfirst hlast hsubs htos ih hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    have hchain : ∀ i, (hi : i ≤ (τ_f :: τ_seq).length) →
        (vl.get ⟨i, by rw [hlen]; omega⟩).WellFormed D Δ Γ' Αw true := by
      intro i hi
      induction i with
      | zero =>
          simpa [hfirst] using hwf.1
      | succ i ihIndex =>
          exact ih i (Nat.lt_of_succ_le hi) hΓΓ' hg hO1 hgh hA Αw hret
            (ihIndex (Nat.le_of_succ_le hi))
    have hlastWf :=
      hchain (τ_f :: τ_seq).length (Nat.le_refl _)
    simpa only [List.get_eq_getElem, hlast] using hlastWf
  case adt =>
    intro Γ Α Λ v v' T n cons cons' αs αs' τs τs' vs vs'
      hv hv' hshape hshape' hlenττ' hcompatτ hbcsub hlen hfieldsub hfieldTypes ih hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    subst v'
    obtain ⟨⟨T_d, hd, _, hlenα, hlenτ, hnlt, hctor⟩, hvsWf, hargs⟩ := hwf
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
      exact ((hcompatτ j (by omega))).wf_fwd hD
        (hargs _ (List.getElem_mem (by omega)))
    have hwfAdt' : BC.Value.WellFormed D Δ.toBC
        (.adt T ((αs'.getD (List.replicate T_d.lifetimes.length none)).map BC.LftVar.ofOpt)
          τs') := by
      refine BC.Value.WellFormed.adt_iff.mpr
        ⟨⟨T_d, hd, ?_, hlenτ.symm.trans hlenττ'⟩, hargs', ?_⟩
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
        ih k (by omega) hΓΓ' hg hO1 hgh hA Αw hret (Values.WellFormed.get hvsWf k (by omega)))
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
      BC.Values.shape_map_length hshapesf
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
          BC.Value.WellFormed D Δ.toBC τf'[k] := by
        subst hτf'
        exact BC.TypeDecl.fieldTypes_wellFormed hD hd hwfAdt' (n := n)
      have hwfτfk := CompatType.wellFormed_target hD hwfSource hcompatSource
      exact hcompatTarget.compat
        (BC.Compat.ofShapeRec hwfτfk.toL (hwfτf' k hk').toL hwfτfk.closed (hwfτf' k hk').closed
          (BC.Values.shape_map_getElem hshapesf k hkf hk'))
    · obtain ⟨T_d', lfts, he, hd', _, _, hhas⟩ := hfieldTypes hconsFalse
      obtain rfl := hd.unique hd'
      subst αs'
      simp only [Option.getD_some] at hτf'
      exact ((hhas τf' hτf' k hk hk').transport_pm_le hΓΓ' hg (AlphaRetargetIn.refl _ _) hO1).retarget_alpha_pol hret
  case lit => intros; trivial
  case resLoan =>
    intro Γ Α Λ v v' c c' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts'
      hv hv' ha hb hp hi hpre hs hd hf ht hvis ih ihf hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v; subst v'
    have hstep : Subtype D Δ Γ Α Λ
        (.resLoan res ℓ α₀ α p c vis β₀ β f ts)
        (.resLoan res' ℓ α₀ α' p' c' vis' β₀ β' f ts') :=
      .resLoan rfl rfl ha hb hp hi hpre hs hd hf ht hvis
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe ha) hwf.1,
      BC.LftLe.trans hwf.2.1 (hΓΓ'.lftLe hb), hwf.2.2.1,
      ih hΓΓ' hg hO1 hgh hA _ (BC.LftSet.filterLe_ctxLe_retarget_to hΓΓ' hret) hwf.2.2.2.1, hstatic.2.1,
      hstatic.2.2.1, (hs.mono hΓΓ' hg hO1).retarget_alpha hret,
      fun hv => ⟨hΓΓ'.lftDead (hd hv), (ht hv).transport_pm_le hΓΓ' hg (AlphaRetargetIn.refl _ _) hO1, (hf hv).transport_pm_le hΓΓ' hg hO1 hA⟩,
      fun hv => hΓΓ'.lftDead (hvis hv),
      hstatic.2.2.2.1, hstatic.2.2.2.2.1, fun τ hτ => (hstatic.2.2.2.2.2 τ hτ).1⟩
  case resBorrow =>
    intro Γ Α Λ v v' res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hv hv' ha hb hpre hs hf hres hΓΓ' hg hO1 hgh hA Αw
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
      (hs.mono hΓΓ' hg hO1).retarget_alpha (BC.LftSet.filterLe_ctxLe_retarget_to hΓΓ' hret),
      hcurrent.symm.trans hstatic.1,
      .transRule (hf.transport_pm_le hΓΓ' hg (AlphaRetargetIn.refl _ _) hO1) hwf.2.2.2.2.2.2.1,
      hstatic.2.1, hstatic.2.2.1, fun τ hτ => (hstatic.2.2.2.2.2 τ hτ).1⟩
  case cyclicResLoan =>
    intro Γ Α Λ v v' c vis vis' ℓ Α_c β₀ β β' f ts ts' hv hv' hb hpre hs hd hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v; subst v'
    exact ⟨BC.LftLe.trans hwf.1 (hΓΓ'.lftLe hb),
      fun hv => hΓΓ'.lftDead (hd hv), (hs.mono hΓΓ' hg hO1).retarget_alpha hret, hwf.2.2.2.1,
      hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, subtypeSequence.wellFormed hD hs hwf.2.2.2.2.2.1⟩
  case cyclicResBorrow =>
    intro Γ Α Λ v v' ℓ Α_c β₀ β β' f₀ f f' p ts ts' hv hv' hb hpre hf hs hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v; subst v'
    have hstep : Subtype D Δ Γ Α Λ
        (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) (.cyclicResBorrow ℓ Α_c β₀ β' f₀ f' p ts') :=
      .cyclicResBorrow rfl rfl hb hpre hf hs
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    have himage := hstatic.toBC
    simp only [Value.toBC, BC.Value.WellFormedL.mutBorrow_iff] at himage
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe hb) hwf.1, hwf.2.1, himage.1,
      .transRule (hf.transport_pm_le hΓΓ' hg (AlphaRetargetIn.refl _ _) hO1) hwf.2.2.2.1,
      (hs.mono hΓΓ' hg hO1).retarget_alpha (BC.LftSet.filterLe_ctxLe_retarget_to hΓΓ' hret),
      hstatic.2.1, hstatic.2.2.2.2.1, fun τ hτ => (hstatic.2.2.2.2.2 τ hτ).1⟩
  case activatedResLoan =>
    intro Γ Α Λ v v' l l' α α' β β' p p' c c' f f' hv hv' hs hd hi ht ih hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v; subst v'
    exact ⟨hΓΓ'.lftDead hd, hs.wf_fwd hD hwf.2.1,
      ih hΓΓ' hg hO1 hgh hA Αw hret hwf.2.2.1, (ht.transport_pm_le hΓΓ' hg (AlphaRetargetIn.refl _ _) hO1).retarget_alpha_pol hret⟩
  case activatedResBorrow =>
    intro Γ Α Λ v v' b b' α α' β β' p p' f f' hv hv' hs hi ht ih hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v; subst v'
    exact ⟨hs.wf_fwd hD hwf.1, ih hΓΓ' hg hO1 hgh hA Αw hret hwf.2.1, (ht.transport_pm_le hΓΓ' hg (AlphaRetargetIn.refl _ _) hO1).retarget_alpha_pol hret⟩
  case activatedResLoanLeft =>
    intro Γ Α Λ v v' l α β p c f hv hf hd hi ht ih hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    exact ih hΓΓ' hg hO1 hgh hA Αw hret hwf.2.2.1
  case activatedResBorrowLeft =>
    intro Γ Α Λ v v' b α β p f hv hd hi ht ih hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v
    exact ih hΓΓ' hg hO1 hgh hA Αw hret hwf.2.1
  case activatedResLoanRight =>
    intro Γ Α Λ v v' α β p c f hv hd hpc hcf ht hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v'
    have hstep : Subtype D Δ Γ Α Λ v (.activatedResLoan α p c β f v) :=
      .activatedResLoanRight rfl hd hpc hcf ht
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    exact ⟨hΓΓ'.lftDead hd, hstatic.1, hwf, (ht.transport_pm_le hΓΓ' hg (AlphaRetargetIn.refl _ _) hO1).retarget_alpha_pol hret⟩
  case activatedResBorrowRight =>
    intro Γ Α Λ v v' α β p f hv ht hΓΓ' hg hO1 hgh hA Αw hret hwf
    subst v'
    have hstep : Subtype D Δ Γ Α Λ v (.activatedResBorrow α p β f v) :=
      .activatedResBorrowRight rfl ht
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    exact ⟨hstatic.1, hwf, (ht.transport_pm_le hΓΓ' hg (AlphaRetargetIn.refl _ _) hO1).retarget_alpha_pol hret⟩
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
    {Γ Γ' : LLBCA.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts) (hgh : Γ.ghosts ⊆ Γ'.ghosts)
    (hwf : v.WellFormed D Δ Γ' Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ v v') (hA : AnchorT Γ Γ' := by anchorT_tac) :
    v'.WellFormed D Δ Γ' Α true :=
  Value.WellFormed.subtype_of_le_retarget hD hΓΓ' hg hO1 hgh
    (fun β hβ => Or.inr ⟨β, hβ, BC.LftLe.refl rfl⟩) hwf.to_allowDead hsub hA

/-- The ambient-context specialisation of `Value.WellFormed.subtype_of_le`; like
    it, its conclusion is in the permissive mode. -/
theorem Value.WellFormed.subtype {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v'.WellFormed D Δ Γ Α true :=
  Value.WellFormed.subtype_of_le hD (BC.Ctx.Le.refl _) (BC.Ctx.Le.refl _) (TransSub.refl _ _)
    (fun _ h => h) hwf hsub

end BorrowCheck.LLBCA

end
