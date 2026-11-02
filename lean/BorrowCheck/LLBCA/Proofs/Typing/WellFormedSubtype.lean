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
public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeHiddenLists

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- `subtypeSequence.wellFormedL` for closed well-formedness. -/
theorem subtypeSequence.wellFormed {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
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
  · exact Or.inr ⟨β, Finset.mem_insert_self _ _, BC.LftLe.refl rfl⟩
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
    ∀ β ∈ Α, BC.LftDead (Γ.kill μ) β ∨ ∃ γ ∈ Αw, BC.LftLe (Γ.kill μ) β γ := by
  intro β hβ
  have hle := LftCtx.ctxLe_kill_self Γ μ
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

/-- The side condition of `Value.WellFormed.subtype_of_le_retarget`: the derivation
    context and the target context have the same BC lifetime context, or the lists of
    the source and the hidden lifetimes of the derivation context are unconstrained in
    the target (as `hidden_wf` gives). By `Subtype.hiddenLists_subset` it covers the
    lists of every value of the derivation. Proof-only. -/
def SubtypeMonoHyp (Γ Γ' : LftCtx) (v : Value) : Prop :=
  Γ.toLftCtx = Γ'.toLftCtx ∨ ∀ x ∈ v.hiddenLists ∪ Γ.hidden, Γ'.toLftCtx.Unconstrained x

theorem SubtypeMonoHyp.of_subset {Γ Γ' : LftCtx} {v w : Value} (h : SubtypeMonoHyp Γ Γ' v)
    (hs : w.hiddenLists ⊆ v.hiddenLists ∪ Γ.hidden) : SubtypeMonoHyp Γ Γ' w :=
  h.imp_right (fun hU x hx => hU x (Finset.union_subset hs Finset.subset_union_right hx))

theorem SubtypeMonoHyp.of_le {Γ Γ' : LftCtx} {v w : Value} (h : SubtypeMonoHyp Γ Γ' v)
    (hs : w.hiddenLists ⊆ v.hiddenLists) : SubtypeMonoHyp Γ Γ' w :=
  h.of_subset (hs.trans Finset.subset_union_left)

theorem SubtypeMonoHyp.child {Γ Γ' : LftCtx} {v w : Value} {e : PathElem}
    (h : SubtypeMonoHyp Γ Γ' v) (hc : v.childAt e = some w) : SubtypeMonoHyp Γ Γ' w :=
  h.of_le (Value.hiddenLists_childAt hc)

theorem SubtypeMonoHyp.step {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v w : Value} (h : SubtypeMonoHyp Γ Γ' v)
    (hs : Subtype D Δ Γ Α Λ v w) : SubtypeMonoHyp Γ Γ' w :=
  h.of_subset hs.hiddenLists_subset

/-- The forgettability premises of a derivation (on a target value) transport along
    `Forgettable.mono_aux`. -/
theorem SubtypeMonoHyp.forget {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v w : Value} (h : SubtypeMonoHyp Γ Γ' v)
    (hs : Subtype D Δ Γ Α Λ v w) : ForgetMonoHyp Γ Γ' w :=
  (h.step hs).imp_right (fun hU x hx => hU x (Finset.mem_union_left _ hx))

/-- A ghost step keeps well-formedness: the new ghost type is compatible with the old one
    and well formed, and it is its own pin. -/
theorem GhostStep.wellFormed {Δ : TyVarCtx} {Γ₀ Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {v v' : Value} (hstep : GhostStep D Δ Γ₀ v v')
    (hwf : v.WellFormed D Δ Γ Α allowDead) : v'.WellFormed D Δ Γ Α allowDead := by
  cases hstep
  case deadMutBorrow hv hv' hc _ hwf' =>
    subst hv hv'
    obtain ⟨hpc, hdead, hwfP, _, hsub, _, _⟩ := hwf
    exact ⟨hpc.trans hc, hdead, hwfP, hwf', hsub, BC.SubtypeM.refl rfl, hwf'⟩
  case cyclicMutBorrow hv hv' hc _ hwf' =>
    subst hv hv'
    obtain ⟨hpc, hdead, hcv, hin, hwfP, _, hsub, _, _⟩ := hwf
    exact ⟨hpc.trans hc, hdead, hcv.trans hc, hin, hwfP, hwf', hsub, BC.SubtypeM.refl rfl, hwf'⟩
  case activatedResLoan hv hv' hc _ hwf' =>
    subst hv hv'
    obtain ⟨hdead, hr, hin, hty⟩ := hwf
    rw [BC.Value.WellFormed.resLoan_iff] at hr
    refine ⟨hdead, ?_, hin, hty⟩
    rw [BC.Value.WellFormed.resLoan_iff]
    exact ⟨hr.1.trans hc, hr.2.1, hr.2.2.1, hwf', hr.2.2.2.2⟩
  case ifThenElse hv hv' hc _ hwf' =>
    subst hv hv'
    obtain ⟨hin, _, hcv, _, _⟩ := hwf
    exact ⟨hin, hwf', hcv.trans hc, BC.SubtypeM.refl rfl, hwf'⟩

/-- `Value.WellFormed.subtype_of_le` with the derivation's index `Α` decoupled
    from the well-formedness index `Αw`: `Α` need only retarget into `Αw` in
    the weaker context. -/
theorem Value.WellFormed.subtype_of_le_retarget {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' : LftCtx} {Α Αw : BC.LftSet} {Λ : Finset LoanId}
    {v v' : Value} (hΓΓ' : BC.Ctx.Le Γ Γ') (hH : SubtypeMonoHyp Γ Γ' v)
    (hret : ∀ β ∈ Α, BC.LftDead Γ' β ∨ ∃ γ ∈ Αw, BC.LftLe Γ' β γ)
    (hwf : v.WellFormed D Δ Γ' Αw true)
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v'.WellFormed D Δ Γ' Αw true := by
  /- The derivation's index `Α` and the well-formedness index are decoupled:
     behind a borrow the derivation filters in `Γ` while well-formedness filters
     in `Γ'`, so only a retargeting from the former to the latter survives. -/
  revert Αw
  revert hH
  revert hΓΓ'
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Γ Α _ v v' _ => BC.Ctx.Le Γ Γ' → SubtypeMonoHyp Γ Γ' v →
      ∀ Αw : BC.LftSet,
      (∀ β ∈ Α, BC.LftDead Γ' β ∨ ∃ γ ∈ Αw, BC.LftLe Γ' β γ) →
      v.WellFormed D Δ Γ' Αw true → v'.WellFormed D Δ Γ' Αw true)
    (motive_2 := fun Γ _ _ _ _ => True)
  case refl =>
    intros
    subst_vars
    assumption
  case ghost =>
    intro Γ Α Λ v v' _ hstep hΓΓ' hH Αw hret hwf
    exact hstep.wellFormed hwf
  case transRule =>
    intro Γ Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ hΓΓ' hH Αw hret hwf
    exact ih₁₂ hΓΓ' (hH.step h₀₁) Αw hret (ih₀₁ hΓΓ' hH Αw hret hwf)
  case literalValue | symbolicElim | symbolicSubtype =>
    intros
    subst_vars
    trivial
  case fnPtr =>
    intro Γ Α Λ v v' f τs τ_fn τ'_fn τ_fn_0 n' C' τs' τ' hv hv' hshape hs hΓΓ' hH Αw hret
      hwf
    subst hv; subst hv'
    obtain ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ'', hτ0, hsig, hwfτ, hwfs, hsym, hvalid, hmove,
      hforget, hfresh, hpin, hw0, -⟩ := hwf
    have hs' := (hs.mono hΓΓ').toSharedRec
    exact ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ'', hτ0, hsig,
      hs.wf_fwd hD hwfτ, hwfs, hsym, hvalid, hmove, hforget, hfresh,
      .transRule hpin hs', hw0, _, _, _, _, hshape⟩
  case fnPtr => intros; trivial
  case ifThenElse =>
    intro Γ Α Λ source target v v' s b τ_i_0 τ τ' hv hv' hinner ht ih hΓΓ' hH Αw hret hwf
    subst source; subst target
    have hinnerWf := ih hΓΓ' (hH.child (e := .ifThenElse) rfl) Αw hret hwf.1
    exact ⟨hinnerWf, ht.wf_fwd hD hwf.2.1,
      (hwf.2.2.1.subtype hD hinner hwf.1 hinnerWf).compat
        (ht.toCompatRec hD hwf.2.1.toL),
      BC.SubtypeM.transRule hwf.2.2.2.1
        ((ht.mono hΓΓ').toSharedRec), hwf.2.2.2.2⟩
  case mutBorrow =>
    intro Γ Α Λ v v' ℓ α₀ α β τ_p_0 τ_p τ'_p v_c v'_c
      hv hv' hα hpromise hsubInner ih hΓΓ' hH Αw hret hwf
    subst v
    subst v'
    rcases hwf with ⟨hlft, hcompat, hpin, hwfInner, hwfP⟩
    have hwfP' := hpromise.wf_bwd hD hwfP
    have hwfOut := ih hΓΓ' (hH.child (e := .deref) rfl) _
      (BC.LftSet.filterLe_ctxLe_retarget_to hΓΓ' hret) hwfInner
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe hα) hlft,
      (hcompat.subtype hD hsubInner hwfInner hwfOut).compat
        (BC.Compat.symm (hpromise.toCompatRec hD hwfP'.toL)),
      (hpromise.mono hΓΓ').trans hpin, hwfOut, hwfP'⟩
  case deadMutBorrow =>
    intro Γ Α Λ v v' α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c
      hv hv' hα hpromise hcurrent hΓΓ' hH Αw hret hwf
    subst v
    subst v'
    obtain ⟨hpc, hdead, hwfP, hwfC, hsub, hshr, hwfC₀⟩ := hwf
    have hwfP' := hpromise.wf_bwd hD hwfP
    have hwfC' : BC.Value.WellFormed D Δ.toBC τ'_c :=
      hcurrent.wf_fwd hD hwfC
    exact ⟨BC.Compat.trans (hpromise.toCompatRec hD hwfP'.toL)
        (BC.Compat.trans hpc (hcurrent.toCompatRec hD hwfC.toL)),
      BC.LftDead.leDead hdead (hΓΓ'.lftLe hα), hwfP', hwfC',
      BC.Subtype.trans (hpromise.mono hΓΓ') hsub,
      BC.SubtypeM.transRule hshr ((hcurrent.mono hΓΓ').toSharedRec),
      hwfC₀⟩
  case shrBorrow =>
    intro Γ Α Λ v v' ℓ α₀ τ₀ α β τ τ'
      hv hv' hα hshared hΓΓ' hH Αw hret hwf
    subst v
    subst v'
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe hα) hwf.1,
      BC.SubtypeM.transRule hwf.2.1 (hshared.mono hΓΓ'),
      hwf.2.2.1,
      hshared.wf_fwd hD hwf.2.2.2⟩
  case deadShrBorrow =>
    intro Γ Α Λ v v' α β τ₀ τ τ' hv hv' hα hshared hΓΓ' hH Αw hret hwf
    subst v
    subst v'
    exact ⟨BC.LftDead.leDead hwf.1 (hΓΓ'.lftLe hα),
      hshared.wf_fwd hD hwf.2.1,
      BC.SubtypeM.transRule hwf.2.2.1 (hshared.mono hΓΓ'), hwf.2.2.2⟩
  case mutLoan =>
    intro Γ Α Λ v v' vis vis' ℓ α₀ α β τ_f τs τs'
      hv hv' hα hprefix hseq hdead hΓΓ' hH Αw hret hwf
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
    intro Γ Α Λ v v' vis vis' ℓ Α_c α β τ_f τs τs'
      hv hv' hα hprefix hseq hdead hΓΓ' hH Αw hret hwf
    subst v
    subst v'
    exact ⟨fun hvis => hΓΓ'.lftDead (hdead hvis), hwf.2.1,
      (hseq.mono hΓΓ').retarget_alpha hret, hwf.2.2.2.1,
      subtypeSequence.wellFormed hD hseq hwf.2.2.2.1⟩
  case cyclicMutBorrow =>
    /- Subtype-CyclicMutableBorrow mirrors Subtype-DeadMutableBorrow: the
       promise moves contravariantly, the current type covariantly, and the
       retained value is left fixed, so `v_c ≤ τ_c ≤ τ'_c` survives. -/
    intro Γ Α Λ v v' ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hv hv' hα hpromise hcurrent hΓΓ' hH Αw hret hwf
    subst v
    subst v'
    obtain ⟨hpc, hdead, hsubV, hwfInner, hwfP, hwfC, hsub, hshr, hwfC₀⟩ := hwf
    have hwfP' := hpromise.wf_bwd hD hwfP
    have hwfC' : BC.Value.WellFormed D Δ.toBC τ'_c :=
      hcurrent.wf_fwd hD hwfC
    exact ⟨BC.Compat.trans (hpromise.toCompatRec hD hwfP'.toL)
        (BC.Compat.trans hpc (hcurrent.toCompatRec hD hwfC.toL)),
      BC.LftDead.leDead hdead (hΓΓ'.lftLe hα),
      BC.Compat.trans hsubV (hcurrent.toCompatRec hD hwfC.toL),
      hwfInner, hwfP', hwfC',
      BC.Subtype.trans (hpromise.mono hΓΓ') hsub,
      BC.SubtypeM.transRule hshr ((hcurrent.mono hΓΓ').toSharedRec),
      hwfC₀⟩
  case virtualMutLoan =>
    intro Γ Α Λ v v' v_inner v'_inner α₀ α β τ_f
      τs τs' hv hv' hα hprefix hsubInner hseq hbase
      hforget ih _ hΓΓ' hH Αw hret hwf
    subst v
    subst v'
    exact ⟨ih hΓΓ' (hH.child (e := .loan) rfl) Αw hret hwf.1,
      BC.LftLe.trans hwf.2.1 (hΓΓ'.lftLe hα),
      (hbase.mono (LftCtx.ctxLe_kill hΓΓ' (some α₀))).retarget_alpha (retarget_kill hret),
      (hseq.mono hΓΓ').retarget_alpha hret,
      (Forgettable.mono_aux hΓΓ' ((hH.child (e := .loan) rfl).forget hsubInner)
        hforget).change_alpha_inside,
      hwf.2.2.2.2.2.1,
      subtypeSequence.wellFormed hD hseq hwf.2.2.2.2.2.1⟩
  case fakeMutLoan =>
    intro Γ Α Λ v v' v_inner v'_inner α β
      hv hv' hα hsubInner ih hΓΓ' hH Αw hret hwf
    subst v
    subst v'
    exact ih hΓΓ' (hH.child (e := .loan) rfl) Αw hret hwf
  case fakeMutLoanDeadLeft =>
    intro Γ Α Λ v v' v_inner α hv hdead hsubInner ih hΓΓ' hH Αw hret hwf
    subst v
    exact ih hΓΓ' (hH.child (e := .loan) rfl) Αw hret hwf
  case shrLoan =>
    intro Γ Α Λ v v' v_inner v'_inner vis vis' ℓ α β
      hv hv' hα hhidden hsubInner ih hΓΓ' hH Αw hret hwf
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
            refine ⟨by simp, ih hΓΓ' (hH.child (e := .loan) rfl) _ (retarget_insert hret)
              (hwfInner.relax_alpha (fun γ hγ => ?_))⟩
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact ⟨β, Finset.mem_insert_self _ _, hΓΓ'.lftLe hα⟩
            · exact ⟨γ, Finset.mem_insert_of_mem hγ, BC.LftLe.refl rfl⟩
        | false =>
            refine ⟨fun _ => hiddenJustify rfl (hhidden' rfl),
              ih hΓΓ' (hH.child (e := .loan) rfl) _ hret
                (hwfInner.change_alpha (fun γ hγ => ?_))⟩
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · rcases hhidden' rfl with hdead | ⟨γ₀, hγ₀, hle₀⟩
              · exact Or.inl (hdead.leDead (hΓΓ'.lftLe hα))
              · exact Or.inr ⟨γ₀, hγ₀, BC.LftLe.trans (hΓΓ'.lftLe hα) hle₀⟩
            · exact Or.inr ⟨γ, hγ, BC.LftLe.refl rfl⟩
    | false =>
        cases vis' with
        | true =>
            exact ⟨by simp, ih hΓΓ' (hH.child (e := .loan) rfl) _ (retarget_insert hret)
              (hwfInner.mono_alpha (Finset.subset_insert _ _))⟩
        | false =>
            exact ⟨fun _ => hiddenJustify rfl (hhidden' rfl),
                ih hΓΓ' (hH.child (e := .loan) rfl) Αw hret hwfInner⟩
  case shrLoanDeadLeft =>
    intro Γ Α Λ v v' v_inner vis ℓ α hv hdead hsubInner ih hΓΓ' hH Αw hret hwf
    subst v
    try simp only [BC.LftVar.monadLift_eq_ofOpt] at hdead
    refine ih hΓΓ' (hH.child (e := .loan) rfl) Αw hret ?_
    obtain ⟨-, hwfInner⟩ := hwf
    cases vis with
    | false => exact hwfInner
    | true =>
        refine hwfInner.change_alpha (fun γ hγ => ?_)
        rcases Finset.mem_insert.mp hγ with rfl | hγ
        · exact Or.inl (hΓΓ'.lftDead hdead)
        · exact Or.inr ⟨γ, hγ, BC.LftLe.refl rfl⟩
  case box =>
    intro Γ Α Λ v v' v_inner v'_inner hv hv' hsubInner ih hΓΓ' hH Αw hret hwf
    subst v
    subst v'
    exact ih hΓΓ' (hH.child (e := .deref) rfl) Αw hret hwf
  case tuple =>
    intro Γ Α Λ v v' vs vs' hv hv' hlen hsubs ih hΓΓ' hH Αw hret hwf
    subst v
    subst v'
    exact Values.WellFormed.of_get (fun i hi =>
      ih i (by grind) hΓΓ' (hH.of_le (Value.hiddenLists_tuple_get i (by grind))) Αw hret
        (Values.WellFormed.get hwf i (by grind)))
  case bot =>
    intro Γ Α Λ v v' v_inner v'_inner τ_b hv hv' hsubInner
      hforget hcompat ih _ hΓΓ' hH Αw hret hwf
    subst v
    subst v'
    have hin := ih hΓΓ' hH Αw hret hwf
    exact ⟨(Forgettable.mono_aux hΓΓ' (hH.forget hsubInner) hforget).retarget_alpha hret,
      hcompat, hin,
      BC.Compat.wf_fwd hcompat hD (hin.weak hD).toBCWF⟩
  case botBotEmpty =>
    intros
    subst_vars
    rename_i hc _ _ _ _ _
    exact hc.wf_fwd hD (by assumption)
  case botBotValue =>
    intro Γ Α Λ v v' v_inner w_inner τ τ' hv hv' hcompat hsubInner
      hforget hinnerCompat ih _ hΓΓ' hH Αw hret hwf
    subst v
    subst v'
    exact ⟨(Forgettable.mono_aux hΓΓ' ((hH.child (e := .bot) rfl).forget hsubInner)
        hforget).retarget_alpha hret, hinnerCompat,
      ih hΓΓ' (hH.child (e := .bot) rfl) Αw hret hwf.2.2.1,
      hcompat.wf_fwd hD hwf.2.2.2⟩
  case virtualMutLoanRight =>
    intro Γ Α Λ v v' v_inner v'_inner α τ_f τs
      hv hv' hlive hsubInner hforget hbase hseq ih _ hΓΓ' hH Αw hret hwf
    subst v
    subst v'
    have hwfF : BC.Value.WellFormed D Δ.toBC τ_f :=
      hbase.wf_fwd hD
        ((ih hΓΓ' hH Αw hret hwf).weak hD).toBCWF
    exact ⟨ih hΓΓ' hH Αw hret hwf, BC.LftLe.refl rfl,
      (hbase.mono (LftCtx.ctxLe_kill hΓΓ' (some α))).retarget_alpha (retarget_kill hret),
      (hseq.mono hΓΓ').retarget_alpha hret,
      (Forgettable.mono_aux hΓΓ' (hH.forget hsubInner) hforget).change_alpha_inside,
      hwfF,
      subtypeSequence.wellFormed hD hseq hwfF⟩
  case fakeMutLoanRight =>
    intro Γ Α Λ v v' v_inner v'_inner α hv hv' hsubInner ih hΓΓ' hH Αw hret hwf
    subst v
    subst v'
    exact ih hΓΓ' hH Αw hret hwf
  case shrLoanRight =>
    intro Γ Α Λ v v' v_inner v'_inner vis ℓ α hv hv' hfresh
      _hvalueFresh hhidden hsubInner ih hΓΓ' hH Αw hret hwf
    subst v
    subst v'
    cases vis with
    | false =>
        refine ⟨fun hvis => ?_, ih hΓΓ' hH Αw hret hwf⟩
        obtain ⟨β, hβ, hle⟩ := hhidden hvis
        exact hiddenJustify rfl (retarget_through hret (Or.inr ⟨β, hβ, hΓΓ'.lftLe hle⟩))
    | true =>
        exact ⟨fun hvis => absurd hvis (by simp),
          ih hΓΓ' hH _ (retarget_insert hret) (hwf.mono_alpha (Finset.subset_insert _ _))⟩
  case virtualMutLoanDeadLeft =>
    intro Γ Α Λ v v' v_inner α₀ α τ_f τ_seq vl
      hv hdead hlen hfirst hlast hsubs htos ih hΓΓ' hH Αw hret hwf
    subst v
    have hchainH : ∀ i, (hi : i ≤ (τ_f :: τ_seq).length) →
        SubtypeMonoHyp Γ Γ' (vl.get ⟨i, by rw [hlen]; omega⟩) := by
      intro i hi
      induction i with
      | zero =>
          have h₀ := hH.child (e := .loan) rfl
          rw [← hfirst] at h₀
          exact h₀
      | succ i ihIndex =>
          exact SubtypeMonoHyp.step (Γ := Γ.seal) (ihIndex (Nat.le_of_succ_le hi))
            (hsubs i (Nat.lt_of_succ_le hi))
    have hchain : ∀ i, (hi : i ≤ (τ_f :: τ_seq).length) →
        (vl.get ⟨i, by rw [hlen]; omega⟩).WellFormed D Δ Γ' Αw true := by
      intro i hi
      induction i with
      | zero =>
          simpa [hfirst] using hwf.1
      | succ i ihIndex =>
          exact ih i (Nat.lt_of_succ_le hi) hΓΓ' (hchainH i (Nat.le_of_succ_le hi)) Αw hret
            (ihIndex (Nat.le_of_succ_le hi))
    have hlastWf :=
      hchain (τ_f :: τ_seq).length (Nat.le_refl _)
    simpa only [List.get_eq_getElem, hlast] using hlastWf
  case adt =>
    intro Γ Α Λ v v' T n cons cons' αs αs' τs τs' vs vs' ηs ηs' τ_h_0? τ'_h_0?
      hv hv' hshape hshape' hhid hlenη hlenττ' hcompatτ hbcsub hpinCons hpin hlen hfieldsub hfieldTypes ih hΓΓ' hH
      Αw
      hret hwf
    subst v
    subst v'
    obtain ⟨hvsWf, hargs, T_d, hd, hshapeSrc, hnlt, hlenτ, hlenα, hηs, -, hlenvs, hcompat, -,
      hpinSrc, hpinNone⟩ := hwf
    have hwfs : ∀ j (hj : j < τs'.length), BC.Value.WellFormed D Δ.toBC τs'[j] := fun j hj =>
      (hcompatτ j (by omega)).wf_fwd hD (hargs _ (List.getElem_mem (by omega)))
    have hlenα' : ∀ lfts, αs' = some lfts → lfts.length = T_d.lifetimes.length := by
      intro lfts he
      have hc : cons' = false := by
        cases cons' with
        | false => rfl
        | true => simp [he] at hshape'
      obtain ⟨Td, lfts', he', hd', hl, -⟩ := hfieldTypes hc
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
        ih k (by omega) hΓΓ' (hH.of_le (Value.hiddenLists_adt_get k (by omega))) Αw hret
          (Values.WellFormed.get hvsWf k (by omega)))
    have hηs' : ηs' = [] ∨ ηs'.length = (T_d.ctorExists n).length := by
      cases cons' with
      | false =>
          obtain ⟨Td, lfts', -, hd', -, -, hηlen, -⟩ := hfieldTypes rfl
          obtain rfl := hd.unique hd'
          exact Or.inr hηlen
      | true =>
          rcases hhid with ⟨-, -, h | h | ⟨-, -, -⟩⟩ | ⟨-, hc, -⟩ | ⟨-, hc, -⟩ | ⟨-, -, h, -⟩
          · rw [h]
            exact hηs
          · exact Or.inl h
          · by_cases hnil : ηs' = []
            · exact Or.inl hnil
            · obtain ⟨Td, hd', hηlen⟩ := hlenη rfl hnil
              obtain rfl := hd.unique hd'
              exact Or.inr hηlen
          · cases hc
          · cases hc
          · exact Or.inl h
    have hfold' : cons' = false ∧ T_d.ctorExists n ≠ [] → ηs' ≠ [] := by
      rintro ⟨hc, hne⟩ hnil
      obtain ⟨Td, lfts', -, hd', -, -, hηlen, -⟩ := hfieldTypes hc
      obtain rfl := hd.unique hd'
      rw [hnil] at hηlen
      exact hne (List.eq_nil_of_length_eq_zero hηlen.symm)
    simp only [Value.WellFormed]
    refine ⟨hvs'Wf, hargs', T_d, hd, hshape', hnlt, hlenττ'.symm.trans hlenτ, hlenα', hηs',
      hfold', by omega, fun k hk hk' => ?_, fun lfts hc k hk hk' => ?_, ?_,
      Subtype.adt_pin_none hshape' hhid hpinCons hpin hpinNone⟩
    · -- the declared field types at the source arguments have the same shapes
      -- as those at the target arguments
      set τf := T_d.fieldTypes n (αs.getD T_d.emptyLftArgs) τs (T_d.emptyExistsArgs n)
        with hτfDef
      have hshapesf :=
        BC.TypeDecl.fieldTypes_shape (T_d := T_d) (n := n)
          (αs := αs.getD T_d.emptyLftArgs) (γs := T_d.emptyExistsArgs n) hshapes
          (τf := T_d.fieldTypes n (αs'.getD T_d.emptyLftArgs) τs' (T_d.emptyExistsArgs n)) rfl
      have hlenvsf : vs.length = τf.length :=
        length_eq_fieldTypes hlenvs (αs.getD T_d.emptyLftArgs) τs (T_d.emptyExistsArgs n)
      have hlenf := BC.Values.shape_map_length hshapesf
      -- `CompatType` only constrains shapes, and both steps preserve them
      have hkSource : k < vs.length := by omega
      have hkf : k < τf.length := by omega
      have hcompatSource : CompatType D vs[k] τf[k] :=
        hcompat k hkSource hkf
      have hwfSource := Values.WellFormed.get hvsWf k hkSource
      have hcompatTarget : CompatType D vs'[k] τf[k] :=
        hcompatSource.subtype hD (hfieldsub k hkSource) hwfSource
          (Values.WellFormed.get hvs'Wf k (by omega))
      have hwfτf' : ∀ k (hk : k <
          (T_d.fieldTypes n (αs'.getD T_d.emptyLftArgs) τs' (T_d.emptyExistsArgs n)).length),
          BC.Value.WellFormedLayout D Δ.toBC
            (T_d.fieldTypes n (αs'.getD T_d.emptyLftArgs) τs' (T_d.emptyExistsArgs n))[k] :=
        BC.TypeDecl.fieldTypes_wellFormedLayout hD hd hwfAdt' (n := n)
      have hwfτfk := CompatType.wellFormedLayout_target hD hwfSource hcompatSource
      exact hcompatTarget.compat
        (BC.Compat.ofShapeRec hwfτfk.toL (hwfτf' k hk').toL (hwfτfk.closed _)
          ((hwfτf' k hk').closed _)
          (BC.Values.shape_map_getElem hshapesf k hkf hk'))
    · obtain ⟨T_d', lfts', he, hd', -, -, -, hhas⟩ := hfieldTypes hc.2
      obtain rfl := hd.unique hd'
      obtain rfl := Option.some.inj (hc.1.symm.trans he)
      exact (BC.Subtype.mono hΓΓ' (hhas _ rfl k hk hk')).retarget_alpha hret
    · rintro lfts ⟨hlfts, hc', hne⟩
      have hp := hpin lfts ⟨hlfts, hc'⟩
      cases cons with
      | true =>
          simp only [↓reduceIte, ne_eq, hne, not_false_eq_true] at hp
          refine ⟨lfts, τs', hp, .refl rfl, ?_⟩
          refine BC.Value.WellFormed.adt_iff.mpr
            ⟨⟨T_d, hd, ?_, hlenτ.symm.trans hlenττ'⟩, hargs', lftClosed_coes lfts⟩
          rw [length_coe]
          exact (hlenα' lfts hlfts).symm
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hp
          have hηeq : ηs' = ηs := by
            rcases hhid with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, he⟩ | ⟨-, h1, -⟩
            · cases h1
            · cases h1
            · exact he
            · rw [hc'] at h1
              cases h1
          subst hηeq
          cases αs with
          | none => simp at hshapeSrc
          | some lfts₀ =>
              obtain ⟨αs_0, τs_0, hp0, hsub0, hwf0⟩ := hpinSrc lfts₀ ⟨rfl, rfl, hne⟩
              refine ⟨αs_0, τs_0, hp.trans hp0, ?_, hwf0⟩
              exact BC.SubtypeM.transRule hsub0
                (BC.Subtype.mono hΓΓ' (hbcsub lfts₀ lfts rfl hlfts)).toSharedRec
  case lit => intros; trivial
  case resLoan =>
    intro Γ Α Λ v v' c c' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts'
      hv hv' ha hb hp hi hpre hs hd hf ht hvis ih ihf hΓΓ' hH Αw hret hwf
    subst v; subst v'
    have hstep : Subtype D Δ Γ Α Λ
        (.resLoan res ℓ α₀ α p c vis β₀ β f ts)
        (.resLoan res' ℓ α₀ α' p' c' vis' β₀ β' f ts') :=
      .resLoan rfl rfl ha hb hp hi hpre hs hd hf ht hvis
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe ha) hwf.1,
      BC.LftLe.trans hwf.2.1 (hΓΓ'.lftLe hb), hwf.2.2.1,
      ih hΓΓ' (hH.child (e := .loan) rfl) _ (BC.LftSet.filterLe_ctxLe_retarget_to hΓΓ' hret)
        hwf.2.2.2.1, hstatic.2.1,
      hstatic.2.2.1, (hs.mono hΓΓ').retarget_alpha hret,
      fun hv => ⟨hΓΓ'.lftDead (hd hv), (ht hv).mono hΓΓ',
        Forgettable.mono_aux hΓΓ' ((hH.child (e := .loan) rfl).forget hi) (hf hv)⟩,
      fun hv => hΓΓ'.lftDead (hvis hv),
      hstatic.2.2.2.1, hstatic.2.2.2.2.1, fun τ hτ => (hstatic.2.2.2.2.2 τ hτ).1⟩
  case resBorrow =>
    intro Γ Α Λ v v' res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hv hv' ha hb hpre hs hf hres hΓΓ' hH
      Αw       hret hwf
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
    intro Γ Α Λ v v' c vis vis' ℓ Α_c β₀ β β' f ts ts' hv hv' hb hpre hs hd hΓΓ' hH Αw hret
      hwf
    subst v; subst v'
    exact ⟨BC.LftLe.trans hwf.1 (hΓΓ'.lftLe hb),
      fun hv => hΓΓ'.lftDead (hd hv), (hs.mono hΓΓ').retarget_alpha hret, hwf.2.2.2.1,
      hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, subtypeSequence.wellFormed hD hs hwf.2.2.2.2.2.1⟩
  case cyclicResBorrow =>
    intro Γ Α Λ v v' ℓ Α_c β₀ β β' f₀ f f' p ts ts' hv hv' hb hpre hf hs hΓΓ' hH Αw hret
      hwf
    subst v; subst v'
    have hstep : Subtype D Δ Γ Α Λ
        (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) (.cyclicResBorrow ℓ Α_c β₀ β' f₀ f' p ts') :=
      .cyclicResBorrow rfl rfl hb hpre hf hs
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    have himage := hstatic.toBC
    simp only [Value.toBC, BC.Value.WellFormedL.mutBorrow_iff] at himage
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe hb) hwf.1, hwf.2.1, himage.1,
      (hf.mono hΓΓ').trans hwf.2.2.2.1,
      (hs.mono hΓΓ').retarget_alpha (BC.LftSet.filterLe_ctxLe_retarget_to hΓΓ' hret),
      hstatic.2.1, hstatic.2.2.2.2.1, fun τ hτ => (hstatic.2.2.2.2.2 τ hτ).1⟩
  case activatedResLoan =>
    intro Γ Α Λ v v' l l' α α' β β' p p' c c' f f' hv hv' hs hd hi ht ih hΓΓ' hH Αw hret
      hwf
    subst v; subst v'
    exact ⟨hΓΓ'.lftDead hd, hs.wf_fwd hD hwf.2.1,
      ih hΓΓ' (hH.child (e := .loan) rfl) Αw hret hwf.2.2.1,
      (ht.mono hΓΓ').retarget_alpha hret⟩
  case activatedResBorrow =>
    intro Γ Α Λ v v' b b' α α' β β' p p' f f' hv hv' hs hi ht ih hΓΓ' hH Αw hret hwf
    subst v; subst v'
    exact ⟨hs.wf_fwd hD hwf.1, ih hΓΓ' (hH.child (e := .loan) rfl) Αw hret hwf.2.1,
      (ht.mono hΓΓ').retarget_alpha hret⟩
  case activatedResLoanLeft =>
    intro Γ Α Λ v v' l α β p c f hv hd hi ht ih hΓΓ' hH Αw hret hwf
    subst v
    exact ih hΓΓ' (hH.child (e := .loan) rfl) Αw hret hwf.2.2.1
  case activatedResBorrowLeft =>
    intro Γ Α Λ v v' b α β p f hv hd hi ht ih hΓΓ' hH Αw hret hwf
    subst v
    exact ih hΓΓ' (hH.child (e := .loan) rfl) Αw hret hwf.2.1
  case activatedResLoanRight =>
    intro Γ Α Λ v v' α β p c f hv hd hpc hcf ht hΓΓ' hH Αw hret hwf
    subst v'
    have hstep : Subtype D Δ Γ Α Λ v (.activatedResLoan α p c β f v) :=
      .activatedResLoanRight rfl hd hpc hcf ht
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    exact ⟨hΓΓ'.lftDead hd, hstatic.1, hwf, (ht.mono hΓΓ').retarget_alpha hret⟩
  case activatedResBorrowRight =>
    intro Γ Α Λ v v' α β p f hv ht hΓΓ' hH Αw hret hwf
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
    {v v' : Value} (hΓΓ' : BC.Ctx.Le Γ Γ') (hH : SubtypeMonoHyp Γ Γ' v)
    (hwf : v.WellFormed D Δ Γ' Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v'.WellFormed D Δ Γ' Α true :=
  Value.WellFormed.subtype_of_le_retarget hD hΓΓ' hH
    (fun β hβ => Or.inr ⟨β, hβ, BC.LftLe.refl rfl⟩) hwf.to_allowDead hsub

/-- The ambient-context specialisation of `Value.WellFormed.subtype_of_le`; like
    it, its conclusion is in the permissive mode. -/
theorem Value.WellFormed.subtype {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v'.WellFormed D Δ Γ Α true :=
  Value.WellFormed.subtype_of_le hD (BC.Ctx.Le.refl Γ) (Or.inl rfl) hwf hsub

end BorrowCheck.LLBCA

end
