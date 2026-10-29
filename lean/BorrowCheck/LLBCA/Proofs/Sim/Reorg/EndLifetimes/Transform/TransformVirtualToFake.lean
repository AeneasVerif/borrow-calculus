module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.SequenceLinksBorrowEdge
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.SubtypeStepsPreservation

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Read.fakeMutLoan_inner_vtf
    {α : Option Lifetime} {v : Value}
    {Q : PathElems} {r : Value}
    (hread : Read (.fakeMutLoan α v) Q r)
    (hroot : r ≠ .fakeMutLoan α v) :
    ∃ R, Q = .loan :: R ∧ Read v R r := by
  cases Q with
  | nil =>
      have heq := Read.det hread (.base rfl rfl)
      exact (hroot heq).elim
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ :=
        Read.cons_iff.mp hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨R, rfl, hinner⟩
      | bot => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild
      | field i | ifThenElse => simp [Value.childAt] at hchild

private theorem Value.virtualMutLoan_fakeMutLoan_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} {α₀ α : Lifetime}
    {β : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (hD : D.WellFormed)
    (hsourceWf :
      (Value.virtualMutLoan α₀ α source τ_f τs).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.fakeMutLoan β target).WellFormed D Δ Γ Α true)
    (hseq :
      subtypedValSequence D Δ (.ext Γ) Α Λ source (τ_f :: τs) target)
    (hto : target.toBC = latestFuture τ_f τs) :
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      Value.SatBelowMode Γ' ∅ m
        (.virtualMutLoan α₀ α source τ_f τs) →
      SharedSubtypeVT D Δ Γ' m
        (.virtualMutLoan α₀ α source τ_f τs) τ →
      SharedSubtypeVT D Δ Γ' m (.fakeMutLoan β target) τ := by
  intro Γ' m τ hm hΓΓ' hsat hview
  have hsteps := hseq.subtypeSteps
  have htargetInnerWf : target.WellFormed D Δ Γ Α true := by
    exact htargetWf
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D
        (Value.virtualMutLoan α₀ α source τ_f τs) σ →
      CompatType D (Value.fakeMutLoan β target) σ := by
    intro σ hcompat
    have hshape :
        (Value.fakeMutLoan β target).toBC.shape = σ.shape := by
      calc
        (Value.fakeMutLoan β target).toBC.shape =
            (Value.virtualMutLoan α₀ α source τ_f τs).toBC.shape := by
              simp only [Value.toBC]
              rw [hto]
              simp [BC.Value.shape]
        _ = σ.shape := BC.Compat.toShape hcompat
    have hwfσ : BC.Value.WellFormedL D Δ.toBC σ :=
      hcompat.wellFormedL_target hD hsourceWf
    exact BC.Compat.ofShapeRec
        (by
          simp only [Value.toBC]
          exact BC.Value.WellFormedL.mutLoan_iff.mpr
            htargetInnerWf.toBC)
        hwfσ
        (by
          simp only [Value.toBC]
          exact ⟨by simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.LC_ofOpt],
            (htargetInnerWf.weak hD).toBC_closed⟩)
        ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed) hshape
  /- The stored-view rules: the view of a future value `τ_view` climbs the
     subtyping chain from the loan's content to the fake loan's content. -/
  have hstored : ∀ {Γ'' : LftCtx} {m'' : BC.ExtSubtypeMode} {τ'' : BC.Value}
      {β'' : Option Lifetime} {τ_view : BC.Value}, m''.IsShared →
      BC.Ctx.Le Γ Γ'' → Value.SatBelowMode Γ'' ∅ m'' source → τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ'') ∅ m'' (.mutLoan β'' τ_view) τ'' →
      SharedSubtypeVT D Δ Γ'' m'' (.fakeMutLoan β target) τ'' := by
    intro Γ'' m'' τ'' β'' τ_view hm'' hΓΓ'' hsat'' hmem hbc
    obtain ⟨vl, hlen, hfirst, hlast, hsubs, htos⟩ :=
      subtypedValSequence.exists_chain hseq
    have hsats := Value.SatBelowMode.chain hlen hfirst hsubs hsat''
    have hsharedInner :=
      SharedSubtypeVT.chain_from_stored_view_retarget_hid hD
        hlen hfirst hlast hsubs htos
        (fun i hi hwf hshared =>
          hshared.subtype_of_le hD hm'' hΓΓ'' (BC.Ctx.Le.refl Γ) (BC.Ctx.Le.refl Γ)
            hΓΓ'' hwf (hsats i (Nat.le_of_lt hi)) (hsubs i hi))
        (BC.Ctx.Le.refl Γ) (BC.Ctx.Le.refl Γ) (fun _ hβ => Or.inr hβ) hsourceWf.1 hmem
        (fun hwf hto hshc => by
          have hexact := hwf.shared_toBC BC.ExtSubtypeMode.isShared_sharedStrict hD
            Value.SatBelowMode.sharedStrict
          rw [hto] at hexact
          exact SharedSubtypeVT.trans hm'' hD hwf
            (hsat''.sub (fun _ => hshc _))
            (.mutLoanRight rfl
              (hexact.mono_of_wf hD hwf (LftCtx.kill_toLftCtx Γ'' _ ▸
                BC.Ctx.Le.trans hΓΓ'' (BC.Ctx.Le.kill_self _ _))))
            hbc)
    exact .fakeMutLoanSkip rfl hsharedInner
  generalize hsrc : Value.virtualMutLoan α₀ α source τ_f τs = w at hview
  induction hview with
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (ih hm hΓΓ' hsat hsrc)
  | resBorrowRight ht hi ih =>
      subst ht
      exact .resBorrowRight rfl (ih hm hΓΓ' hsat hsrc)
  | bot hτ hcompat =>
      subst hsrc
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner ih =>
      exact .mutLoanRight hτ (ih BC.ExtSubtypeMode.isShared_sharedStrict
        (by rw [LftCtx.kill_toLftCtx]; exact hΓΓ'.trans (BC.Ctx.Le.kill_self _ _))
        Value.SatBelowMode.sharedStrict hsrc)
  | shrLoanRight hτ hinner ih =>
      exact .shrLoanRight hτ (ih hm hΓΓ' hsat hsrc)
  | mutLoanRightExists hτ hmρ hinner hsub ih =>
      exact .mutLoanRightExists hτ hmρ (ih hm hΓΓ' hsat hsrc) hsub
  | resBorrowRightExists hτ hmρ hinner hsub ih =>
      exact .resBorrowRightExists hτ hmρ (ih hm hΓΓ' hsat hsrc) hsub
  | lower hmρ hle hinner ih =>
      -- TODO(exadt-w3): SharedSubtype-Lower case: the IH needs `SatBelowMode Γ' ∅ (shared-exists(ρ))` of the source (below the longer `ρ`), while `hsat` only gives it below `ρ'`.
      sorry
  | virtualMutLoan hv hle hmem hbc =>
      subst hv
      injection hsrc
      subst_vars
      exact hstored hm hΓΓ' (hsat.child (fun _ => by simp [Value.sharedHiddenConstraints]))
        hmem hbc
  | virtualMutLoanExists hv hmρ hle hmem hbc =>
      subst hv
      injection hsrc
      subst_vars
      exact hstored hm hΓΓ' (hsat.child (fun _ => by simp [Value.sharedHiddenConstraints]))
        hmem hbc
  | virtualMutLoanSkip hv hinner =>
      subst hv
      injection hsrc
      subst_vars
      exact .fakeMutLoanSkip rfl
        (hsteps.sharedSubtype_of_le hD hm hΓΓ'
          (BC.Ctx.Le.refl Γ) (BC.Ctx.Le.refl Γ) hΓΓ' ⟨_, hsourceWf.1⟩
          (hsat.child (fun _ => by simp [Value.sharedHiddenConstraints])) hinner)
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv
  | deadMutBorrowExists hv | shrBorrow hv | deadShrBorrow hv | mutLoan hv | mutLoanExists hv
  | cyclicMutLoan hv | fakeMutLoan hv
  | fakeMutLoanExists hv | fakeMutLoanSkip hv | shrLoan hv
  | resBorrow hv | resBorrowExists hv | cyclicResBorrow hv | cyclicResBorrowExists hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv
  | cyclicResLoan hv | cyclicResLoanExists hv | activatedResLoan hv | activatedResLoanSkip hv
  | box hv | tuple hv | fnPtr hv | botBot hv | botEnter hv | shrLoanLeft hv | adt hv
  | adtView hv | cons hv | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ghost hv =>
      subst hv
      cases hsrc

theorem Value.EndTransform.virtualMutLoan_fakeMutLoan_general {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} {α₀ α : Lifetime}
    {β : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (hD : D.WellFormed)
    (hsourceWf :
      (Value.virtualMutLoan α₀ α source τ_f τs).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.fakeMutLoan β target).WellFormed D Δ Γ Α true)
    (hseq :
      subtypedValSequence D Δ (.ext Γ) Α Λ source (τ_f :: τs) target)
    (hto : target.toBC = latestFuture τ_f τs)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (hβ : BC.LftLe Γ β (some α)) :
    Value.EndTransform D Δ Γ Α Λ
      (.virtualMutLoan α₀ α source τ_f τs)
      (.fakeMutLoan β target) := by
  have hsteps := hseq.subtypeSteps
  have hwholeLinks :=
    hlinks.virtualMutLoan_fakeMutLoan α₀ α β τ_f τs
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := by
      simp only [Value.toBC]
      rw [hto]
      exact .mutLoan rfl rfl hβ (.refl rfl)
    hiddenGrows := .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
      (by simp only [Value.retained]) (by simp only [Value.retained]) (subtypedValSequence.hiddenGrows hseq)
    shcRev := hsteps.shcRev.transparent
      (fun _ _ => Value.sharedHiddenConstraints_virtualMutLoan _ _ _ _)
      (fun _ _ => Value.sharedHiddenConstraints_fakeMutLoan _)
    sharedView :=
      Value.virtualMutLoan_fakeMutLoan_sharedView
        hD hsourceWf htargetWf hseq hto
    placeEval := ?_
    mutLoanTargets := hwholeLinks.mutLoanTargets
    mutLoanOrigins := hwholeLinks.mutLoanOrigins
    mutBorrowTargets := ?_
    mutBorrowOrigins := hwholeLinks.mutBorrowOrigins
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh :=
      hwholeLinks.sharedLoanOriginsOrFresh
    sharedBorrowOrigins := hwholeLinks.sharedBorrowOrigins
    cyclicLinks := Value.CyclicLinksR.wrap (e := PathElem.loan)
      (by
        intro e' u hc
        cases e' with
        | var => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp_all [Value.childAt]
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc
        | field i | ifThenElse => simp [Value.childAt] at hc)
      (by
        intro e' u hc
        cases e' with
        | var => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp_all [Value.childAt]
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc
        | field i | ifThenElse => simp [Value.childAt] at hc)
      -- TODO(exadt-w3): `ContentRel v w → RetainedTransform v w`: Subtype-CyclicMutableBorrow
      -- / -CyclicReservedLoan now subtype the retained content; `placeEval` needs place
      -- evaluation along content subtyping steps and `hasType` (typing at the loan's future
      -- type) is not preserved (Re-review 10 link).
      rfl rfl trivial trivial (hsteps.cyclicLinks.toR (fun _ => sorry))
    sharedLoanUnique := ?_
    reservedRecords := hsteps.reservedRecords.wrap rfl rfl
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv hi => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | enterGhost hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.fakeMutLoan β target, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm hview =>
              Value.virtualMutLoan_fakeMutLoan_sharedView
                hD hsourceWf htargetWf hseq hto hm
                (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterVirtualMutLoan hv hallow hinner =>
        injection hv
        subst_vars
        obtain ⟨out', π', hinner', hstepsOut⟩ :=
          hsteps.placeEval_sameEnv hinner hcap _
        exact ⟨out', π',
          .enterFakeMutLoan rfl hinner',
          fun hwf => ⟨hstepsOut.wellFormed hD ⟨_, hwf⟩,
            fun hm hsat hview =>
              hstepsOut.sharedSubtype_true hD hm ⟨_, hwf.to_allowDead⟩ hsat hview⟩⟩
    | derefBox hv hP hinner => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | cyclicMutLoan hv hborrow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | fieldTuple hv hlookup hP hinner => cases hv
    | fieldAdt hv hlookup hP hinner => cases hv
  · constructor
    intro Q ℓ γ₀ γ σ_p_0 σ_p current hread
    obtain ⟨Q', δ, σ'_p, current', htarget,
        htrace, hle, hpromise, hcurrent⟩ :=
      hwholeLinks.mutBorrowTargets.read hread
    exact ⟨Q', δ, σ'_p, current', htarget,
      htrace, hle, hpromise⟩
  · constructor
    intro Q vis ℓ γ inner hread husable
    obtain ⟨Q', vis', δ, inner', htarget, hbranches,
        hle, hinnerSteps⟩ :=
      hwholeLinks.sharedLoanTargets.read hread husable
    have hinnerWf :=
      hsourceWf.read
        (hread.append
          (.shrLoan rfl rfl (.base rfl rfl)))
    exact ⟨Q', vis', δ, inner', htarget, hbranches, hle,
      ⟨fun hm hle' hsat hview => hinnerSteps.sharedSubtype_of_le hD hm hle' (BC.Ctx.Le.refl _)
          (BC.Ctx.Le.refl _) hle' hinnerWf hsat hview,
        fun _ hs => hinnerSteps.satBelow_rev hs⟩,
      fun hpe hcap => by
        obtain ⟨out', π', hpe', hstepsOut⟩ :=
          hinnerSteps.placeEval_sameEnv hpe hcap _
        exact ⟨out', π', hpe',
          fun hwf => ⟨hstepsOut.wellFormed hD ⟨_, hwf⟩,
            fun hm hsat hview =>
              hstepsOut.sharedSubtype_true hD hm ⟨_, hwf.to_allowDead⟩ hsat hview⟩⟩⟩
  · intro huniq
    have hsourceInnerUnique : source.SharedLoanUnique := by
      intro Q Q' vis₁ vis₂ ℓ γ γ' inner inner' hread hread'
      have hpath := huniq
        (.virtualMutLoan rfl rfl hread)
        (.virtualMutLoan rfl rfl hread')
      injection hpath
    have htargetInnerUnique : target.SharedLoanUnique :=
      hseq.sharedLoanUnique hsourceInnerUnique
    intro Q Q' vis₁ vis₂ ℓ γ γ' inner inner' hread hread'
    obtain ⟨R, rfl, hinner⟩ :=
      hread.fakeMutLoan_inner_vtf (by simp)
    obtain ⟨R', rfl, hinner'⟩ :=
      hread'.fakeMutLoan_inner_vtf (by simp)
    exact congrArg (fun S => .loan :: S)
      (htargetInnerUnique hinner hinner')
  · intro huniq ℓ ℓ' hedge
    exact hwholeLinks.borrowEdgeOrigin hD hsourceWf huniq hedge

end BorrowCheck.LLBCA

end
