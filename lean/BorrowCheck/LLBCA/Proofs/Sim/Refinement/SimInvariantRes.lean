module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OuterViewResidual
public import BorrowCheck.LLBCA.Proofs.Typing.ResKept

/-!
# Retargetings that keep the unreserved reserved loans

The physical refinement (`jcheckedrefine`, physical case) records that its subtyping keeps the
unreserved reserved loans (`Value.ResKept`). Here: `ResKept` across a write of a kept value, the
bindings of a one-binding update, and the `sim_inv` entry points of a retargeting from a `sim_inv`
source under `BindingsResKept` (`RetargetedBindings.pinOrigin_res`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- A write strictly below a value keeps its reserved-loan head. -/
theorem Write.resLoanFlag_cons {x nv x' : Value} {e : PathElem} {S : PathElems}
    (h : Write x (e :: S) nv x') : x'.resLoanFlag = x.resLoanFlag := by
  cases h <;> subst_vars <;> simp_all [Value.resLoanFlag]

/-- **`ResKept` across a write of a kept value.** -/
theorem Write.resKept_of_kept {root out old new : Value} {P : PathElems}
    (hw : Write root P new out) (hr : Read root P old) (hk : old.ResKept new) :
    root.ResKept out := by
  intro r hrm
  obtain ⟨Q, u, hu, hf⟩ := Value.exists_read_of_mem_resFalseLoans root hrm
  by_cases h1 : P <+: Q
  · obtain ⟨S, rfl⟩ := h1
    obtain ⟨m, hm, hmS⟩ := hu.split
    obtain rfl := Read.det hm hr
    obtain ⟨S', u', hu', hf'⟩ :=
      Value.exists_read_of_mem_resFalseLoans new (hk r (Read.mem_resFalseLoans hmS hf))
    exact Read.mem_resFalseLoans (hw.readback.append hu') hf'
  · by_cases h2 : Q <+: P
    · obtain ⟨T, hT⟩ := h2
      cases T with
      | nil => exact absurd ⟨[], by simp [← hT]⟩ h1
      | cons e T =>
          subst hT
          obtain ⟨v₁, v₁', hv₁, hw₁, hw₀⟩ := Write.split hw
          obtain rfl := Read.det hv₁ hu
          exact Read.mem_resFalseLoans hw₀.readback (by rw [Write.resLoanFlag_cons hw₁]; exact hf)
    · exact Read.mem_resFalseLoans ((Write.read_disjoint_value hw ⟨h1, h2⟩).mpr hu) hf

/-- A write strictly below an ADT value keeps its header. -/
theorem Write.adt_header_cons {x nv x' : Value} {e : PathElem} {S : PathElems}
    (h : Write x (e :: S) nv x') {T : String} {n : Nat} {c : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hx' : x' = .adt T n c αs τs υs ηs ζ φ) :
    ∃ υs₀, x = .adt T n c αs τs υs₀ ηs ζ φ := by
  cases h with
  | fieldAdt hv hf hp ho hw =>
      subst hv ho
      simp only [Value.adt.injEq] at hx'
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := hx'
      exact ⟨_, rfl⟩
  | base hp _ => cases hp
  | var _ _ ho _ | derefBox _ _ ho _ | derefMutBorrow _ _ ho _ | cyclicMutBorrow _ _ ho _
  | pinnedMutBorrow _ _ ho _ | virtualMutLoan _ _ ho _ | fakeMutLoan _ _ ho _ | bot _ _ ho _
  | deadMutBorrow _ _ ho _ | deadShrBorrow _ _ ho _
  | shrLoan _ _ ho _ | activatedResBorrow _ _ ho _ | resLoan _ _ ho _
  | activatedResLoan _ _ ho _ | cyclicResLoan _ _ ho _ | fieldTuple _ _ _ ho _
  | ifThenElse _ _ ho _ =>
      rw [ho] at hx'
      cases hx'

open InvisibleBorrowsAt MbOrigin in
/-- **`Value.FoldFieldsKept` across a write of a kept value** at a position below no folded value
    hiding a lifetime. -/
theorem Write.foldFieldsKept_of_kept {root out old new : Value} {P : PathElems}
    (hw : Write root P new out) (hr : Read root P old) (hk : old.FoldFieldsKept new)
    (hnh : ∀ a, ¬ root.InsideFoldedHidingAlong P a) :
    root.FoldFieldsKept out := by
  intro Q' T n αs τs υs ηs ζ φ hrQ hη
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil ηs hη
  by_cases h1 : P <+: Q'
  · obtain ⟨S, rfl⟩ := h1
    obtain ⟨m, hm, hmS⟩ := hrQ.split
    obtain rfl := Read.det hm hw.readback
    obtain ⟨Q, αs₀, τs₀, υs₀, ζ₀, φ₀, hrd, hυ, hH⟩ := hk S T n αs τs υs ηs ζ φ hmS hη
    refine ⟨P ++ Q, αs₀, τs₀, υs₀, ζ₀, φ₀, hr.append hrd, hυ, fun b hb => ?_⟩
    rcases hiding_append hr hb with hb | hb
    · exact absurd hb (hnh b)
    · exact hiding_of_read hw.readback (hH b hb)
  · by_cases h2 : Q' <+: P
    · obtain ⟨T', hT'⟩ := h2
      cases T' with
      | nil => exact absurd ⟨[], by simp [← hT']⟩ h1
      | cons e T' =>
          subst hT'
          obtain ⟨v₁, v₁', hv₁, hw₁, hw₀⟩ := Write.split hw
          obtain rfl := Read.det hrQ hw₀.readback
          obtain ⟨υs₀, rfl⟩ := Write.adt_header_cons hw₁ rfl
          exact absurd ⟨Q', e, T', T, n, αs, τs, υs₀, ηs, ζ, φ, rfl, hv₁, ha⟩ (hnh a)
    · have hdis : PathElems.Disjoint P Q' := ⟨h1, h2⟩
      refine ⟨Q', αs, τs, υs, ζ, φ, (Write.read_disjoint_value hw hdis).mp hrQ, .inl rfl,
        fun b hb => ?_⟩
      obtain ⟨Q₁, e, S, Tau, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hQ, hr₁, hb₁⟩ := hb
      by_cases h3 : Q₁ <+: P
      · obtain ⟨T', hT'⟩ := h3
        cases T' with
        | nil =>
            simp only [List.append_nil] at hT'
            subst hT' hQ
            exact absurd ⟨e :: S, rfl⟩ h1
        | cons e' T' =>
            subst hT'
            exact absurd ⟨Q₁, e', T', Tau, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, rfl, hr₁, hb₁⟩ (hnh b)
      · have h4 : ¬ P <+: Q₁ := fun ⟨R, hR⟩ => h1 ⟨R ++ e :: S, by rw [hQ, ← hR, List.append_assoc]⟩
        exact ⟨Q₁, e, S, Tau, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hQ,
          (Write.read_disjoint_value hw ⟨h4, h3⟩).mpr hr₁, hb₁⟩

/-- The bindings of a one-binding update by a kept value keep their unreserved loans. -/
theorem BindingsResKept.update {Ω : Env} {i : Nat} {b : Binder} {v v' : Value}
    (hget : Ω.bindings[i]? = some (b, v)) (hk : v.ResKept v') :
    BindingsResKept Ω.bindings (Ω.update i v').bindings := by
  rw [Env.bindings_update Ω i v' hget]
  refine List.forall₂_iff_get.mpr ⟨by simp, fun j h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_set]
  split_ifs with hij
  · subst hij
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hget
    rw [he]
    exact hk
  · exact fun _ h => h

/-- `RetargetedBindings.simInvariant_of_sim` for a retargeting that keeps the unreserved loans,
    given the residual kill-steps of the target (the conclusion of
    `RetargetedBindings.residualKillStepsOn`). -/
theorem RetargetedBindings.simInvariant_of_sim_resCore (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hval : Env.AllValidLifetimes Γ Ω')
    (hhidden' : Env.HiddenWf Γ Ω')
    (hout : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.outFrames.bindings →
      ∃ v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings ∧
        v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (horc : Env.OuterRevealedCovered D Δ Γ Ω')
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hres : BindingsResKept Ω.bindings Ω'.bindings)
    (hrk : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → ¬ Ω'.VisiblePath π' →
      Env.RetargetResidual D Δ Γ Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ →
      ((α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' ∨
          (Ω'.OutsideCurFrame π' ∧ α₀ ∉ Γ.frozen ∪ Ω'.hidden.toFinset)) →
        (α = none ∨ ¬ Ω'.InsideFoldedHidingChain π' α₀) →
        (α = none ∨ Ω'.InsideFoldedNotHiding π' α₀ →
            HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
          (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p)) ∧
      (∀ a, α = some a → Ω'.OutsideCurFrame π' → α₀ ∉ Ω'.hidden.toFinset →
        (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
        HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p)) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  obtain ⟨hfrozen, houter⟩ :=
    hinv.outerFacts hhid (fun p hp => by rw [hbindings.anchors_eq]; exact hp) hout
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  have hpl : Env.PinnedLinks D Δ Γ Ω := hinv.pinnedLinks
  have hfks : Env.FrozenKillStepsV1 D Δ Γ Ω := hinv.frozenKillSteps.1
  obtain ⟨hcore, hclosed', hacyc', hhidden''⟩ :=
    hbindings.coreFacts_of_shrink hD hwf.mono_allowDead hinv.core.anonDroppable
      hinv.closedCycles hinv.borrowDepAcyclic hval hhidden' hfrozen
  have hhp : Ω'.HiddenPinned Γ := Env.HiddenPinned.of_exposed hinv.hiddenPinned hhid
    (Env.prot_congr_perm (Ω := Ω) (Ω' := Ω') rfl fun p => by rw [hbindings.anchors_eq]).subset
    hcore.wellFormedAndLive hhidden'' houter
    fun _ _ _ _ _ _ hr hvis _ _ ha => hbindings.exposed_prot_res hinv hres hr hvis ha
  have hcl : ∀ p ∈ Ω.bindings, p.2.UnfoldedClean :=
    fun p hp => UnfoldedClean.of_wellFormed hD (hwf.bindingsWf p hp)
  have hv1 : Env.FrozenKillStepsV1 D Δ Γ Ω' :=
    hbindings.frozenKillSteps_of_residual hD hcl hinv.core.anonDroppable hfks hhid hcur
      (fun π' ℓ α₀ α τ_p_0 τ_p w' hr hnv hprem hex hk =>
        (hrk π' ℓ α₀ α τ_p_0 τ_p w' hr hnv hk).1 hprem hex)
  have hp2 : Env.HiddenPinned2 Γ Ω' := hbindings.hiddenPinned2_res hinv hres
  have hv2src : Env.FrozenKillStepsV2 D Δ Γ Ω := by
    have h := hinv.frozenKillSteps2.real
    simpa only [Env.consAnonList_nil] using h.1
  have hO := hbindings.outerView_of_residual hD hcl hinv.core.anonDroppable hv2src hcur
    (fun π' ℓ α₀ a τ_p_0 τ_p w' hr hnv ho hh hfr hk =>
      (hrk π' ℓ α₀ (some a) τ_p_0 τ_p w' hr hnv hk).2 a rfl ho hh hfr)
  have hwal' : Env.WellFormedAndLive D Δ Γ Ω' := by
    simpa only [Env.consAnonList_nil] using hcore.wellFormedAndLive
  have hR := hp2.revealLive (D := D) (Δ := Δ) hwal'.consHidesNothing
  have hheld : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω' := by
    refine ⟨Env.FrozenKillStepsV2.of_v1 hv1 hR hO, fun π_b _ _ _ _ _ _ _ _ _ hi => ?_⟩
    rcases hi with hi | ⟨-, ⟨_, hlt, -⟩⟩
    · exact absurd hi Env.not_insideFoldedNotHidingHeld_zero
    · exact absurd hlt (Nat.not_lt_zero _)
  refine Env.SimInvariant.PreFlip.toSimV (hvf := by
    simpa [Env.consAnonList] using
      hbindings.varFrozen (by simpa [Env.consAnonList] using hinv.varFrozen)) ?_
  exact ⟨hcore, hclosed', hacyc', hhidden'', hhp, hbindings.pinnedLinks hD hwf.mono_allowDead hpl,
    Env.frozenKillStepsHeld_zero.mpr hv1, horc,
    hbindings.anchorsContained hhid (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf.2.2.2)
      hinv.anchorsContained,
    Env.HiddenPinned2W.ofReal hp2,
    hinv.anchorsAcyclic.of_anchors_eq hbindings.anchors_eq, Env.FrozenKillSteps2W.ofReal hheld⟩

/-- `RetargetedBindings.simInvariant_of_sim` for a retargeting that keeps the unreserved loans
    (through the compatibility wrapper `RetargetedBindings.residualKillStepsAll`, G-1). -/
theorem RetargetedBindings.simInvariant_of_sim_res (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hval : Env.AllValidLifetimes Γ Ω')
    (hhidden' : Env.HiddenWf Γ Ω')
    (hout : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.outFrames.bindings →
      ∃ v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings ∧
        v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (horc : Env.OuterRevealedCovered D Δ Γ Ω')
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hres : BindingsResKept Ω.bindings Ω'.bindings) :
    Env.SimInvariant D Δ Γ [] Ω' :=
  hbindings.simInvariant_of_sim_resCore hD hinv hhid hval hhidden' hout hcur horc hres
    (hbindings.residualKillStepsAll hinv hres hcur)

/-- `RetargetedBindings.simInvariant_of_sim_res` for a retargeting re-deriving the bindings of
    `S` only (`reports/bc3-hcs-design-v17.md` R24.2, consumer (iii)): the residual kill-steps
    come from `RetargetedBindings.residualKillStepsOn`, with the shared G-7 discharge
    `RetargetedBindings.forgetContextKillSteps'`. -/
theorem RetargetedBindings.simInvariant_of_sim_resOn (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hval : Env.AllValidLifetimes Γ Ω')
    (hhidden' : Env.HiddenWf Γ Ω')
    (hout : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.outFrames.bindings →
      ∃ v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings ∧
        v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (horc : Env.OuterRevealedCovered D Δ Γ Ω')
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hres : BindingsResKept Ω.bindings Ω'.bindings)
    (S : Finset Nat) (hrest : ∀ i ∉ S, Ω'.bindings[i]? = Ω.bindings[i]?)
    (hder : ∀ i ∈ S, ∀ q q', Ω.bindings[i]? = some q → Ω'.bindings[i]? = some q' →
      q.2.FoldFieldsKept q'.2 ∧ q.2.ResKept q'.2)
    (houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω Ω' S) :
    Env.SimInvariant D Δ Γ [] Ω' :=
  hbindings.simInvariant_of_sim_resCore hD hinv hhid hval hhidden' hout hcur horc hres
    (hbindings.residualKillStepsOn S hinv hcur hrest hder houtcls
      (RetargetedBindings.forgetContextKillSteps' hD hbindings hinv))

/-- `RetargetedBindings.simInvariant_of_sim_hiddenEq` for a retargeting that keeps the unreserved
    loans. -/
theorem RetargetedBindings.simInvariant_of_sim_hiddenEq_res (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hhidden' : Env.HiddenWf Γ Ω')
    (hout : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.outFrames.bindings →
      ∃ v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings ∧
        v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (horc : Env.OuterRevealedCovered D Δ Γ Ω')
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hres : BindingsResKept Ω.bindings Ω'.bindings) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  obtain ⟨-, hval, -⟩ := RetargetedBindings.hiddenWf_selfref
    (show Env.HiddenWf Γ Ω from hinv.hiddenWf) hbindings
  exact hbindings.simInvariant_of_sim_res hD hinv (fun a ha => (hhid a).mp ha) hval hhidden' hout
    hcur horc hres

/-- `RetargetedBindings.simInvariant_of_sim_hiddenEq_res` on a set `S` of re-derived bindings
    (`RetargetedBindings.simInvariant_of_sim_resOn`). -/
theorem RetargetedBindings.simInvariant_of_sim_hiddenEq_resOn (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hhidden' : Env.HiddenWf Γ Ω')
    (hout : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.outFrames.bindings →
      ∃ v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings ∧
        v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (horc : Env.OuterRevealedCovered D Δ Γ Ω')
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hres : BindingsResKept Ω.bindings Ω'.bindings)
    (S : Finset Nat) (hrest : ∀ i ∉ S, Ω'.bindings[i]? = Ω.bindings[i]?)
    (hder : ∀ i ∈ S, ∀ q q', Ω.bindings[i]? = some q → Ω'.bindings[i]? = some q' →
      q.2.FoldFieldsKept q'.2 ∧ q.2.ResKept q'.2)
    (houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω Ω' S) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  obtain ⟨-, hval, -⟩ := RetargetedBindings.hiddenWf_selfref
    (show Env.HiddenWf Γ Ω from hinv.hiddenWf) hbindings
  exact hbindings.simInvariant_of_sim_resOn hD hinv (fun a ha => (hhid a).mp ha) hval hhidden'
    hout hcur horc hres S hrest hder houtcls

end BorrowCheck.LLBCA

end
