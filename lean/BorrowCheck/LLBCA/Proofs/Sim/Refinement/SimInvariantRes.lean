module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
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
  | fieldVariants _ _ _ ho _ | ifThenElse _ _ ho _ =>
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

/-- **The form of an `outer_prot_forms` subject kept from a source borrow** (`Env.KeptFrom`): the
    source borrow is a source subject of the same class, whose content has the same BC view. -/
theorem Env.OuterProtForms.form_of_keptFrom {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hop : Env.OuterProtForms D Δ Γ Ω) (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hA : Ω'.anchors = Ω.anchors) (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω'))
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (hex : ¬ Ω'.InsideFoldedHidingChain π' α₀) (ho : Ω'.OutsideCurFrame π')
    (hh : α₀ ∈ Ω'.hidden.toFinset) (hp : α₀ ∈ Env.prot Γ Ω')
    (hfz : α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω')
    (hk : Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, none, τ_p_0, τ_p, w'.toBC⟩) :
    HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p := by
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl fun p => by rw [hA]
  have hF : Env.frz Γ Ω' = Env.frz Γ Ω := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => by rw [← hA]; exact hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => by rw [hA]; exact hp)
  obtain ⟨b, v, v', hsrc, htgt, P, w, hrP, hnP, hwP, hH, -⟩ := hk
  change w.toBC = w'.toBC at hwP
  have hread : EnvRead Ω ⟨π'.pos, P⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) :=
    .base (by simp [Env.lookup, hsrc]) hrP
  have hnvis : ¬ Ω.VisiblePath ⟨π'.pos, P⟩ := by
    rintro ⟨x, u, hu, hvu⟩
    change Ω.bindings[π'.pos]? = _ at hu
    rw [hsrc] at hu
    cases hu
    rcases hnP with hn | hn
    · cases hn
    · exact hn hvu
  have ho₀ : Ω.OutsideCurFrame ⟨π'.pos, P⟩ := by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [← hcur]
    exact ho
  have hT : ∀ β, Ω.InsideFoldedHiding ⟨π'.pos, P⟩ β → Ω'.InsideFoldedHiding π' β := by
    intro β hi
    obtain ⟨b₀, u, hu, hiu⟩ := Env.insideFoldedHiding_iff_along.mp hi
    change Ω.bindings[π'.pos]? = _ at hu
    rw [hsrc] at hu
    cases hu
    exact Env.insideFoldedHiding_iff_along.mpr ⟨b, v', htgt, hH β hiu⟩
  have hex₀ : ¬ Ω.InsideFoldedHidingChain ⟨π'.pos, P⟩ α₀ := by
    refine fun hi => hex ?_
    rcases Env.InsideFoldedHidingChain.iff_exists.mp hi with hi | ⟨η, hη, hi⟩
    · exact Env.InsideFoldedHidingChain.iff_exists.mpr (.inl (hT α₀ hi))
    · have hi' := hT η hi
      have hηh : η ∈ Ω'.hidden := by
        obtain ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, -, -, hrf, hm⟩ := hi'
        exact EnvRead.hidden_subset hrf η (by simp [Value.hidden, hm])
      exact Env.InsideFoldedHidingChain.iff_exists.mpr (.inr ⟨η,
        Env.chain_of_hidden (fun p hp => by rw [hA]; exact hp)
          (fun y z h _ => Env.mem_hidden_of_mem_anchors (by rw [hA]; exact h)) hη hηh, hi'⟩)
  have hform := hop ⟨π'.pos, P⟩ ℓ α₀ τ_p_0 τ_p w hread hex₀ ho₀ hnvis
    (List.mem_toFinset.mpr (hhid _ (List.mem_toFinset.mp hh))) (hP ▸ hp) (hF ▸ hfz)
  refine HasType.mono hle ?_
  unfold HasType at hform ⊢
  rwa [hwP] at hform

/-- **`outer_prot_forms` across a retargeting re-deriving the bindings of `S`, given the forms of
    its residual borrows in `S`** (`reports/bc3-w2-r21.md`): a subject of the target kept from a
    source borrow (`Env.KeptFrom`, in particular any subject of a binding outside `S`) has the
    source's form (`Env.OuterProtForms.form_of_keptFrom`); a forget-covered one has its live form
    (`Env.ForgetCovered.killSteps`, `Env.AnonForgetCovered.killSteps`); the residual ones in `S`
    (`Env.RetargetResidual`, the evidence case only, since the subject is dead) are `hresO`. -/
theorem RetargetedBindings.outerProtForms_of_residualOn {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (hD : D.WellFormed)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hcl : ∀ p ∈ Ω.bindings, p.2.UnfoldedClean)
    (hdrop : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω)
    (hop : Env.OuterProtForms D Δ Γ Ω) (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (S : Finset Nat) (hrest : ∀ j ∉ S, Ω'.bindings[j]? = Ω.bindings[j]?)
    (hresO : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      π'.pos ∈ S → EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') →
      ¬ Ω'.InsideFoldedHidingChain π' α₀ → Ω'.OutsideCurFrame π' → ¬ Ω'.VisiblePath π' →
      α₀ ∈ Ω'.hidden.toFinset → α₀ ∈ Env.prot Γ Ω' → α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω' →
      Env.RetargetResidual D Δ Γ Ω Ω' π' ⟨ℓ, α₀, none, τ_p_0, τ_p, w'.toBC⟩ →
      HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p)
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.OuterProtForms D Δ Γ Ω' := by
  have hA : Ω'.anchors = Ω.anchors := hbindings.anchors_eq
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω') := by
    rw [hbindings.hctx_eq hu]
    exact BC.Ctx.Le.refl _
  intro π' ℓ α₀ τ_p_0 τ_p w' hr hex ho hvis hh hp hfz
  by_cases hS : π'.pos ∈ S
  · rcases hbindings.keptFrom_or_residual hD hcl hdrop hr hvis with hk | hk | hk | hk
    · exact hop.form_of_keptFrom hhid hA hle hcur hex ho hh hp hfz hk
    · exact (hk.killSteps hD hle hr).1 (.inl rfl)
    · exact (hk.killSteps hD hle hr).1 (.inl rfl)
    · exact hresO π' ℓ α₀ τ_p_0 τ_p w' hS hr hex ho hvis hh hp hfz hk
  · obtain ⟨b, v', hb', hrd⟩ := EnvRead.iff_bindings.mp hr
    have hb₀ : Ω.bindings[π'.pos]? = some (b, v') := (hrest _ hS).symm.trans hb'
    refine hop.form_of_keptFrom hhid hA hle hcur hex ho hh hp hfz
      ⟨b, v', v', hb₀, hb', π'.projs, w', hrd, ?_, rfl, fun _ h => h, fun _ => .inl rfl⟩
    cases b with
    | anon => exact .inl rfl
    | named x => exact .inr fun hv => hvis ⟨x, v', hb', hv⟩

/-- The part of `RetargetedBindings.simInvariant_of_sim_resCoreO` before the kit's
    `outer_prot_forms`: the invariant before the flip, `var_frozen` and `Env.SimKitB`. -/
theorem RetargetedBindings.simInvariant_of_sim_resPre (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hval : Env.AllValidLifetimes Γ Ω')
    (hhidden' : Env.HiddenWf Γ Ω')
    (hout : Env.RetargetOut_m166A Ω Ω')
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
        (¬ Ω'.InsideFoldedHidingChain π' α₀) →
        (α = none ∨ Ω'.InsideFoldedNotHiding π' α₀ →
            HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
          (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p)) ∧
      (∀ a, α = some a → Ω'.OutsideCurFrame π' → α₀ ∉ Ω'.hidden.toFinset →
        a ∉ Ω'.hidden.toFinset → (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
        HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p))
    (hup' : Env.UpWf Γ Ω')
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.SimInvariant.PreFlip D Δ Γ [] Ω' ∧
      Env.VarPayloadsFrozen Γ (Env.consAnonList [] Ω') ∧
      Env.SimKitB D Δ Γ (Env.consAnonList [] Ω') := by
  obtain ⟨hfrozen, houter⟩ :=
    hinv.outerFacts hhid (fun p hp => by rw [hbindings.anchors_eq]; exact hp) hout.lfts
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  have hpl : Env.PinnedLinks D Δ Γ Ω := hinv.pinnedLinks
  have hfks : Env.FrozenKillStepsV1 D Δ Γ Ω := hinv.frozenKillSteps.1
  obtain ⟨hcore, hclosed', hacyc', hhidden''⟩ :=
    hbindings.coreFacts_of_shrink hD hwf.mono_allowDead hinv.core.anonDroppable
      hinv.closedCycles hinv.borrowDepAcyclic hval hhidden' hfrozen
      (hbindings.outerAnchOut_m166A hout hfrozen hinv.core.outerAnch hu) hu
  have hhp : Ω'.HiddenPinned Γ := Env.HiddenPinned.of_exposed hinv.hiddenPinned hhid
    (Env.prot_congr_perm (Ω := Ω) (Ω' := Ω') rfl fun p => by rw [hbindings.anchors_eq]).subset
    hcore.wellFormedAndLive hhidden'' hup' houter
    fun _ _ _ _ _ _ hr hvis _ _ ha => hbindings.exposed_prot_res hinv hres hr hvis ha
  have hcl : ∀ p ∈ Ω.bindings, p.2.UnfoldedClean :=
    fun p hp => UnfoldedClean.of_wellFormed hD (hwf.bindingsWf p hp)
  have hv1 : Env.FrozenKillStepsV1 D Δ Γ Ω' :=
    hbindings.frozenKillSteps_of_residual hD hcl hinv.core.anonDroppable hfks hhid hcur
      (fun π' ℓ α₀ α τ_p_0 τ_p w' hr hnv hprem hex hk =>
        (hrk π' ℓ α₀ α τ_p_0 τ_p w' hr hnv hk).1 hprem hex) hu
  have hp2 : Env.HiddenPinned2 Γ Ω' := hbindings.hiddenPinned2_res hinv hres
  have hv2src : Env.FrozenKillStepsV2 D Δ Γ Ω := by
    have h := hinv.frozenKillSteps2.real
    simpa only [Env.consAnonList_nil] using h.1
  have hO := hbindings.outerView_of_residual hD hcl hinv.core.anonDroppable hv2src hcur
    (fun π' ℓ α₀ a τ_p_0 τ_p w' hr hnv ho hh hαh hfr hk =>
      (hrk π' ℓ α₀ (some a) τ_p_0 τ_p w' hr hnv hk).2 a rfl ho hh hαh hfr) hu
  have hwal' : Env.WellFormedAndLive D Δ Γ Ω' := by
    simpa only [Env.consAnonList_nil] using hcore.wellFormedAndLive
  have hR := hp2.revealLive (D := D) (Δ := Δ) hwal'.consHidesNothing
  have hheld : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω' := by
    refine ⟨Env.FrozenKillStepsV2.of_v1 hv1 hR hO, fun π_b _ _ _ _ _ _ _ _ _ hi => ?_⟩
    rcases hi with hi | ⟨-, ⟨_, hlt, -⟩⟩
    · exact absurd hi Env.not_insideFoldedNotHidingHeld_zero
    · exact absurd hlt (Nat.not_lt_zero _)
  refine ⟨?_, by
    simpa [Env.consAnonList] using
      hbindings.varFrozen (by simpa [Env.consAnonList] using hinv.varFrozen), by
      simpa only [Env.consAnonList_nil] using
        (show Env.SimKitB D Δ Γ Ω by simpa only [Env.consAnonList_nil] using hinv.kitB).of_retarget
          (hbindings.hctx_eq hu) hbindings.forall₂⟩
  exact ⟨hcore, hclosed', hacyc', hhidden'', hhp, hbindings.pinnedLinks hD hwf.mono_allowDead hpl hu,
    Env.frozenKillStepsHeld_zero.mpr hv1, horc,
    hbindings.anchorsContained hhid (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf.2.2.2)
      hinv.anchorsContained (by simp only [hu]; exact Finset.Subset.refl _),
    Env.HiddenPinned2W.ofReal hp2,
    hinv.anchorsAcyclic.of_anchors_eq hbindings.anchors_eq, Env.FrozenKillSteps2W.ofReal hheld,
    by simpa only [Env.consAnonList_nil] using hup'⟩

/-- `RetargetedBindings.simInvariant_of_sim_resCoreO` without the P3D and outer kill-step fields
    (F6″ D6): no bridge. -/
theorem RetargetedBindings.simInvariant_of_sim_resCoreONoP3 (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hval : Env.AllValidLifetimes Γ Ω')
    (hhidden' : Env.HiddenWf Γ Ω')
    (hout : Env.RetargetOut_m166A Ω Ω')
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
        (¬ Ω'.InsideFoldedHidingChain π' α₀) →
        (α = none ∨ Ω'.InsideFoldedNotHiding π' α₀ →
            HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
          (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p)) ∧
      (∀ a, α = some a → Ω'.OutsideCurFrame π' → α₀ ∉ Ω'.hidden.toFinset →
        a ∉ Ω'.hidden.toFinset → (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
        HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p))
    (hdo : Env.OuterProtForms D Δ Γ Ω')
    (hpin2V : Env.CurHiddenPinned2V Γ Ω')
    (hup' : Env.UpWf Γ Ω')
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.SimInvariantNoP3 D Δ Γ [] Ω' :=
  have h := RetargetedBindings.simInvariant_of_sim_resPre hD hinv hhid hval hhidden' hout hcur horc
    hbindings hres hrk hup' hu
  h.1.toNoP3O h.2.1 h.2.2 (by simpa only [Env.consAnonList_nil] using hdo)
    (hpin2V := by simpa only [Env.consAnonList_nil] using hpin2V)

/-- `RetargetedBindings.simInvariant_of_sim` for a retargeting that keeps the unreserved loans,
    given the residual kill-steps of the target (the conclusion of
    `RetargetedBindings.residualKillStepsOn`) and its `outer_prot_forms`
    (`hdo`; e.g. from `RetargetedBindings.outerProtForms_of_residualOn`). -/
theorem RetargetedBindings.simInvariant_of_sim_resCoreO (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hval : Env.AllValidLifetimes Γ Ω')
    (hhidden' : Env.HiddenWf Γ Ω')
    (hout : Env.RetargetOut_m166A Ω Ω')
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
        (¬ Ω'.InsideFoldedHidingChain π' α₀) →
        (α = none ∨ Ω'.InsideFoldedNotHiding π' α₀ →
            HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
          (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p)) ∧
      (∀ a, α = some a → Ω'.OutsideCurFrame π' → α₀ ∉ Ω'.hidden.toFinset →
        a ∉ Ω'.hidden.toFinset → (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
        HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p))
    (hdo : Env.OuterProtForms D Δ Γ Ω')
    (hp3f : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.LoansLandedOuter D Γ (Env.consAnonList [] Ω'))
    (hksf : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.SimKitKS D Δ Γ [] Ω')
    (hplf : Env.CoreSimInvariant D Δ Γ [] Ω' →
        Env.PromiseLandedOuter D Γ (Env.consAnonList [] Ω'))
    (hfvf : Env.CoreSimInvariant D Δ Γ [] Ω' →
        Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [] Ω'))
    /- round m248B: `outer_unexposed` of the target (no default since round m268B: the
       temporary row `outerUnexposed_m238I` is deleted) -/
    (houf : Env.CoreSimInvariant D Δ Γ [] Ω' →
        Env.MembersUnexposed_m210C D Γ (Env.consAnonList [] Ω'))
    /- round m354A: `outer_nf_syn` of the target (no default) -/
    (hnff : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.OuterNFSyn_m349I Γ (Env.consAnonList [] Ω'))
    /- round m367B: `outer_mb_syn` of the target (no default) -/
    (hmbf : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.OuterMbSyn_m353I Γ (Env.consAnonList [] Ω'))
    /- round m418B: `rb_hidden_eq` at the source (the target's by the retargeting) -/
    (hrb₀ : Env.RbHiddenEq Ω)
    (hpin2V : Env.CurHiddenPinned2V Γ Ω')
    (hup' : Env.UpWf Γ Ω')
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.SimInvariant D Δ Γ [] Ω' :=
  have h := RetargetedBindings.simInvariant_of_sim_resPre hD hinv hhid hval hhidden' hout hcur horc hbindings hres hrk hup' hu
  h.1.toSimOO_m98I h.2.1 h.2.2 (hdo := by simpa only [Env.consAnonList_nil] using hdo)
    (hlo := hp3f h.1.core) (hplo := hplf h.1.core) (hks := hksf h.1.core) (hfva := hfvf h.1.core)
    (hou := houf h.1.core) (hnf := hnff h.1.core) (hmb := hmbf h.1.core)
    (hrb := by rw [Env.consAnonList_nil]; exact hbindings.rbHiddenEq_m418B hrb₀)
    (hpin2V := by rw [Env.consAnonList_nil]; exact hpin2V)

/-- `RetargetedBindings.simInvariant_of_sim_resCoreO` for a retargeting re-deriving the bindings
    of `S` only (`reports/bc3-hcs-design-v17.md` R24.2, consumer (iii)), given `outer_prot_forms`
    of the target
    (`hdo`). -/
theorem RetargetedBindings.simInvariant_of_sim_resOnO (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hval : Env.AllValidLifetimes Γ Ω')
    (hhidden' : Env.HiddenWf Γ Ω')
    (hout : Env.RetargetOut_m166A Ω Ω')
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (horc : Env.OuterRevealedCovered D Δ Γ Ω')
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hres : BindingsResKept Ω.bindings Ω'.bindings)
    (hvk : BindingsViewKept (Env.hctx Γ Ω) Ω.bindings Ω'.bindings)
    (hview : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.bindings → ∀ a ∈ v'.toBC.lifetimes, a ∉ Ω.hidden)
    (S : Finset Nat) (hrest : ∀ i ∉ S, Ω'.bindings[i]? = Ω.bindings[i]?)
    (hder : ∀ i ∈ S, ∀ q q', Ω.bindings[i]? = some q → Ω'.bindings[i]? = some q' →
      q.2.FoldFieldsKept q'.2 ∧ q.2.ResKept q'.2)
    (houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω Ω' S)
    (hdo : Env.OuterProtForms D Δ Γ Ω')
    (hp3f : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.LoansLandedOuter D Γ (Env.consAnonList [] Ω'))
    (hksf : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.SimKitKS D Δ Γ [] Ω')
    (hplf : Env.CoreSimInvariant D Δ Γ [] Ω' →
        Env.PromiseLandedOuter D Γ (Env.consAnonList [] Ω'))
    /- round m248B: `outer_unexposed` of the target (no default since round m268B: the
       temporary row `outerUnexposed_m238I` is deleted) -/
    (houf : Env.CoreSimInvariant D Δ Γ [] Ω' →
        Env.MembersUnexposed_m210C D Γ (Env.consAnonList [] Ω'))
    (hnff : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.OuterNFSyn_m349I Γ (Env.consAnonList [] Ω'))
    (hmbf : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.OuterMbSyn_m353I Γ (Env.consAnonList [] Ω'))
    (hup' : Env.UpWf Γ Ω')
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.SimInvariant D Δ Γ [] Ω' :=
  hbindings.simInvariant_of_sim_resCoreO hD hinv hhid hval hhidden' hout hcur horc hres
    (hbindings.residualKillStepsOn S hinv hcur hrest hder houtcls
      (RetargetedBindings.forgetContextKillSteps' hD hbindings hinv hu) hu) hdo hp3f hksf hplf
    /- F‴ₕ: no row `Env.SimKitOpen.fksVA` (round m223A, m221I's wiring) -/
    (hfvf := fun _ => by
      simpa only [Env.consAnonList_nil] using
        hbindings.fksViewHidUnprot_of_sim_m221I hinv hres hvk hview hu)
    (houf := houf) (hnff := hnff) (hmbf := hmbf) (hrb₀ := hinv.rbNil_m418B)
    (hpin2V := hbindings.curHiddenPinned2V_res hinv.toNoP3 hcur hres hvk hview) hup' hu

/-- `RetargetedBindings.simInvariant_of_sim_resOnO` for a retargeting keeping the hidden
    lifetimes, on a set `S` of re-derived bindings, given `outer_prot_forms` of the target. -/
theorem RetargetedBindings.simInvariant_of_sim_hiddenEq_resOnO (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hhidden' : Env.HiddenWf Γ Ω')
    (hout : Env.RetargetOut_m166A Ω Ω')
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (horc : Env.OuterRevealedCovered D Δ Γ Ω')
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hres : BindingsResKept Ω.bindings Ω'.bindings)
    (hvk : BindingsViewKept (Env.hctx Γ Ω) Ω.bindings Ω'.bindings)
    (S : Finset Nat) (hrest : ∀ i ∉ S, Ω'.bindings[i]? = Ω.bindings[i]?)
    (hder : ∀ i ∈ S, ∀ q q', Ω.bindings[i]? = some q → Ω'.bindings[i]? = some q' →
      q.2.FoldFieldsKept q'.2 ∧ q.2.ResKept q'.2)
    (houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω Ω' S)
    (hdo : Env.OuterProtForms D Δ Γ Ω')
    (hp3f : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.LoansLandedOuter D Γ (Env.consAnonList [] Ω'))
    (hksf : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.SimKitKS D Δ Γ [] Ω')
    (hplf : Env.CoreSimInvariant D Δ Γ [] Ω' →
        Env.PromiseLandedOuter D Γ (Env.consAnonList [] Ω'))
    /- round m248B: `outer_unexposed` of the target (no default since round m268B: the
       temporary row `outerUnexposed_m238I` is deleted) -/
    (houf : Env.CoreSimInvariant D Δ Γ [] Ω' →
        Env.MembersUnexposed_m210C D Γ (Env.consAnonList [] Ω'))
    (hnff : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.OuterNFSyn_m349I Γ (Env.consAnonList [] Ω'))
    (hmbf : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.OuterMbSyn_m353I Γ (Env.consAnonList [] Ω'))
    (hup' : Env.UpWf Γ Ω')
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  obtain ⟨-, hval, -⟩ := RetargetedBindings.hiddenWf_selfref
    (show Env.HiddenWf Γ Ω from hinv.hiddenWf) hbindings
  have hview : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.bindings →
      ∀ a ∈ v'.toBC.lifetimes, a ∉ Ω.hidden := by
    intro x v' hb a ha hah
    have hin : a ∈ Ω'.hidden.toFinset ∩ v'.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ((hhid a).mpr hah), ha⟩
    rw [hhidden'.2.2.1 x v' hb] at hin
    exact Finset.notMem_empty a hin
  exact hbindings.simInvariant_of_sim_resOnO hD hinv (fun a ha => (hhid a).mp ha) hval hhidden'
    hout hcur horc hres hvk hview S hrest hder houtcls hdo hp3f hksf hplf (houf := houf)
    (hnff := hnff) (hmbf := hmbf) hup' hu

end BorrowCheck.LLBCA

end
