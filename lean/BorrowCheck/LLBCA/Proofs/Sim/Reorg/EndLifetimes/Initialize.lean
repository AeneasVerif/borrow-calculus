module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Core.Monotonicity
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar

@[expose] public section

open scoped Classical

namespace BorrowCheck.LLBCA

private theorem bindingsToBC_mem_named
    {bindings : List (Binder × Value)}
    {x : String} {v : Value}
    (hmem : (.named x, v) ∈ bindings) :
    (x, v.toBC) ∈ bindingsToBC bindings := by
  induction bindings with
  | nil =>
      simp at hmem
  | cons p bindings ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · simp [bindingsToBC]
      · obtain ⟨b, w⟩ := p
        cases b with
        | anon =>
            simpa [bindingsToBC] using ih hmem
        | named y =>
            change (x, v.toBC) ∈
              (y, w.toBC) :: bindingsToBC bindings
            simp only [List.mem_cons]
            exact Or.inr (ih hmem)

/-- BC's endability of `Ω.toBC` carries back to LLBCα.

    BC sees the current frame only, and so does `endable(D, Δ, Γ, Α, Ω)`
    (`doc/Proofs/llbca.typ`, § Reorganizations), so the two match binding for
    binding. -/
private theorem Env.SimInvariant.endable_of_toBC {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hgroup : BC.EndableLifetimeCtx Γ Alpha) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hall : BC.Endable D Δ.toBC (Γ.killSet Alpha) Ω.toBC) :
    Endable D Δ (Γ.killSet Alpha) Ω := by
  intro x v hp
  have hvalueEnd : v.toBC.Endable D Δ.toBC (Γ.killSet Alpha) :=
    hall (x, v.toBC) (bindingsToBC_mem_named hp)
  have hvalueWf := hwf.bindingsWf (.named x, v)
    (Env.mem_bindings_of_mem_curFrame hp)
  exact Value.Endable.of_toBC
    rfl
    Set.Subset.rfl
    (fun hγ => (Γ.killSet Alpha).hiddenLive (LftCtx.hidden_subset_killSet hhid hγ))
    hvalueWf hgroup hvalueEnd hwf.declsWf

private theorem Env.WellFormed.mono {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {allowDead : Bool} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (hFrozenSubset : Γ.frozen ⊆ Γ'.frozen)
    (hHiddenSubset : Γ.hidden ⊆ Γ'.hidden) (hHiddenEq : Γ'.hidden = Γ.hidden)
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hTyFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ')
    (hTyForget : ∀ {name : String},
      TyVarForget Δ name →
      ∃ τ, Δ.types name = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty
          Γ'.frozenOnly ∅ false τ)
    (h : Env.WellFormed D Δ Γ Ω allowDead) :
    Env.WellFormed D Δ Γ' Ω allowDead := by
  refine
    { declsWf := h.declsWf
      tyVarsWf := h.tyVarsWf.withLifetimes hTyFrozen hTyForget
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := ?_
      rbToRl := ?_
      crlToCrb := ?_
      crbToCrl := ?_
      loanUnique := h.loanUnique
      borrowUnique := h.borrowUnique
      symbolicAgreement := h.symbolicAgreement
      symbolicConditionalAgreement := h.symbolicConditionalAgreement
      conditionalAgreement := h.conditionalAgreement
      cmbContent := fun hread => by
        obtain ⟨π_l, vis, α, τ_f, τs, hloan, hty⟩ := h.cmbContent hread
        exact ⟨π_l, vis, α, τ_f, τs, hloan, hty.mono hΓΓ' hΓ'Γ⟩
      crlContent := fun hr => by
        obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht⟩ := h.crlContent hr
        exact ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht.mono hΓΓ' hΓ'Γ⟩
      sbToSl := ?_ }
  · intro p hp
    exact (h.bindingsWf p hp).mono h.declsWf hΓΓ' hΓ'Γ hFrozenSubset
      hHiddenSubset hDeadBack
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel⟩ := h.mlToMb hread
    obtain ⟨_, hwb⟩ := h.readValue hborrow
    exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel.mono h.declsWf hΓΓ' hwb.2.2.2.2⟩
  · intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hread
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := h.mbToMl hread
    obtain ⟨_, hwb⟩ := h.readValue hread
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel.mono h.declsWf hΓΓ' hwb.2.2.2.2⟩
  · intro π_l vis ℓ Α_c α τ_f τs hread
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, hty⟩ :=
      h.cmlToCmb hread
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, hty⟩
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨π_l, vis, α, τ_f, τs, hloan, hty⟩ :=
      h.cmbToCml hread
    exact ⟨π_l, vis, α, τ_f, τs, hloan, hty⟩
  · intro π res vis ℓ α₀ β₀ β α p f ts c hr
    obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb, hp, hf⟩ := h.rlToRb hr
    exact ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb, BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hp, BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hf⟩
  · intro π res_b ℓ α₀ α β₀ β p f₀ f ts hr
    obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp, hf⟩ := h.rbToRl hr
    exact ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hp, BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hf⟩
  · intro π vis ℓ Α_c β₀ β f ts c hr
    obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht, hf⟩ := h.crlToCrb hr
    exact ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht.imp fun _ hp => ⟨hp.1.mono hΓΓ' hΓ'Γ, hp.2⟩, BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hf⟩
  · intro π ℓ Α_c β₀ β f₀ f p ts hr
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, ht, hf⟩ := h.crbToCrl hr
    exact ⟨π_l, vis, β_l, f_l, ts_l, c, hl, ht.imp fun _ hp => ⟨hp.1.mono hΓΓ' hΓ'Γ, hp.2⟩, BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hf⟩
  · intro π_b ℓ α₀ τ₀ α τ hread
    obtain ⟨π_l, vis, β, v_l, hloan, hle, U, hαU, hU, hsub⟩ := h.sbToSl hread
    exact ⟨π_l, vis, β, v_l, hloan, hΓΓ'.lftLe hle, U, fun u hu => hΓΓ'.lftLe (hαU u hu), hU,
      SharedSubtypeVTB.UpToSat.ext hsub hΓΓ' (fun _ _ h => Or.inl (hΓ'Γ.lftLe h)) hHiddenEq⟩
/-- The reserved-borrow conjunct of `hidden_wf` holds in an ending context: orderings and
    deadness survive a kill (`BC.LftLe.killSet_mono`), the hidden lifetimes shrink, and a
    killed visible upper bound of `β?` kills `β?`. -/
theorem HiddenRBOk.killSet {Γ : LftCtx} {Alpha : Finset Lifetime} {α₀ α : Lifetime}
    {β : Option Lifetime} (h : HiddenRBOk Γ α₀ α β) : HiddenRBOk (Γ.killSet Alpha) α₀ α β := by
  obtain ⟨⟨hαle, hαhid⟩, hβhid, hβ⟩ := h
  have hhid : ∀ {x}, x ∈ (Γ.killSet Alpha).hidden → x ∈ Γ.hidden :=
    fun hx => (Finset.mem_inter.mp hx).1
  refine ⟨⟨BC.LftLe.killSet_mono Alpha hαle, fun hm => hαhid (hhid hm)⟩,
    fun b hb hm => hβhid b hb (hhid hm), ?_⟩
  rcases hβ with hd | hl | ⟨γ, hγ, hne, h₁, h₂⟩
  · exact Or.inl (BC.LftDead.killSet_mono Alpha hd)
  · exact Or.inr (Or.inl (BC.LftLe.killSet_mono Alpha hl))
  · by_cases hγk : BC.LftDead (Γ.killSet Alpha).toLftCtx (some γ)
    · exact Or.inl (hγk.leDead (BC.LftLe.killSet_mono Alpha h₂))
    · refine Or.inr (Or.inr ⟨γ, ?_, hne, BC.LftLe.killSet_mono Alpha h₁,
        BC.LftLe.killSet_mono Alpha h₂⟩)
      have hlive : γ ∈ (Γ.killSet Alpha).live := by
        by_contra hn
        exact hγk (.mem hn)
      exact Finset.mem_sdiff.mpr ⟨hlive, fun hm => (Finset.mem_sdiff.mp hγ).2 (hhid hm)⟩

theorem Env.HiddenRBs.killSet {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (h : Env.HiddenRBs Γ Ω) : Env.HiddenRBs (Γ.killSet Alpha) Ω :=
  fun π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr =>
    (h π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr).killSet

/-- The second item of the reserved-borrow conjunct holds in an ending context. -/
theorem HiddenRBOkβ.killSet {Γ : LftCtx} {Alpha : Finset Lifetime} {α₀ : Lifetime}
    {β : Option Lifetime} (h : HiddenRBOkβ Γ α₀ β) : HiddenRBOkβ (Γ.killSet Alpha) α₀ β :=
  (HiddenRBOk.killSet (α := α₀) ⟨⟨.refl rfl, fun _ => rfl⟩, h⟩).β

/-- The future-view conjunct of `hidden_wf` holds in an ending context. -/
theorem Env.HiddenFutureViews.killSet {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (h : Env.HiddenFutureViews Γ Ω) : Env.HiddenFutureViews (Γ.killSet Alpha) Ω := by
  intro v_c τ_v hv Pi_v Pi_t he res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f τ_r hr ht
  obtain ⟨hrb, hmb⟩ := h v_c τ_v hv Pi_v Pi_t he res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f τ_r hr ht
  exact ⟨fun α' τ'_p β' τ'_f he₁ => (hrb α' τ'_p β' τ'_f he₁).killSet,
    fun β' τ'_p τ'_c he₁ => (hmb β' τ'_p τ'_c he₁).killSet⟩

/-- Entry into the lifetime-ending phase, given the relaxed endability of the
    named bindings directly (`Env.EndableOrNoHard`). -/
theorem Env.SimInvariant.toReorgInvariantOf {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.EndableLifetimeCtx Γ Alpha) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hfrozenSubset :
      Γ.frozen ⊆ (Γ.killSet Alpha).frozen := by
    show Γ.frozen ⊆ (Γ.toLftCtx.killSet Alpha).frozen
    rw [hgroup.killSet_frozen]
  have hkillBack : BC.Ctx.Le (Γ.killSet Alpha) Γ := by
    -- TODO(exadt-w3): the reverse weakening `Ctx.Le (Γ.killSet Alpha) Γ`, false as soon as
    -- `Alpha` has a live lifetime (`Env.WellFormed.mono` / `Env.AnonDroppable.mono`: the pinned
    -- views, hidden-payload typings and Forgettable-MutableBorrow premises bind lifetimes and
    -- transport only between mutually weakening contexts, `BC.ExtSubtype.mono_withExists`).
    -- Needs a transport of well-formedness and droppability specific to killing `Alpha`.
    sorry
  have hallFrozen : ∀ {τ : BC.Value},
      τ.AllFrozen Γ → τ.AllFrozen (Γ.killSet Alpha) := by
    intro τ hτ
    have hopt : ∀ {β : Option BC.LftVar},
        BC.LftFrozenOptOrBound Γ β →
        BC.LftFrozenOptOrBound (Γ.killSet Alpha) β := by
      intro β hβ
      rcases β with _ | ⟨β⟩ | b
      · exact hβ
      · exact hfrozenSubset hβ
      · exact hβ
    induction τ using BC.Value.induct with
    | lit => simp only [BC.Value.AllFrozen]
    | var => simp only [BC.Value.AllFrozen]
    | tuple τs ihs =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        intro τ hmem
        exact ihs τ hmem (hτ τ hmem)
    | mutBorrow β τ_p τ_c ihp ihc =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨hopt hτ.1, ihp hτ.2.1, ihc hτ.2.2⟩
    | shrBorrow β τ ih
    | mutLoan β τ ih
    | shrLoan β τ ih =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨hopt hτ.1, ih hτ.2⟩
    | resLoan α p c β f ihp ihc ihf =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨hopt hτ.1, hopt hτ.2.1, ihp hτ.2.2.1, ihc hτ.2.2.2.1, ihf hτ.2.2.2.2⟩
    | resBorrow α p β f ihp ihf =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨hopt hτ.1, hopt hτ.2.1, ihp hτ.2.2.1, ihf hτ.2.2.2⟩
    | box τ ih =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ih hτ
    | fnPtr n C τs τ ihs ih =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨fun α hα => hfrozenSubset (hτ.1 α hα),
          fun τ' hτ' => ihs τ' hτ' (hτ.2.1 τ' hτ'), ih hτ.2.2⟩
    | adt T αs τs ihs =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨fun β hβ => hopt (hτ.1 β hβ),
          fun τ' hτ' => ihs τ' hτ' (hτ.2 τ' hτ')⟩
    | cons T n τs υs ihτ ihυ =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact fun υ hυ => ihυ υ hυ (hτ υ hυ)
    | bot => simp only [BC.Value.AllFrozen]
    | symbolic => simp only [BC.Value.AllFrozen]
    | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨ih₀ hτ.1, ih₁ hτ.2⟩
  have hfrozenCtx :
      BC.Ctx.Le Γ.frozenOnly (Γ.killSet Alpha).frozenOnly := by
    constructor
    · intro c hc
      have hc := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
      exact BC.LftLe.assum (BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
        ⟨hfrozenSubset hc.1, hfrozenSubset hc.2.1,
          (BC.Ctx.Le.killSet_self Γ Alpha).lftLe hc.2.2⟩)
    · intro β hβ
      exact BC.LftDead.mem (fun hlive => hβ (Finset.mem_filter.mp hlive).1)
  have hclosed : Env.ClosedCycles Ω := hinv.closedCycles
  have hsame : Env.CyclicPairsSameFrame Ω := by
    constructor
    · intro π_l π_b vis ℓ Α_l Α_b α β τ_f τ_p_0 τ_p τ_c_0 τ_c ts v hloan hborrow
      obtain ⟨π_b₀, _, _, _, _, _, _, hborrow₀, hprefix⟩ := hclosed.1 hloan
      have hpath : π_b₀ = π_b := hwf.toWellFormed.cmbUnique hborrow hborrow₀
      have hpos : π_b.pos = π_l.pos := hpath ▸ hprefix.1
      rw [hpos]
    · intro π_l π_b vis ℓ Α_l Α_b β_l₀ β_l β_b₀ β_b f_l f_b₀ f_b p ts_l ts_b c hloan hborrow
      obtain ⟨π_l₀, _, _, _, _, _, hloan₀, hprefix⟩ := hclosed.2 hborrow
      have hpath : π_l₀ = π_l := hwf.loanUnique hloan hloan₀ rfl rfl
      have hpos : π_l.pos = π_b.pos := hpath ▸ hprefix.1
      rw [hpos]
  exact ⟨hgroup,
    hendable,
    hwf.allLive,
    hinv.core.outerFrozen,
    ⟨Ω.toBC, rfl, hend⟩,
    /- `Env.ReorgInvariant` asks for the *permissive* mode: `ReorgEnd-SharedLoan`
       retargets a shared loan of a dead lifetime while preserving its
       visibility, so hidden dead shared loans exist transiently inside the
       phase. Entering it is exactly `Env.WellFormed.mono_allowDead`, and it has
       to be taken **before** the context weakening: `Γ.killSet Alpha` kills
       lifetimes, so the strict mode's "no dead shared loan" condition — which
       is anti-monotone in the context — does not survive the weakening, while
       at the permissive mode it is vacuous. -/
    Env.WellFormed.mono (BC.Ctx.Le.killSet_self Γ Alpha) hkillBack
      hfrozenSubset (LftCtx.hidden_subset_killSet hhid)
      (Finset.Subset.antisymm Finset.inter_subset_left (LftCtx.hidden_subset_killSet hhid))
      (fun hmode => absurd hmode (by simp))
      (fun hlookup => hallFrozen (hwf.tyVarsWf.frozen hlookup))
      (fun hconstraint => by
        obtain ⟨τ, hlookup, hforget⟩ :=
          hwf.tyVarsWf.forget hconstraint
        exact ⟨τ, hlookup, hforget.mono hfrozenCtx⟩)
      hwf.toWellFormed.mono_allowDead,
    Env.AnonDroppable.mono (BC.Ctx.Le.killSet_self Γ Alpha) hkillBack hinv.core.anonDroppable,
    hsame,
    hwf.toWellFormed.cyclicResPairsUnderVar_of_closed hclosed,
    hinv.borrowDepAcyclic,
    ⟨by simpa only [Env.consAnonList_nil] using hinv.hiddenWf.2.1.2.2,
      by simpa only [Env.consAnonList_nil] using hinv.hiddenWf.hiddenListsDistinct,
      CyclicSetsCovered.coveredAt_killSet Alpha
        (by simpa only [Env.consAnonList_nil] using hinv.cyclicSetsCovered),
      by
        -- TODO(exadt-w3): `Env.TransportHiddenFree Ω` at phase entry: for every mutable,
        -- virtual mutable, cyclic mutable, reserved and cyclic reserved pair, the retained or
        -- current value's own BC view and its partner's stored future (resp. promised) views are
        -- disjoint from the value's hidden lifetimes, and so are a cyclic reserved loan's own
        -- future views (resp. a reserved loan's) with its current value's hidden lifetimes.
        -- `hidden_wf` gives it only for the BC views
        -- of named bindings; the stored views recorded before a lifetime became hidden are the
        -- open "check item" of `reports/exadt-retarget-hidden.md`.
        exact sorry,
      Env.HiddenRBs.killSet (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf.rbs),
      Env.HiddenFutureViews.killSet
        (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf.futureViews)⟩⟩

theorem Env.SimInvariant.toReorgInvariant {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.EndableLifetimeCtx Γ Alpha) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hall : BC.Endable D Δ.toBC (Γ.killSet Alpha) Ω.toBC)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω :=
  hinv.toReorgInvariantOf hgroup hhid
    (Endable.endableOrNoHard (Env.SimInvariant.endable_of_toBC
      (by simpa [Env.consAnonList] using hinv.core.wellFormedAndLive) hgroup hhid hall))
    hend

end BorrowCheck.LLBCA

end
