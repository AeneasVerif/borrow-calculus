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
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hHiddenLive : ∀ η ∈ Γ.hidden, BC.LftLive (Γ.killSet Alpha) η)
    (hall : BC.Endable D Δ.toBC (Γ.killSet Alpha) Ω.toBC) :
    Endable D Δ (Γ.killSet Alpha) Ω := by
  intro x v hp
  have hvalueEnd : v.toBC.Endable D Δ.toBC (Γ.killSet Alpha) :=
    hall (x, v.toBC) (bindingsToBC_mem_named hp)
  have hvalueWf := hwf.bindingsWf (.named x, v)
    (Env.mem_bindings_of_mem_curFrame hp)
  exact Value.Endable.of_toBC
    rfl
    Set.Subset.rfl hvalueWf hgroup (subset_refl _) hHiddenLive hvalueEnd

private theorem Env.WellFormed.mono {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {allowDead : Bool} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hFrozenSubset : Γ.frozen ⊆ Γ'.frozen)
    (hHiddenSubset : Γ.hidden ⊆ Γ'.hidden)
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hTyFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ')
    (hTyForget : ∀ {name : String},
      TyVarForget Δ name →
      ∃ τ, Δ.types name = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty
          Γ'.frozenOnly ∅ false τ)
    (hH : ∀ {b : Binder} {v : Value}, (b, v) ∈ Ω.bindings → ForgetMonoHyp Γ Γ' v)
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
      sbToSl := ?_ }
  · intro p hp
    exact (h.bindingsWf p hp).mono h.declsWf hΓΓ' hFrozenSubset hHiddenSubset hDeadBack
      (hH hp)
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel⟩ := h.mlToMb hread
    exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel.mono hΓΓ'⟩
  · intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hread
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := h.mbToMl hread
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel.mono hΓΓ'⟩
  · intro π_l vis ℓ Α_c α τ_f τs hread
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, hty⟩ :=
      h.cmlToCmb hread
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, hty.mono hΓΓ'⟩
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨π_l, vis, α, τ_f, τs, hloan, hty⟩ :=
      h.cmbToCml hread
    exact ⟨π_l, vis, α, τ_f, τs, hloan, hty.mono hΓΓ'⟩
  · intro π res vis ℓ α₀ β₀ β α p f ts c hr
    obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb, hp, hf⟩ := h.rlToRb hr
    exact ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb, hp.mono hΓΓ', hf.mono hΓΓ'⟩
  · intro π res_b ℓ α₀ α β₀ β p f₀ f ts hr
    obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp, hf⟩ := h.rbToRl hr
    exact ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp.mono hΓΓ', hf.mono hΓΓ'⟩
  · intro π vis ℓ Α_c β₀ β f ts c hr
    obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht, hf⟩ := h.crlToCrb hr
    exact ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht.mono hΓΓ', hf.mono hΓΓ'⟩
  · intro π ℓ Α_c β₀ β f₀ f p ts hr
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, ht, hf⟩ := h.crbToCrl hr
    exact ⟨π_l, vis, β_l, f_l, ts_l, c, hl, ht.mono hΓΓ', hf.mono hΓΓ'⟩
  · intro π_b ℓ α₀ τ₀ α τ hread
    obtain ⟨π_l, vis, β, v_l, hloan, hle, hsub⟩ := h.sbToSl hread
    exact ⟨π_l, vis, β, v_l, hloan, hΓΓ'.lftLe hle, hsub.mono hΓΓ'⟩
/-- Establishment of (CML-src') at phase entry: the cover of every cyclic loan by the ghost of
    its partner borrow (`self_cover`) survives the killing of `Α` (O-kill). In a well-formed
    environment neither end of a cyclic pair is frozen, so neither lies below a `var`
    wrapper. -/
theorem Env.SelfCover.cmlCoverSource {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {allowDead : Bool}
    (hself : Env.SelfCover D Δ Γ Ω) (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hhidLive : Γ.hidden ⊆ Γ.live)
    (hhidKill : ∀ η ∈ Γ.hidden, BC.LftLive (Γ.toLftCtx.killSet Alpha) η) :
    Env.CmlCoverSource D Δ Γ Alpha Ω := by
  intro π vis ℓ Α_c α τ_f τs hloan
  refine .inr fun {π_b} {Α_b} {β} {τ_p_0 τ_p τ_c_0 τ_c} {v_c} hborrow => ?_
  obtain ⟨π_l, vis', α', τ_f', τs', hloan', -⟩ := hwf.cmbToCml hborrow
  have hpath := hwf.loanUnique hloan hloan' rfl rfl
  subst hpath
  cases hloan.det hloan'
  have hvarL : PathElem.var ∉ π_l.projs :=
    hwf.envRead_no_var_of_not_frozen hloan (fun hf => hf)
  have hvarB : PathElem.var ∉ π_b.projs := by
    refine hwf.envRead_no_var_of_not_frozen hborrow fun hf => ?_
    have hdead := (Env.wellFormed_read_at hwf.bindingsWf hborrow hwf.declsWf).2.1
    match β, hf.1 with
    | some b, hb =>
        rcases Finset.mem_union.mp hb with h | h
        · exact hdead.not_live (Γ.frozenLive h)
        · exact hdead.not_live (hhidLive h)
  have hcov := hself (i := π_b.pos) (Pi_b := π_b.projs) hborrow hvarB hloan hvarL
  exact hcov.mono (by simpa using BC.Ctx.Le.killSet_self Γ.toLftCtx Alpha)
    (fun η hη => Finset.mem_inter.mpr ⟨hη, hhidKill η hη⟩)

/-- Entry into the lifetime-ending phase, given the relaxed endability of the
    named bindings directly (`Env.EndableOrNoHard`). -/
theorem Env.SimInvariant.toReorgInvariantOf {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hdisj : Alpha ∩ Γ.hidden = ∅)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hhidΩ : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.hiddenWf
  have hfrozenSubset :
      Γ.frozen ⊆ (Γ.killSet Alpha).frozen := by
    show Γ.frozen ⊆ (Γ.toLftCtx.killSet Alpha).frozen
    rw [hgroup.killSet_frozen]
  have hhiddenSubset : Γ.hidden ⊆ (Γ.killSet Alpha).hidden := fun η hη =>
    Finset.mem_inter.mpr ⟨hη, hinv.core.hiddenWf.hidden_live_killSet hdisj η hη⟩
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
  have hself : Env.SelfCover D Δ Γ Ω := by
    -- TODO(selfref): design G (#19, `reports/p19-restate.md` Checkpoints 13–18): `self_cover` (`Env.SelfCover`) is not yet a field of `Env.SimInvariant`; its preservation needs L2 for BC's extended ghost steps (Reorg-Subtype-Exists folds and unfolds on the ghosts), the formation case L3 (ReorgEnd-MutableBorrow-Cyclic) and the in-phase O-dissolve (proved: `Value.CmbGhostOrigins`). Everything downstream is proved: `Env.SelfCover.cmlCoverSource` (establishment of (CML-src')), the in-phase transfers (`Env.CmlCoverSource.transfer_ghosts`) and the consumer L1 (`SelfCover.cover_source` in `read_endableEvidence`).
    sorry
  have hcmlSource : Env.CmlCoverSource D Δ Γ Alpha Ω :=
    Env.SelfCover.cmlCoverSource hself hwf.toWellFormed hinv.core.hiddenWf.1.1
      (hinv.core.hiddenWf.hidden_live_killSet hdisj)
  exact ⟨hinv.core.hiddenWf.1.1, hinv.core.hiddenWf.hidden_live_killSet hdisj, hgroup,
    hendable,
    hwf.allLive,
    hinv.core.outerView, hinv.core.outerKept,
    ⟨Ω.toBC, rfl, hend⟩,
    /- `Env.ReorgInvariant` asks for the *permissive* mode: `ReorgEnd-SharedLoan`
       retargets a shared loan of a dead lifetime while preserving its
       visibility, so hidden dead shared loans exist transiently inside the
       phase. Entering it is exactly `Env.WellFormed.mono_allowDead`, and it has
       to be taken **before** the context weakening: `Γ.killSet Alpha` kills
       lifetimes, so the strict mode's "no dead shared loan" condition — which
       is anti-monotone in the context — does not survive the weakening, while
       at the permissive mode it is vacuous. -/
    Env.WellFormed.mono (BC.Ctx.Le.killSet_self Γ Alpha)
      hfrozenSubset hhiddenSubset
      (fun hmode => absurd hmode (by simp))
      (fun hlookup => hallFrozen (hwf.tyVarsWf.frozen hlookup))
      (fun hconstraint => by
        obtain ⟨τ, hlookup, hforget⟩ :=
          hwf.tyVarsWf.forget hconstraint
        exact ⟨τ, hlookup, hforget.mono hfrozenCtx⟩)
      (fun hm => Or.inr (hhidΩ.listsUnconstrained_killSet_of_mem hdisj hm))
      hwf.toWellFormed.mono_allowDead,
    Env.AnonDroppable.mono
      (BC.Ctx.Le.killSet_self Γ Alpha)
      (fun hm => Or.inr (hhidΩ.listsUnconstrained_killSet_of_mem hdisj hm))
      hinv.core.anonDroppable,
    Env.OuterCycleTargetsUnkept.of_closedCycles hclosed,
    hwf.toWellFormed.cyclicResPairsUnderVar_of_closed hclosed,
    hinv.borrowDepAcyclic, hhidΩ.listsWf, hcmlSource⟩

theorem Env.SimInvariant.toReorgInvariant {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hdisj : Alpha ∩ Γ.hidden = ∅)
    (hall : BC.Endable D Δ.toBC (Γ.killSet Alpha) Ω.toBC)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω :=
  hinv.toReorgInvariantOf hgroup hdisj
    (Endable.endableOrNoHard (Env.SimInvariant.endable_of_toBC
      (by simpa [Env.consAnonList] using hinv.core.wellFormedAndLive) hgroup
      (hinv.core.hiddenWf.hidden_live_killSet hdisj) hall))
    hend

end BorrowCheck.LLBCA

end
