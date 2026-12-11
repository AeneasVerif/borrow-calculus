module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbActLift531

/-!
# The SLR-W leaf for the End exit (round m561A)

`reports/bc3-wA-m561.md`. The End exit's SLR-W step (`Env.ExitWrapVStepSlrW_m561A`,
`Env.ExitWrapVStepSlrWA_m561A`) measures by `(rlTrueCount, openMbCount)` (C4 of
`reports/bc3-wC-m558.md`), so its content must add no live reservation. A value-level guided erasure
keeps `rlTrueCount` (`Value.VGE_m123D.rlTrueCount_eq_m561A`; the walk's `sixLe` lives above the exit in
the import order), and `Value.slrLeafX_m561A` is round m531A's `Value.slrLeafT_m531A` (copied, its
statement extended by that count) — X2's data alone give the SLR-W leaf. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **A VGE keeps the live reservations** (it never changes a reservation flag; `rlTrueCount` counts
    every `RL(true)` node, in activated contents and below dead borrows too, which a VGE keeps). -/
theorem Value.VGE_m123D.rlTrueCount_eq_m561A {Δ : TyVarCtx} {Γ : BC.LftCtx} {A : BC.LftSet}
    {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') : v'.rlTrueCount = v.rlTrueCount := by
  induction h with
  | refl => rfl
  | hide _ _ ih | shrLoan _ _ ih | box _ ih | fakeMutLoan _ ih | mutBorrow _ ih
  | ifThenElse _ _ _ ih =>
      simp only [Value.rlTrueCount, ih]
  | @resLoan A res ℓ α₀ β₀ α β τ_p τ_f w w' vis τs τs' _ _ _ _ _ _ _ ih =>
      cases res with
      | true => simp only [Value.rlTrueCount, ih]
      | false => simp only [Value.rlTrueCount, ih]
  | tuple hlen _ ih | cons hlen _ ih | unfold hlen _ _ _ ih | variants hlen _ _ _ _ ih =>
      simp only [Value.rlTrueCount]
      exact Values.fold_eq_m123D Values.rlTrueCount Value.rlTrueCount (· + ·)
        (fun _ _ => by simp [Values.rlTrueCount]) _ _ hlen fun i hi _ => ih i hi
  | @deadMutBorrow A α τ_p_0 τ_p τ_c_0 τ_c τ_c' v? _ _ =>
      cases v? with
      | none => simp [Value.rlTrueCount]
      | some w => simp [Value.rlTrueCount]
  | mutLoan | cyclicMutLoan | virtualMutLoan | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | cyclicResLoan | activatedResLoan =>
      simp [Value.rlTrueCount]

/-- **The End exit's SLR-W leaf from X2's data** (round m561A; `Value.slrLeafT_m531A` with the
    content's `rlTrueCount` not raised): at a live reservation `N = RL(true, ℓ, α₀, α, τ_p){v_c}` with
    the core `v_c.toBC ≤ e` at `filterLe α Αn` (ANY `Αn`), `Compat v_c.toBC e`, the guard and the
    continuation `mut_loan β τ_f* ≤ t` at `Αn`, the wraps `L` (the non-dead members of `Αn`, fresh for
    `Λ`) and a VGE `v_c'` of the current give `N ≤ shrWrap L (RL(false, ℓ, α₀, ∅, τ_p){v_c'}{true})`
    (LLBCα, at `V`, `Λ`), the new node well formed and valid at `V`, re-checking against `t` at `Αn`,
    the content related by the ACT-LIFT interface, adding no live reservation. -/
theorem Value.slrLeafX_m561A {Δ : TyVarCtx} {Γh : BC.LftCtx} (hD : D.WellFormed)
    {V Αn : BC.LftSet} {Λ : Finset LoanId} {t : BC.Ty} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty}
    {v_c : Value} {vis : Bool}
    (hNwf : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).WellFormed D Δ Γh V)
    (hNal : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).AllValidLifetimes Γh)
    (hNhl : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).HiddenLive Γh)
    (hcAD : v_c.AnchorsDead Γh)
    (hNloans : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).loanSet ⊆ Λ)
    (hrel : BC.Subtype D Δ.toBC Γh (BC.LftSet.filterLe Γh α Αn) v_c.toBC e)
    (hce : BC.Compat D v_c.toBC e)
    (hfg : BC.Forgettable D Δ.toBC Γh ∅ false (.mutBorrow none τ_p e))
    (hcont : BC.SubtypeTF D Δ.toBC Γh Αn (.mutLoan β (latestFuture τ_f τs_l)) t) :
    ∃ (L : List (LoanId × Option Lifetime)) (v_c' : Value),
      (∀ p ∈ L, p.2 ∈ Αn ∧ ¬ BC.LftDead Γh p.2) ∧ (∀ p ∈ L, p.1 ∉ Λ) ∧
      Subtype D Δ Γh V Λ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
        (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' true β₀ β τ_f τs_l)) ∧
      (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' true β₀ β τ_f τs_l)).WellFormed
        D Δ Γh V ∧
      (Value.shrWrap_m117C L
        (.resLoan false ℓ α₀ none τ_p v_c' true β₀ β τ_f τs_l)).AllValidLifetimes Γh ∧
      BC.SubtypeTF D Δ.toBC Γh Αn
        (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' true β₀ β τ_f τs_l)).toBC t ∧
      Value.LeafRel_m531A D Δ Γh v_c v_c' ∧ v_c'.rlTrueCount ≤ v_c.rlTrueCount := by
  have hVwf := (hNwf.weak hD).toBCWF
  simp only [Value.toBC] at hVwf
  have hNwf' := hNwf
  simp only [Value.WellFormed] at hNwf'
  obtain ⟨hαα₀, hβ₀β, hα₀β₀, hcwf, hcty, hpf, hseq, -, -, hwtp, hwtf, hwts⟩ := hNwf'
  have hNal' := hNal
  simp only [Value.AllValidLifetimes] at hNal'
  obtain ⟨hlα₀, -, hlβ₀, hlβ, hcal, hvtp, hvtf, hvts⟩ := hNal'
  /- the wraps: the non-dead members of the derivation's index, with fresh ids -/
  obtain ⟨L, hfresh, hmap, hout⟩ := exists_shrWrapFresh_m121D
    (Αn.filter fun γ => ¬ BC.LftDead Γh γ).toList Λ
  have hLmem : ∀ p ∈ L, p.2 ∈ Αn ∧ ¬ BC.LftDead Γh p.2 := fun p hp => by
    have hm : p.2 ∈ L.map Prod.snd := List.mem_map_of_mem hp
    rw [hmap] at hm
    simpa using hm
  have hLcov : ∀ γ ∈ Αn, BC.LftDead Γh γ ∨ ∃ p ∈ L, p.2 = γ := fun γ hγ => by
    by_cases hd : BC.LftDead Γh γ
    · exact .inl hd
    · have hm : γ ∈ L.map Prod.snd := by
        rw [hmap]
        simpa using And.intro hγ hd
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      exact .inr ⟨p, hp, hpe⟩
  have hLval : ∀ p ∈ L, BC.LftValid Γh p.2 := fun p hp => by
    have hnd := (hLmem p hp).2
    cases hq : p.2 with
    | none => exact absurd (.emptyDead hq) hnd
    | some γ =>
        refine .inr ?_
        by_contra hn
        exact hnd (.dead hq hn)
  have hnotN : ∀ p ∈ L, p.1 ∉ (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).loanSet :=
    fun p hp h => hout p hp (hNloans h)
  /- the content step, a VGE at the content's value index below the wraps -/
  set Ac := BC.LftSet.filterLe Γh (some α₀) (shrWrapIdx_m117C L V)
  have hVsub : BC.AlphaRetarget Γh V (shrWrapIdx_m117C L V) :=
    BC.AlphaRetarget.insertMembers_m117C fun γ hγ => .inr (mem_shrWrapIdx_m117C L V γ (.inl hγ))
  have hcHL : v_c.HiddenLive Γh := fun η hη => hNhl η (by simpa [Value.hidden] using hη)
  have hcwf' : v_c.WellFormed D Δ Γh Ac :=
    hcwf.retarget (BC.AlphaRetarget.filterLe_m117C hVsub BC.LftLe.refl) hcHL
  obtain ⟨v_c', hv, he0⟩ := Value.vgeGuided_m123D hD hcwf' hcHL
    (hrel.retarget_alpha (shrWrapIdx_align_m117C L hLcov hαα₀))
  /- the guard of the de-reserved reservation: `v_c' ≤ e ≤ τ_p` at `∅`, `v_c'` forgettable inside -/
  obtain ⟨hpc, -, hwp, hwc, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hVwf
  have hM0 : (BC.Ty.mutBorrow none τ_p v_c.toBC).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, by simp [BC.LftVar.ClosedIn]⟩
  have hcomp : BC.Compat D (.mutBorrow none τ_p v_c.toBC) (.mutBorrow none τ_p e) :=
    .mutBorrow (α := none) (β := none) rfl rfl (BC.Compat.reflOld rfl) hce
  obtain ⟨hep, hfe⟩ := BC.Forgettable.mutBorrow_inv' hD
    ((BC.Compat.wellFormedL_iff hD hcomp hM0.closed).mp hM0.toL)
    ((BC.Compat.closed_iff hD hcomp).mp hM0.closed) hfg
  have hep' : BC.Subtype D Δ.toBC Γh ∅ e τ_p := hep
  have hfe' : BC.Forgettable D Δ.toBC Γh ∅ true e := hfe.change_alpha_inside
  have hg : BC.Subtype D Δ.toBC Γh ∅ v_c'.toBC τ_p := BC.SubtypeM.trans he0 hep'
  have hfc' : Forgettable D Δ Γh ∅ true v_c' :=
    hv.forgettable hD hcwf' hcal hcHL hcAD (BC.Forgettable.subtype he0 hfe')
  /- the LLBCα leaf -/
  have hseq' : subtypeSequence D Δ Γh (shrWrapIdx_m117C L V) τ_f τs_l :=
    hseq.retarget_alpha fun β' hβ' =>
      .inr ⟨β', mem_shrWrapIdx_m117C L V β' (.inl hβ'), BC.LftLe.refl⟩
  have hsc : ∀ Λ' : Finset LoanId, Subtype D Δ Γh Ac Λ' v_c v_c' := hv.subtype
  have hinner : Subtype D Δ Γh (shrWrapIdx_m117C L V) (shrWrapLoans_m117C L Λ)
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
      (.resLoan false ℓ α₀ none τ_p v_c' true β₀ β τ_f τs_l) :=
    Subtype.resLoan rfl rfl (BC.LftLe.deadLe (.emptyDead rfl)) BC.LftLe.refl BC.SubtypeM.refl
      (hsc _) (List.prefix_refl _) hseq' (fun _ => .emptyDead rfl) (fun _ => hfc') (fun _ => hg)
      (fun h => by cases h)
  have hleaf := Subtype.shrWrap_m117C L V Λ hfresh hnotN hinner
  /- the new node is well formed and valid -/
  have hw' := hv.wf hD hcwf' hcHL
  have hcty' : CompatType D v_c' τ_p :=
    BC.Compat.trans (BC.Compat.symm (Subtype.weak_compat (hsc ∅) hD (hcwf'.weak hD)).2) hcty
  have hRLwf : (Value.resLoan false ℓ α₀ none τ_p v_c' true β₀ β τ_f τs_l).WellFormed D Δ Γh
      (shrWrapIdx_m117C L V) :=
    ⟨BC.LftLe.deadLe (.emptyDead rfl), hβ₀β, hα₀β₀, hw', hcty', hpf, hseq',
      fun _ => ⟨.emptyDead rfl, hg, hfc'⟩, fun h => absurd h (by decide), hwtp, hwtf, hwts⟩
  have hwwf := Value.shrWrap_wf_m121D L V hRLwf
  have hwal := Value.shrWrap_valid_m121D L hLval
    (show (Value.resLoan false ℓ α₀ none τ_p v_c' true β₀ β τ_f τs_l).AllValidLifetimes Γh from
      ⟨hlα₀, .inl rfl, hlβ₀, hlβ, hv.valid hcal, hvtp, hvtf, hvts⟩)
  /- the re-check: the de-reserved view does not depend on the content; the wraps subsumed -/
  have hX : BC.SubtypeTF D Δ.toBC Γh Αn
      (Value.resLoan false ℓ α₀ none τ_p v_c' true β₀ β τ_f τs_l).toBC t := by
    rw [Value.resLoan_flip_toBC_frf]
    exact hcont
  have hXw : BC.SubtypeTF D Δ.toBC Γh Αn
      (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' true β₀ β τ_f τs_l)).toBC t := by
    rw [Value.shrWrap_toBC_m117C]
    exact shrWrapTy_subtypeTF_m117C hX L fun p hp => ⟨p.2, (hLmem p hp).1, BC.LftLe.refl⟩
  exact ⟨L, v_c', hLmem, hout, hleaf, hwwf, hwal, hXw, hv.leafRel_m531A hD hcwf',
    hv.rlTrueCount_eq_m561A.le⟩

end BorrowCheck.LLBCA

end
