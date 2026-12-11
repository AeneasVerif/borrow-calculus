module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbRes458
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGECore531
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGE123Real
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldResFlip

/-!
# The walk-side ACT-LIFT leaf (round m531A, P1′ of `reports/bc3-wI-m508.md`)

`reports/bc3-wA-m531.md`. AC-4 of the row `Env.ProgressOpen.arbCurStep_m323I` (the X2 clause of
`Env.ArbRLStuck_m458B`): a stop of the ARB lockstep AT a live reservation
`C = RL(true, ℓ, α₀, α, τ_p){v_c}` typed by a focused activation (Subtype-ReservedLoan-Left: the core
`v_c.toBC ≤ e` at the filtered lockstep index `filterLe α Α'`, the guard
`Forgettable ∅ false (&∅ mut (τ_p | e))`, the continuation `mut_loan β τ_f* ≤ τ₁` at `Α'`). Round
m507A's SLR-W leaf hid covered visible shared loans of the current; when the BC index elimination
needs a drop at a STORED position or an unfold (m508I cp. 3), no hide reaches (D2). Round m508I's
`Value.slrLeaf_m508I` gives the leaf from X2's data ALONE, with a value-level guided erasure (VGE,
`Value.VGE_m123D`) as content. This file:

* the inversions of a VGE at shared borrows, reserved borrows, pinned borrows and flagged ADTs, the
  free live reservations it keeps, the folds hiding something it keeps (`foldsNZ_m531A`);
* `Value.VGE_m123D.leafRel_m531A`: a VGE of a well-formed value gives the AWc leaf's content
  interface `Value.LeafRel_m531A` (`Cleanup/PostWalk.lean`) — the content typings of the mutable
  borrows carry over because a VGE lowers the view (`Value.VGE_m123D.viewDown`, killed contexts by
  `BC.Subtype.kill_mono`);
* `Value.slrLeafT_m531A`: m508I's leaf with the settled loan visible (the shape of
  `Value.ActLeaf_m452I`'s fourth leaf) and the content interface;
* `Env.ExitWrapDRStepActC_m419I.of_actLift_m531A`: the AWc step from X2's data.

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

namespace Value.VGE_m123D

variable {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- At a shared borrow, the source of a VGE is the same node. -/
theorem inv_shrBorrow_m531A {A : BC.LftSet} {x : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (h : Value.VGE_m123D D Δ Γ A x (.shrBorrow ℓ α₀ τ₀ α τ)) : x = .shrBorrow ℓ α₀ τ₀ α τ := by
  generalize ht : Value.shrBorrow ℓ α₀ τ₀ α τ = t at h
  cases h with
  | refl => rfl
  | hide | shrLoan | box | fakeMutLoan | tuple | mutBorrow | mutLoan | cyclicMutLoan
  | virtualMutLoan | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | resLoan | cyclicResLoan | activatedResLoan
  | ifThenElse | cons | unfold | variants => cases ht

/-- At a reserved borrow, the source of a VGE is a reserved borrow with the same header (its
    promise sequence possibly shorter). -/
theorem inv_resBorrow_m531A {A : BC.LftSet} {x : Value} {res : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p : BC.Ty} {τs : List BC.Ty} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f_0 τ_f : BC.Ty}
    (h : Value.VGE_m123D D Δ Γ A x (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    ∃ τs₀, x = .resBorrow res ℓ α₀ α τ_p τs₀ β₀ β τ_f_0 τ_f := by
  generalize ht : Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f = t at h
  cases h with
  | refl => exact ⟨τs, ht.symm⟩
  | resBorrow =>
      injection ht with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      subst h1 h2 h3 h4 h5 h7 h8 h9 h10
      exact ⟨_, rfl⟩
  | hide | shrLoan | box | fakeMutLoan | tuple | mutBorrow | mutLoan | cyclicMutLoan
  | virtualMutLoan | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow
  | cyclicResBorrow | activatedResBorrow | resLoan | cyclicResLoan | activatedResLoan
  | ifThenElse | cons | unfold | variants => cases ht

/-- At a pinned mutable borrow, the source of a VGE is the same borrow up to its stored current. -/
theorem inv_pinned_m531A {A : BC.LftSet} {x : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {u : Value}
    (h : Value.VGE_m123D D Δ Γ A x (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)) :
    ∃ τ_c₀, x = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c₀ u := by
  generalize ht : Value.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u = t at h
  cases h with
  | refl => exact ⟨τ_c, ht.symm⟩
  | pinnedMutBorrow =>
      injection ht with h1 h2 h3 h4 h5 h6 h7
      subst h1 h2 h3 h4 h5 h7
      exact ⟨_, rfl⟩
  | hide | shrLoan | box | fakeMutLoan | tuple | mutBorrow | mutLoan | cyclicMutLoan
  | virtualMutLoan | deadMutBorrow | cyclicMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | resLoan | cyclicResLoan | activatedResLoan
  | ifThenElse | cons | unfold | variants => cases ht

/-- At an ADT with a set flag, the source of a VGE is the same node (Subtype-Adt's targets have the
    flag unset). -/
theorem inv_phi_m531A {A : BC.LftSet} {x : Value} {T : String} {n : Nat} {cons : Bool}
    {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime}
    (h : Value.VGE_m123D D Δ Γ A x (.adt T n cons hdr τs vs ηs ζ true)) :
    x = .adt T n cons hdr τs vs ηs ζ true := by
  generalize ht : Value.adt T n cons hdr τs vs ηs ζ true = t at h
  cases h with
  | refl => rfl
  | cons => injection ht with h1 h2 h3 h4 h5 h6 h7 h8 h9; cases h9
  | unfold => injection ht with h1 h2 h3 h4 h5 h6 h7 h8 h9; cases h9
  | hide | shrLoan | box | fakeMutLoan | tuple | mutBorrow | mutLoan | cyclicMutLoan
  | virtualMutLoan | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | resLoan | cyclicResLoan | activatedResLoan
  | ifThenElse | variants => cases ht

/-- **A VGE keeps the free live reservations** (it never changes a reservation flag nor the content
    of an activated reserved loan). -/
theorem rlFreeCount_eq_m531A {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    v'.rlFreeCount = v.rlFreeCount := by
  induction h with
  | refl => rfl
  | hide _ _ ih | shrLoan _ _ ih | box _ ih | fakeMutLoan _ ih | mutBorrow _ ih
  | ifThenElse _ _ _ ih =>
      simp only [Value.rlFreeCount, ih]
  | @resLoan A res ℓ α₀ β₀ α β τ_p τ_f w w' vis τs τs' _ _ _ _ _ _ _ ih =>
      cases res with
      | true => simp only [Value.rlFreeCount, ih]
      | false => simp only [Value.rlFreeCount, ih]
  | tuple hlen _ ih | cons hlen _ ih | unfold hlen _ _ _ ih | variants hlen _ _ _ _ ih =>
      simp only [Value.rlFreeCount]
      exact Values.fold_eq_m123D Values.rlFreeCount Value.rlFreeCount (· + ·)
        (fun _ _ => by simp [Values.rlFreeCount]) _ _ hlen fun i hi _ => ih i hi
  | @deadMutBorrow A α τ_p_0 τ_p τ_c_0 τ_c τ_c' v? _ _ =>
      cases v? with
      | none => simp [Value.rlFreeCount]
      | some w => simp [Value.rlFreeCount]
  | mutLoan | cyclicMutLoan | virtualMutLoan | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | cyclicResLoan | activatedResLoan =>
      simp [Value.rlFreeCount]

/-- **A VGE keeps the open mutable borrows** (it creates or removes no borrow). -/
theorem openMbCount_eq_m531A {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    v'.openMbCount = v.openMbCount := by
  induction h with
  | refl => rfl
  | hide _ _ ih | shrLoan _ _ ih | box _ ih | fakeMutLoan _ ih | mutBorrow _ ih
  | ifThenElse _ _ _ ih | resLoan _ _ _ _ _ _ _ ih =>
      simp only [Value.openMbCount, ih]
  | tuple hlen _ ih | cons hlen _ ih | unfold hlen _ _ _ ih | variants hlen _ _ _ _ ih =>
      simp only [Value.openMbCount]
      exact Values.fold_eq_m123D Values.openMbCount Value.openMbCount (· + ·)
        (fun _ _ => by simp [Values.openMbCount]) _ _ hlen fun i hi _ => ih i hi
  | mutLoan | cyclicMutLoan | virtualMutLoan | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow
  | resBorrow | cyclicResBorrow | activatedResBorrow | cyclicResLoan | activatedResLoan =>
      simp [Value.openMbCount]

/-- The predicate "the fold hides something". -/
def foldNZ_m531A (f : List Lifetime × Option Lifetime) : Bool := !f.1.isEmpty

/-- **A VGE keeps the folds hiding something** (it unfolds only folds hiding nothing). -/
theorem foldsNZ_m531A {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    v'.folds.filter foldNZ_m531A = v.folds.filter foldNZ_m531A := by
  induction h with
  | refl => rfl
  | hide _ _ ih | shrLoan _ _ ih | box _ ih | fakeMutLoan _ ih | mutBorrow _ ih
  | ifThenElse _ _ _ ih =>
      simp only [Value.folds, ih]
  | resLoan _ _ _ _ _ _ _ ih => simp only [Value.folds, ih]
  | tuple hlen _ ih =>
      simp only [Value.folds]
      exact Values.fold_eq_m123D (fun vs => (Values.folds vs).filter foldNZ_m531A)
        (fun v => v.folds.filter foldNZ_m531A) (· ++ ·)
        (fun _ _ => by simp [Values.folds, List.filter_append]) _ _ hlen fun i hi _ => ih i hi
  | cons hlen _ ih | unfold hlen _ _ _ ih | variants hlen _ _ _ _ ih =>
      simp only [Value.folds, List.filter_cons, foldNZ_m531A, List.isEmpty_nil, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      exact Values.fold_eq_m123D (fun vs => (Values.folds vs).filter foldNZ_m531A)
        (fun v => v.folds.filter foldNZ_m531A) (· ++ ·)
        (fun _ _ => by simp [Values.folds, List.filter_append]) _ _ hlen fun i hi _ => ih i hi
  | @deadMutBorrow A α τ_p_0 τ_p τ_c_0 τ_c τ_c' v? _ _ =>
      cases v? with
      | none => simp [Value.folds]
      | some w => simp [Value.folds]
  | mutLoan | cyclicMutLoan | virtualMutLoan | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | cyclicResLoan | activatedResLoan =>
      simp [Value.folds]

/-- **A VGE of a well-formed value gives the AWc leaf's content interface** (round m531A). -/
theorem leafRel_m531A (hD : D.WellFormed) {A : BC.LftSet} {v v' : Value}
    (h : Value.VGE_m123D D Δ Γ A v v') (hwf : v.WellFormed D Δ Γ A) :
    Value.LeafRel_m531A D Δ Γ v v' where
  mb := fun R ℓ α₀ α τ_p_0 τ_p w' hr => by
    obtain ⟨A', x, hrx, hvx⟩ := Value.VGE_m123D.read_back R h hr
    obtain ⟨A'', w, rfl, hvw⟩ := Value.VGE_m123D.inv_mutBorrow hvx
    obtain ⟨Αx, hxwf⟩ := hwf.read hrx hD
    have hxw := (hxwf.weak hD).toBCWF
    simp only [Value.toBC] at hxw
    have hdown := hvw.viewDown hD (BC.Ty.WellFormed.mutBorrow_iff.mp hxw).2.2.1
    exact ⟨w, hrx, fun o τ => ⟨fun hτ => .trans hdown hτ,
      fun hτ => .trans (BC.Subtype.kill_mono o hdown) hτ⟩⟩
  sb := fun R ℓ α₀ τ₀ α τ hr => by
    obtain ⟨A', x, hrx, hvx⟩ := Value.VGE_m123D.read_back R h hr
    rw [← inv_shrBorrow_m531A hvx]
    exact hrx
  var := fun R name w hr => by
    obtain ⟨A', x, hrx, hvx⟩ := Value.VGE_m123D.read_back R h hr
    rw [← Value.VGE_m123D.inv_var hvx]
    exact hrx
  rb := fun R res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hr => by
    obtain ⟨A', x, hrx, hvx⟩ := Value.VGE_m123D.read_back R h hr
    obtain ⟨τs₀, rfl⟩ := inv_resBorrow_m531A hvx
    exact ⟨τs₀, hrx⟩
  pmb := fun R ℓ α₀ β τ_p_0 τ_p τ_c u hr => by
    obtain ⟨A', x, hrx, hvx⟩ := Value.VGE_m123D.read_back R h hr
    obtain ⟨τ_c₀, rfl⟩ := inv_pinned_m531A hvx
    exact ⟨τ_c₀, hrx⟩
  phi := fun R T n cons hdr τs vs ηs ζ hr => by
    obtain ⟨A', x, hrx, hvx⟩ := Value.VGE_m123D.read_back R h hr
    rw [← inv_phi_m531A hvx]
    exact hrx
  hide := fun R T n hdr τs vs ηs ζ φ hr hη => by
    obtain ⟨A', x', hrx', hvx'⟩ := Value.VGE_m123D.read_fwd R h hr
    rw [Value.VGE_m123D.inv_hiding hη hvx'] at hrx'
    exact hrx'
  res := h.resKept
  anchors := h.anchors
  folds := by
    refine ⟨v.folds.filter (fun f => !foldNZ_m531A f), v'.folds.filter (fun f => !foldNZ_m531A f),
      v.folds.filter foldNZ_m531A, ?_, ?_, ?_, ?_⟩
    · exact (List.filter_append_perm _ _).symm.trans List.perm_append_comm
    · rw [← h.foldsNZ_m531A]
      exact (List.filter_append_perm _ _).symm.trans List.perm_append_comm
    · intro f hf
      simpa [foldNZ_m531A] using (List.mem_filter.mp hf).2
    · intro f hf
      simpa [foldNZ_m531A] using (List.mem_filter.mp hf).2
  counts := ⟨h.openMbCount_eq_m531A.le, h.rlFreeCount_eq_m531A.le⟩

end Value.VGE_m123D

/-- **The walk-side ACT-LIFT leaf from X2's data, the settled loan visible** (round m531A;
    `Value.slrLeaf_m508I` of `Environment/SlrLeaf508.lean` with the settled reservation's visibility
    set, as DEMOTE and `Value.ActLeaf_m452I`'s fourth leaf do, and its content returned with the
    leaf interface `Value.LeafRel_m531A`): at a live reservation `N = RL(true, ℓ, α₀, α, τ_p){v_c}`
    with the core `v_c.toBC ≤ e` at `filterLe α Αn` (ANY `Αn`), `Compat v_c.toBC e`, the guard and the
    continuation `mut_loan β τ_f* ≤ t` at `Αn`, the wraps `L` (the non-dead members of `Αn`, fresh for
    `Λ`) and a VGE `v_c'` of the current give `N ≤ shrWrap L (RL(false, ℓ, α₀, ∅, τ_p){v_c'}{true})`
    (LLBCα, at `V`, `Λ`), the new node well formed and valid at `V`, re-checking against `t` at `Αn`. -/
theorem Value.slrLeafT_m531A {Δ : TyVarCtx} {Γh : BC.LftCtx} (hD : D.WellFormed)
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
      Value.LeafRel_m531A D Δ Γh v_c v_c' := by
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
  exact ⟨L, v_c', hLmem, hout, hleaf, hwwf, hwal, hXw, hv.leafRel_m531A hD hcwf'⟩

/-- **The walk-side ACT-LIFT in an activated reserved borrow's content** (round m531A): at a live
    reservation `n = RL(true, ℓ, α₀, α, τ_p){v_c}` on a loan spine of the content, from a focused
    activation of `n` (the core at the filtered index `filterLe α Αd` of ANY index `Αd`, the guard,
    the continuation `mut_loan β τ_f* ≤ t` at `Αd`), the open borrow `n` holds, and, for every node
    re-checking against `t` at `Αd`, the re-check of the written content and its crossing fact, an
    AWc step writes the fourth leaf of `Value.ActLeaf_m452I` (`Value.slrLeafT_m531A`). No cover, no
    hide shape, no index alignment is needed. -/
theorem Env.ExitWrapDRStepActC_m419I.of_actLift_m531A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β' : Option Lifetime} {τ_f' : BC.Ty} {c : Value} {R : PathElems} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c : Value} {vis : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResBorrow a τ_p₁ β' τ_f' c))
    (hP : c.LoanSpineAlong false R)
    (hrn : Read c R (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs))
    {Αd : BC.LftSet} {e t : BC.Ty}
    (hcore : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αd)
      v_c.toBC e)
    (hg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hcont : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αd (.mutLoan β (latestFuture τ_f τs)) t)
    (hopen : ∃ (R' : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
      (τ_p_0' τ_p' : BC.Ty) (v : Value),
      Read v_c R' (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' v) ∧ PathElem.bot ∉ R' ∧ v_c.NoVmlAlong R')
    (hre : ∀ nd c', Write c R nd c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αd nd.toBC t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
        (.mutBorrow β' τ_f' τ_p₁))
    (hxf : ∀ nd c', Write c R nd c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αd nd.toBC t →
      Env.ArbContentXF_m431B D Δ Γ Ω i Q c c' R) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨-, hwfc, -⟩ := hwfK₀
  have hcwf : c.WellFormed D Δ Γh (Value.alphaAt Γh ∅ root Q) := by
    simpa only [Value.alphaAt] using hwfc
  have hPf := Value.LoanSpineAlong.foldedSpine R hP
  have hwfn := Value.WellFormed.read_at_spine hrn hcwf hPf
  have hrAll : Read root (Q ++ .loan :: R) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) :=
    hrK.append (Read.cons_iff.mpr ⟨c, rfl, hrn⟩)
  have hrnE : EnvRead Ω ⟨i, Q ++ .loan :: R⟩ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) :=
    .base hl hrAll
  have haln : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hrC : Read root ((Q ++ .loan :: R) ++ [.loan]) v_c :=
    hrAll.append (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
  have hHLn : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrnE.hidden_subset η hη))
  have hbot : PathElem.bot ∉ (Q ++ .loan :: R) ++ [.loan] := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or, List.not_mem_nil,
      or_false]
    exact ⟨hQ.bot_not_mem, hPf.bot_not_mem⟩
  have hancC : v_c.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrC hbot
  have hwvc : v_c.toBC.WellFormed D Δ.toBC := by
    have hwfn₀ := hwfn
    obtain ⟨-, -, -, hvc, -⟩ := hwfn₀
    exact (hvc.weak hD).toBCWF
  obtain ⟨L, v_c', -, -, hleafS, hdwf, hdal, hX, hrel⟩ := Value.slrLeafT_m531A hD hwfn haln hHLn
    hancC hrnE.loanSet_subset hcore (BC.Subtype.toCompat hD hcore hwvc) hg hcont
  obtain ⟨R', ℓ', α₀', α', τ_p_0', τ_p', v, hR', hbR', hvR'⟩ := hopen
  exact Env.ExitWrapDRStepActC_m419I.of_resLeaf_m458B hget hcur hQ hwfK hrK hP hrn
    (.inr (.inr (.inr ⟨L, ℓ, α₀, α, τ_p, v_c, v_c', vis, β₀, β, τ_f, τs, rfl, rfl, hrel⟩)))
    hleafS hdwf hdal
    ⟨.loan :: R', ℓ', α₀', α', τ_p_0', τ_p', v, Read.cons_iff.mpr ⟨v_c, rfl, hR'⟩,
      by simpa using hbR', Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by cases he) rfl hvR'⟩ rfl
    (fun c' hw => hre _ c' hw hX) (fun c' hw => hxf _ c' hw hX)

end BorrowCheck.LLBCA

end
