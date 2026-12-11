module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ResModeG394
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ActFold392
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesActLift121
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesUE126Down
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ActLiftFF490

@[expose] public section

/-! # The reservation mode at an activated site (round m394B, V1's `hR5`)

Proof-only. Round m392B left one open shape at an activated site (`Env.ActShapesR5_m392B`): a node
holding a live reservation on the content's path. This file runs the generic reservation mode
(`ResModeG394.lean`, `Env.resDescendG_m394B`) at the activated site `Env.actDSite_m379B`, with
the activated rows:

* **`Env.actDResRow_m394B`**: D-RES in the content (`RL(true) ↦ RL(false)`, a `toBCRewrite`
  with round m70D's leaf, lowering `rlTrueCount`), at a loan path of either kind;
* **`Env.actLift_m394B`**: ACT-LIFT in the content (round m121D's `Env.actLift_m121D` at an
  activated site: the node rewritten into fresh visible shared loans around the de-reserved
  reservation with the relaxed content of `Value.actLiftContentKept_m126D`), a `toBCRewrite`
  lowering `rlTrueCount` with `openMbCount` not raised;
* the EC wrap: round m379B's `Env.actWrapRow_m379B`;
* `Env.actResRows_m394B`: the site inputs at kind `false`, given `congIn`;
* `Env.ActShapesR6_m394B` (the congruence at a live reservation in activated content with the
  subject inside its content: the only case left), **`Env.actShapesR5_of_R6_m394B`**,
  **`Env.callRealizeA9_m394B`**. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## D-RES in the content of an activated site -/

/-- **D-RES in the content of an activated site** (proved; round m392B's
    `Env.actBotStopRes_m392B` with the guard given): a live reservation `RL(true)` at a loan path
    of either kind of the content, its activation guard `v_c ≤ e` at `∅` with `&∅ mut (τ_p | e)`
    forgettable, and the content re-checked for the reservation's view replaced by the
    de-reserved one: `RL(true) ↦ RL(false)` is a REAL step of class `toBCRewrite` lowering V1's
    7-key (`rlTrueCount`). The LLBCα leaf is index-free. -/
theorem Env.actDResRow_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {R : PathElems} {R' : BC.PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hpath : c.SLPathB_m82A b R R')
    (hread : Read c R (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hsC : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC e)
    (hwm : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e))
    (hcl : (BC.Ty.mutBorrow none τ_p e).Closed)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hre : ∀ σ', BC.Ty.LoanReplaceB_m82A b c.toBC R'
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC
        (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).toBC σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ' τt) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  obtain ⟨hnwf, halC, hHLC, hancM, -, -, -⟩ :=
    Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hpath.loanSpine hread
  have hnwf' := hnwf
  unfold Value.WellFormed at hnwf'
  obtain ⟨-, h₂, h₃, hvc, hct, hcpf, hseq, -, hvis, hwp', hwff, hws⟩ := hnwf'
  have hHLc : v_c.HiddenLive Γh := hHLC.sub_m123D fun η hη => by simpa [Value.hidden] using hη
  have hancC : v_c.AnchorsDead Γh := by simpa [Value.AnchorsDead] using hancM
  obtain ⟨ha₁, -, ha₃, ha₄, halc, ha₆, ha₇, ha₈⟩ := halC
  have hfcL : BC.Forgettable D Δ.toBC Γh ∅ true v_c.toBC → Forgettable D Δ Γh ∅ true v_c :=
    fun hb => (Forgettable.of_toBC hD hvc halc rfl hb.change_alpha_inside hHLc
      hancC).change_alpha_inside
  obtain ⟨hep, hfe⟩ := BC.Forgettable.mutBorrow_inv' hD hwm hcl hf
  have hep' : BC.Subtype D Δ.toBC Γh ∅ e τ_p := hep
  have hxwf : (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c R) := by
    unfold Value.WellFormed
    exact ⟨BC.LftLe.deadLe (.emptyDead rfl), h₂, h₃, hvc, hct, hcpf, hseq,
      fun _ => ⟨(.emptyDead rfl), hsC.trans hep', hfcL (.subtype hsC hfe.change_alpha_inside)⟩,
      hvis, hwp', hwff, hws⟩
  refine Env.actRow_m379B hs hcur hget hQ₀ hrNd hNd hpath.loanSpine hread
    (Subtype.resLoan_flip_of_activation_frf hD hsC hwm hcl hf hfcL hseq hvis) hxwf
    ⟨ha₁, BC.LftValid_none, ha₃, ha₄, halc, ha₆, ha₇, ha₈⟩
    (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by
      simp only [Value.resFalseLoans]
      exact List.mem_append_right _ (by simpa [Value.resFalseLoans] using hr))
    (Value.MbFoldBack_m119D.resFlip_m119D.toK_m126D _)
    (fun c' hwP => (hre _ (hpath.write_toBC hread hwP)).toSubtype)
    (.inr ⟨by simp [Value.openMbCount], .inl (by simp [Value.rlTrueCount])⟩) (fun hN => by simpa only [Value.FFAR] using hN)

/-! ## ACT-LIFT in the content of an activated site -/

/-- **ACT-LIFT in the content of an activated site** (proved; round m121D's `Env.actLift_m121D`
    at an activated site, with the value-level content lift `Value.actLiftContentKept_m126D`): at
    a live reservation of the content related to the target by Subtype-ReservedLoan-Activate
    (the guard at ANY index), the node is rewritten into the non-dead members of the descent's
    index materialized as fresh visible shared loans around the de-reserved reservation with
    the relaxed content, one REAL step of class `toBCRewrite` lowering V1's 7-key
    (`openMbCount` not raised, `rlTrueCount` lowered). -/
theorem Env.actLift_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty}
    {v_c : Value} {vis : Bool}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd)
      P a u R R' (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) Rrest π t Αn Γw)
    (hrel : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn)
      v_c.toBC e)
    (hce : BC.Compat D v_c.toBC e)
    (hfg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hcont : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan β (latestFuture τ_f τs_l)) t) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hK : Value.ActLiftContentKept_m121D D Δ := Value.actLiftContentKept_m126D
  have hD : D.WellFormed := hs.1.declsWf
  have hVwf := hst.viewWf_m394B
  simp only [Value.toBC] at hVwf
  obtain ⟨hpath, hread, -, -, -, hreb, -⟩ := hst
  have hpath' : c.SLPathB_m82A b R R' := hpath
  have hread' : Read c R (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) := hread
  set Γh := Env.hctx Γ Ω
  have hP : c.LoanSpineAlong false R := hpath'.loanSpine
  obtain ⟨hNwf, hNal, hNhl, hNad, -, -, -, hrAll⟩ :=
    Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hP hread'
  set V := Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c R
  have hNwf' := hNwf
  simp only [Value.WellFormed] at hNwf'
  obtain ⟨hαα₀, hβ₀β, hα₀β₀, hcwf, hcty, hpf, hseq, -, hvis, hwtp, hwtf, hwts⟩ := hNwf'
  have hNal' := hNal
  simp only [Value.AllValidLifetimes] at hNal'
  obtain ⟨hlα₀, -, hlβ₀, hlβ, hcal, hvtp, hvtf, hvts⟩ := hNal'
  /- the wraps: the non-dead members of the derivation's index, with fresh ids -/
  obtain ⟨L, hfresh, hmap, hout⟩ := exists_shrWrapFresh_m121D
    (Αn.filter fun γ => ¬ BC.LftDead Γh γ).toList Ω.loanSet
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
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hNloans : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).loanSet ⊆ Ω.loanSet :=
    (EnvRead.base (π := ⟨i, Q₀ ++ .loan :: R⟩) hl hrAll).loanSet_subset
  have hnotN : ∀ p ∈ L, p.1 ∉ (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).loanSet :=
    fun p hp h => hout p hp (hNloans h)
  /- the content step, at the content's value index below the wraps -/
  set Ac := BC.LftSet.filterLe Γh (some α₀) (shrWrapIdx_m117C L V)
  have hVsub : BC.AlphaRetarget Γh V (shrWrapIdx_m117C L V) :=
    BC.AlphaRetarget.insertMembers_m117C fun γ hγ => .inr (mem_shrWrapIdx_m117C L V γ (.inl hγ))
  have hcHL : v_c.HiddenLive Γh := fun η hη => hNhl η (by simpa [Value.hidden] using hη)
  have hcwf' : v_c.WellFormed D Δ Γh Ac :=
    hcwf.retarget (BC.AlphaRetarget.filterLe_m117C hVsub BC.LftLe.refl) hcHL
  have hcAD : v_c.AnchorsDead Γh := by simpa [Value.AnchorsDead] using hNad
  have hcloans : v_c.loanSet ⊆ insert ℓ (shrWrapLoans_m117C L Ω.loanSet) := fun x hx =>
    Finset.mem_insert_of_mem (shrWrapLoans_sub_m121D L Ω.loanSet
      (hNloans ((Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩ :
        Read (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) [.loan] v_c).loanSet_subset hx)))
  obtain ⟨v_c', e₀, hsc, hto, hw', hv', he0, hfcK, hkeep⟩ :=
    hK Γh (BC.LftSet.filterLe Γh α Αn) Ac _ v_c e hD hcloans hcwf' hcal hrel
      (shrWrapIdx_align_m117C L hLcov hαα₀) hcHL hcAD
  /- the guard of the de-reserved reservation: `e₀ ≤ e ≤ τ_p` at `∅`, `e₀` forgettable inside -/
  obtain ⟨hpc, -, hwp, hwc, hwfF, -, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp hVwf
  have hM0 : (BC.Ty.mutBorrow none τ_p v_c.toBC).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, by simp [BC.LftVar.ClosedIn]⟩
  have hcomp : BC.Compat D (.mutBorrow none τ_p v_c.toBC) (.mutBorrow none τ_p e) :=
    .mutBorrow (α := none) (β := none) rfl rfl (BC.Compat.reflOld rfl) hce
  obtain ⟨hep, hfe⟩ := BC.Forgettable.mutBorrow_inv' hD
    ((BC.Compat.wellFormedL_iff hD hcomp hM0.closed).mp hM0.toL)
    ((BC.Compat.closed_iff hD hcomp).mp hM0.closed) hfg
  have hep' : BC.Subtype D Δ.toBC Γh ∅ e τ_p := hep
  have hfe' : BC.Forgettable D Δ.toBC Γh ∅ true e := hfe.change_alpha_inside
  have hg : BC.Subtype D Δ.toBC Γh ∅ v_c'.toBC τ_p := by
    rw [hto]
    exact BC.SubtypeM.trans he0 hep'
  have hfc' : Forgettable D Δ Γh ∅ true v_c' := hfcK (BC.Forgettable.subtype he0 hfe')
  /- the LLBCα leaf -/
  have hseq' : subtypeSequence D Δ Γh (shrWrapIdx_m117C L V) τ_f τs_l :=
    hseq.retarget_alpha fun β' hβ' =>
      .inr ⟨β', mem_shrWrapIdx_m117C L V β' (.inl hβ'), BC.LftLe.refl⟩
  have hinner : Subtype D Δ Γh (shrWrapIdx_m117C L V) (shrWrapLoans_m117C L Ω.loanSet)
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
      (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l) :=
    Subtype.resLoan rfl rfl (BC.LftLe.deadLe (.emptyDead rfl)) BC.LftLe.refl BC.SubtypeM.refl
      hsc (List.prefix_refl _) hseq' (fun _ => .emptyDead rfl) (fun _ => hfc') (fun _ => hg) hvis
  have hleaf := Subtype.shrWrap_m117C L V Ω.loanSet hfresh hnotN hinner
  /- the new node is well formed and valid -/
  have hcty' : CompatType D v_c' τ_p :=
    BC.Compat.trans (BC.Compat.symm (Subtype.weak_compat hsc hD (hcwf'.weak hD)).2) hcty
  have hRLwf : (Value.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l).WellFormed D Δ Γh
      (shrWrapIdx_m117C L V) :=
    ⟨BC.LftLe.deadLe (.emptyDead rfl), hβ₀β, hα₀β₀, hw', hcty', hpf, hseq',
      fun _ => ⟨.emptyDead rfl, hg, hfc'⟩, hvis, hwtp, hwtf, hwts⟩
  have hwwf := Value.shrWrap_wf_m121D L V hRLwf
  have hwal := Value.shrWrap_valid_m121D L hLval
    (show (Value.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l).AllValidLifetimes Γh from
      ⟨hlα₀, .inl rfl, hlβ₀, hlβ, hv', hvtp, hvtf, hvts⟩)
  /- the content re-check: the de-reserved view does not depend on the content -/
  have hX : BC.SubtypeTF D Δ.toBC Γh Αn
      (Value.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l).toBC t := by
    cases vis with
    | true =>
        rw [Value.resLoan_flip_toBC_frf]
        exact hcont
    | false =>
        simp only [Value.toBC]
        exact deadLoanPeel_m74D hD (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwfF, hβc⟩) _ _ rfl _ _
          (hvis rfl) hcont
  have hXw : BC.SubtypeTF D Δ.toBC Γh Αn
      (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l)).toBC t := by
    rw [Value.shrWrap_toBC_m117C]
    exact shrWrapTy_subtypeTF_m117C hX L fun p hp => ⟨p.2, (hLmem p hp).1, BC.LftLe.refl⟩
  /- the class side conditions and the decrease -/
  obtain ⟨hkeptN, hancN, hrider, hmbN, hrlN⟩ := Value.ActContentKept_m121D.node (ℓ := ℓ)
    (α₀ := α₀) (α := α) (β₀ := β₀) (β := β) (τ_p := τ_p) (τ_f := τ_f) (vis := vis) (τs := τs_l)
    L hkeep
  refine Env.actRow_m379B hs hcur hget hQ₀ hrNd hNd hP hread' hleaf hwwf hwal hancN hkeptN
    hrider (fun c' hwP => (hreb _ c'.toBC (hpath'.write_toBC hread' hwP) hXw).toSubtype) ?_
    (fun hN => (Value.FFAR.shrWrap_m490B L).mpr (by
      simp only [Value.FFAR] at hN ⊢
      exact hkeep.ffar _ hN))
  by_cases hlt : (Value.shrWrap_m117C L
      (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l)).openMbCount <
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).openMbCount
  · exact .inl hlt
  · exact .inr ⟨by omega, .inl hrlN⟩

/-! ## The site inputs at an activated site -/

/-- **The site inputs of the reservation mode at an activated site, either kind** (proved, from
    `congIn`): the content is well formed at the node's index; D-RES is `Env.actDResRow_m394B`;
    the wrap is WRAP-V (`Env.actWrapRow_m379B`); `act` is ACT-LIFT (`Env.actLift_m394B`). -/
theorem Env.actResRows_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt) {P : PathElems}
    {a : Lifetime} {u : Value} {B : Nat}
    (hcong : Env.ResCongInG_m394B b
      (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i
      (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd) P a u B) :
    Env.ResRowsG_m394B b (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ
      Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd) P a u B := by
  obtain ⟨hwfN, halN⟩ := Env.actNode_wf_m379B hs hget hQ₀ hrNd
  obtain ⟨hwfc, -⟩ := hNd.facts_m379B hwfN halN
  refine ⟨⟨_, hwfc⟩, fun R R' ℓ α₀ β₀ α β τ_p τ_f e τs_l v_c vis hpath hread hsC hwm hcl hf hre =>
      Env.actDResRow_m394B hs hcur hget hQ₀ hrNd hNd hpath hread hsC hwm hcl hf hre,
    fun R R' M Rrest π ρ τ' Αn hpath hread hnb _ hsp hself hρ hkill hf hreb =>
      Env.actWrapRow_m379B hs hcur hget hQ₀ hrNd hNd hpath hread (hsp.not_wrapA_m379B hnb hself)
        hρ hkill hf hreb,
    hcong,
    fun R R' Rrest π t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l e hst hrel hce hfg hcont _ =>
      Env.actLift_m394B hs hcur hget hQ₀ hrNd hNd hst hrel hce hfg hcont⟩

/-! ## The narrowed shape and the pass -/

/-- Proof-only (round m394B): **the open shape at an activated site after round m394B**: the
    Subtype-ReservedLoan congruence at a live reservation of the content with the subject inside
    the reservation's content (round m102D's `congIn` at an activated site), given the descent's
    induction hypothesis at the rest of the node met on the content's path. Every other case of
    a node holding a live reservation (D-RES, ACT-LIFT, the forgetting mode, WRAP-V, the peels,
    the holders) is discharged. -/
def Env.ActShapesR6_m394B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value) : Prop :=
  ∀ (Rrest : PathElems),
    Env.DescIHLtG_m379B false false
      (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i S P a u Rrest →
    Env.ResCongInG_m394B false (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
      D Δ Γ Ω i S P a u Rrest.length

/-- **Round m392B's open shape from the narrowed one** (proved): a node holding a live
    reservation on the content's path is the reservation mode at the activated site
    (`Env.resDescendG_m394B` with `Env.actResRows_m394B`), its congruence case given. -/
theorem Env.actShapesR5_of_R6_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt) {P : PathElems}
    {a : Lifetime} {u : Value} (hun : u.LandNode_m62D a)
    (h6 : Env.ActShapesR6_m394B D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd) P a u) :
    Env.ActShapesR5_m392B D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd) P a u := by
  intro R R' M Rrest π t Αn Γw ih hst hM
  exact Env.resDescendG_m394B hs
    (Env.actResRows_m394B hs hcur hget hQ₀ hrNd hNd (h6 Rrest ih)) hun _ Rrest rfl le_rfl _ t
    rfl R R' M π Αn Γw hst hM

/-- **The call-time pass with V1's target, every node holding a live reservation in activated
    content discharged but the congruence** (proved): round m392B's `Env.callRealizeA8_m392B`
    with `hR5` narrowed to `Env.ActShapesR6_m394B` (`hR6`). Remaining hypotheses: `hG1b` (G1b at a
    fold site) and `hR6` (Subtype-ReservedLoan congruence at a live reservation in activated
    content, the subject inside its content). -/
theorem Env.callRealizeA9_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hG1b : ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropG1b_m392B D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (hR6 : ∀ (m : Nat), Env.ActDropIH_m382B D Δ Γ m →
      ∀ (Ω : Env) (hs : Env.RealState_m68D D Δ Γ Ω) (i : Nat) (x : String) (root : Value)
        (hb : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
        (Q₀ R' : PathElems) (a : Lifetime) (u : Value),
        a ∈ Ω.hidden → root.FoldedSpineAlong (Q₀ ++ .loan :: R') → u.LandNode_m62D a →
        R'.length ≤ m →
        ∀ (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
          (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
          Env.ActShapesR6_m394B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN)
            (Q₀ ++ .loan :: R') a u)
    (hinv : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω₀ Ω' ∧
      (Env.HiddenRealized_m65D D Ω' ∧ Env.PromiseRealized_m65D D Ω' ∧
        Env.NoHidDropCurA_m363I D Δ Γ Ω') ∧
        (Env.VarBack_m119D Ω₀ Ω' ∧
          (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω')) :=
  Env.callRealizeA8_m392B hG1b
    (fun m ih Ω hs i x root hb hi Q₀ R' a u ha hsp hun hle N c τt hQ₀ hrN hN =>
      Env.actShapesR5_of_R6_m394B hs hi hb hQ₀ hrN hN hun
        (hR6 m ih Ω hs i x root hb hi Q₀ R' a u ha hsp hun hle N c τt hQ₀ hrN hN)) hinv

end BorrowCheck.LLBCA

end
