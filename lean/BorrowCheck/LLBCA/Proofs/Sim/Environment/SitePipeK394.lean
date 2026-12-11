module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SiteKit394
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ActResTrue394

@[expose] public section

/-! # The in-site machinery at any site of a kit (round m394B)

Proof-only. Rounds m379B–m394B's activated-site lemmas, stated at any site `S` with a kit
`Env.SiteKit_m394B` (`SiteKit394.lean`) in place of the activated node: the node facts are
`Env.SiteKit_m394B.node8`, the rows `rowA` / `rowW` / `rowN`. The fold drops met inside the site's
value are covered by the fold half of the joint induction (`Env.FoldDropIH_m394B`, rests shorter
than the bound `m`). Each `…K_m394B` lemma is the kit form of the lemma of the same stem. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- **DEAD-RIGHT-F in the content of an activated site** (proved): a mutable borrow `M` at a loan
    path of the content, related by Subtype-MutableBorrow-Dead-Right to a dead borrow type, with
    the content re-checked at the site's target for `M`'s view replaced by the target: the node
    change `M ↦ DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some M)` is a REAL step of class `toBCRewrite`
    lowering V1's 7-key (`openMbCount`). The node's forgettability is index-free (a mutable
    borrow), so the descent's index need not be LLBCα's. -/
theorem Env.actDrRowK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {R : PathElems} {R' : BC.PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option Lifetime} {τ'_p τ'_c : BC.Ty} {Αn : BC.LftSet}
    (hpath : S.fld.SLPathB_m82A b R R') (hread : Read S.fld R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hτw : (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC)
    (hτv : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.mutBorrow β τ'_p τ'_c))
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false (.mutBorrow α τ_p w.toBC))
    (hcomp : BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c))
    (hreb : ∀ σ', BC.Ty.LoanReplaceB_m82A b S.fld.toBC R' (.mutBorrow α τ_p w.toBC)
      (.mutBorrow β τ'_p τ'_c) σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (S.ΑK) σ' S.τk) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  obtain ⟨hnwf, halM, hHLM, hancM, -, hfwf, -, -⟩ :=
    K.node8 hpath.loanSpine hread
  have hσQ := hpath.read_toBC hread
  have hCto : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC = .mutBorrow α τ_p w.toBC := by
    rw [Value.toBC]
  rw [hCto] at hσQ
  have hwM := hσQ.wellFormed hfwf
  obtain ⟨hkf, hcf⟩ := BC.Forgettable.mutBorrow_inv hD hwM hfB
  have hfB' : BC.Forgettable D Δ.toBC Γh
      (Value.alphaAt Γh S.ΑV S.fld R) false
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC := by
    rw [hCto]
    exact .mutBorrow rfl hkf hcf.change_alpha_inside
  have hforg := Forgettable.of_toBC hD hnwf halM rfl hfB' hHLM hancM
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hτw
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hτv
  have hcompT : CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (.mutBorrow β τ'_p τ'_c) := by
    unfold CompatType
    rw [hCto]
    exact hcomp
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed D Δ Γh
      (Value.alphaAt Γh S.ΑV S.fld R) := by
    unfold Value.WellFormed
    exact ⟨hpc, hβ, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  refine K.rowA hpath.loanSpine hread
    (.mutBorrowDeadRight rfl hβ (.refl rfl) hforg hpc hcompT) hxwf
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halM⟩
    (fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead],
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    (Value.MbFoldBack_m119D.dmbWrap_m119D.toK_m126D _)
    (fun c' hwP => ?_) (.inl (by simp [Value.openMbCount])) (fun hN => by simpa only [Value.FFAR] using hN)
  have hrep := hpath.write_toBC hread hwP
  rw [hCto] at hrep
  exact (hreb _ (by simpa only [Value.toBC] using hrep)).toSubtype


/-- **WRAP-V in the content of an activated site** (proved): a node `N₀` at a loan path of the
    content, no `⊥` wrapper or virtual loan, related to `mut_loan ρ τ'` (`ρ` live) by
    Subtype-MutableLoan-RightForget (its two premises), with the content re-checked at the site's
    target for `N₀`'s view replaced by any subtype of the loan type: the node change
    `N₀ ↦ VML(ρ, ρ, N₀, toBC N₀, [])` is a REAL step of class `toBCRewrite` lowering V1's 7-key
    (`openMbCount` if `N₀` holds an open mutable borrow, else `openNodesA`). The inside
    forgettability is index-free, so the descent's index need not be LLBCα's. -/
theorem Env.actWrapRowK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {R : PathElems} {R' : BC.PathElems} {N₀ : Value} {ρ : Lifetime} {τ' : BC.Ty}
    {Αn : BC.LftSet} (hpath : S.fld.SLPathB_m82A b R R') (hread : Read S.fld R N₀)
    (hnw : ¬ N₀.IsWrapA_m375B) (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Αn N₀.toBC τ')
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true N₀.toBC)
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceB_m82A b S.fld.toBC R' N₀.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (S.ΑK) σ' S.τk) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  obtain ⟨hnwf, halN, hHLN, hancN, hahN, -, -, -⟩ :=
    K.node8 hpath.loanSpine hread
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfN.change_alpha_inside hHLN hancN
  have hNwf : N₀.toBC.WellFormed D Δ.toBC := (hnwf.weak hD).toBCWF
  have hNal : N₀.toBC.ValidLifetimes Γh := toBC_allLive (hnwf.weak hD) halN rfl
  have hxwf : (Value.virtualMutLoan ρ ρ N₀ N₀.toBC []).WellFormed D Δ Γh
      (Value.alphaAt Γh S.ΑV S.fld R) := by
    unfold Value.WellFormed
    exact ⟨hnwf, .reflOld rfl, .reflOld rfl, trivial, hforg.change_alpha_inside, hNwf,
      fun _ h => by cases h⟩
  have hlt : Value.ActLt_m379B (.virtualMutLoan ρ ρ N₀ N₀.toBC []) N₀ := by
    by_cases h0 : N₀.openMbCount = 0
    · have hpos := Value.openNodesA_pos_m375B hnw
      refine .inr ⟨by simp [Value.openMbCount, h0], .inr ⟨by simp [Value.rlTrueCount],
        by simp [Value.openNodesP_m79C], by simp [Value.openNodes_m72D],
        .inr ⟨by simp [Value.foldedCnt_m81D], .inr ⟨by simp [Value.visShr_m81D], ?_⟩⟩⟩⟩
      simp only [Value.openNodesA_m363I]
      exact hpos
    · exact .inl (by simp only [Value.openMbCount]; omega)
  refine K.rowA hpath.loanSpine hread
    (Subtype.virtualMutLoanRight (τ_seq := []) rfl rfl hρ (.refl rfl) hforg (.reflOld rfl)
      trivial) hxwf
    ⟨hρ, hρ, halN, hNal, fun _ h => by cases h⟩
    (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using ⟨hahN.anchorsDead, h⟩⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    (Value.MbFoldBack_m119D.vmlWrap_m119D.toK_m126D _)
    (fun c' hwP => ?_) hlt (fun hN => by simpa only [Value.FFAR] using hN)
  have hrep := hpath.write_toBC hread hwP
  have hv : (Value.virtualMutLoan ρ ρ N₀ N₀.toBC []).toBC =
      .mutLoan (BC.LftVar.ofOpt (some ρ)) N₀.toBC := by
    simp [Value.toBC, latestFuture]
  rw [hv] at hrep
  exact (hreb _ _ hrep (BC.SubtypeTF.selfRecheck_fwv hkill hfN)).toSubtype


/-- **The hooks of the descent at an activated site** (proved, from the two open rows): `dr` is
    DEAD-RIGHT-F in the content (`Env.actDrRowK_m394B`), `wrap` WRAP-V in the content
    (`Env.actWrapRowK_m394B`), `vmlSelf` vacuous (`Env.vmlSelfG_m379B`), `drOther` the Dead-Right
    mode (`Env.drOtherG_m379B`) with `dr` and the open `Env.ActDrActRow_m379B`, `bot` the open
    `Env.ActBotRow_m379B`. -/
theorem Env.actHooksK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S) {P : PathElems} {a : Lifetime}
    {u : Value} (ha : a ∈ Ω.hidden) (hspP : S.root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hbot : Env.ActBotRow_m379B D Δ Γ Ω i S P a u b)
    (hdrAct : Env.ActDrActRow_m379B D Δ Γ Ω i S P u
      b) :
    Env.DescHooksG_m379B b false
      (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i
      S P a u := by
  have hdr : Env.DRHookG_m379B b (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
      D Δ Γ Ω i S :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ hpath hread hβ hτw hτv hfB hcomp hreb =>
      Env.actDrRowK_m394B hs K hpath hread hβ hτw hτv hfB hcomp hreb
  refine ⟨hdr, fun R R' M Rrest π ρ τ' Αn hpath hread hnb _ hsp hself hρ hkill hf hreb => ?_,
    Env.vmlSelfG_m379B hs _ hspP hun, Env.drOtherG_m379B hs _ hdr ha hspP hun hdrAct,
    fun _ => hbot⟩
  exact Env.actWrapRowK_m394B hs K hpath hread (hsp.not_wrapA_m379B hnb hself)
    hρ hkill hf hreb


/-- **WRAP-C in the content of an activated site** (proved; round m379B's
    `Env.actBotRowMB_m379B` for any node `C` whose forgettability is index-free): the descent
    types a content node `N` (at the `SLPathFP` prefix `R₁`, BC image `P₁`) `N ≤ ⊥A` at its index
    `Α'`, with its rebuild to the site's target; `C` lies below `N` along an `SLPathFP` segment
    `Rm` whose BC image `Pm` crosses no mutable borrow of `N`'s view, `C`'s forgettability at one
    index gives it at every index (`hCi`), and `C` counts for round m79C's and V1's 7th count.
    Then the node change `C ↦ ⊥(some C, toBC C)` at `R₁ ++ Rm` is a REAL step of class
    `toBCRewrite` lowering V1's 7-key. -/
theorem Env.actBotRowCK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {R₁ Rm : PathElems} {P₁ Pm : BC.PathElems} {N C : Value} {A : BC.Ty} {Α' : BC.LftSet}
    (hs₁ : S.fld.SLPathB_m82A b R₁ P₁) (hrN : Read S.fld R₁ N)
    (hsm : N.SLPathFP Rm Pm) (hrC : Read N Rm C)
    (hnmb : ∀ (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c' : BC.Ty),
      Pm = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP N.toBC R₁' (.mutBorrow a p c'))
    (hCi : ∀ {Α : BC.LftSet} {ins : Bool}, C.toBC.WellFormed D Δ.toBC →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α ins C.toBC →
      ∀ (Α'' : BC.LftSet) (ins' : Bool), BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' ins' C.toBC)
    (hCP : 0 < C.openNodesP_m79C) (hCA : 0 < C.openNodesA_m363I)
    (hj : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC (.bot A))
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceB_m82A b S.fld.toBC P₁ N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.bot A) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (S.ΑK) σ' S.τk) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  have hsC : S.fld.SLPathB_m82A b (R₁ ++ Rm) (P₁ ++ Pm) := hs₁.append_m73D hrN hsm
  have hrCf : Read S.fld (R₁ ++ Rm) C := hrN.append hrC
  obtain ⟨hnwf, halC, hHLC, hancC, -, hfwf, -, -⟩ :=
    K.node8 hsC.loanSpine hrCf
  have hLN := hs₁.read_toBC hrN
  have hwN : N.toBC.WellFormed D Δ.toBC := hLN.wellFormed hfwf
  have hLC := hsm.read_toBC hrC
  have hwC : C.toBC.WellFormed D Δ.toBC := hLC.wellFormed hwN
  obtain ⟨hfN, hcA, hAwf⟩ := BC.SubtypeTF.bot_premises hD hwN hj
  obtain ⟨Α'', ins'', hfC⟩ := hLC.forgettable_m362B hD hwN hfN
  have hfC' : BC.Forgettable D Δ.toBC Γh
      (Value.alphaAt Γh S.ΑV S.fld (R₁ ++ Rm)) false C.toBC :=
    hCi hwC hfC _ _
  have hforg := Forgettable.of_toBC hD hnwf halC rfl hfC' hHLC hancC
  have hcompT : CompatType D C C.toBC := by
    unfold CompatType
    exact .refl
  have hxwf : (Value.bot (some C) C.toBC).WellFormed D Δ Γh
      (Value.alphaAt Γh S.ΑV S.fld (R₁ ++ Rm)) := by
    unfold Value.WellFormed
    exact ⟨hforg, hcompT, hnwf, hwC⟩
  refine K.rowW hsC.loanSpine hrCf
    (.bot rfl rfl (.refl rfl) hforg hcompT) hxwf (by simpa [Value.AllValidLifetimes] using halC)
    (fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead],
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    (Value.MbFoldBack_m119D.botWrap_m119D.toK_m126D _)
    (fun c' hwP => ?_) (fun hw hr hsp => hw.sig7Lt_wrapBot_m382B hr hsp hCP hCA) (fun hN => by simpa only [Value.FFAR] using hN)
  have hrep := hsC.write_toBC hrCf hwP
  have hbto : (Value.bot (some C) C.toBC).toBC = .bot C.toBC := by simp only [Value.toBC]
  rw [hbto] at hrep
  obtain ⟨N', hrN', hrf'⟩ := BC.Ty.LoanReplaceB_m82A.split_m69D hLN hLC hrep
  have hbw : (BC.Ty.bot C.toBC).WellFormed D Δ.toBC := BC.Ty.WellFormed.bot_iff.mpr hwC
  obtain ⟨-, hcN'⟩ := BC.Ty.LoanReplaceFP.wf_m348A hrN' hwN hbw (.symm (.bot rfl .refl))
  have hfN' : BC.Forgettable D Δ.toBC Γh Α' false N' :=
    BC.Forgettable.replace_m361I hD (fun _ _ => .bot rfl) hrN' hwN hnmb hfN
  have hsub : BC.SubtypeTF D Δ.toBC Γh Α' N' (.bot A) :=
    .bot rfl rfl hfN' (.trans hcA hcN') hAwf
  exact (hreb N' c'.toBC hrf' hsub).toSubtype


/-- **The in-content `⊥` row at an activated site** (proved, from the three open stops): at a `⊥`
    state, the first stop `C` below the `⊥` node `N` on the subject's path is
    * a box, a mutable borrow or an activated reserved borrow: WRAP-C (`Env.actBotRowCK_m394B`;
      the three are index-free);
    * the subject itself (no stop above it), not a live reservation: a contradiction — the
      subject's view is a mutable loan of a lifetime `≥ a`, forgettable at `inside = false` (no
      indirection crossed) only if dead, while `a` is hidden;
    * an activated reserved loan, a folded ADT or a live reservation: the open
      `Env.ActBotStopOpen_m382B`. -/
theorem Env.actBotRowOfK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S) {P : PathElems} {a : Lifetime}
    {u : Value} (ha : a ∈ Ω.hidden) (hspP : S.root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hO : Env.ActBotStopOpen_m382B D Δ Γ Ω i S P a u
      b) :
    Env.ActBotRow_m379B D Δ Γ Ω i S P a u b := by
  intro R R' N Rrest π τ_b Αn Γw hst hnr hf _ _
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hpath, hread, hP, hsp, hsub, hreb, -, -, -, hse, -, -⟩ := id hst
  obtain ⟨_, _, hwk, -⟩ := hse
  obtain ⟨R₂, Rrest₂, P₂, C, π₂, rfl, hs₂, hrC, hd, hspC, hstop⟩ := hsp.firstStop_m382B hwk
  have hnmb : ∀ (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c' : BC.Ty),
      P₂ = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP N.toBC R₁' (.mutBorrow a p c') := by
    intro R₁' R₂' _ _ _ hPm
    subst hPm
    exact absurd (List.mem_append_right _ (List.mem_cons_self ..)) hd
  have hwN : N.toBC.WellFormed D Δ.toBC :=
    (hpath.read_toBC hread).wellFormed S.hfwf
  rcases hstop with ⟨w, rfl⟩ | ⟨ℓ, α₀, α, τp0, τp, w, rfl⟩ | ⟨α, τp, β, τf, w, rfl⟩ | hrest |
      hrest | hlive | hnil
  · refine Env.actBotRowCK_m394B hs K hpath hread hs₂ hrC hnmb
      (fun hw h Α'' ins' => ?_) (by simp [Value.openNodesP_m79C])
      (by simp [Value.openNodesA_m363I]) hsub hreb
    simp only [Value.toBC] at hw h ⊢
    exact BC.Forgettable.box_anyIndex_m368I hD hw h Α'' ins'
  · refine Env.actBotRowCK_m394B hs K hpath hread hs₂ hrC hnmb
      (fun hw h Α'' ins' => ?_) (by simp [Value.openNodesP_m79C])
      (by simp [Value.openNodesA_m363I]) hsub hreb
    simp only [Value.toBC] at hw h ⊢
    exact BC.Forgettable.mutBorrow_anyIndex_m361I hD hw h Α'' ins'
  · refine Env.actBotRowCK_m394B hs K hpath hread hs₂ hrC hnmb
      (fun hw h Α'' ins' => ?_) (by simp [Value.openNodesP_m79C])
      (by simp [Value.openNodesA_m363I]) hsub hreb
    simp only [Value.toBC] at hw h ⊢
    exact BC.Forgettable.resBorrow_anyIndex_m382B hD hw h Α'' ins'
  · exact hO R R' N _ π τ_b Αn Γw hst hnr hf R₂ Rrest₂ P₂ C π₂ rfl hs₂ hrC hd hspC (.inl hrest)
  · exact hO R R' N _ π τ_b Αn Γw hst hnr hf R₂ Rrest₂ P₂ C π₂ rfl hs₂ hrC hd hspC
      (.inr (.inl hrest))
  · exact hO R R' N _ π τ_b Αn Γw hst hnr hf R₂ Rrest₂ P₂ C π₂ rfl hs₂ hrC hd hspC (.inr (.inr hlive))
  · subst hnil
    by_cases hlive : C.IsLiveRes
    · exact hO R R' N _ π τ_b Αn Γw hst hnr hf R₂ [] P₂ C π₂ rfl hs₂ hrC hd hspC
        (.inr (.inr hlive))
    exfalso
    cases hspC
    have hmem : (BC.Binder.named S.x, S.root) ∈ Ω.bindings := List.mem_of_getElem? S.hget
    have hrd : Read S.root P u := by
      rw [hP, List.append_nil]
      exact S.hrd.append (hread.append hrC)
    have hwfu := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hspP
    have hLC := hs₂.read_toBC hrC
    have hwu : u.toBC.WellFormed D Δ.toBC := hLC.wellFormed hwN
    obtain ⟨Α'', hfu⟩ := hLC.forgettable_noDeref_m382B hD hd hwN hf
    rcases Value.endNode_m73D hwfu hun hlive with hdd | ⟨b, X, hu, hab⟩
    · exact not_dead_hidden_m74D ha hdd
    · rw [hu] at hfu hwu
      have hh := hfu.forgetHead hD hwu
      simp only [BC.ForgetHead, BC.LftVar.toFree?_ofOpt] at hh
      obtain ⟨hdb | hdb, -⟩ := hh
      · cases hdb
      · exact not_dead_hidden_m74D ha (BC.LftDead.leDead hdb hab)


/-- **The Dead-Right mode at an index-free node is a `⊥` wrap** (proved): at an activated site, a
    node `V` of the Dead-Right mode (forgettable at `inside = false`, of the dead borrow type's
    shape, the site re-checked for every forgettable, well-formed, same-shape replacement of its
    view) whose forgettability is index-free and which counts for round m79C's and the 7th count:
    the node change `V ↦ ⊥(some V, toBC V)` is a REAL step of class `toBCRewrite` lowering V1's
    7-key (the replacement `⊥ (toBC V)` is forgettable, well formed and of `V`'s shape). -/
theorem Env.actDrWrapK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {t : BC.Ty} {V : Value} {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet}
    (hm : Env.DRModeG_m379B b D Δ Γ Ω i S t V R R'
      Α')
    (hVi : ∀ {Α : BC.LftSet} {ins : Bool}, V.toBC.WellFormed D Δ.toBC →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α ins V.toBC →
      ∀ (Α'' : BC.LftSet) (ins' : Bool), BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' ins' V.toBC)
    (hVP : 0 < V.openNodesP_m79C) (hVA : 0 < V.openNodesA_m363I) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  have hwV : V.toBC.WellFormed D Δ.toBC := hm.wf
  obtain ⟨hpath, hread, -, hfV, -, hreb⟩ := hm
  have hpath' : S.fld.SLPathB_m82A b R R' := hpath
  obtain ⟨hnwf, halV, hHLV, hancV, -, -, -, -⟩ :=
    K.node8 hpath'.loanSpine hread
  have hfV' : BC.Forgettable D Δ.toBC Γh
      (Value.alphaAt Γh S.ΑV S.fld R) false V.toBC := hVi hwV hfV _ _
  have hforg := Forgettable.of_toBC hD hnwf halV rfl hfV' hHLV hancV
  have hcompT : CompatType D V V.toBC := by
    unfold CompatType
    exact .refl
  have hxwf : (Value.bot (some V) V.toBC).WellFormed D Δ Γh
      (Value.alphaAt Γh S.ΑV S.fld R) := by
    unfold Value.WellFormed
    exact ⟨hforg, hcompT, hnwf, hwV⟩
  refine K.rowW hpath'.loanSpine hread
    (.bot rfl rfl (.refl rfl) hforg hcompT) hxwf (by simpa [Value.AllValidLifetimes] using halV)
    (fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead],
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    (Value.MbFoldBack_m119D.botWrap_m119D.toK_m126D _)
    (fun c' hwP => ?_) (fun hw hr hsp => hw.sig7Lt_wrapBot_m382B hr hsp hVP hVA) (fun hN => by simpa only [Value.FFAR] using hN)
  have hrep := hpath'.write_toBC hread hwP
  have hbto : (Value.bot (some V) V.toBC).toBC = .bot V.toBC := by simp only [Value.toBC]
  rw [hbto] at hrep
  exact (hreb _ _ hrep (.bot rfl) (BC.Ty.WellFormed.bot_iff.mpr hwV)
    (by simp only [BC.Ty.shape])).toSubtype


/-- **The Dead-Right mode meeting an activated node** (proved, from the ARL case): an ARB is
    index-free (`BC.Forgettable.resBorrow_anyIndex_m382B`) and is wrapped (`Env.actDrWrapK_m394B`). -/
theorem Env.actDrActRowOfK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {P : PathElems} {u : Value}
    (hO : Env.ActDrArlOpen_m382B D Δ Γ Ω i S P u b) :
    Env.ActDrActRow_m379B D Δ Γ Ω i S P u b := by
  intro t V R R' Α' Rrest π hV hsp hP hm
  have hD : D.WellFormed := hs.1.declsWf
  cases V with
  | activatedResLoan α τp τc β τf w =>
      exact hO t _ R R' Α' Rrest π ⟨α, τp, τc, β, τf, w, rfl⟩ hsp hP hm
  | activatedResBorrow α τp β τf w =>
      refine Env.actDrWrapK_m394B hs K hm (fun hw h Α'' ins' => ?_)
        (by simp [Value.openNodesP_m79C]) (by simp [Value.openNodesA_m363I])
      simp only [Value.toBC] at hw h ⊢
      exact BC.Forgettable.resBorrow_anyIndex_m382B hD hw h Α'' ins'
  | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | virtualMutLoan | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot | fnPtr
  | ifThenElse => exact hV.elim


/-- **G1b-INT's step S1 at an activated site** (proved): at an activated site (node `Nd` read at
    the folded-spine path `Q₀` of a current-frame named binding, content `S.fld`, target `S.τk`), an
    activated reserved loan `C = ARL(α, τ_p, τ_c, β, τ_f, w)` at the loan-spine path `R` of `S.fld`,
    and an intermediate future `τ''_f` with G1b-INT's two node facts at `C`'s own index — (a)
    `τ_f ≤ τ''_f`, (S.fld) `w.toBC ≤ mut_loan β τ''_f` —, well formed, compatible with `τ_f` and
    valid, and the outer content re-checked for the new header (`hre`): the retarget
    `C ↦ ARL(α, τ_p, τ_c, β, τ''_f, w)` is a REAL step of class `toBCRewrite` keeping V1's key. -/
theorem Env.actArlRetargetK_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {R : PathElems} {α β : Option Lifetime} {τp τc τf τf'' : BC.Ty} {w : Value}
    (hP : S.fld.LoanSpineAlong false R) (hrC : Read S.fld R (.activatedResLoan α τp τc β τf w))
    (ha : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) S.ΑV S.fld R) τf τf'')
    (hcc : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) S.ΑV S.fld R) w.toBC
      (.mutLoan (BC.LftVar.ofOpt β) τf''))
    (hf''w : τf''.WellFormed D Δ.toBC) (hcomp : BC.Compat D τf τf'')
    (hf''v : τf''.ValidLifetimes (Env.hctx Γ Ω))
    (hre : ∀ c', Write S.fld R (.activatedResLoan α τp τc β τf'' w) c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (S.ΑK) c'.toBC S.τk) :
    ∃ out, Write S.root (S.Q ++ R) (.activatedResLoan α τp τc β τf'' w) out ∧
      Env.NeutralA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω (Ω.update i out) := by
  set Γh := Env.hctx Γ Ω
  set ΑN := Value.alphaAt Γh S.ΑV S.fld R
  obtain ⟨hnwf, halN, -, -, -, -, -, -⟩ := K.node8 hP hrC
  unfold Value.WellFormed at hnwf
  obtain ⟨hdead, hhdr, hwfc, -⟩ := hnwf
  obtain ⟨hpc, hpf, hpw, hcw, -, hαc, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp hhdr
  have hu_wf : (Value.activatedResLoan α τp τc β τf'' w).WellFormed D Δ Γh ΑN := by
    unfold Value.WellFormed
    refine ⟨hdead, BC.Ty.WellFormed.resLoan_iff.mpr ⟨hpc, hpf.trans hcomp, hpw, hcw, hf''w, hαc,
      hβc⟩, hwfc, ?_⟩
    simpa only [HasType, BC.LftVar.monadLift_eq_ofOpt] using hcc
  have hu_al : (Value.activatedResLoan α τp τc β τf'' w).AllValidLifetimes Γh := by
    obtain ⟨hva, hvβ, hvc, hvp, hvcc, -⟩ := halN
    unfold Value.AllValidLifetimes
    exact ⟨hva, hvβ, hvc, hvp, hvcc, hf''v⟩
  have hleaf : Subtype D Δ Γh ΑN Ω.loanSet (.activatedResLoan α τp τc β τf w)
      (.activatedResLoan α τp τc β τf'' w) :=
    Subtype.g1bInt_leaf_m368I hdead ha hcc
  have hanc : ∀ {Γa : BC.LftCtx},
      ((Value.activatedResLoan α τp τc β τf w).AnchorsDead Γa →
        (Value.activatedResLoan α τp τc β τf'' w).AnchorsDead Γa) ∧
      ((Value.activatedResLoan α τp τc β τf w).AnchorsContained Γa →
        (Value.activatedResLoan α τp τc β τf'' w).AnchorsContained Γa) :=
    fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩
  have hkept : (Value.activatedResLoan α τp τc β τf w).ResKept
      (.activatedResLoan α τp τc β τf'' w) :=
    fun r hr => by simpa [Value.resFalseLoans] using hr
  have hmb : Value.MbFoldBackLeK_m126D D Δ Γh (.activatedResLoan α τp τc β τf w)
      (.activatedResLoan α τp τc β τf'' w) := by
    refine (Value.MbFoldBack_m119D.same (fun e => ?_) (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he)).toK_m126D _
    cases e with
    | loan => rfl
    | var | deref | bot | cycle | field | ifThenElse => rfl
  exact K.rowN hP hrC hleaf hu_wf hu_al hanc hkept hmb hre (Value.sig7_hdr_m368I α β τp τc τf τf'' w)
    (fun hN => by simpa only [Value.FFAR] using hN)

/-- **G1b-INT at a nested activated reserved loan of an activated site** (proved, from the
    future-level dispatch `Env.G1bFutureOpen_m382B`, the cover of shorter activated drops `ih`, and
    the fold drops through activated content `hfoldIn`): at a state of the descent at an activated
    site whose node `M = ARL(α, τ_p, τ_c, β, τ_f, w)` is related to the target by
    Subtype-ReservedLoan. By round m363I's (V) at `M`'s content `w`: a fold drop inside `w`
    (`hfoldIn`), an activated drop inside `w` (a shorter rest: `ih`), or `w`'s view sees the
    subject — then S1 (`Env.actArlRetargetK_m394B`: `τ_f ↦ τ''_f`, neutral; the outer content is
    re-checked through the descent's rebuild by Subtype-ReservedLoan at `τ''_f ≤ τ'_f`) makes `M`
    an activated drop of a shorter rest at the new state, covered by `ih` (S2). -/
theorem Env.actNodeCongLK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {P : PathElems} {a : Lifetime} {u : Value} {m : Nat}
    (hF : Env.G1bFutureOpen_m382B D Δ.toBC) (ih : Env.ActDropIH_m382B D Δ Γ m)
    (ihF : Env.FoldDropIH_m394B D Δ Γ m)
    (ha : a ∈ Ω.hidden) (hspP : S.root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hm : ∀ R', P = S.Q ++ R' → R'.length ≤ m)
    {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
    {Αn : BC.LftSet} {Γw : BC.LftCtx} {α β : Option Lifetime} {τp τc τf : BC.Ty} {w : Value}
    {α' β' : Option Lifetime} {τ'p τ'c τ'f : BC.Ty}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S
      P a u R R' (.activatedResLoan α τp τc β τf w) Rrest π t Αn Γw)
    (ht : t = .resLoan α' τ'p τ'c β' τ'f) (hα : BC.LftGe (Env.hctx Γ Ω) α α')
    (hβ : BC.LftLe (Env.hctx Γ Ω) β β')
    (hp : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ τ'p τp)
    (hc : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) τc τ'c)
    (hf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τf τ'f) (hwp : τ'p.WellFormed D Δ.toBC) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑC := Value.alphaAt Γh S.ΑV S.fld R
  obtain ⟨hpath, hread, hP, hsp, -, hreb, htw, htv, hle, -, hns, -⟩ := hst
  rw [ht] at htw htv
  have h'fw : τ'f.WellFormed D Δ.toBC := (BC.Ty.WellFormed.resLoan_iff.mp htw).2.2.2.2.1
  have h'fv : τ'f.ValidLifetimes Γh := (BC.Ty.ValidLifetimes_resLoan.mp htv).2.2.2.2
  have hpath' : S.fld.SLPathB_m82A b R R' := hpath
  cases hsp with
  | nil => exact hun.elim
  | @arl _ _ _ _ _ _ _ Rw _ hspw =>
  obtain ⟨hnwf, -, -, -, hAH, -, hspC, hrC⟩ :=
    K.node8 hpath'.loanSpine hread
  have hP' : P = (S.Q ++ R) ++ .loan :: Rw := by
    rw [hP]
    simp
  have hlen : Rw.length < m := by
    have h1 := hm (R ++ .loan :: Rw) (by rw [hP']; simp)
    simp only [List.length_append, List.length_cons] at h1
    omega
  have hrw : Read S.root ((S.Q ++ R) ++ [.loan]) w :=
    hrC.append (Read.cons_iff.mpr ⟨w, by simp [Value.childAt], .base rfl rfl⟩)
  unfold Value.WellFormed at hnwf
  obtain ⟨hdead, hhdr, hwfw, hty⟩ := hnwf
  have hty' : BC.Subtype D Δ.toBC Γh ΑC w.toBC (.mutLoan (BC.LftVar.ofOpt β) τf) := by
    simpa only [HasType, BC.LftVar.monadLift_eq_ofOpt] using hty
  obtain ⟨-, -, -, -, hfw, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hhdr
  have hAHw : w.AnchorsHidden := by simpa [Value.AnchorsHidden] using hAH
  rcases hspw.seesOrDropA hD hun hwfw hAHw hle with hsew | hfd | had
  · /- the content sees the subject: S1 then S2 -/
    obtain ⟨τf'', h_a, h_b, hw'', hcomp'', hv'', hns'', hhid''⟩ :=
      hF Γh Γw ΑC Αn α' β β' τ'p τ'c τf τ'f w.toBC π a (hwfw.weak hD).toBCWF hfw h'fw h'fv hle
        hty' hf hβ hsew
        (by rw [ht] at hns; simpa only [BC.LftVar.monadLift_eq_ofOpt] using hns)
    have hcc : BC.Subtype D Δ.toBC Γh ΑC w.toBC (.mutLoan (BC.LftVar.ofOpt β) τf'') :=
      BC.SubtypeM.trans hty' (BC.SubtypeM.mutLoan (α := β) (β := β)
        (by rw [BC.LftVar.monadLift_eq_ofOpt]) (by rw [BC.LftVar.monadLift_eq_ofOpt]) BC.LftLe.refl
        h_a)
    have hre : ∀ c', Write S.fld R (.activatedResLoan α τp τc β τf'' w) c' →
        BC.Subtype D Δ.toBC Γh (S.ΑK) c'.toBC S.τk := by
      intro c' hwP
      have hrep := hpath'.write_toBC hread hwP
      have hnode : BC.SubtypeTF D Δ.toBC Γh Αn
          (Value.activatedResLoan α τp τc β τf'' w).toBC t := by
        rw [ht]
        exact .resLoan (by simp only [Value.toBC]) rfl hα hβ hp hc h_b hwp
      exact (hreb _ _ hrep hnode).toSubtype
    obtain ⟨out, hwAll, hneu⟩ := Env.actArlRetargetK_m394B K
      hpath'.loanSpine hread h_a hcc hw'' hcomp'' hv'' hre
    obtain ⟨-, hs', hrel'⟩ := hneu.1.realStep hs
    have hctx' : Env.hctx Γ (Ω.update i out) = Γh :=
      Env.hctx_congr (fun z => by rw [hrel'.2.1]) (fun z => by rw [hrel'.2.2.1])
    have hb' : (Ω.update i out).bindings[i]? = some (.named S.x, out) := by
      rw [Env.bindings_update Ω i out S.hget]
      have hi : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp S.hget).1
      simp [hi]
    have hi' : i < (Ω.update i out).curFrame.bindings.length := by
      rw [Env.curFrame_bindings_length_update]
      exact S.hcur
    have hsp' : out.FoldedSpineAlong ((S.Q ++ R) ++ .loan :: Rw) :=
      Value.FoldedSpineAlong.sameChildren_m97D hwAll hrC
        (fun Y hY => by
          cases Y with
          | nil => trivial
          | cons e Y =>
              cases e with
              | loan => simpa [Value.FoldedSpineAlong] using hY
              | var | deref | bot | cycle | field | ifThenElse =>
                  simp [Value.FoldedSpineAlong] at hY)
        (hP' ▸ hspP)
    have hdrop' : Value.ActDropAt_m382B D Δ (Env.hctx Γ (Ω.update i out))
        (Env.hctx Γ (Ω.update i out)) out (S.Q ++ R) Rw u a := by
      rw [hctx']
      exact ⟨_, w, .mutLoan (BC.LftVar.ofOpt β) τf'', π, Γw, ΑC, hwAll.readback,
        .inl ⟨α, τp, τc, β, τf'', rfl, rfl⟩, hspw, hle, hle, hcc, hsew, hns'', hhid''⟩
    exact Env.StepLtA_m375B.afterNeutral hs (.single hneu)
      (ih _ hs' i S.x out (S.Q ++ R) Rw a u hi' hb' (by rw [hrel'.2.1]; exact ha) hsp' hun
        hlen hdrop')
  · /- a fold drop inside the content -/
    exact Env.FoldDropIH_m394B.at ihF hs S.hcur S.hget ha hspP hun hrw (by rw [hP']; simp) hlen.le hle hfd
  · /- an activated drop inside the content: a shorter rest -/
    obtain ⟨Q₁, R₂, hR₂, had'⟩ := had.toAt_m382B
    have hd := (had'.append_m382B hrw).weak_m382B hle
    subst hR₂
    refine ih Ω hs i S.x S.root _ R₂ a u S.hcur S.hget ha ?_ hun ?_ hd
    · rw [hP'] at hspP
      simpa using hspP
    · simp only [List.length_append, List.length_cons] at hlen
      omega


/-- **S1;S2 at a nested activated reserved loan of an activated site** (proved; the scheme of
    `Env.actNodeCongLK_m394B` with the retarget supplied): an ARL `C` at the loan-spine path `RC`
    of the site's content, the subject below its content `w` (`SpineToA w Rw π u`, the drop's
    rest `Rw` shorter than `m`). By (V) at `w`: a fold drop inside (`hfoldIn`), an activated drop
    inside (`ih`), or `w`'s view sees the subject — then the producer `hprod` gives a retarget
    `τ''_f` (G1b-INT's node facts, the outer re-check, and the new target hiding the subject), S1
    is `Env.actArlRetargetK_m394B` and S2 the activated drop at `C` at the new state (`ih`). -/
theorem Env.actArlS1S2K_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {P : PathElems} {a : Lifetime} {u : Value} {m : Nat} (ih : Env.ActDropIH_m382B D Δ Γ m)
    (ihF : Env.FoldDropIH_m394B D Δ Γ m)
    (ha : a ∈ Ω.hidden) (hspP : S.root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    {RC Rw : PathElems} {π : List HStep_m61D} {α β : Option Lifetime} {τp τc τf : BC.Ty}
    {w : Value} (hP : S.fld.LoanSpineAlong false RC)
    (hrC : Read S.fld RC (.activatedResLoan α τp τc β τf w))
    (hspw : SpineToA_m363I w Rw π u) (hPeq : P = (S.Q ++ RC) ++ .loan :: Rw)
    (hlen : Rw.length < m)
    (hprod : Sees_m61D D (Env.hctx Γ Ω) w.toBC π (some a) →
      ∃ τf'', BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) S.ΑV S.fld RC) τf τf'' ∧
        τf''.WellFormed D Δ.toBC ∧ BC.Compat D τf τf'' ∧ τf''.ValidLifetimes (Env.hctx Γ Ω) ∧
        ¬ Sees_m61D D (Env.hctx Γ Ω) (.mutLoan (BC.LftVar.ofOpt β) τf'') π (some a) ∧
        HidAt_m61D D (Env.hctx Γ Ω) (.mutLoan (BC.LftVar.ofOpt β) τf'') π ∧
        ∀ c', Write S.fld RC (.activatedResLoan α τp τc β τf'' w) c' →
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (S.ΑK) c'.toBC S.τk) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑC := Value.alphaAt Γh S.ΑV S.fld RC
  obtain ⟨hnwf, -, -, -, hAH, -, -, hrCr⟩ := K.node8 hP hrC
  have hrw : Read S.root ((S.Q ++ RC) ++ [.loan]) w :=
    hrCr.append (Read.cons_iff.mpr ⟨w, by simp [Value.childAt], .base rfl rfl⟩)
  unfold Value.WellFormed at hnwf
  obtain ⟨-, -, hwfw, hty⟩ := hnwf
  have hty' : BC.Subtype D Δ.toBC Γh ΑC w.toBC (.mutLoan (BC.LftVar.ofOpt β) τf) := by
    simpa only [HasType, BC.LftVar.monadLift_eq_ofOpt] using hty
  have hAHw : w.AnchorsHidden := by simpa [Value.AnchorsHidden] using hAH
  rcases hspw.seesOrDropA hD hun hwfw hAHw (BC.Ctx.Le.refl Γh) with hsew | hfd | had
  · obtain ⟨τf'', h_a, hw'', hcomp'', hv'', hns'', hhid'', hre⟩ := hprod hsew
    have hcc : BC.Subtype D Δ.toBC Γh ΑC w.toBC (.mutLoan (BC.LftVar.ofOpt β) τf'') :=
      BC.SubtypeM.trans hty' (BC.SubtypeM.mutLoan (α := β) (β := β)
        (by rw [BC.LftVar.monadLift_eq_ofOpt]) (by rw [BC.LftVar.monadLift_eq_ofOpt]) BC.LftLe.refl
        h_a)
    obtain ⟨out, hwAll, hneu⟩ := Env.actArlRetargetK_m394B K hP hrC h_a
      hcc hw'' hcomp'' hv'' hre
    obtain ⟨-, hs', hrel'⟩ := hneu.1.realStep hs
    have hctx' : Env.hctx Γ (Ω.update i out) = Γh :=
      Env.hctx_congr (fun z => by rw [hrel'.2.1]) (fun z => by rw [hrel'.2.2.1])
    have hb' : (Ω.update i out).bindings[i]? = some (.named S.x, out) := by
      rw [Env.bindings_update Ω i out S.hget]
      have hi : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp S.hget).1
      simp [hi]
    have hi' : i < (Ω.update i out).curFrame.bindings.length := by
      rw [Env.curFrame_bindings_length_update]
      exact S.hcur
    have hsp' : out.FoldedSpineAlong ((S.Q ++ RC) ++ .loan :: Rw) :=
      Value.FoldedSpineAlong.sameChildren_m97D hwAll hrCr
        (fun Y hY => by
          cases Y with
          | nil => trivial
          | cons e Y =>
              cases e with
              | loan => simpa [Value.FoldedSpineAlong] using hY
              | var | deref | bot | cycle | field | ifThenElse =>
                  simp [Value.FoldedSpineAlong] at hY)
        (hPeq ▸ hspP)
    have hdrop' : Value.ActDropAt_m382B D Δ (Env.hctx Γ (Ω.update i out))
        (Env.hctx Γ (Ω.update i out)) out (S.Q ++ RC) Rw u a := by
      rw [hctx']
      exact ⟨_, w, .mutLoan (BC.LftVar.ofOpt β) τf'', π, Γh, ΑC, hwAll.readback,
        .inl ⟨α, τp, τc, β, τf'', rfl, rfl⟩, hspw, BC.Ctx.Le.refl Γh, BC.Ctx.Le.refl Γh, hcc, hsew,
        hns'', hhid''⟩
    exact Env.StepLtA_m375B.afterNeutral hs (.single hneu)
      (ih _ hs' i S.x out (S.Q ++ RC) Rw a u hi' hb' (by rw [hrel'.2.1]; exact ha) hsp' hun
        hlen hdrop')
  · exact Env.FoldDropIH_m394B.at ihF hs S.hcur S.hget ha hspP hun hrw (by rw [hPeq]; simp) hlen.le
      (BC.Ctx.Le.refl _) hfd
  · obtain ⟨Q₁, R₂, hR₂, had'⟩ := had.toAt_m382B
    have hd := had'.append_m382B hrw
    subst hR₂
    refine ih Ω hs i S.x S.root _ R₂ a u S.hcur S.hget ha ?_ hun ?_ hd
    · rw [hPeq] at hspP
      simpa using hspP
    · simp only [List.length_append, List.length_cons] at hlen
      omega


/-- The data of a nested ARL of an activated site's content: its stored content check at its own
    index, its future well formed and valid, its view well formed. -/
theorem Env.actArlNodeK_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {RC : PathElems} {α β : Option Lifetime} {τp τc τf : BC.Ty} {w : Value}
    (hP : S.fld.LoanSpineAlong false RC) (hrC : Read S.fld RC (.activatedResLoan α τp τc β τf w)) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) S.ΑV S.fld RC) w.toBC
        (.mutLoan (BC.LftVar.ofOpt β) τf) ∧
      τf.WellFormed D Δ.toBC ∧ τf.ValidLifetimes (Env.hctx Γ Ω) ∧
      (BC.Ty.resLoan α τp τc β τf).WellFormed D Δ.toBC := by
  obtain ⟨hnwf, halN, -, -, -, -, -, -⟩ := K.node8 hP hrC
  unfold Value.WellFormed at hnwf
  obtain ⟨-, hhdr, -, hty⟩ := hnwf
  obtain ⟨-, -, -, -, hfw, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hhdr
  obtain ⟨-, -, -, -, -, hfv⟩ := halN
  exact ⟨by simpa only [HasType, BC.LftVar.monadLift_eq_ofOpt] using hty, hfw, hfv, hhdr⟩


/-- **The `⊥` row's ARL stop, by G1b-INT** (proved from `Env.G1bForgetOpen_m382B`, the cover of
    shorter activated drops and the fold drops through activated content): at a `⊥` state of the
    descent at an activated site (node `N`, forgettable at `false`), the first stop below `N` an
    ARL `C` (no indirection crossed, so `C`'s target is dead and its future forgettable at
    `false`): S1;S2 at `C` (`Env.actArlS1S2K_m394B`), the outer content re-checked by the
    descent's rebuild at `N` fed `N`'s view with `C`'s header retargeted (still forgettable at
    `false`: `BC.Forgettable.replaceMono_m382B`, `BC.Forgettable.resLoanF_m382B`). -/
theorem Env.actBotStopArlK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {P : PathElems} {a : Lifetime} {u : Value} {m : Nat}
    (hG : Env.G1bForgetOpen_m382B D Δ.toBC) (ih : Env.ActDropIH_m382B D Δ Γ m)
    (ihF : Env.FoldDropIH_m394B D Δ Γ m)
    (ha : a ∈ Ω.hidden) (hspP : S.root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hm : ∀ R', P = S.Q ++ R' → R'.length ≤ m)
    {R : PathElems} {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D}
    {τ_b : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S
      P a u R R' N Rrest π (.bot τ_b) Αn Γw)
    {R₂ Rrest₂ : PathElems} {P₂ : BC.PathElems} {π₂ : List HStep_m61D}
    {α β : Option Lifetime} {τp τc τf : BC.Ty} {w : Value}
    (hRr : Rrest = R₂ ++ Rrest₂) (hs₂ : N.SLPathFP R₂ P₂)
    (hrC : Read N R₂ (.activatedResLoan α τp τc β τf w)) (hd : BC.PathElem.deref ∉ P₂)
    (hspC : SpineToA_m363I (.activatedResLoan α τp τc β τf w) Rrest₂ π₂ u) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  obtain ⟨hpath, hread, hP, -, hsub, hreb, -, -, -, -, -, -⟩ := hst
  have hpath' : S.fld.SLPathB_m82A b R R' := hpath
  cases hspC with
  | nil => exact hun.elim
  | @arl _ _ _ _ _ _ _ Rw _ hspw =>
  have hsC : S.fld.SLPathB_m82A b (R ++ R₂) (R' ++ P₂) := hpath'.append_m73D hread hs₂
  have hrCf : Read S.fld (R ++ R₂) (.activatedResLoan α τp τc β τf w) := hread.append hrC
  have hPeq : P = (S.Q ++ (R ++ R₂)) ++ .loan :: Rw := by
    rw [hP, hRr]
    simp
  have hlen : Rw.length < m := by
    have h1 := hm (R ++ R₂ ++ .loan :: Rw) (by rw [hPeq]; simp)
    simp only [List.length_append, List.length_cons] at h1
    omega
  obtain ⟨-, hfw, -, hwC⟩ := Env.actArlNodeK_m394B K hsC.loanSpine hrCf
  have hLN := hpath'.read_toBC hread
  have hwN : N.toBC.WellFormed D Δ.toBC := hLN.wellFormed
    S.hfwf
  obtain ⟨hfN, hcA, hAwf⟩ := BC.SubtypeTF.bot_premises hD hwN hsub
  have hLC := hs₂.read_toBC hrC
  obtain ⟨Α'', hfC, hcb⟩ := BC.Forgettable.replaceMonoAt_m389B hD hLC hd hwN hfN
  have hwC' : (Value.activatedResLoan α τp τc β τf w).toBC.WellFormed D Δ.toBC :=
    hLC.wellFormed hwN
  have hh := hfC.forgetHead hD hwC'
  simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
  obtain ⟨-, hside, hff, -⟩ := hh
  have hβd : BC.LftDead Γh β := by
    rcases hside with h | h
    · cases h
    · exact h
  refine Env.actArlS1S2K_m394B hs K ih ihF ha hspP hun hsC.loanSpine hrCf
    hspw hPeq hlen fun hsew => ?_
  obtain ⟨τf'', h_a, hfg, hw'', hcomp'', hv'', hns'', hhid''⟩ :=
    hG Γh _ Α'' β τf π₂ a hfw (fun hdd => not_dead_hidden_m74D ha hdd) hβd hff
  obtain ⟨hwC'', hcC⟩ := BC.resLoan_retarget_wf_m382B hwC hw'' hcomp''
  refine ⟨τf'', h_a, hw'', hcomp'', hv'', hns'', hhid'', fun c' hwP => ?_⟩
  have hrep := hsC.write_toBC hrCf hwP
  obtain ⟨N', hrN', hrf'⟩ := BC.Ty.LoanReplaceB_m82A.split_m69D hLN hLC hrep
  have hfN' : BC.Forgettable D Δ.toBC Γh Αn false N' :=
    hcb _ _ hrN' (by
      simp only [Value.toBC] at hfC ⊢
      exact BC.Forgettable.resLoanFAt_m389B hD hwC (fun _ => hfg) hfC)
  obtain ⟨-, hcN'⟩ := BC.Ty.LoanReplaceFP.wf_m348A hrN' hwN
    (by simpa only [Value.toBC] using hwC'') (by simpa only [Value.toBC] using hcC)
  have hsub' : BC.SubtypeTF D Δ.toBC Γh Αn N' (.bot τ_b) :=
    .bot rfl rfl hfN' (hcA.trans hcN') hAwf
  exact (hreb N' c'.toBC hrf' hsub').toSubtype


/-- **The Dead-Right mode meeting an ARL, by G1b-INT** (proved from `Env.G1bForgetOpen_m382B`, the
    cover of shorter activated drops and the fold drops through activated content): the mode's
    node `V = ARL(…)` is forgettable at `false` (its target dead, its future forgettable at
    `false`); S1;S2 at `V`, the outer content re-checked by the mode's rebuild (the retargeted
    header is forgettable, well formed and of the same shape). -/
theorem Env.actDrArlK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {P : PathElems} {a : Lifetime} {u : Value} {m : Nat}
    (hG : Env.G1bForgetOpen_m382B D Δ.toBC) (ih : Env.ActDropIH_m382B D Δ Γ m)
    (ihF : Env.FoldDropIH_m394B D Δ Γ m)
    (ha : a ∈ Ω.hidden) (hspP : S.root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hm : ∀ R', P = S.Q ++ R' → R'.length ≤ m) :
    Env.ActDrArlOpen_m382B D Δ Γ Ω i S P u b := by
  intro t V R R' Α' Rrest π hV hsp hP hmode
  obtain ⟨α, τp, τc, β, τf, w, rfl⟩ := hV
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  have hwV := hmode.wf
  obtain ⟨hpath, hread, -, hfV, -, hreb⟩ := hmode
  have hpath' : S.fld.SLPathB_m82A b R R' := hpath
  cases hsp with
  | nil => exact hun.elim
  | @arl _ _ _ _ _ _ _ Rw _ hspw =>
  have hPeq : P = (S.Q ++ R) ++ .loan :: Rw := by
    rw [hP]
    simp
  have hlen : Rw.length < m := by
    have h1 := hm (R ++ .loan :: Rw) (by rw [hPeq]; simp)
    simp only [List.length_append, List.length_cons] at h1
    omega
  obtain ⟨-, hfw, -, hwC⟩ := Env.actArlNodeK_m394B K hpath'.loanSpine hread
  have hh := hfV.forgetHead hD hwV
  simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
  obtain ⟨-, hside, hff, -⟩ := hh
  have hβd : BC.LftDead Γh β := by
    rcases hside with h | h
    · cases h
    · exact h
  refine Env.actArlS1S2K_m394B hs K ih ihF ha hspP hun hpath'.loanSpine
    hread hspw hPeq hlen fun hsew => ?_
  obtain ⟨τf'', h_a, hfg, hw'', hcomp'', hv'', hns'', hhid''⟩ :=
    hG Γh _ Α' β τf π a hfw (fun hdd => not_dead_hidden_m74D ha hdd) hβd hff
  obtain ⟨hwC'', -⟩ := BC.resLoan_retarget_wf_m382B hwC hw'' hcomp''
  refine ⟨τf'', h_a, hw'', hcomp'', hv'', hns'', hhid'', fun c' hwP => ?_⟩
  have hrep := hpath'.write_toBC hread hwP
  have hfV'' := BC.Forgettable.resLoanFAt_m389B hD hwC (fun _ => hfg)
    (by simpa only [Value.toBC] using hfV)
  exact (hreb _ _ hrep (by simpa only [Value.toBC] using hfV'')
    (by simpa only [Value.toBC] using hwC'') (by simp [Value.toBC, BC.Ty.shape])).toSubtype


/-- **G1b-INT at a nested ARL related by Subtype-ReservedLoan-Left** (proved from
    `Env.G1bLeftOpen_m382B`, the cover of shorter activated drops and the fold drops through
    activated content): S1;S2 at `M`, the outer content re-checked by the descent's rebuild
    through Subtype-ReservedLoan-Left at the retargeted future (same intermediate `e`). -/
theorem Env.actNodeLeftLK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {P : PathElems} {a : Lifetime} {u : Value} {m : Nat}
    (hL : Env.G1bLeftOpen_m382B D Δ.toBC) (ih : Env.ActDropIH_m382B D Δ Γ m)
    (ihF : Env.FoldDropIH_m394B D Δ Γ m)
    (ha : a ∈ Ω.hidden) (hspP : S.root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hm : ∀ R', P = S.Q ++ R' → R'.length ≤ m)
    {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
    {Αn : BC.LftSet} {Γw : BC.LftCtx} {α β : Option Lifetime} {τp τc τf : BC.Ty} {w : Value}
    {e : BC.Ty}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S
      P a u R R' (.activatedResLoan α τp τc β τf w) Rrest π t Αn Γw)
    (hpc : BC.Compat D τp τc) (hcf : BC.Compat D τc τf)
    (hce : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) τc e)
    (hce' : BC.Compat D τc e)
    (hF : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τp e))
    (hroot : Env.LeftRootL_m389B D Δ.toBC (Env.hctx Γ Ω) Αn β τf t)
    (hwp : τp.WellFormed D Δ.toBC) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  set Γh := Env.hctx Γ Ω
  obtain ⟨hpath, hread, hP, hsp, -, hreb, htw, htv, hle, -, hns, -⟩ := hst
  have hpath' : S.fld.SLPathB_m82A b R R' := hpath
  cases hsp with
  | nil => exact hun.elim
  | @arl _ _ _ _ _ _ _ Rw _ hspw =>
  have hPeq : P = (S.Q ++ R) ++ .loan :: Rw := by
    rw [hP]
    simp
  have hlen : Rw.length < m := by
    have h1 := hm (R ++ .loan :: Rw) (by rw [hPeq]; simp)
    simp only [List.length_append, List.length_cons] at h1
    omega
  obtain ⟨hty', hfw, -, -⟩ := Env.actArlNodeK_m394B K hpath'.loanSpine hread
  obtain ⟨hnwf, -, -, -, -, -, -, -⟩ :=
    K.node8 hpath'.loanSpine hread
  unfold Value.WellFormed at hnwf
  obtain ⟨-, -, hwfw, -⟩ := hnwf
  refine Env.actArlS1S2K_m394B hs K ih ihF ha hspP hun hpath'.loanSpine
    hread hspw hPeq hlen fun hsew => ?_
  obtain ⟨τf'', h_a, h_b, hw'', hcomp'', hv'', hns'', hhid''⟩ :=
    hL Γh _ Αn β τf w.toBC t π a (hwfw.weak hs.1.declsWf).toBCWF hfw htw htv hty' hroot hsew
      (fun h => hns (h.mono hle))
  refine ⟨τf'', h_a, hw'', hcomp'', hv'', hns'', hhid'', fun c' hwP => ?_⟩
  have hrep := hpath'.write_toBC hread hwP
  have hnode : BC.SubtypeTF D Δ.toBC Γh Αn (Value.activatedResLoan α τp τc β τf'' w).toBC t :=
    .resLoanLeft (α := α) (β := β) (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]) hpc
      (hcf.trans hcomp'')
      hce hce' hF
      (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using h_b) hwp
  exact (hreb _ _ hrep hnode).toSubtype


/-- **G1b-INT's step S1 at a nested activated reserved borrow** (proved; the ARB twin of
    `Env.actArlRetargetK_m394B`): an ARB `C = ARB(α, τ_p, β, τ_f, w)` at the loan-spine path `R` of
    an activated site's content retargeted to `ARB(α, τ''_p, β, τ_f, w)` — its CURRENT, which the
    walk enters — with (a) `τ_p ≤ τ''_p` at `filterLe β ΑC` and (S.fld) `w.toBC ≤ &β mut (τ_f | τ''_p)` at
    `C`'s own index `ΑC`: a REAL step of class `toBCRewrite`, neutral for V1's 7-key
    (`Value.sig7_hdrB_m375B`). -/
theorem Env.actArbRetargetK_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {R : PathElems} {α β : Option Lifetime} {τp τf τp'' : BC.Ty} {w : Value}
    (hP : S.fld.LoanSpineAlong false R) (hrC : Read S.fld R (.activatedResBorrow α τp β τf w))
    (ha : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) β
      (Value.alphaAt (Env.hctx Γ Ω) S.ΑV S.fld R)) τp τp'')
    (hcc : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) S.ΑV S.fld R) w.toBC
      (.mutBorrow (BC.LftVar.ofOpt β) τf τp''))
    (hp''w : τp''.WellFormed D Δ.toBC) (hcomp : BC.Compat D τp τp'')
    (hp''v : τp''.ValidLifetimes (Env.hctx Γ Ω))
    (hre : ∀ c', Write S.fld R (.activatedResBorrow α τp'' β τf w) c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (S.ΑK) c'.toBC S.τk) :
    ∃ out, Write S.root (S.Q ++ R) (.activatedResBorrow α τp'' β τf w) out ∧
      Env.NeutralA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω (Ω.update i out) := by
  set Γh := Env.hctx Γ Ω
  set ΑN := Value.alphaAt Γh S.ΑV S.fld R
  obtain ⟨hnwf, halN, -, -, -, -, hspAll, hrAll⟩ :=
    K.node8 hP hrC
  unfold Value.WellFormed at hnwf
  obtain ⟨hhdr, hwfc, -⟩ := hnwf
  obtain ⟨hpf, -, hwf', hαc, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hhdr
  have hu_wf : (Value.activatedResBorrow α τp'' β τf w).WellFormed D Δ Γh ΑN := by
    unfold Value.WellFormed
    refine ⟨BC.Ty.WellFormed.resBorrow_iff.mpr ⟨hcomp.symm.trans hpf, hp''w, hwf', hαc, hβc⟩,
      hwfc, ?_⟩
    simpa only [HasType, BC.LftVar.monadLift_eq_ofOpt] using hcc
  have hu_al : (Value.activatedResBorrow α τp'' β τf w).AllValidLifetimes Γh := by
    obtain ⟨hva, hvβ, hvc, -, hvf⟩ := halN
    unfold Value.AllValidLifetimes
    exact ⟨hva, hvβ, hvc, hp''v, hvf⟩
  have hleaf : Subtype D Δ Γh ΑN Ω.loanSet (.activatedResBorrow α τp β τf w)
      (.activatedResBorrow α τp'' β τf w) := by
    refine .activatedResBorrow rfl rfl ?_ (.refl rfl) ?_
    · exact BC.SubtypeM.resBorrow rfl rfl BC.LftLe.refl BC.LftLe.refl ha .refl
    · simpa only [BC.LftVar.monadLift_eq_ofOpt] using hcc
  have hanc : ∀ {Γa : BC.LftCtx},
      ((Value.activatedResBorrow α τp β τf w).AnchorsDead Γa →
        (Value.activatedResBorrow α τp'' β τf w).AnchorsDead Γa) ∧
      ((Value.activatedResBorrow α τp β τf w).AnchorsContained Γa →
        (Value.activatedResBorrow α τp'' β τf w).AnchorsContained Γa) :=
    fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩
  have hkept : (Value.activatedResBorrow α τp β τf w).ResKept
      (.activatedResBorrow α τp'' β τf w) :=
    fun r hr => by simpa [Value.resFalseLoans] using hr
  have hmb : Value.MbFoldBackLeK_m126D D Δ Γh (.activatedResBorrow α τp β τf w)
      (.activatedResBorrow α τp'' β τf w) := by
    refine (Value.MbFoldBack_m119D.same (fun e => ?_) (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he)).toK_m126D _
    cases e with
    | loan => rfl
    | var | deref | bot | cycle | field | ifThenElse => rfl
  exact K.rowN hP hrC hleaf hu_wf hu_al hanc hkept hmb hre (Value.sig7_hdrB_m375B α α β β τp τp'' τf τf w)
    (fun hN => by simpa only [Value.FFAR] using hN)

/-- **S1;S2 at a nested activated reserved borrow of an activated site** (proved; the ARB twin of
    `Env.actArlS1S2K_m394B`, the retarget on the ARB's current). -/
theorem Env.actArbS1S2K_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {P : PathElems} {a : Lifetime} {u : Value} {m : Nat} (ih : Env.ActDropIH_m382B D Δ Γ m)
    (ihF : Env.FoldDropIH_m394B D Δ Γ m)
    (ha : a ∈ Ω.hidden) (hspP : S.root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    {RC Rw : PathElems} {π : List HStep_m61D} {α β : Option Lifetime} {τp τf : BC.Ty}
    {w : Value} (hP : S.fld.LoanSpineAlong false RC)
    (hrC : Read S.fld RC (.activatedResBorrow α τp β τf w))
    (hspw : SpineToA_m363I w Rw π u) (hPeq : P = (S.Q ++ RC) ++ .loan :: Rw)
    (hlen : Rw.length < m)
    (hprod : Sees_m61D D (Env.hctx Γ Ω) w.toBC π (some a) →
      ∃ τp'', BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) β
          (Value.alphaAt (Env.hctx Γ Ω) S.ΑV S.fld RC)) τp τp'' ∧
        τp''.WellFormed D Δ.toBC ∧ BC.Compat D τp τp'' ∧ τp''.ValidLifetimes (Env.hctx Γ Ω) ∧
        ¬ Sees_m61D D (Env.hctx Γ Ω) (.mutBorrow (BC.LftVar.ofOpt β) τf τp'') π (some a) ∧
        HidAt_m61D D (Env.hctx Γ Ω) (.mutBorrow (BC.LftVar.ofOpt β) τf τp'') π ∧
        ∀ c', Write S.fld RC (.activatedResBorrow α τp'' β τf w) c' →
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (S.ΑK) c'.toBC S.τk) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑC := Value.alphaAt Γh S.ΑV S.fld RC
  obtain ⟨hnwf, -, -, -, hAH, -, -, hrCr⟩ := K.node8 hP hrC
  have hrw : Read S.root ((S.Q ++ RC) ++ [.loan]) w :=
    hrCr.append (Read.cons_iff.mpr ⟨w, by simp [Value.childAt], .base rfl rfl⟩)
  unfold Value.WellFormed at hnwf
  obtain ⟨-, hwfw, hty⟩ := hnwf
  have hty' : BC.Subtype D Δ.toBC Γh ΑC w.toBC (.mutBorrow (BC.LftVar.ofOpt β) τf τp) := by
    simpa only [HasType, BC.LftVar.monadLift_eq_ofOpt] using hty
  have hAHw : w.AnchorsHidden := by simpa [Value.AnchorsHidden] using hAH
  rcases hspw.seesOrDropA hD hun hwfw hAHw (BC.Ctx.Le.refl Γh) with hsew | hfd | had
  · obtain ⟨τp'', h_a, hw'', hcomp'', hv'', hns'', hhid'', hre⟩ := hprod hsew
    have hcc : BC.Subtype D Δ.toBC Γh ΑC w.toBC (.mutBorrow (BC.LftVar.ofOpt β) τf τp'') :=
      BC.SubtypeM.trans hty' (BC.SubtypeM.mutBorrow (α := β) (β := β)
        (by rw [BC.LftVar.monadLift_eq_ofOpt]) (by rw [BC.LftVar.monadLift_eq_ofOpt]) BC.LftLe.refl
        .refl h_a)
    obtain ⟨out, hwAll, hneu⟩ := Env.actArbRetargetK_m394B K hP hrC h_a
      hcc hw'' hcomp'' hv'' hre
    obtain ⟨-, hs', hrel'⟩ := hneu.1.realStep hs
    have hctx' : Env.hctx Γ (Ω.update i out) = Γh :=
      Env.hctx_congr (fun z => by rw [hrel'.2.1]) (fun z => by rw [hrel'.2.2.1])
    have hb' : (Ω.update i out).bindings[i]? = some (.named S.x, out) := by
      rw [Env.bindings_update Ω i out S.hget]
      have hi : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp S.hget).1
      simp [hi]
    have hi' : i < (Ω.update i out).curFrame.bindings.length := by
      rw [Env.curFrame_bindings_length_update]
      exact S.hcur
    have hsp' : out.FoldedSpineAlong ((S.Q ++ RC) ++ .loan :: Rw) :=
      Value.FoldedSpineAlong.sameChildren_m97D hwAll hrCr
        (fun Y hY => by
          cases Y with
          | nil => trivial
          | cons e Y =>
              cases e with
              | loan => simpa [Value.FoldedSpineAlong] using hY
              | var | deref | bot | cycle | field | ifThenElse =>
                  simp [Value.FoldedSpineAlong] at hY)
        (hPeq ▸ hspP)
    have hdrop' : Value.ActDropAt_m382B D Δ (Env.hctx Γ (Ω.update i out))
        (Env.hctx Γ (Ω.update i out)) out (S.Q ++ RC) Rw u a := by
      rw [hctx']
      exact ⟨_, w, .mutBorrow (BC.LftVar.ofOpt β) τf τp'', π, Γh, ΑC, hwAll.readback,
        .inr ⟨α, τp'', β, τf, rfl, rfl⟩, hspw, BC.Ctx.Le.refl Γh, BC.Ctx.Le.refl Γh, hcc, hsew,
        hns'', hhid''⟩
    exact Env.StepLtA_m375B.afterNeutral hs (.single hneu)
      (ih _ hs' i S.x out (S.Q ++ RC) Rw a u hi' hb' (by rw [hrel'.2.1]; exact ha) hsp' hun
        hlen hdrop')
  · exact Env.FoldDropIH_m394B.at ihF hs S.hcur S.hget ha hspP hun hrw (by rw [hPeq]; simp) hlen.le
      (BC.Ctx.Le.refl _) hfd
  · obtain ⟨Q₁, R₂, hR₂, had'⟩ := had.toAt_m382B
    have hd := had'.append_m382B hrw
    subst hR₂
    refine ih Ω hs i S.x S.root _ R₂ a u S.hcur S.hget ha ?_ hun ?_ hd
    · rw [hPeq] at hspP
      simpa using hspP
    · simp only [List.length_append, List.length_cons] at hlen
      omega



/-- The data of a nested ARB of an activated site's content: its stored content check at its own
    index, its current well formed and valid. -/
theorem Env.actArbNodeK_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {RC : PathElems} {α β : Option Lifetime} {τp τf : BC.Ty} {w : Value}
    (hP : S.fld.LoanSpineAlong false RC) (hrC : Read S.fld RC (.activatedResBorrow α τp β τf w)) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) S.ΑV S.fld RC) w.toBC
        (.mutBorrow (BC.LftVar.ofOpt β) τf τp) ∧
      τp.WellFormed D Δ.toBC ∧ τp.ValidLifetimes (Env.hctx Γ Ω) := by
  obtain ⟨hnwf, halN, -, -, -, -, -, -⟩ := K.node8 hP hrC
  unfold Value.WellFormed at hnwf
  obtain ⟨hhdr, -, hty⟩ := hnwf
  obtain ⟨-, hwp, -, -, -⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hhdr
  obtain ⟨-, -, -, hvp, -⟩ := halN
  exact ⟨by simpa only [HasType, BC.LftVar.monadLift_eq_ofOpt] using hty, hwp, hvp⟩


/-- **The open rules at a nested ARB, by G1b-INT's ARB twin** (proved from the two ARB residues,
    the cover of shorter drops and the fold drops through activated content): Subtype-
    ReservedBorrow and -ReservedBorrow-Left at a nested ARB are S1;S2 (`Env.actArbS1S2K_m394B`),
    the outer content re-checked by the descent's rebuild through the same rule at the
    retargeted current. -/
theorem Env.actNodeBK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {P : PathElems} {a : Lifetime} {u : Value} {m : Nat}
    (hFB : Env.G1bFutureBOpen_m382B D Δ.toBC) (hLB : Env.G1bLeftBOpen_m382B D Δ.toBC)
    (ih : Env.ActDropIH_m382B D Δ Γ m)
    (ihF : Env.FoldDropIH_m394B D Δ Γ m)
    (ha : a ∈ Ω.hidden) (hspP : S.root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hm : ∀ R', P = S.Q ++ R' → R'.length ≤ m) :
    Env.ActNodeOpenB_m382B (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω
      i S P a u b := by
  intro R R' M Rrest π t Αn Γw _ _ hst hcase
  obtain ⟨α, τp, β, τf, w, rfl, hrule⟩ := hcase
  set Γh := Env.hctx Γ Ω
  obtain ⟨hpath, hread, hP, hsp, -, hreb, htw, htv, hle, -, hns, -⟩ := hst
  have hpath' : S.fld.SLPathB_m82A b R R' := hpath
  cases hsp with
  | nil => exact hun.elim
  | @arb _ _ _ _ _ _ Rw _ hspw =>
  have hPeq : P = (S.Q ++ R) ++ .loan :: Rw := by
    rw [hP]
    simp
  have hlen : Rw.length < m := by
    have h1 := hm (R ++ .loan :: Rw) (by rw [hPeq]; simp)
    simp only [List.length_append, List.length_cons] at h1
    omega
  obtain ⟨hty', hpw, -⟩ := Env.actArbNodeK_m394B K hpath'.loanSpine hread
  obtain ⟨hnwf, -, -, -, -, -, -, -⟩ :=
    K.node8 hpath'.loanSpine hread
  unfold Value.WellFormed at hnwf
  obtain ⟨-, hwfw, -⟩ := hnwf
  have hσw : w.toBC.WellFormed D Δ.toBC := (hwfw.weak hs.1.declsWf).toBCWF
  refine Env.actArbS1S2K_m394B hs K ih ihF ha hspP hun hpath'.loanSpine
    hread hspw hPeq hlen fun hsew => ?_
  rcases hrule with ⟨α', β', τ'p, τ'f, ht, hα, hβ, hp, hf, hwf⟩ | ⟨hd, -, hroot⟩
  · rw [ht] at htw htv
    obtain ⟨τp'', h_a, h_b, hw'', hcomp'', hv'', hns'', hhid''⟩ :=
      hFB Γh _ Αn α' β β' τf τp τ'p τ'f w.toBC π a hσw hpw
        (BC.Ty.WellFormed.resBorrow_iff.mp htw).2.1 (BC.Ty.ValidLifetimes_resBorrow.mp htv).2.2.1
        hty' hp hsew
        (fun h => hns (by
          rw [ht]
          simpa only [BC.LftVar.monadLift_eq_ofOpt] using h.mono hle))
    refine ⟨τp'', h_a, hw'', hcomp'', hv'', hns'', hhid'', fun c' hwP => ?_⟩
    have hrep := hpath'.write_toBC hread hwP
    have hnode : BC.SubtypeTF D Δ.toBC Γh Αn (Value.activatedResBorrow α τp'' β τf w).toBC t := by
      rw [ht]
      exact .resBorrow (by simp only [Value.toBC]) rfl hα hβ h_b hf hwf
    exact (hreb _ _ hrep hnode).toSubtype
  · obtain ⟨τp'', h_a, h_b, hw'', hcomp'', hv'', hns'', hhid''⟩ :=
      hLB Γh _ Αn β τf τp w.toBC t π a hσw hpw htw htv hty' hroot hsew (fun h => hns (h.mono hle))
    refine ⟨τp'', h_a, hw'', hcomp'', hv'', hns'', hhid'', fun c' hwP => ?_⟩
    have hrep := hpath'.write_toBC hread hwP
    have hnode : BC.SubtypeTF D Δ.toBC Γh Αn (Value.activatedResBorrow α τp'' β τf w).toBC t :=
      .resBorrowLeft (α := α) (β := β) (τ_p := τp'') (τ_f := τf)
        (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]) hd
        (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using h_b)
    exact (hreb _ _ hrep hnode).toSubtype


/-- **Subtype-Adt at a nested fold of activated content: the header retarget, then a shorter
    drop** (proved). At a descent state of an activated site whose node is a nested folded ADT
    `M = T₂⟨αs₂, τs₂⟩{ws}` related to the target `T₂⟨αs', τs'⟩` by Subtype-Adt (index-free
    premises): S1 retargets `M`'s header to `⟨αs', τs'⟩` — an order-neutral `toBCRewrite` step,
    the content re-checked by the descent's rebuild at `M.toBC := t` — and S2, by (V) at the
    retargeted node (whose view is the target, which does not see the subject), finds a fold drop
    of the subject below it (`hAF`, at the new state) or an activated drop with a rest shorter
    than the site's (`ih`). -/
theorem Env.actFoldS1S2K_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {P : PathElems} {a : Lifetime} {u : Value} {m : Nat} (ih : Env.ActDropIH_m382B D Δ Γ m)
    (ihF : Env.FoldDropIH_m394B D Δ Γ m)
    (ha : a ∈ Ω.hidden) (hspP : S.root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hm : ∀ R', P = S.Q ++ R' → R'.length ≤ m)
    {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems} {π : List HStep_m61D}
    {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {n₂ : Nat} {αs₂ αs' : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs' : List BC.Ty} {ws : List Value} {ηs₂ : List Lifetime} {φ₂ : Bool}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S
      P a u R R' (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂) Rrest π
      (.adt T₂ (αs'.map BC.LftVar.ofOpt) τs') Αn Γw)
    {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂)
    (hlenα : αs₂.length = αs'.length)
    (hα : ∀ j (hj : j < αs₂.length),
      BC.LftComp (Env.hctx Γ Ω) (T_d₂.lftVariance j) αs₂[j] (αs'[j]'(hlenα ▸ hj)))
    (hlenτ : τs₂.length = τs'.length)
    (hτ : ∀ j (hj : j < τs₂.length),
      BC.SubtypeVTF D Δ.toBC (Env.hctx Γ Ω) (T_d₂.tyVarVariance j) τs₂[j] (τs'[j]'(hlenτ ▸ hj)))
    (hcall : ∀ j (hj : j < τs₂.length), T_d₂.varIsCall j = true →
      BC.SubtypeMV D Δ.toBC (Env.hctx Γ Ω) .fnptr (T_d₂.tyVarVariance j) τs₂[j]
        (τs'[j]'(hlenτ ▸ hj)))
    (hwT' : ∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ.toBC τs'[j]) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  obtain ⟨hpath, hread, hP, hsp, -, hreb, -, htv, hle, -, hns, -⟩ := id hst
  have hpath' : S.fld.SLPathB_m82A b R R' := hpath
  have hread' : Read S.fld R (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂) := hread
  obtain ⟨hnwf, halN, -, -, hAH, -, -, hrAll⟩ :=
    K.node8 hpath'.loanSpine hread'
  obtain ⟨hvα, hvτ⟩ := BC.Ty.ValidLifetimes_adt.mp htv
  have hnwf₀ := hnwf
  obtain ⟨T_d, hT, -, -, hτs, -, -, -, hlenF, -, hty, -, hτwf⟩ := hnwf₀
  cases hT.unique hT₂
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some,
    forall_const] at hlenF hty
  have hwτ' : ∀ v ∈ τs', BC.Ty.WellFormed D Δ.toBC v := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact hwT' j hj
  have hwτj : ∀ j (hj : j < τs₂.length), BC.Ty.WellFormed D Δ.toBC τs₂[j] :=
    fun j hj => hτwf _ (List.getElem_mem hj)
  have hc : ∀ j (hj : j < τs₂.length), BC.Compat D τs₂[j] (τs'[j]'(hlenτ ▸ hj)) :=
    fun j hj => (hτ j hj).compat_m87D hD (hwτj j hj) (hwT' j (hlenτ ▸ hj))
  have hshape : τs₂.map BC.Ty.shape = τs'.map BC.Ty.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact (hτ j (by simpa using hj)).toSubtypeV.toShape
  have hok : BC.SubstWfOk D T_d₂ Δ.toBC τs₂ τs' :=
    ⟨hD, hτs.symm, hlenτ ▸ hτs.symm, fun v hv => (hτwf v hv).toL, fun v hv => (hwτ' v hv).toL,
      hshape, fun v hv => (hτwf v hv).closed, fun v hv => (hwτ' v hv).closed⟩
  have hfH : ∀ Α', ∀ j (hj : j < (T_d₂.fieldTypesExists n₂ αs₂ τs₂ (ηs₂.map some)).length)
      (hj' : j < (T_d₂.fieldTypesExists n₂ αs' τs' (ηs₂.map some)).length),
      BC.Subtype D Δ.toBC Γh Α' (T_d₂.fieldTypesExists n₂ αs₂ τs₂ (ηs₂.map some))[j]
        (T_d₂.fieldTypesExists n₂ αs' τs' (ηs₂.map some))[j] :=
    fun Α' j hj _ => BC.TypeDecl.fieldTypesExists_subtype (Α := Α') (γs := ηs₂.map some)
      (n := n₂) (hD.consistent hT₂) (hD.wfVarianceCond hT₂) (hD.wellFormedCtors hT₂)
      (hD.wfCall hT₂) hok hlenα hα hlenτ (fun j hj => by
        unfold BC.TypeDecl.adtMode
        split
        · exact hcall j hj ‹_›
        · exact (hτ j hj).toSubtypeV) hτwf hwτ' j hj
  obtain ⟨hxwf, hleaf⟩ := Value.foldedRetargetL_m75D hD hnwf hlenα.symm hlenτ hc
    (fun _ => (BC.SubtypeTF.adt rfl rfl hT₂ hlenα hα hlenτ hτ hcall hwT' hwτj).toSubtype) hwτ'
    (fun T_d hT' j hj hj' => by
      cases hT'.unique hT₂
      have hjo : j < (T_d₂.fieldTypesExists n₂ αs₂ τs₂ (ηs₂.map some)).length := hlenF ▸ hj
      exact BC.SubtypeM.trans (hty j hj hjo) (hfH _ j hjo hj'))
  have hnew : (Value.adt T₂ n₂ false (some (αs', θ₂)) τs' ws ηs₂ none φ₂).toBC =
      .adt T₂ (αs'.map BC.LftVar.ofOpt) τs' := Value.toBC_adtF_m87D
  have hxal : (Value.adt T₂ n₂ false (some (αs', θ₂)) τs' ws ηs₂ none φ₂).AllValidLifetimes Γh := by
    obtain ⟨-, -, h3, h4, h5⟩ := halN
    exact ⟨fun α hα => BC.LftValidV_ofOpt.mp (hvα _ (List.mem_map_of_mem hα)), hvτ, h3, h4, h5⟩
  /- S1 -/
  obtain ⟨out, hwAll, hneu⟩ := K.rowN hpath'.loanSpine hread'
    (hleaf Ω.loanSet) hxwf hxal
    (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    (Value.MbFoldBack_m119D.retarget_m119D.toK_m126D _)
    (fun c' hwP => (hreb _ c'.toBC (hpath'.write_toBC hread' hwP) (.refl hnew)).toSubtype)
    (Value.sig7_adtHdr_m392B _ _ _ _ _ _ _ _ _ _)
    (fun hN => ⟨Value.FFRoot.reheadVariance (φ := φ₂) (φ' := φ₂) hT₂ hok hlenα hα hlenτ
      (fun j hj => by
        unfold BC.TypeDecl.adtMode
        split
        · exact hcall j hj ‹_›
        · exact (hτ j hj).toSubtypeV) hτwf hwτ' hN.1, hN.2⟩)
  obtain ⟨-, hs', hrel'⟩ := hneu.1.realStep hs
  have hctx' : Env.hctx Γ (Ω.update i out) = Γh :=
    Env.hctx_congr (fun z => by rw [hrel'.2.1]) (fun z => by rw [hrel'.2.2.1])
  have hb' : (Ω.update i out).bindings[i]? = some (.named S.x, out) := by
    rw [Env.bindings_update Ω i out S.hget]
    have hi : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp S.hget).1
    simp [hi]
  have hi' : i < (Ω.update i out).curFrame.bindings.length := by
    rw [Env.curFrame_bindings_length_update]
    exact S.hcur
  have hPN : P = (S.Q ++ R) ++ Rrest := by
    rw [hP]
    simp
  have hsp' : out.FoldedSpineAlong P := by
    rw [hPN] at hspP ⊢
    exact Value.FoldedSpineAlong.sameChildren_m97D hwAll hrAll Value.adtFoldedSpine_m97D hspP
  have hrN' := hwAll.readback
  have hAH' : (Value.adt T₂ n₂ false (some (αs', θ₂)) τs' ws ηs₂ none φ₂).AnchorsHidden := by
    simpa [Value.AnchorsHidden] using hAH
  have hlenR : Rrest.length ≤ m := by
    have h := hm (R ++ Rrest) (by rw [hPN]; simp)
    simp only [List.length_append] at h
    omega
  have hspN : SpineToA_m363I (Value.adt T₂ n₂ false (some (αs', θ₂)) τs' ws ηs₂ none φ₂) Rrest π
      u := by
    cases hsp with
    | nil => exact (by simp [Value.LandNode_m62D] at hun : False).elim
    | adt hget' h => exact .adt hget' h
  /- S2: (V) at the retargeted node -/
  rcases hspN.seesOrDropA hD hun hxwf hAH' hle with hse' | hfd | had
  · exact (hns (hnew ▸ hse')).elim
  · refine Env.StepLtA_m375B.afterNeutral hs (.single hneu)
      (Env.FoldDropIH_m394B.at ihF hs' hi' hb' (by rw [hrel'.2.1]; exact ha) hsp' hun hrN' hPN hlenR
        (by rw [hctx']; exact hle) (by rw [hctx']; exact hfd))
  · obtain ⟨Q₁, R₂, hR₂, had'⟩ := had.toAt_m382B
    have hd := (had'.weak_m382B hle).append_m382B hrN'
    subst hR₂
    refine Env.StepLtA_m375B.afterNeutral hs (.single hneu)
      (ih _ hs' i S.x out ((S.Q ++ R) ++ Q₁) R₂ a u hi' hb' (by rw [hrel'.2.1]; exact ha)
        ?_ hun ?_ ?_)
    · rw [hPN] at hsp'
      simpa using hsp'
    · simp only [List.length_append, List.length_cons] at hlenR
      omega
    · rw [hctx']
      exact hd


/-- **The dispatch at a nested fold of activated content** (proved; round m87D's
    `Env.foldDispatch_m87D` at an activated site, for a type that is no structure). At a descent
    state whose node is a nested folded ADT with a header, by induction on the size of the
    target, the trans-free rule of `M.toBC ≤ t` is: Refl (impossible), Bot (the site's `⊥` row
    `hbot`), a Dead-Right rule (impossible: an ADT has no borrow shape), a target peel (smaller
    target), RightForget (at `∅` a peel; at a live `ρ` WRAP-V in the content,
    `Env.actWrapRowK_m394B`), Subtype-Adt (`Env.actFoldS1S2K_m394B`); the two structure round trips
    are impossible for a type that is no structure. -/
theorem Env.actFoldDispatchK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {P : PathElems} {a : Lifetime} {u : Value} {m : Nat} (ih : Env.ActDropIH_m382B D Δ Γ m)
    (ihF : Env.FoldDropIH_m394B D Δ Γ m)
    (ha : a ∈ Ω.hidden) (hspP : S.root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hm : ∀ R', P = S.Q ++ R' → R'.length ≤ m)
    (hbot : Env.ActBotRow_m379B D Δ Γ Ω i S P a u b)
    {T₂ : String} {n₂ : Nat} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty} {τs₂ : List BC.Ty}
    {ws : List Value} {ηs₂ : List Lifetime} {φ₂ : Bool} {Rrest : PathElems}
    {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂) (hns₂ : ¬ T_d₂.IsStruct_m87D) :
    ∀ (sz : Nat) (t : BC.Ty), sizeOf t = sz →
      ∀ (R : PathElems) (R' : BC.PathElems) (π : List HStep_m61D) (Αn : BC.LftSet)
        (Γw : BC.LftCtx),
        Env.DescStateG_m379B b false D Δ Γ Ω i S
          P a u R R' (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂) Rrest π t Αn Γw →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | _ sz ihsz =>
  intro t hsz R R' π Αn Γw hst
  have ihT : ∀ t', sizeOf t' < sizeOf t → ∀ (R : PathElems) (R' : BC.PathElems)
      (π : List HStep_m61D) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescStateG_m379B b false D Δ Γ Ω i S
        P a u R R' (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂) Rrest π t' Αn Γw →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω :=
    fun t' hlt => ihsz (sizeOf t') (hsz ▸ hlt) t' rfl
  have hN : (Value.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂).toBC =
      .adt T₂ (αs₂.map BC.LftVar.ofOpt) τs₂ := Value.toBC_adtF_m87D
  have hnr : ¬ (Value.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂).HoldsLiveRes := by
    simp only [Value.HoldsLiveRes, not_false_eq_true]
  obtain ⟨hpath, hread, hP, hsp, hsub, hreb, htw, htv, hle, hse, hns, -⟩ := id hst
  have hstB := hst
  rw [hN] at hsub
  cases hsub with
  | refl he => exact (Env.descReflG_m379B hstB (hN.trans he)).elim
  | bot h0 he hf hc hwb =>
      subst he h0
      exact hbot R R' _ Rrest π _ Αn Γw hst hnr (by rw [hN]; exact hf) (by rw [hN]; exact hc) hwb
  | mutBorrowDeadRight _ _ _ _ hc =>
      have hsh := hc.toShape
      simp [BC.Ty.shape] at hsh
  | shrBorrowDeadRight _ _ _ hc =>
      have hsh := hc.toShape
      simp [BC.Ty.shape] at hsh
  | @mutLoanRight _ _ _ _ α _ τ' he₀ he hsub' =>
      subst he₀ he
      exact ihT τ' (by simp only [BC.Ty.mutLoan.sizeOf_spec]; omega) R R' π Αn
        (Γw.killOpt α)
        (hstB.peel (by rw [hN]; exact hsub') (fun w hw => .mutLoanRight rfl rfl hw)
          (BC.Ty.WellFormed.mutLoan_iff.mp htw).1
          (BC.Ty.ValidLifetimes_mutLoan.mp htv).2 (hle.trans (BC.Ctx.Le.kill_self Γw α))
          (hse.mono (BC.Ctx.Le.kill_self Γw α))
          (fun ⟨Γe, τe, hw, hd⟩ =>
            hns ⟨Γe, τe, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt α) hw, hd⟩)
          (fun h => by cases h))
  | @shrLoanRight _ _ _ _ α _ τ' he₀ he hsub' =>
      subst he₀ he
      exact ihT τ' (by simp only [BC.Ty.shrLoan.sizeOf_spec]; omega) R R' π
        (insert α Αn) Γw
        (hstB.peel (by rw [hN]; exact hsub') (fun w hw => .shrLoanRight rfl rfl hw)
          (BC.Ty.WellFormed.shrLoan_iff.mp htw).1
          (BC.Ty.ValidLifetimes_shrLoan.mp htv).2 hle hse
          (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .shrLoanL hw, hd⟩)
          (fun h => by cases h))
  | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f he hd hpc hcf hsub' hwp hwc =>
      subst he
      obtain ⟨-, -, -, -, hwf', -, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp htw
      obtain ⟨-, hβv, -, -, hfv⟩ := BC.Ty.ValidLifetimes_resLoan.mp htv
      have hα := sizeOf_opt_pos_m73D (α >>= fun x => pure (BC.LftVar.free x))
      refine ihT _ (by simp only [BC.Ty.mutLoan.sizeOf_spec, BC.Ty.resLoan.sizeOf_spec]; omega)
        R R' π Αn Γw (hstB.peel (by rw [hN]; exact hsub')
          (fun w hw => .resLoanRight rfl hd hpc hcf hw hwp hwc)
          (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwf', hβc⟩)
          (BC.Ty.ValidLifetimes_mutLoan.mpr ⟨hβv, hfv⟩) hle hse (fun hs' => ?_)
          (fun h => by cases h))
      obtain ⟨Γe, τe, hw, hd'⟩ := hs'
      cases hw with
      | nil => exact hns ⟨_, _, .nil, hd'⟩
      | mutLoanL he hk => exact hns ⟨Γe, τe, .resLoanF he hk, hd'⟩
  | @resBorrowRight _ _ _ _ α β τ_p τ_f he hsub' hwf =>
      subst he
      obtain ⟨hpf, hwp, hwf', -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp htw
      obtain ⟨-, hβv, hpv, hfv⟩ := BC.Ty.ValidLifetimes_resBorrow.mp htv
      have hα := sizeOf_opt_pos_m73D (α >>= fun x => pure (BC.LftVar.free x))
      refine ihT _ (by simp only [BC.Ty.mutBorrow.sizeOf_spec, BC.Ty.resBorrow.sizeOf_spec]; omega)
        R R' π Αn Γw (hstB.peel (by rw [hN]; exact hsub')
          (fun w hw => .resBorrowRight rfl hw hwf)
          (BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨BC.Compat.symm hpf, hwf', hwp, hβc⟩)
          (BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨hβv, hfv, hpv⟩) hle hse (fun hs' => ?_)
          (fun h => by cases h))
      obtain ⟨Γe, τe, hw, hd⟩ := hs'
      cases hw with
      | nil => exact hns ⟨_, _, .nil, hd⟩
      | mutBorrow hk => exact hns ⟨Γe, τe, .resBorrow hk, hd⟩
  | @mutLoanRightForget _ _ _ _ α _ τ' he₀ he hkill hf =>
      subst he₀ he
      cases α with
      | none =>
          exact ihT τ' (by simp only [BC.Ty.mutLoan.sizeOf_spec]; omega) R R' π Αn
            (Γw.killOpt none)
            (hstB.peel (by rw [hN]; exact hkill) (fun w hw => .mutLoanRight rfl rfl hw)
              (BC.Ty.WellFormed.mutLoan_iff.mp htw).1
              (BC.Ty.ValidLifetimes_mutLoan.mp htv).2 (hle.trans (BC.Ctx.Le.kill_self Γw none))
              (hse.mono (BC.Ctx.Le.kill_self Γw none))
              (fun ⟨Γe, τe, hw, hd⟩ =>
                hns ⟨Γe, τe, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt none) hw, hd⟩)
              (fun h => by cases h))
      | some ρ =>
          have hρ : BC.LftLive (Env.hctx Γ Ω) ρ := by
            have hv := (BC.Ty.ValidLifetimes_mutLoan.mp htv).1
            rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt] at hv
            rcases hv with hv | hv
            · cases hv
            · exact hv
          have hpath' : S.fld.SLPathB_m82A b R R' := hpath
          exact Env.actWrapRowK_m394B hs K hpath' hread
            (by simp [Value.IsWrapA_m375B]) hρ (by rw [hN]; exact hkill) (by rw [hN]; exact hf)
            (fun w' σ' hr hw => hreb w' σ' hr (by rw [BC.LftVar.monadLift_eq_ofOpt]; exact hw))
  | @adt _ _ _ _ T T_d αs αs' τs τs' hv₀ hv₁ hd hlenα hα hlenτ hτ hcall hw' _ =>
      simp only [BC.Ty.adt.injEq] at hv₀
      obtain ⟨rfl, hαv, rfl⟩ := hv₀
      have hαs : αs₂ = αs :=
        List.map_injective_iff.mpr (fun x y hxy => BC.LftVar.ofOpt_inj.mp hxy) hαv
      subst hαs hv₁
      exact Env.actFoldS1S2K_m394B hs K ih ihF ha hspP hun hm hst hd hlenα
        hα hlenτ hτ hcall hw'
  | adtStruct _ hv₀ _ hd _ hone hex =>
      simp only [BC.Ty.adt.injEq] at hv₀
      obtain ⟨rfl, -, -⟩ := hv₀
      cases hd.unique hT₂
      exact (hns₂ ⟨hone, hex⟩).elim
  | adtStructAdt _ hv₀ _ hd hone hex =>
      simp only [BC.Ty.adt.injEq] at hv₀
      obtain ⟨rfl, -, -⟩ := hv₀
      cases hd.unique hT₂
      exact (hns₂ ⟨hone, hex⟩).elim
  | adtVariants hv₀ _ _ hd hone hex =>
      simp only [BC.Ty.adt.injEq] at hv₀
      obtain ⟨rfl, -, -⟩ := hv₀
      cases hd.unique hT₂
      exact (hns₂ ⟨hone, hex⟩).elim
  | _ => contradiction


/-- **WRAP-C at an activated site, below the `⊥` node without an indirection** (proved; round
    m382B's `Env.actBotRowCK_m394B` with `C`'s forgettability index-free at `inside = false` only:
    the segment `Pm` from the `⊥` node to `C` crosses no `.deref`, so `C`'s view is forgettable at
    `inside = false`). -/
theorem Env.actBotRowCFK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {R₁ Rm : PathElems} {P₁ Pm : BC.PathElems} {N C : Value} {A : BC.Ty} {Α' : BC.LftSet}
    (hs₁ : S.fld.SLPathB_m82A b R₁ P₁) (hrN : Read S.fld R₁ N)
    (hsm : N.SLPathFP Rm Pm) (hrC : Read N Rm C)
    (hnmb : ∀ (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c' : BC.Ty),
      Pm = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP N.toBC R₁' (.mutBorrow a p c'))
    (hd : BC.PathElem.deref ∉ Pm)
    (hCi : ∀ {Α : BC.LftSet}, C.toBC.WellFormed D Δ.toBC →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α false C.toBC →
      ∀ (Α'' : BC.LftSet), BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false C.toBC)
    (hCP : 0 < C.openNodesP_m79C) (hCA : 0 < C.openNodesA_m363I)
    (hj : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC (.bot A))
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceB_m82A b S.fld.toBC P₁ N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.bot A) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (S.ΑK) σ' S.τk) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  have hsC : S.fld.SLPathB_m82A b (R₁ ++ Rm) (P₁ ++ Pm) := hs₁.append_m73D hrN hsm
  have hrCf : Read S.fld (R₁ ++ Rm) C := hrN.append hrC
  obtain ⟨hnwf, halC, hHLC, hancC, -, hfwf, -, -⟩ :=
    K.node8 hsC.loanSpine hrCf
  have hLN := hs₁.read_toBC hrN
  have hwN : N.toBC.WellFormed D Δ.toBC := hLN.wellFormed hfwf
  have hLC := hsm.read_toBC hrC
  have hwC : C.toBC.WellFormed D Δ.toBC := hLC.wellFormed hwN
  obtain ⟨hfN, hcA, hAwf⟩ := BC.SubtypeTF.bot_premises hD hwN hj
  obtain ⟨Α'', hfC⟩ := hLC.forgettable_noDeref_m382B hD hd hwN hfN
  have hfC' : BC.Forgettable D Δ.toBC Γh
      (Value.alphaAt Γh S.ΑV S.fld (R₁ ++ Rm)) false C.toBC :=
    hCi hwC hfC _
  have hforg := Forgettable.of_toBC hD hnwf halC rfl hfC' hHLC hancC
  have hcompT : CompatType D C C.toBC := by
    unfold CompatType
    exact .refl
  have hxwf : (Value.bot (some C) C.toBC).WellFormed D Δ Γh
      (Value.alphaAt Γh S.ΑV S.fld (R₁ ++ Rm)) := by
    unfold Value.WellFormed
    exact ⟨hforg, hcompT, hnwf, hwC⟩
  refine K.rowW hsC.loanSpine hrCf
    (.bot rfl rfl (.refl rfl) hforg hcompT) hxwf (by simpa [Value.AllValidLifetimes] using halC)
    (fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead],
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    (Value.MbFoldBack_m119D.botWrap_m119D.toK_m126D _)
    (fun c' hwP => ?_) (fun hw hr hsp => hw.sig7Lt_wrapBot_m382B hr hsp hCP hCA) (fun hN => by simpa only [Value.FFAR] using hN)
  have hrep := hsC.write_toBC hrCf hwP
  have hbto : (Value.bot (some C) C.toBC).toBC = .bot C.toBC := by simp only [Value.toBC]
  rw [hbto] at hrep
  obtain ⟨N', hrN', hrf'⟩ := BC.Ty.LoanReplaceB_m82A.split_m69D hLN hLC hrep
  have hbw : (BC.Ty.bot C.toBC).WellFormed D Δ.toBC := BC.Ty.WellFormed.bot_iff.mpr hwC
  obtain ⟨-, hcN'⟩ := BC.Ty.LoanReplaceFP.wf_m348A hrN' hwN hbw (.symm (.bot rfl .refl))
  have hfN' : BC.Forgettable D Δ.toBC Γh Α' false N' :=
    BC.Forgettable.replace_m361I hD (fun _ _ => .bot rfl) hrN' hwN hnmb hfN
  have hsub : BC.SubtypeTF D Δ.toBC Γh Α' N' (.bot A) :=
    .bot rfl rfl hfN' (.trans hcA hcN') hAwf
  exact (hreb N' c'.toBC hrf' hsub).toSubtype


/-- **The `⊥` row's stop at a folded ADT of a non-structure type is WRAP-C** (proved): a folded
    enum's view has an index-free head (`BC.Forgettable.idxFreeHead_m101C`), and counts for round
    m79C's and the 7th count. -/
theorem Env.actBotStopEnumK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {P : PathElems} {a : Lifetime} {u : Value}
    {R : PathElems} {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D}
    {τ_b : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S
      P a u R R' N Rrest π (.bot τ_b) Αn Γw)
    {R₂ : PathElems} {P₂ : BC.PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} (hs₂ : N.SLPathFP R₂ P₂)
    (hrC : Read N R₂ (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    (hd' : BC.PathElem.deref ∉ P₂)
    (hne : ∀ T_d, D.HasTypeDecl T T_d → ¬ T_d.IsStruct_m87D) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hpath, hread, -, -, hsub, hreb, -⟩ := hst
  have hpath' : S.fld.SLPathB_m82A b R R' := hpath
  refine Env.actBotRowCFK_m394B hs K hpath' hread hs₂ hrC ?_ hd'
    (fun hw h Α'' => BC.Forgettable.idxFreeHead_m101C hD hw ?_ h Α'')
    (by simp [Value.openNodesP_m79C]) (by simp [Value.openNodesA_m363I]) hsub hreb
  · intro R₁' R₂' _ _ _ hPm
    subst hPm
    exact absurd (List.mem_append_right _ (List.mem_cons_self ..)) hd'
  · rw [Value.toBC_adtF_m87D]
    exact hne


/-- **UNFOLD-ERASE at an activated site** (proved; round m126D's `Env.unfoldErase_m126D` with the
    fold site replaced by an activated site, the step a `toBCRewrite` of the activated node): at a
    nested folded structure read on a loan path `R` of the content, if the content re-checks for
    every new node whose view is below `N`'s at `∅` (`hre`), the in-place unfold with VGE'd fields
    is a REAL step lowering V1's 7-key (the first four counts kept, the folded nodes one fewer). -/
theorem Env.actUnfoldEraseK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S) {R : PathElems}
    {R' : BC.PathElems} {T : String} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {ws : List Value} {φ : Bool} {T_d : BC.TypeDecl}
    (hpath : S.fld.SLPathB_m82A b R R')
    (hread : Read S.fld R (.adt T 0 false (some (αs, θ)) τs ws [] none φ))
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists 0 = [])
    (hre : ∀ (w : Value) (σ' : BC.Ty), BC.Ty.LoanReplaceB_m82A b S.fld.toBC R'
        (Value.adt T 0 false (some (αs, θ)) τs ws [] none φ).toBC w.toBC σ' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC
        (Value.adt T 0 false (some (αs, θ)) τs ws [] none φ).toBC →
      w.toBC.WellFormed D Δ.toBC →
      w.toBC.shape = (Value.adt T 0 false (some (αs, θ)) τs ws [] none φ).toBC.shape →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (S.ΑK) σ' S.τk) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  set N : Value := .adt T 0 false (some (αs, θ)) τs ws [] none φ
  have hP : S.fld.LoanSpineAlong false R := hpath.loanSpine
  obtain ⟨hNwf, hNal, hNhl, -⟩ := K.node8 hP hread
  set V := Value.alphaAt Γh S.ΑV S.fld R
  /- the node's declared layout -/
  have hNwf' := hNwf
  obtain ⟨T_d', hT', -, -, -, hn, -, -, hlen, -, hty, hvs, -⟩ := hNwf'
  cases hT'.unique hT
  have he : T_d.fieldTypesExists 0 αs τs (([] : List Lifetime).map some) =
      T_d.fieldTypes 0 αs τs := by
    rw [List.map_nil, show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
      BC.TypeDecl.fieldTypesExists_replicate_none]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlen hty
  rw [he] at hlen
  have hNw : N.toBC.WellFormed D Δ.toBC := (hNwf.weak hD).toBCWF
  have hco : N.toBC = .adt T (αs.map BC.LftVar.ofOpt) τs := Value.toBC_adtF_m87D
  have hNw' := hNw
  rw [hco] at hNw'
  obtain ⟨⟨T_d'', hT'', hα, harity⟩, -, -⟩ := BC.Ty.WellFormed.adt_iff.mp hNw'
  cases hT''.unique hT
  /- the fields: each realizes an erasure guided toward its declared field type -/
  have hfv : ∀ j (hj : j < ws.length) (hj' : j < (T_d.fieldTypes 0 αs τs).length),
      BC.Subtype D Δ.toBC Γh V ws[j].toBC (T_d.fieldTypes 0 αs τs)[j] := by
    intro j hj hj'
    have hj'' : j < (T_d.fieldTypesExists 0 αs τs (([] : List Lifetime).map some)).length := by
      rw [he]
      exact hj'
    have h0 := hty trivial j hj hj''
    simp only [he] at h0
    exact h0
  have hHLi : ∀ j (hj : j < ws.length), ws[j].HiddenLive Γh := fun j hj =>
    hNhl.sub_m123D fun η hη => by
      simp only [N, Value.hidden, List.mem_append]
      exact .inr (Values.hidden_mem_m123D hj hη)
  obtain ⟨ws', hl', hv, hl'', hle⟩ := Value.VGEReal_m123D.fields (Δ := Δ) (Γ := Γh) (W := V)
    (T_d.fieldTypes 0 αs τs) hlen fun j hj =>
      Value.vgeGuided_m123D hD (Values.WellFormed.get hvs j hj) (hHLi j hj)
        (hfv j hj (by omega))
  set u : Value := .adt T 0 true none τs ws' [] none false
  /- the new node is below the old one at `∅` (Subtype-Cons-Adt) -/
  have hdown : BC.Subtype D Δ.toBC Γh ∅ u.toBC N.toBC := by
    rw [hco]
    simp only [u, Value.toBC]
    exact .consAdtOld rfl rfl hT (by simpa using hα.symm) rfl (fun _ _ => BC.Compat.reflOld rfl)
      hn rfl hl'' hle harity.symm hex
  have hvN : Value.VGE_m123D D Δ Γh V N u := .unfold hl' ⟨T_d, hT, hex⟩ hv hdown
  have hwu : u.WellFormed D Δ Γh V := hvN.wf hD hNwf hNhl
  have hwuT : u.toBC.WellFormed D Δ.toBC := (hwu.weak hD).toBCWF
  have hshape : u.toBC.shape = N.toBC.shape := by
    rw [hco]
    simp only [u, Value.toBC, BC.Ty.shape]
  /- the decrease: the first four counts equal, the folded nodes one fewer -/
  have hsix := hvN.sixLe
  obtain ⟨-, -, -, -, hf5, -⟩ := Values.sixLe_m123D hl' fun j hj _ => (hv j hj).sixLe
  have hfold : u.foldedCnt_m81D < N.foldedCnt_m81D := by
    simp only [u, N, Value.foldedCnt_m81D, Bool.false_eq_true, if_false, if_true]
    omega
  exact K.rowA hP hread (hvN.subtype Ω.loanSet) hwu
    (hvN.valid hNal) (fun {Γa} => hvN.anchors Γa) hvN.resKept (hvN.riderK_m126D hD hNwf)
    (fun c' hwP => (hre u c'.toBC (hpath.write_toBC hread hwP) hdown hwuT hshape).toSubtype)
    (.inr ⟨hsix.openMb, .inr ⟨hsix.rlTrue, hsix.openP.le, hsix.open72.le, .inl hfold⟩⟩)
    hvN.ffar_m490B


/-- **A nested fold of a structure type in activated content** (proved; round m126D's
    `Env.hideNtUnc_m126D` at an activated site): whatever the rule of `M.toBC ≤ t`, UNFOLD-ERASE
    is a strict step — the new node is below `M` at `∅`, hence below `t` at the descent's index,
    and the descent's rebuild re-checks the content. -/
theorem Env.actFoldStructK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {P : PathElems} {a : Lifetime} {u : Value}
    {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
    {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S
      P a u R R' (.adt T n false hd τs vs ηs none φ) Rrest π t Αn Γw)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d) (hstr : T_d.IsStruct_m87D) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hone, hex⟩ := hstr
  obtain ⟨hpath, hread, -, -, hNt, hreb, -⟩ := hst
  have hpath' : S.fld.SLPathB_m82A b R R' := hpath
  obtain ⟨hnwf, -⟩ := K.node8 hpath'.loanSpine hread
  obtain ⟨T_d', hT', hcons, -, -, hn, -, hc2, -⟩ := hnwf
  cases hT'.unique hT
  obtain ⟨αs, θ, rfl⟩ : ∃ αs θ, hd = some (αs, θ) := by
    rcases hd with _ | ⟨αs, θ⟩
    · exact absurd (hcons.mpr rfl) (by simp)
    · exact ⟨αs, θ, rfl⟩
  obtain rfl : n = 0 := by omega
  obtain ⟨hηl, -⟩ := hc2 rfl
  rw [hex] at hηl
  obtain rfl : ηs = [] := List.eq_nil_of_length_eq_zero (by simpa using hηl)
  exact Env.actUnfoldEraseK_m394B hs K hpath' hread hT hex
    fun w σ' hrep hdown hww _ => hreb w.toBC σ' hrep (BC.Subtype.toTransFree hD hww
      (BC.SubtypeM.trans (hdown.mono_alpha (Finset.empty_subset _)) hNt.toSubtype))


/-- **The `⊥` row's stop at a folded structure is UNFOLD-ERASE** (proved; round m126D's
    `Env.botStructUnc_m126D` at an activated site): below the `⊥` node `N` (forgettable at
    `inside = false`) without an indirection, the folded structure `C` is unfolded in place with
    VGE'd fields; the new node is below `C` at `∅`, hence forgettable wherever `C` is
    (Forgettable-Subtype), so `N`'s view with `C` replaced is still forgettable along the
    `.deref`-free segment (`BC.Forgettable.replaceMono_m382B`) and below `⊥τ_b`: the descent's
    rebuild re-checks the content. -/
theorem Env.actBotStopStructK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {P : PathElems} {a : Lifetime} {u : Value}
    {R : PathElems} {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D}
    {τ_b : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S
      P a u R R' N Rrest π (.bot τ_b) Αn Γw)
    {R₂ : PathElems} {P₂ : BC.PathElems}
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} (hs₂ : N.SLPathFP R₂ P₂)
    (hrC : Read N R₂ (.adt T n false hd τs vs ηs none φ)) (hd' : BC.PathElem.deref ∉ P₂)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d) (hstr : T_d.IsStruct_m87D) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hone, hex⟩ := hstr
  obtain ⟨hpath, hread, -, -, hsub, hreb, -⟩ := hst
  have hpath' : S.fld.SLPathB_m82A b R R' := hpath
  have hsC : S.fld.SLPathB_m82A b (R ++ R₂) (R' ++ P₂) := hpath'.append_m73D hread hs₂
  have hrCf : Read S.fld (R ++ R₂) (.adt T n false hd τs vs ηs none φ) := hread.append hrC
  obtain ⟨hnwf, -, -, -, -, hfwf, -⟩ :=
    K.node8 hsC.loanSpine hrCf
  obtain ⟨T_d', hT', hcons, -, -, hn, -, hc2, -⟩ := hnwf
  cases hT'.unique hT
  obtain ⟨αs, θ, rfl⟩ : ∃ αs θ, hd = some (αs, θ) := by
    rcases hd with _ | ⟨αs, θ⟩
    · exact absurd (hcons.mpr rfl) (by simp)
    · exact ⟨αs, θ, rfl⟩
  obtain rfl : n = 0 := by omega
  obtain ⟨hηl, -⟩ := hc2 rfl
  rw [hex] at hηl
  obtain rfl : ηs = [] := List.eq_nil_of_length_eq_zero (by simpa using hηl)
  have hLN := hpath'.read_toBC hread
  have hwN : N.toBC.WellFormed D Δ.toBC := hLN.wellFormed hfwf
  have hLC := hs₂.read_toBC hrC
  obtain ⟨hfN, hcA, hAwf⟩ := BC.SubtypeTF.bot_premises hD hwN hsub
  refine Env.actUnfoldEraseK_m394B hs K hsC hrCf hT hex
    fun w σ' hrep hdown hww _ => ?_
  obtain ⟨N', hrN', hrf'⟩ := BC.Ty.LoanReplaceB_m82A.split_m69D hLN hLC hrep
  obtain ⟨-, hcN'⟩ := BC.Ty.LoanReplaceFP.wf_m348A hrN' hwN hww
    (BC.Compat.symm (hdown.toCompat hD hww))
  have hfN' : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N' :=
    BC.Forgettable.replaceMono_m382B hD hrN' hwN hd'
      (fun Α'' ins hFC => .subtype (hdown.mono_alpha (Finset.empty_subset _)) hFC) hfN
  exact hreb N' σ' hrf' (.bot rfl rfl hfN' (.trans hcA hcN') hAwf)


/-- **The `⊥` row's stop at a live reservation is D-RES in the content** (proved; round m102D's
    forgetting-mode leaf `Env.fgModeLeafB_m102D` at an activated site): below the `⊥` node `N`
    (forgettable at `inside = false`) without an indirection, the live reservation `C` is
    forgettable at `inside = false`, so both its lifetimes are dead and the activation guard holds
    at `∅`: `RL(true) ↦ RL(false)` is a `toBCRewrite` lowering `rlTrueCount`; the deactivated
    view (the future, under a dead loan when visible) is forgettable wherever `C`'s is, so `N`'s
    view with `C` replaced is still below `⊥τ_b` and the descent's rebuild re-checks the
    content. -/
theorem Env.actBotStopResK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {P : PathElems} {a : Lifetime} {u : Value}
    {R : PathElems} {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D}
    {τ_b : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S
      P a u R R' N Rrest π (.bot τ_b) Αn Γw)
    {R₂ : PathElems} {P₂ : BC.PathElems}
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    {τs_l : List BC.Ty} {v_c : Value} {vis : Bool} (hs₂ : N.SLPathFP R₂ P₂)
    (hrC : Read N R₂ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hd' : BC.PathElem.deref ∉ P₂) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  obtain ⟨hpath, hread, -, -, hsub, hreb, -⟩ := hst
  have hpath' : S.fld.SLPathB_m82A b R R' := hpath
  have hsC : S.fld.SLPathB_m82A b (R ++ R₂) (R' ++ P₂) := hpath'.append_m73D hread hs₂
  have hrCf : Read S.fld (R ++ R₂) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) :=
    hread.append hrC
  obtain ⟨hnwf, halC, hHLC, hancM, -, hfwf, -⟩ :=
    K.node8 hsC.loanSpine hrCf
  have hLN := hpath'.read_toBC hread
  have hwN : N.toBC.WellFormed D Δ.toBC := hLN.wellFormed hfwf
  have hLC := hs₂.read_toBC hrC
  have hwC : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC.WellFormed D Δ.toBC :=
    hLC.wellFormed hwN
  obtain ⟨hfN, hcA, hAwf⟩ := BC.SubtypeTF.bot_premises hD hwN hsub
  obtain ⟨Α'', hfC⟩ := hLC.forgettable_noDeref_m382B hD hd' hwN hfN
  /- the forgetting-mode leaf: both lifetimes dead, the guard at `∅` -/
  obtain ⟨hβ, hα, hsubc, hfc⟩ := Value.liveRes_forget_dead_m75D hD hnwf hfC
  have hw := hwC
  have hh := hfC.forgetHead hD hw
  simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh hw
  obtain ⟨-, -, hfF, -⟩ := hh
  obtain ⟨hpc, hpf, hwp, hwc, hwf, -, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw
  have hcf : (v_c.toBC).shape = (latestFuture τ_f τs_l).shape :=
    (BC.Compat.trans (BC.Compat.symm hpc) hpf).toShape
  have hM0 : (BC.Ty.mutBorrow none τ_p v_c.toBC).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, by simp [BC.LftVar.ClosedIn]⟩
  have hsub' : BC.Subtype D Δ.toBC (Γh.killOpt none) ∅ v_c.toBC τ_p := by
    rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)]
    rw [BC.LftCtx.kill_eq_of_dead hα] at hsubc
    exact hsubc
  have hfc' : BC.Forgettable D Δ.toBC Γh (BC.LftSet.filterLe Γh none ∅) true v_c.toBC := by
    rw [filterLe_eq_empty_of_dead_m78A hα] at hfc
    exact hfc
  have hfg : BC.Forgettable D Δ.toBC Γh ∅ false (.mutBorrow none τ_p v_c.toBC) :=
    .mutBorrow rfl hsub' hfc'
  /- the LLBCα leaf and the new node's well-formedness (round m70D's D-RES) -/
  have hnwf' := hnwf
  unfold Value.WellFormed at hnwf'
  obtain ⟨-, h₂, h₃, hvc, hct, hcpf, hseq, -, hvis, hwp', hwff, hws⟩ := hnwf'
  have hHLc : v_c.HiddenLive Γh := hHLC.sub_m123D fun η hη => by simpa [Value.hidden] using hη
  have hancC : v_c.AnchorsDead Γh := by simpa [Value.AnchorsDead] using hancM
  obtain ⟨ha₁, -, ha₃, ha₄, halc, ha₆, ha₇, ha₈⟩ := halC
  have hfcL : BC.Forgettable D Δ.toBC Γh ∅ true v_c.toBC → Forgettable D Δ Γh ∅ true v_c :=
    fun hb => (Forgettable.of_toBC hD hvc halc rfl hb.change_alpha_inside hHLc
      hancC).change_alpha_inside
  have hs0 : BC.Subtype D Δ.toBC Γh ∅ v_c.toBC v_c.toBC := (BC.SubtypeTF.refl rfl).toSubtype
  obtain ⟨hep, hfe⟩ := BC.Forgettable.mutBorrow_inv' hD hM0.toL hM0.closed hfg
  have hep' : BC.Subtype D Δ.toBC Γh ∅ v_c.toBC τ_p := hep
  have hxwf : (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).WellFormed D Δ Γh
      (Value.alphaAt Γh S.ΑV S.fld (R ++ R₂)) := by
    unfold Value.WellFormed
    exact ⟨BC.LftLe.deadLe (.emptyDead rfl), h₂, h₃, hvc, hct, hcpf, hseq,
      fun _ => ⟨(.emptyDead rfl), hs0.trans hep', hfcL (.subtype hs0 hfe.change_alpha_inside)⟩,
      hvis, hwp', hwff, hws⟩
  /- the deactivated view is forgettable wherever the live one is -/
  have hmono : ∀ (Α : BC.LftSet) (ins : Bool),
      BC.Forgettable D Δ.toBC Γh Α ins (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC →
      BC.Forgettable D Δ.toBC Γh Α ins
        (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).toBC := by
    intro Α ins hF
    have hh' := hF.forgetHead hD hwC
    simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh'
    obtain ⟨-, hcond, hfF', -⟩ := hh'
    cases vis with
    | true =>
        simp only [Value.toBC]
        exact .mutLoan rfl hfF' hcond
    | false =>
        simp only [Value.toBC]
        exact hfF'
  have hnw : (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).toBC.WellFormed D Δ.toBC ∧
      (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).toBC.shape =
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC.shape := by
    cases vis with
    | true =>
        simp only [Value.toBC, BC.Ty.shape]
        exact ⟨BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwf, hβc⟩, hcf.symm⟩
    | false =>
        simp only [Value.toBC, BC.Ty.shape]
        exact ⟨hwf, hcf.symm⟩
  obtain ⟨hnwT, hnsh⟩ := hnw
  refine K.rowA hsC.loanSpine hrCf
    (Subtype.resLoan_flip_of_activation_frf hD hs0 hM0.toL hM0.closed hfg hfcL hseq hvis) hxwf
    ⟨ha₁, BC.LftValid_none, ha₃, ha₄, halc, ha₆, ha₇, ha₈⟩
    (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by
      simp only [Value.resFalseLoans]
      exact List.mem_append_right _ (by simpa [Value.resFalseLoans] using hr))
    (Value.MbFoldBack_m119D.resFlip_m119D.toK_m126D _)
    (fun c' hwP => ?_) (.inr ⟨by simp [Value.openMbCount], .inl (by simp [Value.rlTrueCount])⟩)
    (fun hN => by simpa only [Value.FFAR] using hN)
  have hrep := hsC.write_toBC hrCf hwP
  obtain ⟨N', hrN', hrf'⟩ := BC.Ty.LoanReplaceB_m82A.split_m69D hLN hLC hrep
  obtain ⟨-, hcN'⟩ := BC.Ty.LoanReplaceFP.wf_m348A hrN' hwN hnwT
    (BC.Compat.ofShape hwC hnwT hnsh.symm)
  have hfN' : BC.Forgettable D Δ.toBC Γh Αn false N' :=
    BC.Forgettable.replaceMono_m382B hD hrN' hwN hd' hmono hfN
  exact (hreb N' c'.toBC hrf' (.bot rfl rfl hfN' (.trans hcA hcN') hAwf)).toSubtype


/-- The type declaration and the header of a folded content node (its well-formedness). -/
theorem Env.actFoldedNodeK_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S) {R : PathElems}
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} (hP : S.fld.LoanSpineAlong false R)
    (hr : Read S.fld R (.adt T n false hd τs vs ηs none φ)) :
    ∃ (T_d : BC.TypeDecl) (αs : List (Option Lifetime)) (θ : BC.Ty),
      D.HasTypeDecl T T_d ∧ hd = some (αs, θ) := by
  obtain ⟨hnwf, -⟩ := K.node8 hP hr
  obtain ⟨T_d, hT, hcons, -⟩ := hnwf
  rcases hd with _ | ⟨αs, θ⟩
  · exact absurd (hcons.mpr rfl) (by simp)
  · exact ⟨T_d, αs, θ, hT, rfl⟩


/-- **D-RES in the content of an activated site** (proved; round m392B's
    `Env.actBotStopResK_m394B` with the guard given): a live reservation `RL(true)` at a loan path
    of either kind of the content, its activation guard `v_c ≤ e` at `∅` with `&∅ mut (τ_p | e)`
    forgettable, and the content re-checked for the reservation's view replaced by the
    de-reserved one: `RL(true) ↦ RL(false)` is a REAL step of class `toBCRewrite` lowering V1's
    7-key (`rlTrueCount`). The LLBCα leaf is index-free. -/
theorem Env.actDResRowK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    {R : PathElems} {R' : BC.PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hpath : S.fld.SLPathB_m82A b R R')
    (hread : Read S.fld R (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hsC : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC e)
    (hwm : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e))
    (hcl : (BC.Ty.mutBorrow none τ_p e).Closed)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hre : ∀ σ', BC.Ty.LoanReplaceB_m82A b S.fld.toBC R'
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC
        (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).toBC σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (S.ΑK) σ' S.τk) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  obtain ⟨hnwf, halC, hHLC, hancM, -, -, -⟩ :=
    K.node8 hpath.loanSpine hread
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
      (Value.alphaAt Γh S.ΑV S.fld R) := by
    unfold Value.WellFormed
    exact ⟨BC.LftLe.deadLe (.emptyDead rfl), h₂, h₃, hvc, hct, hcpf, hseq,
      fun _ => ⟨(.emptyDead rfl), hsC.trans hep', hfcL (.subtype hsC hfe.change_alpha_inside)⟩,
      hvis, hwp', hwff, hws⟩
  refine K.rowA hpath.loanSpine hread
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


/-- **ACT-LIFT in the content of an activated site** (proved; round m121D's `Env.actLift_m121D`
    at an activated site, with the value-level content lift `Value.actLiftContentKept_m126D`): at
    a live reservation of the content related to the target by Subtype-ReservedLoan-Activate
    (the guard at ANY index), the node is rewritten into the non-dead members of the descent's
    index materialized as fresh visible shared loans around the de-reserved reservation with
    the relaxed content, one REAL step of class `toBCRewrite` lowering V1's 7-key
    (`openMbCount` not raised, `rlTrueCount` lowered). -/
theorem Env.actLiftK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty}
    {v_c : Value} {vis : Bool}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S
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
  have hpath' : S.fld.SLPathB_m82A b R R' := hpath
  have hread' : Read S.fld R (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) := hread
  set Γh := Env.hctx Γ Ω
  have hP : S.fld.LoanSpineAlong false R := hpath'.loanSpine
  obtain ⟨hNwf, hNal, hNhl, hNad, -, -, -, hrAll⟩ :=
    K.node8 hP hread'
  set V := Value.alphaAt Γh S.ΑV S.fld R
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
  have hl : Ω.lookup i = some S.root := by simp [Env.lookup, S.hget]
  have hNloans : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).loanSet ⊆ Ω.loanSet :=
    (EnvRead.base (π := ⟨i, S.Q ++ R⟩) hl hrAll).loanSet_subset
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
  refine K.rowA hP hread' hleaf hwwf hwal hancN hkeptN
    hrider (fun c' hwP => (hreb _ c'.toBC (hpath'.write_toBC hread' hwP) hXw).toSubtype) ?_
    (fun hN => (Value.FFAR.shrWrap_m490B L).mpr (by
      simp only [Value.FFAR] at hN ⊢
      exact hkeep.ffar _ hN))
  by_cases hlt : (Value.shrWrap_m117C L
      (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l)).openMbCount <
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).openMbCount
  · exact .inl hlt
  · exact .inr ⟨by omega, .inl hrlN⟩


/-- **The site inputs of the reservation mode at an activated site, either kind** (proved, from
    `congIn`): the content is well formed at the node's index; D-RES is `Env.actDResRowK_m394B`;
    the wrap is WRAP-V (`Env.actWrapRowK_m394B`); `act` is ACT-LIFT (`Env.actLiftK_m394B`). -/
theorem Env.actResRowsK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S) {P : PathElems}
    {a : Lifetime} {u : Value} {B : Nat}
    (hcong : Env.ResCongInG_m394B b
      (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i
      S P a u B) :
    Env.ResRowsG_m394B b (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ
      Γ Ω i S P a u B := by
  refine ⟨⟨_, K.fldWf⟩, fun R R' ℓ α₀ β₀ α β τ_p τ_f e τs_l v_c vis hpath hread hsC hwm hcl hf hre =>
      Env.actDResRowK_m394B hs K hpath hread hsC hwm hcl hf hre,
    fun R R' M Rrest π ρ τ' Αn hpath hread hnb _ hsp hself hρ hkill hf hreb =>
      Env.actWrapRowK_m394B hs K hpath hread (hsp.not_wrapA_m379B hnb hself)
        hρ hkill hf hreb,
    hcong,
    fun R R' Rrest π t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l e hst hrel hce hfg hcont _ =>
      Env.actLiftK_m394B hs K hst hrel hce hfg hcont⟩


/-- **Content entry at a live reservation of an activated site** (proved): at a congruence state of
    kind `(b, false)` (the subject inside the reservation's content `v_c`), the content's view
    reflects the subject (`hsee`: the content state of kind `(true, false)`), or a fold drop
    (`hfo`) or an activated drop at a site strictly inside the content (`ih`) drops it. -/
theorem Env.actContentEntryK_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S) {P : PathElems}
    {a : Lifetime} {u : Value} {m : Nat} {G : Prop}
    (hGs : Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω → G)
    (ih : Env.ActDropIH_m382B D Δ Γ m)
    (ihF : Env.FoldDropIH_m394B D Δ Γ m)
    (ha : a ∈ Ω.hidden) (hspP : S.root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hm : ∀ R', P = S.Q ++ R' → R'.length ≤ m)
    {R : PathElems} {R' : BC.PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool} {R₁ : PathElems}
    {π₁ : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S
      P a u R R' (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) (.loan :: R₁) (.res β :: π₁) t
      Αn Γw)
    (hsp : SpineToA_m363I v_c R₁ π₁ u)
    (hsee : Sees_m61D D Γw v_c.toBC π₁ (some a) → G) : G := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hpath, hread, hP, -, -, -, -, -, hle, -, -, -⟩ := id hst
  have hpath' : S.fld.SLPathB_m82A b R R' := hpath
  have hread' : Read S.fld R (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) := hread
  obtain ⟨hnwf, -, -, -, hAH, -, -, hrC⟩ :=
    K.node8 hpath'.loanSpine hread'
  unfold Value.WellFormed at hnwf
  obtain ⟨-, -, -, hcwf, -⟩ := hnwf
  have hAHc : v_c.AnchorsHidden := by simpa [Value.AnchorsHidden] using hAH
  have hP' : P = (S.Q ++ R) ++ .loan :: R₁ := by
    rw [hP]
    simp
  have hrw : Read S.root ((S.Q ++ R) ++ [.loan]) v_c :=
    hrC.append (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
  rcases hsp.seesOrDropA hD hun hcwf hAHc hle with hse | hfd | had
  · exact hsee hse
  · have hlenC : R₁.length ≤ m := by
      have h1 := hm (R ++ .loan :: R₁) (by rw [hP']; simp)
      simp only [List.length_append, List.length_cons] at h1
      omega
    exact hGs (Env.FoldDropIH_m394B.at ihF hs S.hcur S.hget ha hspP hun hrw (by rw [hP']; simp) hlenC hle hfd)
  · obtain ⟨Q₁, R₂, hR₂, had'⟩ := had.toAt_m382B
    have hd := (had'.append_m382B hrw).weak_m382B hle
    subst hR₂
    have hlen : R₂.length < m := by
      have h1 := hm (R ++ .loan :: (Q₁ ++ .loan :: R₂)) (by rw [hP']; simp)
      simp only [List.length_append, List.length_cons] at h1
      omega
    refine hGs (ih Ω hs i S.x S.root _ R₂ a u S.hcur S.hget ha ?_ hun hlen hd)
    rw [hP'] at hspP
    simpa using hspP


/-- **The descent inside reserved content at an activated site** (proved): every descent state of
    kind `(true, false)` at the activated site (rest at most `B`) gives a strict step of V1's
    order, given the cover of every activated drop of a rest shorter than `m` (`ih`), the fold
    drops through activated content (`hAF`), the BC residues of G1b-INT (`hres5`, a theorem:
    `Env.g1bResidues_m389B`), and the subject's path `P = S.Q ++ R'` with `R'` of length at
    most `m`. -/
theorem Env.actDescTrueK_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    (hres5 : Env.G1bResidues_m382B D Δ.toBC)
    {m : Nat} (ih : Env.ActDropIH_m382B D Δ Γ m) (ihF : Env.FoldDropIH_m394B D Δ Γ m)
    {R'₀ : PathElems} {a : Lifetime} {u : Value} (ha : a ∈ Ω.hidden)
    (hspP : S.root.FoldedSpineAlong (S.Q ++ R'₀)) (hun : u.LandNode_m62D a)
    (hle0 : R'₀.length ≤ m) (hrdP : Read S.root (S.Q ++ R'₀) u) :
    ∀ (B mm : Nat) (Rrest : PathElems), Rrest.length = mm → mm ≤ B → ∀ (sz : Nat) (t : BC.Ty),
      sizeOf t = sz →
      Env.DescIHG_m379B true false
        (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i
        S (S.Q ++ R'₀) a u Rrest t := by
  intro B
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hF, hG, hL, hFB, hLB⟩ := hres5
  set P := S.Q ++ R'₀
  have hm : ∀ R₂, P = S.Q ++ R₂ → R₂.length ≤ m := fun R₂ hR₂ => by
    rw [← List.append_cancel_left hR₂]
    exact hle0
  have hmem : (BC.Binder.named S.x, S.root) ∈ Ω.bindings := List.mem_of_getElem? S.hget
  have hwfu := Value.WellFormed.read_at_spine hrdP (hs.1.bindingsWf _ hmem) hspP
  /- the `⊥` row's stops, of kind `true` -/
  have hbsR : Env.ActBotStopOpen_m382B D Δ Γ Ω i S P a u true := by
    intro R R'' Nn Rrest π τ_b Αn Γw hst hnr hf R₂ Rrest₂ P₂ C π₂ hRr hs₂ hrC hd hspC hkind
    rcases hkind with ⟨α, τp, τc, β, τf, w, rfl⟩ | ⟨T, n, hdC, τs, vs, ηs, φ, rfl⟩ | hlive
    · exact Env.actBotStopArlK_m394B hs K hG ih ihF ha hspP hun hm hst hRr
        hs₂ hrC hd hspC
    · obtain ⟨hpath, hread, -⟩ := id hst
      have hpath' : S.fld.SLPathB_m82A true R R'' := hpath
      have hsC : S.fld.SLPathB_m82A true (R ++ R₂) (R'' ++ P₂) := hpath'.append_m73D hread hs₂
      obtain ⟨T_d, αs, θ, hT, rfl⟩ := Env.actFoldedNodeK_m394B K hsC.loanSpine
        (hread.append hrC)
      by_cases hstr : T_d.IsStruct_m87D
      · exact Env.actBotStopStructK_m394B hs K hst hs₂ hrC hd hT hstr
      · exact Env.actBotStopEnumK_m394B hs K hst hs₂ hrC hd
          (fun T_d' hT' => by cases hT'.unique hT; exact hstr)
    · obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, rfl⟩ :
          ∃ ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l,
            C = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l := by
        cases C with
        | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l =>
            cases res with
            | true => exact ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, rfl⟩
            | false => exact hlive.elim
        | _ => exact hlive.elim
      exact Env.actBotStopResK_m394B hs K hst hs₂ hrC hd
  have hbot : Env.ActBotRow_m379B D Δ Γ Ω i S P a u true :=
    Env.actBotRowOfK_m394B hs K ha hspP hun hbsR
  have hdrAct : Env.ActDrActRow_m379B D Δ Γ Ω i S P u true :=
    Env.actDrActRowOfK_m394B hs K
      (Env.actDrArlK_m394B hs K hG ih ihF ha hspP hun hm)
  have hk := Env.actHooksK_m394B hs K ha hspP hun hbot hdrAct
  have hnodeB := Env.actNodeBK_m394B (b := true) hs K hFB hLB ih ihF ha hspP
    hun hm
  refine Env.descendGI_m379B hs S hk B
    (fun R R'' M Rrest π t Αn Γw _ _ hst hM => ?_)
    (fun R R'' M Rrest π t Αn Γw hB ihR hst hM => ?_)
    (fun R R'' M Rrest π t Αn Γw _ ihR ihT hst hM =>
      Env.actNodeG_m382B hD hk hun hdrAct
        (fun R₃ R₃' M₃ Rrest₃ π₃ t₃ Αn₃ Γw₃ ihR₃ ihT₃ hst₃ hcase => by
          rcases hcase with ⟨α, τp, τc, β, τf, w, rfl, hcg | hleft⟩ | hb'
          · obtain ⟨α', β', τ'p, τ'c, τ'f, ht, hα, hβ, hp, hc, hf, hwp⟩ := hcg
            exact Env.actNodeCongLK_m394B hs K hF ih ihF ha hspP hun hm hst₃
              ht hα hβ hp hc hf hwp
          · obtain ⟨e, hpc, hcf, hce, hce', hF', -, hwp, hroot⟩ := hleft
            exact Env.actNodeLeftLK_m394B hs K hL ih ihF ha hspP hun hm hst₃
              hpc hcf hce hce' hF' hroot hwp
          · exact hnodeB R₃ R₃' M₃ Rrest₃ π₃ t₃ Αn₃ Γw₃ ihR₃ ihT₃ hst₃ hb')
        ihR ihT hst hM)
    hun (fun hnr => Value.endNode_m73D hwfu hun hnr)
  · /- a nested fold -/
    obtain ⟨T, n, hdM, τs, vs, ηs, φ, rfl⟩ := hM
    obtain ⟨hpath, hread, -⟩ := id hst
    have hpath' : S.fld.SLPathB_m82A true R R'' := hpath
    obtain ⟨T_d, αs, θ, hT, rfl⟩ := Env.actFoldedNodeK_m394B K hpath'.loanSpine
      hread
    by_cases hstr : T_d.IsStruct_m87D
    · exact Env.actFoldStructK_m394B hs K hst hT hstr
    · exact Env.actFoldDispatchK_m394B hs K ih ihF ha hspP hun hm hbot hT hstr
        _ t rfl R R'' π Αn Γw hst
  · /- a node holding a live reservation: the reservation mode of kind `true` -/
    refine Env.resDescendG_m394B hs
      (Env.actResRowsK_m394B hs K
        (fun R₂ R₂' R₁ π₁ t₂ Αn₂ Γw₂ ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l α' β' τ'_p τ'_c τ'_f hst₂
            hlt hsp ht hge hle' hp hc hf hwp =>
          Env.actContentEntryK_m394B hs K id ih ihF ha hspP hun hm hst₂ hsp
            fun hse => ihR R₁ hlt τ'_c (R₂ ++ [.loan]) (R₂' ++ [.loan]) v_c π₁ _ Γw₂
              (Env.actContentStateG_m394B hst₂ hsp ht hge hle' hp hc hf hwp hse)))
      hun _ Rrest rfl le_rfl _ t rfl R R'' M π Αn Γw hst hM


end BorrowCheck.LLBCA

end
