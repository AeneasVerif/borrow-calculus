module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRowLtKA392

@[expose] public section

/-! # V1-R4: a nested fold in activated content, and the `⊥` row's folded-enum stop (round m392B)

Proof-only. Round m382B's open shapes at an activated site (`Env.ActShapesR4_m382B`) include
`hfold` — a nested folded ADT `M` on the content's path, the content's view seeing the subject
while the descent's target `t` at `M` does not — and the `⊥` row's folded-ADT stop. Here:

* `Env.actRowN_m392B`: an in-content node change keeping the node's 7-key components is an
  order-NEUTRAL REAL step (class `toBCRewrite`);
* **`Env.actFoldRetarget_m392B`** (S1): Subtype-Adt at `M` — index-free premises — retargets `M`'s
  header to the target's (`Value.foldedRetargetL_m75D`), the content re-checked by the descent's
  rebuild at `M.toBC := t`;
* **`Env.actFoldS2_m392B`** (S2): afterwards, by (V) (`SpineToA_m363I.seesOrDropA`) at the
  retargeted node, a fold drop at `M` or a deeper fold / activated drop, with a strictly shorter
  rest (the retargeted view IS the target, which does not see the subject);
* **`Env.actFoldDispatch_m392B`**: the trans-free rule of `M.toBC ≤ t` dispatched (round m87D's
  `Env.foldDispatch_m87D` at an activated site): Refl / Dead-Right impossible, Bot the site's `⊥`
  row, the four target peels by induction on the target, RightForget WRAP-V
  (`Env.actWrapRow_m379B`), Subtype-Adt S1;S2 (for a type that is no structure: the two
  structure round trips are impossible there);
* `Env.actBotRowCF_m392B`, `Env.actBotStopEnum_m392B`: the `⊥` row's stop at a folded ADT of a
  non-structure type is WRAP-C (its forgettability at `inside = false` is index-free,
  `BC.Forgettable.idxFreeHead_m101C`);
* `Env.actUnfoldErase_m392B` (round m126D's UNFOLD-ERASE at an activated site),
  `Env.actFoldStruct_m392B` (a nested fold of a structure type: UNFOLD-ERASE, whatever the rule),
  `Env.actBotStopStruct_m392B` (the `⊥` row's stop at a folded structure: UNFOLD-ERASE);
* `Env.actBotStopRes_m392B` (the `⊥` row's stop at a live reservation: D-RES in content, round
  m102D's forgetting-mode leaf);
* `Env.ActShapesR5_m392B` (left open: a live reservation on the content's path),
  `Env.actShapesR4_of_R5_m392B`, **`Env.callRealizeA8_m392B`**. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## A neutral in-content rewrite -/

/-- **An in-content node change keeping the node's 7-key components is order-neutral** (proved):
    round m382B's `Env.actRowW_m382B` with the order replaced by the equality of the components.
    The binding's root afterwards is the write. Round m493B: with `hu₀`, the step's R10.3 data. -/
theorem Env.actRowN_m392B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q P : PathElems} {N c N₀ u₀ : Value} {τt : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hrA : Read root Q N) (hN : Value.ActSite_m363I N c τt)
    (hP : c.LoanSpineAlong false P) (hrN : Read c P N₀)
    (hleaf : Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) Ω.loanSet N₀ u₀)
    (hxwf : u₀.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P))
    (hxal : u₀.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : ∀ {Γa : BC.LftCtx},
      (N₀.AnchorsDead Γa → u₀.AnchorsDead Γa) ∧ (N₀.AnchorsContained Γa → u₀.AnchorsContained Γa))
    (hkept : N₀.ResKept u₀) (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N₀ u₀)
    (hre : ∀ c', Write c P u₀ c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τt)
    (hsig : u₀.sig7_m368I = N₀.sig7_m368I)
    (hu₀ : N₀.FFAR D Δ (Env.hctx Γ Ω) → u₀.FFAR D Δ (Env.hctx Γ Ω)) :
    ∃ out, Write root (Q ++ .loan :: P) u₀ out ∧
      Env.NeutralA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω (Ω.update i out) := by
  obtain ⟨c', hwP⟩ := read_write_exists hrN u₀
  have hcP : c.FoldedSpineAlong P := hP.foldedSpine P
  have hrAll : Read root (Q ++ .loan :: P) N₀ :=
    hrA.append (Read.cons_iff.mpr ⟨c, by
      rcases hN with ⟨α, τp, τc, β, τf, rfl, -⟩ | ⟨α, τp, β, τf, rfl, -⟩
      · simp [Value.childAt]
      · simp [Value.childAt], hrN⟩)
  have hspAll : root.FoldedSpineAlong (Q ++ .loan :: P) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrA).mpr ⟨hQ, by
      rcases hN with ⟨α, τp, τc, β, τf, rfl, -⟩ | ⟨α, τp, β, τf, rfl, -⟩
      · simpa [Value.FoldedSpineAlong] using hcP
      · simpa [Value.FoldedSpineAlong] using hcP⟩
  rcases hN with ⟨α, τp, τc, β, τf, rfl, rfl⟩ | ⟨α, τp, β, τf, rfl, rfl⟩
  · obtain ⟨out, hwA, hstep⟩ := Env.actContentRewrite_m363I hs.1 hcur hget hQ hrA hP hrN hwP
      hleaf hxwf hxal (by rw [BC.LftVar.monadLift_eq_ofOpt]; exact hre c' hwP)
    have hwAll : Write root (Q ++ .loan :: P) u₀ out :=
      Write.append hrA (.activatedResLoan rfl rfl rfl hwP) hwA
    exact ⟨out, hwAll, .toBCRewrite hstep hanc hkept hmb
        (fun _ => Env.viewKeptFF_arl_m493B hget hrA hwA hP hrN hwP hu₀),
      Env.keyA_update_m375B hget (hwAll.sig7_eq_m375B hrAll hspAll hsig)⟩
  · obtain ⟨out, hwA, hstep⟩ := Env.actContentRewriteB_m375B hs.1 hcur hget hQ hrA hP hrN hwP
      hleaf hxwf hxal (by rw [BC.LftVar.monadLift_eq_ofOpt]; exact hre c' hwP)
    have hwAll : Write root (Q ++ .loan :: P) u₀ out :=
      Write.append hrA (.activatedResBorrow rfl rfl rfl hwP) hwA
    exact ⟨out, hwAll, .toBCRewrite hstep hanc hkept hmb
        (fun _ => Env.viewKeptFF_arb_m493B hget hrA hwA hP hrN hwP hu₀),
      Env.keyA_update_m375B hget (hwAll.sig7_eq_m375B hrAll hspAll hsig)⟩

/-- A folded ADT's 7-key components do not read its header. -/
theorem Value.sig7_adtHdr_m392B (T : String) (n : Nat) (h h' : Option AdtHeader)
    (τs τs' : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
    (φ : Bool) :
    (Value.adt T n false h' τs' vs ηs ζ φ).sig7_m368I =
      (Value.adt T n false h τs vs ηs ζ φ).sig7_m368I := by
  simp [Value.sig7_m368I, Value.openMbCount, Value.rlTrueCount, Value.openNodesP_m79C,
    Value.openNodes_m72D, Value.foldedCnt_m81D, Value.visShr_m81D, Value.openNodesA_m363I]

/-! ## Activated content survives a write strictly inside it -/

/-- A write strictly below an activated reserved loan keeps its header. -/
theorem Write.arl_fwd_m392B {old x n : Value} {W : PathElems} (hw : Write old W x n)
    (hW : W ≠ []) {α : Option Lifetime} {τ_p τ_c : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {c₀ : Value} (ho : old = .activatedResLoan α τ_p τ_c β τ_f c₀) :
    ∃ c, n = .activatedResLoan α τ_p τ_c β τ_f c := by
  cases hw with
  | base hp _ => exact absurd hp hW
  | activatedResLoan hv _ hout _ =>
      rw [ho] at hv
      simp only [Value.activatedResLoan.injEq] at hv
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := hv
      exact ⟨_, hout⟩
  | var hv _ _ _ | derefBox hv _ _ _ | derefMutBorrow hv _ _ _ | cyclicMutBorrow hv _ _ _
  | pinnedMutBorrow hv _ _ _ | deadMutBorrow hv _ _ _ | deadShrBorrow hv _ _ _
  | virtualMutLoan hv _ _ _ | fakeMutLoan hv _ _ _ | bot hv _ _ _ | shrLoan hv _ _ _
  | activatedResBorrow hv _ _ _ | resLoan hv _ _ _
  | cyclicResLoan hv _ _ _ | fieldTuple hv _ _ _ _ | fieldAdt hv _ _ _ _ | fieldVariants hv _ _ _ _
  | ifThenElse hv _ _ _ =>
      rw [ho] at hv
      cases hv

/-- A write strictly below an activated reserved borrow keeps its header. -/
theorem Write.arb_fwd_m392B {old x n : Value} {W : PathElems} (hw : Write old W x n)
    (hW : W ≠ []) {α : Option Lifetime} {τ_p : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {c₀ : Value} (ho : old = .activatedResBorrow α τ_p β τ_f c₀) :
    ∃ c, n = .activatedResBorrow α τ_p β τ_f c := by
  cases hw with
  | base hp _ => exact absurd hp hW
  | activatedResBorrow hv _ hout _ =>
      rw [ho] at hv
      simp only [Value.activatedResBorrow.injEq] at hv
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hv
      exact ⟨_, hout⟩
  | var hv _ _ _ | derefBox hv _ _ _ | derefMutBorrow hv _ _ _ | cyclicMutBorrow hv _ _ _
  | pinnedMutBorrow hv _ _ _ | deadMutBorrow hv _ _ _ | deadShrBorrow hv _ _ _
  | virtualMutLoan hv _ _ _ | fakeMutLoan hv _ _ _ | bot hv _ _ _ | shrLoan hv _ _ _
  | activatedResLoan hv _ _ _ | resLoan hv _ _ _
  | cyclicResLoan hv _ _ _ | fieldTuple hv _ _ _ _ | fieldAdt hv _ _ _ _ | fieldVariants hv _ _ _ _
  | ifThenElse hv _ _ _ =>
      rw [ho] at hv
      cases hv

/-- **A path below an activated node stays in activated content across a write inside it.** -/
theorem Value.inArlArb_of_writeBelow_m392B {root out Nd c nv : Value} {τt : BC.Ty}
    {Q₀ R R₁ : PathElems} (hr : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    (hw : Write root (Q₀ ++ .loan :: R) nv out) :
    out.InArlArbContent (Q₀ ++ .loan :: R₁) := by
  obtain ⟨v₁, v₁', hr1, hw1, hw0⟩ := Write.split hw
  cases Read.det hr1 hr
  refine ⟨Q₀, R₁, v₁', rfl, hw0.readback, ?_⟩
  rcases hNd with ⟨α, τp, τc, β, τf, rfl, -⟩ | ⟨α, τp, β, τf, rfl, -⟩
  · obtain ⟨c', rfl⟩ := Write.arl_fwd_m392B hw1 (by simp) rfl
    exact .inr ⟨_, _, _, _, _, _, rfl⟩
  · obtain ⟨c', rfl⟩ := Write.arb_fwd_m392B hw1 (by simp) rfl
    exact .inl ⟨_, _, _, _, _, rfl⟩

/-! ## S1;S2 at a nested fold of activated content (Subtype-Adt) -/

/-- **Subtype-Adt at a nested fold of activated content: the header retarget, then a shorter
    drop** (proved). At a descent state of an activated site whose node is a nested folded ADT
    `M = T₂⟨αs₂, τs₂⟩{ws}` related to the target `T₂⟨αs', τs'⟩` by Subtype-Adt (index-free
    premises): S1 retargets `M`'s header to `⟨αs', τs'⟩` — an order-neutral `toBCRewrite` step,
    the content re-checked by the descent's rebuild at `M.toBC := t` — and S2, by (V) at the
    retargeted node (whose view is the target, which does not see the subject), finds a fold drop
    of the subject below it (`hAF`, at the new state) or an activated drop with a rest shorter
    than the site's (`ih`). -/
theorem Env.actFoldS1S2_m392B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {P : PathElems} {a : Lifetime} {u : Value} {m : Nat} (ih : Env.ActDropIH_m382B D Δ Γ m)
    (hAF : ∀ (Ω' : Env), Env.RealState_m68D D Δ Γ Ω' →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω'.curFrame.bindings.length → Ω'.bindings[i]? = some (.named x, root) →
        a ∈ Ω'.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω') (Env.hctx Γ Ω') root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω')
    (ha : a ∈ Ω.hidden) (hspP : root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hm : ∀ R', P = Q₀ ++ .loan :: R' → R'.length ≤ m)
    {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems} {π : List HStep_m61D}
    {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {n₂ : Nat} {αs₂ αs' : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs' : List BC.Ty} {ws : List Value} {ηs₂ : List Lifetime} {φ₂ : Bool}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd)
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
  have hpath' : c.SLPathB_m82A b R R' := hpath
  have hread' : Read c R (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂) := hread
  obtain ⟨hnwf, halN, -, -, hAH, -, -, hrAll⟩ :=
    Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hpath'.loanSpine hread'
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
  obtain ⟨out, hwAll, hneu⟩ := Env.actRowN_m392B hs hcur hget hQ₀ hrNd hNd hpath'.loanSpine hread'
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
  have hb' : (Ω.update i out).bindings[i]? = some (.named x, out) := by
    rw [Env.bindings_update Ω i out hget]
    have hi : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
    simp [hi]
  have hi' : i < (Ω.update i out).curFrame.bindings.length := by
    rw [Env.curFrame_bindings_length_update]
    exact hcur
  have hPN : P = (Q₀ ++ .loan :: R) ++ Rrest := by
    rw [hP]
    simp [Env.actDSite_m379B]
  have hsp' : out.FoldedSpineAlong P := by
    rw [hPN] at hspP ⊢
    exact Value.FoldedSpineAlong.sameChildren_m97D hwAll hrAll Value.adtFoldedSpine_m97D hspP
  have hin' : out.InArlArbContent P := by
    rw [hPN, List.append_assoc, List.cons_append]
    exact Value.inArlArb_of_writeBelow_m392B hrNd hNd hwAll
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
    | adt hget h => exact .adt hget h
  /- S2: (V) at the retargeted node -/
  rcases hspN.seesOrDropA hD hun hxwf hAH' hle with hse' | hfd | had
  · exact (hns (hnew ▸ hse')).elim
  · refine Env.StepLtA_m375B.afterNeutral hs (.single hneu)
      (hAF _ hs' i x out P a u hi' hb' (by rw [hrel'.2.1]; exact ha) hsp' hin' hun ?_)
    rw [hctx', hPN]
    exact (hfd.weak hle).append_m382B hrN'
  · obtain ⟨Q₁, R₂, hR₂, had'⟩ := had.toAt_m382B
    have hd := (had'.weak_m382B hle).append_m382B hrN'
    subst hR₂
    refine Env.StepLtA_m375B.afterNeutral hs (.single hneu)
      (ih _ hs' i x out ((Q₀ ++ .loan :: R) ++ Q₁) R₂ a u hi' hb' (by rw [hrel'.2.1]; exact ha)
        ?_ hun ?_ ?_)
    · rw [hPN] at hsp'
      simpa using hsp'
    · simp only [List.length_append, List.length_cons] at hlenR
      omega
    · rw [hctx']
      exact hd

/-! ## The dispatch at a nested fold of activated content (non-structure types) -/

/-- **The dispatch at a nested fold of activated content** (proved; round m87D's
    `Env.foldDispatch_m87D` at an activated site, for a type that is no structure). At a descent
    state whose node is a nested folded ADT with a header, by induction on the size of the
    target, the trans-free rule of `M.toBC ≤ t` is: Refl (impossible), Bot (the site's `⊥` row
    `hbot`), a Dead-Right rule (impossible: an ADT has no borrow shape), a target peel (smaller
    target), RightForget (at `∅` a peel; at a live `ρ` WRAP-V in the content,
    `Env.actWrapRow_m379B`), Subtype-Adt (`Env.actFoldS1S2_m392B`); the two structure round trips
    are impossible for a type that is no structure. -/
theorem Env.actFoldDispatch_m392B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {P : PathElems} {a : Lifetime} {u : Value} {m : Nat} (ih : Env.ActDropIH_m382B D Δ Γ m)
    (hAF : ∀ (Ω' : Env), Env.RealState_m68D D Δ Γ Ω' →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω'.curFrame.bindings.length → Ω'.bindings[i]? = some (.named x, root) →
        a ∈ Ω'.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω') (Env.hctx Γ Ω') root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω')
    (ha : a ∈ Ω.hidden) (hspP : root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hm : ∀ R', P = Q₀ ++ .loan :: R' → R'.length ≤ m)
    (hbot : Env.ActBotRow_m379B D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd) P a u b)
    {T₂ : String} {n₂ : Nat} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty} {τs₂ : List BC.Ty}
    {ws : List Value} {ηs₂ : List Lifetime} {φ₂ : Bool} {Rrest : PathElems}
    {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂) (hns₂ : ¬ T_d₂.IsStruct_m87D) :
    ∀ (sz : Nat) (t : BC.Ty), sizeOf t = sz →
      ∀ (R : PathElems) (R' : BC.PathElems) (π : List HStep_m61D) (Αn : BC.LftSet)
        (Γw : BC.LftCtx),
        Env.DescStateG_m379B b false D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd)
          P a u R R' (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂) Rrest π t Αn Γw →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | _ sz ihsz =>
  intro t hsz R R' π Αn Γw hst
  have ihT : ∀ t', sizeOf t' < sizeOf t → ∀ (R : PathElems) (R' : BC.PathElems)
      (π : List HStep_m61D) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescStateG_m379B b false D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd)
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
          have hpath' : c.SLPathB_m82A b R R' := hpath
          exact Env.actWrapRow_m379B hs hcur hget hQ₀ hrNd hNd hpath' hread
            (by simp [Value.IsWrapA_m375B]) hρ (by rw [hN]; exact hkill) (by rw [hN]; exact hf)
            (fun w' σ' hr hw => hreb w' σ' hr (by rw [BC.LftVar.monadLift_eq_ofOpt]; exact hw))
  | @adt _ _ _ _ T T_d αs αs' τs τs' hv₀ hv₁ hd hlenα hα hlenτ hτ hcall hw' _ =>
      simp only [BC.Ty.adt.injEq] at hv₀
      obtain ⟨rfl, hαv, rfl⟩ := hv₀
      have hαs : αs₂ = αs :=
        List.map_injective_iff.mpr (fun x y hxy => BC.LftVar.ofOpt_inj.mp hxy) hαv
      subst hαs hv₁
      exact Env.actFoldS1S2_m392B hs hcur hget hQ₀ hrNd hNd ih hAF ha hspP hun hm hst hd hlenα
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

/-! ## The `⊥` row's stop at a folded enum -/

/-- **WRAP-C at an activated site, below the `⊥` node without an indirection** (proved; round
    m382B's `Env.actBotRowC_m382B` with `C`'s forgettability index-free at `inside = false` only:
    the segment `Pm` from the `⊥` node to `C` crosses no `.deref`, so `C`'s view is forgettable at
    `inside = false`). -/
theorem Env.actBotRowCF_m392B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {R₁ Rm : PathElems} {P₁ Pm : BC.PathElems} {N C : Value} {A : BC.Ty} {Α' : BC.LftSet}
    (hs₁ : c.SLPathB_m82A b R₁ P₁) (hrN : Read c R₁ N)
    (hsm : N.SLPathFP Rm Pm) (hrC : Read N Rm C)
    (hnmb : ∀ (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c' : BC.Ty),
      Pm = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP N.toBC R₁' (.mutBorrow a p c'))
    (hd : BC.PathElem.deref ∉ Pm)
    (hCi : ∀ {Α : BC.LftSet}, C.toBC.WellFormed D Δ.toBC →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α false C.toBC →
      ∀ (Α'' : BC.LftSet), BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false C.toBC)
    (hCP : 0 < C.openNodesP_m79C) (hCA : 0 < C.openNodesA_m363I)
    (hj : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC (.bot A))
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceB_m82A b c.toBC P₁ N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.bot A) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ' τt) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  have hsC : c.SLPathB_m82A b (R₁ ++ Rm) (P₁ ++ Pm) := hs₁.append_m73D hrN hsm
  have hrCf : Read c (R₁ ++ Rm) C := hrN.append hrC
  obtain ⟨hnwf, halC, hHLC, hancC, -, hfwf, -, -⟩ :=
    Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hsC.loanSpine hrCf
  have hLN := hs₁.read_toBC hrN
  have hwN : N.toBC.WellFormed D Δ.toBC := hLN.wellFormed hfwf
  have hLC := hsm.read_toBC hrC
  have hwC : C.toBC.WellFormed D Δ.toBC := hLC.wellFormed hwN
  obtain ⟨hfN, hcA, hAwf⟩ := BC.SubtypeTF.bot_premises hD hwN hj
  obtain ⟨Α'', hfC⟩ := hLC.forgettable_noDeref_m382B hD hd hwN hfN
  have hfC' : BC.Forgettable D Δ.toBC Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c (R₁ ++ Rm)) false C.toBC :=
    hCi hwC hfC _
  have hforg := Forgettable.of_toBC hD hnwf halC rfl hfC' hHLC hancC
  have hcompT : CompatType D C C.toBC := by
    unfold CompatType
    exact .refl
  have hxwf : (Value.bot (some C) C.toBC).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c (R₁ ++ Rm)) := by
    unfold Value.WellFormed
    exact ⟨hforg, hcompT, hnwf, hwC⟩
  refine Env.actRowW_m382B hs hcur hget hQ₀ hrNd hNd hsC.loanSpine hrCf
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
theorem Env.actBotStopEnum_m392B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {P : PathElems} {a : Lifetime} {u : Value}
    {R : PathElems} {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D}
    {τ_b : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd)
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
  have hpath' : c.SLPathB_m82A b R R' := hpath
  refine Env.actBotRowCF_m392B hs hcur hget hQ₀ hrNd hNd hpath' hread hs₂ hrC ?_ hd'
    (fun hw h Α'' => BC.Forgettable.idxFreeHead_m101C hD hw ?_ h Α'')
    (by simp [Value.openNodesP_m79C]) (by simp [Value.openNodesA_m363I]) hsub hreb
  · intro R₁' R₂' _ _ _ hPm
    subst hPm
    exact absurd (List.mem_append_right _ (List.mem_cons_self ..)) hd'
  · rw [Value.toBC_adtF_m87D]
    exact hne

/-! ## UNFOLD-ERASE in activated content: a nested fold of a structure type -/

/-- **UNFOLD-ERASE at an activated site** (proved; round m126D's `Env.unfoldErase_m126D` with the
    fold site replaced by an activated site, the step a `toBCRewrite` of the activated node): at a
    nested folded structure read on a loan path `R` of the content, if the content re-checks for
    every new node whose view is below `N`'s at `∅` (`hre`), the in-place unfold with VGE'd fields
    is a REAL step lowering V1's 7-key (the first four counts kept, the folded nodes one fewer). -/
theorem Env.actUnfoldErase_m392B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt) {R : PathElems}
    {R' : BC.PathElems} {T : String} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {ws : List Value} {φ : Bool} {T_d : BC.TypeDecl}
    (hpath : c.SLPathB_m82A b R R')
    (hread : Read c R (.adt T 0 false (some (αs, θ)) τs ws [] none φ))
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists 0 = [])
    (hre : ∀ (w : Value) (σ' : BC.Ty), BC.Ty.LoanReplaceB_m82A b c.toBC R'
        (Value.adt T 0 false (some (αs, θ)) τs ws [] none φ).toBC w.toBC σ' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC
        (Value.adt T 0 false (some (αs, θ)) τs ws [] none φ).toBC →
      w.toBC.WellFormed D Δ.toBC →
      w.toBC.shape = (Value.adt T 0 false (some (αs, θ)) τs ws [] none φ).toBC.shape →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ' τt) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  set N : Value := .adt T 0 false (some (αs, θ)) τs ws [] none φ
  have hP : c.LoanSpineAlong false R := hpath.loanSpine
  obtain ⟨hNwf, hNal, hNhl, -⟩ := Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hP hread
  set V := Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c R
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
  exact Env.actRow_m379B hs hcur hget hQ₀ hrNd hNd hP hread (hvN.subtype Ω.loanSet) hwu
    (hvN.valid hNal) (fun {Γa} => hvN.anchors Γa) hvN.resKept (hvN.riderK_m126D hD hNwf)
    (fun c' hwP => (hre u c'.toBC (hpath.write_toBC hread hwP) hdown hwuT hshape).toSubtype)
    (.inr ⟨hsix.openMb, .inr ⟨hsix.rlTrue, hsix.openP.le, hsix.open72.le, .inl hfold⟩⟩)
    hvN.ffar_m490B

/-- **A nested fold of a structure type in activated content** (proved; round m126D's
    `Env.hideNtUnc_m126D` at an activated site): whatever the rule of `M.toBC ≤ t`, UNFOLD-ERASE
    is a strict step — the new node is below `M` at `∅`, hence below `t` at the descent's index,
    and the descent's rebuild re-checks the content. -/
theorem Env.actFoldStruct_m392B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {P : PathElems} {a : Lifetime} {u : Value}
    {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
    {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd)
      P a u R R' (.adt T n false hd τs vs ηs none φ) Rrest π t Αn Γw)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d) (hstr : T_d.IsStruct_m87D) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hone, hex⟩ := hstr
  obtain ⟨hpath, hread, -, -, hNt, hreb, -⟩ := hst
  have hpath' : c.SLPathB_m82A b R R' := hpath
  obtain ⟨hnwf, -⟩ := Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hpath'.loanSpine hread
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
  exact Env.actUnfoldErase_m392B hs hcur hget hQ₀ hrNd hNd hpath' hread hT hex
    fun w σ' hrep hdown hww _ => hreb w.toBC σ' hrep (BC.Subtype.toTransFree hD hww
      (BC.SubtypeM.trans (hdown.mono_alpha (Finset.empty_subset _)) hNt.toSubtype))

/-- **The `⊥` row's stop at a folded structure is UNFOLD-ERASE** (proved; round m126D's
    `Env.botStructUnc_m126D` at an activated site): below the `⊥` node `N` (forgettable at
    `inside = false`) without an indirection, the folded structure `C` is unfolded in place with
    VGE'd fields; the new node is below `C` at `∅`, hence forgettable wherever `C` is
    (Forgettable-Subtype), so `N`'s view with `C` replaced is still forgettable along the
    `.deref`-free segment (`BC.Forgettable.replaceMono_m382B`) and below `⊥τ_b`: the descent's
    rebuild re-checks the content. -/
theorem Env.actBotStopStruct_m392B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {P : PathElems} {a : Lifetime} {u : Value}
    {R : PathElems} {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D}
    {τ_b : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd)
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
  have hpath' : c.SLPathB_m82A b R R' := hpath
  have hsC : c.SLPathB_m82A b (R ++ R₂) (R' ++ P₂) := hpath'.append_m73D hread hs₂
  have hrCf : Read c (R ++ R₂) (.adt T n false hd τs vs ηs none φ) := hread.append hrC
  obtain ⟨hnwf, -, -, -, -, hfwf, -⟩ :=
    Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hsC.loanSpine hrCf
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
  refine Env.actUnfoldErase_m392B hs hcur hget hQ₀ hrNd hNd hsC hrCf hT hex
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
theorem Env.actBotStopRes_m392B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {P : PathElems} {a : Lifetime} {u : Value}
    {R : PathElems} {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D}
    {τ_b : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd)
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
  have hpath' : c.SLPathB_m82A b R R' := hpath
  have hsC : c.SLPathB_m82A b (R ++ R₂) (R' ++ P₂) := hpath'.append_m73D hread hs₂
  have hrCf : Read c (R ++ R₂) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) :=
    hread.append hrC
  obtain ⟨hnwf, halC, hHLC, hancM, -, hfwf, -⟩ :=
    Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hsC.loanSpine hrCf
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
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c (R ++ R₂)) := by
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
  refine Env.actRow_m379B hs hcur hget hQ₀ hrNd hNd hsC.loanSpine hrCf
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

/-! ## The narrowed shapes and the pass -/

/-- Proof-only (round m392B): **the open shape at an activated site after round m392B**: a node
    holding a live reservation on the content's path (round m102D's reservation mode at an
    activated site: D-RES / ACT-LIFT, content entry). Every nested fold and every `⊥` stop is
    discharged. -/
def Env.ActShapesR5_m392B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescIHLtG_m379B false false
      (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i S P a u Rrest →
    Env.DescStateG_m379B false false D Δ Γ Ω i S P a u R R' M Rrest π t Αn Γw →
    M.HoldsLiveRes → Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω

/-- The type declaration and the header of a folded content node (its well-formedness). -/
theorem Env.actFoldedNode_m392B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt) {R : PathElems}
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} (hP : c.LoanSpineAlong false R)
    (hr : Read c R (.adt T n false hd τs vs ηs none φ)) :
    ∃ (T_d : BC.TypeDecl) (αs : List (Option Lifetime)) (θ : BC.Ty),
      D.HasTypeDecl T T_d ∧ hd = some (αs, θ) := by
  obtain ⟨hnwf, -⟩ := Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hP hr
  obtain ⟨T_d, hT, hcons, -⟩ := hnwf
  rcases hd with _ | ⟨αs, θ⟩
  · exact absurd (hcons.mpr rfl) (by simp)
  · exact ⟨T_d, αs, θ, hT, rfl⟩

/-- **Round m382B's shapes from the narrowed ones** (proved): the `⊥` row's stop at a folded enum
    is WRAP-C (`Env.actBotStopEnum_m392B`); a nested fold of a non-structure type is the dispatch
    `Env.actFoldDispatch_m392B` (its `⊥` row the site's, every stop answered: the ARL one by
    `Env.actBotStopArl_m382B`), given the fold drops through activated content (`hAF`), the cover
    of shorter activated drops (`ih`) and G1b-INT's forgettability residue (`hG`). -/
theorem Env.actShapesR4_of_R5_m392B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hG : Env.G1bForgetOpen_m382B D Δ.toBC)
    (hAF : ∀ (Ω' : Env), Env.RealState_m68D D Δ Γ Ω' →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω'.curFrame.bindings.length → Ω'.bindings[i]? = some (.named x, root) →
        a ∈ Ω'.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω') (Env.hctx Γ Ω') root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω')
    {m : Nat} (ih : Env.ActDropIH_m382B D Δ Γ m)
    {Ω : Env} (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
    {Q₀ R' : PathElems} {a : Lifetime} {u : Value}
    (ha : a ∈ Ω.hidden) (hsp : root.FoldedSpineAlong (Q₀ ++ .loan :: R'))
    (hun : u.LandNode_m62D a) (hle : R'.length ≤ m)
    {N c : Value} {τt : BC.Ty} (hQ₀ : root.FoldedSpineAlong Q₀) (hrN : Read root Q₀ N)
    (hN : Value.ActSite_m363I N c τt)
    (h5 : Env.ActShapesR5_m392B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN)
      (Q₀ ++ .loan :: R') a u) :
    Env.ActShapesR4_m382B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN)
      (Q₀ ++ .loan :: R') a u := by
  have hres5 := h5
  have hfin : Value.InArlArbContent root (Q₀ ++ .loan :: R') :=
    ⟨Q₀, R', N, rfl, hrN, by
      rcases hN with ⟨α₁, τp₁, τc₁, β₁, τf₁, rfl, -⟩ | ⟨α₁, τp₁, β₁, τf₁, rfl, -⟩
      · exact .inr ⟨α₁, τp₁, τc₁, β₁, τf₁, c, rfl⟩
      · exact .inl ⟨α₁, τp₁, β₁, τf₁, c, rfl⟩⟩
  have hfo := hAF Ω hs i x root _ a u hi hb ha hsp hfin hun
  have hm : ∀ R₂, Q₀ ++ .loan :: R' = Q₀ ++ .loan :: R₂ → R₂.length ≤ m := fun R₂ hR₂ => by
    have h := List.append_cancel_left hR₂
    simp only [List.cons.injEq, true_and] at h
    rw [← h]
    exact hle
  /- the `⊥` row's stops: a folded enum is WRAP-C -/
  have hbsR : Env.ActBotStopOpenR_m382B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN)
      (Q₀ ++ .loan :: R') a u := by
    intro R R'' Nn Rrest π τ_b Αn Γw hst hnr hf R₂ Rrest₂ P₂ C π₂ hRr hs₂ hrC hd hspC hkind
    rcases hkind with ⟨T, n, hdC, τs, vs, ηs, φ, rfl⟩ | hlive
    · obtain ⟨hpath, hread, -⟩ := id hst
      have hpath' : c.SLPathFP R R'' := hpath
      have hsC : c.SLPathFP (R ++ R₂) (R'' ++ P₂) := hpath'.append_m361I hread hs₂
      obtain ⟨T_d, αs, θ, hT, rfl⟩ := Env.actFoldedNode_m392B hs hb hQ₀ hrN hN hsC.loanSpine
        (hread.append hrC)
      by_cases hstr : T_d.IsStruct_m87D
      · exact Env.actBotStopStruct_m392B hs hi hb hQ₀ hrN hN hst hs₂ hrC hd hT hstr
      · exact Env.actBotStopEnum_m392B hs hi hb hQ₀ hrN hN hst hs₂ hrC hd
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
      exact Env.actBotStopRes_m392B hs hi hb hQ₀ hrN hN hst hs₂ hrC hd
  /- the full `⊥` row of the site -/
  have hbot : Env.ActBotRow_m379B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN)
      (Q₀ ++ .loan :: R') a u :=
    Env.actBotRowOf_m382B hs hi hb hQ₀ hrN hN ha hsp hun
      (fun R R'' Nn Rrest π τ_b Αn Γw hst hnr hf R₂ Rrest₂ P₂ C π₂ hRr hs₂ hrC hd hspC hk => by
        rcases hk with ⟨α, τp, τc, β, τf, w, rfl⟩ | hk
        · exact Env.actBotStopArl_m382B hs hi hb hQ₀ hrN hN hG ih hfo ha hsp hun hm hst hRr hs₂
            hrC hd hspC
        · exact hbsR R R'' Nn Rrest π τ_b Αn Γw hst hnr hf R₂ Rrest₂ P₂ C π₂ hRr hs₂ hrC hd hspC
            hk)
  refine ⟨hbsR, fun R R'' M Rrest π t Αn Γw _ hst hM => ?_, hres5⟩
  obtain ⟨T, n, hdM, τs, vs, ηs, φ, rfl⟩ := hM
  obtain ⟨hpath, hread, -⟩ := id hst
  have hpath' : c.SLPathFP R R'' := hpath
  obtain ⟨T_d, αs, θ, hT, rfl⟩ := Env.actFoldedNode_m392B hs hb hQ₀ hrN hN hpath'.loanSpine hread
  by_cases hstr : T_d.IsStruct_m87D
  · exact Env.actFoldStruct_m392B hs hi hb hQ₀ hrN hN hst hT hstr
  · exact Env.actFoldDispatch_m392B hs hi hb hQ₀ hrN hN ih hAF ha hsp hun hm hbot hT hstr _ t rfl
      R R'' π Αn Γw hst

/-- **The call-time pass with V1's target, every nested fold and every `⊥` stop in content
    discharged** (proved): round m392B's `Env.callRealizeA7_m392B` with `hR` narrowed to
    `Env.ActShapesR5_m392B` (`hR5`). Remaining hypotheses: `hG1b` (G1b at a fold site) and `hR5`
    (the `⊥` row's folded-structure and live-reservation stops, a nested fold of a structure
    type, a live reservation in content). -/
theorem Env.callRealizeA8_m392B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hG1b : ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropG1b_m392B D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (hR5 : ∀ (m : Nat), Env.ActDropIH_m382B D Δ Γ m →
      ∀ (Ω : Env) (hs : Env.RealState_m68D D Δ Γ Ω) (i : Nat) (x : String) (root : Value)
        (hb : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
        (Q₀ R' : PathElems) (a : Lifetime) (u : Value),
        a ∈ Ω.hidden → root.FoldedSpineAlong (Q₀ ++ .loan :: R') → u.LandNode_m62D a →
        R'.length ≤ m →
        ∀ (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
          (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
          Env.ActShapesR5_m392B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN)
            (Q₀ ++ .loan :: R') a u)
    (hinv : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω₀ Ω' ∧
      (Env.HiddenRealized_m65D D Ω' ∧ Env.PromiseRealized_m65D D Ω' ∧
        Env.NoHidDropCurA_m363I D Δ Γ Ω') ∧
        (Env.VarBack_m119D Ω₀ Ω' ∧
          (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω')) := by
  have hG := (Env.g1bResidues_m389B (Δ := Δ.toBC) hinv.realState_m68D.1.declsWf).2.1
  exact Env.callRealizeA7_m392B hG1b
    (fun m ih Ω hs i x root hb hi Q₀ R' a u ha hsp hun hle N c τt hQ₀ hrN hN =>
      Env.actShapesR4_of_R5_m392B hG (Env.foldDropInA_m392B hG1b) ih hs hb hi ha hsp hun hle hQ₀
        hrN hN (hR5 m ih Ω hs i x root hb hi Q₀ R' a u ha hsp hun hle N c τt hQ₀ hrN hN)) hinv

end BorrowCheck.LLBCA

end
