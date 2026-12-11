module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesFold87

@[expose] public section

/-! # The header retarget of a nested fold at the order (round m87D, task F2b; round m97D)

Proof-only (`reports/bc3-wD-m87.md`, `reports/bc3-wD-m97.md`). At a nested fold that is not a
structure (several constructors, or existential lifetimes) the only ADT rule of `toBC N ≤ t` is
Subtype-Adt; the other rules are dispatched as at structures (`Env.foldDispatch_m87D`).
Subtype-Adt is realized by the header retarget of the nested fold, which keeps the fields, hence
the whole key of round m92C's order: **an order-neutral step** (`Env.descTAJ_m97D`, S2 of
`reports/bc3-wC-m92.md`). It records the write of the retargeted node, which the carried state
across the retarget (`Env.retargetCarry_m93`, `HidingShapesOrder97b.lean`) reads.

Round m97D deleted round m87D's residue `Env.RetargetNext_m87D` (a step at the retargeted state
from the old state's `¬ LandedAt`; UNKNOWN, possibly false as stated) and its consumers
`Env.foldNonStruct_m87D`, `Env.foldField_m87D`, `Env.dropOpenAllR5_of_m87D`: the `fold` field is
now `Env.foldFieldAll_m93` (`HidingShapesOrder97c.lean`), by induction on the rest of the path
over all states. Round m104D: `Env.realNestedRetargetW_m97D` and `Env.descTAJ_m97D` are generic in
the kind `b` of the loan path (the retarget inside reserved content). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- **The header retarget of a nested fold as a REAL step, with its write** (round m75D's
    `Env.realNestedRetargetL_m75D`, same proof; round m104D: at a loan path of either kind, the
    rewrite being `Env.realNestedRewriteWB_m104D`, which replaces round m97D's
    `Env.realNestedRewriteW_m97D`). -/
theorem Env.realNestedRetargetW_m97D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {T₂ : String} {n₂ : Nat} {αs₂ αs₂' : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs₂' : List BC.Ty} {ws : List Value} {ηs₂ : List Lifetime} {ζ₂ : Option Lifetime}
    {φ₂ : Bool}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathB_m82A b Q Q')
    (hrN : Read vs[k] Q (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ ζ₂ φ₂))
    (hαlen : αs₂'.length = αs₂.length)
    (hlen : τs₂.length = τs₂'.length)
    (hc : ∀ j (hj : j < τs₂.length), BC.Compat D τs₂[j] (τs₂'[j]'(hlen ▸ hj)))
    (hhdr : ∀ Α', BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α'
      (.adt T₂ (αs₂.map BC.LftVar.ofOpt) τs₂) (.adt T₂ (αs₂'.map BC.LftVar.ofOpt) τs₂'))
    (hwτ : ∀ τ ∈ τs₂', τ.WellFormed D Δ.toBC)
    (hvα : ∀ α ∈ αs₂', BC.LftValid (Env.hctx Γ Ω) α)
    (hvτ : ∀ τ ∈ τs₂', τ.ValidLifetimes (Env.hctx Γ Ω))
    (hfld : ∀ T_d, D.HasTypeDecl T₂ T_d → ∀ j (hj : j < ws.length)
      (hj' : j < (T_d.fieldTypesExists n₂ αs₂' τs₂' (ηs₂.map some)).length),
      BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ₂)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] Q)
        ws[j].toBC (T_d.fieldTypesExists n₂ αs₂' τs₂' (ηs₂.map some))[j])
    (hre : ∀ σ', BC.Ty.LoanReplaceB_m82A b vs[k].toBC Q'
        (Value.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ ζ₂ φ₂).toBC
        (Value.adt T₂ n₂ false (some (αs₂', θ₂)) τs₂' ws ηs₂ ζ₂ φ₂).toBC σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ Ω', Env.FoldFieldRewrite D Δ Γ (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ ζ₂ φ₂)
        (.adt T₂ n₂ false (some (αs₂', θ₂)) τs₂' ws ηs₂ ζ₂ φ₂) Ω Ω' ∧
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      i < Ω'.curFrame.bindings.length ∧
      ∃ (root' : Value), Ω'.bindings[i]? = some (.named x, root') ∧
        Write root (Q₀ ++ .field k :: Q)
          (.adt T₂ n₂ false (some (αs₂', θ₂)) τs₂' ws ηs₂ ζ₂ φ₂) root' ∧
        Ω' = Ω.update i root' := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hnwf, halN⟩ := Env.nestedNodeL_wf_m104D hs hget hQ₀ hrK hk hsQ.loanSpine hrN
  obtain ⟨hxwf, hleaf⟩ := Value.foldedRetargetL_m75D hD hnwf hαlen hlen hc hhdr hwτ hfld
  have hxal : (Value.adt T₂ n₂ false (some (αs₂', θ₂)) τs₂' ws ηs₂ ζ₂ φ₂).AllValidLifetimes
      (Env.hctx Γ Ω) := by
    obtain ⟨-, -, h3, h4, h5⟩ := halN
    exact ⟨hvα, hvτ, h3, h4, h5⟩
  exact Env.realNestedRewriteWB_m104D hs hcur hget hQ₀ hrK hk hsQ hrN hleaf hxwf hxal hre
    (fun hr => Value.read_sameFields_m75D hr)
    (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)

/-- Round m392B: `Env.descTAJ_m97D` keeping V1's 7th count too (the header retarget changes no child). -/
theorem Env.descTAJA_m392B {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {n₂ : Nat} {αs₂ αs' : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs' : List BC.Ty} {ws : List Value} {ηs₂ : List Lifetime} {φ₂ : Bool}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
      (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂) Rrest π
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
    ∃ Ω₁, Env.NeutralJ_m92C Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω Ω₁ ∧
      Env.openNodesA_m375B Ω₁ = Env.openNodesA_m375B Ω ∧
      Env.RealState_m68D D Δ Γ Ω₁ ∧ Env.RealRel_m68D Ω Ω₁ ∧
      i < Ω₁.curFrame.bindings.length ∧
      ∃ (root' : Value), Ω₁.bindings[i]? = some (.named F.x, root') ∧
        Write F.root (F.Q₀ ++ .field F.k :: R)
          (.adt T₂ n₂ false (some (αs', θ₂)) τs' ws ηs₂ none φ₂) root' := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨-, hτs, -, -, -, hτwf, -⟩ := hst.foldNode_m87D hs hT₂
  obtain ⟨hpath, hread, -, -, -, hreb, -, htv, -⟩ := id hst
  obtain ⟨hvα, hvτ⟩ := BC.Ty.ValidLifetimes_adt.mp htv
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
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α' (T_d₂.fieldTypesExists n₂ αs₂ τs₂ (ηs₂.map some))[j]
        (T_d₂.fieldTypesExists n₂ αs' τs' (ηs₂.map some))[j] :=
    fun Α' j hj _ => BC.TypeDecl.fieldTypesExists_subtype (Α := Α') (γs := ηs₂.map some)
      (n := n₂) (hD.consistent hT₂) (hD.wfVarianceCond hT₂) (hD.wellFormedCtors hT₂)
      (hD.wfCall hT₂) hok hlenα hα hlenτ (fun j hj => by
        unfold BC.TypeDecl.adtMode
        split
        · exact hcall j hj ‹_›
        · exact (hτ j hj).toSubtypeV) hτwf hwτ' j hj
  obtain ⟨hnwf, -⟩ := Env.nestedNodeL_wf_m104D hs F.hget F.hQ F.hrK F.hk hpath.loanSpine hread
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlenF, -, hty, -, -⟩ := hnwf
  cases hT.unique hT₂
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some,
    forall_const] at hlenF hty
  have hnew : (Value.adt T₂ n₂ false (some (αs', θ₂)) τs' ws ηs₂ none φ₂).toBC =
      .adt T₂ (αs'.map BC.LftVar.ofOpt) τs' := Value.toBC_adtF_m87D
  obtain ⟨Ω₁, hfr, -, hs₁, hrel, hcur₁, root', hget', hwr, hΩ₁⟩ := Env.realNestedRetargetW_m97D hs
    F.hcur F.hget F.hQ F.hrK F.hk hpath hread hlenα.symm hlenτ hc
    (fun _ => (BC.SubtypeTF.adt rfl rfl hT₂ hlenα hα hlenτ hτ hcall hwT' hwτj).toSubtype) hwτ'
    (fun α hα => BC.LftValidV_ofOpt.mp (hvα _ (List.mem_map_of_mem hα))) hvτ
    (fun T_d hT' j hj hj' => by
      cases hT'.unique hT₂
      have hjo : j < (T_d₂.fieldTypesExists n₂ αs₂ τs₂ (ηs₂.map some)).length := hlenF ▸ hj
      exact BC.SubtypeM.trans (hty j hj hjo) (hfH _ j hjo hj'))
    (fun σ' hrep T_d hT hk' => by
      cases F.hT.unique hT
      exact (F.upTF_m490B (hreb _ σ' hrep (.refl hnew))).toSubtype)
  have hne : Env.NeutralStep_m76D D Δ Γ Ω Ω₁ :=
    hfr.neutral_m76D (fun hr => Value.read_sameFields_m75D hr)
      (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
        fun h => by simpa [Value.AnchorsContained] using h⟩)
      (fun r hr => by simpa [Value.resFalseLoans] using hr)
      Value.MbFoldBack_m119D.retarget_m119D
      (by simp [Value.openMbCount]) (by simp [Value.rlTrueCount]) (by simp [Value.openNodes_m72D])
      (fun hff => F.stepFF_m493B hpath hread hwr hΩ₁
        (fun hN => ⟨Value.FFRoot.reheadVariance (φ := φ₂) (φ' := φ₂) hT₂ hok hlenα hα hlenτ (fun j hj => by
          unfold BC.TypeDecl.adtMode
          split
          · exact hcall j hj ‹_›
          · exact (hτ j hj).toSubtypeV) hτwf hwτ' hN.1, hN.2⟩)
        (fun σ' hrep => (hreb _ σ' hrep (.refl hnew)).toSubtype) hff)
  exact ⟨Ω₁, hne.neutralJ_m97D hfr (by rw [Value.openNodesP_adt_m92C, Value.openNodesP_adt_m92C])
    (by simp only [Value.foldedCnt_m81D]) (by simp only [Value.visShr_m81D]),
    hfr.openNodesA_eq_m392B (by simp only [Value.openNodesA_m363I]), hs₁, hrel, hcur₁,
    root', hget', hwr⟩

/-- **S2 (retarget) — Subtype-Adt at a nested fold: the header retarget as an order-neutral step**
    (proved; round m87D's `Env.descTA5_m87D` at the order, at a state with or without the `⊥`
    closure). `Env.descTAFirst_m76D` with the field-type subtyping induced by the headers derived
    (`BC.TypeDecl.fieldTypesExists_subtype`); the step keeps the whole key of the order (the
    fields do not change: round m79C's count by `Value.openNodesP_adt_m92C`, the two counts by
    `Env.FoldFieldRewrite.counts_m81D`). Afterwards the binding's root is the write of the
    retargeted node at the node's path. -/
theorem Env.descTAJ_m97D {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {n₂ : Nat} {αs₂ αs' : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs' : List BC.Ty} {ws : List Value} {ηs₂ : List Lifetime} {φ₂ : Bool}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
      (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂) Rrest π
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
    ∃ Ω₁, Env.NeutralJ_m92C Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω Ω₁ ∧
      Env.RealState_m68D D Δ Γ Ω₁ ∧ Env.RealRel_m68D Ω Ω₁ ∧
      i < Ω₁.curFrame.bindings.length ∧
      ∃ (root' : Value), Ω₁.bindings[i]? = some (.named F.x, root') ∧
        Write F.root (F.Q₀ ++ .field F.k :: R)
          (.adt T₂ n₂ false (some (αs', θ₂)) τs' ws ηs₂ none φ₂) root' := by
  obtain ⟨Ω₁, h1, -, h2⟩ := Env.descTAJA_m392B hs F hst hT₂ hlenα hα hlenτ hτ hcall hwT'
  exact ⟨Ω₁, h1, h2⟩

end BorrowCheck.LLBCA

end
