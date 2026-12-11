module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesUE126Down
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGE123

@[expose] public section

/-! # UNFOLD-ERASE: `hideNt` and `botStruct` closed (round m126D)

Proof-only (`reports/bc3-wD-m126.md`, task B; design `reports/bc3-wC-m117.md` cp. 5 (b),
`reports/bc3-wD-m123.md` cp. 6). At a nested folded structure `N = T⟨αs, τs⟩{ws}` (no existential,
no anchor) read on a loan path of a fold site's field, ONE step of the class `rewriteAt` unfolds
`N` in place and rewrites each field by a VGE realizing (at `N`'s value index) an erasure guided
toward the field's DECLARED type (`Value.vgeGuided_m123D`): the new fields' views are below the
declared field types at `∅`, so the new node's view is below `N`'s at `∅` (Subtype-Cons-Adt) —
that is all the re-check of the enclosing field needs:

* at a descent state (`hideNt`): `u ≤ N ≤ t` at the derivation's index `Αn`, then the state's
  rebuild (`Env.hideNtUnc_m126D`);
* in the `⊥` mode (`botStruct`): `u` is forgettable at the mode's index by Forgettable-Subtype
  from `N`'s forgettability, then the mode's rebuild (`Env.botStructUnc_m126D`).

No case split on covered readers, stored types or deeper folds (round m116C's c2 / c3), no
`Value.UncHyp_m91D`, no replay. The decrease is the fifth component of `Env.lt6_m97D`: the first
four counts are equal (VGE keeps them, `Value.VGE_m123D.sixLe`), the number of folded nodes drops
(`N` itself is unfolded; the fields' do not rise). The class side conditions are VGE lemmas:
LLBCα leaf (`.subtype`), strict well-formedness (`.wf`), validity (`.valid`), anchors, unreserved
loans, and the rider at F‴ₕ's contexts (`Value.VGE_m123D.riderK_m126D`). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- **UNFOLD-ERASE, the step** (round m126D, proved): at a nested folded structure read on a loan
    path `R` of a fold site's field, if the enclosing field re-checks for every new node whose view
    is below `N`'s at `∅` (`hre`; the state's or the mode's rebuild), the in-place unfold with
    VGE'd fields is a step of the class `rewriteAt` lowering `Env.lt6_m97D`. -/
theorem Env.unfoldErase_m126D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {R : PathElems}
    {R' : BC.PathElems} {T : String} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {ws : List Value} {φ : Bool} {T_d : BC.TypeDecl}
    (hpath : F.fld.SLPathB_m82A b R R')
    (hread : Read F.fld R (.adt T 0 false (some (αs, θ)) τs ws [] none φ))
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists 0 = [])
    (hre : ∀ (w : Value) (σ' : BC.Ty), BC.Ty.LoanReplaceB_m82A b F.fld.toBC R'
        (Value.adt T 0 false (some (αs, θ)) τs ws [] none φ).toBC w.toBC σ' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC
        (Value.adt T 0 false (some (αs, θ)) τs ws [] none φ).toBC →
      w.toBC.WellFormed D Δ.toBC →
      w.toBC.shape = (Value.adt T 0 false (some (αs, θ)) τs ws [] none φ).toBC.shape →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk) :
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  set N : Value := .adt T 0 false (some (αs, θ)) τs ws [] none φ
  have hP : F.fld.LoanSpineAlong false R := hpath.loanSpine
  obtain ⟨hNwf, hNal, hNhl⟩ := Env.spineNode_wf_m81D hs F.hget F.hQ F.hrK F.hk hP hread
  set V := Value.alphaAt Γh (Value.alphaAt Γh ∅ F.root F.Q₀) F.fld R
  /- the node's declared layout -/
  have hNwf' := hNwf
  obtain ⟨T_d', hT', -, -, -, hn, -, -, hlen, -, -, hvs, -⟩ := hNwf'
  cases hT'.unique hT
  have he : T_d.fieldTypesExists 0 αs τs (([] : List Lifetime).map some) =
      T_d.fieldTypes 0 αs τs := by
    rw [List.map_nil, show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
      BC.TypeDecl.fieldTypesExists_replicate_none]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlen
  rw [he] at hlen
  have hNw : N.toBC.WellFormed D Δ.toBC := (hNwf.weak hD).toBCWF
  have hco : N.toBC = .adt T (αs.map BC.LftVar.ofOpt) τs := Value.toBC_adtF_m87D
  have hNw' := hNw
  rw [hco] at hNw'
  obtain ⟨⟨T_d'', hT'', hα, harity⟩, -, -⟩ := BC.Ty.WellFormed.adt_iff.mp hNw'
  cases hT''.unique hT
  /- the fields: each realizes an erasure guided toward its declared field type -/
  have hfv := Env.nestedStructFields_m113C hs F hpath hread hT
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
  /- the rewrite -/
  obtain ⟨f', hwP⟩ := read_write_exists hread u
  obtain ⟨out, hwK⟩ := read_write_exists F.hrK
    (.adt F.T F.n false (some (F.αs, F.θ₀)) F.τs (F.vs.set F.k f') F.ηs none F.φ)
  have hfr : Env.FoldFieldRewrite D Δ Γ N u Ω (Ω.update i out) :=
    ⟨i, F.x, F.root, out, F.Q₀, F.T, F.n, F.αs, F.θ₀, F.τs, F.vs, F.ηs, F.φ, F.k, F.hk, R, f',
      F.hcur, F.hget, F.hQ, F.hrK, hwK, hP, hread, hwP, fun Λ => hvN.subtype Λ, hwu,
      hvN.valid hNal,
      fun T_d₀ hT₀ hk' => by
        cases F.hT.unique hT₀
        exact (F.upTF_m490B (hre u f'.toBC (hpath.write_toBC hread hwP) hdown hwuT hshape)).toSubtype, rfl⟩
  have hstep : Env.RealStepClass_m75D D Δ Γ Ω (Ω.update i out) :=
    .rewriteAt hfr.toAt_m109C (fun {Γa} => hvN.anchors Γa) hvN.resKept (hvN.riderK_m126D hD hNwf)
      fun hff => F.stepFF_m493B hpath hread
        (Write.append F.hrK (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl rfl hwP) hwK) rfl
        hvN.ffar_m490B (fun σ' h => (hre u σ' h hdown hwuT hshape).toSubtype) hff
  /- the decrease: the first four counts equal, the folded nodes one fewer -/
  have hsix := hvN.sixLe
  obtain ⟨-, -, -, -, hf5, -⟩ := Values.sixLe_m123D hl' fun j hj _ => (hv j hj).sixLe
  have hfold : u.foldedCnt_m81D < N.foldedCnt_m81D := by
    simp only [u, N, Value.foldedCnt_m81D, Bool.false_eq_true, if_false, if_true]
    omega
  have e1 := hfr.openMbCount_eq_m70D hsix.openMb
  have e3 := hfr.openNodesP_eq_m92C hsix.openP
  obtain ⟨-, c2⟩ := hfr.counts_m81D
  have hrAll : Read F.root (F.Q₀ ++ .field F.k :: R) N :=
    F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hread)
  have hwAll : Write F.root (F.Q₀ ++ .field F.k :: R) u out :=
    Write.append F.hrK (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl rfl hwP) hwK
  have hl : Ω.lookup i = some F.root := by simp [Env.lookup, F.hget]
  have e2 : (Ω.update i out).rlTrueCount + N.rlTrueCount = Ω.rlTrueCount + u.rlTrueCount :=
    EnvWrite.rlTrueCount_add (π := ⟨i, F.Q₀ ++ .field F.k :: R⟩) (.base hl hrAll)
      (.base hl hwAll rfl)
  have e4a := hwAll.openNodes_eq_m76D hrAll hsix.open72
  have e4b := Env.openNodes_update_m72D (out := out) F.hget
  exact ⟨Ω.update i out, .single hstep,
    .of_fifth e1 (by have := hsix.rlTrue; omega) e3 (by omega) (by omega)⟩

/-! ## The two rows -/

/-- **`hideNt` is closed** (round m126D, proved; was round m116C's `Env.HideNtUnc_m116C`,
    TRUE-argued): at a descent state at a nested folded structure, UNFOLD-ERASE is a step lowering
    the order; the new node is below `N`, hence below the target at `Αn`, and the state's rebuild
    re-checks the field. None of the residue's case premises is used. -/
theorem Env.hideNtUnc_m126D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) : Env.HideNtUnc_m116C D Δ Γ Ω := by
  intro b c i F P a u R R' T₂ αs₂ θ₂ τs₂ ws φ₂ Rrest π t Αn Γw T_d₂ hst hT₂ hex _ _ _
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hpath, hread, -, -, hNt, hreb, -⟩ := hst
  refine .inr (Env.unfoldErase_m126D hs F hpath hread hT₂ hex
    fun w σ' hrep hdown hww _ => hreb w.toBC σ' hrep ?_)
  exact BC.Subtype.toTransFree hD hww
    (BC.SubtypeM.trans (hdown.mono_alpha (Finset.empty_subset _)) hNt.toSubtype)

/-- **`botStruct` is closed, both kinds** (round m126D, proved; was round m116C's
    `Env.BotStructUnc_m116C`, TRUE-argued): in the `⊥` mode at a folded structure, UNFOLD-ERASE is a
    step lowering the order; the new node is forgettable at the mode's index by Forgettable-Subtype
    from the structure's own forgettability, and the mode's rebuild re-checks the field. -/
theorem Env.botStructUnc_m126D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {u : Value} :
    Env.BotStructUnc_m116C b D Δ Γ Ω i F P u := by
  intro V R R' Α' Rrest π T n hd τs vs ηs φ T_d hm _ _ hV hT hstr _ _ _
  obtain ⟨hpath, hread, hf, hreb⟩ := hm
  subst hV
  obtain ⟨hone, hex⟩ := hstr
  obtain ⟨hnwf, -⟩ := Env.nestedNodeL_wf_m104D hs F.hget F.hQ F.hrK F.hk hpath.loanSpine hread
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
  exact Env.unfoldErase_m126D hs F hpath hread hT hex fun w σ' hrep hdown hww hsh =>
    hreb w.toBC σ' hrep (.subtype (hdown.mono_alpha (Finset.empty_subset _)) hf) hww hsh

end BorrowCheck.LLBCA

end
