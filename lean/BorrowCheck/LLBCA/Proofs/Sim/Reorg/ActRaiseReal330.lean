module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ActRaiseProducer276
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesDesign117
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx111At
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.SubtypeAtLoanSet

/-!
# S2-4: the generic content realization at an ActRAISE leaf (round m335A, port of m330I)

`reports/bc3-wI-m330.md` cp. 4.1 / 4.4 (kernel-checked scratch
`bcsr-par/int/lean/BorrowCheck/LLBCA/Proofs/Tests/M330IRealScratch.lean`), ported in round m335A
(`reports/bc3-wA-m335.md`, R1) after the `act_realized` clause of `Env.FoldFieldRewriteAt_m109C` was
dropped (so the scratch's only extra premise, `hact`, is gone).

The generic producer of a realized content is the BC→LLBCα subtyping transport
(`Value.actLiftContent_m117C`) followed by `Value.strictify` — the pipeline round m117C built for
ACT-LIFT. It realizes any well-formed valid content `c` whose view is below a target
`mut_loan β' F` (at a retargeting index) as a `c'` with `c ≤ c'` (LLBCα, at ONE loan set
`Λ ⊇ c.loanSet`), `c'.toBC = mut_loan β' F` exactly, strictly well formed, valid, its unreserved
loans and fold anchors kept (`Value.contentRealAt_m330I`). Against m276A's
`Value.ContentRealTo_m276A` it lacks the subtyping at every loan set (the transport may pick fresh
shared loans) and the borrow clause `hxr`; so the raise leaf on it is the loan-set step
`Env.FoldFieldRewriteAt_m109C`, whose `reorg` (`Env.foldFieldRewrite_reorg_at_m109C`) needs neither
(`Env.actRaise_raiseReal_m330I`).

Use: the REAL-at-call of design D-A (`reports/bc3-wI-m330.md` cp. 6, D-A.2), which buries the
slots of lifetimes about to be hidden in activated content. Not used by the exit (the exit's SYNC
keeps the content, `Env.actLower_sync_m335A`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- Proof-only (m330I): **`c'` realizes `c` exactly at `mut_loan β' F`, at the loan set `Λ`**. -/
def Value.ContentRealAt_m330I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (Λ : Finset LoanId) (c c' : Value) (β' : Option Lifetime) (F : BC.Ty) : Prop :=
  Subtype D Δ Γ Α Λ c c' ∧ c'.toBC = .mutLoan β' F ∧ c'.WellFormed D Δ Γ Α ∧
    c'.AllValidLifetimes Γ ∧ c.ResKept c' ∧ c.ACKept c'

/-- **S2-4: the generic producer** (transport, then strictification). -/
theorem Value.contentRealAt_m330I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α' Α : BC.LftSet} {Λ : Finset LoanId} {c : Value} {β' : Option Lifetime} {F : BC.Ty}
    (hD : D.WellFormed) (hΛ : c.loanSet ⊆ Λ) (hwf : c.WellFormed D Δ Γ Α)
    (hval : c.AllValidLifetimes Γ) (hv : BC.Ty.ValidLifetimes Γ (.mutLoan β' F))
    (hsub : BC.Subtype D Δ.toBC Γ Α' c.toBC (.mutLoan β' F)) (hre : BC.AlphaRetarget Γ Α' Α)
    (hHL : c.HiddenLive Γ) (hAD : c.AnchorsDead Γ) :
    ∃ c', Value.ContentRealAt_m330I D Δ Γ Α Λ c c' β' F := by
  obtain ⟨v₁, hs, hto, hw, hv₁, hk⟩ :=
    Value.actLiftContent_m117C hD hΛ hwf hval hv hsub hre hHL hAD
  obtain ⟨hw', hs'⟩ := Value.strictify hD hw hv₁ (hs.strictIslands hwf.strictIslands)
  refine ⟨v₁.strictView, .transRule hs (hs' _), ?_, hw', Value.strictView_allLive hv₁, ?_, ?_⟩
  · rw [Value.strictView_toBC, hto]
  · obtain ⟨-, hkr, -⟩ := hk
    exact Value.ResKept.trans hkr (Value.resKept_strictView v₁)
  · obtain ⟨-, -, hka⟩ := hk
    exact Value.ACKept.trans hka (Value.acKept_strictView v₁)

/-- The raise's LLBCα leaf at one loan set (`Subtype.actRaise_leaf_m264I` at `Λ`). -/
theorem Subtype.actRaise_leafAt_m330I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {a a' β β' : Option Lifetime}
    {τ_p τ_c τ_f τ_p' τ_c' τ_f' : BC.Ty} {c c' : Value}
    (hhdr : BC.Subtype D Δ.toBC Γ Α (.resLoan a τ_p τ_c β τ_f) (.resLoan a' τ_p' τ_c' β' τ_f'))
    (hdead : BC.LftDead Γ a') (hc : Subtype D Δ Γ Α Λ c c')
    (hre : BC.Subtype D Δ.toBC Γ Α c'.toBC (.mutLoan β' τ_f')) :
    Subtype D Δ Γ Α Λ (.activatedResLoan a τ_p τ_c β τ_f c)
      (.activatedResLoan a' τ_p' τ_c' β' τ_f' c') :=
  .activatedResLoan rfl rfl hhdr hdead hc hre

/-- **The ActRAISE raise leaf with a REALIZED content** (m330I; m276A's `Env.actRaise_raise_m276A`
    with `Value.ContentRealTo_m276A` replaced by the transport's output, the step by its loan-set
    form `Env.FoldFieldRewriteAt_m109C`): the same premises as m276A's raise leaf (round m335A: the
    scratch's `act_realized` premise `hact` is gone with the clause). Conclusion: the realized
    content, the step and the `reorg` bundle of `Env.foldFieldRewrite_reorg_at_m109C`. -/
theorem Env.actRaise_raiseReal_m330I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) {i : Nat} {x : String} {root : Value}
    {Q₀ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {P : PathElems} {a β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {c : Value}
    {T_d : BC.TypeDecl} {α' β' : Option Lifetime} {P' C' F : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P (.activatedResLoan a τ_p τ_c β τ_f c))
    (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hreb : ∀ w σ', BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS P)
        (Value.activatedResLoan a τ_p τ_c β τ_f c).toBC w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
        (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
          (PathElems.toBCS P)) w (.resLoan α' P' C' β' F) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hwfQ : (BC.Ty.resLoan α' P' C' β' F).WellFormed D Δ.toBC)
    (hvQ : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.resLoan α' P' C' β' F))
    (hhdr : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
        (PathElems.toBCS P)) (.resLoan a τ_p τ_c β τ_f) (.resLoan α' P' C' β' F))
    (hle : BC.LftLe (Env.hctx Γ Ω) α' a)
    (hpre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
        (PathElems.toBCS P)) (.mutLoan β τ_f) (.mutLoan β' F)) :
    ∃ c', Value.ContentRealAt_m330I D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
        Ω.loanSet c c' β' F ∧
      ∃ Ω', Env.FoldFieldRewriteAt_m109C D Δ Γ (.activatedResLoan a τ_p τ_c β τ_f c)
          (.activatedResLoan a P' C' β' F c') Ω Ω' ∧
        Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
        Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧
        Ω'.anchors = Ω.anchors := by
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨hnwf, halN, hHLN, hADN⟩ := Env.foldFieldNode_facts_m276A hwf hhw hget hQ₀ hrK hk hP hrN
  have hret := Env.alphaS_retarget_m276A hwf hget hrK hk hP
  obtain ⟨hda, hNty, hcwf, hcty⟩ := hnwf
  obtain ⟨hva, -, hvc, -, -, -⟩ := halN
  obtain ⟨hcPC, hcPF, hwP', hwC', hwF, -, hclβ'⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwfQ
  obtain ⟨-, hvβ'V, hvP', hvC', hvF⟩ := BC.Ty.ValidLifetimes_resLoan.mp hvQ
  have hvβ' := hvβ'V
  rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt] at hvβ'
  obtain ⟨-, -, -, -, -, hclα, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hNty
  -- the BC target of the content: the node's own re-check, then the raise of the re-check type
  have hsubc : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
      c.toBC (.mutLoan β' F) := .trans hcty (hpre.retarget_alpha hret)
  have hvmF : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.mutLoan β' F) :=
    BC.Ty.ValidLifetimes_mutLoan.mpr ⟨hvβ'V, hvF⟩
  -- the content's facts at the node (HiddenLive / AnchorsDead go down to the content)
  have hHLc : c.HiddenLive (Env.hctx Γ Ω) := by
    intro η hη
    exact hHLN η (by simpa [Value.hidden] using hη)
  have hADc : c.AnchorsDead (Env.hctx Γ Ω) := by
    simpa only [Value.AnchorsDead] using hADN
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrAll : Read root (Q₀ ++ .field k :: P) (.activatedResLoan a τ_p τ_c β τ_f c) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hΛ : c.loanSet ⊆ Ω.loanSet :=
    EnvRead.loanSet_subset (EnvRead.base (π := ⟨i, Q₀ ++ .field k :: P ++ [.loan]⟩) hl
      (hrAll.append Read.arlContent_m276A))
  -- S2-4: the realized content
  obtain ⟨c', hc'⟩ := Value.contentRealAt_m330I hD hΛ hcwf hvc hvmF hsubc
    BC.AlphaRetarget.same hHLc hADc
  obtain ⟨hcc', hex, hwc', hvc', hres, hack⟩ := hc'
  refine ⟨c', ⟨hcc', hex, hwc', hvc', hres, hack⟩, ?_⟩
  have hhdr' : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
      (.resLoan a τ_p τ_c β τ_f) (.resLoan a P' C' β' F) :=
    .trans (hhdr.retarget_alpha hret) (.resLoan rfl rfl (.deadLe hda) .refl .refl .refl .refl)
  have hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
      c'.toBC (.mutLoan β' F) := by
    rw [hex]
    exact .refl
  have hxwf : (Value.activatedResLoan a P' C' β' F c').WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P) := by
    unfold Value.WellFormed
    exact ⟨hda, BC.Ty.WellFormed.resLoan_iff.mpr ⟨hcPC, hcPF, hwP', hwC', hwF, hclα, hclβ'⟩,
      hwc', hre⟩
  have hxal : (Value.activatedResLoan a P' C' β' F c').AllValidLifetimes (Env.hctx Γ Ω) := by
    unfold Value.AllValidLifetimes
    exact ⟨hva, hvβ', hvc', hvP', hvC', hvF⟩
  obtain ⟨f', hwP⟩ := read_write_exists hrN (Value.activatedResLoan a P' C' β' F c')
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hfre : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := fun T_d' hT' _ => by
    cases hT.unique hT'
    exact (hreb _ _ (Write.toBC_replaceAt_struct P hP hrN hwP)
      (.resLoan (by simp [Value.toBC]) rfl hle .refl (.refl rfl) (.refl rfl) (.refl rfl)
        hwP')).toSubtype
  have hleaf := Subtype.actRaise_leafAt_m330I (Λ := Ω.loanSet) hhdr' hda hcc' hre
  have hFR : Env.FoldFieldRewriteAt_m109C D Δ Γ (.activatedResLoan a τ_p τ_c β τ_f c)
      (.activatedResLoan a P' C' β' F c') Ω (Ω.update i out) :=
    ⟨i, x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hcur, hget, hQ₀, hrK, hwK,
      Value.StructAlong.loanSpine P hP, hrN, hwP, hleaf, hxwf, hxal, hfre, rfl⟩
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨hr, hwf', hac', hcc'', hbc, -, hh, ha⟩ :=
    Env.foldFieldRewrite_reorg_at_m109C hwf hhw hacyc hcc hk hget hQ₀ hrK hwK
      (Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀)
      (Value.StructAlong.loanSpine P hP) hrN hwP hleaf hxwf hxal
      (fun hAD {Γa} => by
        have hd : c.AnchorsDead Γa := by simpa only [Value.AnchorsDead] using hAD Γa
        obtain ⟨h₁, h₂⟩ := hack hd
        exact ⟨fun _ => by simpa only [Value.AnchorsDead] using h₁,
          fun h => by
            simp only [Value.AnchorsContained] at h ⊢
            exact h₂ h⟩)
      hfre
  exact ⟨_, hFR, hr, hwf', hac', hcc'', hbc, hh, ha⟩

end BorrowCheck.LLBCA

end
