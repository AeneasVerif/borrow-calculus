module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitHideNormCarry599

/-!
# RC-X at the End exit: the carries (round m613B)

`reports/bc3-wB-m613.md`. The carries of the live step's contract `Env.ExitLiveStepCarryE_m115I`
across the composite RC write of the walk's ninth outcome (`Env.ExitRCWrite_m613B`,
`Reorg/EndLifetimes/ExitRC613.lean`; the outcome `Env.ExitRCOut_m613B` in `ExitLive.lean`). The RC
write is a current-frame update keeping the hidden lifetimes and anchor pairs: the outer-frame
carries are the generic current-frame ones (as HIDE-NORM's, `ExitHideNormCarry599.lean`); F‴ₕ by
its J-LEAF variant (`Env.FksViewHidUnprot_m112D.rcWrite_m613B`); `rb_hidden_eq` by the new
content's subtyping (round m617B, `Env.ExitRCWrite_m613B.rb`); the current frame's anchor form by the new container (no activated reserved
loan) or the outcome's gate on the root; the walk's cover: a subject not at or below the written
position is the source's ((CF): no crossed subject), one at or below by the write's gate.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

namespace Env.ExitRCWrite_m613B

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String} {root out : Value}
  {Q : PathElems} {e : PathElem} {K K' c c' : Value}

theorem outBindings_m613B (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c') :
    (Ω.update i out).outFrames.bindings = Ω.outFrames.bindings := by
  rw [Env.outFrames_update_of_lt Ω i out h.cur]

/-- **The End kit across an RC write**: the landing clauses and the kill-step half by the
    current-frame update; F‴ₕ by the write's gate (`Env.FksViewHidUnprot_m112D.rcWrite_m613B`). -/
theorem endKit_m613B (hk : Env.EndKit_m196C D Δ Γ Ω) (hcore : Env.SimInvariantCore D Δ Γ Ω)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors)
    (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c') :
    Env.EndKit_m196C D Δ Γ (Ω.update i out) := by
  have hanc' : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  have hHid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
  exact ⟨hk.loansLandedOuter.updateCur_m350B h.get h.cur hHid hanc',
    hk.promiseLandedOuter.updateCur_m350B h.get h.cur hHid hanc',
    hk.simKitKS.updateCur_m561A hcore.visNS_m216A h.lookup h.cur hhid hanc',
    hk.fksViewHidUnprot.rcWrite_m613B h hhid hanc⟩

/-- P3-N across an RC write (a current-frame write). -/
theorem tuN_m613B (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c')
    (L Φ : Nat → Finset Lifetime) (hP3 : Env.TrackedUnexposed D L Φ Ω) :
    Env.TrackedUnexposed D L Φ (Ω.update i out) :=
  hP3.update_cur_m453B h.get h.cur

/-- P3-X across an RC write (a current-frame write). -/
theorem tuX_m613B (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c')
    (L Φ : Nat → Finset Lifetime) (hP3 : Env.TrackedUncrossableX D L Φ Ω) :
    Env.TrackedUncrossableX D L Φ (Ω.update i out) :=
  hP3.update_cur_m453B h.get h.cur

/-- `outer_mb_syn` across an RC write (a current-frame write). -/
theorem mb_m613B {Γ' : BC.LftCtx} {E : Env}
    (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c')
    (hP : Env.OuterMbSynIn_m367B Γ' E Ω) : Env.OuterMbSynIn_m367B Γ' E (Ω.update i out) :=
  hP.of_outFrames_m367B h.outBindings_m613B

/-- `outer_nf_syn` across an RC write (a current-frame write). -/
theorem nf_m613B {Γ' : BC.LftCtx} {E : Env}
    (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c')
    (hP : Env.OuterNFSynInA_m402A Γ' E Ω) : Env.OuterNFSynInA_m402A Γ' E (Ω.update i out) :=
  hP.of_outFrames_m402A h.outBindings_m613B

/-- The per-depth step across an RC write (a current-frame write). -/
theorem synStep_m613B (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c')
    (hH : ∀ x ∈ Ω.hidden, x ∈ (Ω.update i out).hidden)
    (hA : ∀ p ∈ Ω.anchors, p ∈ (Ω.update i out).anchors) :
    Env.SynStep_m372B Ω (Ω.update i out) := by
  have hoff : ∀ k, Call.Env.outOffset k (Ω.update i out) = Call.Env.outOffset k Ω := fun k =>
    Env.outOffset_update_m372B k Ω i out
  exact ⟨fun F k hK => Env.MbSynK_m372B.of_N_m372B
      (hK.update_lt_m372B' (lt_of_lt_of_le h.cur (Env.curLen_le_outOffset_m372B k Ω)))
      (hoff _) hH hA,
    fun F k hK => Env.NfSynK_m372B.of_N_m372B
      (hK.update_lt_m372B' (lt_of_lt_of_le h.cur (Env.curLen_le_outOffset_m372B k Ω)))
      (hoff _) hH hA⟩

/-- OSV across an RC write (a current-frame update). -/
theorem osv_m613B (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c')
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors)
    (hs : Env.OuterStructViews_m146D Γ Ω) : Env.OuterStructViews_m146D Γ (Ω.update i out) :=
  hs.updateCur_m475B h.get h.cur hhid fun p => by rw [hanc]

/-- The gated forms across an RC write (a current-frame update keeping the hidden lifetimes and
    the anchor pairs). -/
theorem rforms_m613B {k : Nat} {S H : Finset Lifetime}
    (hR : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω)
    (hU : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors)
    (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c') :
    Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) (Ω.update i out) :=
  hR.updateCur_m561A hU h.lookup h.cur hhid fun p => by rw [hanc]

/-- **`rb_hidden_eq` across an RC write**: the new content keeps the value-level form (round m617B:
    by its subtyping, `Env.ExitRCWrite_m613B.rb`). -/
theorem rb_m613B {H : List Lifetime} (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c')
    (hrb : Env.RbOn_m418B H Ω) : Env.RbOn_m418B H (Ω.update i out) := by
  have hroot : root.RbEqOn H := hrb (_, root) (List.mem_of_getElem? h.get)
  have hnew : c'.RbEqOn H := h.rb H (hroot.read h.readAll)
  intro p hp
  rcases Env.mem_bindings_update_m418B hp with h' | h'
  · exact hrb p h'
  · exact h' ▸ hroot.write hnew h.writeAll

/-- **An RC write keeps the current frame's anchor form**: the new container is no activated
    reserved loan (`Env.CurAnchHard_m205B.write_leaf_m211B`: no visible child), or the root's
    form goes across (the outcome's gate). -/
theorem curAnchHard_m613B {E : String → Prop}
    (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c')
    (hanc : (Ω.update i out).anchors = Ω.anchors)
    (hg : (∀ a τ_p₁ τ_c₁ β τ_f c₀, K' ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) ∨
      (root.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω) → out.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω)))
    (hc : Env.CurAnchHard_m205B Γ E Ω) : Env.CurAnchHard_m205B Γ E (Ω.update i out) := by
  rcases hg with hnK | hgate
  · exact hc.write_leaf_m211B (π := ⟨i, Q⟩) (.base h.lookup h.readK) (.base h.lookup h.writeK rfl)
      (fun e' => h.ct'.visibleChildAt_none e') hnK fun p => by rw [hanc]
  · refine hc.update_m211B (Env.prot_congr_perm rfl fun p => by rw [hanc]).symm.subset
      fun x' root' hget hroot => ?_
    have hl' : Ω.lookup i = some root' := by
      have hlt : i < Ω.curFrame.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
      rw [Env.curFrame_bindings_getElem? hlt] at hget
      simp [Env.lookup, hget]
    rw [h.lookup] at hl'
    cases hl'
    exact hgate hroot

end Env.ExitRCWrite_m613B

/-- **The walk's cover across an RC write** (round m613B; the twin of
    `Env.WalkCov_m437A.hideNormWrite_m599B`). A subject not at or below the written position is
    the source's with the same content ((CF): no crossed subject), its pin path, pinnability,
    invisibility and shape going back across the write; the cover's visible node is above the
    invisible written position (`Env.CovAt_m437A.write_invisible_m590A`). A subject at or below the
    written position is in the new content: the write's gate `cov`. -/
theorem Env.WalkCov_m437A.rcWrite_m613B {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : String → Prop}
    {Ω : Env} {i : Nat} {x₀ : String} {root out : Value} {Q : PathElems} {e : PathElem}
    {K K' c c' : Value} (hcv : Env.WalkCov_m437A D Δ Γ E Ω)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors)
    (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x₀ root out Q e K K' c c') :
    Env.WalkCov_m437A D Δ Γ E (Ω.update i out) := by
  have hr := h.readAll
  have hw := h.writeAll
  have hnvW : ¬ root.VisibleAlong (Q ++ [e]) := by
    have := h.not_visible []
    rwa [List.append_nil] at this
  have hhid' : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
  have hanc' : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  intro π x root' ℓ α₀ α τ_p_0 τ_p w₁ hsub
  obtain ⟨hcur, hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv, harl⟩ := hsub
  have hP : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc'
  have hch : Env.chain (Ω.update i out) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm hhid' hanc' α₀
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := Env.hctx_congr hhid' hanc'
  rw [hK]
  rw [hP] at hα₀p hαp
  rw [hhid' α₀] at hα₀
  rw [hhid' α] at hα
  rw [hch] at hal
  have hcur' : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [Env.curFrame_bindings_length_update] at hcur
  rw [Env.bindings_update Ω i out h.get] at hget'
  by_cases hπi : π.pos = i
  swap
  · rw [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    exact hcv π x root' ℓ α₀ α τ_p_0 τ_p w₁
      ⟨hcur', hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv, harl⟩
  rw [hπi, List.getElem?_set_self (List.getElem?_eq_some_iff.mp h.get).1] at hget'
  simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hget'
  obtain ⟨rfl, rfl⟩ := hget'
  have hget₀ : Ω.bindings[π.pos]? = some (.named x₀, root) := hπi ▸ h.get
  by_cases hS : ∀ U, π.projs ≠ (Q ++ [e]) ++ U
  · /- not at or below the written position -/
    have hal₀ : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs := by
      intro P₁ e₁ P₂ y₁ hP₁ hy hb
      have hQ₁ : ∀ U₁, P₁ ≠ (Q ++ [e]) ++ U₁ := fun U₁ hU₁ =>
        hS (U₁ ++ e₁ :: P₂) (by rw [hP₁, hU₁, List.append_assoc])
      obtain ⟨y', hy', hrel'⟩ := Write.read_fwd_nonext hw hr hQ₁ hy
      refine hal P₁ e₁ P₂ y' hP₁ hy' ?_
      rcases hrel' with rfl | ⟨T', hWT, hwT, -⟩
      · exact hb
      · cases T' with
        | nil => exact (hQ₁ [] (by simp [hWT])).elim
        | cons e₂ T' => exact ((Write.head_cons hwT).1 _).mpr hb
    have hnv₀ : ¬ root.VisibleAlong π.projs := fun hv' => hnv ((hw.visibleAlong_nonext hS).mpr hv')
    have harl₀ : root.ArlFml_m456A π.projs := Value.arlFml_back_nonext_m456A hw hr hS hpa harl
    obtain ⟨m, hm₀, hrel⟩ := Write.read_back_nonext hw hr hS hrr
    have hpa₀ : root.PinAlong π.projs := hw.pinAlong_back hpa hS
    obtain rfl : m = .mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w₁ := by
      rcases hrel with he | ⟨T, hWT, hwT, -⟩
      · exact he.symm
      · cases T with
        | nil => exact (hS [] (by rw [hWT]; simp)).elim
        | cons e₁ T' =>
            obtain ⟨w₀, rfl, -, rfl⟩ := Write.cons_inv_mutBorrow hwT
            exact (Env.CrossNonSubj_m230I.noSubj_m437A h.cf h.get hWT hm₀ hα₀ hα₀p hal₀).elim
    have hcov := hcv π x₀ root ℓ α₀ α τ_p_0 τ_p w₁
      ⟨hcur', hnE, hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p, hα, hαp, hnv₀, harl₀⟩
    exact hcov.write_invisible_m590A hr hw hnvW
  /- at or below the written position: in the new content, the write's gate -/
  push Not at hS
  obtain ⟨U, hU⟩ := hS
  rw [hU] at hrr ⊢
  obtain ⟨m, hm, hmU⟩ := hrr.split
  obtain rfl := Read.det hm hw.readback
  exact h.cov U ℓ α₀ α τ_p_0 τ_p w₁ hmU hα₀ hα₀p hα hαp

end BorrowCheck.LLBCA

end
