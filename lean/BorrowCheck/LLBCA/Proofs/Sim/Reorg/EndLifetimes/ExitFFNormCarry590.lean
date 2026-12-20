module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrCarryA512
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitFFNorm590
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkCovCarry463

/-!
# FN-X: the End-exit carries of FF-NORM (round m590A)

`reports/bc3-wA-m590.md`. The carries of the live step's contract `Env.ExitLiveStepCarryE_m115I`
across the FF-NORM write of the walk's seventh outcome (`Env.ExitFFNormStep_m590A`,
`Reorg/EndLifetimes/ExitFFNorm590.lean`); the NUNFOLD that follows is a cascade step, carried by the
cascade lemmas. FF-NORM is a current-frame update keeping the hidden lifetimes and anchor pairs:
the outer-frame carries are the generic current-frame ones (as SLR-W's, `SlrCarryA512.lean`); the
written fold has no visible child and is no activated node (the current frame's anchor form); a
reserved borrow of the new fold is one of the old fold's (the fields' interface); F‴ₕ goes across
by the K-rider, the crossed borrows being classified by (CF) (`Env.FksViewHidUnprot_m112D.rewriteCF_m590A`,
the (CF) twin of `Env.FksViewHidUnprot_m112D.rewriteNV_m375B`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ## F‴ₕ across a rewrite at a position with (CF) -/

/-- **F‴ₕ across a rewrite of a node of a named binding whose old node's mutable borrows are not
    visible, with (CF) at the written position** (round m590A; `Env.FksViewHidUnprot_m112D.rewriteNV_m375B`
    with its `hidden_pinned` (2) premise for the strict ancestors replaced by (CF): a hidden unprotected
    borrow strictly above the written position lies inside a fold hiding its chain). -/
theorem Env.FksViewHidUnprot_m112D.rewriteCF_m590A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out N u : Value} {π : PathElems}
    (h : Env.FksViewHidUnprot_m112D D Δ Γ Ω) (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, π⟩)
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hnvN : ∀ (R' : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read N R' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        ¬ root.VisibleAlong (π ++ R'))
    (hr : Read root π N) (hW : Write root π u out)
    (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N u) :
    Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i out) := by
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := Env.hctx_congr hH hA
  have hC : Env.chain (Ω.update i out) = Env.chain Ω :=
    funext fun a => Env.chain_congr_perm hH hA a
  have hPr : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hA
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hgeti : (Ω.update i out).bindings[i]? = some (.named x, out) := by
    rw [hbind, List.getElem?_set_self hlt]
  intro π_b ℓ α₀ a τ_p_0 τ_p w' hrd hvis hne hcase
  rw [hK]
  /- a fold of the new binding hiding the chain gives the target's exemption -/
  have hfi : ∀ {z : Lifetime} {S' : PathElems}, out.InsideFoldedHidingIn z (Env.chain Ω z) S' →
      (Ω.update i out).InsideFoldedHidingChain ⟨i, S'⟩ z := fun hin =>
    Env.insideFoldedHidingChain_iff_value.mpr ⟨_, out, hgeti, by rw [hC]; exact hin⟩
  /- a fold of the old binding hiding the chain -/
  have hfo : ∀ {z : Lifetime} {S' : PathElems}, Ω.InsideFoldedHidingChain ⟨i, S'⟩ z →
      root.InsideFoldedHidingIn z (Env.chain Ω z) S' := fun hi => by
    obtain ⟨b₀, v₀, hb₀, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
    have hb₀' : Ω.bindings[i]? = some (b₀, v₀) := hb₀
    rw [hget] at hb₀'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb₀')
    exact hin
  obtain ⟨k, S⟩ := π_b
  obtain ⟨b', u', hb', hrd'⟩ := EnvRead.iff_bindings.mp hrd
  by_cases hki : k = i
  · subst hki
    have hb'' : (Ω.update k out).bindings[k]? = some (b', u') := hb'
    rw [hgeti] at hb''
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb'')
    have hrd'' : Read out S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := hrd'
    by_cases hS : ∀ T, S ≠ π ++ T
    · obtain ⟨r, hrd0, hrel⟩ := hW.read_back_nonext hr hS hrd''
      rcases hrel with hrr | ⟨T, hπ, hwr, -⟩
      · subst hrr
        refine h ⟨k, S⟩ ℓ α₀ a τ_p_0 τ_p w' (EnvRead.iff_bindings.mpr ⟨_, root, hget, hrd0⟩)
          ?_ hne ?_
        · rintro ⟨y, v, hv, hvv⟩
          have hv' : Ω.bindings[k]? = some (.named y, v) := hv
          rw [hget] at hv'
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
          exact hvis ⟨x, out, hgeti, (hW.visibleAlong_nonext hS).mpr hvv⟩
        · rcases hcase with ⟨hh, hnp, hf⟩ | ⟨hh, hnp, hf⟩
          · rw [hPr] at hnp
            exact .inl ⟨List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh)), hnp,
              fun hi => hf (hfi ((hfo hi).nonext_m77B hW hr hS))⟩
          · rw [hPr] at hnp
            exact .inr ⟨List.mem_toFinset.mpr ((hH a).mp (List.mem_toFinset.mp hh)), hnp,
              fun hi => hf (hfi ((hfo hi).nonext_m77B hW hr hS))⟩
      · /- a strict ancestor of the rewritten node: no subject by (CF) -/
        exfalso
        cases T with
        | nil => exact hS [] (by simpa using hπ.symm)
        | cons e T' =>
            obtain ⟨w, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwr
            have hcf0 := hcf ⟨k, S⟩ (e :: T') ℓ α₀ (some a) τ_p_0 τ_p w
              (by simp only [hπ]; rfl) (List.cons_ne_nil _ _)
              (EnvRead.iff_bindings.mpr ⟨_, root, hget, hrd0⟩)
            rcases hcase with ⟨hh, hnp, hf⟩ | ⟨hh, hnp, hf⟩
            · rw [hPr] at hnp
              exact hf (hfi ((hfo (hcf0.1 ((hH α₀).mp (List.mem_toFinset.mp hh)) hnp)).nonext_m77B
                hW hr hS))
            · rw [hPr] at hnp
              exact hf (hfi ((hfo (hcf0.2 a rfl ((hH a).mp (List.mem_toFinset.mp hh))
                hnp)).nonext_m77B hW hr hS))
    · push Not at hS
      obtain ⟨T, rfl⟩ := hS
      obtain ⟨m, hm, hmT⟩ := Read.split hrd''
      rw [Read.det hm hW.readback] at hmT
      obtain ⟨R', w, hR', htr, hback⟩ := hmb.1 T ℓ α₀ a τ_p_0 τ_p w' hmT
      refine htr _ (h ⟨k, π ++ R'⟩ ℓ α₀ a τ_p_0 τ_p w
        (EnvRead.iff_bindings.mpr ⟨_, root, hget, hr.append hR'⟩) ?_ hne ?_)
      · rintro ⟨y, v, hv, hvv⟩
        have hv' : Ω.bindings[k]? = some (.named y, v) := hv
        rw [hget] at hv'
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
        exact hnvN R' ℓ α₀ (some a) τ_p_0 τ_p w hR' hvv
      · rcases hcase with ⟨hh, hnp, hf⟩ | ⟨hh, hnp, hf⟩
        · rw [hPr] at hnp
          exact .inl ⟨List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh)), hnp,
            fun hi => hf (hfi ((hfo hi).back_ext_m119D hW hr (hback α₀ _)))⟩
        · rw [hPr] at hnp
          exact .inr ⟨List.mem_toFinset.mpr ((hH a).mp (List.mem_toFinset.mp hh)), hnp,
            fun hi => hf (hfi ((hfo hi).back_ext_m119D hW hr (hback a _)))⟩
  · have hne' : (Ω.update i out).bindings[k]? = Ω.bindings[k]? := by
      rw [hbind, List.getElem?_set_ne (Ne.symm hki)]
    have hb'' : Ω.bindings[k]? = some (b', u') := by
      rw [← hne']
      exact hb'
    have hfold_fwd : ∀ z, Ω.InsideFoldedHidingChain ⟨k, S⟩ z →
        (Ω.update i out).InsideFoldedHidingChain ⟨k, S⟩ z := fun z hi => by
      obtain ⟨b₀, v₀, hb₀, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
      refine Env.insideFoldedHidingChain_iff_value.mpr ⟨b₀, v₀, ?_, ?_⟩
      · exact (show (Ω.update i out).bindings[(⟨k, S⟩ : Path).pos]? = _ from hne').trans hb₀
      · rw [hC]
        exact hin
    refine h ⟨k, S⟩ ℓ α₀ a τ_p_0 τ_p w' (EnvRead.iff_bindings.mpr ⟨b', u', hb'', hrd'⟩)
      (fun ⟨y, v, hv, hvv⟩ => hvis ⟨y, v, hne'.trans hv, hvv⟩) hne ?_
    rcases hcase with ⟨hh, hnp, hf⟩ | ⟨hh, hnp, hf⟩
    · rw [hPr] at hnp
      exact .inl ⟨List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh)), hnp,
        fun hi => hf (hfold_fwd α₀ hi)⟩
    · rw [hPr] at hnp
      exact .inr ⟨List.mem_toFinset.mpr ((hH a).mp (List.mem_toFinset.mp hh)), hnp,
        fun hi => hf (hfold_fwd a hi)⟩

/-! ## The carries of the FF-NORM write -/

namespace Env.ExitFFNormStep_m590A

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}

/-- FF-NORM is a current-frame update. -/
theorem cur (h : Env.ExitFFNormStep_m590A D Δ Γ Ω Ω') :
    ∃ i out, i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out := by
  obtain ⟨i, x, root, out, W, T, n, αs, θ₀, τs, vs, vs', φ, -, hi, -, -, -, -, -, -, -, -, -, -,
    -, rfl⟩ := h
  exact ⟨i, out, hi, rfl⟩

theorem outBindings_m590A (h : Env.ExitFFNormStep_m590A D Δ Γ Ω Ω') :
    Ω'.outFrames.bindings = Ω.outFrames.bindings := by
  obtain ⟨i, out, hi, rfl⟩ := h.cur
  rw [Env.outFrames_update_of_lt Ω i out hi]

/-- **The End kit across FF-NORM**: the landing clauses and the kill-step half by the current-frame
    update; F‴ₕ by the K-rider with (CF) (`Env.FksViewHidUnprot_m112D.rewriteCF_m590A`). -/
theorem endKit_m590A (hk : Env.EndKit_m196C D Δ Γ Ω) (hcore : Env.SimInvariantCore D Δ Γ Ω)
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.ExitFFNormStep_m590A D Δ Γ Ω Ω') : Env.EndKit_m196C D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, W, T, n, αs, θ₀, τs, vs, vs', φ, hget, hi, -, hnvW, hrK, hwK, htup, -,
    -, -, -, hrider, hcf, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hanc' : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  have hHid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
  refine ⟨hk.loansLandedOuter.updateCur_m350B hget hi hHid hanc',
    hk.promiseLandedOuter.updateCur_m350B hget hi hHid hanc',
    hk.simKitKS.updateCur_m561A hcore.visNS_m216A hl hi hhid hanc',
    hk.fksViewHidUnprot.rewriteCF_m590A hcf hget hHid hanc' ?_ hrK hwK hrider,
    hk.curHiddenPinned2V.writeOfSub_m216A hget hrK hwK hhid hanc'
      fun U ℓ α₀ b τ0 τp w hmU hal hcur hb => ?_⟩
  · intro R' ℓ α₀ α τ_p_0 τ_p w hR' hv
    cases R' with
    | nil => cases hR'.det (.base rfl rfl)
    | cons e R' =>
        exact Value.not_visibleAlong_folded_m590A e R' ((Read.visibleAlong_append hrK _).mp hv).2
  · cases U with
    | nil => cases Read.det (.base rfl rfl) hmU
    | cons e U' =>
        have hrt' : Read (.tuple vs') (e :: U') (.mutBorrow ℓ α₀ (some b) τ0 τp w) :=
          Value.read_adt_tuple_m574B.mp hmU
        obtain ⟨_, y, hry, hvy⟩ := Value.VGE_m123D.read_back (e :: U') htup hrt'
        obtain ⟨_, u₀, rfl, -⟩ := Value.VGE_m123D.inv_mutBorrow hvy
        have hr₀ : Read root (W ++ e :: U') (.mutBorrow ℓ α₀ (some b) τ0 τp u₀) :=
          hrK.append (Value.read_adt_tuple_m574B.mpr hry)
        have htupPin' : (Value.tuple vs').PinnableAlong (fun η => η = b ∨ η ∈ Ω.chain b) (e :: U') := by
          intro P₁ e₁ P₂ y₁ hP₁ hy₁ hbl
          cases P₁ with
          | nil =>
              cases Read.det hy₁ (.base rfl rfl)
              simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hbl
          | cons e₂ P₁' =>
              exact hal (W ++ e₂ :: P₁') e₁ P₂ y₁ (by rw [hP₁, List.append_assoc])
                (hwK.readback.append (Value.read_adt_tuple_m574B.mpr hy₁)) hbl
        have htupPin := htup.pinnableAlong_back_m605B htupPin'
        have hal₀ : root.PinnableAlong (fun η => η = b ∨ η ∈ Ω.chain b) (W ++ e :: U') := by
          intro P₁ e₁ P₂ y₁ hP₁ hy₁ hbl
          rcases List.append_eq_append_iff.mp hP₁ with ⟨R, hR, hR'⟩ | ⟨R, hR, _⟩
          · cases R with
            | nil =>
                rw [List.append_nil] at hR
                subst hR
                cases Read.det hy₁ hrK
                simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hbl
            | cons e₂ R' =>
                subst hR
                obtain ⟨m, hm, hmR⟩ := hy₁.split
                cases Read.det hm hrK
                exact htupPin (e₂ :: R') e₁ P₂ y₁ hR' (Value.read_adt_tuple_m574B.mp hmR) hbl
          · cases R with
            | nil =>
                rw [List.append_nil] at hR
                subst hR
                cases Read.det hy₁ hrK
                simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hbl
            | cons e₂ R' =>
                have hQ₁ : ∀ U₁, P₁ ≠ W ++ U₁ := fun U₁ hU₁ => by
                  have := congrArg List.length hU₁
                  have := congrArg List.length hR
                  simp only [List.length_append, List.length_cons] at *
                  omega
                obtain ⟨y', hy', hrel'⟩ := Write.read_fwd_nonext hwK hrK hQ₁ hy₁
                refine hal P₁ e₁ P₂ y' hP₁ hy' ?_
                rcases hrel' with rfl | ⟨T', hWT, hwT, -⟩
                · exact hbl
                · cases T' with
                  | nil => exact (hQ₁ [] (by simpa using hWT.symm)).elim
                  | cons e₃ T'' => exact ((Write.head_cons hwT).1 _).mpr hbl
        exact hk.curHiddenPinned2V ⟨i, W ++ e :: U'⟩ ℓ α₀ b τ0 τp u₀ (.base hl hr₀) hcur
          ⟨x, root, hget, hal₀⟩ hb

/-- P3-N across FF-NORM (a current-frame write). -/
theorem tuN_m590A (h : Env.ExitFFNormStep_m590A D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' := by
  obtain ⟨i, x, root, out, W, T, n, αs, θ₀, τs, vs, vs', φ, hget, hi, -, -, -, -, -, -, -, -, -,
    -, -, rfl⟩ := h
  exact hP3.update_cur_m453B hget hi

/-- P3-X across FF-NORM (a current-frame write). -/
theorem tuX_m590A (h : Env.ExitFFNormStep_m590A D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω' := by
  obtain ⟨i, x, root, out, W, T, n, αs, θ₀, τs, vs, vs', φ, hget, hi, -, -, -, -, -, -, -, -, -,
    -, -, rfl⟩ := h
  exact hP3.update_cur_m453B hget hi

/-- `outer_mb_syn` across FF-NORM (a current-frame write). -/
theorem mb_m590A {Γ' : BC.LftCtx} {E : Env} (h : Env.ExitFFNormStep_m590A D Δ Γ Ω Ω')
    (hP : Env.OuterMbSynIn_m367B Γ' E Ω) : Env.OuterMbSynIn_m367B Γ' E Ω' :=
  hP.of_outFrames_m367B h.outBindings_m590A

/-- `outer_nf_syn` across FF-NORM (a current-frame write). -/
theorem nf_m590A {Γ' : BC.LftCtx} {E : Env} (h : Env.ExitFFNormStep_m590A D Δ Γ Ω Ω')
    (hP : Env.OuterNFSynInA_m402A Γ' E Ω) : Env.OuterNFSynInA_m402A Γ' E Ω' :=
  hP.of_outFrames_m402A h.outBindings_m590A

/-- The per-depth step across FF-NORM (a current-frame write). -/
theorem synStep_m590A (h : Env.ExitFFNormStep_m590A D Δ Γ Ω Ω')
    (hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden) (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.SynStep_m372B Ω Ω' := by
  obtain ⟨i, out, hi, hΩ⟩ := h.cur
  have hoff : ∀ k, Call.Env.outOffset k Ω' = Call.Env.outOffset k Ω := fun k => by
    rw [hΩ]
    exact Env.outOffset_update_m372B k Ω i out
  subst hΩ
  exact ⟨fun F k hK => Env.MbSynK_m372B.of_N_m372B
      (hK.update_lt_m372B' (lt_of_lt_of_le hi (Env.curLen_le_outOffset_m372B k Ω))) (hoff _) hH hA,
    fun F k hK => Env.NfSynK_m372B.of_N_m372B
      (hK.update_lt_m372B' (lt_of_lt_of_le hi (Env.curLen_le_outOffset_m372B k Ω))) (hoff _) hH
      hA⟩

/-- OSV across FF-NORM (a current-frame update). -/
theorem osv_m590A (hs : Env.ExitFFNormStep_m590A D Δ Γ Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (h : Env.OuterStructViews_m146D Γ Ω) :
    Env.OuterStructViews_m146D Γ Ω' := by
  obtain ⟨i, x, root, out, W, T, n, αs, θ₀, τs, vs, vs', φ, hget, hi, -, -, -, -, -, -, -, -, -,
    -, -, rfl⟩ := hs
  exact h.updateCur_m475B hget hi hhid fun p => by rw [hanc]

/-- The gated forms across FF-NORM (a current-frame update keeping the hidden lifetimes and the
    anchor pairs). -/
theorem rforms_m590A {k : Nat} {S H : Finset Lifetime}
    (h : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω)
    (hU : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω)
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (hs : Env.ExitFFNormStep_m590A D Δ Γ Ω Ω') :
    Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω' := by
  obtain ⟨i, x, root, out, W, T, n, αs, θ₀, τs, vs, vs', φ, hget, hi, -, -, -, -, -, -, -, -, -,
    -, -, rfl⟩ := hs
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact h.updateCur_m561A hU hl hi hhid fun p => by rw [hanc]

/-- **`rb_hidden_eq` across FF-NORM**: a reserved borrow of the new fold is one of the old fold's
    fields with the same initial lifetimes (the fields' interface). -/
theorem rb_m590A {H : List Lifetime} (h : Env.ExitFFNormStep_m590A D Δ Γ Ω Ω')
    (hrb : Env.RbOn_m418B H Ω) : Env.RbOn_m418B H Ω' := by
  obtain ⟨i, x, root, out, W, T, n, αs, θ₀, τs, vs, vs', φ, hget, -, -, -, hrK, hwK, -, hlr, -, -,
    -, -, -, rfl⟩ := h
  have hroot : root.RbEqOn H := hrb (_, root) (List.mem_of_getElem? hget)
  have hK := hroot.read hrK
  have hnew : (Value.adt T n false (some (αs, θ₀)) τs vs' [] none φ).RbEqOn H := by
    intro P res ℓ α₀ α τ_p τs₁ β₀ β τ_f_0 τ_f hr hH
    cases P with
    | nil => cases hr.det (.base rfl rfl)
    | cons e P =>
        obtain ⟨τs₀, hr₀⟩ := hlr.rb (e :: P) res ℓ α₀ α τ_p τs₁ β₀ β τ_f_0 τ_f
          (Value.read_adt_tuple_m574B.mp hr)
        exact hK (e :: P) res ℓ α₀ α τ_p τs₀ β₀ β τ_f_0 τ_f (Value.read_adt_tuple_m574B.mpr hr₀) hH
  intro p hp
  rcases Env.mem_bindings_update_m418B hp with h' | h'
  · exact hrb p h'
  · exact h' ▸ hroot.write hnew hwK

/-- **FF-NORM keeps the current frame's anchor form** (the written fold has no visible child and is
    no activated reserved loan, `Value.adt_folded_leaf_m211B`). -/
theorem curAnchHard_m590A {E : String → Prop} (hs : Env.ExitFFNormStep_m590A D Δ Γ Ω Ω')
    (hanc : Ω'.anchors = Ω.anchors) (h : Env.CurAnchHard_m205B Γ E Ω) :
    Env.CurAnchHard_m205B Γ E Ω' := by
  obtain ⟨i, x, root, out, W, T, n, αs, θ₀, τs, vs, vs', φ, hget, hi, -, -, hrK, hwK, -, -, -, -,
    -, -, -, rfl⟩ := hs
  refine h.update_m211B (Env.prot_congr_perm rfl fun p => by rw [hanc]).symm.subset
    fun x' root' hget' hroot => ?_
  rw [Env.curFrame_bindings_getElem? hi] at hget'
  rw [hget] at hget'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget')
  exact hroot.write_leaf_m211B hwK hrK Value.adt_folded_leaf_m211B.1 Value.adt_folded_leaf_m211B.2

end Env.ExitFFNormStep_m590A

/-! ## The walk's cover across FF-NORM -/

namespace Value.VGE_m123D

variable {Δ : TyVarCtx} {Γ : BC.LftCtx}

end Value.VGE_m123D

/-- The cover's dead-good visible node is kept by a write at an invisible position (round m590A;
    the `G_vis` half of `Env.WalkCov_m437A.rewriteNonext_m453B`). -/
theorem Env.CovAt_m437A.write_invisible_m590A {Δ : TyVarCtx} {G : BC.LftCtx}
    {root out old nt : Value} {W P : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hnvW : ¬ root.VisibleAlong W)
    (h : Env.CovAt_m437A D Δ G root P) : Env.CovAt_m437A D Δ G out P := by
  obtain ⟨Q₀, R₀, n, hPQ, hvis, hrn, hdg⟩ := h
  have hQ₀ : ∀ U, Q₀ ≠ W ++ U := fun U hU => by
    subst hU
    exact hnvW ((Read.visibleAlong_append hr U).mp hvis).1
  obtain ⟨n', hrn', hreln⟩ := Write.read_fwd_nonext hw hr hQ₀ hrn
  have hnn : n'.toBC = n.toBC := by
    rcases hreln with rfl | ⟨T, hWT, hwT, -⟩
    · rfl
    · by_cases hvs : n.VisibleAlong T
      · exact absurd (by rw [hWT]; exact (Read.visibleAlong_append hrn T).mpr ⟨hvis, hvs⟩)
          hnvW
      · exact Write.toBC_invisible_m437A hwT hvs
  exact ⟨Q₀, R₀, n', hPQ, (hw.visibleAlong_nonext hQ₀).mpr hvis, hrn', hnn ▸ hdg⟩

/-- **The walk's cover across FF-NORM** (round m590A; round m628A: the widened G_vis-only cover —
    FF-NORM rewrites ONE folded value at a folded spine keeping its BC view, both opaque, the
    fields related by a VGE, which keeps every mutable borrow's header: the anchor carry
    `Env.WalkCov_m437A.anchor_m463B` with the correspondence `Value.subjBack_fold_m605B`, as the
    walk's FF-NORM). -/
theorem Env.WalkCov_m437A.ffNormWrite_m590A {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : String → Prop}
    {Ω Ω' : Env} (h : Env.WalkCov_m437A D Δ Γ E Ω) (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (hs : Env.ExitFFNormStep_m590A D Δ Γ Ω Ω') :
    Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x₀, root, out, W, T, n, αs, θ₀, τs, vs, vs', φ, hget, -, hQW, -, hr, hw, htup, -,
    -, -, -, -, -, rfl⟩ := hs
  exact h.anchor_m463B hget (Value.FoldedSpineAlong.pinAlong W hQW) hr hw (by simp [Value.toBC])
    Value.visibleChildAt_fold_m463B Value.visibleChildAt_fold_m463B
    (Value.subjBack_fold_m605B htup) (fun a => by rw [hhid]) (fun p => by rw [hanc])

end BorrowCheck.LLBCA

end
