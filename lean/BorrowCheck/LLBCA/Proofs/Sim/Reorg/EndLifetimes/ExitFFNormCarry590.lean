module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrCarryA512
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitFFNorm590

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
  intro π_b ℓ α₀ a τ_p_0 τ_p w' hrd hvis hh hnp ha hf
  rw [hPr] at hnp
  rw [hK]
  have hhl : α₀ ∈ Ω.hidden := (hH α₀).mp (List.mem_toFinset.mp hh)
  have hh₀ : α₀ ∈ Ω.hidden.toFinset := List.mem_toFinset.mpr hhl
  /- a fold of the new binding hiding the chain gives the target's exemption -/
  have hfi : ∀ {S' : PathElems}, out.InsideFoldedHidingIn α₀ (Env.chain Ω α₀) S' →
      (Ω.update i out).InsideFoldedHidingChain ⟨i, S'⟩ α₀ := fun hin =>
    Env.insideFoldedHidingChain_iff_value.mpr ⟨_, out, hgeti, by rw [hC]; exact hin⟩
  /- a fold of the old binding hiding the chain -/
  have hfo : ∀ {S' : PathElems}, Ω.InsideFoldedHidingChain ⟨i, S'⟩ α₀ →
      root.InsideFoldedHidingIn α₀ (Env.chain Ω α₀) S' := fun hi => by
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
      have hnf₀ : ¬ Ω.InsideFoldedHidingChain ⟨k, S⟩ α₀ := fun hi =>
        hf (hfi ((hfo hi).nonext_m77B hW hr hS))
      rcases hrel with hrr | ⟨T, hπ, hwr, -⟩
      · subst hrr
        refine h ⟨k, S⟩ ℓ α₀ a τ_p_0 τ_p w' (EnvRead.iff_bindings.mpr ⟨_, root, hget, hrd0⟩)
          ?_ hh₀ hnp ha hnf₀
        rintro ⟨y, v, hv, hvv⟩
        have hv' : Ω.bindings[k]? = some (.named y, v) := hv
        rw [hget] at hv'
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
        exact hvis ⟨x, out, hgeti, (hW.visibleAlong_nonext hS).mpr hvv⟩
      · /- a strict ancestor of the rewritten node: no subject by (CF) -/
        exfalso
        cases T with
        | nil => exact hS [] (by simpa using hπ.symm)
        | cons e T' =>
            obtain ⟨w, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwr
            exact hnf₀ (hcf ⟨k, S⟩ (e :: T') ℓ α₀ (some a) τ_p_0 τ_p w
              (by simp only [hπ]; rfl) (List.cons_ne_nil _ _)
              (EnvRead.iff_bindings.mpr ⟨_, root, hget, hrd0⟩) hhl hnp)
    · push Not at hS
      obtain ⟨T, rfl⟩ := hS
      obtain ⟨m, hm, hmT⟩ := Read.split hrd''
      rw [Read.det hm hW.readback] at hmT
      obtain ⟨R', w, hR', htr, hback⟩ := hmb.1 T ℓ α₀ a τ_p_0 τ_p w' hmT
      refine htr _ (h ⟨k, π ++ R'⟩ ℓ α₀ a τ_p_0 τ_p w
        (EnvRead.iff_bindings.mpr ⟨_, root, hget, hr.append hR'⟩) ?_ hh₀ hnp ha
        fun hi => hf (hfi ((hfo hi).back_ext_m119D hW hr (hback _))))
      rintro ⟨y, v, hv, hvv⟩
      have hv' : Ω.bindings[k]? = some (.named y, v) := hv
      rw [hget] at hv'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
      exact hnvN R' ℓ α₀ (some a) τ_p_0 τ_p w hR' hvv
  · have hne : (Ω.update i out).bindings[k]? = Ω.bindings[k]? := by
      rw [hbind, List.getElem?_set_ne (Ne.symm hki)]
    have hb'' : Ω.bindings[k]? = some (b', u') := by
      rw [← hne]
      exact hb'
    refine h ⟨k, S⟩ ℓ α₀ a τ_p_0 τ_p w' (EnvRead.iff_bindings.mpr ⟨b', u', hb'', hrd'⟩)
      (fun ⟨y, v, hv, hvv⟩ => hvis ⟨y, v, hne.trans hv, hvv⟩) hh₀ hnp ha fun hi => ?_
    obtain ⟨b₀, v₀, hb₀, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
    refine hf (Env.insideFoldedHidingChain_iff_value.mpr ⟨b₀, v₀, ?_, ?_⟩)
    · exact (show (Ω.update i out).bindings[(⟨k, S⟩ : Path).pos]? = _ from hne).trans hb₀
    · rw [hC]
      exact hin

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
  obtain ⟨i, x, root, out, W, T, n, αs, θ₀, τs, vs, vs', φ, hget, hi, -, hnvW, hrK, hwK, -, -, -,
    -, -, hrider, hcf, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hanc' : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  have hHid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
  refine ⟨hk.loansLandedOuter.updateCur_m350B hget hi hHid hanc',
    hk.promiseLandedOuter.updateCur_m350B hget hi hHid hanc',
    hk.simKitKS.updateCur_m561A hcore.visNS_m216A hl hi hhid hanc',
    hk.fksViewHidUnprot.rewriteCF_m590A hcf hget hHid hanc' ?_ hrK hwK hrider⟩
  intro R' ℓ α₀ α τ_p_0 τ_p w hR' hv
  cases R' with
  | nil => cases hR'.det (.base rfl rfl)
  | cons e R' =>
      exact Value.not_visibleAlong_folded_m590A e R' ((Read.visibleAlong_append hrK _).mp hv).2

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

/-- At an activated reserved loan, the source of a VGE is an activated reserved loan with the same
    loan, the same content (round m590A). -/
theorem inv_arl_m590A {A : BC.LftSet} {x : Value} {a : Option Lifetime} {τ_p τ_c : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    (h : Value.VGE_m123D D Δ Γ A x (.activatedResLoan a τ_p τ_c β τ_f c)) :
    ∃ τ_c₀ τ_f₀, x = .activatedResLoan a τ_p τ_c₀ β τ_f₀ c := by
  generalize ht : Value.activatedResLoan a τ_p τ_c β τ_f c = t at h
  cases h with
  | refl => exact ⟨τ_c, τ_f, ht.symm⟩
  | activatedResLoan =>
      simp only [Value.activatedResLoan.injEq] at ht
      obtain ⟨rfl, rfl, -, rfl, -, rfl⟩ := ht
      exact ⟨_, _, rfl⟩
  | hide | shrLoan | box | fakeMutLoan | tuple | mutBorrow | mutLoan | cyclicMutLoan
  | virtualMutLoan | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | resLoan | cyclicResLoan | ifThenElse | cons
  | unfold => cases ht

/-- A VGE keeps the blockers of pinning, forwards (round m590A; an in-place unfold only unfolds a
    fold hiding nothing). -/
theorem pinBlocks_fwd_m590A {A : BC.LftSet} {x x' : Value} {H : Lifetime → Prop}
    (h : Value.VGE_m123D D Δ Γ A x x') (hb : x.PinBlocks H) : x'.PinBlocks H := by
  cases h with
  | @resLoan A res ℓ α₀ β₀ α β τ_p τ_f w w' vis τs τs' _ _ _ _ _ _ _ =>
      cases res with
      | true => exact hb
      | false => exact hb
  | refl | hide | shrLoan | box | fakeMutLoan | tuple | mutBorrow | mutLoan | cyclicMutLoan
  | virtualMutLoan | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | cyclicResLoan | activatedResLoan | ifThenElse | cons
  | unfold => exact hb

end Value.VGE_m123D

/-- The cover's dead-good visible node is kept by a write at an invisible position (round m590A;
    the `G_vis` half of `Env.WalkCov_m437A.rewriteNonext_m453B`). -/
theorem Env.CovAt_m437A.write_invisible_m590A {Δ : TyVarCtx} {G : BC.LftCtx}
    {root out old nt w : Value} {W P : PathElems} {α : Lifetime} {τ_p : BC.Ty}
    (hr : Read root W old) (hw : Write root W nt out) (hnvW : ¬ root.VisibleAlong W)
    (h : Env.CovAt_m437A D Δ G root P α τ_p w) : Env.CovAt_m437A D Δ G out P α τ_p w := by
  rcases h with hf | ⟨Q₀, R₀, n, hPQ, hvis, hrn, hdg⟩
  · exact .inl hf
  · have hQ₀ : ∀ U, Q₀ ≠ W ++ U := fun U hU => by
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
    exact .inr ⟨Q₀, R₀, n', hPQ, (hw.visibleAlong_nonext hQ₀).mpr hvis, hrn', hnn ▸ hdg⟩

/-- **The walk's cover across FF-NORM** (round m590A). A subject not strictly below the written fold
    is one of the source with the same head ((CF): no crossed subject), as in
    `Env.WalkCov_m437A.rewriteNonext_m453B`. A subject strictly below the written fold lies below an
    activated reserved loan of the new fold whose content is a fake loan along a loan spine (its
    class, `Value.ArlFml_m456A`: a loan spine cannot cross the fold itself); the activated loan is,
    across the fields' VGE, one of the old fold's with the SAME content
    (`Value.VGE_m123D.inv_arl_m590A`), so the subject is the source's, read at the same position;
    its pin path and pinnability go back across the VGE. The cover's visible node is above the
    invisible written position (`Env.CovAt_m437A.write_invisible_m590A`). -/
theorem Env.WalkCov_m437A.ffNormWrite_m590A {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : String → Prop}
    {Ω Ω' : Env} (h : Env.WalkCov_m437A D Δ Γ E Ω) (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (hs : Env.ExitFFNormStep_m590A D Δ Γ Ω Ω') :
    Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x₀, root, out, W, T, n, αs, θ₀, τs, vs, vs', φ, hget, -, hQW, hnvW, hr, hw, htup, -,
    -, -, -, -, hcf, rfl⟩ := hs
  have hhid' : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
  have hanc' : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  intro π x root' ℓ α₀ α τ_p_0 τ_p w' hsub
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
  rw [Env.bindings_update Ω i out hget] at hget'
  by_cases hπi : π.pos = i
  swap
  · rw [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    exact h π x root' ℓ α₀ α τ_p_0 τ_p w'
      ⟨hcur', hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv, harl⟩
  rw [hπi, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hget'
  simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hget'
  obtain ⟨rfl, rfl⟩ := hget'
  have hget₀ : Ω.bindings[π.pos]? = some (.named x₀, root) := hπi ▸ hget
  have hlt : i < Ω.curFrame.bindings.length := hπi ▸ Nat.lt_of_not_le hcur'
  have hpaW : root.PinAlong W := Value.FoldedSpineAlong.pinAlong W hQW
  by_cases hS : ∀ U, π.projs ≠ W ++ U
  · /- not strictly below the written fold: m453B's argument -/
    have harl₀ : root.ArlFml_m456A π.projs := Value.arlFml_back_nonext_m456A hw hr hS hpa harl
    obtain ⟨m, hm₀, hrel⟩ := Write.read_back_nonext hw hr hS hrr
    obtain ⟨w, rfl, -⟩ := Value.WrapRel.mutBorrow_back
      (nt := .adt T n false (some (αs, θ₀)) τs vs' [] none φ)
      (v_a := .adt T n false (some (αs, θ₀)) τs vs [] none φ)
      (hrel.imp_right fun ⟨T', _, hwT, hrT⟩ => ⟨T', hwT, hrT⟩) (fun _ _ _ _ _ _ he => by cases he)
      rfl
    have hpa₀ : root.PinAlong π.projs := hw.pinAlong_back hpa hS
    have hal₀ : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs := by
      intro P₁ e P₂ y hP₁ hy hb
      have hQ₁ : ∀ U, P₁ ≠ W ++ U := fun U hU => hS (U ++ e :: P₂) (by rw [hP₁, hU]; simp)
      obtain ⟨y', hy', hrel'⟩ := Write.read_fwd_nonext hw hr hQ₁ hy
      refine hal P₁ e P₂ y' hP₁ hy' ?_
      rcases hrel' with rfl | ⟨T', hWT, hwT, -⟩
      · exact hb
      · cases T' with
        | nil => exact (hQ₁ [] (by simp [hWT])).elim
        | cons e₁ T' => exact ((Write.head_cons hwT).1 _).mpr hb
    have hnv₀ : ¬ root.VisibleAlong π.projs := fun hv => hnv ((hw.visibleAlong_nonext hS).mpr hv)
    have hcov := h π x₀ root ℓ α₀ α τ_p_0 τ_p w
      ⟨hcur', hnE, hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p, hα, hαp, hnv₀, harl₀⟩
    have hww : w' = w := by
      rcases hrel with he | ⟨T', hWT, hwT, -⟩
      · simp only [Value.mutBorrow.injEq] at he
        exact he.2.2.2.2.2
      · cases T' with
        | nil => exact (hS [] (by simp [hWT])).elim
        | cons e₁ T' =>
            obtain ⟨w₀, -, -, rfl⟩ := Write.cons_inv_mutBorrow hwT
            exact (Env.CrossNonSubj_m230I.noSubj_m437A hcf hget hWT hm₀ hα₀ hα₀p hal₀).elim
    subst hww
    exact hcov.write_invisible_m590A hr hw hnvW
  /- strictly below the written fold: below an activated reserved loan of the fields -/
  push Not at hS
  obtain ⟨U, hU⟩ := hS
  obtain ⟨Q, S', a, τ_pa, τ_ca, βa, τ_fa, γ, v, hPQ, hrQ, hls, hst⟩ := harl
  have hrK' := hw.readback
  have hKnotArl : ∀ (U₀ : PathElems), Q = W ++ U₀ → U₀ ≠ [] := fun U₀ hU₀ hnil => by
    subst hnil
    rw [List.append_nil] at hU₀
    rw [hU₀] at hrQ
    cases Read.det hrK' hrQ
  obtain ⟨e, a'', rfl⟩ : ∃ e a'', Q = W ++ e :: a'' := by
    rcases List.append_eq_append_iff.mp (hU.symm.trans hPQ) with ⟨a', hQa, hUa⟩ | ⟨c', hWc, hc'⟩
    · cases a' with
      | nil => exact absurd rfl (hKnotArl [] hQa)
      | cons e a'' => exact ⟨e, a'', hQa⟩
    · exfalso
      cases c' with
      | nil =>
          rw [List.append_nil] at hWc
          exact hKnotArl [] (by rw [hWc, List.append_nil]) rfl
      | cons e₁ c'' =>
          simp only [List.cons_append, List.cons.injEq] at hc'
          obtain ⟨rfl, hc''⟩ := hc'
          have hrQl : Read out (Q ++ [.loan]) (.fakeMutLoan γ v) :=
            hrQ.append (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
          cases c'' with
          | nil =>
              rw [hWc] at hrK'
              cases Read.det hrK' hrQl
          | cons e₂ c₃ =>
              simp only [List.cons_append, List.cons.injEq] at hc''
              obtain ⟨rfl, rfl⟩ := hc''
              have hrQv : Read out (Q ++ [.loan, .loan]) v :=
                hrQ.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩⟩)
              have hWv : W = (Q ++ [.loan, .loan]) ++ c₃ := by rw [hWc]; simp
              rw [hWv] at hrK'
              obtain ⟨m, hm, hmK⟩ := hrK'.split
              cases Read.det hm hrQv
              have hlsK := Value.LoanSpineAlong.suffix_m518B c₃ hls hmK
              cases U with
              | nil =>
                  rw [List.append_nil] at hU
                  rw [hU] at hrr
                  cases Read.det hw.readback hrr
              | cons e₃ U =>
                  cases e₃ with
                  | deref | loan | bot | var | cycle | field | ifThenElse =>
                      simp [Value.LoanSpineAlong] at hlsK
  /- the activated loan, back across the fields' VGE -/
  obtain ⟨mQ, hmQ, hQK⟩ := hrQ.split
  cases Read.det hmQ hw.readback
  obtain ⟨A', y, hry, hvy⟩ := Value.VGE_m123D.read_back (e :: a'') htup
    (Value.read_adt_tuple_m574B.mp hQK)
  obtain ⟨τ_c₀, τ_f₀, rfl⟩ := hvy.inv_arl_m590A
  have hrQ₀ : Read root (W ++ e :: a'')
      (.activatedResLoan a τ_pa τ_c₀ βa τ_f₀ (.fakeMutLoan γ v)) :=
    hr.append (Value.read_adt_tuple_m574B.mpr hry)
  /- the subject is the source's, at the same position -/
  have hsplit : ∀ {r : Value} {τ_c' τ_f' : BC.Ty},
      Read (.activatedResLoan a τ_pa τ_c' βa τ_f' (.fakeMutLoan γ v)) (.loan :: .loan :: S') r ↔
        Read (.fakeMutLoan γ v) (.loan :: S') r := fun {r τ_c' τ_f'} => by
    rw [Read.cons_iff]
    simp [Value.childAt]
  have hrr' := hrr
  rw [hPQ] at hrr'
  obtain ⟨mQ', hmQ', hmS⟩ := hrr'.split
  cases Read.det hmQ' hrQ
  have hm₀ : Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w') := by
    rw [hPQ]
    exact hrQ₀.append (hsplit.mpr (hsplit.mp hmS))
  have hpa₀ : root.PinAlong π.projs := by
    rw [hU]
    rw [hU] at hpa
    have hpK' := hpa.append_left hw.readback
    cases U with
    | nil =>
        rw [List.append_nil]
        exact hpaW
    | cons e₁ U =>
        exact Value.PinAlong.append_read (Value.pinAlong_adt_tuple_m590A.mpr
          (htup.pinAlong_back_m590A (e₁ :: U) (Value.pinAlong_adt_tuple_m590A.mp hpK'))) hpaW hr
  have hal₀ : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs := by
    intro P₁ e₁ P₂ y₁ hP₁ hy hb
    by_cases hQ₁ : ∀ U₁, P₁ ≠ W ++ U₁
    · obtain ⟨y', hy', hrel'⟩ := Write.read_fwd_nonext hw hr hQ₁ hy
      refine hal P₁ e₁ P₂ y' hP₁ hy' ?_
      rcases hrel' with rfl | ⟨T', hWT, hwT, -⟩
      · exact hb
      · cases T' with
        | nil => exact (hQ₁ [] (by simp [hWT])).elim
        | cons e₂ T' => exact ((Write.head_cons hwT).1 _).mpr hb
    · push Not at hQ₁
      obtain ⟨U₁, rfl⟩ := hQ₁
      obtain ⟨m₁, hm₁, hmU⟩ := hy.split
      cases Read.det hm₁ hr
      cases U₁ with
      | nil =>
          cases Read.det (.base rfl rfl) hmU
          refine hal (W ++ []) e₁ P₂ _ hP₁ (by rw [List.append_nil]; exact hw.readback) ?_
          exact hb
      | cons e₂ U₁ =>
          obtain ⟨A₂, y', hy', hvy'⟩ := Value.VGE_m123D.read_fwd (e₂ :: U₁) htup
            (Value.read_adt_tuple_m574B.mp hmU)
          exact hal (W ++ e₂ :: U₁) e₁ P₂ y' hP₁
            (hw.readback.append (Value.read_adt_tuple_m574B.mpr hy'))
            (hvy'.pinBlocks_fwd_m590A hb)
  have hnv₀ : ¬ root.VisibleAlong π.projs := fun hv => by
    rw [hU] at hv
    exact hnvW ((Read.visibleAlong_append hr U).mp hv).1
  have harl₀ : root.ArlFml_m456A π.projs :=
    ⟨W ++ e :: a'', S', a, τ_pa, τ_c₀, βa, τ_f₀, γ, v, hPQ, hrQ₀, hls, hst⟩
  have hcov := h π x₀ root ℓ α₀ α τ_p_0 τ_p w'
    ⟨hcur', hnE, hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p, hα, hαp, hnv₀, harl₀⟩
  exact hcov.write_invisible_m590A hr hw hnvW

end BorrowCheck.LLBCA

end
