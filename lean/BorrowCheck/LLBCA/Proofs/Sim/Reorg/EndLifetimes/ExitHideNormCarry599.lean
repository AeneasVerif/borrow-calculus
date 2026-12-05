module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitFFNormCarry590

/-!
# HIDE-NORM at the End exit: the carries (round m599B)

`reports/bc3-wB-m599.md`. The carries of the live step's contract `Env.ExitLiveStepCarryE_m115I`
across the HIDE-NORM write of the walk's eighth outcome (`Env.ExitHideNormStep_m599B`,
`Reorg/EndLifetimes/ExitHideNorm599.lean`); the PIN of the normed `M` that follows is carried by the
pin lemmas. HIDE-NORM is a current-frame update keeping the hidden lifetimes and anchor pairs: the
outer-frame carries are the generic current-frame ones (as FF-NORM's, `ExitFFNormCarry590.lean`);
the written container has no visible child and is no activated reserved loan (the current frame's
anchor form); a reserved borrow of the normed `M` is one of its old content's (the contents'
interface); F‴ₕ goes across by the K-rider through the normed borrow, the crossed borrows being
classified by (CF) (`Env.FksViewHidUnprot_m112D.rewriteCF_m590A`); the walk's cover by the content's
VGE (a subject strictly below `M` lies below an activated reserved loan of the content, kept
verbatim). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

namespace M599B

/-- m584A's `M584A.rider_mb` (m580C's), copied: **the K-rider through one mutable borrow whose view
    is normed to `∅`**. -/
theorem rider_mb {Δ : TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p0 τ_pM : BC.Ty} {w w' : Value}
    (hr : Value.MbFoldBackLeK_m126D D Δ Γ w w') :
    Value.MbFoldBackLeK_m126D D Δ Γ (.mutBorrow ℓ α₀ α τ_p0 τ_pM w)
      (.mutBorrow ℓ α₀ none τ_p0 τ_pM w') := by
  refine ⟨fun R ℓ' b₀ b τ0 τ w2 hR => ?_, fun R name w2 hR => ?_⟩
  · cases R with
    | nil => cases hR.det (.base rfl rfl)
    | cons e R2 =>
        obtain ⟨c2, hc2, hR2⟩ := Read.cons_iff.mp hR
        cases e with
        | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc2
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc2
            subst hc2
            obtain ⟨R2', w0, hR2', hty, hins⟩ := hr.1 R2 ℓ' b₀ b τ0 τ w2 hR2
            refine ⟨.deref :: R2', w0, Read.cons_iff.mpr ⟨_, rfl, hR2'⟩, hty, fun ch hin => ?_⟩
            obtain ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hQ, hrd, hη⟩ := hin
            cases Q_f with
            | nil => cases hrd.det (.base rfl rfl)
            | cons e1 Q1 =>
                obtain ⟨c, hc, hr1⟩ := Read.cons_iff.mp hrd
                simp only [List.cons_append, List.cons.injEq] at hQ
                obtain ⟨rfl, rfl⟩ := hQ
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                obtain ⟨Q_f', e', S', T', n', αs', τs', υs', ηs', ζ', φ', hQ', hrd', hη'⟩ :=
                  hins ch ⟨Q1, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr1, hη⟩
                exact ⟨.deref :: Q_f', e', S', T', n', αs', τs', υs', ηs', ζ', φ', by simp [hQ'],
                  Read.cons_iff.mpr ⟨_, rfl, hrd'⟩, hη'⟩
  · cases R with
    | nil => cases hR.det (.base rfl rfl)
    | cons e R2 =>
        obtain ⟨c2, hc2, hR2⟩ := Read.cons_iff.mp hR
        cases e with
        | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc2
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc2
            subst hc2
            obtain ⟨R2', hR2'⟩ := hr.2 R2 name w2 hR2
            exact ⟨.deref :: R2', Read.cons_iff.mpr ⟨_, rfl, hR2'⟩⟩

/-- A content container takes no loan-spine step. -/
theorem container_not_loanSpine {K : Value} (hct : K.IsContentContainer) (e : PathElem)
    (R : PathElems) : ¬ K.LoanSpineAlong false (e :: R) := by
  intro h
  cases K with
  | pinnedMutBorrow => simp [Value.LoanSpineAlong] at h
  | cyclicMutBorrow => simp [Value.LoanSpineAlong] at h
  | activatedResLoan =>
      cases e with
      | loan => simp [Value.LoanSpineAlong] at h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.LoanSpineAlong] at h
  | activatedResBorrow =>
      cases e with
      | loan => simp [Value.LoanSpineAlong] at h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.LoanSpineAlong] at h
  | adt T n cons =>
      cases cons with
      | false =>
          cases e with
          | field => simp [Value.LoanSpineAlong] at h
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.LoanSpineAlong] at h
      | true => simp [Value.IsContentContainer] at hct
  | lit | var | mutBorrow | mutLoan | deadMutBorrow | cyclicMutLoan | virtualMutLoan
  | fakeMutLoan | shrBorrow | deadShrBorrow | shrLoan | resBorrow | cyclicResBorrow | resLoan
  | cyclicResLoan | bot | fnPtr | tuple | box | ifThenElse =>
      simp [Value.IsContentContainer] at hct

end M599B

/-! ## The carries of the HIDE-NORM write -/

namespace Env.ExitHideNormStep_m599B

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}

/-- HIDE-NORM is a current-frame update. -/
theorem cur (h : Env.ExitHideNormStep_m599B D Δ Γ Ω Ω') :
    ∃ i out, i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out := by
  obtain ⟨i, x, root, out, Q, e, P, K, K', ℓ, α₀, a, τ_p_0, τ_p, w, w', A, -, hi, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  exact ⟨i, out, hi, rfl⟩

theorem outBindings_m599B (h : Env.ExitHideNormStep_m599B D Δ Γ Ω Ω') :
    Ω'.outFrames.bindings = Ω.outFrames.bindings := by
  obtain ⟨i, out, hi, rfl⟩ := h.cur
  rw [Env.outFrames_update_of_lt Ω i out hi]

/-- **The End kit across HIDE-NORM**: the landing clauses and the kill-step half by the
    current-frame update; F‴ₕ by the K-rider through the normed borrow with (CF)
    (`Env.FksViewHidUnprot_m112D.rewriteCF_m590A`). -/
theorem endKit_m599B (hD : D.WellFormed) (hk : Env.EndKit_m196C D Δ Γ Ω)
    (hcore : Env.SimInvariantCore D Δ Γ Ω)
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.ExitHideNormStep_m599B D Δ Γ Ω Ω') : Env.EndKit_m196C D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, Q, e, P, K, K', ℓ, α₀, a, τ_p_0, τ_p, w, w', A, hget, hi, -, hrK, hct,
    hrM, hwM, hwK, hv, hwfw, -, -, -, -, -, hcf, -, -, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll⟩ := Env.ExitHideNormStep_m599B.readWrite hrK hrM hwM hwK
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hanc' : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  have hHid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
  have hnvW : ¬ root.VisibleAlong (Q ++ e :: P) := fun hvis => by
    have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hu
    rw [hct.visibleChildAt_none] at hd
    cases hd
  refine ⟨hk.loansLandedOuter.updateCur_m350B hget hi hHid hanc',
    hk.promiseLandedOuter.updateCur_m350B hget hi hHid hanc',
    hk.simKitKS.updateCur_m561A hcore.visNS_m216A hl hi hhid hanc',
    hk.fksViewHidUnprot.rewriteCF_m590A hcf hget hHid hanc' ?_ hrAll hwAll
      (M599B.rider_mb (hv.riderK_m574B hD hwfw))⟩
  intro R' ℓ' β₀ β τ0 τp u _ hvis
  exact hnvW ((Read.visibleAlong_append hrAll _).mp hvis).1

/-- P3-N across HIDE-NORM (a current-frame write). -/
theorem tuN_m599B (h : Env.ExitHideNormStep_m599B D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' := by
  obtain ⟨i, x, root, out, Q, e, P, K, K', ℓ, α₀, a, τ_p_0, τ_p, w, w', A, hget, hi, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  exact hP3.update_cur_m453B hget hi

/-- P3-X across HIDE-NORM (a current-frame write). -/
theorem tuX_m599B (h : Env.ExitHideNormStep_m599B D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω' := by
  obtain ⟨i, x, root, out, Q, e, P, K, K', ℓ, α₀, a, τ_p_0, τ_p, w, w', A, hget, hi, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  exact hP3.update_cur_m453B hget hi

/-- `outer_mb_syn` across HIDE-NORM (a current-frame write). -/
theorem mb_m599B {Γ' : BC.LftCtx} {E : Env} (h : Env.ExitHideNormStep_m599B D Δ Γ Ω Ω')
    (hP : Env.OuterMbSynIn_m367B Γ' E Ω) : Env.OuterMbSynIn_m367B Γ' E Ω' :=
  hP.of_outFrames_m367B h.outBindings_m599B

/-- `outer_nf_syn` across HIDE-NORM (a current-frame write). -/
theorem nf_m599B {Γ' : BC.LftCtx} {E : Env} (h : Env.ExitHideNormStep_m599B D Δ Γ Ω Ω')
    (hP : Env.OuterNFSynInA_m402A Γ' E Ω) : Env.OuterNFSynInA_m402A Γ' E Ω' :=
  hP.of_outFrames_m402A h.outBindings_m599B

/-- The per-depth step across HIDE-NORM (a current-frame write). -/
theorem synStep_m599B (h : Env.ExitHideNormStep_m599B D Δ Γ Ω Ω')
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

/-- OSV across HIDE-NORM (a current-frame update). -/
theorem osv_m599B (hs : Env.ExitHideNormStep_m599B D Δ Γ Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (h : Env.OuterStructViews_m146D Γ Ω) :
    Env.OuterStructViews_m146D Γ Ω' := by
  obtain ⟨i, x, root, out, Q, e, P, K, K', ℓ, α₀, a, τ_p_0, τ_p, w, w', A, hget, hi, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hs
  exact h.updateCur_m475B hget hi hhid fun p => by rw [hanc]

/-- The gated forms across HIDE-NORM (a current-frame update keeping the hidden lifetimes and the
    anchor pairs). -/
theorem rforms_m599B {k : Nat} {S H : Finset Lifetime}
    (h : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω)
    (hU : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω)
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (hs : Env.ExitHideNormStep_m599B D Δ Γ Ω Ω') :
    Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω' := by
  obtain ⟨i, x, root, out, Q, e, P, K, K', ℓ, α₀, a, τ_p_0, τ_p, w, w', A, hget, hi, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hs
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact h.updateCur_m561A hU hl hi hhid fun p => by rw [hanc]

/-- **`rb_hidden_eq` across HIDE-NORM**: a reserved borrow of the normed `M` is one of its old
    content's with the same initial lifetimes (the contents' interface). -/
theorem rb_m599B {H : List Lifetime} (hD : D.WellFormed) (h : Env.ExitHideNormStep_m599B D Δ Γ Ω Ω')
    (hrb : Env.RbOn_m418B H Ω) : Env.RbOn_m418B H Ω' := by
  obtain ⟨i, x, root, out, Q, e, P, K, K', ℓ, α₀, a, τ_p_0, τ_p, w, w', A, hget, -, -, hrK, -, hrM,
    hwM, hwK, hv, hwfw, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll⟩ := Env.ExitHideNormStep_m599B.readWrite hrK hrM hwM hwK
  have hroot : root.RbEqOn H := hrb (_, root) (List.mem_of_getElem? hget)
  have hM := hroot.read hrAll
  have hlr := Value.VGE_m123D.leafRel_m531A hD hv hwfw
  have hnew : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w').RbEqOn H := by
    intro P₁ res ℓ' α₀' α' τ_p' τs₁ β₀ β τ_f_0 τ_f hr hH
    cases P₁ with
    | nil => cases hr.det (.base rfl rfl)
    | cons e₁ P₁ =>
        obtain ⟨c₁, hc₁, hP⟩ := Read.cons_iff.mp hr
        cases e₁ with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc₁
            subst hc₁
            obtain ⟨τs₀, hr₀⟩ := hlr.rb P₁ res ℓ' α₀' α' τ_p' τs₁ β₀ β τ_f_0 τ_f hP
            exact hM (.deref :: P₁) res ℓ' α₀' α' τ_p' τs₀ β₀ β τ_f_0 τ_f
              (Read.cons_iff.mpr ⟨w, rfl, hr₀⟩) hH
        | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc₁
  intro p hp
  rcases Env.mem_bindings_update_m418B hp with h' | h'
  · exact hrb p h'
  · exact h' ▸ hroot.write hnew hwAll

/-- **HIDE-NORM keeps the current frame's anchor form**: the write is one of the container `K'`
    at `Q` (no visible child, no activated reserved loan; `Env.CurAnchHard_m205B.write_leaf_m211B`). -/
theorem curAnchHard_m599B {E : String → Prop} (hs : Env.ExitHideNormStep_m599B D Δ Γ Ω Ω')
    (hanc : Ω'.anchors = Ω.anchors) (h : Env.CurAnchHard_m205B Γ E Ω) :
    Env.CurAnchHard_m205B Γ E Ω' := by
  obtain ⟨i, x, root, out, Q, e, P, K, K', ℓ, α₀, a, τ_p_0, τ_p, w, w', A, hget, -, -, hrK, -, -,
    -, hwK, -, -, -, -, -, hct', -, -, -, hnK', -, rfl⟩ := hs
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact h.write_leaf_m211B (π := ⟨i, Q⟩) (.base hl hrK) (.base hl hwK rfl)
    (fun e' => hct'.visibleChildAt_none e') hnK' fun p => by rw [hanc]

end Env.ExitHideNormStep_m599B

/-! ## The walk's cover across HIDE-NORM -/

/-- **The walk's cover across HIDE-NORM** (round m599B; the twin of
    `Env.WalkCov_m437A.ffNormWrite_m590A`). A subject not at or below the normed `M` is one of the
    source with the same content ((CF): no crossed subject), as in
    `Env.WalkCov_m437A.rewriteNonext_m453B`; `M` itself is normed (no subject). A subject strictly
    below `M` lies below an activated reserved loan holding a fake loan, on a loan spine; that loan
    is not at or above the written position (the container is no activated reserved loan, the
    path from its child to `M` is an `SLPathFP` path, and no loan spine enters a container), so it
    lies in `M`'s content, which the VGE rewrites keeping an activated reserved loan's content
    verbatim (`Value.VGE_m123D.inv_arl_m590A`): the subject is the source's, at the same position;
    its pin path and pinnability go back across the VGE. The cover's visible node is above the
    invisible written position (`Env.CovAt_m437A.write_invisible_m590A`). -/
theorem Env.WalkCov_m437A.hideNormWrite_m599B {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : String → Prop}
    {Ω Ω' : Env} (h : Env.WalkCov_m437A D Δ Γ E Ω) (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (hs : Env.ExitHideNormStep_m599B D Δ Γ Ω Ω') :
    Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x₀, root, out, Q, e, P, K, K', ℓ₀, β₀, b, σ_0, σ, w, w', A, hget, -, hpaW, hrK, hct,
    hrM, hwM, hwK, hv, -, -, -, -, hct', -, hcf, -, hnK', ⟨c₀, P', hc₀, hsl⟩, rfl⟩ := hs
  obtain ⟨hr, hw⟩ := Env.ExitHideNormStep_m599B.readWrite hrK hrM hwM hwK
  have hnvW : ¬ root.VisibleAlong (Q ++ e :: P) := fun hvis => by
    have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hu
    rw [hct.visibleChildAt_none] at hd
    cases hd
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
  rw [Env.bindings_update Ω i out hget] at hget'
  by_cases hπi : π.pos = i
  swap
  · rw [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    exact h π x root' ℓ α₀ α τ_p_0 τ_p w₁
      ⟨hcur', hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv, harl⟩
  rw [hπi, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hget'
  simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hget'
  obtain ⟨rfl, rfl⟩ := hget'
  have hget₀ : Ω.bindings[π.pos]? = some (.named x₀, root) := hπi ▸ hget
  /- pinnability goes back across the write (below `M`, across the content's VGE) -/
  have hal₀ : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs := by
    intro P₁ e₁ P₂ y₁ hP₁ hy hb
    by_cases hQ₁ : ∀ U₁, P₁ ≠ (Q ++ e :: P) ++ U₁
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
          refine hal ((Q ++ e :: P) ++ []) e₁ P₂ _ hP₁ (by rw [List.append_nil]; exact hw.readback) ?_
          simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hb
      | cons e₂ U₁ =>
          obtain ⟨c₂, hc₂, hU₁⟩ := Read.cons_iff.mp hmU
          cases e₂ with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc₂
              subst hc₂
              obtain ⟨A₂, y', hy', hvy'⟩ := Value.VGE_m123D.read_fwd U₁ hv hU₁
              exact hal ((Q ++ e :: P) ++ .deref :: U₁) e₁ P₂ y' hP₁
                (hw.readback.append (Read.cons_iff.mpr ⟨w', rfl, hy'⟩))
                (hvy'.pinBlocks_fwd_m590A hb)
          | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc₂
  have hnv₀ : ¬ root.VisibleAlong π.projs := fun hv' => by
    by_cases hS : ∀ U, π.projs ≠ (Q ++ e :: P) ++ U
    · exact hnv ((hw.visibleAlong_nonext hS).mpr hv')
    · push Not at hS
      obtain ⟨U, hU⟩ := hS
      rw [hU] at hv'
      exact hnvW ((Read.visibleAlong_append hr U).mp hv').1
  by_cases hS : ∀ U, π.projs ≠ (Q ++ e :: P) ++ U
  · /- not at or below the written position: m453B's argument -/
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
            exact (Env.CrossNonSubj_m230I.noSubj_m437A hcf hget hWT hm₀ hα₀ hα₀p hal₀).elim
    have hcov := h π x₀ root ℓ α₀ α τ_p_0 τ_p w₁
      ⟨hcur', hnE, hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p, hα, hαp, hnv₀, harl₀⟩
    exact hcov.write_invisible_m590A hr hw hnvW
  /- at or below the written position -/
  push Not at hS
  obtain ⟨U, hU⟩ := hS
  cases U with
  | nil =>
      rw [List.append_nil] at hU
      rw [hU] at hrr
      cases Read.det hw.readback hrr
  | cons e₁ U' =>
      obtain ⟨Qa, S', a', τ_pa, τ_ca, βa, τ_fa, γ, v, hPQ, hrQ, hls, hst⟩ := harl
      /- the activated reserved loan lies strictly below `M` -/
      obtain ⟨a'', rfl⟩ : ∃ a'', Qa = (Q ++ e :: P) ++ .deref :: a'' := by
        rcases List.append_eq_append_iff.mp (hU.symm.trans hPQ) with ⟨a₁, hQa, hUa⟩ |
          ⟨c', hWc, hc'⟩
        · cases a₁ with
          | nil =>
              rw [List.append_nil] at hQa
              rw [hQa] at hrQ
              cases Read.det hw.readback hrQ
          | cons e₂ a'' =>
              rw [hQa] at hrQ
              obtain ⟨m, hm, hmr⟩ := hrQ.split
              cases Read.det hm hw.readback
              obtain ⟨c₂, hc₂, -⟩ := Read.cons_iff.mp hmr
              cases e₂ with
              | deref => exact ⟨a'', hQa⟩
              | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc₂
        · exfalso
          cases c' with
          | nil =>
              rw [List.append_nil] at hWc
              rw [← hWc] at hrQ
              cases Read.det hw.readback hrQ
          | cons e₃ c'' =>
              /- the activated reserved loan is at or above the container's child -/
              rcases List.append_eq_append_iff.mp hWc with ⟨a₂, hQa₂, hPa₂⟩ |
                ⟨c₂, hQc₂, hc₂⟩
              · /- `Qa = Q ++ a₂`, at or below the container -/
                cases a₂ with
                | nil =>
                    rw [List.append_nil] at hQa₂
                    rw [hQa₂] at hrQ
                    exact hnK' _ _ _ _ _ _ (Read.det hwK.readback hrQ)
                | cons e₄ P₁ =>
                    simp only [List.cons_append, List.cons.injEq] at hPa₂
                    obtain ⟨rfl, hP₁⟩ := hPa₂
                    /- the source reads an activated reserved loan at `Q ++ e :: P₁` -/
                    have hQaW : ∀ U₂, Q ++ e :: P₁ ≠ (Q ++ e :: P) ++ U₂ := fun U₂ hU₂ => by
                      have := congrArg List.length hU₂
                      rw [hP₁] at this
                      simp at this
                    rw [hQa₂] at hrQ
                    obtain ⟨r₀, hr₀, hrel₀⟩ := hw.read_back_nonext hr hQaW hrQ
                    obtain ⟨c₃, rfl⟩ : ∃ c₃, r₀ = .activatedResLoan a' τ_pa τ_ca βa τ_fa c₃ := by
                      rcases hrel₀ with he | ⟨T', -, hwT, -⟩
                      · exact ⟨_, he.symm⟩
                      · cases T' with
                        | nil => cases Read.det hwT.readback (.base rfl rfl)
                        | cons e₅ T' => exact Write.cons_inv_activatedResLoan hwT
                    obtain ⟨m, hm, hmr⟩ := hr₀.split
                    cases Read.det hm hrK
                    obtain ⟨c₄, hc₄, hcr⟩ := Read.cons_iff.mp hmr
                    rw [hc₀] at hc₄
                    cases hc₄
                    have hls₀ := hsl.loanSpine
                    rw [hP₁] at hls₀
                    have hl₁ := Value.LoanSpineAlong.suffix_m518B P₁ hls₀ hcr
                    exact Value.LoanSpineAlong.not_arl_m453B e₃ c'' hl₁
              · /- `Q = Qa ++ c₂`, the container below the activated reserved loan: it is read on
                   the fake loan's loan spine, which does not enter it -/
                cases c₂ with
                | nil =>
                    rw [List.append_nil] at hQc₂
                    rw [← hQc₂] at hrQ
                    exact hnK' _ _ _ _ _ _ (Read.det hwK.readback hrQ)
                | cons e₄ c₅ =>
                    rw [hQc₂] at hwK
                    have hrK' := hwK.readback
                    obtain ⟨m, hm, hmr⟩ := hrK'.split
                    cases Read.det hm hrQ
                    obtain ⟨d₁, hd₁, hd₁r⟩ := Read.cons_iff.mp hmr
                    simp only [List.cons_append, List.cons.injEq] at hc'
                    obtain ⟨rfl, hc''⟩ := hc'
                    simp only [List.cons_append, List.cons.injEq] at hc₂
                    obtain ⟨rfl, hc₅⟩ := hc₂
                    simp only [Value.childAt, Option.some.injEq] at hd₁
                    subst hd₁
                    cases c₅ with
                    | nil =>
                        cases Read.det (.base rfl rfl) hd₁r
                        simp [Value.IsContentContainer] at hct'
                    | cons e₆ c₆ =>
                        obtain ⟨d₂, hd₂, hd₂r⟩ := Read.cons_iff.mp hd₁r
                        rw [hc₅] at hc''
                        simp only [List.cons_append, List.cons.injEq, List.append_assoc] at hc''
                        obtain ⟨rfl, hc₆⟩ := hc''
                        simp only [Value.childAt, Option.some.injEq] at hd₂
                        subst hd₂
                        rw [hc₆] at hls
                        have hlK := Value.LoanSpineAlong.suffix_m518B c₆ hls hd₂r
                        exact M599B.container_not_loanSpine hct' e _ hlK
      /- the activated reserved loan in `M`'s content, back across the VGE (same content) -/
      have hrQ' := hrQ
      obtain ⟨m, hm, hmr⟩ := hrQ'.split
      cases Read.det hm hw.readback
      obtain ⟨c₂, hc₂, hrx'⟩ := Read.cons_iff.mp hmr
      simp only [Value.childAt, Option.some.injEq] at hc₂
      subst hc₂
      obtain ⟨A', y, hry, hvy⟩ := Value.VGE_m123D.read_back a'' hv hrx'
      obtain ⟨τ_c₀, τ_f₀, rfl⟩ := hvy.inv_arl_m590A
      have hrQ₀ : Read root ((Q ++ e :: P) ++ .deref :: a'')
          (.activatedResLoan a' τ_pa τ_c₀ βa τ_f₀ (.fakeMutLoan γ v)) :=
        hr.append (Read.cons_iff.mpr ⟨w, rfl, hry⟩)
      have hsplit : ∀ {r : Value} {τ_c' τ_f' : BC.Ty},
          Read (.activatedResLoan a' τ_pa τ_c' βa τ_f' (.fakeMutLoan γ v)) (.loan :: .loan :: S')
            r ↔ Read (.fakeMutLoan γ v) (.loan :: S') r := fun {r τ_c' τ_f'} => by
        rw [Read.cons_iff]
        simp [Value.childAt]
      have hrr' := hrr
      rw [hPQ] at hrr'
      obtain ⟨mQ', hmQ', hmS⟩ := hrr'.split
      cases Read.det hmQ' hrQ
      have hm₀ : Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w₁) := by
        rw [hPQ]
        exact hrQ₀.append (hsplit.mpr (hsplit.mp hmS))
      have hpa₀ : root.PinAlong π.projs := by
        rw [hU]
        rw [hU] at hpa
        have hpM := hpa.append_left hw.readback
        obtain ⟨d, hd, hdU⟩ := Value.pinAlong_cons.mp hpM
        cases e₁ with
        | deref =>
            simp only [Value.pinChildAt, Option.some.injEq] at hd
            subst hd
            exact Value.PinAlong.append_read
              (Value.pinAlong_cons.mpr ⟨w, rfl, hv.pinAlong_back_m590A U' hdU⟩) hpaW hr
        | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.pinChildAt] at hd
      have harl₀ : root.ArlFml_m456A π.projs :=
        ⟨(Q ++ e :: P) ++ .deref :: a'', S', a', τ_pa, τ_c₀, βa, τ_f₀, γ, v, hPQ, hrQ₀, hls, hst⟩
      have hcov := h π x₀ root ℓ α₀ α τ_p_0 τ_p w₁
        ⟨hcur', hnE, hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p, hα, hαp, hnv₀, harl₀⟩
      exact hcov.write_invisible_m590A hr hw hnvW

end BorrowCheck.LLBCA

end
