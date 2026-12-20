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
            refine ⟨.deref :: R2', w0, Read.cons_iff.mpr ⟨_, rfl, hR2'⟩, hty, fun x ch hin => ?_⟩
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
                  hins x ch ⟨Q1, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr1, hη⟩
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
      (M599B.rider_mb (hv.riderK_m574B hD hwfw)),
    hk.curHiddenPinned2V.writeOfSub_m216A hget hrAll hwAll hhid hanc'
      fun U ℓ' β₀ b τ0 τp u hmU hal hcur hb => ?_⟩
  · intro R' ℓ' β₀ β τ0 τp u _ hvis
    exact hnvW ((Read.visibleAlong_append hrAll _).mp hvis).1
  · cases U with
    | nil => cases Read.det (.base rfl rfl) hmU
    | cons e₁ U' =>
        obtain ⟨d, hd, hdU⟩ := Read.cons_iff.mp hmU
        cases e₁ with
        | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hd
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            obtain ⟨_, y, hry, hvy⟩ := Value.VGE_m123D.read_back U' hv hdU
            obtain ⟨_, u₀, rfl, -⟩ := Value.VGE_m123D.inv_mutBorrow hvy
            have hr₀ : Read root ((Q ++ e :: P) ++ .deref :: U') (.mutBorrow ℓ' β₀ (some b) τ0 τp u₀) :=
              hrAll.append (Read.cons_iff.mpr ⟨w, rfl, hry⟩)
            have hwPin' : w'.PinnableAlong (fun η => η = b ∨ η ∈ Ω.chain b) U' := by
              intro P₁ e₂ P₂ y₁ hP₁ hy₁ hbl
              exact hal ((Q ++ e :: P) ++ .deref :: P₁) e₂ P₂ y₁
                (by rw [hP₁]; simp only [List.append_assoc, List.cons_append])
                (hwAll.readback.append (Read.cons_iff.mpr ⟨w', rfl, hy₁⟩)) hbl
            have hwPin := hv.pinnableAlong_back_m605B hwPin'
            have hal₀ : root.PinnableAlong (fun η => η = b ∨ η ∈ Ω.chain b)
                ((Q ++ e :: P) ++ .deref :: U') := by
              intro P₁ e₂ P₂ y₁ hP₁ hy₁ hbl
              rcases List.append_eq_append_iff.mp hP₁ with ⟨R, hR, hR'⟩ | ⟨R, hR, _⟩
              · cases R with
                | nil =>
                    rw [List.append_nil] at hR
                    subst hR
                    cases Read.det hy₁ hrAll
                    simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hbl
                | cons e₃ R' =>
                    subst hR
                    simp only [List.cons_append, List.cons.injEq] at hR'
                    obtain ⟨rfl, hU'⟩ := hR'
                    obtain ⟨m, hm, hmR⟩ := hy₁.split
                    cases Read.det hm hrAll
                    obtain ⟨c₁, hc₁, hR₁⟩ := Read.cons_iff.mp hmR
                    simp only [Value.childAt, Option.some.injEq] at hc₁
                    subst hc₁
                    exact hwPin R' e₂ P₂ y₁ hU' hR₁ hbl
              · cases R with
                | nil =>
                    rw [List.append_nil] at hR
                    subst hR
                    cases Read.det hy₁ hrAll
                    simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hbl
                | cons e₃ R' =>
                    have hQ₁ : ∀ U₁, P₁ ≠ (Q ++ e :: P) ++ U₁ := fun U₁ hU₁ => by
                      have := congrArg List.length hU₁
                      have := congrArg List.length hR
                      simp only [List.length_append, List.length_cons] at *
                      omega
                    obtain ⟨y', hy', hrel'⟩ := Write.read_fwd_nonext hwAll hrAll hQ₁ hy₁
                    refine hal P₁ e₂ P₂ y' hP₁ hy' ?_
                    rcases hrel' with rfl | ⟨T', hWT, hwT, -⟩
                    · exact hbl
                    · cases T' with
                      | nil => exact (hQ₁ [] (by simpa using hWT.symm)).elim
                      | cons e₄ T'' => exact ((Write.head_cons hwT).1 _).mpr hbl
            exact hk.curHiddenPinned2V ⟨i, (Q ++ e :: P) ++ .deref :: U'⟩ ℓ' β₀ b τ0 τp u₀
              (.base hl hr₀) hcur ⟨x, root, hget, hal₀⟩ hb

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

/-- HIDE-NORM's normed borrow (round m628A): a view-carrying subject below `MB(…, none, …, w')` is
    one of `MB(…, some a, …, w)` at the same path, the contents being related by a VGE (which keeps
    every mutable borrow's header); the normed borrow itself has view `none`, so is no subject. -/
theorem Value.subjBack_normVGE_m628A {Δ : TyVarCtx} {G : BC.LftCtx} {A : BC.LftSet}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w w' : Value}
    (hv : Value.VGE_m123D D Δ G A w w') :
    Value.SubjBack_m463B (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') := by
  intro T H ℓ' β₀ β σ_0 σ u hrd hpa hpin
  cases T with
  | nil => cases Read.det hrd (.base rfl rfl)
  | cons e T =>
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hrd
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          obtain ⟨d', hd', hpd⟩ := Value.pinAlong_cons.mp hpa
          simp only [Value.pinChildAt, Option.some.injEq] at hd'
          subst hd'
          obtain ⟨A', y, hry, hvy⟩ := Value.VGE_m123D.read_back T hv hdr
          obtain ⟨A'', u₀, rfl, -⟩ := Value.VGE_m123D.inv_mutBorrow hvy
          have hrk : Read (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) [.deref] w :=
            Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩
          refine ⟨.deref :: T, ℓ', σ_0, σ, u₀, Read.cons_iff.mpr ⟨w, rfl, hry⟩,
            ⟨w, rfl, hv.pinAlong_back_m605B T hpd⟩, ?_⟩
          exact Value.PinnableAlong.append (Q := [.deref])
            (fun P₁ e P₂ y hP hy => by
              cases P₁ with
              | nil =>
                  cases Read.det hy (.base rfl rfl)
                  simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo]
              | cons q P₁ => simp at hP) hrk
            (hv.pinnableAlong_back_m605B (hpin.cons_inv rfl))
      | var | loan | cycle | bot | ifThenElse | field _ => simp [Value.childAt] at hd

/-- **The walk's cover across HIDE-NORM** (round m599B; round m628A: the widened G_vis-only cover —
    HIDE-NORM rewrites the content container `K` at `Q` into `K'` keeping its BC view, both opaque;
    the anchor carry `Env.WalkCov_m437A.anchor_m463B` with the correspondence of the normed borrow,
    `Value.subjBack_normVGE_m628A`, written at `e :: P` of `K`). -/
theorem Env.WalkCov_m437A.hideNormWrite_m599B {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : String → Prop}
    {Ω Ω' : Env} (h : Env.WalkCov_m437A D Δ Γ E Ω) (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (hs : Env.ExitHideNormStep_m599B D Δ Γ Ω Ω') :
    Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x₀, root, out, Q, e, P, K, K', ℓ₀, β₀, b, σ_0, σ, w, w', A, hget, -, hpaW, hrK, hct,
    hrM, hwM, hwK, hv, -, -, -, hto, hct', -, -, -, -, -, rfl⟩ := hs
  exact h.anchor_m463B hget (Value.PinAlong.prefix hpaW) hrK hwK hto
    (fun e' => hct.visibleChildAt_none e') (fun e' => hct'.visibleChildAt_none e')
    (Value.subjBack_write_m463B hwM hrM (hpaW.append_left hrK) (Value.subjBack_normVGE_m628A hv))
    (fun a => by rw [hhid]) (fun p => by rw [hanc])

end BorrowCheck.LLBCA

end
