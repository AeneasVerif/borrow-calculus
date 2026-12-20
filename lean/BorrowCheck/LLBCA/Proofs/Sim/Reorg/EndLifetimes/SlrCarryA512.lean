module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrCarry453
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrDemoteA512

/-!
# SLR-DEMOTE, either container: the carries of the End exit's live step (round m512A)

`reports/bc3-wA-m512.md`. m453B's carries (`SlrCarry453.lean`) read only the common write form
(`Env.SlrWriteG_m512A`: a current-frame binding, the read and the write at an invisible position, the
hides, (CF)); restated here on that form, they hold for `Env.ExitWrapVStepSlrG_m512A` (a fold field or
activated content), the third arm of the witnessed WRAP-V read by `Env.exitLiveStepCarryE_all`.
OSV by the current-frame update (`Env.OuterStructViews_m146D.updateCur_m475B`).

Round m561A (`reports/bc3-wA-m561.md`): the third arm's third disjunct, SLR-W
(`Env.ExitWrapVStepSlrWG_m561A`, its write form `Env.SlrWriteW_m561A`): the leaf is the walk-side
ACT-LIFT leaf (`Value.slrW_actLeaf_m561A`), so `rb_hidden_eq` is `Value.ActLeaf_m452I.rbEqOn_m507A`;
the kill-step half of the End kit and the gated forms read OUTER-frame borrows only, kept by a
current-frame update (`Env.SimKitKS.updateCur_m561A`, `Env.RFormsGE_m315B.updateCur_m561A`); F‴ₕ is the
walk's `Env.FksViewHidUnprot_m112D.deadWrapX_m419I` (the content's typings transfer, (CF) gives the
crossing fact); the anchor form peels the wraps (`Value.shrWrap_peelW_m561A`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Round m561A: current-frame updates and the SLR-W leaf -/

/-- **The kill-step half of the End kit across a current-frame update** keeping the hidden lifetimes
    and the anchor pairs: its subjects are outer-frame borrows, read the same. -/
theorem Env.SimKitKS.updateCur_m561A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {root out : Value} (h : Env.SimKitKS D Δ Γ [] Ω) (hV : Env.VisNS_m216A Γ Ω)
    (hl : Ω.lookup i = some root) (hi : i < Ω.curFrame.bindings.length)
    (hhid : (Ω.update i out).hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.SimKitKS D Δ Γ [] (Ω.update i out) := by
  have hw : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hch : ∀ α₀, ∀ η ∈ Env.chain Ω α₀, η ∈ Env.chain (Ω.update i out) α₀ := fun α₀ η hη => by
    rwa [Env.chain_congr_perm (fun x => by rw [hhid]) hanc α₀]
  have hlen := Env.curFrame_bindings_length_update Ω i out
  refine h.stepV_m216A hV (Env.hctx_congr (fun x => by rw [hhid]) hanc) hhid
    (Env.prot_congr_perm rfl hanc) (Env.frz_congr_perm_cE2 hanc)
    fun q ℓ α₀ a τ0 τp w hq ho _ => ?_
  have ho₀ : Ω.OutsideCurFrame q := by
    unfold Env.OutsideCurFrame at ho ⊢
    rwa [hlen] at ho
  have hne : i ≠ q.pos := by
    unfold Env.OutsideCurFrame at ho₀
    omega
  have hnb : ∀ (e : PathElem) (S : PathElems), q ≠ (⟨i, []⟩ : Path) ++ (e :: S) :=
    fun e S he => hne (congrArg Path.pos he).symm
  obtain ⟨hl', hrd⟩ := hq
  have h₀ : EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ0 τp w) :=
    .base (by rwa [Env.lookup_update_ne hne] at hl') hrd
  exact ⟨q, w, h₀, fun _ h => h, Env.InsideFoldedHidingChain.transport (hch α₀)
    (fun β h => (hw.insideFoldedHiding_iff q hnb).mpr h), ho₀⟩

/-- **The gated forms across a current-frame update** keeping the hidden lifetimes and the anchor
    pairs: their subjects lie below every depth's frames, read the same, unexposed at the source. -/
theorem Env.RFormsGE_m315B.updateCur_m561A {Δ : TyVarCtx} {Γ : BC.LftCtx} {k : Nat}
    {S H : Finset Lifetime} {Ω : Env} {i : Nat} {root out : Value}
    (h : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω)
    (hU : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω)
    (hl : Ω.lookup i = some root) (hi : i < Ω.curFrame.bindings.length)
    (hhid : (Ω.update i out).hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) (Ω.update i out) := by
  have hw : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hch : ∀ α₀, ∀ η ∈ Env.chain Ω α₀, η ∈ Env.chain (Ω.update i out) α₀ := fun α₀ η hη => by
    rwa [Env.chain_congr_perm (fun x => by rw [hhid]) hanc α₀]
  refine h.stepV_m315B (fun q ℓ α₀ a τ0 τp w hq ho _ hS _ => .inl ?_)
    (fun q ℓ α₀ a τ0 τp w hq ho _ hS => .inl ?_)
  · have ho₀ : Call.Env.outOffset (k + 1) Ω ≤ q.pos := by
      rw [← Env.outOffset_write_m342 hw k]
      exact ho
    have hne : i ≠ q.pos := by
      have := Env.curFrame_le_outOffset_m342 k Ω
      omega
    have hnb : ∀ (e : PathElem) (S : PathElems), q ≠ (⟨i, []⟩ : Path) ++ (e :: S) :=
      fun e S he => hne (congrArg Path.pos he).symm
    obtain ⟨hl', hrd⟩ := hq
    have h₀ : EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ0 τp w) :=
      .base (by rwa [Env.lookup_update_ne hne] at hl') hrd
    exact ⟨q, w, h₀, fun _ h => h, Env.InsideFoldedHidingChain.transport (hch α₀)
      (fun β h => (hw.insideFoldedHiding_iff q hnb).mpr h), ho₀, hU.notVisible_m315B h₀ ho₀ hS⟩
  · have ho₀ : Call.Env.outOffset (k + 1) Ω ≤ q.pos := by
      rw [← Env.outOffset_write_m342 hw k]
      exact ho
    have hne : i ≠ q.pos := by
      have := Env.curFrame_le_outOffset_m342 k Ω
      omega
    obtain ⟨hl', hrd⟩ := hq
    have h₀ : EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ0 τp w) :=
      .base (by rwa [Env.lookup_update_ne hne] at hl') hrd
    exact ⟨q, w, h₀, fun _ h => h, ho₀, hU.notVisible_view_m315B h₀ ho₀ hS⟩

/-- The peel drops the stack of wraps. -/
theorem Value.shrWrap_peelW_m561A (w : Value) :
    ∀ L : List (LoanId × Option Lifetime), (Value.shrWrap_m117C L w).peelW_m155I = w.peelW_m155I
  | [] => rfl
  | (ℓ, γ) :: L => by
      simp only [Value.shrWrap_m117C, Value.peelW_m155I]
      exact Value.shrWrap_peelW_m561A w L

/-- **`rb_hidden_eq` across SLR-DEMOTE** (either container). -/
theorem Env.ExitWrapVStepSlrG_m512A.rb_m512A {Δ : TyVarCtx} {Γ : BC.LftCtx} {H : List Lifetime}
    {Ω Ω' : Env} (h : Env.ExitWrapVStepSlrG_m512A D Δ Γ Ω Ω') (hrb : Env.RbOn_m418B H Ω) :
    Env.RbOn_m418B H Ω' := by
  rcases h.writeG_m512A with hG | hW
  · obtain ⟨i, x, root, out, W, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, -,
      hrAll, hwAll, -, hhs, -, -, -, -, -, rfl⟩ := hG
    have hroot : root.RbEqOn H := hrb (_, root) (List.mem_of_getElem? hget)
    have hnew := Value.slr_rbEqOn_m453B (ℓn := ℓn) (γ := γ) hhs (hroot.read hrAll)
    intro p hp
    rcases Env.mem_bindings_update_m418B hp with h' | h'
    · exact hrb p h'
    · exact h' ▸ hroot.write hnew hwAll
  · obtain ⟨i, x, root, out, W, L, ℓ, a₀, b₀, a, b, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, -,
      hrAll, hwAll, -, hhs, -, -, -, -, -, -, rfl⟩ := hW
    have hroot : root.RbEqOn H := hrb (_, root) (List.mem_of_getElem? hget)
    have hnew := (Value.slrW_actLeaf_m561A (L := L) (ℓ := ℓ) (a₀ := a₀) (b₀ := b₀) (a := a)
      (b := b) (τ_p := τ_p) (τ_f := τ_f) (τs_f := τs_f) (vis := vis) hhs).rbEqOn_m507A
      (hroot.read hrAll)
    intro p hp
    rcases Env.mem_bindings_update_m418B hp with h' | h'
    · exact hrb p h'
    · exact h' ▸ hroot.write hnew hwAll

theorem Env.ExitWrapVStepSlrG_m512A.outBindings_m512A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitWrapVStepSlrG_m512A D Δ Γ Ω Ω') :
    Ω'.outFrames.bindings = Ω.outFrames.bindings := by
  obtain ⟨i, out, hi, rfl⟩ := h.cur
  rw [Env.outFrames_update_of_lt Ω i out hi]

/-- **`outer_mb_syn` across SLR-DEMOTE** (either container; a current-frame write). -/
theorem Env.ExitWrapVStepSlrG_m512A.mb_m512A {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.ExitWrapVStepSlrG_m512A D Δ Γ Ω Ω') (hP : Env.OuterMbSynIn_m367B Γ' E Ω) :
    Env.OuterMbSynIn_m367B Γ' E Ω' :=
  hP.of_outFrames_m367B h.outBindings_m512A

/-- **`outer_nf_syn` across SLR-DEMOTE** (either container; a current-frame write). -/
theorem Env.ExitWrapVStepSlrG_m512A.nf_m512A {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.ExitWrapVStepSlrG_m512A D Δ Γ Ω Ω') (hP : Env.OuterNFSynInA_m402A Γ' E Ω) :
    Env.OuterNFSynInA_m402A Γ' E Ω' :=
  hP.of_outFrames_m402A h.outBindings_m512A

/-- **The per-depth step across SLR-DEMOTE** (either container). -/
theorem Env.ExitWrapVStepSlrG_m512A.synStep_m512A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapVStepSlrG_m512A D Δ Γ Ω Ω') (hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden)
    (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.SynStep_m372B Ω Ω' := by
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

/-- **OSV across SLR-DEMOTE** (either container: a current-frame update; OSV reads outer-frame
    bindings only). -/
theorem Env.ExitWrapVStepSlrG_m512A.osv_m512A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.ExitWrapVStepSlrG_m512A D Δ Γ Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (h : Env.OuterStructViews_m146D Γ Ω) :
    Env.OuterStructViews_m146D Γ Ω' := by
  rcases hs.writeG_m512A with hG | hW
  · obtain ⟨i, x, root, out, W, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, hi,
      -, -, -, -, -, -, -, -, -, rfl⟩ := hG
    exact h.updateCur_m475B hget hi hhid fun p => by rw [hanc]
  · obtain ⟨i, x, root, out, W, L, ℓ, a₀, b₀, a, b, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, hi,
      -, -, -, -, -, -, -, -, -, -, rfl⟩ := hW
    exact h.updateCur_m475B hget hi hhid fun p => by rw [hanc]

/-- **The gated forms across SLR-DEMOTE** (either container; every crossed borrow is in the
    current frame, so none is gated). -/
theorem Env.RFormsGE_m315B.exitSlrG_m512A {Δ : TyVarCtx} {Γ : BC.LftCtx} {k : Nat}
    {S H : Finset Lifetime} {Ω Ω' : Env} (h : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω)
    (hU : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω) (hSh : ∀ x ∈ S, x ∈ Ω.hidden)
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (hs : Env.ExitWrapVStepSlrG_m512A D Δ Γ Ω Ω') :
    Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω' := by
  have hanc' : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  rcases hs.writeG_m512A with hG | hW
  swap
  · obtain ⟨i, x, root, out, W, L, ℓ, a₀, b₀, a, b, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, hi,
      -, -, -, -, -, -, -, -, -, -, rfl⟩ := hW
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact h.updateCur_m561A hU hl hi hhid hanc'
  obtain ⟨i, x, root, out, W, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, hi,
    hrAll, hwAll, -, hhs, -, -, -, -, -, rfl⟩ := hG
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, W⟩ (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) := .base hl hrAll
  have hww : EnvWrite Ω ⟨i, W⟩
      (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) (Ω.update i out) :=
    .base hl hwAll rfl
  refine h.wrapBack_m315B hU hSh hww hhid hanc' (EnvWrite.slrBack_m453B hhs hr hww)
    fun q ℓ' α₀ a' τ0 τp w₀ w S₂ hq h₀ hπ hW ⟨ho, _⟩ b' ht => ?_
  exfalso
  unfold Env.OutsideCurFrame at ho
  rw [show q.pos = i from (congrArg Path.pos hπ).symm] at ho
  omega

/-- No pinnable mutable borrow lies at or below a stack of shared loans wrapping a pinning blocker. -/
private theorem noPinMb_shrWrap_blocker {inner : Value} {H : Lifetime → Prop}
    (hpb : inner.PinBlocks H)
    (hne : ∀ ℓ α₀ a τ0 τp w, inner ≠ .mutBorrow ℓ α₀ (some a) τ0 τp w) :
    ∀ (L : List (LoanId × Option Lifetime)) (U : PathElems)
      (ℓ : LoanId) (α₀ b : Lifetime) (τ0 τp : BC.Ty) (w : Value),
      Read (Value.shrWrap_m117C L inner) U (.mutBorrow ℓ α₀ (some b) τ0 τp w) →
      (Value.shrWrap_m117C L inner).PinnableAlong H U → False
  | [], U, ℓ, α₀, b, τ0, τp, w, hr, hp => by
      cases U with
      | nil => exact hne ℓ α₀ b τ0 τp w (Read.det (.base rfl rfl) hr)
      | cons e U' => exact hp [] e U' inner rfl (.base rfl rfl) hpb
  | (_, _) :: L, U, ℓ, α₀, b, τ0, τp, w, hr, hp => by
      cases U with
      | nil => cases Read.det (.base rfl rfl) hr
      | cons e U' =>
          obtain ⟨c, hc, hcU⟩ := Read.cons_iff.mp hr
          cases e with
          | deref | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.shrWrap_m117C, Value.childAt] at hc
          | loan =>
              simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hc
              subst hc
              exact noPinMb_shrWrap_blocker hpb hne L U' ℓ α₀ b τ0 τp w hcU
                (Value.PinnableAlong.suffix_of_read
                  (Read.cons_iff.mpr ⟨Value.shrWrap_m117C L inner, rfl, .base rfl rfl⟩) hp)

/-- **The End kit across SLR-DEMOTE** (either container; the twin of
    `Env.EndKit_m196C.exitSlr_m453B`). -/
theorem Env.EndKit_m196C.exitSlrG_m512A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hk : Env.EndKit_m196C D Δ Γ Ω) (hcore : Env.SimInvariantCore D Δ Γ Ω)
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.ExitWrapVStepSlrG_m512A D Δ Γ Ω Ω') : Env.EndKit_m196C D Δ Γ Ω' := by
  have hanc' : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  rcases h.writeG_m512A with hG | hW
  swap
  · obtain ⟨i, x, root, out, W, L, ℓ, a₀, b₀, a, b, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, hi,
      hrAll, hwAll, -, hhs, -, hcf, -, -, -, hnvW, rfl⟩ := hW
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hHid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
    have hr : EnvRead Ω ⟨i, W⟩ (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) := .base hl hrAll
    have hww : EnvWrite Ω ⟨i, W⟩
        (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f))
        (Ω.update i out) := .base hl hwAll rfl
    have hnvπ : ¬ Ω.VisiblePath ⟨i, W⟩ := by
      rintro ⟨x', v, hv, hvis⟩
      change Ω.bindings[i]? = _ at hv
      rw [hget] at hv
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
      exact hnvW hvis
    have hdw := Value.slrW_actLeaf_m561A (L := L) (ℓ := ℓ) (a₀ := a₀) (b₀ := b₀) (a := a)
      (b := b) (τ_p := τ_p) (τ_f := τ_f) (τs_f := τs_f) (vis := vis) hhs
    exact ⟨hk.loansLandedOuter.updateCur_m350B hget hi hHid hanc',
      hk.promiseLandedOuter.updateCur_m350B hget hi hHid hanc',
      hk.simKitKS.updateCur_m561A hcore.visNS_m216A hl hi hhid hanc',
      hk.fksViewHidUnprot.deadWrapX_m419I hdw hr hww hnvπ (Env.CrossFactW_m419I.of_cf hcf) hhid
        hanc,
      hk.curHiddenPinned2V.writeOfSub_m216A hget hrAll hwAll hhid hanc'
        fun U ℓ' α₀' b' τ0 τp w hmU hal _ _ =>
          (noPinMb_shrWrap_blocker (inner := .resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)
            trivial (fun _ _ _ _ _ _ he => by cases he) L U ℓ' α₀' b' τ0 τp w hmU
            (Value.PinnableAlong.suffix_of_read hwAll.readback hal)).elim⟩
  obtain ⟨i, x, root, out, W, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, hi,
    hrAll, hwAll, -, hhs, hcf, -, -, -, -, rfl⟩ := hG
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hHid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
  have hr : EnvRead Ω ⟨i, W⟩ (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) := .base hl hrAll
  have hww : EnvWrite Ω ⟨i, W⟩
      (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) (Ω.update i out) :=
    .base hl hwAll rfl
  have hback := EnvWrite.slrBack_m453B hhs hr hww
  have hks := Env.endKS_wrapBack_m216A hk.simKitKS hk.fksViewHidUnprot hcore.visNS_m216A hww hhid
    hanc' hback
    (fun q ℓ' α₀ a' τ0 τp w₀ w S hq h₀ hπ hW ⟨ho, _⟩ b' ht => by
      exfalso
      unfold Env.OutsideCurFrame at ho
      rw [show q.pos = i from (congrArg Path.pos hπ).symm] at ho
      omega)
  exact ⟨hk.loansLandedOuter.updateCur_m350B hget hi hHid hanc',
    hk.promiseLandedOuter.updateCur_m350B hget hi hHid hanc', hks.1,
    hk.fksViewHidUnprot.wrapBackCF_m230I hcore.visNS_m216A hww hhid hanc' hback hcf,
    hk.curHiddenPinned2V.writeOfSub_m216A hget hrAll hwAll hhid hanc'
      fun U ℓ' α₀' b' τ0 τp w hmU hal _ _ =>
        (noPinMb_shrWrap_blocker (inner := .resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)
          trivial (fun _ _ _ _ _ _ he => by cases he) [(ℓn, γ)] U ℓ' α₀' b' τ0 τp w hmU
          (Value.PinnableAlong.suffix_of_read hwAll.readback hal)).elim⟩

/-- **SLR-DEMOTE keeps the current frame's anchor form** (either container; the peel drops the new
    shared loan and the hides). -/
theorem Env.ExitWrapVStepSlrG_m512A.curAnchHard_m512A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω₁ : Env} (hs : Env.ExitWrapVStepSlrG_m512A D Δ Γ Ω Ω₁)
    (hanc : Ω₁.anchors = Ω.anchors) (h : Env.CurAnchHard_m205B Γ E Ω) :
    Env.CurAnchHard_m205B Γ E Ω₁ := by
  rcases hs.writeG_m512A with hG | hW
  swap
  · obtain ⟨i, x, root, out, W, L, ℓ, a₀, b₀, a, b, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, hi,
      hrAll, hwAll, -, -, -, -, -, -, -, -, rfl⟩ := hW
    refine h.update_m211B (Env.prot_congr_perm rfl fun p => by rw [hanc]).symm.subset
      fun x' root' hget' hroot => ?_
    rw [Env.curFrame_bindings_getElem? hi] at hget'
    rw [hget] at hget'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget')
    obtain ⟨r₁, hw₁⟩ := read_write_exists hrAll
      (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)
    have h₁ : r₁.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω) := hroot.write_leaf_m211B hw₁ hrAll
      (fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ he => by cases he)
    have hw₂ := Write.overwrite hw₁ hwAll
    have hpe : out.peelW_m155I = r₁.peelW_m155I :=
      Write.peelW_same_m453B hw₂ hw₁.readback (Value.shrWrap_peelW_m561A _ L)
    unfold Value.AnchMBP_m207B at h₁ ⊢
    rw [hpe]
    exact h₁
  obtain ⟨i, x, root, out, W, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, hi,
    hrAll, hwAll, -, hhs, -, -, -, -, -, rfl⟩ := hG
  refine h.update_m211B (Env.prot_congr_perm rfl fun p => by rw [hanc]).symm.subset
    fun x' root' hget' hroot => ?_
  rw [Env.curFrame_bindings_getElem? hi] at hget'
  rw [hget] at hget'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget')
  obtain ⟨r₁, hw₁⟩ := read_write_exists hrAll
    (.resLoan false ℓ a₀ none τ_p v_c vis b₀ b τ_f τs_f)
  have h₁ : r₁.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω) := hroot.write_leaf_m211B hw₁ hrAll
    (fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun _ _ _ _ _ _ he => by cases he)
  have hw₂ := Write.overwrite hw₁ hwAll
  have hpe : out.peelW_m155I = r₁.peelW_m155I :=
    Write.peelW_same_m453B hw₂ hw₁.readback (by simp only [Value.peelW_m155I, hhs.peelW_eq])
  unfold Value.AnchMBP_m207B at h₁ ⊢
  rw [hpe]
  exact h₁

/-- **P3-N across SLR-DEMOTE** (either container; a current-frame write). -/
theorem Env.ExitWrapVStepSlrG_m512A.tuN_m512A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapVStepSlrG_m512A D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' := by
  rcases h.writeG_m512A with hG | hW
  · obtain ⟨i, x, root, out, W, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, hi,
      -, -, -, -, -, -, -, -, -, rfl⟩ := hG
    exact hP3.update_cur_m453B hget hi
  · obtain ⟨i, x, root, out, W, L, ℓ, a₀, b₀, a, b, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, hi,
      -, -, -, -, -, -, -, -, -, -, rfl⟩ := hW
    exact hP3.update_cur_m453B hget hi

/-- **P3-X across SLR-DEMOTE** (either container; a current-frame write). -/
theorem Env.ExitWrapVStepSlrG_m512A.tuX_m512A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapVStepSlrG_m512A D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω' := by
  rcases h.writeG_m512A with hG | hW
  · obtain ⟨i, x, root, out, W, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, hi,
      -, -, -, -, -, -, -, -, -, rfl⟩ := hG
    exact hP3.update_cur_m453B hget hi
  · obtain ⟨i, x, root, out, W, L, ℓ, a₀, b₀, a, b, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, hi,
      -, -, -, -, -, -, -, -, -, -, rfl⟩ := hW
    exact hP3.update_cur_m453B hget hi

end BorrowCheck.LLBCA

end
