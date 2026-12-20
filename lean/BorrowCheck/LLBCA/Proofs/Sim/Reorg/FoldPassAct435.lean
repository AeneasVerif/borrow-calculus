module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitFF487
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActRaise282
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActDemote339
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitSyncA424
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActWrapDR
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLive

/-!
# The fold pass in activated content: the exit's new rewrite kinds as pass moves (round m435A)

Item (4) of `reports/bc3-wA-m435.md` (round 5 PASS-ACT of `reports/bc3-wI-m410.md`): the End
exit's rewrites of an activated node's content that the pass had no producer for are steps of the
pass in the CURRENT frame (`Env.FoldPassMove.cur`: the outer frames are kept). `sim_inv` of the
target by the exit kind's retarget data (`Env.RetargetFacts.*`) and
`Env.RetargetFacts.simInvariantCur_m144A`; F‴ₕ of the target by round m375B's node-rewrite transport
(`Env.FksViewHidUnprot_m112D.rewriteNV_m375B`: the rewritten node lies in activated content, never
visible; its borrows are the old node's, `Value.MbFoldBack_m119D.same`).

* `fold_pass_actDemote_m435A`: ActDEMOTE (`Env.ActDemoteStep_m334I`), one live reservation fewer;
  `fold_pass_actHide_m435A` (ActHIDE-X), `fold_pass_hideSeq_m435A`, `fold_pass_actDemoteH_m435A`
  (`Env.ActDemoteHCand_m356B`: crates KRC-F, A1C-F of `reports/bc3-wI-m410.md`).
* `fold_pass_syncA_m435A` (SYNC-A, `Env.ActLowerAStep_m424A`), `Env.PassActCand_m435A` /
  `fold_pass_actCand_m435A` (the activated WRAP / W-DR candidates, factored from
  `fold_pass_residual`), `Env.PassSyncARun_m435A` / `fold_pass_syncARun_m435A` (SYNC-A steps
  then an activated outcome: crate K6F-F's route).
* `Env.PassWrapVAct_m435A` (the End exit's `Env.ExitWrapVStepAct` in the current frame without its
  crossing clause), `fold_pass_wrapVAct_m435A`, `fold_pass_wrapVAnyCand_m435A` (the exit's gap-V
  candidate `Env.ActWrapVAnyCand_m433A`, WRAP-V-RES / K6-UP).

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **ActDEMOTE is a step of the pass** (round m435A; current frame): the Reorg-Subtype and the
    retarget data by `Env.RetargetFacts.actDemoteStep_m339A`; `sim_inv` by
    `Env.RetargetFacts.simInvariantCur_m144A`, F‴ₕ of the target by
    `Env.FksViewHidUnprot_m112D.rewriteNV_m375B` at the de-reserved node (same children, no mutable
    borrow, below the activated node: invisible); the visible dead pins and the caller-frame facts
    as for the activated WRAP (`fold_pass_actWrap_m152A`: nothing below an activated node is
    visible); the carry (the outer frames are kept). It lowers `rlTrueCount`
    (`Env.ActDemoteStep_m334I.rlTrueCount_lt`). -/
theorem fold_pass_actDemote_m435A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' : Env} {i : Nat} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.ActDemoteStep_m334I D Δ Γ₀ i Ω Ω')
    (hcur : i < Ω.curFrame.bindings.length) :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount < Ω.rlTrueCount := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  /- round m503A: the activated-content step keeps R10.3 (m487A, no hypothesis) -/
  have hFF := fun hff hW => h.ff_m487A hff hW
  obtain ⟨hreorg, hf, hto, hancEq⟩ := Env.RetargetFacts.actDemoteStep_m339A hinv.toCore h
  have hlt := h.rlTrueCount_lt
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, hQ,
    hrK, hwK, hs, hc, -, hP, hrc, hwP, -, -, -, -, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hhid : (Ω.update i out).hidden = Ω.hidden := hf.hidden
  obtain ⟨-, hctK'⟩ := Value.actStored_contentContainer hs c'
  /- the rider at the de-reserved node: same children, no mutable borrow -/
  have hmb : Value.MbFoldBack_m119D (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
      (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) :=
    Value.MbFoldBack_m119D.same (fun e => Value.childAt_dresKept_m339A e)
      (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ he => by cases he)
  /- the write is below the activated node: invisible, on a folded spine -/
  have hrc₀ : Read root (Q ++ [.loan]) c := hrK.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hnvQ : ¬ root.VisibleAlong (Q ++ [.loan]) := fun hvis => by
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis hrK)
    rw [Value.actStored_visibleChildAt hs] at hd
    cases hd
  have hnvAll : ¬ root.VisibleAlong (Q ++ .loan :: P) := by
    have h' := Value.not_visibleAlong_ext_m77B hrc₀ hnvQ P
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h'
  have hcP : c.FoldedSpineAlong P :=
    Value.LoanSpineAlong.foldedSpine P (Value.HoldChainTo_m334I.loanSpine P hP)
  have huP : u.FoldedSpineAlong (.loan :: P) := by
    cases u with
    | activatedResLoan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hcP
    | activatedResBorrow =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hcP
    | _ => simp [Value.actStored] at hs
  have hsp : root.FoldedSpineAlong (Q ++ .loan :: P) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, huP⟩
  /- F‴ₕ of the target -/
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ₀ (Ω.update i out) := by
    have hI := Env.SimInvariant.toEC_m90I hinv
    have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.fksViewHidUnprot
    have hp2 : Env.HiddenPinned2 Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.hiddenPinned2
    have hp2V : Env.CurHiddenPinned2V Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
    exact hsrc.rewriteNV_m375B hp2 hp2V (Value.WellFormed.cons_hidden hD (hwf.bindingsWf _ hmem))
      hcur hget (fun a => by rw [hhid]) (fun p => by rw [hancEq]) hsp
      (fun R' _ _ _ _ _ _ _ => Value.not_visibleAlong_ext_m77B hrAll hnvAll R') hrAll hwAll
      (hmb.toK_m126D _)
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva)
      (hpin2V := (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
        Env.CurHiddenPinned2V Γ₀ Ω).writeBlocker (EnvWrite.base (π := ⟨i, Q ++ .loan :: P⟩) hl hwAll rfl)
        (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)
        (fun a => by rw [hhid]) (fun p => by rw [hancEq]))
  /- the visible dead pins: nothing below the activated node is visible -/
  have hewQ : EnvWrite Ω ⟨i, Q⟩ (u.actSet c') (Ω.update i out) := .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hewQ (fun e S hv => by
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
      rw [hctK'.visibleChildAt_none] at hd
      cases hd)
    (fun ℓ α₀ τ_p_0 τ_p v_c => Value.actSet_ne_mutBorrow_m152A hs ℓ α₀ none τ_p_0 τ_p v_c)
  /- the caller-frame facts: the write is below the activated node -/
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun _ => hnvAll) hsp.var_bot_not_mem.1
      hmb.2
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancEq], hfr⟩
  exact ⟨⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancEq], hfr,
    fun _ _ _ hL _ _ _ =>
      (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancEq])).toX hL,
    .single_move h0 (.cur hout),
    .inl fun hff => hFF hff (Env.hctx_congr (fun a => by rw [h0.2.2.2.2.1]) h0.2.2.2.2.2.1)⟩, hlt⟩

/-- **ActHIDE(-X) is a step of the pass** (round m435A; current frame): as
    `fold_pass_actDemote_m435A`, with the retarget data `Env.RetargetFacts.actHideStep_m356B` and
    the rider at the hidden shared loan (same children); the borrows crossed above the loan are
    strict ancestors of the rewritten node on a folded spine (round m119D's F‴ₕ transport). It keeps
    `rlTrueCount`. -/
theorem fold_pass_actHide_m435A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' : Env} {i : Nat} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.ActHideStep_m356B D Δ Γ₀ i Ω Ω')
    (hcur : i < Ω.curFrame.bindings.length) :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  /- round m503A: the activated-content step keeps R10.3 (m487A, no hypothesis) -/
  have hFF := fun hff hW => h.ff_m487A hff hW
  obtain ⟨hreorg, hf, hto, hancEq⟩ := Env.RetargetFacts.actHideStep_m356B hinv.toCore h
  obtain ⟨x, root, out, Q, u, c, c', τ_s, S, ℓ, γ, w, hget, hQ, hrK, hwK, hs, hc, -, hS, hrc, hwP,
    -, -, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hhid : (Ω.update i out).hidden = Ω.hidden := hf.hidden
  obtain ⟨-, hctK'⟩ := Value.actStored_contentContainer hs c'
  /- the rider at the hidden loan: same children, no mutable borrow -/
  have hmb : Value.MbFoldBack_m119D (.shrLoan true ℓ γ w) (.shrLoan false ℓ γ w) :=
    Value.MbFoldBack_m119D.same (fun e => Value.childAt_shrHide_m356B e)
      (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ he => by cases he)
  /- the write is below the activated node: invisible, on a folded spine -/
  have hrc₀ : Read root (Q ++ [.loan]) c := hrK.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hnvQ : ¬ root.VisibleAlong (Q ++ [.loan]) := fun hvis => by
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis hrK)
    rw [Value.actStored_visibleChildAt hs] at hd
    cases hd
  have hnvAll : ¬ root.VisibleAlong (Q ++ .loan :: S) := by
    have h' := Value.not_visibleAlong_ext_m77B hrc₀ hnvQ S
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h'
  have hcS : c.FoldedSpineAlong S := Value.LoanSpineAlong.foldedSpine S hS
  have huS : u.FoldedSpineAlong (.loan :: S) := by
    cases u with
    | activatedResLoan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hcS
    | activatedResBorrow =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hcS
    | _ => simp [Value.actStored] at hs
  have hsp : root.FoldedSpineAlong (Q ++ .loan :: S) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, huS⟩
  /- F‴ₕ of the target -/
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ₀ (Ω.update i out) := by
    have hI := Env.SimInvariant.toEC_m90I hinv
    have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.fksViewHidUnprot
    have hp2 : Env.HiddenPinned2 Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.hiddenPinned2
    have hp2V : Env.CurHiddenPinned2V Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
    exact hsrc.rewriteNV_m375B hp2 hp2V (Value.WellFormed.cons_hidden hD (hwf.bindingsWf _ hmem))
      hcur hget (fun a => by rw [hhid]) (fun p => by rw [hancEq]) hsp
      (fun R' _ _ _ _ _ _ _ => Value.not_visibleAlong_ext_m77B hrAll hnvAll R') hrAll hwAll
      (hmb.toK_m126D _)
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva)
      (hpin2V := (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
        Env.CurHiddenPinned2V Γ₀ Ω).sameChild_m216A hget hrAll hwAll
        (fun e => Value.childAt_shrHide_m356B e)
        (fun _ h => by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h)
        (fun _ _ _ _ _ _ he => by cases he) hhid (fun p => by rw [hancEq]))
  have hewQ : EnvWrite Ω ⟨i, Q⟩ (u.actSet c') (Ω.update i out) := .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hewQ (fun e S hv => by
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
      rw [hctK'.visibleChildAt_none] at hd
      cases hd)
    (fun ℓ α₀ τ_p_0 τ_p v_c => Value.actSet_ne_mutBorrow_m152A hs ℓ α₀ none τ_p_0 τ_p v_c)
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun _ => hnvAll) hsp.var_bot_not_mem.1
      hmb.2
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancEq], hfr⟩
  have hrl := EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ .loan :: S⟩) (.base hl hrAll)
    (.base hl hwAll rfl)
  simp only [Value.rlTrueCount] at hrl
  exact ⟨⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancEq], hfr,
    fun _ _ _ hL _ _ _ =>
      (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancEq])).toX hL,
    .single_move h0 (.cur hout),
    .inl fun hff => hFF hff (Env.hctx_congr (fun a => by rw [h0.2.2.2.2.1]) h0.2.2.2.2.2.1)⟩, by omega⟩

/-- The reflexive step of the pass. -/
theorem Env.FoldPassStep.refl_m435A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) : Env.FoldPassStep D Δ Γ₀ A Ω Ω :=
  ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl, .refl _,
    fun _ _ _ _ _ _ _ => Env.FoldPassCarryX.refl Ω, .refl, .inl id⟩

/-- **A sequence of ActHIDE data is a run of pass steps** (round m435A; current frame; the pass
    twin of `Env.hideSeq_walk_m356B`, by induction on the sequence): from a state at which the
    activated node `u` (content `c`) is read at the folded spine `Q` of the current-frame binding
    `i`, the hidings (`fold_pass_actHide_m435A`) reach a state whose binding reads `u` with the
    hidden content, with the same index at `Q`, the same contexts, hidden lifetimes and frame, and
    as many live reservations. -/
theorem fold_pass_hideSeq_m435A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {i : Nat} (hcur : i < Ω.curFrame.bindings.length)
    {x : String} {root u c c₁ : Value} {Q : PathElems} {τ_s : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hc : u.childAt .loan = some c) (hs : u.actStored = some τ_s)
    (hseq : Value.HideSeq_m356B (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q)
      (fun a => Ω.curFrame.bindings.length ≤ i → a ∈ Γ₀.frozen ∨ a ∈ Ω.hidden) c c₁) :
    ∃ (Ω₁ : Env) (root₁ : Value), Env.FoldPassStep D Δ Γ₀ A Ω Ω₁ ∧
      Ω₁.bindings[i]? = some (.named x, root₁) ∧ root₁.FoldedSpineAlong Q ∧
      Read root₁ Q (u.actSet c₁) ∧
      Value.alphaAt (Env.hctx Γ₀ Ω₁) ∅ root₁ Q = Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q ∧
      Env.hctx Γ₀ Ω₁ = Env.hctx Γ₀ Ω ∧ Ω₁.hidden = Ω.hidden ∧
      Ω₁.curFrame.bindings.length = Ω.curFrame.bindings.length ∧
      Ω₁.rlTrueCount = Ω.rlTrueCount := by
  induction hseq with
  | refl =>
      exact ⟨Ω, root, Env.FoldPassStep.refl_m435A hinv hdvp, hget, hQ,
        (Value.actSet_self_m356B hs hc).symm ▸ hrK, rfl, rfl, rfl, rfl, rfl⟩
  | @step c₁ c₂ S ℓ γ w _ hS _ hrS hwS hcov hout ih =>
      obtain ⟨Ω₁, root₁, hstep₁, hget₁, hQ₁, hrK₁, hα₁, hK₁, hhid₁, hlen₁, hrl₁⟩ := ih
      have hinv₁ := hstep₁.2.1
      have hdvp₁ := hstep₁.2.2.2.1
      have hwf₁ : Env.WellFormedAndLive D Δ Γ₀ Ω₁ := by
        simpa only [Env.consAnonList_nil] using hinv₁.core.wellFormedAndLive
      obtain ⟨hc₁, hs₁⟩ := Value.actSet_facts_m356B hs c₁
      have hcov₁ : ∃ γ' ∈ Value.alphaAt (Env.hctx Γ₀ Ω₁)
          (Value.alphaAt (Env.hctx Γ₀ Ω₁) ∅ root₁ Q) c₁ S,
          BC.LftLe (Env.hctx Γ₀ Ω₁) γ γ' ∧ ¬ BC.LftDead (Env.hctx Γ₀ Ω₁) γ' := by
        rw [hα₁, hK₁]
        exact hcov
      have hout₁ : ∀ (S₁ S₂ : PathElems) (y : Value), S = S₁ ++ S₂ → Read c₁ S₁ y →
          ∀ a ∈ y.hardInitLfts, Ω₁.curFrame.bindings.length ≤ i →
            a ∈ Γ₀.frozen ∨ a ∈ Ω₁.hidden := by
        intro S₁ S₂ y hS' hy a ha hfr
        rw [hhid₁]
        exact hout S₁ S₂ y hS' hy a ha (hlen₁ ▸ hfr)
      obtain ⟨out₂, hwK₂, hstep⟩ := Env.actHide_of_datum_m356B hwf₁ hget₁ hQ₁ hrK₁ hc₁ hs₁ hS hrS
        hwS hcov₁ hout₁
      rw [Value.actSet_actSet_m356B hs] at hwK₂
      have hcur₁ : i < Ω₁.curFrame.bindings.length := by
        rw [hlen₁]
        exact hcur
      obtain ⟨hstep₂, hrl₂⟩ := fold_pass_actHide_m435A hinv₁ hdvp₁ hstep hcur₁
      have hhid₂ := hstep₂.2.2.2.2.1
      have hanc₂ := hstep₂.2.2.2.2.2.1
      have hK₂ : Env.hctx Γ₀ (Ω₁.update i out₂) = Env.hctx Γ₀ Ω₁ :=
        Env.hctx_congr (fun z => by rw [hhid₂]) hanc₂
      have hget₂ : (Ω₁.update i out₂).bindings[i]? = some (.named x, out₂) := by
        rw [Env.bindings_update Ω₁ i out₂ hget₁]
        exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget₁).1
      refine ⟨Ω₁.update i out₂, out₂, hstep₁.trans hstep₂, hget₂,
        Value.FoldedSpineAlong.write_tuD hQ₁ hwK₂ (fun e Y he => by
          have := congrArg List.length he
          simp at this),
        hwK₂.readback, ?_, hK₂.trans hK₁, hhid₂.trans hhid₁,
        (Env.curFrame_bindings_length_update Ω₁ i out₂).trans hlen₁, hrl₂.trans hrl₁⟩
      rw [hK₂, Value.alphaAt_write_self hwK₂, hα₁]

/-- **ActDEMOTE-H is a run of pass steps** (round m435A; current frame; the pass twin of
    `Env.exitLiveWalk_actDemoteH_m356B`, crate A1C-F of `reports/bc3-wI-m410.md`): the ActHIDE
    steps of the sequence (`fold_pass_hideSeq_m435A`), then the ActDEMOTE of the hidden state
    (`Env.actDemote_of_cand_m339A`, `fold_pass_actDemote_m435A`; the candidate's data move along
    the hidings: same contexts, same index at `Q`). The live reservations drop by one. The empty
    sequence is ActDEMOTE's class A0 (crate KRC-F). -/
theorem fold_pass_actDemoteH_m435A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {i : Nat} (hcur : i < Ω.curFrame.bindings.length)
    {x : String} {root u c : Value} {Q : PathElems}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hc : u.childAt .loan = some c)
    (hcand : Env.ActDemoteHCand_m356B D Δ Γ₀ Ω i root Q u c) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount < Ω.rlTrueCount := by
  obtain ⟨c₁, hseq, P, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, c', τ_s, hs, hP, hrc, hwP, hfl,
    hsub, hre, -⟩ := hcand
  obtain ⟨Ω₁, root₁, hstep₁, hget₁, hQ₁, hrK₁, hα₁, hK₁, -, hlen₁, hrl₁⟩ :=
    fold_pass_hideSeq_m435A hinv hdvp hcur hget hQ hrK hc hs hseq
  have hinv₁ := hstep₁.2.1
  have hwf₁ : Env.WellFormedAndLive D Δ Γ₀ Ω₁ := by
    simpa only [Env.consAnonList_nil] using hinv₁.core.wellFormedAndLive
  obtain ⟨hc₁, hs₁⟩ := Value.actSet_facts_m356B hs c₁
  have hcur₁ : i < Ω₁.curFrame.bindings.length := by
    rw [hlen₁]
    exact hcur
  have hfl₁ : Forgettable D Δ (Env.hctx Γ₀ Ω₁) ∅ true v_c := by
    rw [hK₁]
    exact hfl
  have hsub₁ : BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω₁) ∅ v_c.toBC τ_p := by
    rw [hK₁]
    exact hsub
  have hre₁ : BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω₁) (Value.alphaAt (Env.hctx Γ₀ Ω₁) ∅ root₁ Q)
      c'.toBC τ_s := by
    rw [hα₁, hK₁]
    exact hre
  obtain ⟨out, -, hstep⟩ := Env.actDemote_of_cand_m339A hwf₁ hget₁ hQ₁ hrK₁ hc₁ hs₁ hP hrc hwP
    hfl₁ hsub₁ hre₁ (fun hfr => absurd hfr (Nat.not_le_of_lt hcur₁))
  obtain ⟨hstep₂, hlt⟩ := fold_pass_actDemote_m435A hstep₁.2.1 hstep₁.2.2.2.1 hstep hcur₁
  exact ⟨_, hstep₁.trans hstep₂, by omega⟩

/-- **SYNC-A is a step of the pass** (round m435A; current frame, as `fold_pass_actHide_m435A`): the
    retarget data `Env.RetargetFacts.actLowerAStep_m424A`; the rewritten activated reserved loan
    (new future, same children) lies in activated content. It keeps `rlTrueCount` and
    `openMbCount`. -/
theorem fold_pass_syncA_m435A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' : Env} {i : Nat} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.ActLowerAStep_m424A D Δ Γ₀ i Ω Ω') :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount = Ω.openMbCount := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  /- round m503A: the activated-content step keeps R10.3 (m487A, no hypothesis) -/
  have hFF := fun hff hW => h.ff_m487A hff hW
  obtain ⟨hreorg, hf, hto, hancEq⟩ := Env.RetargetFacts.actLowerAStep_m424A hinv.toCore h
  obtain ⟨x, root, out, Q, u, c, c', τ_s, S, a, τ_p, τ_c, β, τ_f, τ'_f, d, hget, hQ, hrK, hwK, hs,
    hc, -, hS, hrc, hwP, -, -, -, -, -, -, hcur, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hhid : (Ω.update i out).hidden = Ω.hidden := hf.hidden
  obtain ⟨-, hctK'⟩ := Value.actStored_contentContainer hs c'
  /- the rider at the re-chosen node: same children, no mutable borrow -/
  have hmb : Value.MbFoldBack_m119D (.activatedResLoan a τ_p τ_c β τ_f d)
      (.activatedResLoan a τ_p τ_c β τ'_f d) :=
    Value.MbFoldBack_m119D.same (fun e => Value.childAt_arlFuture_m424A a τ_p τ_c β τ_f τ'_f d e)
      (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ he => by cases he)
  have hrc₀ : Read root (Q ++ [.loan]) c := hrK.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hnvQ : ¬ root.VisibleAlong (Q ++ [.loan]) := fun hvis => by
    obtain ⟨e, he, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis hrK)
    rw [Value.actStored_visibleChildAt hs] at he
    cases he
  have hnvAll : ¬ root.VisibleAlong (Q ++ .loan :: S) := by
    have h' := Value.not_visibleAlong_ext_m77B hrc₀ hnvQ S
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h'
  have hcS : c.FoldedSpineAlong S := Value.LoanSpineAlong.foldedSpine S hS
  have huS : u.FoldedSpineAlong (.loan :: S) := by
    cases u with
    | activatedResLoan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hcS
    | activatedResBorrow =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hcS
    | _ => simp [Value.actStored] at hs
  have hsp : root.FoldedSpineAlong (Q ++ .loan :: S) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, huS⟩
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ₀ (Ω.update i out) := by
    have hI := Env.SimInvariant.toEC_m90I hinv
    have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.fksViewHidUnprot
    have hp2 : Env.HiddenPinned2 Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.hiddenPinned2
    have hp2V : Env.CurHiddenPinned2V Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
    exact hsrc.rewriteNV_m375B hp2 hp2V (Value.WellFormed.cons_hidden hD (hwf.bindingsWf _ hmem))
      hcur hget (fun a => by rw [hhid]) (fun p => by rw [hancEq]) hsp
      (fun R' _ _ _ _ _ _ _ => Value.not_visibleAlong_ext_m77B hrAll hnvAll R') hrAll hwAll
      (hmb.toK_m126D _)
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva)
      (hpin2V := (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
        Env.CurHiddenPinned2V Γ₀ Ω).sameChild_m216A hget hrAll hwAll
        (fun e => Value.childAt_arlFuture_m424A a τ_p τ_c β τ_f τ'_f d e)
        (fun _ h => by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h)
        (fun _ _ _ _ _ _ he => by cases he) hhid (fun p => by rw [hancEq]))
  have hewQ : EnvWrite Ω ⟨i, Q⟩ (u.actSet c') (Ω.update i out) := .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hewQ (fun e S hv => by
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
      rw [hctK'.visibleChildAt_none] at hd
      cases hd)
    (fun ℓ α₀ τ_p_0 τ_p v_c => Value.actSet_ne_mutBorrow_m152A hs ℓ α₀ none τ_p_0 τ_p v_c)
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun _ => hnvAll) hsp.var_bot_not_mem.1
      hmb.2
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancEq], hfr⟩
  have hrl := EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ .loan :: S⟩) (.base hl hrAll)
    (.base hl hwAll rfl)
  simp only [Value.rlTrueCount] at hrl
  have hmbW := hwAll.openMbCount_add hrAll hsp.var_bot_not_mem.2 hsp.noVml
  have hmbE := Env.openMbCount_update_add_m282B hget out
  simp only [Value.openMbCount] at hmbW
  exact ⟨⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancEq], hfr,
    fun _ _ _ hL _ _ _ =>
      (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancEq])).toX hL,
    .single_move h0 (.cur hout),
    .inl fun hff => hFF hff (Env.hctx_congr (fun a => by rw [h0.2.2.2.2.1]) h0.2.2.2.2.2.1)⟩, by omega, by omega⟩

/-- PIN, WRAP and NORM keep the reserved loans with a current (`Env.RlKept.rl_eq`, which sits
    downstream in `FoldPassRun.lean`). -/
theorem Env.RlKept.rl_eq_m435A {Ω Ω' : Env} (h : Env.RlKept Ω Ω') :
    Ω'.rlTrueCount = Ω.rlTrueCount := by
  obtain ⟨π, u, u', hr, hw, hs⟩ := h
  have he := EnvWrite.rlTrueCount_add hr hw
  rcases hs with ⟨τ, rfl⟩ | ⟨ℓ, α₀, α, α', τ0, τp, w, rfl, rfl⟩ | ⟨ℓ, α₀, τ0, τp, w, rfl, rfl⟩
  · simp only [Value.rlTrueCount] at he
    omega
  · simp only [Value.rlTrueCount] at he
    omega
  · simp only [Value.rlTrueCount] at he
    omega

/-- Proof-only (round m435A): **an activated candidate of the pass on the subject's path** — the
    data of `fold_pass_residual`'s branches `hact` (the activated WRAP, `Env.ActHasCandAt_m150D`)
    and `hactDR` (the activated W-DR, `Env.ActHasWDRCandAt_m157A`) at an activated node `u` read at
    `Q` on the path, in the binding `π_b.pos` (value `root`). -/
def Env.PassActCand_m435A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) : Prop :=
  ∃ (Q : PathElems) (u c : Value) (P' : PathElems),
    π_b.projs = Q ++ .loan :: P' ∧ Read root Q u ∧ u.childAt .loan = some c ∧
    (Env.ActHasCandAt_m150D D Δ Γ Ω π_b.pos root Q u c P' ∨
      Env.ActHasWDRCandAt_m157A D Δ Γ Ω root Q u c P')

/-- **An activated candidate on the subject's path is a step of the pass** (round m435A; the
    branches `hact` / `hactDR` of `fold_pass_residual`, factored): the activated WRAP
    (`fold_pass_actWrap_m152A`) or W-DR (`fold_pass_actWrapDR_m185B`) of the candidate node, which
    holds the subject, so one open mutable borrow fewer; any frame. -/
theorem fold_pass_actCand_m435A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hcand : Env.PassActCand_m435A D Δ Γ₀ Ω root π_b) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount < Ω.openMbCount := by
  obtain ⟨Q, u, c, P', hPQ, hrK, hc, hwr | hdr⟩ := hcand
  · obtain ⟨P, S, τ_s, n, τ_b, c', hPS, hs, hcand, hside⟩ := hwr
    have hproj : π_b.projs = (Q ++ .loan :: P) ++ S := by
      rw [hPQ, hPS]
      simp
    have hpa' : root.PinAlong ((Q ++ .loan :: P) ++ S) := hproj ▸ hpa
    have hrr' : Read root ((Q ++ .loan :: P) ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
      hproj ▸ hrr
    have hQ : root.FoldedSpineAlong Q :=
      Value.PinAlong.foldedSpine Q (Value.PinAlong.prefix_of_append Q (by
        simpa only [List.append_assoc, List.cons_append] using hpa'))
    have hrn : Read root (Q ++ .loan :: P) n :=
      hrK.append (Read.cons_iff.mpr ⟨c, hc, hcand.2.1⟩)
    have hbS : PathElem.bot ∉ S := fun hb =>
      hpa'.bot_not_mem (List.mem_append_right _ hb)
    obtain ⟨Ω', hstep, hlt, hrk⟩ := fold_pass_actWrap_m152A hinv hdvp hget hQ hrK hs hc hcand
      hside ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w, Read.down_m18 hrn hrr', hbS,
        (Value.PinAlong.noVml hpa').drop hrn⟩
    exact ⟨Ω', hstep, hrk.rl_eq_m435A, hlt⟩
  · obtain ⟨P, S, τ_s, n, d, c', hPS, hs, hcand⟩ := hdr
    have hproj : π_b.projs = (Q ++ .loan :: P) ++ S := by
      rw [hPQ, hPS]
      simp
    have hpa' : root.PinAlong ((Q ++ .loan :: P) ++ S) := hproj ▸ hpa
    have hrr' : Read root ((Q ++ .loan :: P) ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
      hproj ▸ hrr
    have hQ : root.FoldedSpineAlong Q :=
      Value.PinAlong.foldedSpine Q (Value.PinAlong.prefix_of_append Q (by
        simpa only [List.append_assoc, List.cons_append] using hpa'))
    have hrn : Read root (Q ++ .loan :: P) n :=
      hrK.append (Read.cons_iff.mpr ⟨c, hc, hcand.2.1⟩)
    have hbS : PathElem.bot ∉ S := fun hb =>
      hpa'.bot_not_mem (List.mem_append_right _ hb)
    obtain ⟨Ω', hstep, hlt, hrl⟩ := fold_pass_actWrapDR_m185B hinv hdvp hget hQ hrK hs hc hcand
      ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w, Read.down_m18 hrn hrr', hbS,
        (Value.PinAlong.noVml hpa').drop hrn⟩
    exact ⟨Ω', hstep, hrl, hlt⟩

/-- Proof-only (round m435A): **WRAP-V at an activated site in the CURRENT frame, as a pass
    move** — `Env.ExitWrapVStepAct`'s data in a current-frame binding without its crossing and
    outer clauses (the End exit reads them for its kill carry and covers; the pass's current-frame
    carry keeps the outer frames, and F‴ₕ of the crossed borrows is m119D's strict-ancestor
    transport): the node `n` at the loan spine `P` of the content `c` of the activated node `u` read
    at the folded spine `Q` is wrapped as `VML(ρ, ρ, n, τ_N, [])` (Subtype-VirtualMutableLoan-Right
    at `n`'s index), `u`'s stored type re-checks the new content, and `n` holds a counted mutable
    borrow. -/
def Env.PassWrapVAct_m435A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (u c c' : Value) (τ_s : BC.Ty)
    (P : PathElems) (n : Value) (ρ : Lifetime) (τ_N : BC.Ty),
    i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q u ∧ Write root Q (u.actSet c') out ∧
    u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c.LoanSpineAlong false P ∧ Read c P n ∧ Write c P (.virtualMutLoan ρ ρ n τ_N []) c' ∧
    n.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) ∧
    BC.LftLive (Env.hctx Γ Ω) ρ ∧
    BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ))
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) n.toBC τ_N ∧
    Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) true n ∧
    BC.Ty.WellFormed D Δ.toBC τ_N ∧ τ_N.ValidLifetimes (Env.hctx Γ Ω) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s ∧
    n.HoldsOpenMb ∧ Ω' = Ω.update i out

/-- **The pass's activated WRAP-V is a `Reorg-Subtype`** (the proof of `Env.ExitWrapVStepAct.reorg`,
    which reads none of the exit's crossing clauses). -/
theorem Env.PassWrapVAct_m435A.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) (h : Env.PassWrapVAct_m435A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, -, hget, hQ, hrK, hwK, hs, hc, hwfK,
    hP, hrc, hwP, hnwf, hρ, hkill, hforg, hτN, hτNal, hre, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK) (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hHLf : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hwff : c.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' c c' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun Λ'' _ =>
        .virtualMutLoanRight rfl rfl hρ (.refl rfl) hforg hkill trivial
  have hbwf : (Value.virtualMutLoan ρ ρ n τ_N []).WellFormed D Δ Γh (Value.alphaAt Γh ΑK c P) := by
    unfold Value.WellFormed
    exact ⟨hnwf, .reflOld rfl, hkill, trivial, hforg.change_alpha_inside, hτN,
      fun _ h => by cases h⟩
  have hwff' : c'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hbwf
  have hwfK' : (u.actSet c').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwff' hre
  have hto : (u.actSet c').toBC = u.toBC := Value.actStored_toBC hs c'
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      Subtype.actSet hs hc hwfK (hsubf Λ' hΛ') hre) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll (by
    simp only [Value.AllValidLifetimes]
    exact ⟨hρ, hρ, halRoot.read hrAll, hτNal, fun _ h => by cases h⟩)
  have hrnE : EnvRead Ω ⟨i, Q ++ .loan :: P⟩ n := .base hl hrAll
  have hmbn : n.MutBorrowLinked D Δ Γh Ω := hwf.mutBorrowLinked_hctx_of_envRead hrnE
  have hsbn : n.SharedBorrowLinked D Δ Γh Ω := hwf.sharedBorrowLinked_hctx_of_envRead hrnE
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwAll.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead) fun hr => by
      obtain ⟨R, hR⟩ := Read.of_virtualMutLoan_wvs hr (fun _ _ _ _ _ he => by cases he)
      exact hmbn hR
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwAll.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead) fun hr => by
      obtain ⟨R, hR⟩ := Read.of_virtualMutLoan_wvs hr (fun _ _ _ _ _ he => by cases he)
      exact hsbn hR
  have hbot : PathElem.bot ∉ Q ++ .loan :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.bot_not_mem', (Value.LoanSpineAlong.foldedSpine P hP).bot_not_mem'⟩
  have hAD : ∀ Γa : BC.LftCtx, n.AnchorsDead Γa := fun _ =>
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwAll.anchors_of_anchors hrAll
      ⟨fun hd => hd, fun hc' => ⟨hAD _, hc'⟩⟩))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs', Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- **The pass's activated WRAP-V is a step of the pass** (round m435A; current frame): as
    `fold_pass_actDemote_m435A`, with the retarget data `Env.RetargetFacts.updateCur`, F‴ₕ by
    `Env.FksViewHidUnprot_m112D.rewriteNV_m375B` at `n` with the wrap's rider (the VML has the single
    child `n`), the variable payloads below the VML those of `n`. It lowers `openMbCount` (`n`'s
    counted borrow stops counting at the VML) and keeps `rlTrueCount`. -/
theorem fold_pass_wrapVAct_m435A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' : Env} {i : Nat} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.PassWrapVAct_m435A D Δ Γ₀ i Ω Ω') :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount < Ω.openMbCount := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨hreorg, -, -, -, hto, hb, hhid, hancEq⟩ :=
    h.reorg hwf hhw hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hcur, hget, hQ, hrK, hwK, hs, hc, -,
    hP, hrc, hwP, -, -, -, -, -, -, -, ⟨R, ℓ, α₀, α, τ_p_0, τ_p, w, hrM, hbR, hvR⟩, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK (Value.actStored_toBC hs c')
  have hres : root.ResKept out :=
    Write.resKept_of_kept hwAll hrAll fun r hr' => by simpa [Value.resFalseLoans] using hr'
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid hto' hres
  /- the rider: the VML has the single child `n` -/
  have hmb : Value.MbFoldBack_m119D n (.virtualMutLoan ρ ρ n τ_N []) :=
    Value.MbFoldBack_m119D.wrap (e₀ := .loan) (fun e d => by
        cases e with
        | loan => simp [Value.childAt, eq_comm]
        | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt])
      (fun _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he)
  have hrc₀ : Read root (Q ++ [.loan]) c := hrK.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hnvQ : ¬ root.VisibleAlong (Q ++ [.loan]) := fun hvis => by
    obtain ⟨e, he, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis hrK)
    rw [Value.actStored_visibleChildAt hs] at he
    cases he
  have hnvAll : ¬ root.VisibleAlong (Q ++ .loan :: P) := by
    have h' := Value.not_visibleAlong_ext_m77B hrc₀ hnvQ P
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h'
  have hcP : c.FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine P hP
  have huP : u.FoldedSpineAlong (.loan :: P) := by
    cases u with
    | activatedResLoan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hcP
    | activatedResBorrow =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hcP
    | _ => simp [Value.actStored] at hs
  have hsp : root.FoldedSpineAlong (Q ++ .loan :: P) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, huP⟩
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ₀ (Ω.update i out) := by
    have hI := Env.SimInvariant.toEC_m90I hinv
    have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.fksViewHidUnprot
    have hp2 : Env.HiddenPinned2 Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.hiddenPinned2
    have hp2V : Env.CurHiddenPinned2V Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
    exact hsrc.rewriteNV_m375B hp2 hp2V (Value.WellFormed.cons_hidden hD (hwf.bindingsWf _ hmem))
      hcur hget (fun a => by rw [hhid]) (fun p => by rw [hancEq]) hsp
      (fun R' _ _ _ _ _ _ _ => Value.not_visibleAlong_ext_m77B hrAll hnvAll R') hrAll hwAll
      (hmb.toK_m126D _)
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva)
      (hpin2V := (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
        Env.CurHiddenPinned2V Γ₀ Ω).writeBlocker (EnvWrite.base (π := ⟨i, Q ++ .loan :: P⟩) hl hwAll rfl)
        (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)
        (fun a => by rw [hhid]) (fun p => by rw [hancEq]))
  have hewQ : EnvWrite Ω ⟨i, Q⟩ (u.actSet c') (Ω.update i out) := .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hewQ (fun e S hv => by
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
      rw [hctK'.visibleChildAt_none] at hd
      cases hd)
    (fun ℓ α₀ τ_p_0 τ_p v_c => Value.actSet_ne_mutBorrow_m152A hs ℓ α₀ none τ_p_0 τ_p v_c)
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun _ => hnvAll) hsp.var_bot_not_mem.1
      fun _ _ _ hx => Read.of_virtualMutLoan_wvs hx (fun _ _ _ _ _ he => by cases he)
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancEq], hfr⟩
  have hrl := EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ .loan :: P⟩) (.base hl hrAll)
    (.base hl hwAll rfl)
  simp only [Value.rlTrueCount] at hrl
  have hvQ : root.NoVmlAlong (Q ++ .loan :: P) :=
    (Value.FoldedSpineAlong.noVml hQ).append hrK
      (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by subst he; simp [Value.actStored] at hs) hc
        (Value.FoldedSpineAlong.noVml hcP))
  have h1 := hwAll.openMbCount_add hrAll hsp.var_bot_not_mem.2 hvQ
  have h2 := hrM.openMbCount_le hbR hvR
  simp only [Value.openMbCount] at h1 h2
  exact ⟨⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancEq], hfr,
    fun _ _ _ hL _ _ _ =>
      (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancEq])).toX hL,
    .single_move h0 (.cur hout),
    .inl fun hff => hff.actContentWrite_m487A hget hrK hwK hs hc
      (fun hcf => hcf.write_spine hP hwP (by simpa only [Value.FFAR] using hcf.read hrc))
      (Env.hctx_congr (fun a => by rw [h0.2.2.2.2.1]) h0.2.2.2.2.2.1)⟩, by omega, Env.openMbCount_update_lt hget (by omega)⟩

/-- **The WRAP-V candidate at any node below any activated node of the subject's path is a step
    of the pass** (round m435A; current frame; the pass twin of
    `Env.exitLiveWalk_wrapVAnyAt_m433A`, gap V / K6-UP's WRAP-V-RES): the candidate
    `Env.ActWrapVAnyCand_m433A` (state-level) gives `Env.PassWrapVAct_m435A` (the node's
    well-formedness by the spine reads, `n` holds the subject's borrow). -/
theorem fold_pass_wrapVAnyCand_m435A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hcand : Env.ActWrapVAnyCand_m433A D Δ Γ₀ Ω root π_b.projs) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount < Ω.openMbCount := by
  obtain ⟨Q₀, Pn, S, u₀, c₀, n, c₀', τ_s, ρ, τ_N, hπ, hrK, hs, hc, hlsp, hrn, hwP, -, hρ, hkill,
    hforg, hτN, hτNal, hre⟩ := hcand
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hpa' : root.PinAlong ((Q₀ ++ .loan :: Pn) ++ S) := hπ ▸ hpa
  have hpQ : root.PinAlong Q₀ :=
    Value.PinAlong.prefix (B := .loan :: Pn) (Value.PinAlong.prefix hpa')
  have hQs : root.FoldedSpineAlong Q₀ := Value.PinAlong.foldedSpine Q₀ hpQ
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  have hwfc := Value.actStored_wellFormed hs hc hwfK
  have hnwf := Value.WellFormed.read_at_spine hrn hwfc (Value.LoanSpineAlong.foldedSpine Pn hlsp)
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u₀.actSet c₀')
  have hrnR : Read root (Q₀ ++ .loan :: Pn) n := hrK.append (Read.cons_iff.mpr ⟨c₀, hc, hrn⟩)
  have hrM : Read n S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    have hr := hrr
    rw [hπ] at hr
    obtain ⟨m, hm, hmS⟩ := Read.split hr
    cases Read.det hm hrnR
    exact hmS
  have hpf : n.FoldedSpineAlong S := Value.PinAlong.foldedSpine S (hpa'.append_left hrnR)
  obtain ⟨hstep, hrl, hlt⟩ := fold_pass_wrapVAct_m435A (A := A) hinv hdvp
    ⟨x, root, out, Q₀, u₀, c₀, c₀', τ_s, Pn, n, ρ, τ_N, hcur, hget, hQs, hrK, hwK, hs, hc, hwfK,
      hlsp, hrn, hwP, hnwf, hρ, hkill, hforg, hτN, hτNal, hre,
      ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w, hrM, hpf.bot_not_mem, Value.FoldedSpineAlong.noVml hpf⟩, rfl⟩
  exact ⟨_, hstep, hrl, hlt⟩

/-- Proof-only (round m435A; the pass twin of the End exit's `Env.ActSyncACand_m424A` /
    `Env.ActSyncChain_m424A`): **a run of SYNC-A steps of the subject's binding after which an
    activated outcome of the pass applies** — `done`: at the current state the subject's borrow is
    read on its pin path and an activated WRAP / W-DR candidate is on the path
    (`Env.PassActCand_m435A`), or a WRAP-V candidate below an activated node of the path
    (`Env.ActWrapVAnyCand_m433A`), or an ActDEMOTE-H candidate at an activated node of a
    current-frame binding (`Env.ActDemoteHCand_m356B`); `step`: one SYNC-A
    (`Env.ActLowerAStep_m424A`, current frame, existential future) then such a run. Crate K6F-F of
    `reports/bc3-wI-m410.md` is one SYNC-A then the activated WRAP. -/
inductive Env.PassSyncARun_m435A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (π_b : Path) :
    Env → Prop
  | done {Ω : Env} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} :
      Ω.bindings[π_b.pos]? = some (.named x, root) →
      Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → root.PinAlong π_b.projs →
      (Env.PassActCand_m435A D Δ Γ Ω root π_b ∨
        Env.ActWrapVAnyCand_m433A D Δ Γ Ω root π_b.projs ∨
        ∃ (i : Nat) (x' : String) (r : Value) (Q : PathElems) (u c : Value),
          i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x', r) ∧
          r.FoldedSpineAlong Q ∧ Read r Q u ∧ u.childAt .loan = some c ∧
          Env.ActDemoteHCand_m356B D Δ Γ Ω i r Q u c) →
      Env.PassSyncARun_m435A D Δ Γ π_b Ω
  | step {Ω Ω₁ : Env} : Env.ActLowerAStep_m424A D Δ Γ π_b.pos Ω Ω₁ →
      Env.PassSyncARun_m435A D Δ Γ π_b Ω₁ → Env.PassSyncARun_m435A D Δ Γ π_b Ω

/-- **A SYNC-A run is a run of pass steps with progress** (round m435A, by induction on the run):
    each SYNC-A keeps both counts (`fold_pass_syncA_m435A`); the final outcome lowers
    `openMbCount` (`fold_pass_actCand_m435A`, `fold_pass_wrapVAnyCand_m435A`) or `rlTrueCount`
    (`fold_pass_actDemoteH_m435A`). -/
theorem fold_pass_syncARun_m435A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {π_b : Path} {Ω : Env} (hrun : Env.PassSyncARun_m435A D Δ Γ₀ π_b Ω)
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hcur : π_b.pos < Ω.curFrame.bindings.length) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ (Ω'.rlTrueCount < Ω.rlTrueCount ∨
      (Ω'.rlTrueCount = Ω.rlTrueCount ∧ Ω'.openMbCount < Ω.openMbCount)) := by
  induction hrun with
  | done hget hrr hpa hout =>
      rcases hout with hac | hwv | ⟨i, x', r, Q, u, c, hi, hgi, hQ, hrK, hc, hcand⟩
      · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_actCand_m435A hinv hdvp hget hrr hpa hac
        exact ⟨Ω', hstep, .inr ⟨hrl, hlt⟩⟩
      · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_wrapVAnyCand_m435A hinv hdvp hcur hget hrr hpa
          hwv
        exact ⟨Ω', hstep, .inr ⟨hrl, hlt⟩⟩
      · obtain ⟨Ω', hstep, hlt⟩ := fold_pass_actDemoteH_m435A hinv hdvp hi hgi hQ hrK hc hcand
        exact ⟨Ω', hstep, .inl hlt⟩
  | @step Ω Ω₁ hsy _ ih =>
      obtain ⟨hstep₁, hrl₁, hmb₁⟩ := fold_pass_syncA_m435A hinv hdvp hsy
      have hcur₁ : π_b.pos < Ω₁.curFrame.bindings.length := by
        obtain ⟨-, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          -, -, -, -, -, -, -, -, rfl⟩ := hsy
        rw [Env.curFrame_bindings_length_update]
        exact hcur
      obtain ⟨Ω', hstep₂, hprog⟩ := ih hstep₁.2.1 hstep₁.2.2.2.1 hcur₁
      refine ⟨Ω', hstep₁.trans hstep₂, ?_⟩
      rcases hprog with hlt | ⟨hrl, hlt⟩
      · exact .inl (by omega)
      · exact .inr ⟨by omega, by omega⟩

end BorrowCheck.LLBCA

end
