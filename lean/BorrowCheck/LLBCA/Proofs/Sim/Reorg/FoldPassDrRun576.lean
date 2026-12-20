module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActChain481
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLeafStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DrRun571

/-!
# DR-RUN-P: the Dead-Right re-choice run in the fold pass (round m578A, Agent A of m576I)

`reports/bc3-wA-m578.md`; plan `reports/bc3-wI-m576.md` (round R1, Agent A); design DR-RUN of
`reports/bc3-wI-m567.md`; the exit twin is DR-RUN-X (`reports/bc3-wA-m571.md`: `Env.drStep_m571A`,
`Env.drTerm_m571A`, `Env.drChain_outcome_m571A`, `Env.exitLiveWalk_drRun_m571A` in `ExitLive.lean`).

The class: below the pass subject's container (a GOOD activated node, the pass's activated chain
walk's reach point — or a fold field whose field type is NormBad-free), a chain of STALE activated
reserved nodes `X₁, …, Xₙ` (each at an `SLPathFP` path of the content above), the subject `M` in
`Xₙ`'s content. Each `Xᵢ` is re-chosen ONLY at `M`'s image (`Value.comp_m571A`: an ARB's current, an
ARL's future), replacing its stale image `uᵢ` by the container's image `t_M = &r mut (PM | CM)`, whose
region `r` is DEAD; the re-choice is a supertype at EVERY index (Dead-Right, `BC.Ty.ReplX_m571A.subAny`).
Then `M` is `⊥`-wrapped at `Xₙ` (the activated (R) candidate `Env.ActHasCandRAt_m230I`, already a pass
terminal: `fold_pass_actCandR_m481A`).

The pass steps are NEW, count-keeping and CF-free (the exit's kinds 15 / 9 carry (CF), which the pass
has no source for):
* `Env.PassActLeaf_m576A` — a leaf rewrite at a loan spine of a current-frame ACTIVATED node's content
  (generic leaf data, the activated twin of `Env.LeafStepAtDepthF`), `.reorg`, and the pass step
  `fold_pass_actLeaf_m576A` (`rlTrueCount`, `openMbCount` kept);
* in a FOLD FIELD the existing `Env.LeafStepAtDepthF` / `fold_pass_leaf` (this is the count-keeping
  ARB re-choice `arbRaise` that round m570B left undone, for both kinds);
* `Value.drNode_m576A` — the re-chosen node `X.setComp_m571A τ'` as leaf data (both kinds).

The chain (`Env.DrChain_m571A`, unchanged) is run by `fold_pass_drAfter_m576A` (induction, post-step
form), started by `fold_pass_drRunA_m576A` (activated container: the pass walk's (L3) reach point,
data `Env.DrRunD_m571A`, leftover `Env.DrRunLeft_m571A`) and `fold_pass_drRunF_m576A` (fold-field
container: data `Env.DrRunFD_m576A`, leftover `Env.DrRunLeftF_m576A`). Every producer ends in
`∃ Ω_n, Env.FoldPassStep … Ω Ω_n ∧ rlTrueCount = ∧ openMbCount <` (the body of `Env.PassProgress`,
second disjunct), so the wiring round plugs them in without a new `Env.PassReRun_m484A` constructor.

Proof-only; no rule, invariant or top-level statement changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ### A leaf rewrite in activated content, as a pass step (current frame, no (CF)) -/

/-- Proof-only (round m578A): **a leaf rewrite in activated content** — in the current-frame named
    binding `i`, the activated node `u₀` read at `Q` along a folded spine holds at a loan spine `S` of
    its content `c₀` the node `X`, rewritten to `X'` by a leaf `Reorg-Subtype` at `X`'s index; `X'`
    keeps `X`'s children, is no (shared) borrow nor variable payload, keeps the open mutable borrows,
    the reserved loans with a current, the valid lifetimes, the anchors and the unreserved loans;
    `u₀`'s new content re-checks against its stored type. The activated twin of
    `Env.LeafStepAtDepthF`; unlike the End exit's kinds 9 / 15 (`Env.ActLowerAStep_m424A`,
    `Env.ActLowerBAStep_m552A`) no (CF) clause is asked (only the exit's carries read it). -/
def Env.PassActLeaf_m576A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (u₀ c₀ c₀' : Value) (τ_s : BC.Ty)
    (S : PathElems) (X X' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q u₀ ∧ Write root Q (u₀.actSet c₀') out ∧
    u₀.actStored = some τ_s ∧ u₀.childAt .loan = some c₀ ∧
    u₀.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c₀.LoanSpineAlong false S ∧ Read c₀ S X ∧ Write c₀ S X' c₀' ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c₀ S) Λ X X') ∧
    X'.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c₀ S) ∧
    (X.AllValidLifetimes (Env.hctx Γ Ω) → X'.AllValidLifetimes (Env.hctx Γ Ω)) ∧
    (∀ e, X'.childAt e = X.childAt e) ∧
    (∀ ℓ α₀ α τ_p_0 τ_p w, X' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    (∀ ℓ β₀ τ₀ β τ, X' ≠ .shrBorrow ℓ β₀ τ₀ β τ) ∧ (∀ name w, X' ≠ .var name w) ∧
    X'.openMbCount = X.openMbCount ∧ X'.rlTrueCount = X.rlTrueCount ∧
    (∀ {Γa : BC.LftCtx}, (X.AnchorsDead Γa → X'.AnchorsDead Γa) ∧
      (X.AnchorsContained Γa → X'.AnchorsContained Γa)) ∧
    X.ResKept X' ∧
    (∀ T' n' h τs' vs' ηs' ζ' φ', X = .adt T' n' false h τs' vs' ηs' ζ' φ' →
      ηs' = [] ∨ ∃ T'' n'' h' τs'' vs'' ζ'' φ'', X' = .adt T'' n'' false h' τs'' vs'' ηs' ζ'' φ'') ∧
    (∀ H, X.PinBlocks H → X'.PinBlocks H) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c₀'.toBC τ_s ∧
    i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out

/-- **A leaf rewrite in activated content is a `Reorg-Subtype`** keeping the structural invariants and
    the BC view (`Env.ActLowerBAStep_m552A.reorg` with a generic leaf). -/
theorem Env.PassActLeaf_m576A.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles)
    (h : Env.PassActLeaf_m576A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, u₀, c₀, c₀', τ_s, S, X, X', hget, hQ, hrK, hwK, hs, hc, hwfK, hS, hrc,
    hwP, hleafSub, hleafWf, hleafVal, hch, hnmb, hnsb, -, -, -, hak, -, -, -, hre₀, -, rfl⟩ := h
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
  have hrf : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c₀ :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK) (Read.cons_iff.mpr ⟨c₀, hc, .base rfl rfl⟩)
  have hHLf : c₀.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hwff : c₀.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' c₀ c₀' := fun Λ' hΛ' =>
    Subtype.write_spine hD S hS (fun h => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun Λ'' _ => hleafSub Λ''
  have hwff' : c₀'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hleafWf
  have hwfK' : (u₀.actSet c₀').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwff' hre₀
  have hto : (u₀.actSet c₀').toBC = u₀.toBC := Value.actStored_toBC hs c₀'
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      Subtype.actSet hs hc hwfK (hsubf Λ' hΛ') hre₀) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll (hleafVal (halRoot.read hrAll))
  have hrcE : EnvRead Ω ⟨i, Q ++ .loan :: S⟩ X := .base hl hrAll
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwAll.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
      (Value.mutBorrowLinked_sameChildren hch hnmb (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwAll.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
      (Value.sharedBorrowLinked_sameChildren hch hnsb (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwAll.anchors_of_anchors hrAll hak))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs', Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- **A leaf rewrite in activated content is a step of the pass** (round m578A; current frame; as
    `fold_pass_syncA_m435A` / `fold_pass_actRelax_m481A`: retarget data `Env.RetargetFacts.updateCur`,
    `sim_inv` by `Env.RetargetFacts.simInvariantCur_m144A`, F‴ₕ by `rewriteNV_m375B` with the
    same-children rider `Value.MbFoldBack_m119D.same`, R10.3 by `Env.ffOrBS_m533B`). It keeps
    `rlTrueCount` and `openMbCount`. -/
theorem fold_pass_actLeaf_m576A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' : Env} {i : Nat} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.PassActLeaf_m576A D Δ Γ₀ i Ω Ω') :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount = Ω.openMbCount := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨hreorg, -, -, -, hto, hb, hhid, hancEq⟩ :=
    h.reorg hwf hhw hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, u, c, c', τ_s, S, X, X', hget, hQ, hrK, hwK, hs, hc, -, hS, hrc, hwP,
    -, -, -, hch, hnmb, -, hnvar, hcmb, hcrl, -, hresX, hfold, hpb, -, hcur, rfl⟩ := h
  obtain ⟨hrAll, hwAll, hru, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK (Value.actStored_toBC hs c')
  have hres : root.ResKept out := hwK.resKept_of fun r hr' => by
    obtain rfl := hr'.det hrK
    exact hwu.resKept_of fun r' hr'' => by
      obtain rfl := hr''.det hru
      exact hresX
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid hto' hres
  have hmb : Value.MbFoldBack_m119D X X' := Value.MbFoldBack_m119D.same hch hnmb hfold hnvar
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
    | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
      | ifThenElse => simp [Value.actStored] at hs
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
        Env.CurHiddenPinned2V Γ₀ Ω).sameChild_m216A hget hrAll hwAll hch hpb
        (fun ℓ α₀ a τ0 τp w => hnmb ℓ α₀ (some a) τ0 τp w) hhid (fun p => by rw [hancEq]))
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
  have hmbW := hwAll.openMbCount_add hrAll hsp.var_bot_not_mem.2 hsp.noVml
  have hmbE := Env.openMbCount_update_add_m282B hget out
  refine ⟨⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancEq], hfr,
    fun _ _ _ hL _ _ _ =>
      (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancEq])).toX hL,
    .single_move h0 (.cur hout), Env.ffOrBS_m533B hinv'⟩, ?_, ?_⟩
  · rw [hcrl] at hrl
    exact Nat.add_right_cancel hrl
  · rw [hcmb] at hmbW
    omega

/-! ### The re-chosen activated node as leaf data -/

/-- **The DR-NEST re-choice of an activated node is a leaf rewrite** (round m578A): for an activated
    reserved borrow / loan `X` well formed at its index `Ι`, and a new component `τ'`
    (`Value.comp_m571A`: the current, resp. the future) above the old one at EVERY index, well formed,
    compatible and valid, the node `X.setComp_m571A τ'` is reached by LLBCα
    Subtype-ActivatedReservedBorrow / -Loan with the content kept (the header raise and the content's
    re-check at `Ι`, by transitivity from the old stored typing), and has every leaf fact of
    `Env.PassActLeaf_m576A` / `Env.LeafStepAtDepthF`. -/
theorem Value.drNode_m576A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} {Ι : BC.LftSet}
    {X : Value} {σX τ' : BC.Ty} (hs : X.actStored = some σX) (hwfX : X.WellFormed D Δ Γh Ι)
    (hsub : ∀ Α, BC.SubtypeTF D Δ.toBC Γh Α X.comp_m571A τ')
    (hτ'wf : τ'.WellFormed D Δ.toBC) (hcc : BC.Compat D X.comp_m571A τ')
    (hτ'v : τ'.ValidLifetimes Γh) :
    (∀ Λ, Subtype D Δ Γh Ι Λ X (X.setComp_m571A τ')) ∧ (X.setComp_m571A τ').WellFormed D Δ Γh Ι ∧
    (X.AllValidLifetimes Γh → (X.setComp_m571A τ').AllValidLifetimes Γh) ∧
    (∀ e, (X.setComp_m571A τ').childAt e = X.childAt e) ∧
    (∀ ℓ α₀ α τ_p_0 τ_p w, X.setComp_m571A τ' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    (∀ ℓ β₀ τ₀ β τ, X.setComp_m571A τ' ≠ .shrBorrow ℓ β₀ τ₀ β τ) ∧
    (∀ name w, X.setComp_m571A τ' ≠ .var name w) ∧
    (X.setComp_m571A τ').openMbCount = X.openMbCount ∧
    (X.setComp_m571A τ').rlTrueCount = X.rlTrueCount ∧
    (∀ {Γa : BC.LftCtx}, (X.AnchorsDead Γa → (X.setComp_m571A τ').AnchorsDead Γa) ∧
      (X.AnchorsContained Γa → (X.setComp_m571A τ').AnchorsContained Γa)) ∧
    X.ResKept (X.setComp_m571A τ') ∧
    (∀ T' n' h τs' vs' ηs' ζ' φ', X = .adt T' n' false h τs' vs' ηs' ζ' φ' →
      ηs' = [] ∨ ∃ T'' n'' h' τs'' vs'' ζ'' φ'',
        X.setComp_m571A τ' = .adt T'' n'' false h' τs'' vs'' ηs' ζ'' φ'') := by
  cases X with
  | activatedResBorrow aX τX βX τfX cX₀ =>
      obtain ⟨hhdrwf, hcwf, hty⟩ := hwfX
      obtain ⟨hcpf, -, hτfwf, hclA, hclB⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hhdrwf
      have hhdr : BC.Subtype D Δ.toBC Γh Ι (.resBorrow aX τX βX τfX) (.resBorrow aX τ' βX τfX) := by
        simpa only [BC.LftVar.monadLift_eq_ofOpt, Value.comp_m571A] using
          (BC.SubtypeTF.rbCur_m571A (a := aX) (β := βX) (hsub _) hτfwf).toSubtype
      have hwhdr : BC.Ty.WellFormed D Δ.toBC (.resBorrow aX τ' βX τfX) :=
        BC.Ty.WellFormed.resBorrow_iff.mpr ⟨hcc.symm.trans hcpf, hτ'wf, hτfwf, hclA, hclB⟩
      have hty' : BC.Subtype D Δ.toBC Γh Ι cX₀.toBC (.mutBorrow (BC.LftVar.ofOpt βX) τfX τX) := by
        simpa only [HasType, BC.LftVar.monadLift_eq_ofOpt] using hty
      have hre : BC.Subtype D Δ.toBC Γh Ι cX₀.toBC (.mutBorrow βX τfX τ') := by
        simpa only [BC.LftVar.monadLift_eq_ofOpt, Value.comp_m571A] using
          hty'.trans (BC.SubtypeTF.mbCur_m571A (β := βX) (hsub _) hτfwf).toSubtype
      refine ⟨fun _ => .activatedResBorrow rfl rfl hhdr (.refl rfl) hre, ⟨hwhdr, hcwf, hre⟩,
        fun hv => ?_, Value.childAt_arbStored_m512A aX βX τX τfX τ' τfX cX₀,
        (fun _ _ _ _ _ _ he => by cases he), (fun _ _ _ _ _ he => by cases he),
        (fun _ _ he => by cases he), rfl, rfl, ⟨id, id⟩,
        (fun r hr => by simpa [Value.resFalseLoans, Value.setComp_m571A] using hr),
        (fun _ _ _ _ _ _ _ _ he => by cases he)⟩
      obtain ⟨h1, h2, h3, -, h5⟩ := hv
      exact ⟨h1, h2, h3, hτ'v, h5⟩
  | activatedResLoan aX τpX τcX βX τX cX₀ =>
      obtain ⟨hdead, hhdrwf, hcwf, hty⟩ := hwfX
      obtain ⟨hcpc, hcpf, hτpwf, hτcwf, -, hclA, hclB⟩ :=
        BC.Ty.WellFormed.resLoan_iff.mp hhdrwf
      have hhdr : BC.Subtype D Δ.toBC Γh Ι (.resLoan aX τpX τcX βX τX) (.resLoan aX τpX τcX βX τ') := by
        simpa only [BC.LftVar.monadLift_eq_ofOpt, Value.comp_m571A] using
          (BC.SubtypeTF.rlFut_m571A (a := aX) (β := βX) (τ_c := τcX) (hsub _) hτpwf).toSubtype
      have hwhdr : BC.Ty.WellFormed D Δ.toBC (.resLoan aX τpX τcX βX τ') :=
        BC.Ty.WellFormed.resLoan_iff.mpr ⟨hcpc, hcpf.trans hcc, hτpwf, hτcwf, hτ'wf, hclA, hclB⟩
      have hty' : BC.Subtype D Δ.toBC Γh Ι cX₀.toBC (.mutLoan (BC.LftVar.ofOpt βX) τX) := by
        simpa only [HasType, BC.LftVar.monadLift_eq_ofOpt] using hty
      have hre : BC.Subtype D Δ.toBC Γh Ι cX₀.toBC (.mutLoan βX τ') := by
        simpa only [BC.LftVar.monadLift_eq_ofOpt, Value.comp_m571A] using
          hty'.trans (BC.SubtypeTF.mlFut_m571A (β := βX) (hsub _)).toSubtype
      refine ⟨fun _ => .activatedResLoan rfl rfl hhdr hdead (.refl rfl) hre,
        ⟨hdead, hwhdr, hcwf, hre⟩, fun hv => ?_,
        Value.childAt_arlFuture_m424A aX τpX τcX βX τX τ' cX₀,
        (fun _ _ _ _ _ _ he => by cases he), (fun _ _ _ _ _ he => by cases he),
        (fun _ _ he => by cases he), rfl, rfl, ⟨id, id⟩,
        (fun r hr => by simpa [Value.resFalseLoans, Value.setComp_m571A] using hr),
        (fun _ _ _ _ _ _ _ _ he => by cases he)⟩
      obtain ⟨h1, h2, h3, h4, h5, -⟩ := hv
      exact ⟨h1, h2, h3, h4, h5, hτ'v⟩
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hs

/-! ### One DR-NEST step of the pass: an activated container, a fold-field container -/

/-- **One DR-NEST step of the pass, activated container** (round m578A; the pass twin of
    `Env.drStep_m571A`, kind 15 / kind 9 without (CF)): in the current-frame binding of the subject, the
    activated node `X` at the loan spine `SX` of the content `cK` of the activated container `K`
    (read at `QK`), the subject strictly below `X`, is re-chosen at its component to `τ'` (a supertype
    at every index; the container's re-check `hacc`). A pass step keeping both counts; the post-state
    keeps the subject's read and pin path, reads the re-chosen node, the context and `X`'s index. -/
theorem fold_pass_drStepA_m576A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root Mv : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs Mv) (hpa : root.PinAlong π_b.projs)
    {QK SX R : PathElems} {K cK X cX : Value} {τK σX : BC.Ty}
    (hπ : π_b.projs = (QK ++ .loan :: SX) ++ R) (hR : R ≠ [])
    (hrK : Read root QK K) (hsK : K.actStored = some τK) (hcK : K.childAt .loan = some cK)
    (hS : cK.LoanSpineAlong false SX) (hrX : Read cK SX X) (hsX : X.actStored = some σX)
    (hcX : X.childAt .loan = some cX) {τ' : BC.Ty}
    (hsub : ∀ Α, BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α X.comp_m571A τ')
    (hτ'wf : τ'.WellFormed D Δ.toBC) (hcc : BC.Compat D X.comp_m571A τ')
    (hτ'v : τ'.ValidLifetimes (Env.hctx Γ₀ Ω))
    (hacc : ∀ cK', Write cK SX (X.setComp_m571A τ') cK' →
      BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QK) cK'.toBC τK) :
    ∃ out, Env.FoldPassStep D Δ Γ₀ A Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).rlTrueCount = Ω.rlTrueCount ∧
      (Ω.update π_b.pos out).openMbCount = Ω.openMbCount ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length ∧
      Read out π_b.projs Mv ∧ out.PinAlong π_b.projs ∧
      Read out (QK ++ .loan :: SX) (X.setComp_m571A τ') ∧
      Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (QK ++ .loan :: SX) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QK) cK SX := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hpa' : root.PinAlong ((QK ++ .loan :: SX) ++ R) := hπ ▸ hpa
  have hpN : root.PinAlong (QK ++ .loan :: SX) := Value.PinAlong.prefix hpa'
  have hpQ : root.PinAlong QK := Value.PinAlong.prefix (B := .loan :: SX) hpN
  have hQs : root.FoldedSpineAlong QK := Value.PinAlong.foldedSpine QK hpQ
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  have hwfc := Value.actStored_wellFormed hsK hcK hwfu
  have hwfX := Value.WellFormed.read_at_spine hrX hwfc (Value.LoanSpineAlong.foldedSpine SX hS)
  obtain ⟨hleaf, hleafWf, hleafVal, hch, hnmb, hnsb, hnvar, hcmb, hcrl, hak, hres, hfold⟩ :=
    Value.drNode_m576A hsX hwfX hsub hτ'wf hcc hτ'v
  obtain ⟨c', hwP⟩ := read_write_exists hrX (X.setComp_m571A τ')
  obtain ⟨out, hwK⟩ := read_write_exists hrK (K.actSet c')
  have hstep : Env.PassActLeaf_m576A D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) :=
    ⟨x, root, out, QK, K, cK, c', τK, SX, X, _, hget, hQs, hrK, hwK, hsK, hcK, hwfu, hS, hrX, hwP,
      hleaf, hleafWf, hleafVal, hch, hnmb, hnsb, hnvar, hcmb, hcrl, hak, hres, hfold,
      (fun _ h => by
        cases X with
        | activatedResBorrow | activatedResLoan =>
            simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h
        | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
          | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
          | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt
          | bot | fnPtr | ifThenElse => simp [Value.actStored] at hsX),
      hacc c' hwP, hcur, rfl⟩
  obtain ⟨hstep', hrl, hmb⟩ := fold_pass_actLeaf_m576A hinv hdvp hstep
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hsK hcK hrX hwP
  have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hK₁ : Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω :=
    Env.hctx_congr (fun z => by rw [hstep'.2.2.2.2.1]) hstep'.2.2.2.2.2.1
  have hpcN := (Value.setComp_facts_m571A (τ' := τ') hsX hcX).2.2.2.2
  have hpK : X.PinAlong R := hpa'.append_left hrAll
  have hpK' : (X.setComp_m571A τ').PinAlong R := by
    cases R with
    | nil => trivial
    | cons e T' =>
        obtain ⟨d, hd, hdp⟩ := Value.pinAlong_cons.mp hpK
        exact Value.pinAlong_cons.mpr ⟨d, (hpcN e).trans hd, hdp⟩
  refine ⟨out, hstep', hrl, hmb, hget₁, ?_, ?_, ?_, hwAll.readback, hK₁,
    Value.alphaAt_actWrite_m571A hwK hsK hwP⟩
  · rw [Env.curFrame_bindings_length_update]
    exact hcur
  · rw [hπ]
    exact (Write.read_below_iff_m335A hrAll hwAll hch hR).mpr (hπ ▸ hrr)
  · rw [hπ]
    exact Value.PinAlong.append_read hpK' (Write.pinAlong hwAll hpN) hwAll.readback

/-- **One DR-NEST step of the pass, fold-field container** (round m578A; the count-keeping re-choice
    `arbRaise` of round m570B, for both kinds: the activated node `X` at the loan spine `P` of the
    field `k` of the folded value read at `Q₀` is re-chosen at its component — Subtype-ActivatedReserved
    Borrow / -Loan with the content kept — as a leaf rewrite at depth, `Env.LeafStepAtDepthF`,
    `fold_pass_leaf`; the field's re-check `hacc`). Both counts kept; the post-state as in
    `fold_pass_drStepA_m576A`. -/
theorem fold_pass_drStepF_m576A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root Mv : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs Mv) (hpa : root.PinAlong π_b.projs)
    {Q₀ P R : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} {f X cX : Value} {σX : BC.Ty}
    (hπ : π_b.projs = (Q₀ ++ .field k :: P) ++ R) (hR : R ≠ [])
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) (hf : vs[k]? = some f)
    (hP : f.LoanSpineAlong false P) (hrX : Read f P X) (hsX : X.actStored = some σX)
    (hcX : X.childAt .loan = some cX) {τ' : BC.Ty}
    (hsub : ∀ Α, BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α X.comp_m571A τ')
    (hτ'wf : τ'.WellFormed D Δ.toBC) (hcc : BC.Compat D X.comp_m571A τ')
    (hτ'v : τ'.ValidLifetimes (Env.hctx Γ₀ Ω))
    (hacc : ∀ f', Write f P (X.setComp_m571A τ') f' → ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ₀ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ out, Env.FoldPassStep D Δ Γ₀ A Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).rlTrueCount = Ω.rlTrueCount ∧
      (Ω.update π_b.pos out).openMbCount = Ω.openMbCount ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length ∧
      Read out π_b.projs Mv ∧ out.PinAlong π_b.projs ∧
      Read out (Q₀ ++ .field k :: P) (X.setComp_m571A τ') ∧
      Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (Q₀ ++ .field k :: P) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f P := by
  obtain ⟨hk, hfk⟩ := List.getElem?_eq_some_iff.mp hf
  subst hfk
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hpa' : root.PinAlong ((Q₀ ++ .field k :: P) ++ R) := hπ ▸ hpa
  have hpN : root.PinAlong (Q₀ ++ .field k :: P) := Value.PinAlong.prefix hpa'
  have hpQ : root.PinAlong Q₀ := Value.PinAlong.prefix (B := .field k :: P) hpN
  have hQs : root.FoldedSpineAlong Q₀ := Value.PinAlong.foldedSpine Q₀ hpQ
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hwfX := Value.WellFormed.read_at_spine hrX hwff (Value.LoanSpineAlong.foldedSpine P hP)
  obtain ⟨hleaf, hleafWf, hleafVal, hch, hnmb, hnsb, hnvar, hcmb, hcrl, hak, hres, hfold⟩ :=
    Value.drNode_m576A hsX hwfX hsub hτ'wf hcc hτ'v
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  obtain ⟨f', hwP⟩ := read_write_exists hrX (X.setComp_m571A τ')
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  have hstep : Env.LeafStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) :=
    ⟨x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, X, _, f', hget, hQs, hrK, hwK,
      hwfK, hP, hrX, hwP, hleaf, hleafWf, hleafVal, hch, hnmb, hnsb, hnvar, hcmb, hak, hres,
      fun hle => absurd hcur (by omega), fun hle => absurd hcur (by omega), hacc f' hwP, hfold,
      rfl⟩
  obtain ⟨hstep', hmb⟩ := fold_pass_leaf (A := A) hinv hdvp hstep hcur
  have hrAll : Read root (Q₀ ++ .field k :: P) X :=
    hrK.append (.fieldAdt rfl hget' rfl hrX)
  have hwAll : Write root (Q₀ ++ .field k :: P) (X.setComp_m571A τ') out :=
    Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK
  have hrl := EnvWrite.rlTrueCount_add (π := ⟨π_b.pos, Q₀ ++ .field k :: P⟩) (.base hl hrAll)
    (.base hl hwAll rfl)
  rw [hcrl] at hrl
  have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hK₁ : Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω :=
    Env.hctx_congr (fun z => by rw [hstep'.2.2.2.2.1]) hstep'.2.2.2.2.2.1
  have hpcN := (Value.setComp_facts_m571A (τ' := τ') hsX hcX).2.2.2.2
  have hpK : X.PinAlong R := hpa'.append_left hrAll
  have hpK' : (X.setComp_m571A τ').PinAlong R := by
    cases R with
    | nil => trivial
    | cons e T' =>
        obtain ⟨d, hd, hdp⟩ := Value.pinAlong_cons.mp hpK
        exact Value.pinAlong_cons.mpr ⟨d, (hpcN e).trans hd, hdp⟩
  refine ⟨out, hstep', Nat.add_right_cancel hrl, hmb, hget₁, ?_, ?_, ?_, hwAll.readback, hK₁, ?_⟩
  · rw [Env.curFrame_bindings_length_update]
    exact hcur
  · rw [hπ]
    exact (Write.read_below_iff_m335A hrAll hwAll hch hR).mpr (hπ ▸ hrr)
  · rw [hπ]
    exact Value.PinAlong.append_read hpK' (Write.pinAlong hwAll hpN) hwAll.readback
  · rw [Value.alphaAt_write_self hwAll, Value.alphaAt_append hrK]
    simp only [Value.alphaAt, hget']

/-! ### The terminal: the activated (R) `⊥`-wrap of `M` at the lowest re-chosen node -/

/-- **The terminal of DR-RUN-P** (round m578A; the pass twin of `Env.drTerm_m571A`): at the re-chosen
    lowest node `X'` (read at `QX`, stored type `σ'` = the old stored type `σX` with `M`'s stale image
    `u_M ↦ t_M`, the DEAD image), `M` at an `SLPathFP` path of its content, the (R) `⊥`-wrap of `M` is
    an activated (R) candidate (`Env.actWrapViaMB_coreJ_m473A`: `M` forgettable by `Forgettable-Subtype`
    below `u_M`, the Dead-Right leaf at `t_M`, the two-sided rebuild `BC.CongrX_m571A.replace2`), a pass
    step lowering `openMbCount` (`fold_pass_actCandR_m481A`; this is `Env.PassReRun_m484A.done`'s
    disjunct `Env.ActHasCandRAt_m230I`, so no new pass terminal is needed). -/
theorem fold_pass_drTerm_m576A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    {QX PX : PathElems} {P₀ : BC.PathElems} {X' cX : Value} {σX σ' : BC.Ty} {Ι Β Α₁ : BC.LftSet}
    {e : BC.PathElem} {rX r : Option Lifetime} {τmp τmc PM CM : BC.Ty}
    (hπ : π_b.projs = QX ++ .loan :: PX) (hrX : Read root QX X') (hs' : X'.actStored = some σ')
    (hc' : X'.childAt .loan = some cX)
    (hαX : Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QX = Ι) (hsP : cX.SLPathFP PX (e :: P₀))
    (hcg : BC.CongrX_m571A D Δ.toBC (Env.hctx Γ₀ Ω) Ι cX.toBC σX (e :: P₀)
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) Β)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ₀ Ω) Α₁ false
      (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc))
    (huwf : (BC.Ty.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc).WellFormed D Δ.toBC)
    (hrep : BC.Ty.ReplX_m571A σX (e :: P₀) (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
      (.mutBorrow (BC.LftVar.ofOpt r) PM CM) σ')
    (hrdead : BC.LftDead (Env.hctx Γ₀ Ω) r)
    (htwf : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC)
    (hcomp : BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
      (.mutBorrow (BC.LftVar.ofOpt r) PM CM)) :
    ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
      Ω_n.openMbCount < Ω.openMbCount := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hpQX : root.PinAlong QX := Value.PinAlong.prefix (B := .loan :: PX) (hπ ▸ hpa)
  have hQXs : root.FoldedSpineAlong QX := Value.PinAlong.foldedSpine _ hpQX
  set Mv : Value := .mutBorrow ℓ α₀ α τ_p_0 τ_p w with hMv
  have hrM : Read cX PX Mv := by
    have hrr' := hrr
    rw [hπ] at hrr'
    obtain ⟨y, hy, hyr⟩ := hrr'.split
    cases Read.det hy hrX
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
    rw [hc'] at hc₁
    cases hc₁
    exact hcr
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfX := Value.WellFormed.read_at_spine hrX (hwf.bindingsWf _ hmem) hQXs
  have hwfcX := Value.actStored_wellFormed hs' hc' hwfX
  have hleaf := hcg.leaf
  have hfM : BC.Forgettable D Δ.toBC (Env.hctx Γ₀ Ω) Β false Mv.toBC :=
    .subtype hleaf.toSubtype (BC.Forgettable.mbAny_m571A hD huwf hf Β false)
  have hMwf : Mv.toBC.WellFormed D Δ.toBC :=
    (hsP.read_toBC hrM).wellFormed ((hwfcX.weak hD).toBCWF)
  have hcMu : BC.Compat D Mv.toBC (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) :=
    BC.SubtypeM.toCompat hD hleaf.toSubtype hMwf
  obtain ⟨c'', hcand⟩ := Env.actWrapViaMB_coreJ_m473A (Rm := []) (Pm := []) (τ_s := σ')
    (t := .mutBorrow (BC.LftVar.ofOpt r) PM CM) (Α' := Β)
    hwf hhw hget hQXs hrX hs' hc' hsP hrM .nil (.base rfl rfl)
    (fun R₁' R₂' _ _ _ h => by simp at h) hfM
    (fun N' _ => BC.SubtypeTF.drLeaf_m410I htwf (.inl ⟨r, PM, CM, by
        simp only [BC.LftVar.monadLift_eq_ofOpt], hrdead⟩) (hcMu.trans hcomp) N')
    (by
      rw [hαX]
      intro w' σ'' hr hw
      exact hcg.replace2 hrep (BC.Ty.ReplX_m571A.ofFP hr) hw)
  exact fold_pass_actCandR_m481A hinv hdvp hcur hget hrr hpa hπ hrX hc'
    ⟨PX ++ [], [], _, Mv, Mv.toBC, c'', by simp, hs', hcand⟩

/-! ### The chain (post-step form), by induction on `Env.DrChain_m571A` -/

/-- **DR-RUN-P below a re-chosen node** (round m578A; the pass twin of `Env.drChain_outcome_m571A`, by
    induction on the chain, stated AFTER the node `X` of the chain has been re-chosen to
    `X.setComp_m571A τ'` with `τ'` = `X`'s component with `M`'s stale image `u_M ↦ t_M`): at a `leaf`,
    the terminal (`fold_pass_drTerm_m576A`); at a `node`, the next node `Y` (in `X`'s content) is
    re-chosen with the container `X'` (`fold_pass_drStepA_m576A`; the container's re-check is the
    two-sided rebuild `BC.CongrX_m571A.replace2` of `X`'s stored typing through `Y`'s header, both
    leaves `t_M`), then the chain below `Y`. `t_M = &r mut (PM | CM)` is DEAD, well formed, valid. -/
theorem fold_pass_drAfter_m576A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {π_b : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} {Γh : BC.LftCtx} {r : Option Lifetime} {PM CM : BC.Ty}
    (hrdead : BC.LftDead Γh r)
    (htwf : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC)
    (htv : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).ValidLifetimes Γh)
    {Ι : BC.LftSet} {X : Value} {PX : PathElems} {P₀ : BC.PathElems} {uM : BC.Ty}
    (hch : Env.DrChain_m571A D Δ Γh (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) Ι X PX P₀ uM) :
    ∀ {Ω : Env} {x : String} {root : Value} {QX : PathElems} {τ' : BC.Ty},
      Env.SimInvariant D Δ Γ₀ [] Ω → Env.DeadVisiblePinnedP A Ω →
      π_b.pos < Ω.curFrame.bindings.length → Ω.bindings[π_b.pos]? = some (.named x, root) →
      Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → root.PinAlong π_b.projs →
      Env.hctx Γ₀ Ω = Γh → π_b.projs = QX ++ .loan :: PX →
      Read root QX (X.setComp_m571A τ') → Value.alphaAt Γh ∅ root QX = Ι →
      X.comp_m571A.WellFormed D Δ.toBC →
      BC.Compat D uM (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      BC.Ty.ReplX_m571A X.comp_m571A P₀ uM (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τ' →
      ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
        Ω_n.openMbCount < Ω.openMbCount := by
  induction hch with
  | @leaf Ι Β Α₁ X cX σX PX P₀ rX τmp τmc hs hc hsP hu hcg hf =>
      intro Ω x root QX τ' hinv hdvp hcur hget hrr hpa hΓh hπ hrX hαX hcompwf hcomp hrep
      subst hΓh
      obtain ⟨σ', hs', hrepσ⟩ := Value.replX_stored_m571A hs hrep
      exact fold_pass_drTerm_m576A hinv hdvp hcur hget hrr hpa hπ hrX hs'
        (Value.setComp_facts_m571A hs hc).2.1 hαX hsP hcg hf (hu.wellFormed hcompwf) hrepσ
        hrdead htwf hcomp
  | @node Ι Β Α₁ X cX Y σX SY PY SY' P₀ P₀Y rX τmp τmc uMY hs hc hSY hrY hY heq hu hcg hf hch ih =>
      intro Ω x root QX τ' hinv hdvp hcur hget hrr hpa hΓh hπ hrX hαX hcompwf hcomp hrep
      subst hΓh
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hD : D.WellFormed := hwfL.declsWf
      have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      obtain ⟨σ', hs', hrepσ⟩ := Value.replX_stored_m571A hs hrep
      have hc' := (Value.setComp_facts_m571A (τ' := τ') hs hc).2.1
      have hpQX : root.PinAlong QX := Value.PinAlong.prefix (B := .loan :: (SY ++ .loan :: PY))
        (hπ ▸ hpa)
      have hwfX' := Value.WellFormed.read_at_spine hrX (hwfL.bindingsWf _ hmem)
        (Value.PinAlong.foldedSpine QX hpQX)
      have hwfcX := Value.actStored_wellFormed hs' hc' hwfX'
      have hwfY := Value.WellFormed.read_at_spine hrY hwfcX
        (Value.LoanSpineAlong.foldedSpine SY hSY.loanSpine)
      -- the child's facts
      obtain ⟨⟨rY, τmpY, τmcY, rfl⟩, huY, ⟨σY, hsY⟩, ⟨Α₁Y, hfY⟩⟩ := hch.shape_m571A
      have hcY : ∃ cY, Y.childAt .loan = some cY := by
        cases Y with
        | activatedResBorrow => exact ⟨_, rfl⟩
        | activatedResLoan => exact ⟨_, rfl⟩
        | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
          | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
          | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
          | ifThenElse => exact absurd hY (by simp [Value.IsActivatedReserved])
      obtain ⟨cY, hcY⟩ := hcY
      have hcompwfY := (Value.comp_facts_m571A hsY hcY hwfY).1
      have huYwf := huY.wellFormed hcompwfY
      have hcompY : BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rY) τmpY τmcY)
          (.mutBorrow (BC.LftVar.ofOpt r) PM CM) :=
        (BC.SubtypeM.toCompat hD hcg.leaf.toSubtype huYwf).trans hcomp
      have hPC : BC.Compat D PM CM := (BC.Ty.WellFormed.mutBorrow_iff.mp htwf).1
      have hstepAny : ∀ Α, BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α
          (.mutBorrow (BC.LftVar.ofOpt rY) τmpY τmcY) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) :=
        fun Α => BC.SubtypeTF.drStep_m571A hrdead (BC.Forgettable.mbAny_m571A hD huYwf hfY Α false)
          hPC hcompY
      obtain ⟨τ'Y, hrepY⟩ := huY.replace_exists (.mutBorrow (BC.LftVar.ofOpt r) PM CM)
      obtain ⟨hτ'wfY, hccY⟩ := hrepY.wf hcompwfY htwf hcompY
      have hrAllY : Read root (QX ++ .loan :: SY) Y := hrX.append (Read.cons_iff.mpr ⟨cX, hc', hrY⟩)
      have hcompvY := Value.comp_valid_m571A hsY
        ((hwfL.allLive_read_hctx (EnvRead.base (π := ⟨π_b.pos, []⟩) hl (.base rfl rfl))).read hrAllY)
      have hπY : π_b.projs = (QX ++ .loan :: SY) ++ .loan :: PY := by
        rw [hπ]
        simp
      obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrY₁, hK₁, hαY⟩ :=
        fold_pass_drStepA_m576A hinv hdvp hcur hget hrr hpa hπY (List.cons_ne_nil _ _) hrX hs' hc'
          hSY.loanSpine hrY hsY hcY (hrepY.subAny hcompwfY hstepAny) hτ'wfY hccY
          (hrepY.validLifetimes hcompvY htv) (by
            intro cX' hwPY
            rw [hαX]
            have hsrc := BC.Ty.ReplX_m571A.appendFP (hSY.write_toBC hrY hwPY)
              (Value.replX_toBC_m571A hsY hrepY)
            rw [← heq] at hsrc
            exact (hcg.replace2 hrepσ hsrc (.refl rfl)).toSubtype)
      obtain ⟨Ω_n, hstep₂, hrl₂, hmb₂⟩ := ih hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁ hrr₁ hpa₁ hK₁
        (by rw [hπ]; simp) hrY₁ (by rw [hαY, hαX]) hcompwfY hcompY hrepY
      exact ⟨Ω_n, hstep.trans hstep₂, hrl₂.trans hrl, by omega⟩

/-! ### The dead image in the pass, and the two dispatchers -/

/-- **The dead image of the pass** (round m578A): a region `r` of a mutable-borrow image whose lifetimes
    are lifetimes of a container type `τ` with no lifetime `NormBad` for the subject's view `a` (the
    pass's goodness, VIS-NO-HBV), below `a` or dead, is dead — a live `some l` below `a` is itself
    `NormBad` (witness `l`). -/
theorem Env.drDead_m576A {Γh : BC.LftCtx} {a : Lifetime} {τ : BC.Ty} {r : Option Lifetime}
    {PM CM : BC.Ty} (hgood : ∀ y ∈ τ.lifetimes, ¬ BC.NormBad Γh a (some y))
    (hsub : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).lifetimes ⊆ τ.lifetimes)
    (hle : BC.LftLe Γh r (some a) ∨ BC.LftDead Γh r) : BC.LftDead Γh r := by
  rcases hle with hle | hd
  · cases r with
    | none => exact .emptyDead rfl
    | some l =>
        by_contra hd
        have hl : BC.LftLive Γh l := by
          by_contra hl
          exact hd (BC.LftDead.some_iff.mpr hl)
        exact hgood l (hsub (by simp [BC.Ty.lifetimes, BC.LftVar.ofOpt])) ⟨l, hl, hle, .reflOld rfl⟩
  · exact hd

/-- **DR-RUN-P at the pass's activated chain walk's reach point** (round m578A; the pass twin of
    `Env.exitLiveWalk_drRun_m571A`): the tracked descent of the GOOD activated node `u`'s stored typing
    (no lifetime of `τ_s` `NormBad` for the subject's view `a`, the walk's `hτok`) reaches the node `X` at
    the `SLPathFP` path `S` of its content, above the subject `M` (the rest `e :: T'`); either `X` heads a
    DR-RUN chain with its datum (`Env.DrRunD_m571A`, at the pass's context): the nested activated nodes
    are re-chosen top-down at `M`'s image only, the image's region DEAD by `u`'s goodness
    (`Env.drDead_m576A`), then `M` is `⊥`-wrapped — a pass step with `openMbCount ↓`, `rlTrueCount =`
    (`fold_pass_drStepA_m576A`, `fold_pass_drAfter_m576A`); or the state is the leftover
    `Env.DrRunLeft_m571A`. The wiring point: the (L3) reach site of `fold_pass_actChainAt_m481A`
    (`FoldPassActChain481.lean`, the leaf case `T = e :: T'`, which today drops the descent's rebuild). -/
theorem fold_pass_drRunA_m576A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs)
    {Q S T' : PathElems} {e : PathElem} {S' : BC.PathElems} {u c X : Value} {τ_s : BC.Ty}
    (hπ : π_b.projs = Q ++ .loan :: (S ++ e :: T')) (hrK : Read root Q u)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hτok : ∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y))
    (hQ' : c.SLPathFP S S') (hrX : Read c S X)
    {t : BC.Ty} {Α' : BC.LftSet} (hTt : BC.Ty.TgtAlong_m457I D τ_s S' t)
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP c.toBC S' X.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α' w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q) σ' τ_s) :
    (∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
      Ω_n.openMbCount < Ω.openMbCount) ∨
      Env.DrRunLeft_m571A D Δ Γ₀ Ω root π_b Q c S X (e :: T') ℓ α₀ τ_p_0 τ_p w t Α' := by
  by_cases hL : Env.DrRunLeft_m571A D Δ Γ₀ Ω root π_b Q c S X (e :: T') ℓ α₀ τ_p_0 τ_p w t Α'
  · exact .inr hL
  refine .inl ?_
  simp only [Env.DrRunLeft_m571A, not_or, not_and, not_exists, not_not] at hL
  obtain ⟨hdat, hact⟩ := hL
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hpQ : root.PinAlong Q := Value.PinAlong.prefix (B := .loan :: (S ++ e :: T')) (hπ ▸ hpa)
  have hwfu := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine Q hpQ)
  have hwfX := Value.WellFormed.read_at_spine hrX (Value.actStored_wellFormed hs hc hwfu)
    (Value.LoanSpineAlong.foldedSpine S hQ'.loanSpine)
  -- `M` below `X` along `e :: T'`, which enters `X` by its loan
  have hrXM : Read X (e :: T') (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    have hrr' := hrr
    rw [hπ] at hrr'
    obtain ⟨y, hy, hyr⟩ := hrr'.split
    cases Read.det hy hrK
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
    rw [hc] at hc₁
    cases hc₁
    obtain ⟨z, hz, hzr⟩ := hcr.split
    cases Read.det hz hrX
    exact hzr
  obtain ⟨cX, hcX, -⟩ := Read.cons_iff.mp hrXM
  have he : e = .loan := by
    cases X with
    | activatedResBorrow =>
        cases e with
        | loan => rfl
        | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hcX
    | activatedResLoan =>
        cases e with
        | loan => rfl
        | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hcX
    | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
      | ifThenElse => exact absurd hact (by simp [Value.IsActivatedReserved])
  subst he
  obtain ⟨P₀, uM, Α'', r, PM, CM, hch, hut, htwf, htv, htl, hcont⟩ := hdat hact T' a rfl hrr
  obtain ⟨⟨rX, τmp, τmc, rfl⟩, hu, ⟨σX, hsX⟩, ⟨Α₁, hf⟩⟩ := hch.shape_m571A
  have hcompwf := (Value.comp_facts_m571A hsX hcX hwfX).1
  have huwf := hu.wellFormed hcompwf
  -- the dead image
  have hrdead : BC.LftDead (Env.hctx Γ₀ Ω) r := by
    refine Env.drDead_m576A hτok (fun y hy => hTt.lifetimes_subset (htl hy)) ?_
    rcases BC.SubtypeTF.mbTgt_le_m571A hut with hle₂ | hd₂
    · rcases hch.region_m571A rX τmp τmc rfl with hle₁ | hd₁
      · exact .inl (hle₂.trans hle₁)
      · exact .inr (BC.LftDead.of_le_m556A hle₂ hd₁)
    · exact .inr hd₂
  have hcomp : BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
      (.mutBorrow (BC.LftVar.ofOpt r) PM CM) := BC.SubtypeM.toCompat hD hut.toSubtype huwf
  have hPC : BC.Compat D PM CM := (BC.Ty.WellFormed.mutBorrow_iff.mp htwf).1
  have hstepAny : ∀ Α, BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α
      (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) := fun Α =>
    BC.SubtypeTF.drStep_m571A hrdead (BC.Forgettable.mbAny_m571A hD huwf hf Α false) hPC hcomp
  obtain ⟨τ', hrep⟩ := hu.replace_exists (.mutBorrow (BC.LftVar.ofOpt r) PM CM)
  obtain ⟨hτ'wf, hcc⟩ := hrep.wf hcompwf htwf hcomp
  have hrAllX : Read root (Q ++ .loan :: S) X := hrK.append (Read.cons_iff.mpr ⟨c, hc, hrX⟩)
  have hcompv := Value.comp_valid_m571A hsX
    ((hwfL.allLive_read_hctx (EnvRead.base (π := ⟨π_b.pos, []⟩) hl (.base rfl rfl))).read hrAllX)
  have hπX : π_b.projs = (Q ++ .loan :: S) ++ .loan :: T' := by
    rw [hπ]
    simp
  obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrX₁, hK₁, hαX⟩ :=
    fold_pass_drStepA_m576A hinv hdvp hcur hget hrr hpa hπX (List.cons_ne_nil _ _) hrK hs hc
      hQ'.loanSpine hrX hsX hcX (hrep.subAny hcompwf hstepAny) hτ'wf hcc (hrep.validLifetimes hcompv htv)
      fun c' hwP => (hreb _ _ (hQ'.write_toBC hrX hwP) (hcont τ' hrep)).toSubtype
  obtain ⟨Ω_n, hstep₂, hrl₂, hmb₂⟩ :=
    fold_pass_drAfter_m576A (A := A) hrdead htwf htv hch hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁ hrr₁
      hpa₁ hK₁ hπX hrX₁ hαX hcompwf hcomp hrep
  exact ⟨Ω_n, hstep.trans hstep₂, hrl₂.trans hrl, by omega⟩

/-- Proof-only (round m578A): **the DR-RUN-P datum at a FOLD-FIELD container** — the stale activated
    node `X` at the loan spine `P` of the field `f` (`k`) of the folded value read at `Q₀` heads a DR-RUN
    chain down to `M` (`Env.DrChain_m571A`, at `X`'s index), and the field accepts a mutable-borrow image
    `t_M = &r mut (PM | CM)` of `M`'s stale image `u_M` in `X` (`u_M ≤ t_M` at some index; `t_M` well
    formed, valid, naming lifetimes of the field type): the field with `X`'s component `u_M ↦ t_M`
    re-checks against the field type (the twin of `Env.DrRunD_m571A`, the container's image being the
    field type itself). -/
def Env.DrRunFD_m576A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q₀ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (τs : List BC.Ty)
    (ηs : List Lifetime) (ζ : Option Lifetime) (k : Nat) (f : Value) (P : PathElems) (X : Value)
    (PX : PathElems) (Mv : Value) : Prop :=
  ∃ (P₀ : BC.PathElems) (uM : BC.Ty) (Α'' : BC.LftSet) (r : Option Lifetime) (PM CM : BC.Ty),
    Env.DrChain_m571A D Δ (Env.hctx Γ Ω) Mv
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f P) X PX P₀ uM ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'' uM (.mutBorrow (BC.LftVar.ofOpt r) PM CM) ∧
    (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC ∧
    (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).ValidLifetimes (Env.hctx Γ Ω) ∧
    (∃ (T_d : BC.TypeDecl) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      D.HasTypeDecl T T_d ∧ (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).lifetimes ⊆
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes) ∧
    ∀ τ', BC.Ty.ReplX_m571A X.comp_m571A P₀ uM (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τ' →
      ∀ f', Write f P (X.setComp_m571A τ') f' → ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀)
            f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- Proof-only (round m578A): **what DR-RUN-P leaves at a fold-field container** (the twin of
    `Env.DrRunLeft_m571A`): `X` is an activated reserved node with `M` in its content and no datum
    `Env.DrRunFD_m576A` — a fold, a live reservation or `M` itself between two levels, a one-sided /
    peeled / non-congruent stored typing on the way, NF-IMG failing, or a field that does not accept a
    mutable-borrow image of `M`'s stale image (e.g. an INVARIANT type parameter at `M`'s image, or a field
    type whose image is no mutable borrow); or `X` is no activated reserved node. -/
def Env.DrRunLeftF_m576A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (π : Path) (Q₀ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (τs : List BC.Ty) (ηs : List Lifetime) (ζ : Option Lifetime) (k : Nat) (f : Value)
    (P : PathElems) (X : Value) (TX : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value) : Prop :=
  (X.IsActivatedReserved ∧ ∃ (PX : PathElems) (a : Lifetime), TX = .loan :: PX ∧
    Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
    ¬ Env.DrRunFD_m576A D Δ Γ Ω root Q₀ T n αs τs ηs ζ k f P X PX
      (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) ∨
  ¬ X.IsActivatedReserved

/-- **DR-RUN-P at a fold-field container** (round m578A; classes F3 / A2 / A3 of
    `reports/bc3-wI-m576.md` whose top stale node sits directly in a fold field, e.g. crates HG-X″F,
    HG-A″F): the subject `M` (view `a`) at `Q₀ ++ field k :: (P ++ e :: T')` below the activated node
    `X` read at the loan spine `P` of the field `f` of the folded value at `Q₀`, whose field type has no
    lifetime `NormBad` for `a`; either the fold-field datum `Env.DrRunFD_m576A` holds: `X` is re-chosen
    by a leaf rewrite at depth (`fold_pass_drStepF_m576A`), the chain below it by
    `fold_pass_drAfter_m576A`, the image's region DEAD (`Env.drDead_m576A`) — a pass step with
    `openMbCount ↓`, `rlTrueCount =`; or the leftover `Env.DrRunLeftF_m576A`. -/
theorem fold_pass_drRunF_m576A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs)
    {Q₀ P T' : PathElems} {e : PathElem} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {k : Nat} {f X : Value}
    (hπ : π_b.projs = Q₀ ++ .field k :: (P ++ e :: T'))
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) (hf : vs[k]? = some f)
    (hP : f.LoanSpineAlong false P) (hrX : Read f P X)
    (hgood : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        ∀ y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes,
          ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y)) :
    (∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
      Ω_n.openMbCount < Ω.openMbCount) ∨
      Env.DrRunLeftF_m576A D Δ Γ₀ Ω root π_b Q₀ T n αs τs ηs ζ k f P X (e :: T') ℓ α₀ τ_p_0 τ_p w := by
  by_cases hL : Env.DrRunLeftF_m576A D Δ Γ₀ Ω root π_b Q₀ T n αs τs ηs ζ k f P X (e :: T') ℓ α₀
      τ_p_0 τ_p w
  · exact .inr hL
  refine .inl ?_
  simp only [Env.DrRunLeftF_m576A, not_or, not_and, not_exists, not_not] at hL
  obtain ⟨hdat, hact⟩ := hL
  obtain ⟨hk, hfk⟩ := List.getElem?_eq_some_iff.mp hf
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hpQ : root.PinAlong Q₀ := Value.PinAlong.prefix (B := .field k :: (P ++ e :: T')) (hπ ▸ hpa)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine Q₀ hpQ)
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  rw [hfk] at hwff
  have hwfX := Value.WellFormed.read_at_spine hrX hwff (Value.LoanSpineAlong.foldedSpine P hP)
  -- `M` below `X` along `e :: T'`, which enters `X` by its loan
  have hrKf : Read root (Q₀ ++ [.field k]) f :=
    hrK.append (.fieldAdt rfl hf rfl (.base rfl rfl))
  have hrXM : Read X (e :: T') (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    have hrr' := hrr
    rw [show π_b.projs = (Q₀ ++ [.field k]) ++ (P ++ e :: T') by rw [hπ]; simp] at hrr'
    obtain ⟨y, hy, hyr⟩ := hrr'.split
    cases Read.det hy hrKf
    obtain ⟨z, hz, hzr⟩ := hyr.split
    cases Read.det hz hrX
    exact hzr
  obtain ⟨cX, hcX, -⟩ := Read.cons_iff.mp hrXM
  have he : e = .loan := by
    cases X with
    | activatedResBorrow =>
        cases e with
        | loan => rfl
        | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hcX
    | activatedResLoan =>
        cases e with
        | loan => rfl
        | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hcX
    | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
      | ifThenElse => exact absurd hact (by simp [Value.IsActivatedReserved])
  subst he
  obtain ⟨P₀, uM, Α'', r, PM, CM, hch, hut, htwf, htv, ⟨T_d, hk', hT, htl⟩, hcont⟩ :=
    hdat hact T' a rfl hrr
  obtain ⟨⟨rX, τmp, τmc, rfl⟩, hu, ⟨σX, hsX⟩, ⟨Α₁, hfX⟩⟩ := hch.shape_m571A
  have hcompwf := (Value.comp_facts_m571A hsX hcX hwfX).1
  have huwf := hu.wellFormed hcompwf
  -- the dead image
  have hrdead : BC.LftDead (Env.hctx Γ₀ Ω) r := by
    refine Env.drDead_m576A (hgood T_d hT hk') htl ?_
    rcases BC.SubtypeTF.mbTgt_le_m571A hut with hle₂ | hd₂
    · rcases hch.region_m571A rX τmp τmc rfl with hle₁ | hd₁
      · exact .inl (hle₂.trans hle₁)
      · exact .inr (BC.LftDead.of_le_m556A hle₂ hd₁)
    · exact .inr hd₂
  have hcomp : BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
      (.mutBorrow (BC.LftVar.ofOpt r) PM CM) := BC.SubtypeM.toCompat hD hut.toSubtype huwf
  have hPC : BC.Compat D PM CM := (BC.Ty.WellFormed.mutBorrow_iff.mp htwf).1
  have hstepAny : ∀ Α, BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α
      (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) := fun Α =>
    BC.SubtypeTF.drStep_m571A hrdead (BC.Forgettable.mbAny_m571A hD huwf hfX Α false) hPC hcomp
  obtain ⟨τ', hrep⟩ := hu.replace_exists (.mutBorrow (BC.LftVar.ofOpt r) PM CM)
  obtain ⟨hτ'wf, hcc⟩ := hrep.wf hcompwf htwf hcomp
  have hrAllX : Read root (Q₀ ++ .field k :: P) X := hrK.append (.fieldAdt rfl hf rfl hrX)
  have hcompv := Value.comp_valid_m571A hsX
    ((hwfL.allLive_read_hctx (EnvRead.base (π := ⟨π_b.pos, []⟩) hl (.base rfl rfl))).read hrAllX)
  have hπX : π_b.projs = (Q₀ ++ .field k :: P) ++ .loan :: T' := by
    rw [hπ]
    simp
  obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrX₁, hK₁, hαX⟩ :=
    fold_pass_drStepF_m576A hinv hdvp hcur hget hrr hpa hπX (List.cons_ne_nil _ _) hrK hf hP hrX
      hsX hcX (hrep.subAny hcompwf hstepAny) hτ'wf hcc (hrep.validLifetimes hcompv htv)
      (hcont τ' hrep)
  obtain ⟨Ω_n, hstep₂, hrl₂, hmb₂⟩ :=
    fold_pass_drAfter_m576A (A := A) hrdead htwf htv hch hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁ hrr₁
      hpa₁ hK₁ hπX hrX₁ hαX hcompwf hcomp hrep
  exact ⟨Ω_n, hstep.trans hstep₂, hrl₂.trans hrl, by omega⟩

/-- **DR-RUN-P at an UNANCHORED fold-field container, from the fold's HEADER** (round m578A; the form the
    pass residue can feed): as `fold_pass_drRunF_m576A` in the pass's context `hideBase Γ γs`, the field
    type's NormBad-freeness derived from the fold's header's (`Env.foldPass_fieldType_not_normBad`: the
    existentials of a fold of the pass are not NormBad for a pass subject). -/
theorem fold_pass_drRunFH_m576A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hdvp : Env.DeadVisiblePinnedP A Ω)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value}
    (hAr : α₀ ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ α₀)
    (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs)
    {Q₀ P T' : PathElems} {e : PathElem} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {f X : Value}
    (hπ : π_b.projs = Q₀ ++ .field k :: (P ++ e :: T'))
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (hP : f.LoanSpineAlong false P) (hrX : Read f P X)
    (hK : ∀ y ∈ (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC.lifetimes,
      ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y)) :
    (∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
      Ω_n.openMbCount < Ω.openMbCount) ∨
      Env.DrRunLeftF_m576A D Δ (hideBase Γ γs) Ω root π_b Q₀ T n αs τs ηs none k f P X (e :: T') ℓ
        α₀ τ_p_0 τ_p w := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hfolds : (ηs, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hrK)
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
    hwf.toWellFormed.view_le_init (.base hl hrr)
  exact fold_pass_drRunF_m576A hinv hdvp hcur hget hrr hpa hπ hrK hf hP hrX
    fun _ _ hk' => Env.foldPass_fieldType_not_normBad hh hhw (hcons ▸ hinv.upWf) hγ_up hAr hnp haα
      hfolds hK hk'

end BorrowCheck.LLBCA

end
