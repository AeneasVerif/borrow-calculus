module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx111At
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRider119

@[expose] public section

/-! # V1-R1: the REAL step at an activated site — a toBC-preserving node rewrite (round m375B)

Proof-only. Port of `Tests/M363IRowScratch.lean` (investigator m363I, `reports/bc3-wI-m363.md`
cp. 3; attacker m365C, `reports/bc3-wC-m365.md`: ADOPT). Until V1 every REAL step class
(`Env.RealStepClass_m75D`) rewrites a node of a FOLD field. An activated node (ARL / ARB) is
BC-invisible below its header (its view is its stored header), so a write in its content is a
rewrite of the node with `toBC` kept. One generic class covers every activated site, visible (no
fold above: KOA) or in a fold field:

* `Env.ToBCRewriteAt_m363I N₀ u₀`: a current-frame named binding, a folded-spine path `Q` to an
  outer node `N` (the activated node), `N ↦ u` with `u.toBC = N.toBC`, `N ≤ u` (LLBCα, at `N`'s
  index and `Ω.loanSet`), `u` well formed and valid, the change being the inner node `N₀ ↦ u₀` at
  a folded-spine path `P` of `N`; `Ω' = Ω.update i out`. **Statement changes vs the scratch**
  (round m375B): (i) node-in-node form — m363I's class rewrote the whole activated node and its
  riders would sit at it; the riders the keep theorem reads (`Value.MbFoldBackLeK_m126D`: a
  borrow of the new node is one of the old node with its content's typings transported) FAIL at
  an activated node for the borrows strictly above the changed node inside the content (their
  content changes: e.g. a `⊥` wrap below them), while round m119D's F‴ₕ transport handles exactly
  those as pinnable strict ancestors when the rewritten node is the inner one; so the riders sit
  at `N₀ ↦ u₀`, as for `Env.FoldFieldRewriteAt_m109C` (fold `K` / field path `k :: P`). (ii) one
  more conjunct: the mutable borrows of `N₀` sit at non-visible positions
  (`¬ root.VisibleAlong ((Q ++ P) ++ R)`): F‴ₕ quantifies over the non-visible borrows and the
  rider maps a borrow of `u₀` to one of `N₀`, so its transport needs it (the fold-field classes
  get it from the fold); it holds in every activated content (`Value.contentNotVisible_arl_m375B`,
  `Value.contentNotVisible_arb_m375B`), visible ARL / ARB included (KOA).
* `Env.ToBCRewriteAt_m363I.reorg`: its `Reorg` bundle (the second half of
  `Env.foldFieldRewrite_reorg_at_m109C`: `Subtype.congr_of_toBC_eq_at_m109C` along `Q`, then
  `RetargetedBindings.updateNamed`).
* `Env.ToBCRewriteAt_m363I.realStep`, `.keepsEC_of_reorg`, `.keepsEC`: the REAL-step facts, with
  the proofs of `Env.FoldFieldRewriteAt_m109C.realStep` / `.keepsEC_of_reorg` (they read only the
  bundle, `root.ResKept out`, the current-frame update and `out.toBC = root.toBC`).
* `Subtype.arlContent_m363I`, `Subtype.arbContent_m363I`: the LLBCα content congruences with the
  header kept.
* `Env.actContentRewrite_m363I` (ARL), `Env.actContentRewriteB_m375B` (ARB twin): a node change
  `N₀ ↦ u₀` at a loan-spine path of an activated node's content, with the content re-checked at
  the header's target, IS such a rewrite (with `N` / `u` the whole activated node).

F‴ₕ and the variable payloads across the class are in `ToBCRewriteKeep375.lean` (downstream of
`HidingShapesKeepHid119.lean`); the class constructor `Env.RealStepClass_m75D.toBCRewrite` is in
`HidingShapesRoundTrip.lean`. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (m363I, V1-R1; node-in-node form, round m375B): **a toBC-preserving rewrite** of a
    current-frame named binding: at the folded-spine path `Q` an outer node `N` (the activated
    node) is rewritten to `u` with `u.toBC = N.toBC`, `N ≤ u` (LLBCα, at `N`'s index and
    `Ω.loanSet`), `u` well formed and valid; the change is the inner node `N₀ ↦ u₀` at the
    folded-spine path `P` of `N` (the riders of the class sit at the inner node, as for
    `Env.FoldFieldRewriteAt_m109C`), whose mutable borrows are at non-visible positions. -/
def Env.ToBCRewriteAt_m363I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (N₀ u₀ : Value)
    (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (N u : Value) (P : PathElems),
    i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q N ∧ Write root Q u out ∧
    N.FoldedSpineAlong P ∧ Read N P N₀ ∧ Write N P u₀ u ∧ u.toBC = N.toBC ∧
    (∀ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), Read N₀ R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        ¬ root.VisibleAlong ((Q ++ P) ++ R)) ∧
    Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet N u ∧
    u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    u.AllValidLifetimes (Env.hctx Γ Ω) ∧
    Ω' = Ω.update i out

/-- **The `Reorg` bundle of a toBC-preserving node rewrite** (proved): a `Reorg-Subtype` keeping
    well-formedness, acyclicity, closed cycles, `toBC`, the retargeted bindings, the hidden
    lifetimes and the anchors — the same bundle `Env.FoldFieldRewriteAt_m109C.reorg` gives. -/
theorem Env.ToBCRewriteAt_m363I.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx} {N₀ u₀ : Value}
    {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles)
    (h : Env.ToBCRewriteAt_m363I D Δ Γ N₀ u₀ Ω Ω')
    (hanc₀ : ∀ {Γa : BC.LftCtx},
      (N₀.AnchorsDead Γa → u₀.AnchorsDead Γa) ∧
        (N₀.AnchorsContained Γa → u₀.AnchorsContained Γa)) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, x, root, out, Q, N, u, P, -, hget, hQ, hrN, hwN, -, hrP, hwP, hto, -, hleaf, hxwf,
    hxal, rfl⟩ := h
  have hanc : ∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa) :=
    fun {_} => hwP.anchors_of_anchors hrP hanc₀
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m109C hD Q hQ hrN hwN hto hwfRoot.to_allowDead
      hrootRead.loanSet_subset hleaf
  have hwfOut := hwN.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hxwf
  have halOut := halRoot.write hwN hxal
  obtain ⟨hmbOut, hsbOut⟩ := hs.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwN.anchors_of_anchors hrN hanc))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwN.toBC_congr hrN hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs, Env.toBC_update_of_toBC hl (hwN.toBC_congr hrN hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- **A toBC-preserving node rewrite is a REAL step** (`Env.FoldFieldRewriteAt_m109C.realStep`'s
    proof): given its `Reorg` bundle and that it keeps the unreserved loans of the node. -/
theorem Env.ToBCRewriteAt_m363I.realStep {Δ : TyVarCtx} {Γ : BC.LftCtx} {N₀ u₀ : Value}
    {Ω Ω' : Env} (hs : Env.RealState_m68D D Δ Γ Ω)
    (h : Env.ToBCRewriteAt_m363I D Δ Γ N₀ u₀ Ω Ω')
    (hre : Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors)
    (hkept : N₀.ResKept u₀) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  obtain ⟨-, hhw, -, -, horc, hLL, hPL, hup⟩ := hs
  obtain ⟨hreorg, hwf', hacyc', hcc', hto, hb, hhid, hanc⟩ := hre
  obtain ⟨i, x, root, out, Q, N, u, P, hcur, hget, -, hrN, hwN, -, hrP, hwP, htoN, -, -, -, -,
    rfl⟩ := h
  have hres : root.ResKept out :=
    Write.resKept_of_kept hwN hrN (Write.resKept_of_kept hwP hrP hkept)
  have hf := Env.RetargetFacts.updateCur hhw horc hget hcur hb hhid (hwN.toBC_congr hrN htoN) hres
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have hlen : (Ω.update i out).curFrame.bindings.length = Ω.curFrame.bindings.length :=
    Env.curFrame_bindings_length_update Ω i out
  have houtB : ∀ j, Ω.curFrame.bindings.length ≤ j →
      (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj =>
    Env.update_rest hget out j (by omega)
  have hup' : Env.UpWf Γ (Ω.update i out) :=
    hup.update (fun c hc => by rw [hhid]; exact List.mem_toFinset.mp (hup.1 c hc).1)
      (fun p hp => by rw [hanc] at hp; exact hp)
      (fun x' old hg c hc β hle => by
        rw [hget] at hg
        cases hg
        rw [hwN.toBC_congr hrN htoN]
        exact hup.2.1 c hc β hle x root (List.mem_of_getElem? hget))
  obtain ⟨hLL', hPL'⟩ := Env.landingHS_of_outer_eq_m68D hwf'.toWellFormed hf.hiddenWf hup' hlen
    houtB hhid hanc hLL hPL
  exact ⟨hreorg, ⟨hwf', hf.hiddenWf, hacyc', hcc', hf.orc, hLL', hPL', hup'⟩,
    ⟨hto, hhid, hanc, hout, rfl⟩⟩

/-- **With its `Reorg` bundle, a toBC-preserving node rewrite keeps the EC `sim_inv`, given
    `fks_view_all` of the target** (`Env.FoldFieldRewriteAt_m109C.keepsEC_of_reorg`'s proof: a
    current-frame step keeping the outer bindings, the hidden lifetimes and the anchor pairs). -/
theorem Env.ToBCRewriteAt_m363I.keepsEC_of_reorg {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N₀ u₀ : Value} {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.ToBCRewriteAt_m363I D Δ Γ N₀ u₀ Ω Ω')
    (hre : Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors)
    (hkept : N₀.ResKept u₀)
    (hmb : ∀ (R : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      Read u₀ R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
      ∃ R' w, Read N₀ R' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨hr, hs', hrel⟩ := h.realStep hs hre hkept
  obtain ⟨-, -, -, -, -, hb, hhid, hancEq⟩ := hre
  obtain ⟨i, x, root, out, Q, N, u, P, hcur, hget, -, hrN, hwN, -, hrP, hwP, htoN, -, -, -, -,
    rfl⟩ := h
  have hres : root.ResKept out :=
    Write.resKept_of_kept hwN hrN (Write.resKept_of_kept hwP hrP hkept)
  have hf := Env.RetargetFacts.updateCur hs.2.1 hs.2.2.2.2.1 hget hcur hb hhid
    (hwN.toBC_congr hrN htoN) hres
  have hrest : ∀ j, j ≠ i → (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj => by
    rw [Env.bindings_update Ω i out hget]
    exact List.getElem?_set_ne (Ne.symm hj)
  have hlen : (Ω.update i out).curFrame.bindings.length = Ω.curFrame.bindings.length :=
    Env.curFrame_bindings_length_update Ω i out
  have hc : ∀ E : Env, Env.consAnonList [] E = E := Env.consAnonList_nil
  have hno : Env.SimInvariantNoP3 D Δ Γ [] Ω :=
    ⟨hI.core, hI.closedCycles, hI.borrowDepAcyclic, hI.hiddenWf, hI.hiddenPinned, hI.pinnedLinks,
      hI.frozenKillSteps, hI.outerRevealedCovered, hI.anchorsContained, hI.varFrozen,
      hI.hiddenPinned2, hI.anchorsAcyclic, hI.frozenKillSteps2, hI.pmbAnchorsHidden,
      hI.phiFoldExists, hI.outerProtForms, hI.frozenKillStepsRef, hI.hiddenWfHeld,
      hI.upWf, hI.curHiddenPinned2V, hI.heldHiddenPinned2V⟩
  have hno' := hf.simInvariantKeptNoP3 hno hrest (fun _ => False)
    (fun π' ℓ α₀ α τ_p_0 τ_p w' hpos _ hout _ _ => by
      have h1 : (Ω.update i out).curFrame.bindings.length ≤ π'.pos := hout
      rw [hlen, hpos] at h1
      exact absurd h1 (by omega))
    (fun hle => absurd hcur (by omega))
    (fun _ => hf.curHiddenPinned2V_of_writeMb hno hget (hrN.append hrP) (Write.append hrN hwP hwN) hmb)
  have hout : ∀ j, Ω.curFrame.bindings.length ≤ j →
      (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj => hrest j (by omega)
  have hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
  have hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [hancEq]
  have hk1 : Env.OuterProtKillForms D Δ Γ Ω := by simpa only [hc] using hI.outerProtKillForms
  have hk2 : Env.FksViewKillProt D Δ Γ Ω := by simpa only [hc] using hI.fksViewKillProt
  have hk3 : Env.OuterProtKillFormsH_m281I D Δ Γ Ω := by
    simpa only [hc] using hI.outerProtKillFormsH
  refine ⟨hr, ⟨hno'.core, hno'.closedCycles, hno'.borrowDepAcyclic, hno'.hiddenWf,
    hno'.hiddenPinned, hno'.pinnedLinks, hno'.frozenKillSteps, hno'.outerRevealedCovered,
    hno'.anchorsContained, hno'.varFrozen, hno'.hiddenPinned2, hno'.anchorsAcyclic,
    hno'.frozenKillSteps2, hno'.pmbAnchorsHidden, hno'.phiFoldExists, hno'.outerProtForms,
    hno'.frozenKillStepsRef, hno'.hiddenWfHeld, ?_, ?_, ?_, ?_, ?_,
    Env.HeldLoansLandedHS_m65D.nil D Γ _,
    (fun _ _ _ _ _ _ _ _ _ _ _ hk => by simp at hk), ?_, ?_, ?_, ?_, ?_,
    hno'.upWf, hno'.curHiddenPinned2V, Env.HeldHiddenPinned2V.nil Γ _⟩, hrel⟩
  · rw [hc]
    exact hs'.2.2.2.2.2.2.1
  · rw [hc]
    exact hs'.2.2.2.2.2.1
  · rw [hc]
    exact hk1.of_outerSame hlen hout hH hA
  · rw [hc]
    exact hk2.of_outerSame hlen hout hH hA
  · rw [hc]
    exact hk3.of_outerSame hlen hout hH hA
  · rw [hc]
    exact hfva
  · /- `outer_unexposed` (a current-frame step: the outer bindings and the anchor pairs are
       kept) -/
    rw [hc]
    exact (show Env.MembersUnexposed_m210C D Γ Ω by simpa only [hc] using hI.outerUnexposed)
      |>.of_outerSub_m248B (fun j hj => ⟨hlen ▸ hj, hout j (hlen ▸ hj)⟩)
        (Env.memLfts_m210C_subset_m244B subset_rfl subset_rfl hA)
  · /- `outer_nf_syn` (a current-frame step: the outer bindings, the hidden lifetimes and the
       anchor pairs are kept) -/
    rw [hc]
    exact (show Env.OuterNFSyn_m349I Γ Ω by simpa only [hc] using hI.outerNFSyn).of_outerSame
      hlen hout hH hA
  · /- `outer_mb_syn` (a current-frame step: the outer bindings, the hidden lifetimes and the
       anchor pairs are kept) -/
    rw [hc]
    exact (show Env.OuterMbSyn_m353I Γ Ω by simpa only [hc] using hI.outerMbSyn).of_outerSame
      hlen hout hH hA
  · /- round m418B: `rb_hidden_eq` (the step is a retargeting, `RetargetedBindings.rbHiddenEq_m418B`) -/
    rw [hc]
    exact hb.rbHiddenEq_m418B (by simpa only [hc] using hI.rbHiddenEq)

/-- `Env.ToBCRewriteAt_m363I.keepsEC_of_reorg` under `Env.ToBCRewriteAt_m363I.reorg`'s side
    conditions. -/
theorem Env.ToBCRewriteAt_m363I.keepsEC {Δ : TyVarCtx} {Γ : BC.LftCtx} {N₀ u₀ : Value}
    {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.ToBCRewriteAt_m363I D Δ Γ N₀ u₀ Ω Ω')
    (hanc : ∀ {Γa : BC.LftCtx},
      (N₀.AnchorsDead Γa → u₀.AnchorsDead Γa) ∧ (N₀.AnchorsContained Γa → u₀.AnchorsContained Γa))
    (hkept : N₀.ResKept u₀)
    (hmb : ∀ (R : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      Read u₀ R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
      ∃ R' w, Read N₀ R' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' :=
  have hs := hI.realState_m68D
  h.keepsEC_of_reorg hI (h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hanc) hkept hmb hfva

/-! ## Activated nodes: the content congruences and the lift of a content change -/

/-- **The content of an activated reserved loan is never visible** (`Value.VisibleAlong` does
    not enter an ARL). -/
theorem Value.contentNotVisible_arl_m375B {root : Value} {Q : PathElems} {α β : Option Lifetime}
    {τp τc τf : BC.Ty} {c : Value}
    (hrA : Read root Q (.activatedResLoan α τp τc β τf c)) (T : PathElems) :
    ¬ root.VisibleAlong (Q ++ .loan :: T) := by
  intro hv
  have h2 := ((Read.visibleAlong_append hrA (.loan :: T)).mp hv).2
  simp [Value.VisibleAlong] at h2

/-- **The content of an activated reserved borrow is never visible** (the ARB twin). -/
theorem Value.contentNotVisible_arb_m375B {root : Value} {Q : PathElems} {α β : Option Lifetime}
    {τp τf : BC.Ty} {c : Value}
    (hrA : Read root Q (.activatedResBorrow α τp β τf c)) (T : PathElems) :
    ¬ root.VisibleAlong (Q ++ .loan :: T) := by
  intro hv
  have h2 := ((Read.visibleAlong_append hrA (.loan :: T)).mp hv).2
  simp [Value.VisibleAlong] at h2

/-- The ARL content congruence with the header kept (LLBCα Subtype-ActivatedReservedLoan with a
    reflexive header step). -/
theorem Subtype.arlContent_m363I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {α β : Option Lifetime} {τp τc τf : BC.Ty} {c c' : Value}
    (hdead : BC.LftDead Γ α) (hc : Subtype D Δ Γ Α Λ c c')
    (hre : BC.Subtype D Δ.toBC Γ Α c'.toBC (.mutLoan β τf)) :
    Subtype D Δ Γ Α Λ (.activatedResLoan α τp τc β τf c) (.activatedResLoan α τp τc β τf c') :=
  .activatedResLoan rfl rfl .refl hdead hc hre

/-- The ARB content congruence with the header kept. -/
theorem Subtype.arbContent_m363I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {α β : Option Lifetime} {τp τf : BC.Ty} {c c' : Value}
    (hc : Subtype D Δ Γ Α Λ c c')
    (hre : BC.Subtype D Δ.toBC Γ Α c'.toBC (.mutBorrow β τf τp)) :
    Subtype D Δ Γ Α Λ (.activatedResBorrow α τp β τf c) (.activatedResBorrow α τp β τf c') :=
  .activatedResBorrow rfl rfl .refl hc hre

/-- **A node change inside an ARL's content is a toBC-preserving rewrite** (proved; the outer
    node is the ARL, the inner node `N₀`):
    at a current-frame named binding, an ARL read at the folded-spine path `Q` (visible or inside
    folds), a loan-spine path `P` of its content to `N₀` (crossing no activated node: the ARL is
    the innermost site), `N₀ ≤ u₀` at the content's index and `Ω.loanSet`, `u₀` well formed and
    valid there, and the new content re-checked against the header's target `mut_loan β τ_f` at
    the node's index. -/
theorem Env.actContentRewrite_m363I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q P : PathElems} {α β : Option Lifetime} {τp τc τf : BC.Ty} {c c' N₀ u₀ : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hrA : Read root Q (.activatedResLoan α τp τc β τf c))
    (hP : c.LoanSpineAlong false P) (hrN : Read c P N₀) (hwP : Write c P u₀ c')
    (hleaf : Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) Ω.loanSet N₀ u₀)
    (hxwf : u₀.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P))
    (hxal : u₀.AllValidLifetimes (Env.hctx Γ Ω))
    (hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
      (.mutLoan β τf)) :
    ∃ out, Write root Q (.activatedResLoan α τp τc β τf c') out ∧
      Env.ToBCRewriteAt_m363I D Δ Γ N₀ u₀ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfA := Value.WellFormed.read_at_spine hrA (hwf.bindingsWf _ hmem) hQ
  have halA : (Value.activatedResLoan α τp τc β τf c).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx hrootRead).read hrA
  unfold Value.WellFormed at hwfA
  obtain ⟨hdead, hty, hwfc, -⟩ := hwfA
  have hAR : EnvRead Ω ⟨i, Q⟩ (.activatedResLoan α τp τc β τf c) := EnvRead.base (π := ⟨i, Q⟩) hl hrA
  have hrc : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c :=
    EnvRead.append hAR (Read.cons_iff.mpr ⟨c, by simp [Value.childAt], .base rfl rfl⟩)
  have hHLc : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrc.hidden_subset η hη))
  have hsubc : Subtype D Δ Γh ΑK Ω.loanSet c c' :=
    Subtype.write_spine_at_m109C hD P hP (fun h => by cases h) hwfc hrN hwP hrc.loanSet_subset
      hleaf
  have hwfc' : c'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwfc (hwfc.subtype (hHL := hHLc) hD hsubc) hxwf
  obtain ⟨hva, hvβ, hvc, hvp, hvcc, hvf⟩ := halA
  have halc' : c'.AllValidLifetimes Γh := hvc.write hwP hxal
  obtain ⟨out, hwA⟩ := read_write_exists hrA (.activatedResLoan α τp τc β τf c')
  refine ⟨out, hwA, i, x, root, out, Q, _, _, .loan :: P, hcur, hget, hQ, hrA, hwA,
    hP.foldedSpine P, Read.cons_iff.mpr ⟨c, by simp [Value.childAt], hrN⟩,
    .activatedResLoan rfl rfl rfl hwP, by simp [Value.toBC],
    fun R _ _ _ _ _ _ _ => by
      rw [List.append_assoc, List.cons_append]
      exact Value.contentNotVisible_arl_m375B hrA _,
    Subtype.arlContent_m363I hdead hsubc hre, ?_, ?_, rfl⟩
  · unfold Value.WellFormed
    exact ⟨hdead, hty, hwfc', hre⟩
  · unfold Value.AllValidLifetimes
    exact ⟨hva, hvβ, halc', hvp, hvcc, hvf⟩

/-- **A node change inside an ARB's content is a toBC-preserving rewrite** (proved; the outer
    node is the ARB;
    the ARB twin of `Env.actContentRewrite_m363I`): the new content re-checked against the
    header's target `&β mut (τ_f | τ_p)` at the node's index. -/
theorem Env.actContentRewriteB_m375B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q P : PathElems} {α β : Option Lifetime} {τp τf : BC.Ty} {c c' N₀ u₀ : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hrA : Read root Q (.activatedResBorrow α τp β τf c))
    (hP : c.LoanSpineAlong false P) (hrN : Read c P N₀) (hwP : Write c P u₀ c')
    (hleaf : Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) Ω.loanSet N₀ u₀)
    (hxwf : u₀.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P))
    (hxal : u₀.AllValidLifetimes (Env.hctx Γ Ω))
    (hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
      (.mutBorrow β τf τp)) :
    ∃ out, Write root Q (.activatedResBorrow α τp β τf c') out ∧
      Env.ToBCRewriteAt_m363I D Δ Γ N₀ u₀ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfA := Value.WellFormed.read_at_spine hrA (hwf.bindingsWf _ hmem) hQ
  have halA : (Value.activatedResBorrow α τp β τf c).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx hrootRead).read hrA
  unfold Value.WellFormed at hwfA
  obtain ⟨hty, hwfc, -⟩ := hwfA
  have hAR : EnvRead Ω ⟨i, Q⟩ (.activatedResBorrow α τp β τf c) := EnvRead.base (π := ⟨i, Q⟩) hl hrA
  have hrc : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c :=
    EnvRead.append hAR (Read.cons_iff.mpr ⟨c, by simp [Value.childAt], .base rfl rfl⟩)
  have hHLc : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrc.hidden_subset η hη))
  have hsubc : Subtype D Δ Γh ΑK Ω.loanSet c c' :=
    Subtype.write_spine_at_m109C hD P hP (fun h => by cases h) hwfc hrN hwP hrc.loanSet_subset
      hleaf
  have hwfc' : c'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwfc (hwfc.subtype (hHL := hHLc) hD hsubc) hxwf
  obtain ⟨hva, hvβ, hvc, hvp, hvf⟩ := halA
  have halc' : c'.AllValidLifetimes Γh := hvc.write hwP hxal
  obtain ⟨out, hwA⟩ := read_write_exists hrA (.activatedResBorrow α τp β τf c')
  refine ⟨out, hwA, i, x, root, out, Q, _, _, .loan :: P, hcur, hget, hQ, hrA, hwA,
    hP.foldedSpine P, Read.cons_iff.mpr ⟨c, by simp [Value.childAt], hrN⟩,
    .activatedResBorrow rfl rfl rfl hwP, by simp [Value.toBC],
    fun R _ _ _ _ _ _ _ => by
      rw [List.append_assoc, List.cons_append]
      exact Value.contentNotVisible_arb_m375B hrA _,
    Subtype.arbContent_m363I hsubc hre, ?_, ?_, rfl⟩
  · unfold Value.WellFormed
    exact ⟨hty, hwfc', hre⟩
  · unfold Value.AllValidLifetimes
    exact ⟨hva, hvβ, halc', hvp, hvf⟩

end BorrowCheck.LLBCA

end
