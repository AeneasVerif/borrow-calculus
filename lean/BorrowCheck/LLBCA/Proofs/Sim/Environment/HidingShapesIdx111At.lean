module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesOpen
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.SubtypeAtLoanSet

@[expose] public section

/-! # Rewrites of a folded field asked at the actual loan set — the class (round m111C, A2a)

Proof-only. Round m109C's `Env.FoldFieldRewriteAt_m109C` and its congruences, moved here
unchanged from `HidingShapesAct109.lean` (round m111C, plan item A2a of `reports/bc3-wC-m109.md`)
so that the restricted step classes `Env.RealStepClass_m75D` (`HidingShapesRoundTrip.lean`) can
carry it as the constructor `rewriteAt`: a rewrite of a node of a current-frame folded field whose
LLBCα subtyping `N ≤ u` is asked at the actual loan set `Ω.loanSet` only (so that
Subtype-SharedLoan-Right, with its freshness premises, is a legal step of the pass). Every
`Env.FoldFieldRewrite` is one (`Env.FoldFieldRewrite.toAt_m109C`).

* `Subtype.write_spine_at_m109C`, `Value.WellFormed.replaceFoldedField_at_m109C`,
  `Subtype.congr_of_toBC_eq_at_m109C`: the three congruences with the leaf at one loan set;
* `Env.foldFieldRewrite_reorg_at_m109C`: the rewrite is a `Reorg-Subtype` with the same bundle
  (round m141A: these four moved unchanged to `Reorg/EndLifetimes/Cleanup/SubtypeAtLoanSet.lean`,
  upstream of the post-phase walk);
* `Env.FoldFieldRewriteAt_m109C`: `Env.FoldFieldRewrite` with the leaf at `Ω.loanSet`, with
  `reorg`, `realStep`, `keepsEC_of_reorg`, `keepsEC`. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- Proof-only (round m109C): **a rewrite of a node of a folded field, the subtyping asked at the
    actual loan set**: `Env.FoldFieldRewrite` with the leaf `N ≤ u` at `Ω.loanSet` instead of at
    every loan set. (Round m275B's `act_realized` clause is dropped, round m335A,
    `reports/bc3-wA-m335.md` R1.) -/
def Env.FoldFieldRewriteAt_m109C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (N u : Value)
    (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (P : PathElems) (f' : Value),
    i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P N ∧ Write vs[k] P u f' ∧
    Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P)
      Ω.loanSet N u ∧
    u.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    u.AllValidLifetimes (Env.hctx Γ Ω) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update i out

/-- Every `Env.FoldFieldRewrite` is an `Env.FoldFieldRewriteAt_m109C` (its leaf at every loan
    set gives it at `Ω.loanSet`). -/
theorem Env.FoldFieldRewrite.toAt_m109C {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω') :
    Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hcur, hget, hQ, hrK, hwK,
    hP, hrN, hwP, hleaf, hxwf, hxal, hre, hΩ⟩ := h
  exact ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hcur, hget, hQ, hrK, hwK,
    hP, hrN, hwP, hleaf _, hxwf, hxal, hre, hΩ⟩

/-- **`Env.FoldFieldRewrite.reorg` for the rewrites with the leaf at the actual loan set**
    (`Env.foldFieldRewrite_reorg_at_m109C`), under the same side conditions. -/
theorem Env.FoldFieldRewriteAt_m109C.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N u : Value} {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles)
    (h : Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω')
    (hanc : ∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa)) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, hQ, hrK, hwK,
    hP, hrN, hwP, hleaf, hxwf, hxal, hre, rfl⟩ := h
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  exact Env.foldFieldRewrite_reorg_at_m109C hwf hhw hacyc hcc hk hget hQ hrK hwK
    (Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ) hP hrN hwP hleaf hxwf hxal
    (fun _ => hanc) hre

/-- **`Env.FoldFieldRewrite.realStep_m68D` for the rewrites with the leaf at the actual loan
    set**: given its `Reorg` bundle and that it keeps the unreserved loans of the node, the
    rewrite is a REAL step. -/
theorem Env.FoldFieldRewriteAt_m109C.realStep {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (hs : Env.RealState_m68D D Δ Γ Ω)
    (h : Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω')
    (hre : Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors)
    (hkept : N.ResKept u) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  obtain ⟨-, hhw, -, -, horc, hLL, hPL, hup⟩ := hs
  obtain ⟨hreorg, hwf', hacyc', hcc', hto, hb, hhid, hanc⟩ := hre
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hcur, hget, hQ, hrK, hwK,
    -, hrN, hwP, -, -, -, -, rfl⟩ := h
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) u out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll hkept
  have hf := Env.RetargetFacts.updateCur hhw horc hget hcur hb hhid
    (hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)) hres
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
        rw [hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)]
        exact hup.2.1 c hc β hle x root (List.mem_of_getElem? hget))
  obtain ⟨hLL', hPL'⟩ := Env.landingHS_of_outer_eq_m68D hwf'.toWellFormed hf.hiddenWf hup' hlen
    houtB hhid hanc hLL hPL
  exact ⟨hreorg, ⟨hwf', hf.hiddenWf, hacyc', hcc', hf.orc, hLL', hPL', hup'⟩,
    ⟨hto, hhid, hanc, hout, rfl⟩⟩

/-- **`CurHiddenPinned2V` across a one-binding write keeping live mutable borrows**: every live
    mutable borrow of the written node `u` comes from one of the replaced node `N` with the same
    loan id and view; the borrow off/above the write path keeps its header by `Write.mutBorrow_fwd_tuD`;
    `Subtype.pinOriginW` + `borrowUnique` then transport `CurHiddenPinned2V` (as in
    `RetargetedBindings.curHiddenPinned2V_res`). -/
theorem Env.RetargetFacts.curHiddenPinned2V_of_writeMb {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {x : String} {root out N u : Value} {Pw : PathElems}
    (hf : Env.RetargetFacts D Δ Γ Ω (Ω.update i out))
    (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hrw : Read root Pw N) (hww : Write root Pw u out)
    (hmb : ∀ (R : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      Read u R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
      ∃ R' w, Read N R' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) :
    Env.CurHiddenPinned2V Γ (Ω.update i out) := by
  have hcons : Env.consAnonList [] Ω = Ω := Env.consAnonList_nil Ω
  have hwal : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hp2V₀ : Env.CurHiddenPinned2V Γ Ω := hcons ▸ hinv.curHiddenPinned2V
  have hlen : (Ω.update i out).curFrame.bindings.length = Ω.curFrame.bindings.length := hf.curLen
  have hrest : ∀ j, j ≠ i → (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj => by
    rw [Env.bindings_update Ω i out hget]
    exact List.getElem?_set_ne (Ne.symm hj)
  have hrev := Write.reverse_tuD hww hrw
  refine hp2V₀.transport ?_ (fun a ha => hf.hidden ▸ ha)
    (Env.prot_congr rfl hf.hidden.symm hf.bindings.anchors_eq.symm).subset
  rintro ⟨pos, P'⟩ ℓ α₀ a τ_p_0 τ_p w' hr hnotcur ⟨x', root', hb', hal'⟩ ha'
  have hrd : Read root' P' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
    cases hr with
    | base hl hrd =>
        have hlk : (Ω.update i out).lookup pos = some root' := by simp [Env.lookup, hb']
        rw [Option.some.inj (hl.symm.trans hlk)] at hrd
        exact hrd
  obtain ⟨⟨b₀, v⟩, hsb, hb, -, hsub, -, -, -⟩ :=
    List.Forall₂.exists_of_getElem?_right hf.bindings.forall₂ hb'
  simp only at hb
  subst hb
  have hvl : v.VmlLive (Env.hctx Γ Ω) :=
    VmlLive.of_allValidLifetimes (hwal.allLive _ (List.mem_of_getElem? hsb))
  have hc : Ω.chain a = (Ω.update i out).chain a :=
    Env.chain_congr hf.hidden.symm hf.bindings.anchors_eq.symm a
  obtain ⟨P₁, w₁, hrP₁⟩ : ∃ P₁ w₁, Read v P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₁) := by
    by_cases hpos : pos = i
    · subst hpos
      have hroot : v = root := by
        rw [hget] at hsb
        exact (Prod.mk.inj (Option.some.inj hsb)).2.symm
      have hout' : root' = out := by
        rw [Env.bindings_update Ω pos out hget,
          List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb'
        exact (Prod.mk.inj (Option.some.inj hb')).2.symm
      subst hroot hout'
      by_cases hpre : Pw <+: P'
      · obtain ⟨R, rfl⟩ := hpre
        obtain ⟨R', w₁, hrN'⟩ := hmb R ℓ α₀ a τ_p_0 τ_p w' (Read.down_m18 hww.readback hrd)
        exact ⟨Pw ++ R', w₁, hrw.append hrN'⟩
      · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hrev hrd hpre
        rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
        · exact ⟨P', w', hrn'⟩
        · obtain ⟨w₁, rfl⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
          exact ⟨P', w₁, hrn'⟩
    · rw [hrest pos hpos, hsb] at hb'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      exact ⟨P', w', hrd⟩
  obtain ⟨P₂, α₁, τ₁, w₂, hrP₂, hpP₂, hrl⟩ :=
    (hsub.pinOriginW (fun η => η = a ∨ η ∈ (Ω.update i out).chain a) hvl).2
      P' ℓ α₀ (some a) τ_p_0 τ_p w' hrd
      (fun Q₁ e Q₂ u' hP hu hb => hal' Q₁ e Q₂ u' hP hu hb.1)
  have hkeep := hf.bindings.keep_of_resKept hinv hf.res pos _ v root' hsb hb'
  have hpin₂ : Ω.PinnablePath a ⟨pos, P₂⟩ := by
    refine ⟨x', v, hsb, fun Q₁ e Q₂ u' hP hu hblk => ?_⟩
    rw [hc] at hblk
    by_cases hid : u'.resLoanId = none
    · exact hpP₂ Q₁ e Q₂ u' hP hu ⟨hblk, hid⟩
    · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hid
      obtain ⟨R₁, e', R₂, u'', hR, hu', hr'⟩ := hrl r ⟨Q₁, e, Q₂, u', hP, hu, hr⟩
      exact hkeep r Q₁ R₁ u' u'' hu (Value.resLoanFlag_of_pinBlocks hr hblk) hu'
        (Value.resLoanFlag_of_not_pinBlocks hr' (hal' R₁ e' R₂ u'' hR hu'))
  have hr₁ : EnvRead Ω ⟨pos, P₁⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₁) :=
    .base (by simp [Env.lookup, hsb]) hrP₁
  have hr₂ : EnvRead Ω ⟨pos, P₂⟩ (.mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w₂) :=
    .base (by simp [Env.lookup, hsb]) hrP₂
  have hpath := hwal.toWellFormed.borrowUnique hr₁ hr₂ rfl rfl
  have hPeq : P₁ = P₂ := (congrArg Path.projs hpath).symm
  subst hPeq
  have hcur₀ : ¬ Ω.OutsideCurFrame ⟨pos, P₁⟩ := by
    intro hout
    apply hnotcur
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [hlen]
  cases EnvRead.det hr₁ hr₂
  exact ⟨⟨pos, P₁⟩, ℓ, α₀, τ_p_0, τ_p, w₁, hr₁, hcur₀, hpin₂⟩

/-- **`Env.FoldFieldRewrite.keepsEC_of_reorg_m75D` for the rewrites with the leaf at the actual
    loan set**: with its `Reorg` bundle, the rewrite keeps the EC `sim_inv`, given
    `fks_view_all` of the target. -/
theorem Env.FoldFieldRewriteAt_m109C.keepsEC_of_reorg {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N u : Value} {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω')
    (hre : Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors)
    (hkept : N.ResKept u)
    (hmb : ∀ (R : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      Read u R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
      ∃ R' w, Read N R' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨hr, hs', hrel⟩ := h.realStep hs hre hkept
  obtain ⟨-, -, -, -, -, hb, hhid, hancEq⟩ := hre
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hcur, hget, hQ, hrK, hwK,
    -, hrN, hwP, -, -, -, -, rfl⟩ := h
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) u out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll hkept
  have hf := Env.RetargetFacts.updateCur hs.2.1 hs.2.2.2.2.1 hget hcur hb hhid
    (hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)) hres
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
    (fun _ => hf.curHiddenPinned2V_of_writeMb hno hget hrAll hwAll hmb)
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
  · /- round m252B: `outer_unexposed` (a current-frame step: the outer bindings and the anchor
       pairs are kept) -/
    rw [hc]
    exact (show Env.MembersUnexposed_m210C D Γ Ω by simpa only [hc] using hI.outerUnexposed)
      |>.of_outerSub_m248B (fun j hj => ⟨hlen ▸ hj, hout j (hlen ▸ hj)⟩)
        (Env.memLfts_m210C_subset_m244B subset_rfl subset_rfl hA)
  · /- round m352A: `outer_nf_syn` (a current-frame step: the outer bindings, the hidden
       lifetimes and the anchor pairs are kept) -/
    rw [hc]
    exact (show Env.OuterNFSyn_m349I Γ Ω by simpa only [hc] using hI.outerNFSyn).of_outerSame
      hlen hout hH hA
  · /- round m364A: `outer_mb_syn` (a current-frame step: the outer bindings, the hidden
       lifetimes and the anchor pairs are kept) -/
    rw [hc]
    exact (show Env.OuterMbSyn_m353I Γ Ω by simpa only [hc] using hI.outerMbSyn).of_outerSame
      hlen hout hH hA
  · /- round m418B: `rb_hidden_eq` (the step is a retargeting, `RetargetedBindings.rbHiddenEq_m418B`) -/
    rw [hc]
    exact hb.rbHiddenEq_m418B (by simpa only [hc] using hI.rbHiddenEq)

/-- `Env.FoldFieldRewriteAt_m109C.keepsEC_of_reorg` under
    `Env.FoldFieldRewriteAt_m109C.reorg`'s side conditions. -/
theorem Env.FoldFieldRewriteAt_m109C.keepsEC {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω')
    (hanc : ∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa))
    (hkept : N.ResKept u)
    (hmb : ∀ (R : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      Read u R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
      ∃ R' w, Read N R' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' :=
  have hs := hI.realState_m68D
  h.keepsEC_of_reorg hI (h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hanc) hkept hmb hfva

end BorrowCheck.LLBCA

end
