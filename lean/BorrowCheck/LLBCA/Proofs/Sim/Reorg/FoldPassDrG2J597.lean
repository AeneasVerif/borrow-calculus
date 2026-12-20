module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassDrJ592
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassHideNorm580

/-!
# DR-RUN-G2 as a pass run: the E2 chain to a step with progress, ⊥-wrap or NORM terminal (round m597A)

`reports/bc3-wA-m597.md`; chain `Env.DrChainG2_m595A` (`EndLifetimes/DrFold585.lean`, round m595A,
with round m597A's `foldNorm` leaf); DR-RUN-C of `reports/bc3-wI-m594.md`.

The structural E2 chain (multi-hop / two-path / RL(true) / node-step levels) is run level by level
by the existing count-keeping re-choices (ACT: kind 15 / kind 9 at the component; FOLD: ActNRAISE /
P-RELAX at depth with P-RELAX's header data), each level's premises PROVED from the chain
(`Value.compRaise_m595A` with `BC.NodeStep_m595A.toAny`, `Env.drG2FoldData_m595A`,
`Env.DrChainG2_m595A.actNodeRecheck_m595A`) — the `DrChainG2 → DrChainJ` conversion of m595A's
recipe, done at the pass level so that the leaf can be decided at the state:
* `actLeaf`, `M` forgettable (NF-M): the activated (R) `⊥`-wrap of `M` (re-check
  `Value.SLPathRX_m585.recheckBot_m595A`, the Dead-Right leaf at the dead `t_M`) — `mb ↓`;
* `actLeaf`, NF-M failing: **ActNORM** of `M` (re-check `Value.SLPathRX_m585.recheck_m595A` with the
  normed `M`, whose index-free leaf `normMB M ≤ t_M` at `∅` is the datum's) — `M` normed, invisible,
  pinnable;
* `foldLeaf`: DEAD-RIGHT-F of `M` (`fold_pass_drTermF_m585`) — `mb ↓`;
* `foldNorm`: **NORM-F** of `M` (`fold_pass_hideNormF_m584A` with the trivial VGE) — `M` normed.
The NORM terminals need `Env.PinnablePath` of the subject after the re-choices: the per-level steps
are re-proved here returning their write (`…W_m597A`), and the pinnability is carried by
`Env.pinnableWrite_m597A`.

Result: `fold_pass_drG2On_m597A` — a datum `Env.DrG2On_m597A` anywhere on the subject's path gives a
pass step with `Env.PassProgressB_m582A` (the body of `Env.PassProgress`).

Proof-only; no rule, invariant or top-level statement changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ### Pinnability through a header rewrite -/

/-- **A pass step writing a node with the same children and no new pin block keeps the subject's
    path pinnable** (the chain of `α₀` is kept: hidden lifetimes and anchors are kept by
    `Env.FoldPassStep`). -/
theorem Env.pinnableWrite_m597A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} {π_b : Path} {x : String} {root out K K' : Value}
    {α₀ : Lifetime} {P S₀ : PathElems}
    (hstep : Env.FoldPassStep D Δ Γ₀ A Ω (Ω.update π_b.pos out))
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hπ : π_b.projs = P ++ S₀) (hr : Read root P K) (hw : Write root P K' out)
    (hch : ∀ e, K'.childAt e = K.childAt e)
    (hpb : ∀ H : Lifetime → Prop, K'.PinBlocks H → K.PinBlocks H)
    (hpin : Ω.PinnablePath α₀ π_b) : (Ω.update π_b.pos out).PinnablePath α₀ π_b := by
  obtain ⟨-, hchain⟩ := Env.FoldPassCarry.hctx_chain_eq (Γ₀ := Γ₀) hstep.2.2.2.2.1
    hstep.2.2.2.2.2.1
  have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  obtain ⟨x', root', hget', hpa₀⟩ := hpin
  rw [hget] at hget'
  cases hget'
  refine ⟨x, out, hget₁, ?_⟩
  have hpa₀' : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π_b.projs := hpa₀
  rw [hπ] at hpa₀' ⊢
  have h := Write.pinnableAlong_header_foldPass hr hw hch (hpb _) hpa₀'
  intro P₁ e P₂ y hs hy hb
  refine h P₁ e P₂ y hs hy ?_
  simpa only [hchain] using hb

/-- A re-chosen activated node blocks no pin. -/
theorem Value.setComp_pinBlocks_m597A {X : Value} {σ τ' : BC.Ty} (hs : X.actStored = some σ)
    (H : Lifetime → Prop) (h : (X.setComp_m571A τ').PinBlocks H) : X.PinBlocks H := by
  cases X with
  | activatedResBorrow =>
      simp [Value.setComp_m571A, Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h
  | activatedResLoan =>
      simp [Value.setComp_m571A, Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hs

/-- A re-headed fold blocks a pin iff the old one does (same hidden lifetimes). -/
theorem Value.adtHeader_pinBlocks_m597A {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (H : Lifetime → Prop)
    (h : (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).PinBlocks H) :
    (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).PinBlocks H := by
  simpa [Value.PinBlocks, Value.ownHidden, Value.foldInfo] using h

/-! ### The count-keeping re-choices, returning their write -/

/-- `fold_pass_drStepA_m576A`, also returning the write of the re-chosen node. -/
theorem fold_pass_drStepAW_m597A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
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
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QK) cK SX ∧
      Read root (QK ++ .loan :: SX) X ∧ Write root (QK ++ .loan :: SX) (X.setComp_m571A τ') out := by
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
    Value.alphaAt_actWrite_m571A hwK hsK hwP, hrAll, hwAll⟩
  · rw [Env.curFrame_bindings_length_update]
    exact hcur
  · rw [hπ]
    exact (Write.read_below_iff_m335A hrAll hwAll hch hR).mpr (hπ ▸ hrr)
  · rw [hπ]
    exact Value.PinAlong.append_read hpK' (Write.pinAlong hwAll hpN) hwAll.readback

/-- `fold_pass_drStepF_m576A` (unanchored fold-field container), also returning the write. -/
theorem fold_pass_drStepFW_m597A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root Mv : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs Mv) (hpa : root.PinAlong π_b.projs)
    {Q₀ P R : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    {k : Nat} {f X cX : Value} {σX : BC.Ty}
    (hπ : π_b.projs = (Q₀ ++ .field k :: P) ++ R) (hR : R ≠ [])
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (hP : f.LoanSpineAlong false P) (hrX : Read f P X) (hsX : X.actStored = some σX)
    (hcX : X.childAt .loan = some cX) {τ' : BC.Ty}
    (hsub : ∀ Α, BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α X.comp_m571A τ')
    (hτ'wf : τ'.WellFormed D Δ.toBC) (hcc : BC.Compat D X.comp_m571A τ')
    (hτ'v : τ'.ValidLifetimes (Env.hctx Γ₀ Ω))
    (hacc : ∀ f', Write f P (X.setComp_m571A τ') f' → ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀)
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
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f P ∧
      Read root (Q₀ ++ .field k :: P) X ∧
      Write root (Q₀ ++ .field k :: P) (X.setComp_m571A τ') out := by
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
  have hkill : (Env.hctx Γ₀ Ω).killOpt none = Env.hctx Γ₀ Ω :=
    BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  obtain ⟨f', hwP⟩ := read_write_exists hrX (X.setComp_m571A τ')
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hstep : Env.LeafStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) :=
    ⟨x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, P, X, _, f', hget, hQs, hrK, hwK,
      hwfK, hP, hrX, hwP, hleaf, hleafWf, hleafVal, hch, hnmb, hnsb, hnvar, hcmb, hak, hres,
      fun hle => absurd hcur (by omega), fun hle => absurd hcur (by omega),
      fun T_d hT hk' => by rw [hkill]; exact hacc f' hwP T_d hT hk', hfold, rfl⟩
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
  refine ⟨out, hstep', Nat.add_right_cancel hrl, hmb, hget₁, ?_, ?_, ?_, hwAll.readback, hK₁, ?_,
    hrAll, hwAll⟩
  · rw [Env.curFrame_bindings_length_update]
    exact hcur
  · rw [hπ]
    exact (Write.read_below_iff_m335A hrAll hwAll hch hR).mpr (hπ ▸ hrr)
  · rw [hπ]
    exact Value.PinAlong.append_read hpK' (Write.pinAlong hwAll hpN) hwAll.readback
  · rw [Value.alphaAt_write_self hwAll, Value.alphaAt_append hrK]
    simp only [Value.alphaAt, hget']

/-- `fold_pass_drRelaxAG_m593B` (ActNRAISE with any accepted header), also returning the write. -/
theorem fold_pass_drRelaxAGW_m597A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path}
    {x : String} {root Mv : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs Mv) (hpa : root.PinAlong π_b.projs)
    {QK SX R : PathElems} {C cC : Value} {τC : BC.Ty} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hπ : π_b.projs = (QK ++ .loan :: SX) ++ R) (hR : R ≠ [])
    (hrK : Read root QK C) (hsK : C.actStored = some τC) (hcK : C.childAt .loan = some cC)
    (hS : cC.LoanSpineAlong false SX)
    (hrX : Read cC SX (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    (hdata : ∀ T_d, D.HasTypeDecl T T_d → Env.RelaxHeaderData D Δ (Env.hctx Γ₀ Ω)
      (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QK) cC SX)
      T T_d n αs αs' τs τs' ηs)
    (hαv : ∀ a ∈ αs', BC.LftValid (Env.hctx Γ₀ Ω) a)
    (hτv : ∀ v ∈ τs', v.ValidLifetimes (Env.hctx Γ₀ Ω))
    (hacc : ∀ cC', Write cC SX (.adt T n false (some (αs', θ)) τs' vs ηs none φ) cC' →
      BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QK) cC'.toBC τC) :
    ∃ out, Env.FoldPassStep D Δ Γ₀ A Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).rlTrueCount = Ω.rlTrueCount ∧
      (Ω.update π_b.pos out).openMbCount = Ω.openMbCount ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length ∧
      Read out π_b.projs Mv ∧ out.PinAlong π_b.projs ∧
      Read out (QK ++ .loan :: SX) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) ∧
      Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (QK ++ .loan :: SX) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QK) cC SX ∧
      Read root (QK ++ .loan :: SX) (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧
      Write root (QK ++ .loan :: SX) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) out := by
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
  obtain ⟨T_d, hT, -⟩ := hwfX
  obtain ⟨c', hwP⟩ := read_write_exists hrX (.adt T n false (some (αs', θ)) τs' vs ηs none φ)
  obtain ⟨out, hwK⟩ := read_write_exists hrK (C.actSet c')
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hsK hcK hrX hwP
  have hstepR : Env.PassActRelax_m481A D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) :=
    ⟨x, root, out, QK, C, cC, c', τC, SX, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d, hget,
      hQs, hrK, hwK, hsK, hcK, hwfu, hS, hrX, hwP, hT, hdata T_d hT, hαv, hτv, hacc c' hwP, hcur,
      rfl⟩
  obtain ⟨hstep', hrl, hmb⟩ := fold_pass_actRelax_m481A (A := A) hinv hdvp hstepR
  have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hK₁ : Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω :=
    Env.hctx_congr (fun z => by rw [hstep'.2.2.2.2.1]) hstep'.2.2.2.2.2.1
  have hch : ∀ e, (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).childAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).childAt e := fun e => by
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  have hpch : ∀ e, (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).pinChildAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).pinChildAt e := fun e => by
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  have hpK : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).PinAlong R :=
    hpa'.append_left hrAll
  have hpK' : (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).PinAlong R := by
    cases R with
    | nil => trivial
    | cons e T' =>
        obtain ⟨d, hd, hdp⟩ := Value.pinAlong_cons.mp hpK
        exact Value.pinAlong_cons.mpr ⟨d, (hpch e).trans hd, hdp⟩
  refine ⟨out, hstep', hrl, hmb, hget₁, ?_, ?_, ?_, hwAll.readback, hK₁,
    Value.alphaAt_actWrite_m571A hwK hsK hwP, hrAll, hwAll⟩
  · rw [Env.curFrame_bindings_length_update]
    exact hcur
  · rw [hπ]
    exact (Write.read_below_iff_m335A hrAll hwAll hch hR).mpr (hπ ▸ hrr)
  · rw [hπ]
    exact Value.PinAlong.append_read hpK' (Write.pinAlong hwAll hpN) hwAll.readback

/-- `fold_pass_drRelaxFG_m593B` (P-RELAX at depth with any accepted header), also returning the
    write. -/
theorem fold_pass_drRelaxFGW_m597A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path}
    {x : String} {root Mv : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs Mv) (hpa : root.PinAlong π_b.projs)
    {Q₀ P R : PathElems} {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs₀ : List BC.Ty} {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} {k₀ : Nat}
    {f₀ : Value} {T : String} {n : Nat} {αs αs' : List (Option Lifetime)} {θ : BC.Ty}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (hπ : π_b.projs = (Q₀ ++ .field k₀ :: P) ++ R) (hR : R ≠ [])
    (hrK₀ : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hf₀ : vs₀[k₀]? = some f₀) (hP : f₀.LoanSpineAlong false P)
    (hrX : Read f₀ P (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    (hdata : ∀ T_d, D.HasTypeDecl T T_d → Env.RelaxHeaderData D Δ (Env.hctx Γ₀ Ω)
      (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f₀ P)
      T T_d n αs αs' τs τs' ηs)
    (hαv : ∀ a ∈ αs', BC.LftValid (Env.hctx Γ₀ Ω) a)
    (hτv : ∀ v ∈ τs', v.ValidLifetimes (Env.hctx Γ₀ Ω))
    (hacc : ∀ f', Write f₀ P (.adt T n false (some (αs', θ)) τs' vs ηs none φ) f' →
      ∀ T_d₀, D.HasTypeDecl T₀ T_d₀ →
        ∀ (hk' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f'.toBC
            (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀]) :
    ∃ out, Env.FoldPassStep D Δ Γ₀ A Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).rlTrueCount = Ω.rlTrueCount ∧
      (Ω.update π_b.pos out).openMbCount = Ω.openMbCount ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length ∧
      Read out π_b.projs Mv ∧ out.PinAlong π_b.projs ∧
      Read out (Q₀ ++ .field k₀ :: P) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) ∧
      Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (Q₀ ++ .field k₀ :: P) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f₀ P ∧
      Read root (Q₀ ++ .field k₀ :: P) (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧
      Write root (Q₀ ++ .field k₀ :: P) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) out := by
  obtain ⟨hk₀, rfl⟩ := List.getElem?_eq_some_iff.mp hf₀
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfR := hwf.bindingsWf _ hmem
  have hpa' : root.PinAlong ((Q₀ ++ .field k₀ :: P) ++ R) := hπ ▸ hpa
  have hpN : root.PinAlong (Q₀ ++ .field k₀ :: P) := Value.PinAlong.prefix hpa'
  have hpQ : root.PinAlong Q₀ := Value.PinAlong.prefix (B := .field k₀ :: P) hpN
  have hspK₀ : root.FoldedSpineAlong Q₀ := Value.PinAlong.foldedSpine Q₀ hpQ
  have hrK : Read root (Q₀ ++ .field k₀ :: P) (.adt T n false (some (αs, θ)) τs vs ηs none φ) :=
    hrK₀.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hrX)
  have hspK : root.FoldedSpineAlong (Q₀ ++ .field k₀ :: P) := Value.PinAlong.foldedSpine _ hpN
  have hwfK₀ := Value.WellFormed.read_at_spine hrK₀ hwfR hspK₀
  have hwfK := Value.WellFormed.read_at_spine hrK hwfR hspK
  set Γh := Env.hctx Γ₀ Ω with hΓh
  have hwfK' : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs₀[k₀] P) := by
    rw [Value.alphaAt_append hrK₀] at hwfK
    simpa only [Value.alphaAt, List.getElem?_eq_getElem hk₀] using hwfK
  have hwfK₂ := hwfK'
  obtain ⟨T_d, hT, -⟩ := hwfK₂
  have hkill : Γh.killOpt none = Γh := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  obtain ⟨f₀', hwP⟩ := read_write_exists hrX
    (.adt T n false (some (αs', θ)) τs' vs ηs none φ)
  obtain ⟨out, hwK⟩ := read_write_exists hrK₀
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀)
  have hwAll : Write root (Q₀ ++ .field k₀ :: P)
      (.adt T n false (some (αs', θ)) τs' vs ηs none φ) out :=
    Write.append hrK₀ (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl rfl hwP) hwK
  have hrelax : Env.RelaxStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) := by
    refine ⟨x, root, out, Q₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, P, T, n, αs, αs',
      θ, τs, τs', vs, ηs, φ, T_d, f₀', hget, hspK₀, hrK₀, hwK, hwfK₀,
      hP, hrX, hwP, hT, hdata T_d hT, hαv, hτv,
      fun h => absurd h (Nat.not_le.mpr hcur), hwfK', ?_, rfl⟩
    intro T_d' hT' hk'
    rw [hkill]
    exact hacc f₀' hwP T_d' hT' hk'
  obtain ⟨hstep', hmb⟩ := fold_pass_leaf (A := A) hinv hdvp (hrelax.toLeaf hD) hcur
  have hrl := hrelax.rlTrueCount_eq
  have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hK₁ : Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω :=
    Env.hctx_congr (fun z => by rw [hstep'.2.2.2.2.1]) hstep'.2.2.2.2.2.1
  have hch : ∀ e, (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).childAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).childAt e := fun e => by
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  have hpch : ∀ e, (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).pinChildAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).pinChildAt e := fun e => by
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  have hpK : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).PinAlong R :=
    hpa'.append_left hrK
  have hpK' : (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).PinAlong R := by
    cases R with
    | nil => trivial
    | cons e T' =>
        obtain ⟨d, hd, hdp⟩ := Value.pinAlong_cons.mp hpK
        exact Value.pinAlong_cons.mpr ⟨d, (hpch e).trans hd, hdp⟩
  have hidx : Value.alphaAt Γh ∅ out (Q₀ ++ .field k₀ :: P) =
      Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs₀[k₀] P := by
    rw [Value.alphaAt_write_self hwAll, Value.alphaAt_append hrK₀]
    simp only [Value.alphaAt, List.getElem?_eq_getElem hk₀]
  refine ⟨out, hstep', hrl, hmb, hget₁, ?_, ?_, ?_, hwAll.readback, hK₁, hidx, hrK, hwAll⟩
  · rw [Env.curFrame_bindings_length_update]
    exact hcur
  · rw [hπ]
    exact (Write.read_below_iff_m335A hrK hwAll hch hR).mpr (hπ ▸ hrr)
  · rw [hπ]
    exact Value.PinAlong.append_read hpK' (Write.pinAlong hwAll hpN) hwAll.readback

/-- The children of a re-headed fold are its old children. -/
theorem Value.adtHeader_childAt_m597A {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (e : PathElem) :
    (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).childAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).childAt e := by
  cases e with
  | deref | loan | bot | var | cycle | field | ifThenElse => rfl

/-! ### One `DrChainG2` level as a pass step (premises proved from the chain) -/

/-- **The re-choice of a `DrChainG2` level below an ACTIVATED container** (round m597A; m595A's
    recipe): ACT — the component raised at its multi-hop location by the node step
    (`BC.NodeStep_m595A.toAny`, `Value.compRaise_m595A`), `fold_pass_drStepAW_m597A`; FOLD — P-RELAX's
    header data `Env.drG2FoldData_m595A`, the new arguments valid, `fold_pass_drRelaxAGW_m597A`. Both
    counts kept, the subject's path kept pinnable. -/
theorem fold_pass_drChildAG2_m597A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root Mv Mc : Value}
    {α₀ : Lifetime}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs Mv) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b)
    {r : Option Lifetime} {PM CM : BC.Ty}
    (hrdead : BC.LftDead (Env.hctx Γ₀ Ω) r)
    (htwf : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC)
    (htv : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).ValidLifetimes (Env.hctx Γ₀ Ω))
    {QC SV PV : PathElems} {C cC V V' : Value} {τC : BC.Ty} {Ι : BC.LftSet} {LV : BC.PathElems}
    {hsV : BC.Hops_m595A} {uV : BC.Ty}
    (hch : Env.DrChainG2_m595A D Δ (Env.hctx Γ₀ Ω) Mc r PM CM Ι V V' PV LV hsV uV)
    (hπ : π_b.projs = (QC ++ .loan :: SV) ++ PV)
    (hrC : Read root QC C) (hsC : C.actStored = some τC) (hcC : C.childAt .loan = some cC)
    (hS : cC.LoanSpineAlong false SV) (hrV : Read cC SV V)
    (hacc : ∀ cC', Write cC SV V' cC' →
      BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QC) cC'.toBC τC) :
    ∃ out, Env.FoldPassStep D Δ Γ₀ A Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).rlTrueCount = Ω.rlTrueCount ∧
      (Ω.update π_b.pos out).openMbCount = Ω.openMbCount ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length ∧
      Read out π_b.projs Mv ∧ out.PinAlong π_b.projs ∧
      Read out (QC ++ .loan :: SV) V' ∧
      Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (QC ++ .loan :: SV) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QC) cC SV ∧
      (Ω.update π_b.pos out).PinnablePath α₀ π_b := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hpQ : root.PinAlong QC := Value.PinAlong.prefix (B := .loan :: (SV ++ PV)) (by
    rw [hπ] at hpa
    simpa using hpa)
  have hwfu := Value.WellFormed.read_at_spine hrC (hwf.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine QC hpQ)
  have hwfV := Value.WellFormed.read_at_spine hrV (Value.actStored_wellFormed hsC hcC hwfu)
    (Value.LoanSpineAlong.foldedSpine SV hS)
  have hrAllV : Read root (QC ++ .loan :: SV) V := hrC.append (Read.cons_iff.mpr ⟨cC, hcC, hrV⟩)
  have halV : V.AllValidLifetimes (Env.hctx Γ₀ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨π_b.pos, []⟩) hl (.base rfl rfl))).read hrAllV
  obtain ⟨⟨rV, τmp, τmc, rfl⟩, hn, hcomp, hcov, hsh⟩ := hch.shape
  rcases hsh with ⟨σV, cV, P₀, τ', PV₁, hsV, hcV, rfl, rfl, hrep, rfl⟩ |
    ⟨T, n, αs, θ, τs, vs, ηs, φ, j, τj, τj', Pa, hs, k, PV₁, rfl, rfl, rfl, rfl, rfl, hj, hrep⟩
  · /- ACT: the component raised at the location -/
    have hcompwf := (Value.comp_facts_m571A hsV hcV hwfV).1
    have huwf := hrep.read.wellFormed hcompwf
    have hstepAny := BC.NodeStep_m595A.toAny hD hn huwf htwf hrdead hcomp
    have hcompv := Value.comp_valid_m571A hsV halV
    obtain ⟨hsub, hτ'wf, hcc, hτ'v⟩ :=
      Value.compRaise_m595A hrep hcompwf hcompv hcov htwf htv hcomp hstepAny
    obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV, hrA, hwA⟩ :=
      fold_pass_drStepAW_m597A hinv hdvp hcur hget hrr hpa hπ (List.cons_ne_nil _ _) hrC hsC hcC
        hS hrV hsV hcV hsub hτ'wf hcc hτ'v hacc
    exact ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV,
      Env.pinnableWrite_m597A hstep hget hπ hrA hwA (Value.setComp_facts_m571A hsV hcV).2.2.1
        (Value.setComp_pinBlocks_m597A hsV) hpin⟩
  · /- FOLD: RELAX-DEAD at argument `j`, multi-hop inside it -/
    have hwfV' := hwfV
    obtain ⟨T_d, hT, -, -, -, -, -, -, -, -, -, -, hτwf⟩ := hwfV'
    have hτjwf : τj.WellFormed D Δ.toBC := hτwf _ (List.mem_of_getElem? hj)
    have huwf := hrep.read.wellFormed hτjwf
    have hstepAny := BC.NodeStep_m595A.toAny hD hn huwf htwf hrdead hcomp
    obtain ⟨hdat, -, -⟩ := Env.drG2FoldData_m595A (n := n) (αs := αs) (ηs := ηs)
      (Α := Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QC) cC SV)
      hT hj hrep hcov hstepAny hτwf htwf hcomp
    obtain ⟨hαv, hτval, -, -, -⟩ := halV
    have hτj'v := hrep.validLifetimes (hτval _ (List.mem_of_getElem? hj)) htv
    have hτsv : ∀ v ∈ τs.set j τj', v.ValidLifetimes (Env.hctx Γ₀ Ω) := fun v hv => by
      rcases List.mem_or_eq_of_mem_set hv with hv | rfl
      · exact hτval v hv
      · exact hτj'v
    obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV, hrA, hwA⟩ :=
      fold_pass_drRelaxAGW_m597A hinv hdvp hcur hget hrr hpa hπ (List.cons_ne_nil _ _) hrC hsC hcC
        hS hrV (fun T_d' hT' => (hT.unique hT') ▸ hdat) hαv hτsv hacc
    exact ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV,
      Env.pinnableWrite_m597A hstep hget hπ hrA hwA Value.adtHeader_childAt_m597A
        Value.adtHeader_pinBlocks_m597A hpin⟩

/-- **The re-choice of a `DrChainG2` level below an unanchored FOLD-FIELD container** (round m597A;
    the twin of `fold_pass_drChildAG2_m597A`: `fold_pass_drStepFW_m597A` /
    `fold_pass_drRelaxFGW_m597A`). -/
theorem fold_pass_drChildFG2_m597A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root Mv Mc : Value}
    {α₀ : Lifetime}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs Mv) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b)
    {r : Option Lifetime} {PM CM : BC.Ty}
    (hrdead : BC.LftDead (Env.hctx Γ₀ Ω) r)
    (htwf : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC)
    (htv : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).ValidLifetimes (Env.hctx Γ₀ Ω))
    {Q₀ SV PV : PathElems} {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs₀ : List BC.Ty} {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} {k₀ : Nat}
    {f₀ V V' : Value} {Ι : BC.LftSet} {LV : BC.PathElems} {hsV : BC.Hops_m595A} {uV : BC.Ty}
    (hch : Env.DrChainG2_m595A D Δ (Env.hctx Γ₀ Ω) Mc r PM CM Ι V V' PV LV hsV uV)
    (hπ : π_b.projs = (Q₀ ++ .field k₀ :: SV) ++ PV)
    (hrK₀ : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hf₀ : vs₀[k₀]? = some f₀) (hS : f₀.LoanSpineAlong false SV) (hrV : Read f₀ SV V)
    (hacc : ∀ f', Write f₀ SV V' f' → ∀ T_d₀, D.HasTypeDecl T₀ T_d₀ →
      ∀ (hk' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f'.toBC
          (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀]) :
    ∃ out, Env.FoldPassStep D Δ Γ₀ A Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).rlTrueCount = Ω.rlTrueCount ∧
      (Ω.update π_b.pos out).openMbCount = Ω.openMbCount ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length ∧
      Read out π_b.projs Mv ∧ out.PinAlong π_b.projs ∧
      Read out (Q₀ ++ .field k₀ :: SV) V' ∧
      Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (Q₀ ++ .field k₀ :: SV) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f₀ SV ∧
      (Ω.update π_b.pos out).PinnablePath α₀ π_b := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hpQ : root.PinAlong Q₀ := Value.PinAlong.prefix (B := .field k₀ :: (SV ++ PV)) (by
    rw [hπ] at hpa
    simpa using hpa)
  have hwfK := Value.WellFormed.read_at_spine hrK₀ (hwf.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine Q₀ hpQ)
  obtain ⟨hk₀, hfk⟩ := List.getElem?_eq_some_iff.mp hf₀
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk₀
  rw [hfk] at hwff
  have hwfV := Value.WellFormed.read_at_spine hrV hwff (Value.LoanSpineAlong.foldedSpine SV hS)
  have hrAllV : Read root (Q₀ ++ .field k₀ :: SV) V := hrK₀.append (.fieldAdt rfl hf₀ rfl hrV)
  have halV : V.AllValidLifetimes (Env.hctx Γ₀ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨π_b.pos, []⟩) hl (.base rfl rfl))).read hrAllV
  obtain ⟨⟨rV, τmp, τmc, rfl⟩, hn, hcomp, hcov, hsh⟩ := hch.shape
  rcases hsh with ⟨σV, cV, P₀, τ', PV₁, hsV, hcV, rfl, rfl, hrep, rfl⟩ |
    ⟨T, n, αs, θ, τs, vs, ηs, φ, j, τj, τj', Pa, hs, k, PV₁, rfl, rfl, rfl, rfl, rfl, hj, hrep⟩
  · /- ACT -/
    have hcompwf := (Value.comp_facts_m571A hsV hcV hwfV).1
    have huwf := hrep.read.wellFormed hcompwf
    have hstepAny := BC.NodeStep_m595A.toAny hD hn huwf htwf hrdead hcomp
    have hcompv := Value.comp_valid_m571A hsV halV
    obtain ⟨hsub, hτ'wf, hcc, hτ'v⟩ :=
      Value.compRaise_m595A hrep hcompwf hcompv hcov htwf htv hcomp hstepAny
    obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV, hrA, hwA⟩ :=
      fold_pass_drStepFW_m597A hinv hdvp hcur hget hrr hpa hπ (List.cons_ne_nil _ _) hrK₀ hf₀
        hS hrV hsV hcV hsub hτ'wf hcc hτ'v hacc
    exact ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV,
      Env.pinnableWrite_m597A hstep hget hπ hrA hwA (Value.setComp_facts_m571A hsV hcV).2.2.1
        (Value.setComp_pinBlocks_m597A hsV) hpin⟩
  · /- FOLD -/
    have hwfV' := hwfV
    obtain ⟨T_d, hT, -, -, -, -, -, -, -, -, -, -, hτwf⟩ := hwfV'
    have hτjwf : τj.WellFormed D Δ.toBC := hτwf _ (List.mem_of_getElem? hj)
    have huwf := hrep.read.wellFormed hτjwf
    have hstepAny := BC.NodeStep_m595A.toAny hD hn huwf htwf hrdead hcomp
    obtain ⟨hdat, -, -⟩ := Env.drG2FoldData_m595A (n := n) (αs := αs) (ηs := ηs)
      (Α := Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f₀ SV)
      hT hj hrep hcov hstepAny hτwf htwf hcomp
    obtain ⟨hαv, hτval, -, -, -⟩ := halV
    have hτj'v := hrep.validLifetimes (hτval _ (List.mem_of_getElem? hj)) htv
    have hτsv : ∀ v ∈ τs.set j τj', v.ValidLifetimes (Env.hctx Γ₀ Ω) := fun v hv => by
      rcases List.mem_or_eq_of_mem_set hv with hv | rfl
      · exact hτval v hv
      · exact hτj'v
    obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV, hrA, hwA⟩ :=
      fold_pass_drRelaxFGW_m597A hinv hdvp hcur hget hrr hpa hπ (List.cons_ne_nil _ _) hrK₀ hf₀
        hS hrV (fun T_d' hT' => (hT.unique hT') ▸ hdat) hαv hτsv hacc
    exact ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV,
      Env.pinnableWrite_m597A hstep hget hπ hrA hwA Value.adtHeader_childAt_m597A
        Value.adtHeader_pinBlocks_m597A hpin⟩

/-! ### The progress of a DR-RUN-G2 run -/

/-- Proof-only (round m597A): **what a DR-RUN-G2 run achieves** — `rlTrueCount` kept and either
    `openMbCount` lowered (a ⊥-wrap / DEAD-RIGHT-F terminal) or kept with the subject NORMED, invisible
    and pinnable (ActNORM / NORM-F terminal). Both are disjuncts of `Env.PassProgressB_m582A`. -/
def Env.DrG2Prog_m597A (Ω Ω_n : Env) (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 : BC.Ty) :
    Prop :=
  Ω_n.rlTrueCount = Ω.rlTrueCount ∧ (Ω_n.openMbCount < Ω.openMbCount ∨
    (Ω_n.openMbCount = Ω.openMbCount ∧ ∃ τ_p' w', EnvRead Ω_n π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p' w') ∧
      ¬ Ω_n.VisiblePath π_b ∧ Ω_n.PinnablePath α₀ π_b))

/-- A count-keeping prefix keeps the run's progress. -/
theorem Env.DrG2Prog_m597A.pre {Ω Ω₁ Ω_n : Env} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 : BC.Ty} (hrl : Ω₁.rlTrueCount = Ω.rlTrueCount) (hmb : Ω₁.openMbCount = Ω.openMbCount)
    (h : Env.DrG2Prog_m597A Ω₁ Ω_n π_b ℓ α₀ τ_p_0) : Env.DrG2Prog_m597A Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  obtain ⟨hrl', hlt | ⟨heq, hn⟩⟩ := h
  · exact ⟨hrl'.trans hrl, .inl (by omega)⟩
  · exact ⟨hrl'.trans hrl, .inr ⟨heq.trans hmb, hn⟩⟩

/-- The run's progress is `Env.PassProgress`'s body. -/
theorem Env.DrG2Prog_m597A.toB {Ω Ω_n : Env} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 : BC.Ty} (h : Env.DrG2Prog_m597A Ω Ω_n π_b ℓ α₀ τ_p_0) :
    Env.PassProgressB_m582A Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  obtain ⟨hrl, hlt | ⟨heq, hn⟩⟩ := h
  · exact .inr ⟨hrl, .inl hlt⟩
  · exact .inr ⟨hrl, .inr ⟨heq, .inl hn⟩⟩

/-! ### DR-RUN-G2, run (post-step form) -/

/-- **DR-RUN-G2 below a re-chosen level** (round m597A; by induction on `Env.DrChainG2_m595A`, stated
    AFTER the level `V` has been re-chosen to `V'`, read at `QV`; the subject `M` is the chain's `Mv`,
    `t_M = &r mut (PM | CM)` DEAD, well formed, valid; `hM`: `M` forgettable (NF-M) or its normed form
    below `t_M` at `∅`):
    * `actLeaf`, NF-M: the activated (R) `⊥`-wrap of `M` at `X'` (forgettability of `M` at its own
      LLBCα index, `Forgettable.of_toBC`; re-check `Value.SLPathRX_m585.recheckBot_m595A`, Dead-Right
      leaf `BC.SubtypeTF.drLeaf_m410I`) — `fold_pass_actCandR_m481A`;
    * `actLeaf`, otherwise: ActNORM of `M` (`fold_pass_actNorm_m481A`; re-check
      `Value.SLPathRX_m585.recheck_m595A` with the normed `M`);
    * `actNode` / `foldNode`: the next level re-chosen (`fold_pass_drChildAG2_m597A` with the re-check
      `Env.DrChainG2_m595A.actNodeRecheck_m595A`; `fold_pass_drChildFG2_m597A` with the chain's field
      acceptance), then the chain below it;
    * `foldLeaf`: DEAD-RIGHT-F of `M` (`fold_pass_drTermF_m585`);
    * `foldNorm`: NORM-F of `M` (`fold_pass_hideNormF_m584A`, trivial VGE). -/
theorem fold_pass_drAfterG2_m597A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {π_b : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} {Γh : BC.LftCtx} {r : Option Lifetime} {PM CM : BC.Ty}
    (hrdead : BC.LftDead Γh r)
    (htwf : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC)
    (htv : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).ValidLifetimes Γh)
    (hM : (∃ Α₁, BC.Forgettable D Δ.toBC Γh Α₁ false
        (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC) ∨
      BC.SubtypeTF D Δ.toBC Γh ∅ (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM))
    {Ι : BC.LftSet} {V V' : Value} {PV : PathElems} {LV : BC.PathElems} {hsV : BC.Hops_m595A}
    {uV : BC.Ty}
    (hch : Env.DrChainG2_m595A D Δ Γh (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) r PM CM Ι V V' PV LV
      hsV uV) :
    ∀ {Ω : Env} {x : String} {root : Value} {QV : PathElems},
      Env.SimInvariant D Δ Γ₀ [] Ω → Env.DeadVisiblePinnedP A Ω →
      π_b.pos < Ω.curFrame.bindings.length → Ω.bindings[π_b.pos]? = some (.named x, root) →
      Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → root.PinAlong π_b.projs →
      Ω.PinnablePath α₀ π_b →
      Env.hctx Γ₀ Ω = Γh → π_b.projs = QV ++ PV →
      Read root QV V' → Value.alphaAt Γh ∅ root QV = Ι → V.toBC.WellFormed D Δ.toBC →
      ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Env.DrG2Prog_m597A Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  induction hch with
  | @actLeaf Ι Β X cX σX τ' PX PX' P₀ hs rX τmp τmc hsX hcX hsP hcg hn hcomp hrep =>
      intro Ω x root QX hinv hdvp hcur hget hrr hpa hpin hΓh hπ hrX hαX hVwf
      subst hΓh
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
      have hD : D.WellFormed := hwfL.declsWf
      have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      set Mv : Value := .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w with hMv
      obtain ⟨σ', hs', hrepσ⟩ := Value.replLs_stored_m595A hsX hrep
      have hc' := (Value.setComp_facts_m571A (τ' := τ') hsX hcX).2.1
      have hpQX : root.PinAlong QX := Value.PinAlong.prefix (B := .loan :: PX) (hπ ▸ hpa)
      have hQXs : root.FoldedSpineAlong QX := Value.PinAlong.foldedSpine _ hpQX
      have hrM : Read cX PX Mv := by
        have hrr' := hrr
        rw [hπ] at hrr'
        obtain ⟨y, hy, hyr⟩ := hrr'.split
        cases Read.det hy hrX
        obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
        rw [hc'] at hc₁
        cases hc₁
        exact hcr
      have hwfX := Value.WellFormed.read_at_spine hrX (hwfL.bindingsWf _ hmem) hQXs
      have hwfcX := Value.actStored_wellFormed hs' hc' hwfX
      have hnwf := Value.WellFormed.read_at_spine hrM hwfcX
        (Value.LoanSpineAlong.foldedSpine _ hsP.loanSpine)
      have hMwf : Mv.toBC.WellFormed D Δ.toBC := (hnwf.weak hD).toBCWF
      have hto : Mv.toBC = BC.Ty.mutBorrow (some a : Option Lifetime) τ_p w.toBC := by
        simp only [hMv, Value.toBC]
      have htoN : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC =
          BC.Ty.mutBorrow (none : Option Lifetime) τ_p w.toBC := by
        simp only [Value.toBC]
      have hleaf := hcg.leaf
      have hcMu : BC.Compat D Mv.toBC (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) :=
        BC.SubtypeM.toCompat hD hleaf.toSubtype hMwf
      have hcMt := hcMu.trans hcomp
      rcases hM with ⟨Α₁, hfM⟩ | hnorm
      · /- NF-M: the activated (R) `⊥`-wrap of `M` -/
        have hrAll : Read root (QX ++ .loan :: PX) Mv :=
          hrX.append (Read.cons_iff.mpr ⟨cX, hc', hrM⟩)
        have hEN : EnvRead Ω ⟨π_b.pos, QX ++ .loan :: PX⟩ Mv := .base hl hrAll
        have halN : Mv.AllValidLifetimes (Env.hctx Γ₀ Ω) :=
          (hwfL.allLive_read_hctx (EnvRead.base (π := ⟨π_b.pos, []⟩) hl (.base rfl rfl))).read hrAll
        have hHLN : Mv.HiddenLive (Env.hctx Γ₀ Ω) := fun η hη =>
          (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hEN.hidden_subset η hη))
        have hbot : PathElem.bot ∉ QX ++ .loan :: PX := by
          simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
          exact ⟨hQXs.var_bot_not_mem.2,
            (Value.LoanSpineAlong.foldedSpine _ hsP.loanSpine).var_bot_not_mem.2⟩
        have hancN : Mv.AnchorsDead (Env.hctx Γ₀ Ω) := Read.anchorsDead_of_binding hhw hmem hrAll hbot
        have hfC' : BC.Forgettable D Δ.toBC (Env.hctx Γ₀ Ω)
            (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QX) cX PX) false
            Mv.toBC :=
          by
            have hMwf₁ := hMwf
            rw [hto] at hMwf₁ hfM ⊢
            exact BC.Forgettable.mutBorrow_anyIndex_m361I hD hMwf₁ hfM _ _
        have hforg := Forgettable.of_toBC hD hnwf halN rfl hfC' hHLN hancN
        obtain ⟨c', hwc⟩ := read_write_exists hrM (.bot (some Mv) Mv.toBC)
        have hbw : (BC.Ty.bot Mv.toBC).WellFormed D Δ.toBC := BC.Ty.WellFormed.bot_iff.mpr hMwf
        have hcub : BC.Compat D Mv.toBC (.bot Mv.toBC) := .symm (.bot rfl .refl)
        have hwB : BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Β (.bot Mv.toBC)
            (.mutBorrow (BC.LftVar.ofOpt r) PM CM) :=
          BC.SubtypeTF.drLeaf_m410I htwf (.inl ⟨r, PM, CM, by
            simp only [BC.LftVar.monadLift_eq_ofOpt], hrdead⟩) hcMt _ (.bot rfl) hcub
        have hre := hsP.recheckBot_m595A hrM hcg hrepσ hbw htwf hcub hcomp hwB c' hwc
        have hcompT : CompatType D Mv Mv.toBC := by
          unfold CompatType
          exact .refl
        have hcand : Env.ActHasCandRAt_m230I D Δ Γ₀ Ω root QX (X.setComp_m571A τ') cX (PX ++ []) :=
          ⟨PX, [], σ', Mv, Mv.toBC, c', rfl, hs', hsP.loanSpine, hrM, hwc, hforg, hcompT, hMwf,
            by rw [hαX]; exact hre.toSubtype⟩
        obtain ⟨Ω_n, hstep, hrl, hmb⟩ := fold_pass_actCandR_m481A hinv hdvp hcur hget hrr hpa
          (by rw [hπ, List.append_nil]) hrX hc' hcand
        exact ⟨Ω_n, hstep, hrl, .inl hmb⟩
      · /- NF-M failing: ActNORM of `M` -/
        have hMwf' := BC.Ty.WellFormed.mutBorrow_iff.mp (hto ▸ hMwf)
        have hwN : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC := by
          rw [htoN]
          exact BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hMwf'.1, hMwf'.2.1, hMwf'.2.2.1, by
            simp [BC.LftVar.ClosedIn]⟩
        have hcuN : BC.Compat D Mv.toBC (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC := by
          rw [hto, htoN]
          exact .mutBorrow rfl rfl .refl .refl
        have hwN' := hnorm.retarget_alpha (Α' := Β) BC.AlphaRetarget.empty
        obtain ⟨c', hwP⟩ := read_write_exists hrM (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
        have hre := hsP.recheck_m595A (Y' := Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w) (LY := [])
          (hsS := []) hrM (by rw [List.append_nil]; exact hcg) (.x .nil) hrepσ hwN htwf hcuN hcomp
          hwN' c' hwP
        obtain ⟨Ω_n, hstep, hrl, hmb, hread, hnv, hpin'⟩ := fold_pass_actNorm_m481A hinv hdvp hcur
          hget hrr hpa hpin hπ hrX hc' ⟨σ', c', hs', hsP.loanSpine, hwP, by
            rw [hαX]
            exact hre.toSubtype⟩
        exact ⟨Ω_n, hstep, hrl, .inr ⟨hmb, τ_p, w, hread, hnv, hpin'⟩⟩
  | @actNode Ι Β X cX Y Y' σX τ' uY SY PY SY' P₀ LY hs hsY rX τmp τmc hsX hcX hSY hrY hcg hn
      hcomp hrep hch ih =>
      intro Ω x root QX hinv hdvp hcur hget hrr hpa hpin hΓh hπ hrX hαX hVwf
      subst hΓh
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hD : D.WellFormed := hwfL.declsWf
      have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
      obtain ⟨σ', hs', hrepσ⟩ := Value.replLs_stored_m595A hsX hrep
      have hc' := (Value.setComp_facts_m571A (τ' := τ') hsX hcX).2.1
      have hπY : π_b.projs = (QX ++ .loan :: SY) ++ PY := by
        rw [hπ]
        simp
      have hpQX : root.PinAlong QX := Value.PinAlong.prefix (B := .loan :: (SY ++ PY)) (hπ ▸ hpa)
      have hwfX' := Value.WellFormed.read_at_spine hrX (hwfL.bindingsWf _ hmem)
        (Value.PinAlong.foldedSpine QX hpQX)
      have hwfY := Value.WellFormed.read_at_spine hrY (Value.actStored_wellFormed hs' hc' hwfX')
        (Value.LoanSpineAlong.foldedSpine SY hSY.loanSpine)
      obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrY₁, hK₁, hαY, hpin₁⟩ :=
        fold_pass_drChildAG2_m597A hinv hdvp hcur hget hrr hpa hpin hrdead htwf htv hch hπY hrX hs'
          hc' hSY.loanSpine hrY (by
            intro cC' hw
            rw [hαX]
            exact (Env.DrChainG2_m595A.actNodeRecheck_m595A hSY hrY hcg hcomp hrepσ hch htwf cC'
              hw).toSubtype)
      obtain ⟨Ω_n, hstep₂, hprog⟩ := ih hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁ hrr₁ hpa₁ hpin₁ hK₁
        hπY hrY₁ (by rw [hαY, hαX]) ((hwfY.weak hD).toBCWF)
      exact ⟨Ω_n, hstep.trans hstep₂, hprog.pre hrl hmb⟩
  | @foldLeaf Ι Α' T n αs θ τs vs ηs φ j k τj τj' Pa hs rK τmp τmc f Q Q' hj hrep hcov hn hcomp
      hfk hsQ hrM hdat =>
      intro Ω x root QK hinv hdvp hcur hget hrr hpa hpin hΓh hπ hrX hαX hVwf
      subst hΓh
      obtain ⟨Ω_n, hstep, hrl, hmb⟩ := fold_pass_drTermF_m585 hinv hdvp hcur hget hpa hπ hrX hfk
        hsQ hrM (fun T_d hT => by
          rw [hαX]
          exact hdat T_d hT) hrdead
      exact ⟨Ω_n, hstep, hrl, .inl hmb⟩
  | @foldNode Ι T n αs θ τs vs ηs φ j k τj τj' uY Pa LY hs hsY rK τmp τmc f Y Y' P PY hj hrep
      hcov hn hcomp hfk hP hrY hacc hch ih =>
      intro Ω x root QK hinv hdvp hcur hget hrr hpa hpin hΓh hπ hrX hαX hVwf
      subst hΓh
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hD : D.WellFormed := hwfL.declsWf
      have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
      have hπY : π_b.projs = (QK ++ .field k :: P) ++ PY := by
        rw [hπ]
        simp
      have hpQK : root.PinAlong QK :=
        Value.PinAlong.prefix (B := .field k :: (P ++ PY)) (hπ ▸ hpa)
      have hwfK' := Value.WellFormed.read_at_spine hrX (hwfL.bindingsWf _ hmem)
        (Value.PinAlong.foldedSpine QK hpQK)
      obtain ⟨hkv, hfk'⟩ := List.getElem?_eq_some_iff.mp hfk
      obtain ⟨hwff, -⟩ := hwfK'.foldedField hkv
      rw [hfk'] at hwff
      have hwfY := Value.WellFormed.read_at_spine hrY hwff (Value.LoanSpineAlong.foldedSpine P hP)
      obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrY₁, hK₁, hαY, hpin₁⟩ :=
        fold_pass_drChildFG2_m597A hinv hdvp hcur hget hrr hpa hpin hrdead htwf htv hch hπY hrX hfk
          hP hrY (fun f' hw T_d hT hk' => by
            rw [hαX]
            exact hacc f' hw T_d hT hk')
      obtain ⟨Ω_n, hstep₂, hprog⟩ := ih hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁ hrr₁ hpa₁ hpin₁ hK₁
        hπY hrY₁ (by rw [hαY, hαX]) ((hwfY.weak hD).toBCWF)
      exact ⟨Ω_n, hstep.trans hstep₂, hprog.pre hrl hmb⟩
  | @foldNorm Ι T n αs θ τs vs ηs φ j k τj τj' Pa hs rK τmp τmc f Q hj hrep hcov hn hcomp hfk
      hQ hrM hnorm =>
      intro Ω x root QK hinv hdvp hcur hget hrr hpa hpin hΓh hπ hrX hαX hVwf
      subst hΓh
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hfk
      have hkill : (Env.hctx Γ₀ Ω).killOpt none = Env.hctx Γ₀ Ω :=
        BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
      obtain ⟨f', hwP⟩ := read_write_exists hrM (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
      obtain ⟨Ω_n, hstep, hrl, hmb, hread, hnv, hpin'⟩ := fold_pass_hideNormF_m584A (w' := w) hinv
        hdvp hcur hget hrr hpa hpin hπ hrX hk hQ .refl hwP (fun T_d hT hk' => by
          rw [hkill, hαX]
          exact hnorm f' hwP T_d hT hk')
      exact ⟨Ω_n, hstep, hrl, .inr ⟨hmb, τ_p, w, hread, hnv, hpin'⟩⟩

/-! ### The NORM leaf of a congruence run -/

/-- **The NORM leaf when `t_M` keeps the subject's promise and current** (DR-RUN-C with congruence
    node steps `BC.SubtypeTF.mbCongDead_m595A`, crate NFF): the normed subject is below the dead
    `t_M = &r mut (τ_p | w)` at `∅` — the datum's second leaf disjunct. -/
theorem Value.normLeafCong_m597A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {r : Option Lifetime}
    (hd : BC.LftDead Γ r) (hwf : τ_p.WellFormed D Δ) :
    BC.SubtypeTF D Δ Γ ∅ (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).normMB_m597A.toBC
      (.mutBorrow (BC.LftVar.ofOpt r) τ_p w.toBC) := by
  have h := BC.SubtypeTF.mbCongDead_m595A (Α := ∅) (rX := none) (P := τ_p) (C := w.toBC) hd hwf
  simpa [Value.normMB_m597A, Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using h

/-! ### The top data, their producers, the run anywhere on the path -/

/-- Proof-only (round m597A): **the DR-RUN-G2 datum below an ACTIVATED container** — the container
    `u` read at `Q` (stored type `τ_s`, content `c`), the top level `V` at the loan spine `S` of `c`, the
    subject `Mv` at `PV` below `V`: a `DrChainG2` chain from `V` with a DEAD image `t_M` (well formed,
    valid), the subject forgettable (⊥-wrap terminal) or its normed form below `t_M` at `∅` (NORM
    terminal), and the container's re-check of the re-chosen `V'`. No goodness of `u` is read (the
    deadness of `t_M`'s region is the datum's; from goodness it is `Env.drDead_m576A`). -/
def Env.DrRunDG2A_m597A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q : PathElems) (c : Value) (τ_s : BC.Ty) (S : PathElems) (V : Value) (PV : PathElems)
    (Mv : Value) : Prop :=
  ∃ (r : Option Lifetime) (PM CM : BC.Ty) (V' : Value) (LV : BC.PathElems)
    (hsV : BC.Hops_m595A) (uV : BC.Ty),
    Env.DrChainG2_m595A D Δ (Env.hctx Γ Ω) Mv r PM CM
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c S) V V' PV LV hsV uV ∧
    (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC ∧
    (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).ValidLifetimes (Env.hctx Γ Ω) ∧
    BC.LftDead (Env.hctx Γ Ω) r ∧
    ((∃ Α₁, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₁ false Mv.toBC) ∨
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ Mv.normMB_m597A.toBC
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM)) ∧
    ∀ c', Write c S V' c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s

/-- Proof-only (round m597A): **the DR-RUN-G2 datum below an unanchored FOLD-FIELD container** — the
    field `f` (`k`) of the unanchored fold read at `Q₀`, the top level `V` at the loan spine `S` of `f`;
    as `Env.DrRunDG2A_m597A` with the field's re-check. -/
def Env.DrRunDG2F_m597A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q₀ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (τs : List BC.Ty)
    (ηs : List Lifetime) (k : Nat) (f : Value) (S : PathElems) (V : Value) (PV : PathElems)
    (Mv : Value) : Prop :=
  ∃ (r : Option Lifetime) (PM CM : BC.Ty) (V' : Value) (LV : BC.PathElems)
    (hsV : BC.Hops_m595A) (uV : BC.Ty),
    Env.DrChainG2_m595A D Δ (Env.hctx Γ Ω) Mv r PM CM
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f S) V V' PV LV hsV
      uV ∧
    (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC ∧
    (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).ValidLifetimes (Env.hctx Γ Ω) ∧
    BC.LftDead (Env.hctx Γ Ω) r ∧
    ((∃ Α₁, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₁ false Mv.toBC) ∨
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ Mv.normMB_m597A.toBC
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM)) ∧
    ∀ f', Write f S V' f' → ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- **DR-RUN-G2 below an activated container is a pass step with progress**
    (`fold_pass_drChildAG2_m597A`, then `fold_pass_drAfterG2_m597A`). -/
theorem fold_pass_drRunAG2_m597A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hpin : Ω.PinnablePath α₀ π_b)
    {Q S PV : PathElems} {u c V : Value} {τ_s : BC.Ty}
    (hπ : π_b.projs = Q ++ .loan :: (S ++ PV)) (hrK : Read root Q u)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hS : c.LoanSpineAlong false S) (hrV : Read c S V)
    (hdat : Env.DrRunDG2A_m597A D Δ Γ₀ Ω root Q c τ_s S V PV
      (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) :
    ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Env.DrG2Prog_m597A Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  obtain ⟨r, PM, CM, V', LV, hsV, uV, hch, htwf, htv, hrdead, hM, hacc⟩ := hdat
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hπV : π_b.projs = (Q ++ .loan :: S) ++ PV := by
    rw [hπ]
    simp
  have hpQ : root.PinAlong Q := Value.PinAlong.prefix (B := .loan :: (S ++ PV)) (hπ ▸ hpa)
  have hwfu := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine Q hpQ)
  have hwfV := Value.WellFormed.read_at_spine hrV (Value.actStored_wellFormed hs hc hwfu)
    (Value.LoanSpineAlong.foldedSpine S hS)
  obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV, hpin₁⟩ :=
    fold_pass_drChildAG2_m597A hinv hdvp hcur hget hrr hpa hpin hrdead htwf htv hch hπV hrK hs hc
      hS hrV hacc
  obtain ⟨Ω_n, hstep₂, hprog⟩ :=
    fold_pass_drAfterG2_m597A (A := A) hrdead htwf htv hM hch hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁
      hrr₁ hpa₁ hpin₁ hK₁ hπV hrV₁ hαV ((hwfV.weak hD).toBCWF)
  exact ⟨Ω_n, hstep.trans hstep₂, hprog.pre hrl hmb⟩

/-- **DR-RUN-G2 below an unanchored fold-field container is a pass step with progress**
    (`fold_pass_drChildFG2_m597A`, then `fold_pass_drAfterG2_m597A`). -/
theorem fold_pass_drRunFG2_m597A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hpin : Ω.PinnablePath α₀ π_b)
    {Q₀ S PV : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} {f V : Value}
    (hπ : π_b.projs = Q₀ ++ .field k :: (S ++ PV))
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (hS : f.LoanSpineAlong false S) (hrV : Read f S V)
    (hdat : Env.DrRunDG2F_m597A D Δ Γ₀ Ω root Q₀ T n αs τs ηs k f S V PV
      (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) :
    ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Env.DrG2Prog_m597A Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  obtain ⟨r, PM, CM, V', LV, hsV, uV, hch, htwf, htv, hrdead, hM, hacc⟩ := hdat
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hπV : π_b.projs = (Q₀ ++ .field k :: S) ++ PV := by
    rw [hπ]
    simp
  have hpQ : root.PinAlong Q₀ := Value.PinAlong.prefix (B := .field k :: (S ++ PV)) (hπ ▸ hpa)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine Q₀ hpQ)
  obtain ⟨hkv, hfk⟩ := List.getElem?_eq_some_iff.mp hf
  obtain ⟨hwff, -⟩ := hwfK.foldedField hkv
  rw [hfk] at hwff
  have hwfV := Value.WellFormed.read_at_spine hrV hwff (Value.LoanSpineAlong.foldedSpine S hS)
  obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV, hpin₁⟩ :=
    fold_pass_drChildFG2_m597A hinv hdvp hcur hget hrr hpa hpin hrdead htwf htv hch hπV hrK hf hS
      hrV hacc
  obtain ⟨Ω_n, hstep₂, hprog⟩ :=
    fold_pass_drAfterG2_m597A (A := A) hrdead htwf htv hM hch hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁
      hrr₁ hpa₁ hpin₁ hK₁ hπV hrV₁ hαV ((hwfV.weak hD).toBCWF)
  exact ⟨Ω_n, hstep.trans hstep₂, hprog.pre hrl hmb⟩

/-- Proof-only (round m597A): **a DR-RUN-G2 datum somewhere on the subject's path** — below an
    activated container read at a prefix of `π_b` (`Env.DrRunDG2A_m597A`), or below the field of an
    unanchored fold read at a prefix of `π_b` (`Env.DrRunDG2F_m597A`); `Mv` the subject. -/
def Env.DrG2On_m597A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (π_b : Path) (Mv : Value) : Prop :=
  (∃ (Q S PV : PathElems) (u c V : Value) (τ_s : BC.Ty), π_b.projs = Q ++ .loan :: (S ++ PV) ∧
    Read root Q u ∧ u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    c.LoanSpineAlong false S ∧ Read c S V ∧ Env.DrRunDG2A_m597A D Δ Γ Ω root Q c τ_s S V PV Mv) ∨
  (∃ (Q₀ S PV : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty)
      (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat) (f V : Value),
    π_b.projs = Q₀ ++ .field k :: (S ++ PV) ∧
    Read root Q₀ (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    f.LoanSpineAlong false S ∧ Read f S V ∧
    Env.DrRunDG2F_m597A D Δ Γ Ω root Q₀ T n αs τs ηs k f S V PV Mv)

/-- **A DR-RUN-G2 datum on the path is a pass step with `Env.PassProgress`'s body** (round m597A;
    `fold_pass_drRunAG2_m597A` / `fold_pass_drRunFG2_m597A`): `rlTrueCount` kept and `openMbCount`
    lowered (⊥-wrap / DEAD-RIGHT-F terminal), or both kept with the subject normed, invisible and
    pinnable (ActNORM / NORM-F terminal — DR-RUN-C). -/
theorem fold_pass_drG2On_m597A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hpin : Ω.PinnablePath α₀ π_b)
    (hJ : Env.DrG2On_m597A D Δ Γ₀ Ω root π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) :
    ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Env.PassProgressB_m582A Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  rcases hJ with ⟨Q, S, PV, u, c, V, τ_s, hπ, hrK, hs, hc, hS, hrV, hdat⟩ |
    ⟨Q₀, S, PV, T, n, αs, θ, τs, vs, ηs, φ, k, f, V, hπ, hrK, hf, hS, hrV, hdat⟩
  · obtain ⟨Ω_n, hstep, hprog⟩ :=
      fold_pass_drRunAG2_m597A hinv hdvp hcur hget hrr hpa hpin hπ hrK hs hc hS hrV hdat
    exact ⟨Ω_n, hstep, hprog.toB⟩
  · obtain ⟨Ω_n, hstep, hprog⟩ :=
      fold_pass_drRunFG2_m597A hinv hdvp hcur hget hrr hpa hpin hπ hrK hf hS hrV hdat
    exact ⟨Ω_n, hstep, hprog.toB⟩

/-! ### The (Reached) class: into `V`'s header image (round m597A) -/

/-- The node at a multi-hop location names only lifetimes of the whole type. -/
theorem Value.atLsLifetimes_m597A {σ u : BC.Ty} {P : BC.PathElems} {hs : BC.Hops_m595A}
    (h : BC.Ty.AtLs_m595A σ P hs u) : u.lifetimes ⊆ σ.lifetimes := by
  induction h with
  | x h => exact h.lifetimes_subset
  | hop hP hj _ ih =>
      intro y hy
      apply hP.lifetimes_subset
      simp only [BC.Ty.lifetimes]
      exact Finset.mem_union_right _
        (BC.Tys.mem_foldl_lifetimes (List.mem_of_getElem? hj) (ih hy))

/-- **The container's re-check of a re-chosen `V` from RES-DESC-F's reached data** (round m597A;
    the (Reached) clause of w2's `Env.JAboveLeftR_m596B`): the reached data's semantic rebuild at `V`
    (`hreb`) and a two-path multi-hop decomposition of `V.toBC ≤ t` down to `V`'s stale image `u_V`
    whose target leaf IS `t_M` (`hcg`): every `V'` whose view is `V.toBC[u_V ↦ t_M]` re-checks against
    the container's stored type (one-sided rebuild `BC.CongrLs_m595A.replaceS`, leaf Refl). -/
theorem Env.reachedRecheck_m597A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {root c V V' : Value} {Q S : PathElems} {τ_s t uV : BC.Ty} {Α' Β : BC.LftSet}
    {LV Pt : BC.PathElems} {hsV hsT : BC.Hops_m595A} {r : Option Lifetime} {PM CM : BC.Ty}
    (hreb : ∀ N' c', Write c S N' c' → BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t →
      BC.SubtypeTF D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q) c'.toBC τ_s)
    (hcg : BC.CongrLs_m595A D Δ.toBC Γh Α' V.toBC t LV Pt hsV hsT uV
      (.mutBorrow (BC.LftVar.ofOpt r) PM CM) Β)
    (hview : BC.Ty.ReplLs_m595A V.toBC LV hsV uV (.mutBorrow (BC.LftVar.ofOpt r) PM CM) V'.toBC)
    (hcu : BC.Compat D uV (.mutBorrow (BC.LftVar.ofOpt r) PM CM))
    (htwf : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC) :
    ∀ c', Write c S V' c' →
      BC.Subtype D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q) c'.toBC τ_s :=
  fun c' hw => (hreb V' c' hw (hcg.replaceS htwf htwf hcu (.refl rfl) hview)).toSubtype

/-- **`t_M` taken in the reached image is dead** (round m597A): its lifetimes are the reached image
    `t`'s, hence the GOOD container's (`t.lifetimes ⊆ τ_s.lifetimes`, `τ_s` NormBad-free), and its
    region is below the subject's view or dead (`Env.drDead_m576A`). -/
theorem Env.reachedDead_m597A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} {a : Lifetime}
    {σ t τ_s uV : BC.Ty} {Α' Β : BC.LftSet} {LV Pt : BC.PathElems} {hsV hsT : BC.Hops_m595A}
    {r : Option Lifetime} {PM CM : BC.Ty}
    (hgood : ∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad Γh a (some y)) (htl : t.lifetimes ⊆ τ_s.lifetimes)
    (hcg : BC.CongrLs_m595A D Δ.toBC Γh Α' σ t LV Pt hsV hsT uV
      (.mutBorrow (BC.LftVar.ofOpt r) PM CM) Β)
    (hle : BC.LftLe Γh r (some a) ∨ BC.LftDead Γh r) : BC.LftDead Γh r :=
  Env.drDead_m576A hgood ((Value.atLsLifetimes_m597A hcg.readT).trans htl) hle

/-- **The (Reached) class, assembled** (round m597A): at a GOOD activated container (`τ_s`
    NormBad-free for the subject's view `a`), RES-DESC-F's reached data at `V` (`hreb`, `htl`), the
    descent into `V`'s header image ending congruently at `V`'s stale image `u_V` with a
    mutable-borrow image `t_M = &r mut (PM | CM)` below `a` or dead (`hcg`, `hle`) — m592I's step 3,
    congruent outcome —, the chain below `V` with that image (`hch`), `t_M` well formed and valid, and
    the leaf (`hM`) give the DR-RUN-G2 datum `Env.DrRunDG2A_m597A` (hence a pass step,
    `fold_pass_drRunAG2_m597A`). -/
theorem Env.reachedDG2A_m597A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {root c V V' Mv : Value} {Q S PV : PathElems} {τ_s t uV : BC.Ty} {Α' Β : BC.LftSet}
    {LV Pt : BC.PathElems} {hsV hsT : BC.Hops_m595A} {r : Option Lifetime} {PM CM : BC.Ty}
    {a : Lifetime}
    (hgood : ∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx Γ Ω) a (some y))
    (htl : t.lifetimes ⊆ τ_s.lifetimes)
    (hreb : ∀ N' c', Write c S N' c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N'.toBC t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s)
    (hcg : BC.CongrLs_m595A D Δ.toBC (Env.hctx Γ Ω) Α' V.toBC t LV Pt hsV hsT uV
      (.mutBorrow (BC.LftVar.ofOpt r) PM CM) Β)
    (hle : BC.LftLe (Env.hctx Γ Ω) r (some a) ∨ BC.LftDead (Env.hctx Γ Ω) r)
    (hch : Env.DrChainG2_m595A D Δ (Env.hctx Γ Ω) Mv r PM CM
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c S) V V' PV LV hsV uV)
    (htwf : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC)
    (htv : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).ValidLifetimes (Env.hctx Γ Ω))
    (hM : (∃ Α₁, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₁ false Mv.toBC) ∨
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ Mv.normMB_m597A.toBC
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM)) :
    Env.DrRunDG2A_m597A D Δ Γ Ω root Q c τ_s S V PV Mv :=
  ⟨r, PM, CM, V', LV, hsV, uV, hch, htwf, htv, Env.reachedDead_m597A hgood htl hcg hle, hM,
    Env.reachedRecheck_m597A hreb hcg hch.view hch.shape.2.2.1 htwf⟩

end BorrowCheck.LLBCA

end
