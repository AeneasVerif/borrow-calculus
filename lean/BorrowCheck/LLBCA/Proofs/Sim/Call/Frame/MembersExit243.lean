module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ExitP3X
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersRun229
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkP3D

/-!
# The member fact across the exit pass and the post-phase walk (round m243A, M3)

Round M3 of `reports/bc3-wC-m210.md` Checkpoint 6: P3-N (`Env.TrackedUnexposed`, every family)
and the member fact (`Env.MembersUnexposed_m210C`, P3-N at the member lifetimes) across each step
kind of the End's exit pass and of the post-phase walk.

* **Member lifetimes** depend on the anchor pairs only (`Env.memLfts_congr_m243A`); every step
  below keeps them (each step's `facts` / carry lemma states `Ω'.anchors = Ω.anchors`), so a
  family-agnostic P3-N transport is a member transport (`Env.MembersUnexposed_m210C.of_tuN_m243A`).
* **The exit pass** (the P3-N twins of `Call/Frame/ExitP3X.lean`'s P3-X transports): the pins
  of policy P, DEMOTE, W-DR, WRAP-V and the terminal WRAP (activated arm, field arm, ENCL-WRAP)
  write a node no folded spine passes (`Env.TrackedUnexposed.envWrite_leaf`); NORM and ActNORM
  rewrite a view (`envWrite_same`); LOWER and ActLOWER change an anchor's types up to skeleton
  (`Env.TrackedUnexposed.envWrite_sameSkel_m243A`). No row, no hypothesis.
* **The post-phase walk**: a DEAD-RIGHT-F step (gated or not) writes a dead borrow
  (`envWrite_leaf`); an ARL-LIFT step writes `SL(…SL(ARL(N)))`, whose borrows are in activated
  content (`Value.mbBuried_shrWrapArl_m243A`, `Env.TrackedUnexposed.selfWrite`); a W step whose
  write is the plain leaf write (⊥, VML, `RL(false)`, ARL; the leaf kinds at the anchor) by
  `selfWrite` (`Value.WrapLeaf.mbBuried_m243A`). **The chain step** (`Value.RaiseWrap.step`)
  raises inner headers: `reports/bc3-wC-m240.md` (crate KF2P) shows the exact raise UN-BURIES
  an outer borrow, so the fact is not preserved by it as it stands. It is kept under the
  certificate clause "positions deep below ⊥ (off the leaf) stay deep below ⊥"
  (`Value.RaiseLocal_m224B`-style; hypothesis `hkb` of `Env.PostWalkStepW.tuN_m243A`), through the
  decomposition of a raise into its leaf write and a chain of header writes
  (`Value.RaiseWrap.hdrChain`, `Env.TrackedUnexposed.raiseWrite_m243A`).

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/- Round m252B: the member-lifetime congruence, the P3-N write twins, the exit-pass P3-N
   transports and their member forms (`Env.memLfts_congr_m243A` … `pinStable_m243A`) moved,
   unchanged, to `Call/Frame/MembersExitPass252.lean` (below `Reorg/EndLifetimes/ExitLive.lean`, so
   that the exit pass's step contract carries the member fact). -/

/-! ### The post-phase walk -/

/-- **The borrows of a walk leaf's node are buried** (`Value.MBBuried_m53A`): a `⊥`, a VML and
    `RL(false)` are passed by no folded spine; the borrows below an ARL are in its activated
    content. -/
theorem Value.WrapLeaf.mbBuried_m243A (lf : Value.WrapLeaf) (c : Value) :
    (lf.node c).MBBuried_m53A := by
  intro X ℓ α₀ α τ_p_0 τ_p w hr
  cases lf with
  | bot τ_b =>
      refine .inl fun hs => ?_
      cases X with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e X => simp [Value.WrapLeaf.node, Value.FoldedSpineAlong] at hs
  | vml ρ τ_N =>
      refine .inl fun hs => ?_
      cases X with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e X => simp [Value.WrapLeaf.node, Value.FoldedSpineAlong] at hs
  | res ℓ₁ α₁ τ₁ v₁ vis β₀ β τ_f τs_l =>
      refine .inl fun hs => ?_
      cases X with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e X => simp [Value.WrapLeaf.node, Value.FoldedSpineAlong] at hs
  | arl α' τ_p' τ_c' β' X₀ =>
      refine .inr ?_
      cases X with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e X =>
          obtain ⟨y, hy, -⟩ := Read.cons_iff.mp hr
          cases e with
          | loan =>
              exact ⟨[], X, _, rfl, .base rfl rfl, .inr ⟨α', τ_p', τ_c', β', X₀, c, rfl⟩⟩
          | var | deref | cycle | bot | field | ifThenElse =>
              simp [Value.WrapLeaf.node, Value.childAt] at hy

/-- **The borrows of `SL(…SL(ARL(N)))` are in the ARL's activated content** (the node an
    ARL-LIFT writes). -/
theorem Value.mbBuried_shrWrapArl_m243A :
    ∀ (L : List (LoanId × Option Lifetime)) (α' β' : Option Lifetime) (τ_p' τ_c' X : BC.Ty)
      (N : Value), (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N)).MBBuried_m53A
  | [], α', β', τ_p', τ_c', X, N => by
      simpa [Value.shrWrap_m117C, Value.WrapLeaf.node] using
        Value.WrapLeaf.mbBuried_m243A (.arl α' τ_p' τ_c' β' X) N
  | (ℓ₀, γ) :: L, α', β', τ_p', τ_c', X, N => by
      intro Y ℓ α₀ α τ_p_0 τ_p w hr
      cases Y with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e Y =>
          obtain ⟨y, hy, hyr⟩ := Read.cons_iff.mp hr
          cases e with
          | loan =>
              simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hy
              subst hy
              rcases Value.mbBuried_shrWrapArl_m243A L α' β' τ_p' τ_c' X N Y ℓ α₀ α τ_p_0 τ_p w
                hyr with hns | ⟨Q₀, R, u, hY, hru, hu⟩
              · exact .inl fun hs => hns (by simpa [Value.shrWrap_m117C, Value.FoldedSpineAlong]
                  using hs)
              · exact .inr ⟨.loan :: Q₀, R, u, by rw [hY]; rfl,
                  Read.cons_iff.mpr ⟨_, rfl, hru⟩, hu⟩
          | var | deref | cycle | bot | field | ifThenElse =>
              simp [Value.shrWrap_m117C, Value.childAt] at hy

/-- **P3-N across a DEAD-RIGHT-F step** (`Env.FoldDeadRightAt`, the walk's DRG step, gated or
    not): the dead borrow is passed by no folded spine. -/
theorem Env.FoldDeadRightAt.tuN_m243A {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.FoldDeadRightAt D Δ Γ i Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, -, hrK, hwK, -, hrN, hwP, -, -, -, -, -, rfl⟩ := h
  obtain ⟨-, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrN hwP
  exact hP3.leafWrite_m243A hget hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
    (fun _ _ _ _ _ _ h => by cases h)

/-- **P3-N across the walk's gated DEAD-RIGHT-F step.** -/
theorem Env.PostWalkStepDRG.tuN_m243A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepDRG D Δ Γ Tr Ω Ω')
    (L Φ : Nat → Finset Lifetime) (hP3 : Env.TrackedUnexposed D L Φ Ω) :
    Env.TrackedUnexposed D L Φ Ω' :=
  let ⟨_, hfd, _⟩ := h
  hfd.tuN_m243A L Φ hP3

/-- A shared-loan wrap of a node holding no live reservation holds none (round m284A). -/
theorem Value.not_holds_shrWrap_m284A : ∀ (L : List (LoanId × Option Lifetime)) {w : Value},
    ¬ w.HoldsLiveRes → ¬ (Value.shrWrap_m117C L w).HoldsLiveRes
  | [], _, h => h
  | (_, _) :: L, _, h => Value.not_holds_shrWrap_m284A L h

/-- **P3-N across ARL-LIFT** (`Env.PostWalkStepAL_m140D`): the written `SL(…SL(ARL(N)))` keeps
    every borrow of `N` in activated content (`Env.TrackedUnexposed.selfWrite`). -/
theorem Env.PostWalkStepAL_m140D.tuN_m243A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω')
    (L Φ : Nat → Finset Lifetime) (hP3 : Env.TrackedUnexposed D L Φ Ω) :
    Env.TrackedUnexposed D L Φ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, Lw, α', β', τ_p', τ_c',
    X, f', -, hget, -, hrK, hwK, -, -, -, hrN, hwP, -, -, -, -, -, -, -, rfl, -⟩ := h
  obtain ⟨-, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrN hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact hP3.selfWrite (π_l := ⟨i, _⟩) (.base hl hw rfl)
    (Value.mbBuried_shrWrapArl_m243A Lw α' β' τ_p' τ_c' X N)
    (Value.not_holds_shrWrap_m284A Lw fun h => h)

/-! ### A raise: its leaf write, then header writes -/

/-- **A mutable borrow on a folded spine outside activated content after a header write was one
    before**, at the same path (reads by `Write.hdr_read`, folded spines by
    `Value.FoldedSpineAlong.hdr` reversed, activated contents by `Value.InArlArbContent.hdr`). Deep
    `⊥` is not transported here: the raise's clause speaks of it. -/
theorem Value.HdrStep.spineBack_m243A {root root' x x' : Value} {Z S : PathElems}
    (hw : Write root Z x' root') (hr : Read root Z x) (hx : Value.HdrStep x x')
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hm : Read root' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hs : root'.FoldedSpineAlong S)
    (ha : ¬ root'.InArlArbContent S) :
    ∃ w₀, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ root.FoldedSpineAlong S ∧
      ¬ root.InArlArbContent S := by
  obtain ⟨n, hrn, hcase⟩ := Write.hdr_read hw hr hx hm
  obtain ⟨w₀, rfl⟩ : ∃ w₀, n = .mutBorrow ℓ α₀ α τ_p_0 τ_p w₀ := by
    rcases hcase with rfl | ⟨Z', -, hwZ, hrZ⟩
    · exact ⟨w, rfl⟩
    · cases Z' with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hwZ
          obtain ⟨_, _, _, _, _, _, _, _, _, -, he⟩ := hx
          cases he
      | cons e Z' =>
          exact Write.mutBorrow_fwd_tuD (Write.reverse_tuD hwZ hrZ) (List.cons_ne_nil _ _)
  exact ⟨w₀, hrn, Value.FoldedSpineAlong.hdr (Write.reverse_tuD hw hr) hw.readback hx.symm hs,
    fun ha₀ => ha (ha₀.hdr hw hr hx)⟩

/-- `Value.HdrStep.spineBack_m243A` along a chain of header writes. -/
theorem Value.HdrChain.spineBack_m243A {r out : Value} (hch : Value.HdrChain r out) :
    ∀ {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {w : Value}, Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → out.FoldedSpineAlong S →
      ¬ out.InArlArbContent S →
      ∃ w₀, Read r S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ r.FoldedSpineAlong S ∧
        ¬ r.InArlArbContent S := by
  induction hch with
  | refl v => exact fun hm hs ha => ⟨_, hm, hs, ha⟩
  | step hrZ hx hwZ _ ih =>
      intro S ℓ α₀ α τ_p_0 τ_p w hm hs ha
      obtain ⟨w₁, hm₁, hs₁, ha₁⟩ := ih hm hs ha
      exact Value.HdrStep.spineBack_m243A hwZ hrZ hx hm₁ hs₁ ha₁

/-- **P3-N across a raise at a binding: its leaf write, then a chain of header writes** (round
    m243A), given the certificate clause `hkb` ("a position deep below `⊥` off the leaf stays deep
    below `⊥`"): an exposed borrow after the raise is, after the leaf write, on a folded spine and
    outside activated content (`Value.HdrChain.spineBack_m243A`); below the leaf it is buried
    (`Value.WrapLeaf.mbBuried_m243A`); elsewhere its head, spine and activated content pull back
    across the leaf write, and its deep `⊥` by `hkb`. -/
theorem Env.TrackedUnexposed.raiseWrite_m243A {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {i : Nat} {b : BC.Binder} {root r out c : Value} {W : PathElems} {lf : Value.WrapLeaf}
    (h : Env.TrackedUnexposed D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W (lf.node c) r) (hch : Value.HdrChain r out)
    (hkb : ∀ S, ¬ W <+: S → root.BelowBotD D S → out.BelowBotD D S) :
    Env.TrackedUnexposed D L Φ (Ω.update i out) := by
  obtain ⟨n, hrn⟩ := Write.read_source_tuD hw
  refine h.update hget fun k x _ S ℓ α₀ α τ_p_0 τ_p w hm htr hx => ?_
  obtain ⟨w₁, hm₁, hs₁, ha₁⟩ := hch.spineBack_m243A hm hx.1 hx.2.2
  by_cases hWS : W <+: S
  · exfalso
    obtain ⟨X, rfl⟩ := hWS
    obtain ⟨m, hmr, hmX⟩ := Read.split hm₁
    obtain rfl := Read.det hmr hw.readback
    rcases Value.WrapLeaf.mbBuried_m243A lf c X ℓ α₀ α τ_p_0 τ_p w₁ hmX with hns |
      ⟨Q₀, R, u, hX, hru, hu⟩
    · exact hns ((Value.FoldedSpineAlong.append_iff_tuD hmr).mp hs₁).2
    · exact ha₁ ⟨W ++ Q₀, R, u, by rw [hX, List.append_assoc], hmr.append hru, hu⟩
  · obtain ⟨w₀, hr₀, -⟩ := Write.mutBorrow_back_m55A hw hrn hm₁ hWS
    refine ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hr₀, htr, ?_, fun hb => hx.2.1 (hkb S hWS hb),
      fun ha => ha₁ (ha.write_tuD hw hWS)⟩
    exact Value.FoldedSpineAlong.write_tuD hs₁ (Write.reverse_tuD hw hrn)
      fun e Y he => hWS ⟨e :: Y, he.symm⟩

/-- **P3-N across the plain leaf write of a walk step** (no raise: the leaf kinds at the anchor,
    whose header the step keeps): `Env.TrackedUnexposed.selfWrite` on
    `Value.WrapLeaf.mbBuried_m243A`. No hypothesis. -/
theorem Env.TrackedUnexposed.walkLeafWrite_m243A {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {i : Nat} {b : BC.Binder} {root out c : Value} {W : PathElems} {lf : Value.WrapLeaf}
    (h : Env.TrackedUnexposed D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W (lf.node c) out) : Env.TrackedUnexposed D L Φ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact h.selfWrite (π_l := ⟨i, W⟩) (.base hl hw rfl) (Value.WrapLeaf.mbBuried_m243A lf c)
    (by cases lf with | bot | vml | res | arl => exact fun h => h)

/-- Proof-only (round m243A): **the certificate clause of a walk step** ("positions deep below
    `⊥` stay deep below `⊥`", `Value.RaiseLocal_m224B`-style, in its root form): for the step's
    data (binding `i`, anchor `K` at `Q`, the raise's path `P`, leaf `lf` over `c`), when the
    step's write is NOT the plain leaf write (a chain step: inner headers raised), every position
    deep below `⊥` off the leaf is still deep below `⊥` after the step. Vacuous for a step whose
    write is the plain leaf write. -/
def Env.WalkChainKB_m243A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∀ (i : Nat) (x : String) (root out : Value) (Q P : PathElems) (K K' c : Value)
    (lf : Value.WrapLeaf),
    Ω.bindings[i]? = some (.named x, root) → Read root Q K →
    Value.RaiseWrap D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) K K' P c lf →
    Write root Q K' out → Ω' = Ω.update i out → ¬ Write root (Q ++ P) (lf.node c) out →
    ∀ S, ¬ (Q ++ P) <+: S → root.BelowBotD D S → out.BelowBotD D S

/-- **P3-N across a W step of the post-phase walk** (`Env.PostWalkStepW`): a plain leaf write
    (the leaf kinds at the anchor) by `Env.TrackedUnexposed.walkLeafWrite_m243A`, with no
    hypothesis; a chain step (`Value.RaiseWrap.step`: inner headers raised), decomposed into its
    leaf write and a chain of header writes (`Value.RaiseWrap.hdrChain`, `Value.HdrChain.lift`),
    under the certificate clause `hkb` (`Env.WalkChainKB_m243A`) by
    `Env.TrackedUnexposed.raiseWrite_m243A`. The clause is NOT a theorem for the exact raise of
    the current `Value.RaiseWrap.step` (`reports/bc3-wC-m240.md`, crate KF2P: the raise un-buries
    an outer borrow). -/
theorem Env.PostWalkStepW.tuN_m243A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepW D Δ Γ Tr Ω Ω')
    (hkb : Env.WalkChainKB_m243A D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, -, hrK, hrw,
    -, -, -, -, -, -, -, hwK, rfl, -⟩ := h
  by_cases hleaf : Write root (Q ++ P) (lf.node c) out
  · exact hP3.walkLeafWrite_m243A hget hleaf
  · obtain ⟨K'', hwKK, hchK⟩ := hrw.hdrChain
    obtain ⟨r, hwr⟩ := read_write_exists hrK K''
    exact hP3.raiseWrite_m243A hget (Write.append hrK hwKK hwr)
      (hchK.lift hwr.readback (Write.overwrite hwr hwK))
      (hkb i x root out Q P _ _ c lf hget hrK hrw hwK rfl hleaf)

/-- **P3-N across a step of the post-phase walk** (`Env.PostWalkStep`): W (under the chain
    clause), gated DEAD-RIGHT-F, ARL-LIFT. -/
theorem Env.PostWalkStep.tuN_m243A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStep D Δ Γ Tr Ω Ω')
    (hkb : Env.WalkChainKB_m243A D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' := by
  rcases h with hW | hDR | hAL | hAW | hRD | hFF | hRC
  · exact hW.tuN_m243A hkb L Φ hP3
  · exact hDR.tuN_m243A L Φ hP3
  · exact hAL.tuN_m243A L Φ hP3
  · exact hP3.of_outFrames_eq_m244B hAW.outFrames_eq
  · exact hP3.of_outFrames_eq_m244B hRD.outFrames_eq
  · exact hP3.of_outFrames_eq_m244B hFF.outFrames_eq
  · exact hP3.of_outFrames_eq_m244B hRC.outFrames_eq

/-- **The member fact across a step of the post-phase walk** (anchors kept, as the walk's carry
    states), under the chain clause for a chain step. -/
theorem Env.MembersUnexposed_m210C.postWalkStep_m243A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.MembersUnexposed_m210C D Γ Ω)
    (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω') (hkb : Env.WalkChainKB_m243A D Δ Γ Ω Ω')
    (ha : Ω'.anchors = Ω.anchors) : Env.MembersUnexposed_m210C D Γ Ω' :=
  h.of_tuN_m243A (fun L Φ => hs.tuN_m243A hkb L Φ) ha

/-! ### The consumers of the member fact (ports of m202C's scratch, `reports/bc3-wC-m202.md`) -/

/-- Deep below `⊥` is closed under extension of the path (m202C's `Value.BelowBotD.append_m202C`). -/
theorem Value.BelowBotD.append_m243A {root : Value} {S : PathElems} (h : root.BelowBotD D S)
    (T : PathElems) : root.BelowBotD D (S ++ T) := by
  obtain ⟨Q, v, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  exact ⟨Q, v, τ, S₁, S₂ ++ T, A, by simp [List.append_assoc], hanc, hst⟩

/-- **E4's residue for W and ARL-LIFT from (I-mem)** (m202C's `Env.CrossedUnburied.noMember_m202C`):
    a borrow crossed by a leaf path with `Env.CrossedUnburied` (a conjunct of `Env.PostWalkStepW`
    and `Env.PostWalkStepAL_m140D`), at a folded-spine position of an outer binding, is no
    member. -/
theorem Env.CrossedUnburied.noMember_m243A {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String}
    {root : Value} {Pleaf : PathElems} (hbur : Env.MembersBuried_m210C D Γ Ω)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hi : Ω.curFrame.bindings.length ≤ i)
    (hu : Env.CrossedUnburied D Ω i root Pleaf) {P₁ P₂ : PathElems} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} (hP : Pleaf = P₁ ++ .deref :: P₂)
    (hr : Read root P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hsp : root.FoldedSpineAlong P₁) :
    ¬ Env.Member_m210C Γ Ω ⟨i, P₁⟩ α₀ a := by
  intro hm
  obtain ⟨h1, h2⟩ := hu P₁ P₂ ℓ α₀ (some a) τ_p_0 τ_p w hP hr hi
  rcases hbur ⟨i, P₁⟩ x root ℓ α₀ a τ_p_0 τ_p w hget hr hsp hm with h | h
  · exact h1 h
  · exact h2 h

/-- The same from the carried member fact (`Env.MembersUnexposed_m210C.buried`). -/
theorem Env.CrossedUnburied.noMemberU_m243A {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String}
    {root : Value} {Pleaf : PathElems} (hmu : Env.MembersUnexposed_m210C D Γ Ω)
    (hview : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → a ∈ Γ.live ∨ a ∈ Ω.hidden)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hi : Ω.curFrame.bindings.length ≤ i)
    (hu : Env.CrossedUnburied D Ω i root Pleaf) {P₁ P₂ : PathElems} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} (hP : Pleaf = P₁ ++ .deref :: P₂)
    (hr : Read root P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hsp : root.FoldedSpineAlong P₁) :
    ¬ Env.Member_m210C Γ Ω ⟨i, P₁⟩ α₀ a :=
  Env.CrossedUnburied.noMember_m243A (hmu.buried hview) hget hi hu hP hr hsp

/-- At an anchor deep below a `⊥` of an outer binding, a leaf path crossing a mutable borrow at
    or below the anchor does not satisfy `Env.CrossedUnburied` (m202C's
    `Env.CrossedUnburied.false_belowBot_m202C`). -/
theorem Env.CrossedUnburied.false_belowBot_m243A {Ω : Env} {i : Nat} {root : Value}
    {Q S P₂ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hi : Ω.curFrame.bindings.length ≤ i) (hbb : root.BelowBotD D Q)
    (hr : Read root (Q ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ¬ Env.CrossedUnburied D Ω i root ((Q ++ S) ++ .deref :: P₂) := fun hu =>
  (hu (Q ++ S) P₂ ℓ α₀ α τ_p_0 τ_p w rfl hr hi).left (hbb.append_m243A S)

/-- **What the gate gives a DEAD-RIGHT-F step at a buried anchor** (m202C's
    `Env.DrStepGated_m20w3.all_of_belowBot_m202C`): when the fold the step rewrites is deep below
    a `⊥` of an outer binding, the first disjunct of `Env.WalkGate` selects every crossed borrow,
    so the gate gives the crossing fact at every crossed borrow, member or not (round m391A, R-G:
    the gate's conclusion is the crossing fact itself, no longer the syntactic good case). -/
theorem Env.DrStepGated_m20w3.all_of_belowBot_m243A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} {i : Nat}
    (hG : Env.DrStepGated_m20w3 D Δ Γ Tr Ω i Ω') (hi : Ω.curFrame.bindings.length ≤ i)
    {x : String} {root out : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems}
    {f' C nd : Value} (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out)
    (hΩ : Ω' = Ω.update i out) (hrc : Read vs[k] P C) (hwP : Write vs[k] P nd f')
    (hPs : vs[k].LoanSpineAlong false P) (hbb : root.BelowBotD D Q) {P₁ P₂ : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w w' : Value} (hP : P = P₁ ++ .deref :: P₂)
    (hr : Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hr' : Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) {G : BC.LftCtx}
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) G) (ht : HasType D Δ G ∅ w τ_p) :
    HasType D Δ G ∅ w' τ_p :=
  hG x root out Q T n αs θ₀ τs vs ηs φ k hk P f' C nd hget hrK hwK hΩ hrc hwP hPs P₁ P₂ ℓ α₀ α
    τ_p_0 τ_p w w' hP hr hr' (.inl (.inl ⟨hi, hbb⟩)) G hle ht

/-- Proof-only (m202C's `Env.DrgCrossesNoMember_m202C`): **E4's residue for the gated
    DEAD-RIGHT-F step**: at an outer anchor that is NOT deep below a `⊥`, the step crosses no
    member (at a buried anchor the gate serves every crossed borrow,
    `Env.DrStepGated_m20w3.all_of_belowBot_m243A`). -/
def Env.DrgCrossesNoMember_m243A (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (root : Value) (Q : PathElems) (k : Nat) (f : Value) (P : PathElems) : Prop :=
  Ω.curFrame.bindings.length ≤ i → ¬ root.BelowBotD D Q →
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    P = P₁ ++ .deref :: P₂ → Read f P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    ¬ Env.Member_m210C Γ Ω ⟨i, Q ++ .field k :: P₁⟩ α₀ a

/-- **(I-mem) gives it** (m202C's `Env.MembersBuried_m202C.drgNoMember`) when the crossed borrow is
    on a folded spine and is neither buried through the anchor's own field nor in activated
    content (`hown`). -/
theorem Env.MembersBuried_m210C.drgNoMember_m243A {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {k : Nat} {f : Value} {P : PathElems}
    (hbur : Env.MembersBuried_m210C D Γ Ω) (hget : Ω.bindings[i]? = some (.named x, root))
    (hf : Read root (Q ++ [.field k]) f)
    (hsp : ∀ P₁ P₂, P = P₁ ++ .deref :: P₂ → root.FoldedSpineAlong (Q ++ .field k :: P₁))
    (hown : ∀ P₁ P₂, P = P₁ ++ .deref :: P₂ →
      ¬ root.BelowBotD D (Q ++ .field k :: P₁) ∧ ¬ root.InArlArbContent (Q ++ .field k :: P₁)) :
    Env.DrgCrossesNoMember_m243A D Γ Ω i root Q k f P := by
  intro _ _ P₁ P₂ ℓ α₀ a τ_p_0 τ_p w hP hr hm
  have hr' : Read root (Q ++ .field k :: P₁) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    have := hf.append hr
    simpa [List.append_assoc] using this
  rcases hbur ⟨i, Q ++ .field k :: P₁⟩ x root ℓ α₀ a τ_p_0 τ_p w hget hr' (hsp P₁ P₂ hP) hm with
    h | h
  · exact (hown P₁ P₂ hP).left h
  · exact (hown P₁ P₂ hP).right h

end BorrowCheck.LLBCA

end
