module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkReveal298
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkNamed312
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersWalk252

/-!
# The tracked-free fact along the post-phase walk, and the covers without the row (round m312A)

`reports/bc3-wA-m312.md`. Along every step of the post-phase walk the carried fact
`Env.TrackedFree_m312A` (P3-N's twin for fold headers and live reservations) is kept:
* a direct write step (the plain leaf write), a gated DEAD-RIGHT-F step and an ARL-LIFT step write
  a node whose exposed positions name nothing (`Value.BuryingLeaf_m312A`:
  `Value.WrapLeaf.buryingLeaf_m312A`, the dead borrow, `SL…SL(ARL(N))`), so
  `Env.TrackedFree_m312A.directWrite_m312A` applies;
* a chain step reads the step's chain clause (`Env.WalkNamed_m312A`, owed only by the open row
  `Env.ProgressOpen.candidateT_m206C`).
With it, at the uses (tracked lifetimes frozen, hence not hidden):
* RES-L (`Env.WalkResL_m298B`) holds (`Env.TrackedFree_m312A.walkResL_m312A`: a tracked live
  reservation is not exposed, i.e. landed by `Value.LandedAt`'s first three disjuncts);
* a VML leaf of a tracked `ρ` at an outer binding is impossible (m308C's `case4_closed`, on the
  step's own decomposition: the clause names `ρ` at an exposed strict prefix of the leaf path,
  which the fact excludes), so the covers carry `Env.PostWalkStepW.revealCarry_m312A` needs no
  row.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The written nodes of the walk name nothing at an exposed position -/

/-- **A walk leaf names nothing at an exposed position**: `⊥(some c)`, `VML`, `RL(false)` have no
    folded spine below them and name nothing; below an `ARL` a folded spine enters its content. -/
theorem Value.WrapLeaf.buryingLeaf_m312A (lf : Value.WrapLeaf) (c : Value) :
    (lf.node c).BuryingLeaf_m312A := by
  refine ⟨fun X v a hr hn hsp => ?_, lf.not_holdsLiveRes_m252B c⟩
  cases X with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exfalso
      cases lf with
      | bot => simp [Value.WrapLeaf.node, Value.SpineNames_m312A] at hn
      | vml => simp [Value.WrapLeaf.node, Value.SpineNames_m312A] at hn
      | res => simp [Value.WrapLeaf.node, Value.SpineNames_m312A] at hn
      | arl => simp [Value.WrapLeaf.node, Value.SpineNames_m312A] at hn
  | cons e X =>
      cases lf with
      | bot => cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.WrapLeaf.node, Value.FoldedSpineAlong] at hsp
      | vml => cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.WrapLeaf.node, Value.FoldedSpineAlong] at hsp
      | res => cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.WrapLeaf.node, Value.FoldedSpineAlong] at hsp
      | arl α' τ_p' τ_c' β' X' =>
          cases e with
          | loan =>
              exact ⟨[], X, _, rfl, .base rfl rfl, .inr ⟨α', τ_p', τ_c', β', X', c, rfl⟩⟩
          | var | deref | cycle | bot | field | ifThenElse =>
              simp [Value.WrapLeaf.node, Value.FoldedSpineAlong] at hsp

/-- The dead borrow of a DEAD-RIGHT-F step names nothing at an exposed position. -/
theorem Value.buryingLeaf_deadMutBorrow_m312A {β : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty}
    {C : Value} : (Value.deadMutBorrow β τ₁ τ₂ τ₃ τ₄ (some C)).BuryingLeaf_m312A := by
  refine ⟨fun X v a hr hn hsp => ?_, by simp [Value.HoldsLiveRes]⟩
  cases X with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      simp [Value.SpineNames_m312A] at hn
  | cons e X =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at hsp

/-- The ARL-LIFT wrapper `SL…SL(ARL(N))` names nothing at an exposed position: its shared loans and
    its `ARL` name nothing, and below the `ARL` a folded spine enters its content. -/
theorem Value.buryingLeaf_shrWrapArl_m312A {α' β' : Option Lifetime} {τ_p' τ_c' X' : BC.Ty}
    {N : Value} : ∀ (Ls : List (LoanId × Option Lifetime)),
    (Value.shrWrap_m117C Ls (.activatedResLoan α' τ_p' τ_c' β' X' N)).BuryingLeaf_m312A
  | [] => (Value.WrapLeaf.arl α' τ_p' τ_c' β' X').buryingLeaf_m312A N
  | (ℓ, γ) :: Ls => by
      obtain ⟨ih, ihH⟩ := Value.buryingLeaf_shrWrapArl_m312A (α' := α') (β' := β') (τ_p' := τ_p')
        (τ_c' := τ_c') (X' := X') (N := N) Ls
      refine ⟨fun X v a hr hn hsp => ?_, by simpa [Value.shrWrap_m117C, Value.HoldsLiveRes] using ihH⟩
      cases X with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp [Value.shrWrap_m117C, Value.SpineNames_m312A] at hn
      | cons e X =>
          cases e with
          | loan =>
              have hr' : Read (Value.shrWrap_m117C Ls (.activatedResLoan α' τ_p' τ_c' β' X' N)) X v :=
                (Read.cons_iff.mp hr).elim fun c' ⟨hc, hrc⟩ => by
                  simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hc
                  subst hc
                  exact hrc
              have hsp' : (Value.shrWrap_m117C Ls (.activatedResLoan α' τ_p' τ_c' β' X' N)).FoldedSpineAlong
                  X := by simpa [Value.shrWrap_m117C, Value.FoldedSpineAlong] using hsp
              have hrw : Read (Value.shrWrap_m117C ((ℓ, γ) :: Ls) (.activatedResLoan α' τ_p' τ_c' β' X' N))
                  [.loan] (Value.shrWrap_m117C Ls (.activatedResLoan α' τ_p' τ_c' β' X' N)) :=
                Read.cons_iff.mpr ⟨_, by simp [Value.shrWrap_m117C, Value.childAt], .base rfl rfl⟩
              exact (ih X v a hr' hn hsp').under_m312A hrw
          | var | deref | cycle | bot | field | ifThenElse =>
              simp [Value.shrWrap_m117C, Value.FoldedSpineAlong] at hsp

/-- The write of a node in the field `k` of the anchor at `Q` is a write at `Q ++ .field k :: P`. -/
theorem Write.anchorField_m312A {root out x f' : Value} {Q P : PathElems} {T : String} {n : Nat}
    {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ)) (hwP : Write vs[k] P x f')
    (hwK : Write root Q (.adt T n false h τs (vs.set k f') ηs ζ φ) out) :
    Write root (Q ++ .field k :: P) x out := by
  have hkc : (Value.adt T n false h τs vs ηs ζ φ).childAt (.field k) = some vs[k] := by
    simp [Value.childAt, hk]
  exact Write.append hrK (Write.of_cons_tuD hkc hwP) (by simpa only [Value.setChildTuD] using hwK)

/-! ### The fact along the walk -/

/-- An outer binding at depth `k` is outside the current frame. -/
theorem Env.curLen_le_of_outOffset_m312A {Ω : Env} {k i : Nat}
    (hk : Call.Env.outOffset (k + 1) Ω ≤ i) : Ω.curFrame.bindings.length ≤ i := by
  simp only [Call.Env.outOffset] at hk
  omega

/-- **The tracked-free fact across a W step of the post-phase walk**: a plain leaf write by
    `Env.TrackedFree_m312A.directWrite_m312A`; a chain step by the step's chain clause
    (`Env.WalkNamed_m312A`, its second half). -/
theorem Env.PostWalkStepW.trackedFree_m312A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepW D Δ Γ Tr Ω Ω')
    {L Φ : Nat → Finset Lifetime} (hTF : Env.TrackedFree_m312A D L Φ Ω) :
    Env.TrackedFree_m312A D L Φ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, -, -, -,
    -, -, -, -, -, -, hnm, -, rfl, -⟩ := h
  by_cases hleaf : Write root (Q ++ P) (lf.node c) out
  · exact hTF.directWrite_m312A hget hleaf (lf.buryingLeaf_m312A c)
  · refine hTF.update_m312A hget fun k x' _ hk S v' a hrd hn _ _ hexp => ?_
    exact (hnm (Env.curLen_le_of_outOffset_m312A hk)).2 hleaf S v' a hrd hn hexp

/-- **The tracked-free fact across a gated DEAD-RIGHT-F step**: the dead borrow names nothing at an
    exposed position. -/
theorem Env.PostWalkStepDRG.trackedFree_m312A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepDRG D Δ Γ Tr Ω Ω')
    {L Φ : Nat → Finset Lifetime} (hTF : Env.TrackedFree_m312A D L Φ Ω) :
    Env.TrackedFree_m312A D L Φ Ω' := by
  obtain ⟨i, hfd, -⟩ := h
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
    β, τ'_p, τ'_c, hget, -, hrK, hwK, -, -, hwP, -, -, -, -, -, rfl⟩ := hfd
  exact hTF.directWrite_m312A hget (Write.anchorField_m312A hk hrK hwP hwK)
    Value.buryingLeaf_deadMutBorrow_m312A

/-- **The tracked-free fact across an ARL-LIFT step**: the wrapper `SL…SL(ARL(N))` names nothing at
    an exposed position. -/
theorem Env.PostWalkStepAL_m140D.trackedFree_m312A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω')
    {L Φ : Nat → Finset Lifetime} (hTF : Env.TrackedFree_m312A D L Φ Ω) :
    Env.TrackedFree_m312A D L Φ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, Ls, α', β', τ_p', τ_c',
    X, f', -, hget, -, hrK, hwK, -, -, -, -, hwP, -, -, -, -, -, -, -, rfl, -⟩ := h
  exact hTF.directWrite_m312A hget (Write.anchorField_m312A hk hrK hwP hwK)
    (Value.buryingLeaf_shrWrapArl_m312A Ls)

/-- **The tracked-free fact across a step of the post-phase walk** (every family). -/
theorem Env.PostWalkStep.trackedFree_m312A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStep D Δ Γ Tr Ω Ω')
    {L Φ : Nat → Finset Lifetime} (hTF : Env.TrackedFree_m312A D L Φ Ω) :
    Env.TrackedFree_m312A D L Φ Ω' := by
  rcases h with hW | hDR | hAL | hAW | hRD | hFF | hRC
  · exact hW.trackedFree_m312A hTF
  · exact hDR.trackedFree_m312A hTF
  · exact hAL.trackedFree_m312A hTF
  · exact hTF.of_outFrames_eq hAW.outFrames_eq
  · exact hTF.of_outFrames_eq hRD.outFrames_eq
  · exact hTF.of_outFrames_eq hFF.outFrames_eq
  · exact hTF.of_outFrames_eq hRC.outFrames_eq

/-- **The fact along a run of the post-phase walk** (every family). -/
theorem Env.TrackedFree_m312A.postWalk_m312A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
    (h : Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω Ω')
    {L Φ : Nat → Finset Lifetime} (hTF : Env.TrackedFree_m312A D L Φ Ω) :
    Env.TrackedFree_m312A D L Φ Ω' := by
  induction h with
  | refl => exact hTF
  | tail _ hs ih => exact hs.trackedFree_m312A ih

/-! ### RES-L and the covers from the fact -/

/-- **RES-L from the tracked-free fact** (L1 of `reports/bc3-wB-m295.md`): a tracked live
    reservation of an outer binding names its tracked lifetime, so it is not exposed, i.e. it is
    off every folded spine, deep below `⊥`, or in activated content (`Value.LandedAt`). The tracked
    lifetimes are not hidden (`hnh`; at the uses they are frozen, `hidden_wf`). -/
theorem Env.TrackedFree_m312A.walkResL_m312A {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedFree_m312A D L Φ Ω) (hnh : ∀ d a, a ∈ L d → a ∉ Φ d → a ∉ Ω.hidden) :
    Env.WalkResL_m298B D L Φ Ω := by
  refine ⟨hnh, fun d p x root P ℓ α₀ α τ_p c vis β₀ β τ_f ts hd hb hrd a ha haL haΦ => ?_⟩
  have hx := h.at_m312A hd hb hrd (v := .resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f ts) ha haL haΦ
  by_cases hs : root.FoldedSpineAlong P
  · by_cases hbb : root.BelowBotD D P
    · exact .inr (.inl hbb)
    · by_cases har : root.InArlArbContent P
      · exact .inr (.inr (.inl har))
      · exact absurd ⟨hs, hbb, har⟩ hx
  · exact .inl hs

/-- **The covers across a W step, from RES-L and the tracked-free fact** (round m312A; the
    proof of `Env.PostWalkStepW.revealCarry_m298B`, whose VML case `hvml` is now a theorem: the
    step's clause `Env.WalkNamed_m312A` names a VML leaf's `ρ` at an exposed strict prefix of the
    leaf path or makes it hidden, and the fact excludes the first for a tracked `ρ`, `hnh` the
    second — m308C's `case4_closed`). -/
theorem Env.PostWalkStepW.revealCarry_m312A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
    (hs : Env.PostWalkStepW D Δ Γ Tr Ω Ω') {L Φ : Nat → Finset Lifetime}
    (hnh : ∀ d a, a ∈ L d → a ∉ Φ d → a ∉ Ω.hidden) (hTF : Env.TrackedFree_m312A D L Φ Ω) :
    Call.Env.RevealCarry D Δ (fun k => L k \ Φ k) Γ Ω Γ Ω' := by
  have hres := hTF.walkResL_m312A hnh
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, hQ, hrK, hrw,
    -, -, -, -, -, hlu, hnm, hwK, rfl, -⟩ := hs
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hanc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).AnchorsHidden :=
    Read.anchorsHidden hrK hQ.var_bot_not_mem.2 (hinv.hiddenWf.2.2.2 _ _ hmem)
  have hspK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedSpineAlong P :=
    Call.Value.RaiseWrap.foldedSpine_m298B hrw
  have hspQP : root.FoldedSpineAlong (Q ++ P) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, hspK⟩
  obtain ⟨k, hk, f', τs', hK', hTC⟩ := Call.Value.RaiseWrap.fieldCovers_m298B hrw hD
    (Env.hctx_le_thaw_m298B Γ Ω) hwfK hanc
  obtain ⟨-, -, -, -, -, rfl, -, -, -⟩ := Value.adt.inj hK'
  have hW : Env.hctx Γ.thaw (Ω.update i out) = Env.hctx Γ.thaw Ω :=
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
  refine Call.Env.RevealCarry.fieldCovers_m298B hk (.base hl hrK) (.base hl hwK rfl) hW
    fun d hd F hF => hTC F ?_ ?_
  · /- the leaf node -/
    intro a ha' haF
    obtain ⟨haL, haΦ⟩ := Finset.mem_sdiff.mp (hF haF)
    have hi := Env.curLen_le_of_outOffset_m312A hd
    cases lf with
    | bot τ_b => simp [Value.WrapLeaf.node, Value.hardInitLfts] at ha'
    | vml ρ τ_N =>
        simp only [Value.WrapLeaf.node, Value.hardInitLfts, Finset.mem_singleton] at ha'
        subst ha'
        rcases (hnm hi).1 a τ_N rfl with hhid | ⟨L₁, S, v, hL, hS, hrv, hnv⟩
        · exact hnh d a haL haΦ hhid
        · have hsp : root.FoldedSpineAlong L₁ :=
            ((Value.FoldedSpineAlong.append_iff_tuD hrv).mp (hL ▸ hspQP)).1
          obtain ⟨hbb, harb⟩ := hlu hi L₁ S hL (.inl hS)
          exact hTF.at_m312A hd hget hrv hnv haL haΦ ⟨hsp, hbb, harb⟩
    | res ℓ α₀ τ_p v_c vis β₀ β τ_f τs_l =>
        simp only [Value.WrapLeaf.node, Value.hardInitLfts, Bool.false_eq_true, if_false,
          Finset.mem_singleton] at ha'
        subst ha'
        obtain ⟨α, rfl⟩ := Call.Value.RaiseWrap.resLeaf_m298B hrw rfl
        have hy := hrK.append (Call.Value.RaiseWrap.readLeaf_m298B hrw)
        refine Env.WalkResL_m298B.crossed hres hget (S := []) (by simpa using hspQP)
          (hlu hi (Q ++ P) [] (by simp) (.inr fun τ h => by cases h)) hy
          (.inr ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩) hd a
          (by simp [Value.hardInitLfts]) (Finset.mem_sdiff.mpr ⟨haL, haΦ⟩)
    | arl α' τ_p' τ_c' β' X => simp [Value.WrapLeaf.node, Value.hardInitLfts] at ha'
  · /- the crossed nodes -/
    intro Q' S y hP hS hy _ a ha' haF
    have hy' := hrK.append hy
    refine Env.WalkResL_m298B.crossed hres hget (S := S)
      (by rw [List.append_assoc, ← hP]; exact hspQP)
      (hlu (Env.curLen_le_of_outOffset_m312A hd) (Q ++ Q') S (by rw [List.append_assoc, hP])
        (.inl hS)) hy' (.inl hS) hd a ha' (hF haF)

end BorrowCheck.LLBCA

end
