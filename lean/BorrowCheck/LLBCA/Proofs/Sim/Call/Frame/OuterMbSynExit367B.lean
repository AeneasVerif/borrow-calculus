module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynExit360
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterMbSynSame367B

@[expose] public section

/-! # `outer_mb_syn` across the End exit's pass (round m367B)

Proof-only (`reports/bc3-wB-m367.md`). The borrow twin of round m360A's
`Call/Frame/OuterNFSynExit360.lean`: the stored clause `Env.OuterMbSyn_m353I`, with its gate and
chain read in a fixed environment (`Env.OuterMbSynIn_m367B`, `Call/Frame/OuterMbSynSame367B.lean`),
across every step kind of the End exit's pass, in any frame, with no hypothesis:
* the live cascade (`Env.exitCascadeStep_mb_m367B`): LOWER and ActLOWER rewrite a header up to
  skeleton (same shape, the new node is no mutable borrow), NORM a mutable borrow's view (same
  shape, same initial lifetime), DEMOTE writes a soft `RL(false)` (no folded spine below it, no
  mutable borrow at it), NRAISE is a current-frame step, and ActNORM, ActDEMOTE and ActHIDE write
  inside an activated node's content;
* the terminal WRAP (`⊥`), WRAP-V (in activated content, or a VML: no folded spine passes it, it
  is no mutable borrow), WRAP-DR (a dead borrow), and the pins of policy P (a pinned borrow).
The pass keeps the hidden lifetimes and the anchor pairs (the exit contract), so the fixed
environment is restored at the pass's end with no loss (`Env.OuterMbSynIn_m367B.toMb_of_perm_m367B`).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The live cascade -/

/-- **The clause across a step of the End exit's live cascade**, in any frame. -/
theorem Env.exitCascadeStep_mb_m367B {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω') (hP : Env.OuterMbSynIn_m367B Γ' E Ω) :
    Env.OuterMbSynIn_m367B Γ' E Ω' := by
  obtain ⟨i, hL | hN | hA | hAL | hDm | hNR | hAD | hAH | hSA | hNU | hAM | hAU | hAR | hAB⟩ := h
  rotate_right 1
  · /- round m512A / m552A: ActLOWER-B or ActLOWER-BA (current frame) -/
    obtain ⟨out, hcur, rfl⟩ := hAB.cur_m552A
    exact hP.of_outFrames_m367B (by rw [Env.outFrames_update_of_lt Ω i out hcur])
  rotate_right 1
  · /- round m483A: ActNRAISE (current frame) -/
    obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hAR
    exact hP.of_outFrames_m367B (by rw [Env.outFrames_update_of_lt Ω i out hcur])
  rotate_right 2
  · obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, hcur, -, -, -, -, -, -, -, -, -, -, -,
      rfl⟩ := hAM.pos_m475B
    exact hP.of_outFrames_m367B (by rw [Env.outFrames_update_of_lt Ω i out hcur])
  rotate_right 1
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
      T_d₁, f', -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hNU
    exact hP.of_outFrames_m367B (by rw [Env.outFrames_update_of_lt Ω i out hcur])
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, hd, τs, vs, φ, T_d,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hAU
    exact hP.of_outFrames_m367B (by rw [Env.outFrames_update_of_lt Ω i out hcur])
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁,
      τs₁, vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -,
      rfl⟩ := hL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    obtain ⟨hH, hH', -, -⟩ := Value.headSkel_adtHeader_tuD (T := T₁) (k := n₁) (αs := αs₁)
      (αs' := αs'₁) (θ := θ₁) (τs := τs₁) (vs := vs₁) (ηs := ηs₁) (φ := φ₁)
    exact hP.update_sameNo_m367B hget hw hr hH hH' fun _ _ _ _ _ _ he => by cases he
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, rfl⟩ := hN.toF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.update_same_m367B hget hw hr Value.walkHeadEq_mutBorrow_tuD
      Value.walkHeadEq_mutBorrow_tuD fun _ _ _ _ _ _ he => by
        simp only [Value.mutBorrow.injEq] at he
        obtain ⟨-, rfl, rfl, -⟩ := he
        exact ⟨_, _, _, _, _, rfl, fun _ h => by cases h⟩
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
      hc, -, -, hrc, hwP, -, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP.update_same_m367B hget hw hr Value.walkHeadEq_mutBorrow_tuD
      Value.walkHeadEq_mutBorrow_tuD fun _ _ _ _ _ _ he => by
        simp only [Value.mutBorrow.injEq] at he
        obtain ⟨-, rfl, rfl, -⟩ := he
        exact ⟨_, _, _, _, _, rfl, fun _ h => by cases h⟩
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, ⟨herase, -⟩, rfl⟩ := hAL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    have hsk : τ'_f.skelTuD = τ_f.skelTuD := by
      rw [← BC.Ty.skel_eraseLifetimes_tuD τ'_f, herase, BC.Ty.skel_eraseLifetimes_tuD]
    obtain ⟨hH, hH', -, -⟩ := Value.headSkel_arlFuture_tuD (a := a) (β := β) (τ_p := τ_p)
      (τ_c := τ_c) (c := c) hsk
    exact hP.update_sameNo_m367B hget hw hr hH hH' fun _ _ _ _ _ _ he => by cases he
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, rfl⟩ := hDm.toF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.writeGate_m367B hget hr hw (fun e Y _ _ _ _ _ _ _ => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong])
      fun _ _ _ _ _ _ he => by cases he
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      τs'₁, vs₁, ηs₁, φ₁, f', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hNR
    exact hP.of_outFrames_m367B (by rw [Env.outFrames_update_of_lt Ω i out hcur])
  · obtain ⟨x, root, out, Q, P, u, c, c', τ_s, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, hrK,
      -, hs, -, -, -, -, hrAll, hwAll, -, -, rfl⟩ := hAD.pos_m339A
    exact hP.writeGate_m367B hget hrAll hwAll (fun e Y _ _ _ _ _ _ _ => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong])
      fun _ _ _ _ _ _ he => by cases he
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, ℓ, γ, w, hget, hrK, -, hs, -, -, -, -, hrAll,
      hwAll, -, rfl⟩ := hAH.pos
    exact hP.update_sameNo_m367B hget hwAll hrAll Value.headEq_shrLoanVis_m402A
      Value.headEq_shrLoanVis_m402A fun _ _ _ _ _ _ he => by cases he
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, τ_p, τ_c, β, τ_f, τ'_f, c₁, -, -, -, -, -, -,
      -, -, -, -, -, hcur, -, rfl⟩ := hSA.pos
    exact hP.of_outFrames_m367B (by rw [Env.outFrames_update_of_lt Ω i out hcur])

/-- **The clause along the End exit's live cascade.** -/
theorem Env.exitCascade_mb_m367B {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E Ω Ω₁ : Env}
    (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hP : Env.OuterMbSynIn_m367B Γ' E Ω) : Env.OuterMbSynIn_m367B Γ' E Ω₁ := by
  induction h with
  | refl => exact hP
  | tail _ hs ih => exact Env.exitCascadeStep_mb_m367B hs ih

/-! ### The terminal steps and the pins -/

/-- **The clause across the End exit's terminal WRAP** (the wrapped node becomes a `⊥`). -/
theorem Env.ExitWrapStep.mb_m367B {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.ExitWrapStep D Δ Γ Ω Ω') (hP : Env.OuterMbSynIn_m367B Γ' E Ω) :
    Env.OuterMbSynIn_m367B Γ' E Ω' := by
  rcases h with hA | hF | hC
  · obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -, hrc,
      hwP, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP.leaf_m367B hget hr hw (Value.bot_leaf_m360A _ _).1 fun _ _ _ _ _ _ he => by cases he
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
      hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, -, rfl⟩ := hF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.leaf_m367B hget hr hw (Value.bot_leaf_m360A _ _).1 fun _ _ _ _ _ _ he => by cases he
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hget, -, -,
      hrK, hwK, -, ⟨-, hrc, hwP, -⟩, -, -, -, rfl⟩ := hC
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.leaf_m367B hget hr hw (Value.bot_leaf_m360A _ _).1 fun _ _ _ _ _ _ he => by cases he

/-- **The clause across WRAP-V**: below an activated node (activated content), or in a folded
    field a VML (no folded spine passes it; it is no mutable borrow). -/
theorem Env.ExitWrapVStep.mb_m367B {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.ExitWrapVStep D Δ Γ Ω Ω') (hP : Env.OuterMbSynIn_m367B Γ' E Ω) :
    Env.OuterMbSynIn_m367B Γ' E Ω' := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, -, hrK, hwK, hs, hc, -, -,
    hrc, hwP, -, -, -, -, -, -, -, -, -, -, rfl⟩ | h
  · obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP.leaf_m367B hget hr hw (fun _ _ hs => by simp [Value.FoldedSpineAlong] at hs)
      fun _ _ _ _ _ _ he => by cases he
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, hget, -,
      hrK, hwK, -, -, hrN, hwP, -, -, -, -, -, -, -, -, -, rfl⟩ := h
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrN hwP
    exact hP.leaf_m367B hget hr hw (fun _ _ hs => by simp [Value.FoldedSpineAlong] at hs)
      fun _ _ _ _ _ _ he => by cases he

/-- **The clause across WRAP-DR** (both arms): a dead borrow is a leaf. -/
theorem Env.ExitWrapDRStep.mb_m367B {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') (hP : Env.OuterMbSynIn_m367B Γ' E Ω) :
    Env.OuterMbSynIn_m367B Γ' E Ω' := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, M, d, hget, -, hrK, hwK, hs, hc, -, -, hrM,
      hdw, hwP, -, -, -, -, -, -, -, -, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', M, d, hget, -, hrK, hwK, -,
      -, hrM, hdw, hwP, -, -, -, -, -, -, -, rfl⟩
  · obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
    refine hP.leaf_m367B hget hr hw hdw.leaf_m360A.1 fun _ _ _ _ _ _ he => ?_
    rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · cases he
    · cases he
  · obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrM hwP
    refine hP.leaf_m367B hget hr hw hdw.leaf_m360A.1 fun _ _ _ _ _ _ he => ?_
    rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · cases he
    · cases he

/-- **The clause across the pins of policy P** (the pinned borrow: no folded spine passes it, no
    mutable borrow; the hidden lifetimes and the anchor pairs are kept). -/
theorem Env.OuterMbSyn_m353I.pinStable_m367B (Γ Γ' : BC.LftCtx) :
    Env.PinStable Γ (Env.OuterMbSyn_m353I Γ') := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ hget hrr _ hw hk
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hhid : Ω'.hidden = Ω.hidden :=
    EnvWrite.hidden_eq hw (.base hl hrr) (by simp only [Value.hidden])
  have hanc : Ω'.anchors.Perm Ω.anchors :=
    EnvWrite.anchors_perm_of_anchorList_eq hw (.base hl hrr)
      (by simp only [Value.anchorList, Value.folds])
  cases hw with
  | base hl' hwr hΩ =>
      rw [hl] at hl'
      cases hl'
      subst hΩ
      exact (hk.toIn_m367B.leaf_m367B hget hrr hwr
        (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ he => by cases he)).toMb_of_perm_m367B hhid hanc

end BorrowCheck.LLBCA

end
