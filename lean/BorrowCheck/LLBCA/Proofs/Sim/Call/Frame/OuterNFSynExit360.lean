module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynKit360
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeExit315

@[expose] public section

/-! # `outer_nf_syn` across the End exit's pass (round m360A)

Proof-only (`reports/bc3-wA-m360.md`, goal 1). The stored clause `Env.OuterNFSyn_m349I` (with its
chain read in a fixed environment, `Env.OuterNFSynIn_m360A`) across every step kind of the End
exit's pass, in any frame, with no hypothesis (the twins of `Call/Frame/TrackedFreeExit315.lean`):
* the live cascade (`Env.exitCascadeStep_nf_m360A`): LOWER and ActLOWER rewrite a header up to
  skeleton (same shape), NORM a mutable borrow's view (same shape), DEMOTE turns `RL(true)` into
  the soft `RL(false)` of the same initial lifetime (no folded spine below it), NRAISE is a
  current-frame step, and ActNORM, ActDEMOTE and ActHIDE write inside an activated node's content;
* the terminal WRAP (`⊥`), WRAP-V (in activated content, or in an outer field with `ρ` frozen),
  WRAP-DR (a dead borrow), and the pins of policy P (a pinned borrow: no folded spine passes it).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- An activated node's content is activated content. -/
theorem Value.inArl_of_actStored_m360A {root u : Value} {Q : PathElems} {τ : BC.Ty}
    (hrK : Read root Q u) (hs : u.actStored = some τ) (P : PathElems) :
    root.InArlArbContent (Q ++ .loan :: P) := by
  cases u with
  | activatedResBorrow α τ_p β τ_f c => exact ⟨Q, P, _, rfl, hrK, .inl ⟨α, τ_p, β, τ_f, c, rfl⟩⟩
  | activatedResLoan α τ_p τ_c β τ_f c =>
      exact ⟨Q, P, _, rfl, hrK, .inr ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩⟩
  | _ => simp [Value.actStored] at hs

/-- **A write inside an activated node's content** keeps the clause (the written path is free). -/
theorem Env.OuterNFSynIn_m360A.actWrite_m360A {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u v x : Value} {Q P : PathElems} {τ : BC.Ty}
    (h : Env.OuterNFSynIn_m360A Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hrK : Read root Q u) (hs : u.actStored = some τ)
    (hm : Read root (Q ++ .loan :: P) v) (hw : Write root (Q ++ .loan :: P) x out) :
    Env.OuterNFSynIn_m360A Γ E (Ω.update i out) :=
  h.slotWrite_m360A hget hm hw fun _ _ _ => .inr (Value.inArl_of_actStored_m360A hrK hs P)

/-- A `⊥` is a leaf: no folded spine leaves it and it is no landing subject. -/
theorem Value.bot_leaf_m360A (o : Option Value) (τ : BC.Ty) :
    (∀ e Y, ¬ (Value.bot o τ).FoldedSpineAlong (e :: Y)) ∧
      ∀ a, ¬ (Value.bot o τ).LandSubjectAt [] a :=
  ⟨fun _ _ h => by simp [Value.FoldedSpineAlong] at h,
    Value.not_landSubjectAt_nil_m354A (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ he => by cases he)⟩

/-- A dead wrap is a leaf. -/
theorem Value.DeadWrapOf.leaf_m360A {d n : Value} (hd : d.DeadWrapOf n) :
    (∀ e Y, ¬ d.FoldedSpineAlong (e :: Y)) ∧ ∀ a, ¬ d.LandSubjectAt [] a := by
  refine ⟨hd.leaf_m243A.1, ?_⟩
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact Value.not_landSubjectAt_nil_m354A (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ he => by cases he)
  · exact Value.not_landSubjectAt_nil_m354A (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ he => by cases he)

/-! ### The live cascade -/

/-- **The clause across a step of the End exit's live cascade**, in any frame. -/
theorem Env.exitCascadeStep_nf_m360A {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω') (hP : Env.OuterNFSynIn_m360A Γ' E Ω) :
    Env.OuterNFSynIn_m360A Γ' E Ω' := by
  obtain ⟨i, hL | hN | hA | hAL | hDm | hNR | hAD | hAH⟩ := h
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁,
      τs₁, vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -,
      rfl⟩ := hL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    obtain ⟨hH, hH', hA, -⟩ := Value.headSkel_adtHeader_tuD (T := T₁) (k := n₁) (αs := αs₁)
      (αs' := αs'₁) (θ := θ₁) (τs := τs₁) (vs := vs₁) (ηs := ηs₁) (φ := φ₁)
    exact hP.update_sameNo_m360A hget hw hr hH hH' (fun S hS => hS.write_skel_tuD hw hr hH hA)
      (Value.not_landSubjectAt_nil_m354A (fun _ _ _ _ _ _ he => by cases he)
        (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun _ _ _ _ _ _ _ _ he => by cases he))
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, rfl⟩ := hN.toF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.update_sameNo_m360A hget hw hr Value.walkHeadEq_mutBorrow_tuD
      Value.walkHeadEq_mutBorrow_tuD
      (fun S hS => hS.write_same_tuD hw hr Value.walkHeadEq_mutBorrow_tuD
        Value.anchorHeadEq_mutBorrow_tuD)
      (Value.not_landSubjectAt_nil_m354A (fun _ _ _ _ _ _ he => by cases he)
        (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun _ _ _ _ _ _ _ _ he => by cases he))
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
      hc, -, -, hrc, hwP, -, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP.actWrite_m360A hget hrK hs hr hw
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, ⟨herase, -⟩, rfl⟩ := hAL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    have hsk : τ'_f.skelTuD = τ_f.skelTuD := by
      rw [← BC.Ty.skel_eraseLifetimes_tuD τ'_f, herase, BC.Ty.skel_eraseLifetimes_tuD]
    obtain ⟨hH, hH', hA, -⟩ := Value.headSkel_arlFuture_tuD (a := a) (β := β) (τ_p := τ_p)
      (τ_c := τ_c) (c := c) hsk
    exact hP.update_sameNo_m360A hget hw hr hH hH' (fun S hS => hS.write_skel_tuD hw hr hH hA)
      (Value.not_landSubjectAt_nil_m354A (fun _ _ _ _ _ _ he => by cases he)
        (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun _ _ _ _ _ _ _ _ he => by cases he))
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, rfl⟩ := hDm.toF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    refine hP.writeGate_m360A hget hr hw (fun e Y a _ => .inl ?_) fun a hl => ?_
    · simp [Value.FoldedSpineAlong]
    · rcases Value.LandSubjectAt.nil_cases hl with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
      · cases he
      · cases he
      · cases he
      · simp only [Value.SoftNode] at hsn
        subst hsn
        exact .inl (.inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_f, .base rfl rfl, .inl rfl⟩)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, θ₁, τs₁, τs'₁,
      vs₁, ηs₁, φ₁, f', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hNR
    exact hP.of_outFrames_m360A (by rw [Env.outFrames_update_of_lt Ω i out hcur])
  · obtain ⟨x, root, out, Q, P, u, c, c', τ_s, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, hrK,
      -, hs, -, -, -, -, hrAll, hwAll, -, -, rfl⟩ := hAD.pos_m339A
    exact hP.actWrite_m360A hget hrK hs hrAll hwAll
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, ℓ, γ, w, hget, hrK, -, hs, -, -, -, -, -, hrAll,
      hwAll, -, rfl⟩ := hAH.pos
    exact hP.actWrite_m360A hget hrK hs hrAll hwAll

/-- **The clause along the End exit's live cascade.** -/
theorem Env.exitCascade_nf_m360A {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E Ω Ω₁ : Env}
    (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hP : Env.OuterNFSynIn_m360A Γ' E Ω) : Env.OuterNFSynIn_m360A Γ' E Ω₁ := by
  induction h with
  | refl => exact hP
  | tail _ hs ih => exact Env.exitCascadeStep_nf_m360A hs ih

/-! ### The terminal steps and the pins -/

/-- **The clause across the End exit's terminal WRAP** (the wrapped node becomes a `⊥`). -/
theorem Env.ExitWrapStep.nf_m360A {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.ExitWrapStep D Δ Γ Ω Ω') (hP : Env.OuterNFSynIn_m360A Γ' E Ω) :
    Env.OuterNFSynIn_m360A Γ' E Ω' := by
  rcases h with hA | hF | hC
  · obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -, hrc,
      hwP, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP.actWrite_m360A hget hrK hs hr hw
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
      hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, -, rfl⟩ := hF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.leaf_m360A hget hr hw (Value.bot_leaf_m360A _ _).1 (Value.bot_leaf_m360A _ _).2
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hget, -, -,
      hrK, hwK, -, ⟨-, hrc, hwP, -⟩, -, -, -, rfl⟩ := hC
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.leaf_m360A hget hr hw (Value.bot_leaf_m360A _ _).1 (Value.bot_leaf_m360A _ _).2

/-- **The clause across WRAP-V**: below an activated node (activated content), or in a folded
    field: in an outer frame the new VML's `ρ` is frozen (`Env.WrapVFldFrame_m350B`), so its only
    subject is outside the clause's class, and no folded spine passes a VML. -/
theorem Env.ExitWrapVStep.nf_m360A {Δ : TyVarCtx} {Γ : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.ExitWrapVStep D Δ Γ Ω Ω') (hP : Env.OuterNFSynIn_m360A Γ E Ω) :
    Env.OuterNFSynIn_m360A Γ E Ω' := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, -, hrK, hwK, hs, hc, -, -,
    hrc, hwP, -, -, -, -, -, -, -, -, -, -, rfl⟩ | h
  · obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP.actWrite_m360A hget hrK hs hr hw
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, hget, -,
      hrK, hwK, -, -, hrN, hwP, -, -, -, -, -, -, -, -, hfr, rfl⟩ := h
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrN hwP
    refine hP.update_m360A hget hr hw fun hi _ _ Y a hl hf => ?_
    cases Y with
    | nil =>
        exfalso
        rcases hfr with ⟨hlt, -⟩ | ⟨-, hρ, -⟩
        · exact absurd hi (Nat.not_le.mpr hlt)
        · rcases Value.LandSubjectAt.nil_cases hl with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
          · cases he
          · simp only [Value.virtualMutLoan.injEq] at he
            exact hf (he.1 ▸ hρ)
          · cases he
          · simp [Value.SoftNode] at hsn
    | cons e Y =>
        refine .inl fun hs => ?_
        have h2 := ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2
        simp [Value.FoldedSpineAlong] at h2

/-- **The clause across WRAP-DR** (both arms): a dead borrow is a leaf. -/
theorem Env.ExitWrapDRStep.nf_m360A {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') (hP : Env.OuterNFSynIn_m360A Γ' E Ω) :
    Env.OuterNFSynIn_m360A Γ' E Ω' := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, M, d, hget, -, hrK, hwK, hs, hc, -, -, hrM,
      -, hwP, -, -, -, -, -, -, -, -, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', M, d, hget, -, hrK, hwK, -,
      -, hrM, hdw, hwP, -, -, -, -, -, -, -, rfl⟩
  · obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
    exact hP.actWrite_m360A hget hrK hs hr hw
  · obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrM hwP
    exact hP.leaf_m360A hget hr hw hdw.leaf_m360A.1 hdw.leaf_m360A.2

/-- **The clause across the pins of policy P** (the pinned borrow: no folded spine passes it, no
    landing subject; the hidden lifetimes and the anchor pairs are kept). -/
theorem Env.OuterNFSyn_m349I.pinStable_m360A (Γ Γ' : BC.LftCtx) :
    Env.PinStable Γ (Env.OuterNFSyn_m349I Γ') := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ hget hrr _ hw hk
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hhid : Ω'.hidden = Ω.hidden :=
    EnvWrite.hidden_eq hw (.base hl hrr) (by simp only [Value.hidden])
  have hanc : Ω'.anchors.Perm Ω.anchors :=
    EnvWrite.anchors_perm_of_anchorList_eq hw (.base hl hrr)
      (by simp only [Value.anchorList, Value.folds])
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain Ω' a :=
    Env.chain_sub_of_iff_m354A (fun a => by rw [hhid]) fun _ => hanc.mem_iff
  cases hw with
  | base hl' hwr hΩ =>
      rw [hl] at hl'
      cases hl'
      subst hΩ
      exact ((hk.toIn_m360A.leaf_m360A hget hrr hwr
        (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_landSubjectAt_nil_m354A (fun _ _ _ _ _ _ he => by cases he)
          (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
          (fun _ _ _ _ _ _ _ _ he => by cases he))).chain_m360A hC).toNF_m360A

end BorrowCheck.LLBCA

end
