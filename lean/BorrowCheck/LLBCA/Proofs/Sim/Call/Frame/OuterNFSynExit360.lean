module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynKitA402
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeExit315

@[expose] public section

/-! # `outer_nf_syn` across the End exit's pass (round m360A)

Proof-only (`reports/bc3-wA-m360.md`, goal 1; round m402A: V1's form, `Env.OuterNFSynInA_m402A`). The
stored clause `Env.OuterNFSyn_m349I` (with its chain read in a fixed environment) across every step
kind of the End exit's pass, in any frame (the twins of `Call/Frame/TrackedFreeExit315.lean`):
* the live cascade (`Env.exitCascadeStep_nf_m360A`): LOWER and ActLOWER rewrite a header up to
  skeleton (same shape), NORM and ActNORM a mutable borrow's view (same shape), DEMOTE and ActDEMOTE
  turn `RL(true)` into the soft `RL(false)` of the same initial lifetime (no folded spine below it),
  ActHIDE hides a shared loan (same shape), NRAISE is a current-frame step;
* the terminal WRAP (`⊥`), WRAP-V (round m402A: under V1's `outer_mb_syn` at the step's state its
  activated arm is current-frame, its field arm in an outer frame has `ρ` frozen), WRAP-DR (a dead
  borrow), and the pins of policy P (a pinned borrow: no folded spine passes it).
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

/-- A shared loan changing visibility keeps its walk head. -/
theorem Value.headEq_shrLoanVis_m402A {vis vis' : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {v : Value} : Value.WalkHeadEqTuD (.shrLoan vis ℓ α v) (.shrLoan vis' ℓ α v) := by
  have hc : ∀ e, (Value.shrLoan vis' ℓ α v).childAt e = (Value.shrLoan vis ℓ α v).childAt e :=
    fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  have hsp : ∀ e, (Value.shrLoan vis ℓ α v).FoldedSpineAlong [e] ↔
      (Value.shrLoan vis' ℓ α v).FoldedSpineAlong [e] := fun e => by
    cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong]
  exact (Value.headEq_of_inert_m23 hc hsp Value.inert_shrLoan_tuD Value.inert_shrLoan_tuD
    Iff.rfl).1

/-- A `⊥` is a leaf: no folded spine leaves it and it is no landing subject. -/
theorem Value.bot_leaf_m360A (o : Option Value) (τ : BC.Ty) :
    (∀ e Y, ¬ (Value.bot o τ).FoldedSpineAlong (e :: Y)) ∧
      ∀ a, ¬ (Value.bot o τ).SubjA_m402A [] a :=
  ⟨fun _ _ h => by simp [Value.FoldedSpineAlong] at h, Value.noSubjA_of_m402A rfl⟩

/-- A dead wrap is a leaf. -/
theorem Value.DeadWrapOf.leaf_m360A {d n : Value} (hd : d.DeadWrapOf n) :
    (∀ e Y, ¬ d.FoldedSpineAlong (e :: Y)) ∧ ∀ a, ¬ d.SubjA_m402A [] a := by
  refine ⟨hd.leaf_m243A.1, ?_⟩
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact Value.noSubjA_of_m402A rfl
  · exact Value.noSubjA_of_m402A rfl

/-- Nothing below a de-reserved loan is on a folded spine. -/
theorem Value.rlFalse_noSpine_m402A {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Ty} {v_c : Value} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} :
    ∀ e Y a, (Value.resLoan false ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).SubjA_m402A (e :: Y) a →
      ¬ (Value.resLoan false ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).FoldedSpineAlong (e :: Y) := by
  intro e Y _ _ h
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at h

/-- The de-reservation's landing subject is the reserved loan's (same initial lifetime). -/
theorem Value.rlFalse_hatL_m402A {ℓ : LoanId} {α₀ : Lifetime} {α α' : Option Lifetime}
    {τ_p : BC.Ty} {v_c : Value} {vis vis' : Bool} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} :
    ∀ a, (Value.resLoan false ℓ α₀ α' τ_p v_c vis' β₀ β τ_f τs).LandSubjectAt [] a →
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).LandSubjectAt [] a := by
  intro a h
  rcases Value.LandSubjectAt.nil_cases h with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
  · cases he
  · cases he
  · cases he
  · simp only [Value.SoftNode] at hsn
    subst hsn
    exact .inl (.inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, .base rfl rfl, .inl rfl⟩)

/-- The de-reservation's subject is the reserved loan's (same initial lifetime). -/
theorem Value.rlFalse_hat_m402A {ℓ : LoanId} {α₀ : Lifetime} {α α' : Option Lifetime}
    {τ_p : BC.Ty} {v_c : Value} {vis vis' : Bool} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} :
    ∀ a, (Value.resLoan false ℓ α₀ α' τ_p v_c vis' β₀ β τ_f τs).SubjA_m402A [] a →
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).SubjA_m402A [] a := by
  intro a h
  rcases h with h | h
  · exact .inl (Value.rlFalse_hatL_m402A a h)
  · exact absurd h (Value.noRbNe_of_m402A rfl a)

/-! ### The live cascade -/

/-- **The clause across a step of the End exit's live cascade**, in any frame. -/
theorem Env.exitCascadeStep_nf_m360A {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω') (hP : Env.OuterNFSynInA_m402A Γ' E Ω) :
    Env.OuterNFSynInA_m402A Γ' E Ω' := by
  obtain ⟨i, hL | hN | hA | hAL | hDm | hNR | hAD | hAH | hSA | hNU | hAM | hAU | hAR | hAB⟩ := h
  rotate_right 1
  · /- round m512A / m552A: ActLOWER-B or ActLOWER-BA (current frame) -/
    obtain ⟨out, hcur, rfl⟩ := hAB.cur_m552A
    exact hP.of_outFrames_m402A (by rw [Env.outFrames_update_of_lt Ω i out hcur])
  rotate_right 1
  · /- round m483A: ActNRAISE (current frame) -/
    obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hAR
    exact hP.of_outFrames_m402A (by rw [Env.outFrames_update_of_lt Ω i out hcur])
  rotate_right 2
  · obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, hcur, -, -, -, -, -, -, -, -, -, -, -,
      rfl⟩ := hAM.pos_m475B
    exact hP.of_outFrames_m402A (by rw [Env.outFrames_update_of_lt Ω i out hcur])
  rotate_right 1
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
      T_d₁, f', -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hNU
    exact hP.of_outFrames_m402A (by rw [Env.outFrames_update_of_lt Ω i out hcur])
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, hd, τs, vs, φ, T_d,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hAU
    exact hP.of_outFrames_m402A (by rw [Env.outFrames_update_of_lt Ω i out hcur])
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁,
      τs₁, vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -,
      rfl⟩ := hL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    obtain ⟨hH, hH', -, -⟩ := Value.headSkel_adtHeader_tuD (T := T₁) (k := n₁) (αs := αs₁)
      (αs' := αs'₁) (θ := θ₁) (τs := τs₁) (vs := vs₁) (ηs := ηs₁) (φ := φ₁)
    exact hP.update_sameNo_m402A hget hw hr hH hH' (Value.noSubjA_of_m402A rfl)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, rfl⟩ := hN.toF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.update_sameNo_m402A hget hw hr Value.walkHeadEq_mutBorrow_tuD
      Value.walkHeadEq_mutBorrow_tuD (Value.noSubjA_of_m402A rfl)
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
      hc, -, -, hrc, hwP, -, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP.update_sameNo_m402A hget hw hr Value.walkHeadEq_mutBorrow_tuD
      Value.walkHeadEq_mutBorrow_tuD (Value.noSubjA_of_m402A rfl)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, ⟨herase, -⟩, rfl⟩ := hAL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    have hsk : τ'_f.skelTuD = τ_f.skelTuD := by
      rw [← BC.Ty.skel_eraseLifetimes_tuD τ'_f, herase, BC.Ty.skel_eraseLifetimes_tuD]
    obtain ⟨hH, hH', -, -⟩ := Value.headSkel_arlFuture_tuD (a := a) (β := β) (τ_p := τ_p)
      (τ_c := τ_c) (c := c) hsk
    exact hP.update_sameNo_m402A hget hw hr hH hH' (Value.noSubjA_of_m402A rfl)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, rfl⟩ := hDm.toF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.writeGate_m402A hget hr hw (Value.rlFalse_noSpine_m402A) (Value.rlFalse_hatL_m402A)
      fun a h => absurd h (Value.noRbNe_of_m402A rfl a)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      τs'₁, vs₁, ηs₁, φ₁, f', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hNR
    exact hP.of_outFrames_m402A (by rw [Env.outFrames_update_of_lt Ω i out hcur])
  · obtain ⟨x, root, out, Q, P, u, c, c', τ_s, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, hrK,
      -, hs, -, -, -, -, hrAll, hwAll, -, -, rfl⟩ := hAD.pos_m339A
    exact hP.writeGate_m402A hget hrAll hwAll (Value.rlFalse_noSpine_m402A)
      (Value.rlFalse_hatL_m402A) fun a h => absurd h (Value.noRbNe_of_m402A rfl a)
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, ℓ, γ, w, hget, hrK, -, hs, -, -, -, -, hrAll,
      hwAll, -, rfl⟩ := hAH.pos
    exact hP.update_sameNo_m402A hget hwAll hrAll Value.headEq_shrLoanVis_m402A
      Value.headEq_shrLoanVis_m402A (Value.noSubjA_of_m402A rfl)
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, τ_p, τ_c, β, τ_f, τ'_f, c₁, -, -, -, -, -, -,
      -, -, -, -, -, hcur, -, rfl⟩ := hSA.pos
    exact hP.of_outFrames_m402A (by rw [Env.outFrames_update_of_lt Ω i out hcur])

/-- **The clause along the End exit's live cascade.** -/
theorem Env.exitCascade_nf_m360A {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E Ω Ω₁ : Env}
    (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hP : Env.OuterNFSynInA_m402A Γ' E Ω) : Env.OuterNFSynInA_m402A Γ' E Ω₁ := by
  induction h with
  | refl => exact hP
  | tail _ hs ih => exact Env.exitCascadeStep_nf_m360A hs ih

/-! ### The terminal steps and the pins -/

/-- **The clause across the End exit's terminal WRAP** (the wrapped node becomes a `⊥`). -/
theorem Env.ExitWrapStep.nf_m360A {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.ExitWrapStep D Δ Γ Ω Ω') (hP : Env.OuterNFSynInA_m402A Γ' E Ω) :
    Env.OuterNFSynInA_m402A Γ' E Ω' := by
  rcases h with hA | hF | hC
  · obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -, hrc,
      hwP, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP.leaf_m402A hget hr hw (Value.bot_leaf_m360A _ _).1 (Value.bot_leaf_m360A _ _).2
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
      hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, -, rfl⟩ := hF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.leaf_m402A hget hr hw (Value.bot_leaf_m360A _ _).1 (Value.bot_leaf_m360A _ _).2
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hget, -, -,
      hrK, hwK, -, ⟨-, hrc, hwP, -⟩, -, -, -, rfl⟩ := hC
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.leaf_m402A hget hr hw (Value.bot_leaf_m360A _ _).1 (Value.bot_leaf_m360A _ _).2

/-- **The clause across WRAP-V** (round m402A): at a state of V1's `outer_mb_syn` (`hB`) the step
    is a current-frame step (its activated arm records it, `Env.ExitWrapVStepAct`; its field arm's
    outer case contradicts the clause, `Env.WrapVFldFrame_m350B`), so the outer bindings are kept. -/
theorem Env.ExitWrapVStep.nf_m360A {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.ExitWrapVStep D Δ Γ Ω Ω') (hB : Env.OuterMbSyn_m353I Γ Ω)
    (hP : Env.OuterNFSynInA_m402A Γ' E Ω) : Env.OuterNFSynInA_m402A Γ' E Ω' := by
  obtain ⟨i, out, hi, rfl⟩ := h.cur_m402A hB
  exact hP.of_outFrames_m402A (by rw [Env.outFrames_update_of_lt Ω i out hi])

/-- **The clause across WRAP-DR** (both arms): a dead borrow is a leaf. -/
theorem Env.ExitWrapDRStep.nf_m360A {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') (hP : Env.OuterNFSynInA_m402A Γ' E Ω) :
    Env.OuterNFSynInA_m402A Γ' E Ω' := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, M, d, hget, -, hrK, hwK, hs, hc, -, -, hrM,
      hdw, hwP, -, -, -, -, -, -, -, -, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', M, d, hget, -, hrK, hwK, -,
      -, hrM, hdw, hwP, -, -, -, -, -, -, -, rfl⟩
  · obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
    exact hP.leaf_m402A hget hr hw hdw.leaf_m360A.1 hdw.leaf_m360A.2
  · obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrM hwP
    exact hP.leaf_m402A hget hr hw hdw.leaf_m360A.1 hdw.leaf_m360A.2

/-- **The clause across the pins of policy P** (the pinned borrow: no folded spine passes it, no
    subject; the hidden lifetimes and the anchor pairs are kept). -/
theorem Env.OuterNFSyn_m349I.pinStable_m360A (Γ Γ' : BC.LftCtx) :
    Env.PinStable Γ (Env.OuterNFSyn_m349I Γ') := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ hget hrr _ hw hk
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hhid : Ω'.hidden = Ω.hidden :=
    EnvWrite.hidden_eq hw (.base hl hrr) (by simp only [Value.hidden])
  have hanc : Ω'.anchors.Perm Ω.anchors :=
    EnvWrite.anchors_perm_of_anchorList_eq hw (.base hl hrr)
      (by simp only [Value.anchorList, Value.folds])
  have hfz : Env.frz Γ' Ω ⊆ Env.frz Γ' Ω' :=
    Env.frz_sub_of_iff_m367B subset_rfl fun _ => hanc.mem_iff
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain Ω' a :=
    Env.chain_sub_of_iff_m354A (fun a => by rw [hhid]) fun _ => hanc.mem_iff
  cases hw with
  | base hl' hwr hΩ =>
      rw [hl] at hl'
      cases hl'
      subst hΩ
      exact ((hk.toInA_m402A.leaf_m402A hget hrr hwr
        (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubjA_of_m402A rfl)).chain_m402A hfz hC).toNF_m402A

end BorrowCheck.LLBCA

end
