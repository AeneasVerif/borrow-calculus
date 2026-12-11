module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynKitA402
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkLand285

@[expose] public section

/-! # `outer_nf_syn` along the post-phase walk (round m360A; round m402A: V1's form)

Proof-only (`reports/bc3-wA-m360.md`, goal 1; `reports/bc3-wA-m402.md`). Every step of the post-phase
walk keeps the stored clause `Env.OuterNFSyn_m349I`, the hidden lifetimes and anchor pairs being kept
(`Env.PostWalkStep.carry`): W, ARL-LIFT, AW and RAISE-DR update a current-frame binding (round I1,
`Env.PostWalkStepW.cur_m364A`, `Env.PostWalkStepAL_m140D.cur_m364A`); DEAD-RIGHT-F writes a dead borrow
(a leaf).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The walk steps -/

/-- **`outer_nf_syn` across a DEAD-RIGHT-F step** (the written dead borrow is a leaf). -/
theorem Env.OuterNFSyn_m349I.foldDeadRight_m360A {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (hfd : Env.FoldDeadRightAt D Δ Γ i Ω Ω')
    (hH : Ω'.hidden = Ω.hidden) (hA : Ω'.anchors = Ω.anchors)
    (h : Env.OuterNFSyn_m349I Γ' Ω) : Env.OuterNFSyn_m349I Γ' Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
    β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrM, hwP, -, -, -, -, -, rfl⟩ := hfd
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK₁ : Write (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    .fieldAdt rfl hget' rfl rfl hwP
  have hrK₁ : Read (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .fieldAdt rfl hget' rfl hrM
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a :=
    Env.chain_sub_of_iff_m354A (fun a => by rw [hH]) fun p => by rw [hA]
  exact ((h.toInA_m402A.leaf_m402A hget (hrK.append hrK₁) (Write.append hrK hwK₁ hwK)
    (fun _ _ hs => by simp [Value.FoldedSpineAlong] at hs)
    (Value.noSubjA_of_m402A rfl)).chain_m402A hC).toNF_m402A

/-- **`outer_nf_syn` across a step of the post-phase walk** (W, gated DEAD-RIGHT-F, ARL-LIFT, AW).
    No row. -/
theorem Env.OuterNFSyn_m349I.postWalkStep_m360A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω')
    (hH : Ω'.hidden = Ω.hidden) (hA : Ω'.anchors = Ω.anchors)
    (h : Env.OuterNFSyn_m349I Γ Ω) : Env.OuterNFSyn_m349I Γ Ω' := by
  rcases hs with hW | ⟨i, hfd, -⟩ | hAL | hAW | hRD | hFF | hRC
  · obtain ⟨i, out, hi, rfl⟩ := hW.cur_m364A
    have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a :=
      Env.chain_sub_of_iff_m354A (fun a => by rw [hH]) fun p => by rw [hA]
    exact ((h.toInA_m402A.of_outFrames_m402A
      (by rw [Env.outFrames_update_of_lt Ω i out hi])).chain_m402A hC).toNF_m402A
  · exact h.foldDeadRight_m360A hfd hH hA
  · obtain ⟨i, out, hi, rfl⟩ := hAL.cur_m364A
    have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a :=
      Env.chain_sub_of_iff_m354A (fun a => by rw [hH]) fun p => by rw [hA]
    exact ((h.toInA_m402A.of_outFrames_m402A
      (by rw [Env.outFrames_update_of_lt Ω i out hi])).chain_m402A hC).toNF_m402A
  · /- an AW step updates a current-frame binding -/
    obtain ⟨i, x, root, out, -, hi, -, rfl⟩ := hAW.rootData
    have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a :=
      Env.chain_sub_of_iff_m354A (fun a => by rw [hH]) fun p => by rw [hA]
    exact ((h.toInA_m402A.of_outFrames_m402A
      (by rw [Env.outFrames_update_of_lt Ω i out hi])).chain_m402A hC).toNF_m402A
  · /- a RAISE-DR step updates a current-frame binding -/
    obtain ⟨i, x, root, out, -, hi, -, rfl⟩ := hRD.rootData
    have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a :=
      Env.chain_sub_of_iff_m354A (fun a => by rw [hH]) fun p => by rw [hA]
    exact ((h.toInA_m402A.of_outFrames_m402A
      (by rw [Env.outFrames_update_of_lt Ω i out hi])).chain_m402A hC).toNF_m402A
  · /- round m605B: an FF-NORM step updates a current-frame binding -/
    obtain ⟨i, out, hi, rfl⟩ := hFF.update
    have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a :=
      Env.chain_sub_of_iff_m354A (fun a => by rw [hH]) fun p => by rw [hA]
    exact ((h.toInA_m402A.of_outFrames_m402A
      (by rw [Env.outFrames_update_of_lt Ω i out hi])).chain_m402A hC).toNF_m402A
  · /- round m620A: an RC-W step updates a current-frame binding -/
    obtain ⟨i, out, hi, rfl⟩ := hRC.update
    have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a :=
      Env.chain_sub_of_iff_m354A (fun a => by rw [hH]) fun p => by rw [hA]
    exact ((h.toInA_m402A.of_outFrames_m402A
      (by rw [Env.outFrames_update_of_lt Ω i out hi])).chain_m402A hC).toNF_m402A

/-- **`outer_nf_syn` along the post-phase walk**, the hidden lifetimes and anchor pairs kept by
    `Env.PostWalkStep.carry`. -/
theorem Env.OuterNFSyn_m349I.postWalk_m360A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω_w : Env}
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω Ω_w)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (h : Env.OuterNFSyn_m349I Γ Ω) : Env.OuterNFSyn_m349I Γ Ω_w := by
  induction hwalk with
  | refl => exact h
  | tail hpre hstep ih =>
      obtain ⟨-, hinv₁, hfks₁, -⟩ := Env.postWalk_carry hpre hinv hfks
      obtain ⟨-, -, -, -, hh, ha, -⟩ := hstep.carry hinv₁ hfks₁
      exact ih.postWalkStep_m360A hstep hh ha

end BorrowCheck.LLBCA

end
