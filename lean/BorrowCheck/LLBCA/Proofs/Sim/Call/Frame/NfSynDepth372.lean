module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MbSynDepth372

@[expose] public section

/-! # `outer_nf_syn` from a binding offset on, across the End (round m372B, restated round m402A)

Proof-only (`reports/bc3-wB-m372.md`, goal 3; `reports/bc3-wA-m402.md`). The clause from the binding
position `n` on with any gate and chain environment (`Env.NfSynN_m372B`; kit:
`Call/Frame/SynKit372.lean`) across the End. Round m402A (V1's clause, subjects
`Value.SubjA_m402A`): the End run through the run form with the pending exemption
(`Env.endRunPlain_m402A`); then the metadata End, the dead-hidden cleanup and the post-phase walk.
The stored clause at the walk's start: `Env.OuterNFSyn_m349I.walkStart_m360A`.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Value-level subjects across the metadata End and the dead-hidden cleanup (round m402A) -/

/-- A reserved-borrow subject after the metadata End is one before. -/
theorem Value.RbNeAt_m402A.endBack_m402A {G : BC.LftCtx} {root root' : Value} {P : PathElems}
    {a : Lifetime} (hE : Value.EndLifetimes D G root root') (h : root'.RbNeAt_m402A P a) :
    root.RbNeAt_m402A P a := by
  obtain ⟨n', hn', hs⟩ := h.split
  obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, rfl, hne⟩ := hs.nil_cases
  obtain ⟨n, hn, hnn⟩ := hE.read_back_tu P hn'
  cases hnn with
  | resBorrow h₁ h₂ =>
      subst h₁
      simp only [Value.resBorrow.injEq] at h₂
      obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl, rfl, -, -⟩ := h₂
      exact ⟨_, _, _, _, _, _, _, _, _, hn, hne⟩
  | _ => simp_all

/-- **A V1 subject after the metadata End is one before** (same path, same lifetime): hard and soft
    loans by `Value.LandSubjectAt.endBack_m58A`; a reserved borrow is pulled back with its initial
    lifetimes (ReorgEnd's metadata End keeps them). -/
theorem Value.SubjA_m402A.endBack_m402A {G : BC.LftCtx} {root root' : Value} {P : PathElems}
    {a : Lifetime} (hE : Value.EndLifetimes D G root root') (h : root'.SubjA_m402A P a) :
    root.SubjA_m402A P a :=
  h.imp (fun h => h.endBack_m58A hE) (fun h => h.endBack_m402A hE)

/-- A reserved-borrow subject before the insertion of a shared loan node is one after it. -/
theorem Value.RbNeAt_m402A.slFwd_m402A {x x' m : Value} {W P : PathElems} {α₀ : Lifetime}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x') (h : x.RbNeAt_m402A P α₀) :
    ∃ P', PathElems.ShiftTuD W P P' ∧ x'.RbNeAt_m402A P' α₀ := by
  obtain ⟨n, hn, hs⟩ := h.split
  obtain ⟨res, ℓ', α', τ_p, τs, β₀, β, τ_f_0, τ_f, rfl, hne⟩ := hs.nil_cases
  obtain ⟨P', hP, hc⟩ := PathElems.ShiftTuD.exists_tuD W P
  obtain ⟨n', hn', hk⟩ := Read.slFwd_tuD hr hw hn hP fun he he' => by
    obtain ⟨Y, hY, rfl⟩ := hc (he ▸ List.prefix_refl W)
    simp at he'
  refine ⟨P', hP, ⟨res, ℓ', α', τ_p, τs, β₀, β, τ_f_0, τ_f, ?_, hne⟩⟩
  rcases hk with rfl | ⟨Z, hZ, hwZ⟩
  · exact hn'
  · obtain ⟨u, -, hu, -, -⟩ := Write.split (π₀ := Z) (π₁ := [])
      (by rw [List.append_nil]; exact hwZ)
    exact absurd (Value.resBorrow_read_nil_m402A hu) hZ

/-- **A V1 subject before the insertion of a shared loan node is one after it** (at the shifted
    path; a reserved borrow has nothing below it). -/
theorem Value.SubjA_m402A.slFwd_m402A {x x' m : Value} {W P : PathElems} {α₀ : Lifetime}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x') (h : x.SubjA_m402A P α₀) :
    ∃ P', PathElems.ShiftTuD W P P' ∧ x'.SubjA_m402A P' α₀ := by
  rcases h with h | h
  · obtain ⟨P', hP, h'⟩ := Value.LandSubjectAt.slFwd_tuD hr hw h
    exact ⟨P', hP, .inl h'⟩
  · obtain ⟨P', hP, h'⟩ := Value.RbNeAt_m402A.slFwd_m402A hr hw h
    exact ⟨P', hP, .inr h'⟩

/-- **The two disjuncts across the removal of one shared loan node** (at the shifted path). -/
theorem Value.subjA_slRemove_m402A {E : Env} {big small : Value} {GL GR : Lifetime → Prop}
    (h : Value.SlRemoveTuD big small)
    (hb : ∀ P a, ((big.LandSubjectAt P a ∧ GL a) ∨ (big.RbNeAt_m402A P a ∧ GR a)) →
      ¬ big.FoldedSpineAlong P ∨ big.InsideFoldedHidingChainAlong E P a) :
    ∀ P a, ((small.LandSubjectAt P a ∧ GL a) ∨ (small.RbNeAt_m402A P a ∧ GR a)) →
      ¬ small.FoldedSpineAlong P ∨ small.InsideFoldedHidingChainAlong E P a := by
  obtain ⟨W, m, vis, ℓ, α, hr, hw⟩ := h
  intro P a hs
  rcases hs with ⟨hl, hg⟩ | ⟨hrb, hg⟩
  · obtain ⟨P', hP, hl'⟩ := Value.LandSubjectAt.slFwd_tuD hr hw hl
    rcases hb P' a (.inl ⟨hl', hg⟩) with hns | hfc
    · exact .inl fun hs => hns (Value.FoldedSpineAlong.slFwd_tuD hr hw hs hP)
    · exact .inr (Value.InsideFoldedHidingChainAlong.slBack_tuD hr hw hfc hP)
  · obtain ⟨P', hP, hrb'⟩ := Value.RbNeAt_m402A.slFwd_m402A hr hw hrb
    rcases hb P' a (.inr ⟨hrb', hg⟩) with hns | hfc
    · exact .inl fun hs => hns (Value.FoldedSpineAlong.slFwd_tuD hr hw hs hP)
    · exact .inr (Value.InsideFoldedHidingChainAlong.slBack_tuD hr hw hfc hP)

/-- **The two disjuncts across the dead-hidden cleanup of a value.** -/
theorem Value.subjA_dropDeadHidden_m402A {E : Env} {GL GR : Lifetime → Prop} (v : Value)
    (hv : ∀ P a, ((v.LandSubjectAt P a ∧ GL a) ∨ (v.RbNeAt_m402A P a ∧ GR a)) →
      ¬ v.FoldedSpineAlong P ∨ v.InsideFoldedHidingChainAlong E P a) :
    ∀ P a, ((v.dropDeadHidden.LandSubjectAt P a ∧ GL a) ∨
        (v.dropDeadHidden.RbNeAt_m402A P a ∧ GR a)) →
      ¬ v.dropDeadHidden.FoldedSpineAlong P ∨
        v.dropDeadHidden.InsideFoldedHidingChainAlong E P a := by
  have key : ∀ {a b : Value}, Relation.ReflTransGen Value.SlRemoveTuD a b →
      (∀ P x, ((a.LandSubjectAt P x ∧ GL x) ∨ (a.RbNeAt_m402A P x ∧ GR x)) →
        ¬ a.FoldedSpineAlong P ∨ a.InsideFoldedHidingChainAlong E P x) →
      ∀ P x, ((b.LandSubjectAt P x ∧ GL x) ∨ (b.RbNeAt_m402A P x ∧ GR x)) →
        ¬ b.FoldedSpineAlong P ∨ b.InsideFoldedHidingChainAlong E P x := by
    intro a b hab
    induction hab with
    | refl => exact fun h => h
    | tail _ hs ih => exact fun h => Value.subjA_slRemove_m402A hs (ih h)
  exact key (Value.dropDeadHidden_chain_tuD v) hv

/-! ### The metadata End and the dead-hidden cleanup -/

/-- **Across the metadata End** (subjects pulled back at the same path). -/
theorem Env.NfSynN_m372B.endLifetimes_m372B {G : BC.LftCtx} {n : Nat} {gL gR : Lifetime → Prop}
    {E Ω Ω' : Env} (h : Env.NfSynN_m372B n gL gR E Ω) (hE : Env.EndLifetimes D G Ω Ω') :
    Env.NfSynN_m372B n gL gR E Ω' := by
  refine h.of_forall₂_m372B hE.2.1 fun v v' hv hsyn P a hs => ?_
  have hs₀ : (v.LandSubjectAt P a ∧ gL a) ∨ (v.RbNeAt_m402A P a ∧ gR a) :=
    hs.imp (fun ⟨hl, hg⟩ => ⟨hl.endBack_m58A hv, hg⟩)
      (fun ⟨hrb, hg⟩ => ⟨hrb.endBack_m402A hv, hg⟩)
  rcases hsyn P a hs₀ with hns | hfc
  · exact .inl fun hsp => hns (hv.foldedSpineAlong_back_tu P hsp)
  · exact .inr (hfc.endShape hv fun _ _ h => h)

/-- **Across the dead-hidden cleanup.** -/
theorem Env.NfSynN_m372B.dropDeadHidden_m372B {n : Nat} {gL gR : Lifetime → Prop} {E Ω : Env}
    (h : Env.NfSynN_m372B n gL gR E Ω) : Env.NfSynN_m372B n gL gR E Ω.dropDeadHidden := by
  change Env.NfSynN_m372B n gL gR E (Ω.mapValuesTuD Value.dropDeadHidden)
  refine h.of_forall₂_m372B (R := fun v v' => v' = v.dropDeadHidden)
    ((Env.mapValuesTuD_forall₂ Value.dropDeadHidden Ω).imp fun _ _ h => h) ?_
  intro v v' hvv' hsyn
  subst hvv'
  exact Value.subjA_dropDeadHidden_m402A v hsyn

/-! ### The walk -/

/-- **Across a DEAD-RIGHT-F step** (the written dead borrow is a leaf). -/
theorem Env.NfSynN_m372B.foldDeadRight_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {n : Nat}
    {gL gR : Lifetime → Prop} {E : Env} {i : Nat} {Ω Ω' : Env}
    (hfd : Env.FoldDeadRightAt D Δ Γ i Ω Ω') (h : Env.NfSynN_m372B n gL gR E Ω) :
    Env.NfSynN_m372B n gL gR E Ω' := by
  obtain ⟨x, root, out, Q, T, nn, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
    β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrM, hwP, -, -, -, -, -, rfl⟩ := hfd
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK₁ : Write (.adt T nn false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
      (.adt T nn false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    .fieldAdt rfl hget' rfl rfl hwP
  have hrK₁ : Read (.adt T nn false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .fieldAdt rfl hget' rfl hrM
  exact h.leaf_m372B hget (hrK.append hrK₁) (Write.append hrK hwK₁ hwK)
    (fun _ _ hs => by simp [Value.FoldedSpineAlong] at hs) (Value.noSubjA_of_m402A rfl)

/-- **Across a step of the post-phase walk**: W, ARL-LIFT and AW update a current-frame binding
    (round I1), below the offset; DEAD-RIGHT-F writes a dead borrow. -/
theorem Env.NfSynN_m372B.postWalkStep_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {n : Nat} {gL gR : Lifetime → Prop} {E Ω Ω' : Env}
    (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω') (hn : Ω.curFrame.bindings.length ≤ n)
    (h : Env.NfSynN_m372B n gL gR E Ω) : Env.NfSynN_m372B n gL gR E Ω' := by
  rcases hs with hW | ⟨i, hfd, -⟩ | hAL | hAW | hRD | hFF | hRC
  · obtain ⟨i, out, hi, rfl⟩ := hW.cur_m364A
    exact h.update_lt_m372B' (lt_of_lt_of_le hi hn)
  · exact h.foldDeadRight_m372B hfd
  · obtain ⟨i, out, hi, rfl⟩ := hAL.cur_m364A
    exact h.update_lt_m372B' (lt_of_lt_of_le hi hn)
  · obtain ⟨i, x, root, out, -, hi, -, rfl⟩ := hAW.rootData
    exact h.update_lt_m372B' (lt_of_lt_of_le hi hn)
  · obtain ⟨i, x, root, out, -, hi, -, rfl⟩ := hRD.rootData
    exact h.update_lt_m372B' (lt_of_lt_of_le hi hn)
  · obtain ⟨i, out, hi, rfl⟩ := hFF.update
    exact h.update_lt_m372B' (lt_of_lt_of_le hi hn)
  · obtain ⟨i, out, hi, rfl⟩ := hRC.update
    exact h.update_lt_m372B' (lt_of_lt_of_le hi hn)

/-- Along the post-phase walk. -/
theorem Env.NfSynN_m372B.postWalk_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {n : Nat} {gL gR : Lifetime → Prop} {E Ω Ω' : Env}
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω Ω')
    (hn : ∀ X, Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω X →
      X.curFrame.bindings.length ≤ n)
    (h : Env.NfSynN_m372B n gL gR E Ω) : Env.NfSynN_m372B n gL gR E Ω' := by
  induction hwalk with
  | refl => exact h
  | tail hpre hstep ih => exact ih.postWalkStep_m372B hstep (hn _ hpre)

/-! ### The End run and the walk start (round m402A) -/

/-- **Across ReorgEnd/Rv-EnlargeCyclicSets** (round m402A: through the run form at no exemption,
    `EnlargeCyclicSets.synRunG_m402A`). -/
theorem EnlargeCyclicSets.nfSynN_m372B {G : BC.LftCtx} {n : Nat} {gL gR : Lifetime → Prop}
    {E Ω Ω' : Env} (h : EnlargeCyclicSets G Ω Ω') (hN : Env.NfSynN_m372B n gL gR E Ω) :
    Env.NfSynN_m372B n gL gR E Ω' := by
  have hL := (EnlargeCyclicSets.synRunG_m402A Env.subjNodeLand_m402A h
    (Env.SynRunG_m402A.of_plain (fun _ => False) fun i x root P a hi hb hl hg =>
      hN i x root P a hi hb (.inl ⟨hl, hg⟩))).to_plain
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => hd
  have hR := (EnlargeCyclicSets.synRunG_m402A Env.subjNodeRb_m402A h
    (Env.SynRunG_m402A.of_plain (fun _ => False) fun i x root P a hi hb hrb hg =>
      hN i x root P a hi hb (.inr ⟨hrb, hg⟩))).to_plain
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => hd
  intro i x root P a hi hb hs
  rcases hs with ⟨hl, hg⟩ | ⟨hrb, hg⟩
  · exact hL i x root P a hi hb hl hg
  · exact hR i x root P a hi hb hrb hg

/-- **The depth form across the End's runtime part** (from `sim_inv` at the End's entry; round
    m402A): through the run form with the pending exemption (`Env.endRunPlain_m402A`); the current
    frame's length is kept. -/
theorem Env.NfSynN_m372B.endRun_m402A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_f : Env} {n : Nat} {gL gR : Lifetime → Prop} {E : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hnone : Ω_f.noLifetimeFor (Γ.kill Alpha))
    (hn : Ω.curFrame.bindings.length ≤ n) (h : Env.NfSynN_m372B n gL gR E Ω) :
    Env.NfSynN_m372B n gL gR E Ω_f ∧ Ω_f.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  obtain ⟨hL, hlen⟩ := Env.endRunPlain_m402A Env.subjNodeLand_m402A hinv hgroup hchecked hnone hn
    fun i x root P a hi hb hl hg => h i x root P a hi hb (.inl ⟨hl, hg⟩)
  obtain ⟨hR, -⟩ := Env.endRunPlain_m402A Env.subjNodeRb_m402A hinv hgroup hchecked hnone hn
    fun i x root P a hi hb hrb hg => h i x root P a hi hb (.inr ⟨hrb, hg⟩)
  refine ⟨fun i x root P a hi hb hs => ?_, hlen⟩
  rcases hs with ⟨hl, hg⟩ | ⟨hrb, hg⟩
  · exact hL i x root P a hi hb hl hg
  · exact hR i x root P a hi hb hrb hg

/-- **`outer_nf_syn` at the start of the post-phase walk, from `sim_inv` at the End's entry**
    (round m360A; restated round m402A with V1's clause): the field `outer_nf_syn` in its depth
    form at the current frame's length across the End run (`Env.NfSynN_m372B.endRun_m402A`: the
    dying lifetimes are pending along the run, none is left at its end, `hnone`), the metadata End
    and the dead-hidden cleanup; the chain restored by the inclusions of every phase. No row. -/
theorem Env.OuterNFSyn_m349I.walkStart_m360A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hnone : Ω_f.noLifetimeFor (Γ.kill Alpha))
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω') :
    Env.OuterNFSyn_m349I (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := by
  have hnf : Env.OuterNFSyn_m349I Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerNFSyn
  have hshr := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
    (fun _ hα => BC.LftDead.dead rfl hα) Ω
  obtain ⟨hNf, hlf⟩ := hnf.toN_m372B.endRun_m402A hinv hgroup hchecked hnone le_rfl
  have hN := (hNf.endLifetimes_m372B hmetadata).dropDeadHidden_m372B
  have hlen : Ω'.dropDeadHidden.curFrame.bindings.length = Ω.curFrame.bindings.length :=
    (Env.curLen_of_frames_m372B ((Env.frames_dropDeadHidden Ω').trans hmetadata.1.symm).symm).trans
      hlf
  have hC : Env.ChainSubTuD Ω Ω'.dropDeadHidden := fun x _ hx =>
    Env.chainSub_dropDeadHidden_tuD Ω' 0 x (hmetadata.chainSub_tuD 0 x
      (hchecked.chainSub_m360A x (hshr.chainSub_m360A x hx)))
  have hfrL : Γ.frozen ⊆ (Γ.kill Alpha).live := by
    rw [← hgroup.killSet_frozen]
    exact (Γ.kill Alpha).frozenLive
  have hR : Env.frz Γ Ω ⊆ Env.frz (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := by
    have hancD : Ω'.dropDeadHidden.anchors.Perm Ω'.dropDeadHidden.anchors := List.Perm.refl _
    have hR0 := Env.reach_persist_endExit hshr hchecked hmetadata hfrL hancD
    unfold Env.frz
    rw [BC.LftCtx.endLifetimes, hgroup.killSet_frozen]
    exact hR0
  refine hN.toNF_m372B hlen.ge (fun a ha hf => ha ?_) (fun a ha hfz => ⟨fun hf => ha ?_, fun hr => hfz (hR hr)⟩) hC
  · rw [BC.LftCtx.endLifetimes, hgroup.killSet_frozen]
    exact hf
  · rw [BC.LftCtx.endLifetimes, hgroup.killSet_frozen]
    exact hf

end BorrowCheck.LLBCA

end
