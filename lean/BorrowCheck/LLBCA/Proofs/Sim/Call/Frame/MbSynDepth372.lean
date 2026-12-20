module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynKit372
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterMbSynEnd366
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynEndRun402

@[expose] public section

/-! # `outer_mb_syn` from a binding offset on, across the End (round m372B, restated round m402A)

Proof-only (`reports/bc3-wB-m372.md`, goal 3; `reports/bc3-wA-m402.md`). The clause from the binding
position `n` on with any gate and chain environment (`Env.MbSynN_m372B`; kit:
`Call/Frame/SynKit372.lean`) across the End. Round m402A (V1's exemption-free clause): the End run
(the hard shared-borrow batch and the checked run) through the run form with the pending exemption
(`Env.endRunPlain_m402A`, at the subjects `Value.MbAt_m402A`); then the metadata End, the
dead-hidden cleanup and the post-phase walk (W, ARL-LIFT and AW update the current frame, below the
offset; DEAD-RIGHT-F writes a dead borrow). The stored clause at every walk state:
`Env.OuterMbSyn_m353I.walkState_m366A`.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The metadata End and the dead-hidden cleanup -/

/-- **Across the metadata End** (borrows pulled back with their initial lifetime, spines pulled
    back, activated contents and hiding folds carried forward). -/
theorem Env.MbSynN_m372B.endLifetimes_m372B {n : Nat} {g : Lifetime → Prop} {G : BC.LftCtx}
    {E Ω Ω' : Env} (h : Env.MbSynN_m372B n g E Ω) (hE : Env.EndLifetimes D G Ω Ω') :
    Env.MbSynN_m372B n g E Ω' := by
  refine h.of_forall₂_m372B hE.2.1 fun v v' hv hsyn P ℓ α₀ α τ_p_0 τ_p w hr => ?_
  obtain ⟨r, hr₀, hrel⟩ := Value.EndLifetimes.read_back_tu P hv hr
  obtain ⟨τ₁, τ₂, w₀, rfl⟩ := Value.EndLifetimes.mutBorrow_back_tu hrel
  have h' := hsyn P ℓ α₀ α τ₁ τ₂ w₀ hr₀
  refine ⟨fun hg => ?_, fun a ha hg => ?_⟩
  · rcases h'.1 hg with hns | hfc
    · exact .inl fun hsp => hns (hv.foldedSpineAlong_back_tu P hsp)
    · exact .inr (hfc.endShape hv fun _ _ h => h)
  · rcases h'.2 a ha hg with hns | hfc
    · exact .inl fun hsp => hns (hv.foldedSpineAlong_back_tu P hsp)
    · exact .inr (hfc.endShape hv fun _ _ h => h)

/-- **Across the dead-hidden cleanup.** -/
theorem Env.MbSynN_m372B.dropDeadHidden_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env}
    (h : Env.MbSynN_m372B n g E Ω) : Env.MbSynN_m372B n g E Ω.dropDeadHidden := by
  change Env.MbSynN_m372B n g E (Ω.mapValuesTuD Value.dropDeadHidden)
  refine h.of_forall₂_m372B (R := fun v v' => v' = v.dropDeadHidden)
    ((Env.mapValuesTuD_forall₂ Value.dropDeadHidden Ω).imp fun _ _ h => h) ?_
  intro v v' hvv' hsyn
  subst hvv'
  have key : ∀ {a b : Value}, Relation.ReflTransGen Value.SlRemoveTuD a b →
      (∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w : Value), Read a P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        (g α₀ → ¬ a.FoldedSpineAlong P ∨ a.InsideFoldedHidingChainAlong E P α₀) ∧
        (∀ a', α = some a' → g a' →
          ¬ a.FoldedSpineAlong P ∨ a.InsideFoldedHidingChainAlong E P a')) →
      ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w : Value), Read b P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        (g α₀ → ¬ b.FoldedSpineAlong P ∨ b.InsideFoldedHidingChainAlong E P α₀) ∧
        (∀ a', α = some a' → g a' →
          ¬ b.FoldedSpineAlong P ∨ b.InsideFoldedHidingChainAlong E P a') := by
    intro a b hab
    induction hab with
    | refl => exact fun h => h
    | tail _ hs ih => exact fun h => Value.mbSyn_slRemove_m366A hs (ih h)
  exact key (Value.dropDeadHidden_chain_tuD v) hsyn

/-! ### The walk -/

/-- **`outer_mb_syn` (fixed form) across a DEAD-RIGHT-F step** (the written dead borrow keeps the
    old borrow below it, off every folded spine). -/
theorem Env.MbSynN_m372B.foldDeadRight_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {n : Nat} {g : Lifetime → Prop} {E : Env} {i : Nat} {Ω Ω' : Env}
    (hfd : Env.FoldDeadRightAt D Δ Γ i Ω Ω') (h : Env.MbSynN_m372B n g E Ω) :
    Env.MbSynN_m372B n g E Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
    β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrM, hwP, -, -, -, -, -, rfl⟩ := hfd
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK₁ : Write (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    .fieldAdt rfl hget' rfl rfl hwP
  have hrK₁ : Read (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .fieldAdt rfl hget' rfl hrM
  exact h.leaf_m372B hget (hrK.append hrK₁) (Write.append hrK hwK₁ hwK)
    (fun _ _ hs => by simp [Value.FoldedSpineAlong] at hs) (Value.notMb_of_m366A rfl)

/-- **`outer_mb_syn` (fixed form) across a step of the post-phase walk**: W, ARL-LIFT and AW
    update a current-frame binding (round I1: their relations' last conjunct), DEAD-RIGHT-F writes
    a dead borrow. No invariant needed: the gate and the chain environment are fixed. -/
theorem Env.MbSynN_m372B.postWalkStep_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env}
    (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω') (hn : Ω.curFrame.bindings.length ≤ n)
    (h : Env.MbSynN_m372B n g E Ω) : Env.MbSynN_m372B n g E Ω' := by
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

/-- `outer_mb_syn` (fixed form) along the post-phase walk. -/
theorem Env.MbSynN_m372B.postWalk_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env}
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω Ω')
    (hn : ∀ X, Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω X →
      X.curFrame.bindings.length ≤ n)
    (h : Env.MbSynN_m372B n g E Ω) : Env.MbSynN_m372B n g E Ω' := by
  induction hwalk with
  | refl => exact h
  | tail hpre hstep ih => exact ih.postWalkStep_m372B hstep (hn _ hpre)


/-- A step of the post-phase walk keeps the frames (it updates one binding). -/
theorem Env.PostWalkStep.frames_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω') :
    Ω'.frames = Ω.frames := by
  rcases hs with hW | ⟨i, hfd, -⟩ | hAL | hAW | hRD | hFF | hRC
  · obtain ⟨i, out, -, rfl⟩ := hW.cur_m364A
    exact Env.frames_update Ω i out
  · obtain ⟨-, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, rfl⟩ := hfd
    exact Env.frames_update Ω i out
  · obtain ⟨i, out, -, rfl⟩ := hAL.cur_m364A
    exact Env.frames_update Ω i out
  · obtain ⟨i, -, -, out, -, -, -, rfl⟩ := hAW.rootData
    exact Env.frames_update Ω i out
  · obtain ⟨i, -, -, out, -, -, -, rfl⟩ := hRD.rootData
    exact Env.frames_update Ω i out
  · exact hFF.frames
  · exact hRC.frames

/-! ### The End run (round m402A) -/

/-- The depth form's initial-lifetime clause is the plain run form at `Value.MbAt_m402A`. -/
theorem Env.MbSynN_m372B.toPlain_m402A {n : Nat} {g : Lifetime → Prop} {E Ω : Env}
    (h : Env.MbSynN_m372B n g E Ω) : Env.SynPlainG_m402A n Value.MbAt_m402A g E Ω := by
  intro i x root P a hi hb hs hg
  obtain ⟨ℓ, α, τ_p_0, τ_p, w, hr⟩ := hs
  exact (h i x root P ℓ a α τ_p_0 τ_p w hi hb hr).1 hg

/-- The depth form's view-lifetime clause is the plain run form at `Value.MbViewAt_m625A`. -/
theorem Env.MbSynN_m372B.toPlainV_m625A {n : Nat} {g : Lifetime → Prop} {E Ω : Env}
    (h : Env.MbSynN_m372B n g E Ω) : Env.SynPlainG_m402A n Value.MbViewAt_m625A g E Ω := by
  intro i x root P a hi hb hs hg
  obtain ⟨ℓ, α₀, τ_p_0, τ_p, w, hr⟩ := hs
  exact (h i x root P ℓ α₀ (some a) τ_p_0 τ_p w hi hb hr).2 a rfl hg

/-- Back from the plain run forms at `Value.MbAt_m402A` and `Value.MbViewAt_m625A`. -/
theorem Env.SynPlainG_m402A.toMbN_m402A {n : Nat} {g : Lifetime → Prop} {E Ω : Env}
    (h : Env.SynPlainG_m402A n Value.MbAt_m402A g E Ω)
    (hV : Env.SynPlainG_m402A n Value.MbViewAt_m625A g E Ω) : Env.MbSynN_m372B n g E Ω :=
  fun i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr =>
    ⟨fun hg => h i x root P α₀ hi hb ⟨ℓ, α, τ_p_0, τ_p, w, hr⟩ hg,
     fun a ha hg => hV i x root P a hi hb ⟨ℓ, α₀, τ_p_0, τ_p, w, ha ▸ hr⟩ hg⟩

/-- **The depth form across the End's runtime part** (the hard shared-borrow batch and the checked
    run, from `sim_inv` at the End's entry; round m402A): through the run form with the pending
    exemption, discharged at the run's end by `noLifetimeFor` (`Env.endRunPlain_m402A`); the
    current frame's length is kept. -/
theorem Env.MbSynN_m372B.endRun_m402A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_f : Env} {n : Nat} {g : Lifetime → Prop} {E : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hnone : Ω_f.noLifetimeFor (Γ.kill Alpha))
    (hn : Ω.curFrame.bindings.length ≤ n) (h : Env.MbSynN_m372B n g E Ω) :
    Env.MbSynN_m372B n g E Ω_f ∧ Ω_f.curFrame.bindings.length = Ω.curFrame.bindings.length :=
  let h' := Env.endRunPlain_m402A Env.subjNodeMb_m402A hinv hgroup hchecked hnone hn
    h.toPlain_m402A
  let hV' := Env.endRunPlain_m402A Env.subjNodeMbView_m625A hinv hgroup hchecked hnone hn
    h.toPlainV_m625A
  ⟨h'.1.toMbN_m402A hV'.1, h'.2⟩

/-- **Across ReorgEnd/Rv-EnlargeCyclicSets** (round m402A: through the run form at no exemption,
    `EnlargeCyclicSets.synRunG_m402A`). -/
theorem EnlargeCyclicSets.mbSynN_m372B {n : Nat} {g : Lifetime → Prop} {G : BC.LftCtx}
    {E Ω Ω' : Env} (h : EnlargeCyclicSets G Ω Ω') (hM : Env.MbSynN_m372B n g E Ω) :
    Env.MbSynN_m372B n g E Ω' :=
  Env.SynPlainG_m402A.toMbN_m402A
    ((EnlargeCyclicSets.synRunG_m402A Env.subjNodeMb_m402A h
      (Env.SynRunG_m402A.of_plain (fun _ => False) hM.toPlain_m402A)).to_plain
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => hd)
    ((EnlargeCyclicSets.synRunG_m402A Env.subjNodeMbView_m625A h
      (Env.SynRunG_m402A.of_plain (fun _ => False) hM.toPlainV_m625A)).to_plain
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd => hd)

/-! ### At the walk's states -/

/-- **`outer_mb_syn` at every reached state of the post-phase walk, from `sim_inv` at the End's
    entry** (round m366A; restated round m402A with V1's clause): the field `outer_mb_syn` in its
    depth form at the current frame's length (gate `α₀ ∉ Γ.frozen ∪ frz(Γ, Ω₀)`, chain read in `Ω₀`)
    across the End run (`Env.MbSynN_m372B.endRun_m402A`: the dying lifetimes are pending along the
    run, none is left at its end, `hnone`), the metadata End, the dead-hidden cleanup and the walk;
    at the walk's state `Ω₁` the frozen set is `Γ`'s, `frz` only grew (`Env.outerProt_persist'`,
    then the walk keeps the hidden lifetimes and the anchor pairs: `hh`, `ha`) and so did the anchor
    chains. No row. -/
theorem Env.OuterMbSyn_m353I.walkState_m366A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Tr : Nat → Lifetime → Prop} {Ω₀ Ω_f Ω Ω₁ : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω₀)
      (Ω₀.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω₀)) Ω_f)
    (hnone : Ω_f.noLifetimeFor (Γ.kill Alpha))
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω)
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha) Tr)
      Ω.dropDeadHidden Ω₁)
    (hh : Ω₁.hidden = Ω.dropDeadHidden.hidden)
    (ha : Ω₁.anchors.Perm Ω.dropDeadHidden.anchors) :
    Env.OuterMbSyn_m353I (Γ.endLifetimes Alpha) Ω₁ := by
  have hmb : Env.OuterMbSyn_m353I Γ Ω₀ := by
    simpa only [Env.consAnonList_nil] using hinv.outerMbSyn
  have hbatch := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω₀)
    (fun _ hα => BC.LftDead.dead rfl hα) Ω₀
  have hM₀ : Env.MbSynN_m372B Ω₀.curFrame.bindings.length
      (fun a => a ∉ Γ.frozen ∧ a ∉ Env.frz Γ Ω₀) Ω₀ Ω₀ := hmb.toN_m372B
  obtain ⟨hMf, hlf⟩ := hM₀.endRun_m402A hinv hgroup hsteps hnone le_rfl
  have hM₁ := (hMf.endLifetimes_m372B hend).dropDeadHidden_m372B
  have hfr : Ω.dropDeadHidden.frames = Ω_f.frames :=
    (Env.frames_dropDeadHidden Ω).trans hend.1.symm
  have hwF : ∀ X, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha) Tr)
      Ω.dropDeadHidden X → X.frames = Ω_f.frames := by
    intro X hX
    induction hX with
    | refl => exact hfr
    | tail _ hs ih => exact hs.frames_m372B.trans ih
  have hM₂ := hM₁.postWalk_m372B hwalk fun X hX =>
    ((Env.curLen_of_frames_m372B (hwF X hX).symm).trans hlf).le
  have hfz : (Γ.endLifetimes Alpha).frozen = Γ.frozen := by
    rw [BC.LftCtx.endLifetimes, hgroup.killSet_frozen]
  have hfrL : Γ.frozen ⊆ (Γ.kill Alpha).live := by
    rw [← hgroup.killSet_frozen]
    exact (Γ.kill Alpha).frozenLive
  have hfrz : Env.frz Γ Ω₀ ⊆ Env.frz (Γ.endLifetimes Alpha) Ω₁ :=
    (Env.outerProt_persist' (D := D) (Δ := Δ) hbatch hsteps hend hfrL (List.Perm.refl _)).trans
      (Env.frz_mono_of_sub (fun x hx => by rw [hfz]; exact hx) (fun x hx => by rw [hh]; exact hx)
        fun p hp => ha.mem_iff.mpr hp)
  have hC₀ : Env.ChainSubTuD Ω₀ Ω.dropDeadHidden := fun x _ hx =>
    Env.chainSub_dropDeadHidden_tuD Ω 0 x (hend.chainSub_tuD 0 x
      (hsteps.chainSub_m360A x (hbatch.chainSub_m360A x hx)))
  have hC₁ : ∀ a, Env.chain Ω.dropDeadHidden a ⊆ Env.chain Ω₁ a :=
    Env.chain_sub_of_iff_m354A (fun a => by rw [hh]) fun p => ha.mem_iff
  have hlen : Ω₁.curFrame.bindings.length = Ω₀.curFrame.bindings.length :=
    (Env.curLen_of_frames_m372B (hwF Ω₁ hwalk).symm).trans hlf
  exact hM₂.toMb_m372B (le_of_eq hlen.symm)
    (fun a hf hfz' => ⟨fun h' => hf (by rw [hfz]; exact h'), fun h' => hfz' (hfrz h')⟩)
    (fun a => (hC₀ a).trans (hC₁ a))

end BorrowCheck.LLBCA

end
