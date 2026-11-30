module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MbSynDepth372

@[expose] public section

/-! # `outer_nf_syn` from a binding offset on, across the End (round m372B)

Proof-only (`reports/bc3-wB-m372.md`, goal 3). Round m360A's End transports
(`Call/Frame/OuterNFSynEnd360.lean`, `Call/Frame/OuterNFSynWalk360.lean`) for the clause from the
binding position `n` on with any gate and chain environment (`Env.NfSynN_m372B`; kit:
`Call/Frame/SynKit372.lean`): the environment-level forms, the End run (every rule of
`DirectReorgEnd`, the free slots read off m360A's run fact `Env.RunSyn_m360A` of the End's own
context), the metadata End, the dead-hidden cleanup and the post-phase walk.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Environment-level forms -/

/-- Across an environment write at a free slot. -/
theorem Env.NfSynN_m372B.envSlot_m372B {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env} {π : Path}
    {x : Value} (h : Env.NfSynN_m372B n g E Ω) (hn : Ω.curFrame.bindings.length ≤ n)
    (hw : EnvWrite Ω π x Ω') (hs : Env.SlotFreeAt_m360A Ω π) : Env.NfSynN_m372B n g E Ω' := by
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  exact h.slotWrite_m372B hget hu hwr fun hi x' hx => by
    subst hx
    exact hs x' root (hn.trans hi) hget

/-- Across an environment write of a leaf that is no landing subject. -/
theorem Env.NfSynN_m372B.envLeaf_m372B {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env} {π : Path}
    {x : Value} (h : Env.NfSynN_m372B n g E Ω) (hw : EnvWrite Ω π x Ω')
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ a, ¬ x.LandSubjectAt [] a) :
    Env.NfSynN_m372B n g E Ω' := by
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  exact h.leaf_m372B hget hu hwr hxS hxL

/-- Across an environment gated write. -/
theorem Env.NfSynN_m372B.envGate_m372B {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env} {π : Path}
    {x u : Value} (h : Env.NfSynN_m372B n g E Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hbelow : ∀ e Y a, x.LandSubjectAt (e :: Y) a →
      ¬ x.FoldedSpineAlong (e :: Y) ∨ x.InArlArbContent (e :: Y))
    (hat : ∀ a, x.LandSubjectAt [] a → u.LandSubjectAt [] a) : Env.NfSynN_m372B n g E Ω' := by
  obtain ⟨b, root, out, hget, hu, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact h.writeGate_m372B hget hu hwr hbelow hat

/-- Across an environment same-shape rewrite. -/
theorem Env.NfSynN_m372B.envSame_m372B {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env} {π : Path}
    {x u : Value} (h : Env.NfSynN_m372B n g E Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hH : Value.WalkHeadEqTuD u x) (hH' : Value.WalkHeadEqTuD x u) (hA : Value.AnchorHeadEqTuD u x)
    (hL : ∀ a, x.HardLoanAt [] a → u.HardLoanAt [] a) (hS : ∀ a, x.SoftNode a → u.SoftNode a) :
    Env.NfSynN_m372B n g E Ω' := by
  obtain ⟨b, root, out, hget, hu, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact h.update_same_m372B hget hwr hu hH hH' (fun S hS' => hS'.write_same_tuD hwr hu hH hA) hL hS

/-- Across an environment same-shape rewrite whose new node is no landing subject. -/
theorem Env.NfSynN_m372B.envSameNo_m372B {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env}
    {π : Path} {x u : Value} (h : Env.NfSynN_m372B n g E Ω) (hr : EnvRead Ω π u)
    (hw : EnvWrite Ω π x Ω') (hH : Value.WalkHeadEqTuD u x) (hH' : Value.WalkHeadEqTuD x u)
    (hA : Value.AnchorHeadEqTuD u x) (hx : x.isSubj_m360A = false) : Env.NfSynN_m372B n g E Ω' :=
  h.envSame_m372B hr hw hH hH' hA (fun a hl => absurd (.inl hl) (Value.noSubj_of_m360A hx a))
    fun a hs => absurd (.inr (Value.softLoanAt_iff.mpr ⟨x, .base rfl rfl, hs⟩))
      (Value.noSubj_of_m360A hx a)

/-- Across the write of a childless node that is no landing subject. -/
theorem Env.NfSynN_m372B.envBare_m372B {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env} {π : Path}
    {x u : Value} (h : Env.NfSynN_m372B n g E Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hc : ∀ e, x.childAt e = none) (hx : x.isSubj_m360A = false) : Env.NfSynN_m372B n g E Ω' :=
  h.envGate_m372B hr hw
    (fun e Y a hl => by
      obtain ⟨nd, hrn, -⟩ := hl.split_tuD
      exact (Value.noChild_below_m360A hc hrn).elim)
    fun a hl => absurd hl (Value.noSubj_of_m360A hx a)

/-! ### The End run -/

/-- **Across ReorgEnd-EnlargeCyclicSets** (both writes keep the node kind; the cyclic borrow's
    content is off every folded spine). -/
theorem EnlargeCyclicSets.nfSynN_m372B {G : BC.LftCtx} {n : Nat} {g : Lifetime → Prop}
    {E Ω Ω' : Env} (h : EnlargeCyclicSets G Ω Ω') (hN : Env.NfSynN_m372B n g E Ω) :
    Env.NfSynN_m372B n g E Ω' := by
  induction h with
  | refl => exact hN
  | tail _ hs ih =>
      cases hs with
      | mutable hb hl _ _ hw₁ hw₂ =>
          have hl₁ := EnvWrite.enlargeMut_loan_read hb hl hw₁
          refine (ih.envLeaf_m372B hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
            (Value.noSubj_m360A (fun _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ _ _ _ he => by cases he))).envGate_m372B hl₁ hw₂
            (fun e Y a hl' => by
              obtain ⟨nd, hrn, -⟩ := hl'.split_tuD
              exact (Value.noChild_below_m360A (fun e' => by
                cases e' with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
                hrn).elim)
            fun a hl' => absurd hl' (Value.noSubj_m360A (fun _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ _ _ _ he => by cases he) a)
      | @reserved π_l π_b vis ℓ Α_c Α'_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τ_s τ'_s v_c Ω₁ hl hb _ _ hw₁
          hw₂ =>
          have hb₁ := EnvWrite.enlargeRes_borrow_read hl hb hw₁
          have hc : ∀ e, (Value.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c).childAt e =
              (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c).childAt e := fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
          have hsp : ∀ e, (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c).FoldedSpineAlong [e] ↔
              (Value.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c).FoldedSpineAlong [e] := fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => exact Iff.rfl
          have hhe := Value.headEq_of_inert_m23 hc hsp Value.inert_cyclicResLoan_tuD
            Value.inert_cyclicResLoan_tuD Iff.rfl
          have hhe' := Value.headEq_of_inert_m23 (fun e => (hc e).symm) (fun e => (hsp e).symm)
            Value.inert_cyclicResLoan_tuD Value.inert_cyclicResLoan_tuD Iff.rfl
          refine (ih.envSame_m372B hl hw₁ hhe.1 hhe'.1 hhe.2 (fun a hl' => ?_)
            fun a hs => hs).envGate_m372B hb₁ hw₂
            (fun e Y a hl' => by
              obtain ⟨nd, hrn, -⟩ := hl'.split_tuD
              exact (Value.noChild_below_m360A (fun e' => by
                cases e' with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
                hrn).elim)
            fun a hl' => absurd hl' (Value.noSubj_m360A (fun _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ _ _ _ he => by cases he) a)
          rcases Value.HardLoanAt.nil_cases_tuD hl' with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, he⟩
          · cases he
          · cases he
          · cases he

/-- **Across one step of the End run** (every rule of `DirectReorgEnd`), given m360A's run fact
    of the End's own context at the step's source for the free slots (as
    `DirectReorgEnd.runSyn_m360A`, whose proof this is with the soft-slot companion dropped). -/
theorem DirectReorgEnd.nfSynN_m372B {Δ : TyVarCtx} {G Γ : BC.LftCtx} {n : Nat}
    {g : Lifetime → Prop} {E E' a b : Env} (h : DirectReorgEnd D Δ G a b)
    (hdy : ∀ α₀, α₀ ∉ G.live → α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden)
    (hn : a.curFrame.bindings.length ≤ n)
    (hR : Env.RunSyn_m360A Γ E a) (hN : Env.NfSynN_m372B n g E' a) :
    Env.NfSynN_m372B n g E' b := by
  have hdead : ∀ {α₀ : Lifetime}, BC.LftDead G (some α₀) →
      α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden := fun hd => hdy _ (Env.notLive_of_dead_m360A hd)
  cases h with
  | deadMutBorrow _ hw =>
      exact hN.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl)
  | pinnedMutBorrowReset _ _ hw =>
      exact hN.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl)
  | deadShrBorrow _ hw =>
      exact hN.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl)
  | shrBorrowKeep _ _ _ hw =>
      exact hN.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl)
  | shrBorrowKill _ _ hw =>
      exact hN.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl)
  | @shrLoan π vis ℓ α v hr _ hw =>
      have hc : ∀ e, (Value.shrLoan vis ℓ none v).childAt e = (Value.shrLoan vis ℓ α v).childAt e :=
        fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      have hsp : ∀ e, (Value.shrLoan vis ℓ α v).FoldedSpineAlong [e] ↔
          (Value.shrLoan vis ℓ none v).FoldedSpineAlong [e] := fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong]
      have hhe := Value.headEq_of_inert_m23 hc hsp Value.inert_shrLoan_tuD Value.inert_shrLoan_tuD
        Iff.rfl
      have hhe' := Value.headEq_of_inert_m23 (fun e => (hc e).symm) (fun e => (hsp e).symm)
        Value.inert_shrLoan_tuD Value.inert_shrLoan_tuD Iff.rfl
      exact hN.envSameNo_m372B hr hw hhe.1 hhe'.1 hhe.2 rfl
  | mutBorrowKeep hr _ _ hw =>
      exact hN.envSameNo_m372B hr hw Value.walkHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD
        Value.anchorHeadEq_mutBorrow_tuD rfl
  | mutBorrowKill _ hl hdisj hdα _ hw₁ _ _ _ hw₂ =>
      have h₁ := hN.envLeaf_m372B hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl)
      exact h₁.envSlot_m372B (by rw [EnvWrite.curLen_m372B hw₁]; exact hn) hw₂ ((hR.1.slotAt_m360A hl
        (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2).envWrite_m360A hw₁ hdisj)
  | virtualMutLoan hl hdα _ _ _ _ hw =>
      exact hN.envSlot_m372B hn hw (hR.1.slotAt_m360A hl
        (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))) (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2)
  | @fakeMutLoan π α v hr _ hw =>
      have hc : ∀ e, (Value.fakeMutLoan none v).childAt e = (Value.fakeMutLoan α v).childAt e :=
        fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      have hsp : ∀ e, (Value.fakeMutLoan α v).FoldedSpineAlong [e] ↔
          (Value.fakeMutLoan none v).FoldedSpineAlong [e] := fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong]
      have hhe := Value.headEq_of_inert_m23 hc hsp Value.inert_fakeMutLoan_tuD
        Value.inert_fakeMutLoan_tuD Iff.rfl
      have hhe' := Value.headEq_of_inert_m23 (fun e => (hc e).symm) (fun e => (hsp e).symm)
        Value.inert_fakeMutLoan_tuD Value.inert_fakeMutLoan_tuD Iff.rfl
      exact hN.envSameNo_m372B hr hw hhe.1 hhe'.1 hhe.2 rfl
  | cyclicMutBorrowKeep _ hw =>
      exact hN.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl)
  | cyclicMutLoan hr _ hw =>
      exact hN.envBare_m372B hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl
  | mutBorrowCyclic _ _ _ _ _ hw =>
      exact hN.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl)
  | pinnedMutBorrowKill _ hl hdisj hdα _ hw₁ _ _ _ hw₂ =>
      have h₁ := hN.envLeaf_m372B hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl)
      exact h₁.envSlot_m372B (by rw [EnvWrite.curLen_m372B hw₁]; exact hn) hw₂ ((hR.1.slotAt_m360A hl
        (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2).envWrite_m360A hw₁ hdisj)
  | pinnedMutBorrowCyclic _ _ _ _ _ hw =>
      exact hN.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl)
  | cyclicMutBorrow _ hl hdisj hw₁ _ _ _ hw₂ =>
      have h₁ := hN.envLeaf_m372B hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.noSubj_of_m360A rfl)
      exact h₁.envSlot_m372B (by rw [EnvWrite.curLen_m372B hw₁]; exact hn) hw₂
        ((hR.2.slotAt_m360A hl (.inl ⟨_, _, _, _, _, _, rfl⟩)).envWrite_m360A hw₁ hdisj)
  | resBorrowKeep hr _ _ hw =>
      exact hN.envBare_m372B hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hdα hdisj _ _ _ hvb hv'b _ _ _ _ _ hw₁ hw₂ =>
      have hsub : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).LandSubjectAt
          [] α₀ := by
        cases res_l with
        | true => exact .inl (.inr ⟨ℓ, α₀, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl, .inl rfl⟩)
        | false => exact .inr (.inl ⟨ℓ, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l, .base rfl rfl⟩)
      have h₁ := hN.envSlot_m372B hn hw₁ (hR.1.slotAt_m360A hl hsub (hdead hdα).1
        (hdead hdα).2.1 (hdead hdα).2.2)
      have hn₁ : Ω₁.curFrame.bindings.length ≤ n := by rw [EnvWrite.curLen_m372B hw₁]; exact hn
      cases res_b with
      | false =>
          rw [if_neg Bool.false_ne_true] at hv'b
          subst hv'b
          exact h₁.envSlot_m372B hn₁ hw₂ ((hR.2.slotAt_m360A hb
            (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))).envWrite_m360A hw₁ hdisj)
      | true =>
          rw [if_pos rfl] at hv'b
          subst hv'b
          exact h₁.envGate_m372B ((EnvWrite.read_disjoint hw₁ hdisj).mpr hb) hw₂
            (fun e Y a hl' => by
              obtain ⟨nd, hrn, -⟩ := hl'.split_tuD
              exact .inr (Value.arb_below_m360A hrn))
            fun a hl' => absurd hl' (Value.noSubj_of_m360A rfl a)
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l hl _ hdα _ _ _ _ _ _ _ _
      hw =>
      have hsub : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).LandSubjectAt
          [] α₀ := by
        cases res_l with
        | true => exact .inl (.inr ⟨ℓ, α₀, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl, .inl rfl⟩)
        | false => exact .inr (.inl ⟨ℓ, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l, .base rfl rfl⟩)
      exact hN.envSlot_m372B hn hw (hR.1.slotAt_m360A hl hsub (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2)
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj _ _ _ hw₁ hw₂ =>
      have h₁ := hN.envGate_m372B hl hw₁
        (fun e Y a hl' => by
          obtain ⟨nd, hrn, -⟩ := hl'.split_tuD
          exact (Value.noChild_below_m360A (fun e' => by
            cases e' with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hrn).elim)
        fun a hl' => by
          rcases Value.LandSubjectAt.nil_cases hl' with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
          · cases he
            exact .inr (.inr ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, .base rfl rfl⟩)
          · cases he
          · cases he
          · simp [Value.SoftNode] at hsn
      exact h₁.envSlot_m372B (by rw [EnvWrite.curLen_m372B hw₁]; exact hn) hw₂ ((hR.2.slotAt_m360A hb
        (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))).envWrite_m360A hw₁ hdisj)
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      exact hN.envSlot_m372B hn hw (hR.1.slotAt_m360A hl
        (.inr (.inr ⟨_, _, _, _, _, _, _, .base rfl rfl⟩)) (hdead hβ₀).1 (hdead hβ₀).2.1
        (hdead hβ₀).2.2)
  | cyclicResBorrowKeep hr _ _ hw =>
      exact hN.envBare_m372B hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl
  | activatedResBorrow hr _ _ hw =>
      exact hN.envSameNo_m372B hr hw Value.headEq_activatedResBorrow_tuD.1
        Value.headEq_activatedResBorrow_tuD.1 Value.headEq_activatedResBorrow_tuD.2 rfl
  | resLoanKeep hr _ _ hw =>
      exact hN.envSame_m372B hr hw Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.1
        Value.headEq_resLoan_tuD.2.1 Value.headEq_resLoan_tuD.2.2.1 Value.headEq_resLoan_tuD.2.2.2
  | activatedResLoan hr _ _ hw =>
      exact hN.envSameNo_m372B hr hw Value.headEq_activatedResLoan_tuD.1
        Value.headEq_activatedResLoan_tuD.1 Value.headEq_activatedResLoan_tuD.2 rfl
  | enlargeCyclicSets he => exact EnlargeCyclicSets.nfSynN_m372B he hN

/-- **Along the End's checked run**, with m360A's run fact. -/
theorem ReorgEnd.Checked.nfSynN_m372B {Δ : TyVarCtx} {G Γ : BC.LftCtx} {n : Nat}
    {g : Lifetime → Prop} {E E' Ω Ω' : Env} (hc : ReorgEnd.Checked D Δ G Ω Ω')
    (hdy : ∀ a, ReorgEnd.Checked D Δ G Ω a →
      ∀ α₀, α₀ ∉ G.live → α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden)
    (hn : ∀ a, ReorgEnd.Checked D Δ G Ω a → a.curFrame.bindings.length ≤ n)
    (hR : Env.RunSyn_m360A Γ E Ω) (hN : Env.NfSynN_m372B n g E' Ω) :
    Env.RunSyn_m360A Γ E Ω' ∧ Env.NfSynN_m372B n g E' Ω' := by
  induction hc with
  | refl => exact ⟨hR, hN⟩
  | tail hprefix hlast ih =>
      exact ⟨hlast.2.2.1.runSyn_m360A (hdy _ hprefix) ih.1,
        hlast.2.2.1.nfSynN_m372B (hdy _ hprefix) (hn _ hprefix) ih.1 ih.2⟩

/-- **Across the ending of the hard shared borrows** (leaf writes). -/
theorem ShrEnvEnd.nfSynN_m372B {G : BC.LftCtx} {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env}
    (hs : ShrEnvEnd G Ω Ω') (hN : Env.NfSynN_m372B n g E Ω) : Env.NfSynN_m372B n g E Ω' := by
  induction hs with
  | refl => exact hN
  | tail _ hst ih =>
      cases hst with
      | kill _ _ hw =>
          exact ih.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
            (Value.noSubj_of_m360A rfl)

/-- **Across the metadata End** (subjects pulled back at the same path). -/
theorem Env.NfSynN_m372B.endLifetimes_m372B {G : BC.LftCtx} {n : Nat} {g : Lifetime → Prop}
    {E Ω Ω' : Env} (h : Env.NfSynN_m372B n g E Ω) (hE : Env.EndLifetimes D G Ω Ω') :
    Env.NfSynN_m372B n g E Ω' := by
  refine h.of_forall₂_m372B hE.2 fun v v' hv hsyn P a hs hf => ?_
  rcases hsyn P a (hs.endBack_m58A hv) hf with hns | harl | hfc
  · exact .inl fun hsp => hns (hv.foldedSpineAlong_back_tu P hsp)
  · exact .inr (.inl (harl.endShape hv))
  · exact .inr (.inr (hfc.endShape hv fun _ _ h => h))

/-- **Across the dead-hidden cleanup.** -/
theorem Env.NfSynN_m372B.dropDeadHidden_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env}
    (h : Env.NfSynN_m372B n g E Ω) : Env.NfSynN_m372B n g E Ω.dropDeadHidden := by
  change Env.NfSynN_m372B n g E (Ω.mapValuesTuD Value.dropDeadHidden)
  refine h.of_forall₂_m372B (R := fun v v' => v' = v.dropDeadHidden)
    ((Env.mapValuesTuD_forall₂ Value.dropDeadHidden Ω).imp fun _ _ h => h) ?_
  intro v v' hvv' hsyn
  subst hvv'
  exact Value.syn_dropDeadHidden_m360A v hsyn

/-! ### The walk -/

/-- **Across a DEAD-RIGHT-F step** (the written dead borrow is a leaf). -/
theorem Env.NfSynN_m372B.foldDeadRight_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {n : Nat}
    {g : Lifetime → Prop} {E : Env} {i : Nat} {Ω Ω' : Env}
    (hfd : Env.FoldDeadRightAt D Δ Γ i Ω Ω') (h : Env.NfSynN_m372B n g E Ω) :
    Env.NfSynN_m372B n g E Ω' := by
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
    (fun _ _ hs => by simp [Value.FoldedSpineAlong] at hs)
    (Value.not_landSubjectAt_nil_m354A (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ he => by cases he))

/-- **Across a step of the post-phase walk**: W, ARL-LIFT and AW update a current-frame binding
    (round I1), below the offset; DEAD-RIGHT-F writes a dead borrow. -/
theorem Env.NfSynN_m372B.postWalkStep_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env}
    (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω') (hn : Ω.curFrame.bindings.length ≤ n)
    (h : Env.NfSynN_m372B n g E Ω) : Env.NfSynN_m372B n g E Ω' := by
  rcases hs with hW | ⟨i, hfd, -⟩ | hAL | hAW | hRD
  · obtain ⟨i, out, hi, rfl⟩ := hW.cur_m364A
    exact h.update_lt_m372B' (lt_of_lt_of_le hi hn)
  · exact h.foldDeadRight_m372B hfd
  · obtain ⟨i, out, hi, rfl⟩ := hAL.cur_m364A
    exact h.update_lt_m372B' (lt_of_lt_of_le hi hn)
  · obtain ⟨i, x, root, out, -, hi, -, rfl⟩ := hAW.rootData
    exact h.update_lt_m372B' (lt_of_lt_of_le hi hn)
  · obtain ⟨i, x, root, out, -, hi, -, rfl⟩ := hRD.rootData
    exact h.update_lt_m372B' (lt_of_lt_of_le hi hn)

/-- Along the post-phase walk. -/
theorem Env.NfSynN_m372B.postWalk_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env}
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω Ω')
    (hn : ∀ X, Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω X →
      X.curFrame.bindings.length ≤ n)
    (h : Env.NfSynN_m372B n g E Ω) : Env.NfSynN_m372B n g E Ω' := by
  induction hwalk with
  | refl => exact h
  | tail hpre hstep ih => exact ih.postWalkStep_m372B hstep (hn _ hpre)

end BorrowCheck.LLBCA

end
