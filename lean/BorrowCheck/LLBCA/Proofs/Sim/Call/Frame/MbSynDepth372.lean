module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynKit372
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterMbSynEnd366

@[expose] public section

/-! # `outer_mb_syn` from a binding offset on, across the End (round m372B)

Proof-only (`reports/bc3-wB-m372.md`, goal 3). Round m366A's End transports
(`Call/Frame/OuterMbSynEnd366.lean`) for the clause from the binding position `n` on with any gate
and chain environment (`Env.MbSynN_m372B`; kit: `Call/Frame/SynKit372.lean`): the environment-level
forms, every rule of `DirectReorgEnd` (the free slots of the give-backs read at
`|Ω.curFrame| ≤ n`, `Env.SlotFreeAt_m360A`), the checked run, the hard shared-borrow batch, the
metadata End, the dead-hidden cleanup and the post-phase walk (W, ARL-LIFT and AW update the current
frame, below the offset; DEAD-RIGHT-F writes a dead borrow).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Environment-level forms -/

/-- Across an environment write at a free slot. -/
theorem Env.MbSynN_m372B.envSlot_m372B {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env} {π : Path}
    {x : Value} (h : Env.MbSynN_m372B n g E Ω) (hn : Ω.curFrame.bindings.length ≤ n)
    (hw : EnvWrite Ω π x Ω') (hs : Env.SlotFreeAt_m360A Ω π) : Env.MbSynN_m372B n g E Ω' := by
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  exact h.slotWrite_m372B hget hu hwr fun hi x' hx => by
    subst hx
    exact hs x' root (hn.trans hi) hget

/-- Across an environment write of a leaf. -/
theorem Env.MbSynN_m372B.envLeaf_m372B {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env} {π : Path}
    {x : Value} (h : Env.MbSynN_m372B n g E Ω) (hw : EnvWrite Ω π x Ω')
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxM : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) : Env.MbSynN_m372B n g E Ω' := by
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  exact h.leaf_m372B hget hu hwr hxS hxM

/-- Across an environment write of an activated reserved borrow (everything below it is activated
    content). -/
theorem Env.MbSynN_m372B.envArb_m372B {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env} {π : Path}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {c : Value} (h : Env.MbSynN_m372B n g E Ω)
    (hw : EnvWrite Ω π (.activatedResBorrow α τ_p β τ_f c) Ω') :
    Env.MbSynN_m372B n g E Ω' := by
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  exact h.writeGate_m372B hget hu hwr (fun e Y _ _ _ _ _ _ hrn => .inr (Value.arb_below_m360A hrn))
    fun _ _ _ _ _ _ he => by cases he

/-- Across an environment same-shape rewrite. -/
theorem Env.MbSynN_m372B.envSame_m372B {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env} {π : Path}
    {x u : Value} (h : Env.MbSynN_m372B n g E Ω) (hr : EnvRead Ω π u)
    (hw : EnvWrite Ω π x Ω') (hH : Value.WalkHeadEqTuD u x) (hH' : Value.WalkHeadEqTuD x u)
    (hA : Value.AnchorHeadEqTuD u x)
    (hM : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ (α' : Option Lifetime) (τ₁ τ₂ : BC.Ty) (w₀ : Value), u = .mutBorrow ℓ α₀ α' τ₁ τ₂ w₀) :
    Env.MbSynN_m372B n g E Ω' := by
  obtain ⟨b, root, out, hget, hu, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact h.update_same_m372B hget hwr hu hH hH' (fun S hS' => hS'.write_same_tuD hwr hu hH hA) hM

/-- Across an environment same-shape rewrite whose new node is no mutable borrow. -/
theorem Env.MbSynN_m372B.envSameNo_m372B {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env} {π : Path}
    {x u : Value} (h : Env.MbSynN_m372B n g E Ω) (hr : EnvRead Ω π u)
    (hw : EnvWrite Ω π x Ω') (hH : Value.WalkHeadEqTuD u x) (hH' : Value.WalkHeadEqTuD x u)
    (hA : Value.AnchorHeadEqTuD u x)
    (hxM : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) : Env.MbSynN_m372B n g E Ω' :=
  h.envSame_m372B hr hw hH hH' hA fun ℓ α₀ α τ_p_0 τ_p w he => absurd he (hxM ℓ α₀ α τ_p_0 τ_p w)

/-! ### One step of the End run -/

/-- **`outer_mb_syn` (fixed form) across ReorgEnd-EnlargeCyclicSets** (every write is a cyclic
    node: no folded spine below it, no mutable borrow). -/
theorem EnlargeCyclicSets.mbSynN_m372B {n : Nat} {g : Lifetime → Prop} {G : BC.LftCtx} {E Ω Ω' : Env}
    (h : EnlargeCyclicSets G Ω Ω') (hM : Env.MbSynN_m372B n g E Ω) :
    Env.MbSynN_m372B n g E Ω' := by
  induction h with
  | refl => exact hM
  | tail _ hs ih =>
      cases hs with
      | mutable _ _ _ _ hw₁ hw₂ =>
          exact (ih.envLeaf_m372B hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
            (Value.notMb_of_m366A rfl)).envLeaf_m372B hw₂
            (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) (Value.notMb_of_m366A rfl)
      | reserved _ _ _ _ hw₁ hw₂ =>
          exact (ih.envLeaf_m372B hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
            (Value.notMb_of_m366A rfl)).envLeaf_m372B hw₂
            (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) (Value.notMb_of_m366A rfl)

/-- **`outer_mb_syn` (fixed form) across one step of the End run** (every rule of
    `DirectReorgEnd`), given m360A's run fact at the step's source for the free slots: leaves and
    same-shape rewrites keep it; every give-back writes its content at a free slot (a hard or soft
    loan of a dying lifetime, neither frozen nor hidden: `hdy`; or a soft slot), carried across the
    step's first write at a disjoint path; the activation writes an activated reserved borrow or,
    at `res = false`, a mutable borrow at a soft slot. -/
theorem DirectReorgEnd.mbSynN_m372B {Δ : TyVarCtx} {G Γ : BC.LftCtx} {n : Nat} {g : Lifetime → Prop}
    {E a b : Env} (h : DirectReorgEnd D Δ G a b)
    (hdy : ∀ α₀, α₀ ∉ G.live → α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden)
    (hn : a.curFrame.bindings.length ≤ n)
    (hR : Env.RunSyn_m360A Γ E a) (hM : Env.MbSynN_m372B n g E a) :
    Env.MbSynN_m372B n g E b := by
  have hdead : ∀ {α₀ : Lifetime}, BC.LftDead G (some α₀) →
      α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden := fun hd => hdy _ (Env.notLive_of_dead_m360A hd)
  cases h with
  | deadMutBorrow _ hw =>
      exact hM.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | pinnedMutBorrowReset _ _ hw =>
      exact hM.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | deadShrBorrow _ hw =>
      exact hM.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | shrBorrowKeep _ _ _ hw =>
      exact hM.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | shrBorrowKill _ _ hw =>
      exact hM.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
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
      exact hM.envSameNo_m372B hr hw hhe.1 hhe'.1 hhe.2 (Value.notMb_of_m366A rfl)
  | mutBorrowKeep hr _ _ hw =>
      exact hM.envSame_m372B hr hw Value.walkHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD
        Value.anchorHeadEq_mutBorrow_tuD fun _ _ _ _ _ _ he => by
          cases he
          exact ⟨_, _, _, _, rfl⟩
  | mutBorrowKill _ hl hdisj hdα _ hw₁ _ _ _ hw₂ =>
      have h₁ := hM.envLeaf_m372B hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
      exact h₁.envSlot_m372B (by rw [EnvWrite.curLen_m372B hw₁]; exact hn) hw₂ ((hR.1.slotAt_m360A hl
        (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2).envWrite_m360A hw₁ hdisj)
  | virtualMutLoan hl hdα _ _ _ _ hw =>
      exact hM.envSlot_m372B hn hw (hR.1.slotAt_m360A hl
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
      exact hM.envSameNo_m372B hr hw hhe.1 hhe'.1 hhe.2 (Value.notMb_of_m366A rfl)
  | cyclicMutBorrowKeep _ hw =>
      exact hM.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | cyclicMutLoan _ _ hw =>
      exact hM.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | mutBorrowCyclic _ _ _ _ _ hw =>
      exact hM.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | pinnedMutBorrowKill _ hl hdisj hdα _ hw₁ _ _ _ hw₂ =>
      have h₁ := hM.envLeaf_m372B hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
      exact h₁.envSlot_m372B (by rw [EnvWrite.curLen_m372B hw₁]; exact hn) hw₂ ((hR.1.slotAt_m360A hl
        (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2).envWrite_m360A hw₁ hdisj)
  | pinnedMutBorrowCyclic _ _ _ _ _ hw =>
      exact hM.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | cyclicMutBorrow _ hl hdisj hw₁ _ _ _ hw₂ =>
      have h₁ := hM.envLeaf_m372B hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
      exact h₁.envSlot_m372B (by rw [EnvWrite.curLen_m372B hw₁]; exact hn) hw₂ ((hR.2.slotAt_m360A hl (.inl ⟨_, _, _, _, _, _, rfl⟩)).envWrite_m360A
        hw₁ hdisj)
  | resBorrowKeep _ _ _ hw =>
      exact hM.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hdα hdisj _ _ _ hvb hv'b _ _ _ _ _ hw₁ hw₂ =>
      have hsub : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).LandSubjectAt
          [] α₀ := by
        cases res_l with
        | true => exact .inl (.inr ⟨ℓ, α₀, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl, .inl rfl⟩)
        | false => exact .inr (.inl ⟨ℓ, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l, .base rfl rfl⟩)
      have h₁ := hM.envSlot_m372B hn hw₁ (hR.1.slotAt_m360A hl hsub (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2)
      cases res_b with
      | false =>
          rw [if_neg Bool.false_ne_true] at hv'b
          subst hv'b
          exact h₁.envSlot_m372B (by rw [EnvWrite.curLen_m372B hw₁]; exact hn) hw₂ ((hR.2.slotAt_m360A hb
            (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))).envWrite_m360A hw₁ hdisj)
      | true =>
          rw [if_pos rfl] at hv'b
          subst hv'b
          exact h₁.envArb_m372B hw₂
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l hl _ hdα _ _ _ _ _ _ _ _
      hw =>
      have hsub : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).LandSubjectAt
          [] α₀ := by
        cases res_l with
        | true => exact .inl (.inr ⟨ℓ, α₀, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl, .inl rfl⟩)
        | false => exact .inr (.inl ⟨ℓ, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l, .base rfl rfl⟩)
      exact hM.envSlot_m372B hn hw (hR.1.slotAt_m360A hl hsub (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2)
  | cyclicResBorrow hl hb hdisj _ _ _ hw₁ hw₂ =>
      have h₁ := hM.envLeaf_m372B hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
      exact h₁.envSlot_m372B (by rw [EnvWrite.curLen_m372B hw₁]; exact hn) hw₂ ((hR.2.slotAt_m360A hb
        (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))).envWrite_m360A hw₁ hdisj)
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      exact hM.envSlot_m372B hn hw (hR.1.slotAt_m360A hl
        (.inr (.inr ⟨_, _, _, _, _, _, _, .base rfl rfl⟩)) (hdead hβ₀).1 (hdead hβ₀).2.1
        (hdead hβ₀).2.2)
  | cyclicResBorrowKeep _ _ _ hw =>
      exact hM.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | activatedResBorrow hr _ _ hw =>
      exact hM.envSameNo_m372B hr hw Value.headEq_activatedResBorrow_tuD.1
        Value.headEq_activatedResBorrow_tuD.1 Value.headEq_activatedResBorrow_tuD.2
        (Value.notMb_of_m366A rfl)
  | resLoanKeep hr _ _ hw =>
      exact hM.envSameNo_m372B hr hw Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.1
        Value.headEq_resLoan_tuD.2.1 (Value.notMb_of_m366A rfl)
  | activatedResLoan hr _ _ hw =>
      exact hM.envSameNo_m372B hr hw Value.headEq_activatedResLoan_tuD.1
        Value.headEq_activatedResLoan_tuD.1 Value.headEq_activatedResLoan_tuD.2
        (Value.notMb_of_m366A rfl)
  | enlargeCyclicSets he => exact EnlargeCyclicSets.mbSynN_m372B he hM

/-! ### The run, the batch -/

/-- **`outer_mb_syn` (fixed form) with m360A's run fact along the End's checked run.** -/
theorem ReorgEnd.Checked.mbSynN_m372B {Δ : TyVarCtx} {G Γ : BC.LftCtx} {n : Nat} {g : Lifetime → Prop}
    {E Ω Ω' : Env} (hc : ReorgEnd.Checked D Δ G Ω Ω')
    (hdy : ∀ a, ReorgEnd.Checked D Δ G Ω a →
      ∀ α₀, α₀ ∉ G.live → α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden)
    (hn : ∀ a, ReorgEnd.Checked D Δ G Ω a → a.curFrame.bindings.length ≤ n)
    (hR : Env.RunSyn_m360A Γ E Ω) (hM : Env.MbSynN_m372B n g E Ω) :
    Env.RunSyn_m360A Γ E Ω' ∧ Env.MbSynN_m372B n g E Ω' := by
  induction hc with
  | refl => exact ⟨hR, hM⟩
  | tail hprefix hlast ih =>
      exact ⟨hlast.2.2.1.runSyn_m360A (hdy _ hprefix) ih.1,
        hlast.2.2.1.mbSynN_m372B (hdy _ hprefix) (hn _ hprefix) ih.1 ih.2⟩

/-- **`outer_mb_syn` (fixed form) across the ending of the hard shared borrows** (dead shared
    borrows written). -/
theorem ShrEnvEnd.mbSynN_m372B {G : BC.LftCtx} {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env}
    (hs : ShrEnvEnd G Ω Ω') (hM : Env.MbSynN_m372B n g E Ω) :
    Env.MbSynN_m372B n g E Ω' := by
  induction hs with
  | refl => exact hM
  | tail _ hst ih =>
      cases hst with
      | kill _ _ hw =>
          exact ih.envLeaf_m372B hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
            (Value.notMb_of_m366A rfl)

/-! ### The metadata End and the dead-hidden cleanup -/

/-- **Across the metadata End** (borrows pulled back with their initial lifetime, spines pulled
    back, activated contents and hiding folds carried forward). -/
theorem Env.MbSynN_m372B.endLifetimes_m372B {n : Nat} {g : Lifetime → Prop} {G : BC.LftCtx}
    {E Ω Ω' : Env} (h : Env.MbSynN_m372B n g E Ω) (hE : Env.EndLifetimes D G Ω Ω') :
    Env.MbSynN_m372B n g E Ω' := by
  refine h.of_forall₂_m372B hE.2 fun v v' hv hsyn P ℓ α₀ α τ_p_0 τ_p w hr hg => ?_
  obtain ⟨r, hr₀, hrel⟩ := Value.EndLifetimes.read_back_tu P hv hr
  obtain ⟨τ₁, τ₂, w₀, rfl⟩ := Value.EndLifetimes.mutBorrow_back_tu hrel
  rcases hsyn P ℓ α₀ α τ₁ τ₂ w₀ hr₀ hg with hns | harl | hfc
  · exact .inl fun hsp => hns (hv.foldedSpineAlong_back_tu P hsp)
  · exact .inr (.inl (harl.endShape hv))
  · exact .inr (.inr (hfc.endShape hv fun _ _ h => h))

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
        (w : Value), Read a P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → g α₀ →
        ¬ a.FoldedSpineAlong P ∨ a.InArlArbContent P ∨ a.InsideFoldedHidingChainAlong E P α₀) →
      ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w : Value), Read b P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → g α₀ →
        ¬ b.FoldedSpineAlong P ∨ b.InArlArbContent P ∨ b.InsideFoldedHidingChainAlong E P α₀ := by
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
  rcases hs with hW | ⟨i, hfd, -⟩ | hAL | hAW | hRD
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

end BorrowCheck.LLBCA

end
