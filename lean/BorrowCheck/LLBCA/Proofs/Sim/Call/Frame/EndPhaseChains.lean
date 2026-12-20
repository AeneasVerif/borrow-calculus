module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackLanding
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.EndAnchors
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd

@[expose] public section

/-! # The anchor chains and the entry landing of the End phase (proof layer)

Round 46 (`reports/bc3-w1-r46.md`): the argued-TRUE premises of `Env.P3D.endPhase_dl` that
`Env.TrackedUncrossable.endPhase_TODO` (iii) left open. Round m219A: that residue is deleted; the
chains are read at depth 0 only (the whole environment), where a give-back keeps them with no
premise (`DirectReorgEnd.GiveBack.chainSub_zero_m219A`); at depth `≥ 1` the give-back inclusion
is FALSE (crate KGL, `reports/bc3-wI-m214.md` cp. 6).

* (iii-a) the landing half at the End's entry, from `loans_landed` at every depth since round 49
  (`Env.OuterLoansLandedD.of_loansLanded_tuD`, Fix B);
* (iii-c) the anchor chains at every depth across every step of the runtime cleanup but the
  give-backs (`DirectReorgEnd.chainSub_tuD`): each writes one node keeping its hidden list and its
  anchor pairs, or enlarges cyclic sets;
* (iii-d) the anchor chains at every depth across the metadata End
  (`Env.EndLifetimes.chainSub_tuD`): `Value.EndLifetimes` keeps the hidden lists and relabels a
  fold anchor `ζ` to `end(ζ)`, the identity on the hidden `ζ` of a chain step. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-! ### Chains -/

/-- Kept chain steps keep the chains. -/
theorem Env.ChainSubTuD.of_step_tuD {E E' : Env}
    (hs : ∀ ζ η, Env.ChainStep E ζ η → Env.ChainStep E' ζ η) : Env.ChainSubTuD E E' := by
  intro a y hy
  have ht := Env.mem_chain.mp hy
  refine Env.mem_chain.mpr ?_
  clear hy
  induction ht with
  | single h => exact .single (hs _ _ h)
  | tail _ h ih => exact ih.tail (hs _ _ h)

/-- `Env.ChainSubTuD.iterate_of_envWrite` with the anchor pairs of the written node kept up to a
    permutation. -/
theorem Env.ChainSubTuD.iterate_of_envWrite_perm {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hh : new.hidden = old.hidden)
    (ha : new.anchorList.Perm old.anchorList) (k : Nat) :
    Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω') := by
  rcases Call.EnvWrite.iterate_outFrames_offset hr hw k with he | ⟨π', -, -, hr', hw'⟩
  · rw [he]
    exact fun _ _ h => h
  · refine Env.ChainSubTuD.of_perm (fun a => ?_) fun p => ?_
    · rw [EnvWrite.hidden_eq hw' hr' hh]
    · have hp := (hw'.anchors_perm hr').trans (ha.append_left _)
      exact ((List.perm_append_right_iff _).mp hp).mem_iff.symm

/-- **The anchor chains at depth `k` across one End-phase step**, given them at that depth across
    it when it is a give-back (`hgb`; round m219A: at the step's own depth `k`, see
    `DirectReorgEnd.GiveBack.chainSub_tuD`): every other step writes one node keeping its hidden
    list and its anchor pairs (`DirectReorgEnd.hiddenEndStep`'s single writes), or enlarges cyclic
    sets. -/
theorem DirectReorgEnd.chainSub_tuD {Δ : TyVarCtx} {Ξ : LftCtx} {Ω Ω' : Env}
    (hs : DirectReorgEnd D Δ Ξ Ω Ω') (k : Nat)
    (hgb : DirectReorgEnd.GiveBack D Δ Ξ Ω Ω' →
      Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω')) :
    Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω') := by
  cases hs with
  | deadMutBorrow hr hw =>
      exact .iterate_of_envWrite_perm hr hw
        (by cases ‹Option Value› with | none => rfl | some => rfl)
        (List.Perm.of_eq (by cases ‹Option Value› with | none => rfl | some => rfl)) k
  | pinnedMutBorrowReset hr _ hw => exact .iterate_of_envWrite_perm hr hw rfl (.refl _) k
  | deadShrBorrow hr hw =>
      exact .iterate_of_envWrite_perm hr hw
        (by cases ‹Option Value› with | none => rfl | some => rfl)
        (List.Perm.of_eq (by cases ‹Option Value› with | none => rfl | some => rfl)) k
  | shrBorrowKeep hr _ _ hw => exact .iterate_of_envWrite_perm hr hw rfl (.refl _) k
  | shrBorrowKill hr _ hw => exact .iterate_of_envWrite_perm hr hw rfl (.refl _) k
  | shrLoan hr _ hw => exact .iterate_of_envWrite_perm hr hw rfl (.refl _) k
  | mutBorrowKeep hr _ _ hw => exact .iterate_of_envWrite_perm hr hw rfl (.refl _) k
  | mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
  | virtualMutLoan h1 h2 h3 h4 h5 h6 h7 =>
      exact hgb (.virtualMutLoan h1 h2 h3 h4 h5 h6 h7)
  | fakeMutLoan hr _ hw => exact .iterate_of_envWrite_perm hr hw rfl (.refl _) k
  | cyclicMutBorrowKeep hr hw => exact .iterate_of_envWrite_perm hr hw rfl (.refl _) k
  | cyclicMutLoan hr _ hw => exact .iterate_of_envWrite_perm hr hw rfl (.refl _) k
  | mutBorrowCyclic hb hl _ _ hwi hw =>
      have hri := hb.child_read rfl hl
      exact .iterate_of_envWrite_perm hb hw
        (hwi.hidden_eq fun r hr => by rw [Read.det hr hri]; rfl)
        (hwi.anchorList_perm fun r hr => by rw [Read.det hr hri]; exact .refl _) k
  | pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
  | pinnedMutBorrowCyclic hb hl _ _ hwi hw =>
      have hri := hb.child_read rfl hl
      exact .iterate_of_envWrite_perm hb hw
        (hwi.hidden_eq fun r hr => by rw [Read.det hr hri]; rfl)
        (hwi.anchorList_perm fun r hr => by rw [Read.det hr hri]; exact .refl _) k
  | cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8)
  | resBorrowKeep hr _ _ hw => exact .iterate_of_envWrite_perm hr hw rfl (.refl _) k
  | resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact hgb (.resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16)
  | resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      exact hgb (.resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
  | cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8)
  | cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact hgb (.cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
  | cyclicResBorrowKeep hr _ _ hw => exact .iterate_of_envWrite_perm hr hw rfl (.refl _) k
  | activatedResBorrow hr hα hβ hw =>
      subst hα hβ
      exact .iterate_of_envWrite_perm hr hw rfl (.refl _) k
  | resLoanKeep hr _ _ hw => exact .iterate_of_envWrite_perm hr hw rfl (.refl _) k
  | activatedResLoan hr hα hβ hw =>
      subst hα hβ
      exact .iterate_of_envWrite_perm hr hw rfl (.refl _) k
  | enlargeCyclicSets hE =>
      clear hgb
      induction hE with
      | refl => exact fun _ _ h => h
      | tail _ hs ih =>
          cases hs with
          | mutable hb hl _ _ hw₁ hw₂ =>
              have hl₁ := EnvWrite.enlargeMut_loan_read hb hl hw₁
              exact fun a _ h => Env.ChainSubTuD.iterate_of_envWrite hl₁ hw₂ rfl rfl k a
                (Env.ChainSubTuD.iterate_of_envWrite hb hw₁ rfl rfl k a (ih a h))
          | reserved hl hb _ _ hw₁ hw₂ =>
              have hb₁ := EnvWrite.enlargeRes_borrow_read hl hb hw₁
              exact fun a _ h => Env.ChainSubTuD.iterate_of_envWrite hb₁ hw₂ rfl rfl k a
                (Env.ChainSubTuD.iterate_of_envWrite hl hw₁ rfl rfl k a (ih a h))

/-- The hidden lifetimes of the frames below depth `k` are hidden in the whole environment. -/
theorem Env.mem_hidden_iterate_outFrames_tuD {Ω : Env} {k : Nat} {x : Lifetime}
    (h : x ∈ (Env.outFrames^[k] Ω).hidden) : x ∈ Ω.hidden := by
  simp only [Env.hidden, List.mem_flatMap] at h ⊢
  obtain ⟨⟨b, v⟩, hm, hx⟩ := h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
  rw [Env.iterate_outFrames_getElem?] at hj
  exact ⟨(b, v), List.mem_of_getElem? hj, hx⟩

/-- **The metadata End keeps the anchor chains at every depth**: the lift of `Value.EndLifetimes`
    restricts to the frames below depth `k`, keeps the hidden lists, and relabels a fold anchor
    `ζ` to `end(ζ)`, the identity on the hidden `ζ` of a chain step (live in `Γ^Ω`). -/
theorem Env.EndLifetimes.chainSub_tuD {Γ : LftCtx} {Ω Ω' : Env}
    (hE : Env.EndLifetimes D Γ Ω Ω') (k : Nat) :
    Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω') := by
  have hlive : ∀ x ∈ (Env.outFrames^[k] Ω).hidden, x ∈ (Env.hctx Γ Ω).live := fun x hx =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr (Env.mem_hidden_iterate_outFrames_tuD hx))
  have hrel : ∀ k, (Env.outFrames^[k] Ω).frames = (Env.outFrames^[k] Ω').frames ∧
      List.Forall₂ (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D (Env.hctx Γ Ω) p.2 p'.2)
        (Env.outFrames^[k] Ω).bindings (Env.outFrames^[k] Ω').bindings := by
    intro k
    induction k with
    | zero => exact ⟨hE.1, hE.2.1⟩
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ⟨Call.Env.outFrames_frames_of_frames ih.1,
          Env.forall₂_outFrames_bindings _ _ ih.1 ih.2⟩
  generalize Env.hctx Γ Ω = G at hlive hrel
  obtain ⟨-, hb⟩ := hrel k
  generalize Env.outFrames^[k] Ω = E at hlive hb
  generalize Env.outFrames^[k] Ω' = E' at hb
  have hf : E'.folds = E.folds.map fun f => (f.1, G.endLft f.2) := by
    unfold Env.folds
    generalize E.bindings = bs at hb ⊢
    generalize E'.bindings = bs' at hb ⊢
    induction hb with
    | nil => rfl
    | @cons p p' ps ps' hp _ ih =>
        simp only [List.flatMap_cons, List.map_append]
        rw [hp.2.folds_eq, ih]
  have hh : ∀ x, x ∈ E.hidden ↔ x ∈ E'.hidden := fun x => by
    rw [Env.hidden_eq_folds, Env.hidden_eq_folds, hf, List.flatMap_map]
  refine Env.ChainSubTuD.of_step_tuD fun ζ η ⟨ha, hζ⟩ => ⟨?_, (hh ζ).mp hζ⟩
  simp only [Env.anchors, hf, List.flatMap_map, List.mem_flatMap, mem_foldAnchors] at ha ⊢
  obtain ⟨⟨ηs, ζ'⟩, hm, hζ', hη⟩ := ha
  simp only at hζ'
  subst hζ'
  refine ⟨_, hm, ?_, hη⟩
  simp only [BC.LftCtx.endLft]
  rw [if_neg]
  intro hd
  cases hd with
  | emptyDead hα_eq => cases hα_eq
  | dead hα_eq hn => cases hα_eq; exact hn (hlive ζ hζ)

/-! ### Chains across the give-backs -/

/-- A write strictly above the frames below depth `k` keeps them. -/
theorem Env.iterate_outFrames_envWrite_of_lt_tuD {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω') :
    ∀ k, π.pos < Call.Env.outOffset k Ω → Env.outFrames^[k] Ω' = Env.outFrames^[k] Ω := by
  intro k
  induction k generalizing Ω Ω' π with
  | zero => intro h; simp [Call.Env.outOffset] at h
  | succ k ih =>
      intro h
      simp only [Function.iterate_succ_apply]
      by_cases hc : π.pos < Ω.curFrame.bindings.length
      · cases hw with
        | base _ _ hΩ =>
            subst hΩ
            rw [Env.outFrames_update_of_lt Ω _ _ hc]
      · have hle : Ω.curFrame.bindings.length ≤ π.pos := by omega
        refine ih (hw.outFrames_of_ge hle) ?_
        simp only [Call.Env.outOffset] at h
        simp only
        omega

/-- A write in the frames below depth `k` is a write there. -/
theorem Env.iterate_outFrames_envWrite_of_ge_tuD {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') :
    ∀ k, Call.Env.outOffset k Ω ≤ π.pos → ∃ π', π'.pos + Call.Env.outOffset k Ω = π.pos ∧
      EnvRead (Env.outFrames^[k] Ω) π' old ∧
      EnvWrite (Env.outFrames^[k] Ω) π' new (Env.outFrames^[k] Ω') := by
  intro k
  induction k generalizing Ω Ω' π with
  | zero => intro _; exact ⟨π, by simp [Call.Env.outOffset], hr, hw⟩
  | succ k ih =>
      intro h
      simp only [Function.iterate_succ_apply]
      have h' : Ω.curFrame.bindings.length + Call.Env.outOffset k Ω.outFrames ≤ π.pos := h
      have hle : Ω.curFrame.bindings.length ≤ π.pos := by omega
      obtain ⟨π', hp, h₁, h₂⟩ := ih (hr.outFrames_of_ge hle) (hw.outFrames_of_ge hle)
        (by simp only; omega)
      refine ⟨π', ?_, h₁, h₂⟩
      simp only [Call.Env.outOffset] at hp ⊢
      omega

/-- **The anchor chains at depth `k` across two writes moving content from `π₀` to `π₁`**, the
    second slot empty of folds (`h₁h`, `h₁a`), when the content does not leave the frames below
    depth `k` (`hord`): both writes there (permutation), only the second (the frames gain), or
    neither. -/
theorem Env.ChainSubTuD.iterate_of_envWrite₂_tuD {Ω Ω₁ Ω₂ : Env} {π₀ π₁ : Path}
    {old₀ new₀ old₁ new₁ : Value}
    (hr₀ : EnvRead Ω π₀ old₀) (hw₀ : EnvWrite Ω π₀ new₀ Ω₁)
    (hr₁ : EnvRead Ω₁ π₁ old₁) (hw₁ : EnvWrite Ω₁ π₁ new₁ Ω₂)
    (hh : (new₀.hidden ++ new₁.hidden).Perm (old₀.hidden ++ old₁.hidden))
    (ha : (new₀.anchorList ++ new₁.anchorList).Perm (old₀.anchorList ++ old₁.anchorList))
    (h₁h : old₁.hidden = []) (h₁a : old₁.anchorList = []) (k : Nat)
    (hord : Call.Env.outOffset k Ω ≤ π₀.pos → Call.Env.outOffset k Ω ≤ π₁.pos) :
    Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω₂) := by
  have hoff := Call.EnvWrite.outOffset_eq hw₀ k
  by_cases h₀ : Call.Env.outOffset k Ω ≤ π₀.pos
  · obtain ⟨π₀', -, hr₀', hw₀'⟩ := Env.iterate_outFrames_envWrite_of_ge_tuD hr₀ hw₀ k h₀
    obtain ⟨π₁', -, hr₁', hw₁'⟩ :=
      Env.iterate_outFrames_envWrite_of_ge_tuD hr₁ hw₁ k (hoff ▸ hord h₀)
    have eh : (Env.outFrames^[k] Ω₂).hidden.Perm (Env.outFrames^[k] Ω).hidden := by
      have e₀ := hw₀'.hidden_perm hr₀'
      have e₁ := hw₁'.hidden_perm hr₁'
      rw [List.perm_iff_count] at e₀ e₁ hh ⊢
      intro a
      have h₀ := e₀ a
      have h₁ := e₁ a
      have h₂ := hh a
      simp only [List.count_append] at h₀ h₁ h₂
      omega
    have ea : (Env.outFrames^[k] Ω₂).anchors.Perm (Env.outFrames^[k] Ω).anchors := by
      have e₀ := hw₀'.anchors_perm hr₀'
      have e₁ := hw₁'.anchors_perm hr₁'
      rw [List.perm_iff_count] at e₀ e₁ ha ⊢
      intro a
      have h₀ := e₀ a
      have h₁ := e₁ a
      have h₂ := ha a
      simp only [List.count_append] at h₀ h₁ h₂
      omega
    exact Env.ChainSubTuD.of_perm (fun x => eh.mem_iff.symm) fun p => ea.mem_iff.symm
  · have he₀ := Env.iterate_outFrames_envWrite_of_lt_tuD hw₀ k (by omega)
    by_cases h₁ : Call.Env.outOffset k Ω₁ ≤ π₁.pos
    · obtain ⟨π₁', -, hr₁', hw₁'⟩ := Env.iterate_outFrames_envWrite_of_ge_tuD hr₁ hw₁ k h₁
      rw [he₀] at hr₁' hw₁'
      have e₁ := hw₁'.hidden_perm hr₁'
      have f₁ := hw₁'.anchors_perm hr₁'
      rw [h₁h, List.append_nil] at e₁
      rw [h₁a, List.append_nil] at f₁
      refine Env.ChainSubTuD.of_step_tuD fun ζ η ⟨hp, hζ⟩ => ⟨?_, ?_⟩
      · exact f₁.mem_iff.mpr (List.mem_append_left _ hp)
      · exact e₁.mem_iff.mpr (List.mem_append_left _ hζ)
    · rw [Env.iterate_outFrames_envWrite_of_lt_tuD hw₁ k (by omega), he₀]
      exact fun _ _ h => h

/-- Proof-only (round 50): **a give-back's content leaves the frames below depth `k`**: the
    give-back's first write (the moved content's source) is at a position of those frames, its
    second (the receiving slot) at a newer one (`reports/bc3-inv-gbcyc.md` §5.1). -/
def DirectReorgEnd.GiveBackCrossAt (a b : Env) (k : Nat) : Prop :=
  ∃ (π₀ π₁ : Path) (new₀ new₁ : Value) (Ω₁ : Env), EnvWrite a π₀ new₀ Ω₁ ∧
    EnvWrite Ω₁ π₁ new₁ b ∧ Call.Env.outOffset k a ≤ π₀.pos ∧ π₁.pos < Call.Env.outOffset k a

/-- **The anchor chains at depth `k` across a give-back**, given them there when its content
    leaves the frames below depth `k` (`hcross`; round m219A: at its own `k` only, as the proof
    always read it — the former `∀ k` premise was FALSE at `k ≥ 1`, crate KGL): the in-place give-backs (ReorgEnd-VirtualMutableLoan,
    ReorgEnd-ReservedBorrow-Cyclic, ReorgEnd-CyclicReservedBorrow-MutableReturn) rewrite one node
    keeping its hidden list and anchor pairs (`DirectReorgEnd.hiddenEndStep`'s facts); the
    two-write give-backs move content whose folds are a permutation, from a slot to a slot with no
    fold (`Env.ChainSubTuD.iterate_of_envWrite₂_tuD`). -/
theorem DirectReorgEnd.GiveBack.chainSub_tuD {Δ : TyVarCtx} {G : LftCtx} {a b : Env}
    (hg : DirectReorgEnd.GiveBack D Δ G a b) (k : Nat)
    (hcross : DirectReorgEnd.GiveBackCrossAt a b k →
      Env.ChainSubTuD (Env.outFrames^[k] a) (Env.outFrames^[k] b)) :
    Env.ChainSubTuD (Env.outFrames^[k] a) (Env.outFrames^[k] b) := by
  have hdouble : ∀ {π₀ π₁ : Path} {old₀ new₀ old₁ new₁ : Value} {Ω₁ : Env},
      EnvRead a π₀ old₀ → EnvWrite a π₀ new₀ Ω₁ → EnvRead Ω₁ π₁ old₁ →
      EnvWrite Ω₁ π₁ new₁ b →
      (new₀.hidden ++ new₁.hidden).Perm (old₀.hidden ++ old₁.hidden) →
      (new₀.anchorList ++ new₁.anchorList).Perm (old₀.anchorList ++ old₁.anchorList) →
      old₁.hidden = [] → old₁.anchorList = [] →
      Env.ChainSubTuD (Env.outFrames^[k] a) (Env.outFrames^[k] b) := by
    intro π₀ π₁ old₀ new₀ old₁ new₁ Ω₁ hr₀ hw₀ hr₁ hw₁ hh ha h₁h h₁a
    by_cases hsep : Call.Env.outOffset k a ≤ π₀.pos ∧ π₁.pos < Call.Env.outOffset k a
    · exact hcross ⟨π₀, π₁, new₀, new₁, Ω₁, hw₀, hw₁, hsep.1, hsep.2⟩
    · exact Env.ChainSubTuD.iterate_of_envWrite₂_tuD hr₀ hw₀ hr₁ hw₁ hh ha h₁h h₁a k
        fun h => by
          by_contra h'
          exact hsep ⟨h, by omega⟩
  cases hg with
  | @mutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f v_src Ω₁ Α_l
      P_src hb hl hdisj _ _ hw₀ _ _ hseq hw₁ =>
      have hA := hseq.anchorList_eq
      simp only [Value.anchorList] at hA
      refine hdouble hb hw₀ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ ?_ ?_
        (by simp [Value.hidden]) (by simp [Value.anchorList, Value.folds])
      · cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq]
      · cases vis_l with | false | true => simp [Value.anchorList, Value.folds, hA]
  | @pinnedMutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l β_c α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f v_src
      Ω₁ Α_l P_src hb hl hdisj _ _ hw₀ _ _ hseq hw₁ =>
      have hA := hseq.anchorList_eq
      simp only [Value.anchorList] at hA
      refine hdouble hb hw₀ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ ?_ ?_
        (by simp [Value.hidden]) (by simp [Value.anchorList, Value.folds])
      · cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq]
      · cases vis_l with | false | true => simp [Value.anchorList, Value.folds, hA]
  | @cyclicMutBorrow π_b π_l π_src vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f v_src Ω₁
      Α_l P_src hb hl hdisj hw₀ _ _ hseq hw₁ =>
      have hA := hseq.anchorList_eq
      simp only [Value.anchorList] at hA
      refine hdouble hb hw₀ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ ?_ ?_
        (by simp [Value.hidden]) (by simp [Value.anchorList, Value.folds])
      · cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq]
      · cases vis_l with | false | true => simp [Value.anchorList, Value.folds, hA]
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb _ hdisj _ _ hseq hvb hv'b hβ' hvis' hvl hv'l hv''l hw₀ hw₁ =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hA := hseq.anchorList_eq
      simp only [Value.anchorList] at hA
      refine hdouble hl hw₀ ((hw₀.read_disjoint hdisj).mpr hb) hw₁ ?_ ?_
        (by simp [Value.hidden]) (by simp [Value.anchorList, Value.folds])
      · cases res_l with
        | false | true =>
          cases res_b with
          | false | true =>
            cases vis with
            | false | true =>
              cases β_l with | none | some => simp [Value.hidden, hseq.hidden_eq]
      · cases res_l with
        | false | true =>
          cases res_b with
          | false | true =>
            cases vis with
            | false | true =>
              cases β_l with | none | some => simp [Value.anchorList, Value.folds, hA]
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj _ _ hseq hw₀ hw₁ =>
      have hA := hseq.anchorList_eq
      simp only [Value.anchorList] at hA
      exact hdouble hl hw₀ ((hw₀.read_disjoint hdisj).mpr hb) hw₁
        (by simp [Value.hidden, hseq.hidden_eq]) (by simp [Value.anchorList, Value.folds, hA])
        (by simp [Value.hidden]) (by simp [Value.anchorList, Value.folds])
  | @virtualMutLoan π_l π_src α₀ α α' v v_f v_src τ_f τs Α_l P_src hr _ _ _ _ hseq hw =>
      have hA := hseq.anchorList_eq
      simp only [Value.anchorList] at hA
      exact .iterate_of_envWrite_perm hr hw (by simp [Value.hidden, hseq.hidden_eq])
        (by simp [Value.anchorList, Value.folds, hA]) k
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l hl hrb _ hvb hv'b hwi
      hβ' hvis' hvl hv'l hv''l hw =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hh : v'_c.hidden = v_c.hidden :=
        hwi.hidden_eq fun r hr => by rw [Read.det hr hrb]; cases res_b with | false | true => rfl
      have ha : v'_c.anchorList.Perm v_c.anchorList :=
        hwi.anchorList_perm fun r hr => by
          rw [Read.det hr hrb]
          cases res_b with | false | true => exact .refl _
      simp only [Value.anchorList] at ha
      refine .iterate_of_envWrite_perm hl hw ?_ ?_ k
      · cases res_l with
        | false | true =>
            cases vis with | false | true => cases β_l with | none | some => simp [Value.hidden, hh]
      · cases res_l with
        | false | true =>
            cases vis with
            | false | true =>
                cases β_l with | none | some => simpa [Value.anchorList, Value.folds] using ha
  | @cyclicResBorrowMutReturn π_l π_src Pi_b vis ℓ Α_c β₀ β_l β_b β'_l τ_f τ_b_0 τ_b τ_p τs τs'
      v_c v'_c v_p v_f v'_f v_src P_src Α_l hl hrb _ hwi hseq₁ _ _ hseq₂ hβ' hv'f hw =>
      subst hβ' hv'f
      have hh : v'_c.hidden = v_c.hidden :=
        hwi.hidden_eq fun r hr => by rw [Read.det hr hrb]; rfl
      have ha : v'_c.anchorList.Perm v_c.anchorList :=
        hwi.anchorList_perm fun r hr => by rw [Read.det hr hrb]; exact .refl _
      have hA₁ := hseq₁.anchorList_eq
      have hA₂ := hseq₂.anchorList_eq
      simp only [Value.anchorList] at ha hA₁ hA₂
      refine .iterate_of_envWrite_perm hl hw ?_ ?_ k
      · cases vis with | false | true => simp [Value.hidden, hseq₂.hidden_eq, hseq₁.hidden_eq, hh]
      · cases vis with | false | true => simpa [Value.anchorList, Value.folds, hA₁, hA₂] using ha

/-- Round m219A (the key fact of `reports/bc3-wI-m214.md` cp. 6, `not_zero_m214I`): **no
    give-back crosses depth 0**: the frames below depth 0 are the whole environment, so the
    receiving slot cannot be newer than them. -/
theorem DirectReorgEnd.GiveBackCrossAt.not_zero_m219A {a b : Env}
    (h : DirectReorgEnd.GiveBackCrossAt a b 0) : False := by
  obtain ⟨π₀, π₁, new₀, new₁, Ω₁, -, -, -, hlt⟩ := h
  simp [Call.Env.outOffset] at hlt

/-- Round m219A: **the anchor chains of the whole environment across a give-back** (depth 0 of
    `DirectReorgEnd.GiveBack.chainSub_tuD`, no premise: no give-back crosses depth 0). This is the
    only depth the landing kit reads (`hC`, Fix B of round 49: `Value.LandedAt` reads the chains of
    the whole environment). At a depth `k ≥ 1` the inclusion is FALSE at a crossing give-back
    (crate KGL, `reports/bc3-wI-m214.md` cp. 6: a loan moved into a callee inside a box; the
    callee's End gives the caller-era content back across depth 1, and the anchor chain of the
    caller's frame loses a pair), which is why the former residue
    `Env.TrackedUncrossable.endPhase_TODO` (all depths) is deleted. -/
theorem DirectReorgEnd.GiveBack.chainSub_zero_m219A {Δ : TyVarCtx} {G : LftCtx} {a b : Env}
    (hg : DirectReorgEnd.GiveBack D Δ G a b) : Env.ChainSubTuD a b :=
  hg.chainSub_tuD 0 fun h => h.not_zero_m219A.elim

/-- Round m219A: **the anchor chains of the whole environment across one End-phase step**, no
    premise (the give-backs by `DirectReorgEnd.GiveBack.chainSub_zero_m219A`). -/
theorem DirectReorgEnd.chainSub_zero_m219A {Δ : TyVarCtx} {Ξ : LftCtx} {Ω Ω' : Env}
    (hs : DirectReorgEnd D Δ Ξ Ω Ω') : Env.ChainSubTuD Ω Ω' :=
  hs.chainSub_tuD 0 fun hg => hg.chainSub_zero_m219A

/-! ### The landing half at the End's entry -/

/-- **`loans_landed` lands the hard loans of the frames below the current one at depth 0**, at
    unfrozen lifetimes (its outer disjunct). -/
theorem Env.LoansLanded.outer_depth0_tuD {Γ : LftCtx} {Ω : Env} (h : Env.LoansLanded D Γ Ω)
    (π : Path) (x : String) (root : Value) (α₀ : Lifetime) (hout : Ω.OutsideCurFrame π)
    (hb : Ω.bindings[π.pos]? = some (.named x, root)) (hl : root.LandSubjectAt π.projs α₀)
    (hn : α₀ ∉ Γ.frozen) : root.LandedAt D Ω π.projs α₀ :=
  h π.pos x root π.projs α₀ hb hl (.inr ⟨hout, hn⟩)

/-- **The landing half at the End's entry** from `loans_landed` alone (round 49, Fix B of
    `reports/bc3-inv-entrycut.md`: `Env.OuterLoansLandedD.of_loansLanded_kst`; the outer frames'
    landing, the E1 carry, is no longer needed). -/
theorem Env.OuterLoansLandedD.of_loansLanded_tuD {Γ : LftCtx} {Ω : Env}
    (hLL : Env.LoansLanded D Γ Ω) : Env.OuterLoansLandedD D (fun _ => Γ.frozen) Ω :=
  Env.OuterLoansLandedD.of_loansLanded_kst hLL fun _ => subset_rfl

end BorrowCheck.LLBCA

end
