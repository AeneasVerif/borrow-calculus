module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DyingLoans

/-!
# Step F of plan 7c′: the give-back facts along the End run (round m211B)

The node invariant the current frame's anchor form needs along the runtime phase of the relaxed
End (field `run` of the former step-F residue, `Env.curAnchStepF_run_m211B`): at every node at a
visible path of a named binding of the current frame, the give-back facts `DyingLoanRes_m207B` (from the CallPtr return, N2) and their
twin on the two cyclic nodes (`CycRes_m211B`: a cyclic mutable loan and a cyclic reserved borrow
give back a value whose BC view has its reservation lifetimes at covariant positions live). The
twin of `DirectReorgEnd.nodesOK` (`DyingLoans.lean`) with `CovLive` replaced by
`CovResLive_m207B`: `DirectReorgEnd.runRes_m211B`.

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### `CovResLive_m207B` -/

/-- A mutable loan with `CovResLive_m207B` content. -/
theorem CovResLive_m207B.mutLoan_of {D : BC.DeclCtx} {L : Finset Lifetime}
    {α : Option BC.LftVar} {τ : BC.Ty} (h : CovResLive_m207B D L τ) :
    CovResLive_m207B D L (.mutLoan α τ) := by
  refine h.of_sub fun ν g hg => ?_
  rw [BC.Ty.CovRes_m204I.iff] at hg
  simpa only [BC.Ty.substSymbolicIds, BC.Ty.covResChild_m204I] using hg

/-- The content of a mutable loan. -/
theorem CovResLive_m207B.mutLoan_content {D : BC.DeclCtx} {L : Finset Lifetime}
    {α : Option BC.LftVar} {τ : BC.Ty} (h : CovResLive_m207B D L (.mutLoan α τ)) :
    CovResLive_m207B D L τ :=
  h.of_sub fun _ _ hg => by
    rw [BC.Ty.CovRes_m204I.iff]
    simpa only [BC.Ty.substSymbolicIds, BC.Ty.covResChild_m204I] using hg

/-- The current value of a mutable borrow. -/
theorem CovResLive_m207B.mutBorrow_content {D : BC.DeclCtx} {L : Finset Lifetime}
    {α : Option BC.LftVar} {τ_p τ_c : BC.Ty} (h : CovResLive_m207B D L (.mutBorrow α τ_p τ_c)) :
    CovResLive_m207B D L τ_c :=
  h.of_sub fun _ _ hg => by
    rw [BC.Ty.CovRes_m204I.iff]
    simpa only [BC.Ty.substSymbolicIds, BC.Ty.covResChild_m204I] using hg

/-- A mutable borrow with `CovResLive_m207B` current value. -/
theorem CovResLive_m207B.mutBorrow_of {D : BC.DeclCtx} {L : Finset Lifetime}
    {α : Option BC.LftVar} {τ_p τ_c : BC.Ty} (h : CovResLive_m207B D L τ_c) :
    CovResLive_m207B D L (.mutBorrow α τ_p τ_c) := by
  refine h.of_sub fun ν g hg => ?_
  rw [BC.Ty.CovRes_m204I.iff] at hg
  simpa only [BC.Ty.substSymbolicIds, BC.Ty.covResChild_m204I] using hg

/-- The BC view of a give-back value, possibly wrapped in a fake mutable loan. -/
theorem CovResLive_m207B.ite_fakeMutLoan {D : BC.DeclCtx} {L : Finset Lifetime} {vis : Bool}
    {α : Option Lifetime} {v : Value} (h : CovResLive_m207B D L v.toBC) :
    CovResLive_m207B D L (if vis then Value.fakeMutLoan α v else v).toBC := by
  cases vis with
  | true =>
      simp only [↓reduceIte, Value.toBC]
      exact CovResLive_m207B.mutLoan_of h
  | false => simpa only [Bool.false_eq_true, ↓reduceIte] using h

/-- **No activated reserved loan with a reservation lifetime outside `L` at a visible path** of a
    value whose BC view is `CovResLive_m207B L` (N2's reading, `Read.covRes_toBC_m204I`). -/
theorem CovResLive_m207B.arl_m211B {D : BC.DeclCtx} {L : Finset Lifetime} {v : Value}
    (h : CovResLive_m207B D L v.toBC) {U : PathElems} {a : Option Lifetime} {τ_p τ_c : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} (hv : v.VisibleAlong U)
    (hr : Read v U (.activatedResLoan a τ_p τ_c β τ_f c)) : ∃ a', a = some a' ∧ a' ∈ L := by
  obtain ⟨ν, hν⟩ := h
  exact hν a (Read.covRes_toBC_m204I ν hv hr (Value.covRes_activatedResLoan_m204I ν))

/-! ### The node predicate -/

/-- Proof-only (round m211B): the cyclic clauses of the run's node predicate (twins of
    `DyingNodeOK`'s): a cyclic mutable loan and a cyclic reserved borrow give back a value whose
    BC view is `CovResLive_m207B L`. -/
def CycRes_m211B (D : BC.DeclCtx) (L : Finset Lifetime) : Value → Prop
  | .cyclicMutLoan _ _ _ _ τ_f τs => CovResLive_m207B D L (latestFuture τ_f τs)
  | .cyclicResBorrow _ _ _ _ _ _ τ_p τs => CovResLive_m207B D L (latestFuture τ_p τs)
  | _ => True

/-- Proof-only (round m211B): **the node predicate of the End run** for the current frame's anchor
    form: the give-back facts `DyingLoanRes_m207B` and their cyclic twins `CycRes_m211B`. -/
def RunRes_m211B (D : BC.DeclCtx) (L : Finset Lifetime) (r : Value) : Prop :=
  DyingLoanRes_m207B D L r ∧ CycRes_m211B D L r

/-- The BC view of a node, `CovResLive_m207B`, gives its cyclic facts. -/
theorem CycRes_m211B.of_covRes {D : BC.DeclCtx} {L : Finset Lifetime} {w : Value}
    (h : CovResLive_m207B D L w.toBC) : CycRes_m211B D L w := by
  cases w with
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      cases vis with
      | true =>
          simp only [Value.toBC] at h
          exact h.mutLoan_content
      | false =>
          simp only [Value.toBC] at h
          exact h
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      simp only [Value.toBC] at h
      exact h.mutBorrow_content
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt
  | bot | fnPtr | ifThenElse | variants =>
      simp [CycRes_m211B]

theorem RunRes_m211B.of_covRes {D : BC.DeclCtx} {L : Finset Lifetime} {w : Value}
    (h : CovResLive_m207B D L w.toBC) : RunRes_m211B D L w :=
  ⟨DyingLoanRes_m207B.of_covRes h, CycRes_m211B.of_covRes h⟩

/-- `CovResLive_m207B` descends to the BC view of a visible child. -/
theorem CovResLive_m207B.visibleChildAt_m211B {D : BC.DeclCtx} {L : Finset Lifetime}
    {w c : Value} {e : PathElem} (h : CovResLive_m207B D L w.toBC)
    (hc : w.visibleChildAt e = some c) : CovResLive_m207B D L c.toBC := by
  obtain ⟨ν, hν⟩ := h
  exact ⟨ν, fun g hg => hν g (Value.covRes_visibleChildAt_m204I ν hc hg)⟩

/-- `CovResLive_m207B` of the BC view of a value gives the run's node facts at each of its
    visible nodes. -/
theorem RunRes_m211B.of_covRes_read {D : BC.DeclCtx} {L : Finset Lifetime} {S : PathElems}
    {w r : Value} (h : CovResLive_m207B D L w.toBC) (hv : w.VisibleAlong S) (hr : Read w S r) :
    RunRes_m211B D L r := by
  obtain ⟨ν, hν⟩ := h
  exact RunRes_m211B.of_covRes ⟨ν, fun g hg => hν g (Read.covRes_toBC_m204I ν hv hr hg)⟩

/-- A write strictly below a node keeps its head, hence its node facts. -/
theorem Write.runRes_cons_m211B {D : BC.DeclCtx} {L : Finset Lifetime} {old new r : Value}
    {e : PathElem} {S : PathElems} (hw : Write old (e :: S) new r) (h : RunRes_m211B D L old) :
    RunRes_m211B D L r := by
  cases hw with
  | base hp _ => cases hp
  | virtualMutLoan hv _ hout _ =>
      subst hv hout
      exact h
  | resLoan hv _ hout _ =>
      subst hv hout
      exact h
  | cyclicResLoan hv _ hout _ =>
      subst hv hout
      exact h
  | var _ _ hout _ | derefBox _ _ hout _ | cyclicMutBorrow _ _ hout _ | derefMutBorrow _ _ hout _
  | pinnedMutBorrow _ _ hout _ | fakeMutLoan _ _ hout _ | bot _ _ hout _ | shrLoan _ _ hout _
  | deadMutBorrow _ _ hout _ | deadShrBorrow _ _ hout _
  | activatedResBorrow _ _ hout _ | activatedResLoan _ _ hout _ | fieldTuple _ _ _ hout _
  | fieldAdt _ _ _ hout _ | fieldVariants _ _ _ hout _ | ifThenElse _ _ hout _ =>
      subst hout
      simp [RunRes_m211B, DyingLoanRes_m207B, CycRes_m211B]

/-- The write of a value whose BC view is `CovResLive_m207B` keeps the node invariant. -/
theorem Env.NodesOK.write_covRes_m211B {D : BC.DeclCtx} {L : Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {new : Value} (h : Env.NodesOK (RunRes_m211B D L) Ω) (hw : EnvWrite Ω π new Ω')
    (hcov : π.pos < Ω.curFrame.bindings.length → Ω.VisiblePath π →
      CovResLive_m207B D L new.toBC) :
    Env.NodesOK (RunRes_m211B D L) Ω' :=
  h.write hw (fun hw h => Write.runRes_cons_m211B hw h) fun hpos hvis _ _ hv hr =>
    RunRes_m211B.of_covRes_read (hcov hpos hvis) hv hr

/-- The visible nodes of a mutable borrow: the borrow itself, and the visible nodes of its
    current value. -/
theorem RunRes_m211B.mutBorrow_read {D : BC.DeclCtx} {L : Finset Lifetime} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c r : Value} {S : PathElems}
    (hcov : CovResLive_m207B D L v_c.toBC)
    (hv : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).VisibleAlong S)
    (hr : Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) S r) : RunRes_m211B D L r := by
  cases S with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      simp [RunRes_m211B, DyingLoanRes_m207B, CycRes_m211B]
  | cons e S =>
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      obtain rfl : c' = c := Option.some.inj (hc'.symm.trans (Value.childAt_of_visibleChildAt hc))
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          exact RunRes_m211B.of_covRes_read hcov hcv hr'
      | field | loan | cycle | var | bot | ifThenElse => simp [Value.visibleChildAt] at hc

/-- **One ending step keeps the run's node invariant** (`L` the live lifetimes of the step
    context; twin of `DirectReorgEnd.nodesOK`). -/
theorem DirectReorgEnd.runRes_m211B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hstep : DirectReorgEnd D Δ Γ Ω Ω')
    (h : Env.NodesOK (RunRes_m211B D Γ.live) Ω) : Env.NodesOK (RunRes_m211B D Γ.live) Ω' := by
  have hc : ∀ {old r n : Value} {e : PathElem} {S : PathElems},
      Write old (e :: S) n r → RunRes_m211B D Γ.live old → RunRes_m211B D Γ.live r :=
    fun hw h => Write.runRes_cons_m211B hw h
  have htriv : ∀ {w : Value}, DyingLoanRes_m207B D Γ.live w → CycRes_m211B D Γ.live w →
      RunRes_m211B D Γ.live w := fun h₁ h₂ => ⟨h₁, h₂⟩
  cases hstep with
  | deadMutBorrow hr hw =>
      exact h.write_leaf hw hr hc
        (fun _ => htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B]))
        (fun e => by simp [Value.visibleChildAt])
  | pinnedMutBorrowReset hr hd hw =>
      exact h.write_leaf hw hr hc
        (fun _ => htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B]))
        (fun e => by simp [Value.visibleChildAt])
  | deadShrBorrow hr hw =>
      exact h.write_leaf hw hr hc
        (fun _ => htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B]))
        (fun e => by simp [Value.visibleChildAt])
  | shrBorrowKeep hr hd hl hw =>
      exact h.write_leaf hw hr hc
        (fun _ => htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B]))
        (fun e => by simp [Value.visibleChildAt])
  | shrBorrowKill hr hd hw =>
      exact h.write_leaf hw hr hc
        (fun _ => htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B]))
        (fun e => by simp [Value.visibleChildAt])
  | shrLoan hr hd hw =>
      exact h.write_node hw hr hc
        (fun _ => htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B])) fun e => by
        cases e with
        | field | deref | loan | cycle | var | bot | ifThenElse => rfl
  | mutBorrowKeep hr hd hl hw =>
      exact h.write_node hw hr hc
        (fun _ => htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B])) fun e => by
        cases e with
        | field | deref | loan | cycle | var | bot | ifThenElse => rfl
  | mutBorrowKill hb hl hdisj hd hcl hw₁ hsrc houter hseq hw₂ =>
      refine (h.write_leaf hw₁ hb hc
        (fun _ => htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B]))
        (fun _ => Value.visibleChildAt_deadMutBorrow)).write_covRes_m211B hw₂
        fun hpos hvis => ?_
      rw [hw₁.curFrame_length] at hpos
      have hn := h _ _ hpos (hw₁.visiblePath_back_leaf
        (fun _ => Value.visibleChildAt_deadMutBorrow) hvis) hl
      refine CovResLive_m207B.ite_fakeMutLoan ?_
      rw [subtypedValSequence.toBC_latest hseq]
      exact hn.1 (LftDead.not_mem_live hd)
  | virtualMutLoan hr hd hcl hsrc houter hseq hw =>
      refine h.write_covRes_m211B hw fun hpos hvis => ?_
      have hn := h _ _ hpos hvis hr
      simp only [Value.toBC]
      refine CovResLive_m207B.mutLoan_of ?_
      rw [subtypedValSequence.toBC_latest hseq]
      exact hn.1 (LftDead.not_mem_live hd)
  | fakeMutLoan hr hd hw =>
      exact h.write_node hw hr hc
        (fun _ => htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B])) fun e => by
        cases e with
        | field | deref | loan | cycle | var | bot | ifThenElse => rfl
  | cyclicMutBorrowKeep hr hw =>
      exact h.write_leaf hw hr hc
        (fun _ => htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B]))
        (fun e => by simp [Value.visibleChildAt])
  | cyclicMutLoan hr hd hw =>
      exact h.write_leaf hw hr hc (fun hn => ⟨by simp [DyingLoanRes_m207B], hn.2⟩)
        (fun e => by simp [Value.visibleChildAt])
  | mutBorrowCyclic hb hl hd hcl hwInner hw =>
      exact h.write_leaf hw hb hc
        (fun _ => htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B]))
        (fun e => by simp [Value.visibleChildAt])
  | pinnedMutBorrowKill hb hl hdisj hd hcl hw₁ hsrc houter hseq hw₂ =>
      refine (h.write_leaf hw₁ hb hc
        (fun _ => htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B]))
        (fun _ => Value.visibleChildAt_deadMutBorrow)).write_covRes_m211B hw₂
        fun hpos hvis => ?_
      rw [hw₁.curFrame_length] at hpos
      have hn := h _ _ hpos (hw₁.visiblePath_back_leaf
        (fun _ => Value.visibleChildAt_deadMutBorrow) hvis) hl
      refine CovResLive_m207B.ite_fakeMutLoan ?_
      rw [subtypedValSequence.toBC_latest hseq]
      exact hn.1 (LftDead.not_mem_live hd)
  | pinnedMutBorrowCyclic hb hl hd hcl hwInner hw =>
      exact h.write_leaf hw hb hc
        (fun _ => htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B]))
        (fun e => by simp [Value.visibleChildAt])
  | cyclicMutBorrow hb hl hdisj hw₁ hsrc houter hseq hw₂ =>
      refine (h.write_leaf hw₁ hb hc
        (fun _ => htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B]))
        (fun _ => Value.visibleChildAt_deadMutBorrow)).write_covRes_m211B hw₂
        fun hpos hvis => ?_
      rw [hw₁.curFrame_length] at hpos
      have hn := h _ _ hpos (hw₁.visiblePath_back_leaf
        (fun _ => Value.visibleChildAt_deadMutBorrow) hvis) hl
      refine CovResLive_m207B.ite_fakeMutLoan ?_
      rw [subtypedValSequence.toBC_latest hseq]
      exact hn.2
  | resBorrowKeep hr hd hl hw =>
      exact h.write_leaf hw hr hc (fun hn => ⟨hn.1, by simp [CycRes_m211B]⟩)
        (fun e => by simp [Value.visibleChildAt])
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hd hdisj hsrc houter hseq he_base he_b hβ hvis he_l he_future he_vis hw_l hw_b =>
      subst he_base he_b hβ hvis he_l he_future he_vis
      have h₁ : Env.NodesOK (RunRes_m211B D Γ.live) Ω₁ := by
        refine h.write hw_l hc fun hpos hvisl S r hv hr => ?_
        have hn := h _ _ hpos hvisl hl
        cases res_l with
        | true =>
            simp only [↓reduceIte] at hv hr
            rw [Value.read_of_leaf (fun _ => by simp [Value.visibleChildAt]) hv hr]
            exact htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B])
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hv hr
            rcases Value.read_ite_fakeMutLoan_leaf (fun _ => by simp [Value.visibleChildAt]) hv hr
              with rfl | rfl
            · exact htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B])
            · exact htriv (fun hβ₀ => hn.1.2 rfl (LftDead.not_mem_live hd) hβ₀)
                (by simp [CycRes_m211B])
      refine h₁.write hw_b hc fun hpos hvisb S r hv hr => ?_
      rw [hw_l.curFrame_length] at hpos
      have hn := (h _ _ hpos (hw_l.visiblePath_back_disjoint hdisj hvisb) hb).1
        (LftDead.not_mem_live hd)
      cases res_b with
      | true =>
          simp only [↓reduceIte] at hv hr
          rw [Value.read_of_leaf (fun _ => by simp [Value.visibleChildAt]) hv hr]
          exact htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B])
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hv hr
          refine RunRes_m211B.mutBorrow_read ?_ hv hr
          rw [subtypedValSequence.toBC_latest hseq]
          exact hn
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l
      hl hb hd he_base he_b hw_c hβ hvis he_l he_future he_vis hw =>
      subst he_base he_b hβ hvis he_l he_future he_vis
      refine h.write hw hc fun hpos hvisl S r hv hr => ?_
      have hn := h _ _ hpos hvisl hl
      cases res_l with
      | true =>
          simp only [↓reduceIte] at hv hr
          rw [Value.read_of_leaf (fun _ => by simp [Value.visibleChildAt]) hv hr]
          exact htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B])
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hv hr
          rcases Value.read_ite_fakeMutLoan_leaf (fun _ => by simp [Value.visibleChildAt]) hv hr
            with rfl | rfl
          · exact htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B])
          · exact htriv (fun hβ₀ => hn.1.2 rfl (LftDead.not_mem_live hd) hβ₀)
              (by simp [CycRes_m211B])
  | cyclicResBorrow hl hb hdisj hsrc houter hseq hw_l hw_b =>
      have h₁ := h.write_leaf hw_l hl hc (fun hn => ⟨hn.1, by simp [CycRes_m211B]⟩)
        (fun _ => by simp [Value.visibleChildAt])
      refine h₁.write hw_b hc fun hpos hvisb S r hv hr => ?_
      rw [hw_l.curFrame_length] at hpos
      have hn := h _ _ hpos (hw_l.visiblePath_back_disjoint hdisj hvisb) hb
      refine RunRes_m211B.mutBorrow_read ?_ hv hr
      rw [subtypedValSequence.toBC_latest hseq]
      exact hn.2
  | cyclicResBorrowMutReturn hl hb hd hw_c hs_c hsrc houter hs_f hβ he_vis hw =>
      subst he_vis
      refine h.write_covRes_m211B hw fun hpos hvis => ?_
      have hn := h _ _ hpos hvis hl
      refine CovResLive_m207B.ite_fakeMutLoan ?_
      rw [subtypedValSequence.toBC_latest hs_f]
      exact hn.1 (LftDead.not_mem_live hd)
  | cyclicResBorrowKeep hr hd hl hw =>
      exact h.write_leaf hw hr hc (fun hn => ⟨by simp [DyingLoanRes_m207B], hn.2⟩)
        (fun e => by simp [Value.visibleChildAt])
  | activatedResBorrow hr hα hβ hw =>
      exact h.write_leaf hw hr hc
        (fun _ => htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B]))
        (fun e => by simp [Value.visibleChildAt])
  | @resLoanKeep π res vis ℓ α₀ β₀ α β τ_p τ_f τs v_c hr hd hl hw =>
      refine h.write_node hw hr hc (fun hn => ⟨⟨fun _ hα => absurd hl hα, hn.1.2⟩, hn.2⟩)
        fun e => ?_
      cases res with
      | true =>
          cases e with
          | field | deref | loan | cycle | var | bot | ifThenElse => rfl
      | false =>
          cases e with
          | field | deref | loan | cycle | var | bot | ifThenElse => rfl
  | activatedResLoan hr hα hβ hw =>
      exact h.write_leaf hw hr hc
        (fun _ => htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B]))
        (fun e => by simp [Value.visibleChildAt])
  | enlargeCyclicSets he =>
      refine EnlargeCyclicSets.preserve (fun hd hP => ?_) he h
      cases hd with
      | mutable hb hl _ _ hw₁ hw₂ =>
          refine (hP.write_leaf hw₁ hb hc
            (fun _ => htriv (by simp [DyingLoanRes_m207B]) (by simp [CycRes_m211B]))
            (fun _ => Value.visibleChildAt_cyclicMutBorrow)).write_leaf' hw₂
            hc (fun hpos hvis => ?_) (fun _ => by simp [Value.visibleChildAt])
          rw [hw₁.curFrame_length] at hpos
          have hn := hP _ _ hpos
            (hw₁.visiblePath_back_leaf (fun _ => Value.visibleChildAt_cyclicMutBorrow) hvis) hl
          exact ⟨by simp [DyingLoanRes_m207B], hn.2⟩
      | reserved hl hb _ _ hw₁ hw₂ =>
          refine (hP.write_leaf hw₁ hl hc (fun hn => ⟨hn.1, by simp [CycRes_m211B]⟩)
            (fun _ => Value.visibleChildAt_cyclicResLoan)).write_leaf'
            hw₂ hc (fun hpos hvis => ?_) (fun _ => by simp [Value.visibleChildAt])
          rw [hw₁.curFrame_length] at hpos
          have hn := hP _ _ hpos
            (hw₁.visiblePath_back_leaf (fun _ => Value.visibleChildAt_cyclicResLoan) hvis) hb
          exact ⟨by simp [DyingLoanRes_m207B], hn.2⟩

end BorrowCheck.LLBCA
