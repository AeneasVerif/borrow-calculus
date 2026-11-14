module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.SourceAt

@[expose] public section

/-! # The landing obligation of a give-back from its source (E2, proof layer)

Round 29 (`reports/bc3-inv-call.md` §4, `reports/bc3-atk-call.md` claims 12–14): a give-back
lands a content whose BC view is the dying loan's (or, at the reserved-borrow returns, the
reserved borrow's) `latest`, and the step's source gives that view an endable source. The
endable evidence it makes then descends, in the state the step reaches, to every subject of
the content (`Value.EndableEvidence.readOf`): through the LLBCα typing of each node, so also
below the contents `Value.toBC` drops (folds, PMB/CMB, VML, `RL(false)`, ARB, ARL, CRL). At a
dead-viewed subject its kill-step is the form (`BCValueEndableSource.killStep_or_live`).

* `Call.Env.GiveBackLast_oft`: the last write of a give-back step, tied to its rule;
* `Call.Env.GiveBackOpen_oft`: the give-backs whose source fact E2 at the step's source does not
  give (round 30; the others: `Call.Env.LandingSource_oft.of_phase`, `LandingSourcePhase.lean`);
* `Call.Env.LandingSource_oft`: the source fact of a landed value;
* `Call.Env.LandingSource_oft.hasType`: the form of every dead-viewed subject from it. -/

namespace BorrowCheck.LLBCA.Call

open BorrowCheck.BC (LftCtx LftLive LftDead)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only: **the last write of a give-back step** of `Reorg-EndLifetimes`: the premises of
    one of the give-back rules of `DirectReorgEnd` (copied), concluding the state `Ω₁` before the
    landing write, its place and the landed value. It ties the landing hypothesis `hland` of
    `Env.OuterTouchStep.endStep` to the give-back cases (review r14–15, item 1; moved here from
    `OuterFormsTouch.lean` in round 30). -/
inductive Env.GiveBackLast_oft (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω Ω' : Env) :
    Env → Path → Value → Prop where
  | mutBorrowKill : ∀ {π_b π_l π_src : Path} {vis_l : Bool} {ℓ : LoanId}
      {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
      {τ_p_0 τ_p τ_f : BC.Value} {τs : List BC.Value}
      {v_c v_f v_src : Value} {Ω₁ : Env}
      {Α_l : BC.LftSet} {P_src : Projs},
      EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
      EnvRead Ω π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
      Path.Disjoint π_b π_l →
      LftDead Γ (some α₀) →
      ((LftLive Γ α_l ∧ α'_l = some α_l) ∨
        (LftDead Γ (some α_l) ∧ α'_l = none)) →
      EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC) Ω₁ →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ Γ Α_l Ω.loanSet v_c (τ_f :: τs) v_f →
      EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) Ω' →
      Env.GiveBackLast_oft D Δ Γ Ω Ω' Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f)
  | virtualMutLoan : ∀ {π_l π_src : Path} {α₀ α : Lifetime}
      {α' : Option Lifetime} {v v_f v_src : Value}
      {τ_f : BC.Value} {τs : List BC.Value}
      {Α_l : BC.LftSet} {P_src : Projs},
      EnvRead Ω π_l (.virtualMutLoan α₀ α v τ_f τs) →
      LftDead Γ (some α₀) →
      ((LftLive Γ α ∧ α' = some α) ∨
        (LftDead Γ (some α) ∧ α' = none)) →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ Γ Α_l Ω.loanSet v (τ_f :: τs) v_f →
      EnvWrite Ω π_l (.fakeMutLoan α' v_f) Ω' →
      Env.GiveBackLast_oft D Δ Γ Ω Ω' Ω π_l (.fakeMutLoan α' v_f)
  | pinnedMutBorrowKill : ∀ {π_b π_l π_src : Path} {vis_l : Bool} {ℓ : LoanId}
      {α₀ α_l : Lifetime} {β : Option Lifetime} {α'_l : Option Lifetime}
      {τ_p_0 τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
      {v_c v_f v_src : Value} {Ω₁ : Env}
      {Α_l : BC.LftSet} {P_src : Projs},
      EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
      EnvRead Ω π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
      Path.Disjoint π_b π_l →
      LftDead Γ (some α₀) →
      ((LftLive Γ α_l ∧ α'_l = some α_l) ∨
        (LftDead Γ (some α_l) ∧ α'_l = none)) →
      EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) τ_c) Ω₁ →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ Γ Α_l Ω.loanSet v_c (τ_f :: τs) v_f →
      EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) Ω' →
      Env.GiveBackLast_oft D Δ Γ Ω Ω' Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f)
  | cyclicMutBorrow : ∀ {π_b π_l π_src : Path} {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α_l β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
      {v_c v_f v_src : Value} {Ω₁ : Env}
      {Α_l : BC.LftSet} {P_src : Projs},
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      EnvRead Ω π_l (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs) →
      Path.Disjoint π_b π_l →
      EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁ →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ Γ Α_l Ω.loanSet v_c (τ_f :: τs) v_f →
      EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) Ω' →
      Env.GiveBackLast_oft D Δ Γ Ω Ω' Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f)
  | resBorrowActivate : ∀ {π_l π_b π_src : Path} {res_l res_b vis vis' : Bool} {ℓ : LoanId}
      {α₀ α_b β₀ β'_l : Lifetime} {α_l β_b β_l : Option Lifetime}
      {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Value} {τ_s_l τ_s_b : List BC.Value}
      {v_c v_p v_b v'_b v_l v'_l v''_l v_src : Value} {Ω₁ : Env}
      {P_src : Projs} {Α_b : BC.LftSet},
      EnvRead Ω π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
      EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
      LftDead Γ (some α₀) → Path.Disjoint π_l π_b →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_b π_b →
      subtypedValSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α_b) Ω.loanSet
        v_c (τ_p_b :: τ_s_b) v_p →
      v_b = .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p →
      v'_b = (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b v_b
        else v_b) →
      β'_l = β_l.getD β₀ →
      vis' = (vis && β_l.isSome) →
      v_l = .mutLoan vis' ℓ β₀ β'_l τ_f_l τ_s_l →
      v'_l = (if vis && β_l.isNone then .fakeMutLoan none v_l else v_l) →
      v''_l = (if res_l then
        .activatedResLoan α_l τ_p_l v_c.toBC β_l
          (latestFuture τ_f_l τ_s_l) v'_l else v'_l) →
      EnvWrite Ω π_l v''_l Ω₁ →
      EnvWrite Ω₁ π_b v'_b Ω' →
      Env.GiveBackLast_oft D Δ Γ Ω Ω' Ω₁ π_b v'_b
  | cyclicResBorrow : ∀ {π_l π_b π_src : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β : Lifetime} {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Value}
      {τs τs' : List BC.Value} {v_c v_p v_src : Value} {Ω₁ : Env}
      {P_src : Projs} {Α_b : BC.LftSet},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) →
      EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') →
      Path.Disjoint π_l π_b →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_b π_b →
      subtypedValSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α_b) Ω.loanSet
        v_c (τ_p :: τs') v_p →
      EnvWrite Ω π_l (.mutLoan vis ℓ β₀ β τ_f τs) Ω₁ →
      EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) Ω' →
      Env.GiveBackLast_oft D Δ Γ Ω Ω' Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p)
  | cyclicResBorrowMutReturn : ∀ {π_l π_src : Path} {Pi_b : PathElems}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {β_b β'_l : Option Lifetime}
      {τ_f τ_b_0 τ_b τ_p : BC.Value} {τs τs' : List BC.Value}
      {v_c v'_c v_p v_f v'_f v_src : Value} {P_src : Projs} {Α_l : BC.LftSet},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c) →
      Read v_c Pi_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') →
      LftDead Γ (some β₀) →
      Write v_c Pi_b (.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs')) v'_c →
      subtypedValSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α_c) Ω.loanSet
        v'_c (τ_p :: τs') v_p →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ Γ Α_l Ω.loanSet v_p (τ_f :: τs) v_f →
      β'_l = Γ.endLft (some β_l) →
      v'_f = (if vis then .fakeMutLoan β'_l v_f else v_f) →
      EnvWrite Ω π_l v'_f Ω' →
      Env.GiveBackLast_oft D Δ Γ Ω Ω' Ω π_l v'_f

/-- The last write of a give-back step lands its value at its place. -/
theorem Env.GiveBackLast_oft.read {Γ : LftCtx} {Ω Ω' Ω₁ : Env} {π : Path} {nv : Value}
    (h : Env.GiveBackLast_oft D Δ Γ Ω Ω' Ω₁ π nv) : EnvRead Ω' π nv := by
  cases h with
  | mutBorrowKill _ _ _ _ _ _ _ _ _ hw => exact hw.read_written
  | virtualMutLoan _ _ _ _ _ _ hw => exact hw.read_written
  | pinnedMutBorrowKill _ _ _ _ _ _ _ _ _ hw => exact hw.read_written
  | cyclicMutBorrow _ _ _ _ _ _ _ hw => exact hw.read_written
  | resBorrowActivate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw => exact hw.read_written
  | cyclicResBorrow _ _ _ _ _ _ _ hw => exact hw.read_written
  | cyclicResBorrowMutReturn _ _ _ _ _ _ _ _ _ _ hw => exact hw.read_written

/-- Proof-only (round 30): **the give-backs whose landed value gets no endable source from the
    step's source** (`Call.Env.LandingSource_oft.of_phase` proves every other one), each a
    give-back step (`Env.GiveBackLast_oft`) told apart by the node it reads at the written place:
    * `virtualMutLoan`: ReorgEnd-VirtualMutableLoan; `endable_dying` has no clause for a virtual
      loan's own `latest` (its head is no hard head);
    * `cyclicMutLoan`: ReorgEnd-CyclicMutableBorrow; `endable_dying` has no clause for a cyclic
      mutable loan;
    * `cyclicResBorrow`: ReorgEnd-CyclicReservedBorrow with a `β₀` not dead in the run context:
      `endable_dying`'s `cyclicResBorrow` clause fires only at a dead `β₀`;
    * `resBorrowLive`: ReservedBorrow-Activate writing a borrow of view `∅` whose `β₀` is not
      dead: the written borrow is itself a dead-viewed subject, whose form
      (`toBC v_p = latest ≤ τ_f`) `endable_dying` gives only at a dead `β₀`. -/
inductive Env.GiveBackOpen_oft (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω Ω' Ω₁ : Env)
    (π : Path) (nv : Value) : Prop where
  | virtualMutLoan {α₀ α : Lifetime} {v : Value} {τ_f : BC.Value} {τs : List BC.Value}
      (hgb : Env.GiveBackLast_oft D Δ Γ Ω Ω' Ω₁ π nv)
      (hl : EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs))
  | cyclicMutLoan {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value}
      (hgb : Env.GiveBackLast_oft D Δ Γ Ω Ω' Ω₁ π nv)
      (hl : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
  | cyclicResBorrow {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value}
      (hgb : Env.GiveBackLast_oft D Δ Γ Ω Ω' Ω₁ π nv)
      (hb : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs))
      (hnd : ¬ LftDead Γ (some β₀))
  | resBorrowLive {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
      {τs : List BC.Value}
      (hgb : Env.GiveBackLast_oft D Δ Γ Ω Ω' Ω₁ π nv)
      (hb : EnvRead Ω π (.resBorrow res ℓ α₀ α τ_p τs β₀ none τ_f_0 τ_f))
      (hnd : ¬ LftDead Γ (some β₀))

/-- Proof-only (round 29): **the endable source of a landed value** `nv`, in the run context
    `K`: a content `c` of `nv` (at `T₀`) whose BC view has an endable source in some
    `Γ.killSet Alpha = K` (`NoOutliveFrozen`), every dead-viewed mutable borrow of `nv` lying
    inside `c` or already having its form in `K` (the reserved borrow a reserved-borrow return
    writes around its content). -/
def Env.LandingSource_oft (D : BC.DeclCtx) (Δ : TyVarCtx) (K : BC.LftCtx) (nv : Value) : Prop :=
  ∃ (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime) (T₀ : PathElems) (c : Value),
    Γ.killSet Alpha = K ∧ BC.NoOutliveFrozen Γ Alpha ∧ Read nv T₀ c ∧
    BCValueEndableSource D Δ Γ Γv Alpha c.toBC ∧
    ∀ (T : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
      Read nv T (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
        (∃ T', T = T₀ ++ T') ∨ HasType D Δ K ∅ w τ_p

/-- **E2: the form of a landed dead-viewed subject from the source of the landed value**: in the
    state `Ω'` the give-back reaches (with its reorganization invariant), the endable evidence of
    the content descends to the subject (`Value.EndableEvidence.readOf`), whose kill-step at the
    view `∅` is its form; the alternative live lifetime below `∅` is dead. -/
theorem Env.LandingSource_oft.hasType {K : BC.LftCtx} {Ω' : Env} {π : Path} {nv : Value}
    (hpostT : ∃ (Γ₁ : BC.LftCtx) (A₁ : Finset Lifetime) (Ω_r : BC.Env),
      K = Env.hctx (Γ₁.killSet A₁) Ω' ∧ Env.ReorgInvariant D Δ Γ₁ A₁ Ω_r Ω')
    (hrd : EnvRead Ω' π nv) (hsrc : Env.LandingSource_oft D Δ K nv)
    {T : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hr : Read nv T (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    HasType D Δ K ∅ w τ_p := by
  obtain ⟨Γ₁, A₁, Ω_r, rfl, hri⟩ := hpostT
  obtain ⟨Γ, Γv, Alpha, T₀, c, hK, hgroup, hc, hs, hin⟩ := hsrc
  rcases hin T ℓ α₀ τ_p_0 τ_p w hr with ⟨T', rfl⟩ | ht
  · have hD := hri.wellFormed.declsWf
    obtain ⟨c', hc', hcT⟩ := Read.split hr
    obtain rfl := Read.det hc hc'
    have henvc : EnvRead Ω' ⟨π.pos, π.projs ++ T₀⟩ c :=
      EnvRead.append (pos := π.pos) (π₀ := π.projs) hrd hc
    have henvT := EnvRead.append henvc hcT
    have hKe : Γ.killSet Alpha = (Env.hctx Γ₁ Ω').killSet (A₁.filter (· ∉ Ω'.hidden)) :=
      hK.trans hri.killSet_hidden.symm
    have hev := Value.EndableEvidence.readOf (Γv := BC.LftCtx.liveUnion Γv (Env.hctx Γ₁ Ω'))
      (by rw [hKe]; exact hri.wellFormedHK) hgroup (by rw [hK]; exact BC.Ctx.Le.refl _)
      (by rw [hK]) (by rw [hK]; exact Env.hctx_le_of_eq (Env.hctx_idem _ _))
      (by rw [hKe]; exact hri.readModeH) (by rw [hK]; exact Env.hidden_not_dead_hctx)
      (fun η hη => BC.LftCtx.liveUnion_right η ((Env.hctx_live_mem_iff _ _ _).2 (.inr hη)))
      henvc (Env.wellFormed_read_at hri.wellFormed.bindingsWf henvc hD)
      ((hri.allValid.read_hctx henvc).monoLive (BC.LftCtx.liveUnion_right))
      (.source rfl (hs.mono_valid BC.LftCtx.liveUnion_left)) hcT
    have hw := Env.wellFormed_read_at hri.wellFormed.bindingsWf henvT hD
    rcases hev.forgettable_or_source hD hw
        ((hri.allValid.read_hctx henvT).monoLive (BC.LftCtx.liveUnion_right)) with
      ⟨Αf, inside, Γf, hle', hf⟩ | hs'
    · cases hf with
      | mutBorrow htarget hsub _ =>
          injection htarget
          subst_vars
          have h := hsub.mono (hle'.kill none)
          rw [hK] at h
          exact h
      | _ => simp only [reduceCtorEq] at *
    · rcases BCValueEndableSource.killStep_or_live hD
          (by simpa only [Value.toBC] using (hw.weak hD).toBCWF)
          (by simpa only [Value.toBC] using (hw.weak hD).toBC_closed)
          (by simpa only [Value.toBC] using hs') with h | ⟨b, hnd, hge⟩
      · rw [hK] at h
        exact h
      · exact (hnd (BC.LftDead.leDead .empty hge)).elim
  · exact ht

end BorrowCheck.LLBCA.Call

end
