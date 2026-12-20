module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXCore
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndLandShape

/-!
# P3 at exposed borrows: the End phase (round m23, w1)

The X twins of `TrackedUncrossableEnd.lean` (`reports/bc3-w3-m28.md` §3): the End phase's runtime
steps (leaf writes, and same-head rewrites with the heads of `TrackedUncrossableDSame.lean`), the
give-backs as the premise `hgb` (as for P3), the cyclic-set enlargement, the metadata End
(`Value.EndLifetimes`: the exposure pulls back by `Value.BelowBotD.endShape`,
`Value.InArlArbContent.endShape`) and the shared End. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftDead)

variable {D : BC.DeclCtx}

/-- The walk and anchor heads of a same-shape rewrite of an inert node (as in
    `Env.P3D.envWrite_inert_tuD`). -/
theorem Value.headEq_of_inert_m23 {n x : Value} (hc : ∀ e, x.childAt e = n.childAt e)
    (hs : ∀ e, n.FoldedSpineAlong [e] ↔ x.FoldedSpineAlong [e]) (hn : n.InertTuD)
    (hx : x.InertTuD) (hhold : x.HoldsLiveRes ↔ n.HoldsLiveRes) :
    Value.WalkHeadEqTuD n x ∧ Value.AnchorHeadEqTuD n x := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, -, n₉, n₁₀⟩ := hn
  obtain ⟨-, -, -, -, -, -, -, -, x₉, -⟩ := hx
  exact ⟨Value.WalkHeadEqTuD.of_not_tuD hc (fun e he => (hs e).mp he) n₁ n₂ n₃ n₄ n₅ n₉ x₉
      hhold.mp n₁₀,
    Value.AnchorHeadEqTuD.of_not_tuD (fun T k αs θ₀ => n₅ T k false (some (αs, θ₀))) n₆ n₇⟩

/-- **P3-X across `ReorgEnd-EnlargeCyclicSets`** (twin of
    `Env.TrackedUncrossable.enlargeCyclicSets`): both writes are leaves. -/
theorem Env.TrackedUncrossableX.enlargeCyclicSets_m23 {L Φ : Nat → Finset Lifetime}
    {Γ : LftCtx} {Ω Ω' : Env} (hP3 : Env.TrackedUncrossableX D L Φ Ω)
    (h : EnlargeCyclicSets Γ Ω Ω') : Env.TrackedUncrossableX D L Φ Ω' := by
  induction h with
  | refl => exact hP3
  | tail _ hs ih =>
      cases hs with
      | mutable _ _ _ _ hw₁ hw₂ =>
          refine (ih.envWrite_leaf_m23 hw₁ ?_ ?_ (fun _ _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ h => by cases h)).envWrite_leaf_m23 hw₂ ?_ ?_
            (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h
      | reserved _ _ _ _ hw₁ hw₂ =>
          refine (ih.envWrite_leaf_m23 hw₁ ?_ ?_ (fun _ _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ h => by cases h)).envWrite_leaf_m23 hw₂ ?_ ?_
            (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h

/-- **P3-X across one End-phase step** (twin of `DirectReorgEnd.trackedUncrossable`), given
    P3-X across it when it is a give-back (`hgb`). -/
theorem DirectReorgEnd.trackedUncrossableX_m23 {L Φ : Nat → Finset Lifetime} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : DirectReorgEnd D Δ Γ Ω Ω')
    (hgb : DirectReorgEnd.GiveBack D Δ Γ Ω Ω' →
      Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω')
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω' := by
  cases h with
  | deadMutBorrow h1 h2 =>
      exact hP3.envWrite_leaf_m23 h2 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | pinnedMutBorrowReset h1 h2 h3 =>
      exact hP3.envWrite_leaf_m23 h3 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | deadShrBorrow h1 h2 =>
      exact hP3.envWrite_leaf_m23 h2 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | shrBorrowKeep h1 h2 h3 h4 =>
      exact hP3.envWrite_leaf_m23 h4 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | shrBorrowKill h1 h2 h3 =>
      exact hP3.envWrite_leaf_m23 h3 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | shrLoan h1 h2 h3 =>
      exact hP3.envWrite_same_m23
          (hH := by
            refine (Value.headEq_of_inert_m23 ?_ ?_ Value.inert_shrLoan_tuD
              Value.inert_shrLoan_tuD ?_).1
            · exact PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            · intro e
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong]
            · exact Iff.rfl)
          (hA := by
            refine (Value.headEq_of_inert_m23 ?_ ?_ Value.inert_shrLoan_tuD
              Value.inert_shrLoan_tuD ?_).2
            · exact PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            · intro e
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong]
            · exact Iff.rfl) h1 h3 (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at h)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | loan => simpa [Value.FoldedSpineAlong] using h
                  | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
  | mutBorrowKeep h1 h2 h3 h4 =>
      exact hP3.envWrite_same_m23 (hH := Value.walkHeadEq_mutBorrow_tuD)
          (hA := Value.anchorHeadEq_mutBorrow_tuD) h1 h4 (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | deref => simpa [Value.BoxBorrowAlong] using h
                  | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at h)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | deref => simpa [Value.FoldedSpineAlong] using h
                  | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h; exact ⟨_, rfl⟩)
          (fun _ _ _ _ _ _ _ _ hx _ h => by obtain ⟨a, ha, -⟩ := h; cases hx; cases ha)
  | mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) hP3
  | virtualMutLoan h1 h2 h3 h4 h5 h6 h7 =>
      exact hgb (.virtualMutLoan h1 h2 h3 h4 h5 h6 h7) hP3
  | fakeMutLoan h1 h2 h3 =>
      exact hP3.envWrite_same_m23
          (hH := by
            refine (Value.headEq_of_inert_m23 ?_ ?_ Value.inert_fakeMutLoan_tuD
              Value.inert_fakeMutLoan_tuD ?_).1
            · exact PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            · intro e
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong]
            · exact Iff.rfl)
          (hA := by
            refine (Value.headEq_of_inert_m23 ?_ ?_ Value.inert_fakeMutLoan_tuD
              Value.inert_fakeMutLoan_tuD ?_).2
            · exact PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            · intro e
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong]
            · exact Iff.rfl) h1 h3 (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at h)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | loan => simpa [Value.FoldedSpineAlong] using h
                  | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
  | cyclicMutBorrowKeep h1 h2 =>
      exact hP3.envWrite_leaf_m23 h2 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | cyclicMutLoan h1 h2 h3 =>
      exact hP3.envWrite_leaf_m23 h3 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | mutBorrowCyclic h1 h2 h3 h4 h5 h6 =>
      exact hP3.envWrite_leaf_m23 h6 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) hP3
  | pinnedMutBorrowCyclic h1 h2 h3 h4 h5 h6 =>
      exact hP3.envWrite_leaf_m23 h6 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8) hP3
  | resBorrowKeep h1 h2 h3 h4 =>
      exact hP3.envWrite_leaf_m23 h4 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact hgb (.resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16) hP3
  | resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      exact hgb (.resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) hP3
  | cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8) hP3
  | cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact hgb (.cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11) hP3
  | cyclicResBorrowKeep h1 h2 h3 h4 =>
      exact hP3.envWrite_leaf_m23 h4 (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h)
          (fun e Y h => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
  | activatedResBorrow h1 h2 h3 h4 =>
      exact hP3.envWrite_same_m23 (hH := Value.headEq_activatedResBorrow_tuD.1)
          (hA := Value.headEq_activatedResBorrow_tuD.2) h1 h4 (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at h)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | loan => simpa [Value.FoldedSpineAlong] using h
                  | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
  | @resLoanKeep _ res _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 =>
      cases res with
      | false =>
        exact hP3.envWrite_same_m23 (hH := Value.headEq_resLoan_tuD.1)
            (hA := Value.headEq_resLoan_tuD.2.1) h1 h4 (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (fun Y h => by
                cases Y with
                | nil => trivial
                | cons e Y =>
                    cases e with
                    | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at h)
            (fun Y h => by
                cases Y with
                | nil => trivial
                | cons e Y =>
                    cases e with
                    | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
            (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ _ h => by cases h)
      | true =>
        exact hP3.envWrite_same_m23 (hH := Value.headEq_resLoan_tuD.1)
            (hA := Value.headEq_resLoan_tuD.2.1) h1 h4 (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (fun Y h => by
                cases Y with
                | nil => trivial
                | cons e Y =>
                    cases e with
                    | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at h)
            (fun Y h => by
                cases Y with
                | nil => trivial
                | cons e Y =>
                    cases e with
                    | loan => simpa [Value.FoldedSpineAlong] using h
                    | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
            (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ _ h => by cases h)
  | activatedResLoan h1 h2 h3 h4 =>
      exact hP3.envWrite_same_m23 (hH := Value.headEq_activatedResLoan_tuD.1)
          (hA := Value.headEq_activatedResLoan_tuD.2) h1 h4 (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at h)
          (fun Y h => by
              cases Y with
              | nil => trivial
              | cons e Y =>
                  cases e with
                  | loan => simpa [Value.FoldedSpineAlong] using h
                  | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
  | enlargeCyclicSets h1 =>
      exact hP3.enlargeCyclicSets_m23 h1

/-- P3-X across the End phase's runtime cleanup, given P3-X across its give-back steps (twin of
    `ReorgEnd.Checked.trackedUncrossable`). -/
theorem ReorgEnd.Checked.trackedUncrossableX_m23 {L Φ : Nat → Finset Lifetime} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : ReorgEnd.Checked D Δ Γ Ω Ω')
    (hgb : ∀ a b, ReorgEnd.Checked D Δ Γ Ω a → DirectReorgEnd.GiveBack D Δ Γ a b →
      Env.TrackedUncrossableX D L Φ a → Env.TrackedUncrossableX D L Φ b)
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω' := by
  induction h with
  | refl => exact hP3
  | tail hprefix hlast ih =>
      exact hlast.2.2.1.trackedUncrossableX_m23 (fun hg => hgb _ _ hprefix hg) ih

/-- P3-X across a pointwise binding relation keeping the frame shape and the binders, whose target
    values' exposed crossable tracked borrows pull back with their exposure (twin of
    `Env.TrackedUncrossable.of_bindingsRel`). -/
theorem Env.TrackedUncrossableX.of_bindingsRel_m23 {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {R : Value → Value → Prop} (hP3 : Env.TrackedUncrossableX D L Φ Ω)
    (hfr : Ω.frames = Ω'.frames)
    (hrel : List.Forall₂ (fun p p' : Binder × Value => p.1 = p'.1 ∧ R p.2 p'.2)
      Ω.bindings Ω'.bindings)
    (hback : ∀ {v v' : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}, R v v' →
      Read v' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → v'.ExposedMB D S →
      v'.WrapCrossableAt D S →
      ∃ τ₁ τ₂ w₀, Read v S (.mutBorrow ℓ α₀ α τ₁ τ₂ w₀) ∧ v.ExposedMB D S ∧
        v.WrapCrossableAt D S) :
    Env.TrackedUncrossableX D L Φ Ω' := by
  have hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω := fun d =>
    Call.Env.outOffset_of_frames d hfr
  intro d π x' root' ℓ α₀ α τ_p_0 τ_p w ho hb hrr htr hx hcr
  have hcur : (Env.outFrames^[d] Ω').curFrame.bindings.length =
      (Env.outFrames^[d] Ω).curFrame.bindings.length := by
    have h₁ := Call.Env.outOffset_succ_iterate d Ω'
    have h₂ := Call.Env.outOffset_succ_iterate d Ω
    rw [hoff, hoff] at h₁
    omega
  have ho' : (Env.outFrames^[d] Ω).OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [← hcur]
    exact ho
  rw [Call.Env.iterate_outFrames_getElem?, hoff] at hb
  obtain ⟨⟨b₀, v⟩, hsrc, hb₀, hR⟩ := List.Forall₂.exists_of_getElem?_right hrel hb
  simp only at hb₀
  subst hb₀
  obtain ⟨τ₁, τ₂, w₀, hr₀, hx₀, hcr₀⟩ := hback hR hrr hx hcr
  refine hP3 d π x' v ℓ α₀ α τ₁ τ₂ w₀ ho' ?_ hr₀ htr hx₀ hcr₀
  rw [Call.Env.iterate_outFrames_getElem?]
  exact hsrc

/-- **The exposure pulls back across the metadata End.** -/
theorem Value.ExposedMB.of_endLifetimes_m23 {Γ : LftCtx} {v v' : Value} {S : PathElems}
    (hR : Value.EndLifetimes D Γ v v') (h : v'.ExposedMB D S) : v.ExposedMB D S :=
  ⟨hR.foldedSpineAlong_back_tu S h.1, fun hb => h.2.1 (hb.endShape hR),
    fun ha => h.2.2 (ha.endShape hR)⟩

/-- **P3-X across the metadata End** (twin of `Env.TrackedUncrossable.endLifetimes`). -/
theorem Env.TrackedUncrossableX.endLifetimes_m23 {L Φ : Nat → Finset Lifetime} {Γ : LftCtx}
    {Ω Ω' : Env} (hP3 : Env.TrackedUncrossableX D L Φ Ω) (h : Env.EndLifetimes D Γ Ω Ω') :
    Env.TrackedUncrossableX D L Φ Ω' :=
  hP3.of_bindingsRel_m23 h.1 h.2.1 fun hR hr hx hcr => by
    obtain ⟨r, hr₀, hrel⟩ := hR.read_back_tu _ hr
    obtain ⟨τ₁, τ₂, w₀, rfl⟩ := hrel.mutBorrow_back_tu
    exact ⟨τ₁, τ₂, w₀, hr₀, hx.of_endLifetimes_m23 hR,
      Value.WrapCrossableAt.of_endLifetimes hR hcr⟩

/-- P3-X across the ending of the hard shared borrows (twin of
    `Env.TrackedUncrossable.shrEnvEnd`): leaf writes. -/
theorem Env.TrackedUncrossableX.shrEnvEnd_m23 {L Φ : Nat → Finset Lifetime} {Γ : LftCtx}
    {Ω Ω' : Env} (hP3 : Env.TrackedUncrossableX D L Φ Ω) (h : ShrEnvEnd Γ Ω Ω') :
    Env.TrackedUncrossableX D L Φ Ω' := by
  induction h with
  | refl => exact hP3
  | tail _ hs ih =>
      cases hs with
      | kill _ _ hw =>
          refine ih.envWrite_leaf_m23 hw ?_ ?_ (fun _ _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ h => by cases h)
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at h
          · intro e Y h
            cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h

end BorrowCheck.LLBCA

end
