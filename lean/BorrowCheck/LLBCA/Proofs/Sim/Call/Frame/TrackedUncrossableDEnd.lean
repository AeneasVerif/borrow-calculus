module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDSame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableEnd

@[expose] public section

/-! # P3D across the End phase's runtime cleanup (proof layer)

Round 35 (`reports/bc3-w1-r35.md`); the P3D twin of `TrackedUncrossableEnd.lean`. Every step of
`ReorgEnd.Checked` but the give-backs (`DirectReorgEnd.GiveBack`, design R27.36 §2.6:
`Env.P3D.giveBack`, w3) keeps P3D:

* the kill, keep and cyclic steps write a node no folded spine passes, which is not a loan
  (`Env.P3D.envWrite_noSpine_tuD`);
* the view and loan-metadata resets rewrite a node into one of the same shape
  (`Env.P3D.update_same_tuD`; a borrow's view becomes `none`, a reserved node's view changes
  only the label of its anchor's type).

`DirectReorgEnd.p3D` is the step lemma; `ReorgEnd.Checked.p3D` the trace form. Both take the
step's keeping of the anchor chains (`Env.ChainSubTuD`, read by the hiding-chain disjunct of
`Value.LandedAt`) as a premise; the cyclic-set enlargements keep them outright.

Round m178A (N6a of `reports/bc3-wC-m164.md`): every lemma here is stated at the empty tracked
family `L = fun _ => ∅` (its only use, `ReorgEnd.Checked.dyingOuterLanded`, is there): the kill
steps' crossing half (`Env.P3D.update_deadEnd_tuD`) is not pulled back any more (the row
`Env.P3DTransportOpen.anchorHolder` it needed is deleted). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- **P3D across `ReorgEnd-EnlargeCyclicSets`**: both writes are of cyclic nodes. -/
theorem Env.P3D.enlargeCyclicSets {Φ : Nat → Finset Lifetime} {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.P3D D (fun _ => ∅) Φ Ω) (hE : EnlargeCyclicSets Γ Ω Ω') : Env.P3D D (fun _ => ∅) Φ Ω' := by
  induction hE with
  | refl => exact h
  | tail _ hs ih =>
      cases hs with
      | mutable hb hl _ _ hw₁ hw₂ =>
          have hl₁ := EnvWrite.enlargeMut_loan_read hb hl hw₁
          refine (ih.envWrite_kill_tuD hw₁ (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
            (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
            (Env.ChainSubTuD.iterate_of_envWrite hb hw₁ rfl rfl)).envWrite_kill_tuD hw₂
            (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
            (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
            (Env.ChainSubTuD.iterate_of_envWrite hl₁ hw₂ rfl rfl)
      | reserved hl hb _ _ hw₁ hw₂ =>
          have hb₁ := EnvWrite.enlargeRes_borrow_read hl hb hw₁
          refine (ih.envWrite_inert_tuD hl hw₁
            (fun e => by
              cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => exact Iff.rfl)
            Value.inert_cyclicResLoan_tuD Value.inert_cyclicResLoan_tuD
            (Env.ChainSubTuD.iterate_of_envWrite hl hw₁ rfl rfl) Iff.rfl
            fun _ h => h).envWrite_kill_tuD hw₂
            (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
            (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
            (Env.ChainSubTuD.iterate_of_envWrite hb₁ hw₂ rfl rfl)

/-- **P3D across one End-phase step** (`DirectReorgEnd`), given P3D across it when it is a
    give-back (`hgb`; design R27.36 §2.6, `Env.P3D.giveBack`). The twin of
    `DirectReorgEnd.trackedUncrossable`. -/
theorem DirectReorgEnd.p3D {Φ : Nat → Finset Lifetime} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (hs : DirectReorgEnd D Δ Γ Ω Ω')
    (hgb : DirectReorgEnd.GiveBack D Δ Γ Ω Ω' → Env.P3D D (fun _ => ∅) Φ Ω → Env.P3D D (fun _ => ∅) Φ Ω')
    (hC : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω'))
    (h : Env.P3D D (fun _ => ∅) Φ Ω) : Env.P3D D (fun _ => ∅) Φ Ω' := by
  cases hs with
  | deadMutBorrow _ hw =>
      exact h.envWrite_kill_tuD hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) hC
  | pinnedMutBorrowReset _ _ hw =>
      exact h.envWrite_kill_tuD hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) hC
  | deadShrBorrow _ hw =>
      exact h.envWrite_kill_tuD hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) hC
  | shrBorrowKeep _ _ _ hw =>
      exact h.envWrite_kill_tuD hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) hC
  | shrBorrowKill _ _ hw =>
      exact h.envWrite_kill_tuD hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) hC
  | shrLoan hr _ hw =>
      exact h.envWrite_inert_tuD hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong])
        Value.inert_shrLoan_tuD Value.inert_shrLoan_tuD hC
  | mutBorrowKeep hr _ _ hw =>
      refine h.envWrite_same_tuD hr hw Value.walkHeadEq_mutBorrow_tuD
        Value.anchorHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD
        Value.anchorHeadEq_mutBorrow_tuD (fun k ℓ α₀ α τ_p_0 τ_p w he htr => ?_)
        (fun α hl => absurd hl (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) α)) hC
      cases he
      rcases htr with h₀ | ⟨a, ha, -⟩
      · exact ⟨_, _, _, _, _, _, rfl, .inl h₀⟩
      · cases ha
  | mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) h
  | virtualMutLoan h1 h2 h3 h4 h5 h6 h7 =>
      exact hgb (.virtualMutLoan h1 h2 h3 h4 h5 h6 h7) h
  | fakeMutLoan hr _ hw =>
      exact h.envWrite_inert_tuD hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong])
        Value.inert_fakeMutLoan_tuD Value.inert_fakeMutLoan_tuD hC
  | cyclicMutBorrowKeep _ hw =>
      exact h.envWrite_kill_tuD hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) hC
  | cyclicMutLoan _ _ hw =>
      exact h.envWrite_kill_tuD hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) hC
  | mutBorrowCyclic _ _ _ _ _ hw =>
      exact h.envWrite_kill_tuD hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) hC
  | pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) h
  | pinnedMutBorrowCyclic _ _ _ _ _ hw =>
      exact h.envWrite_kill_tuD hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) hC
  | cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8) h
  | resBorrowKeep _ _ _ hw =>
      exact h.envWrite_kill_tuD hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) hC
  | resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact hgb (.resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16) h
  | resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      exact hgb (.resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) h
  | cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8) h
  | cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact hgb (.cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11) h
  | cyclicResBorrowKeep _ _ _ hw =>
      exact h.envWrite_kill_tuD hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) hC
  | activatedResBorrow hr _ _ hw =>
      obtain ⟨hH, hA⟩ := Value.headEq_activatedResBorrow_tuD
      obtain ⟨hH', hA'⟩ := Value.headEq_activatedResBorrow_tuD
      exact h.envWrite_same_tuD hr hw hH hA hH' hA' (fun _ _ _ _ _ _ _ he => by cases he)
        (fun α hl => absurd hl (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) α)) hC
  | resLoanKeep hr _ _ hw =>
      exact h.envWrite_same_tuD hr hw Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.2.1
        Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.2.1
        (fun _ _ _ _ _ _ _ he => by cases he) Value.headEq_resLoan_tuD.2.2.1 hC
        Value.headEq_resLoan_tuD.2.2.2
  | activatedResLoan hr _ _ hw =>
      obtain ⟨hH, hA⟩ := Value.headEq_activatedResLoan_tuD
      obtain ⟨hH', hA'⟩ := Value.headEq_activatedResLoan_tuD
      exact h.envWrite_same_tuD hr hw hH hA hH' hA' (fun _ _ _ _ _ _ _ he => by cases he)
        (fun α hl => absurd hl (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) α)) hC
  | enlargeCyclicSets hE => exact h.enlargeCyclicSets hE

/-- **P3D across the End phase's runtime cleanup**, given P3D across its give-back steps. The
    twin of `ReorgEnd.Checked.trackedUncrossable`. -/
theorem ReorgEnd.Checked.p3D {Φ : Nat → Finset Lifetime} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (hc : ReorgEnd.Checked D Δ Γ Ω Ω')
    (hgb : ∀ a b, ReorgEnd.Checked D Δ Γ Ω a → DirectReorgEnd.GiveBack D Δ Γ a b →
      Env.P3D D (fun _ => ∅) Φ a → Env.P3D D (fun _ => ∅) Φ b)
    (hC : ∀ a b, ReorgEnd.Checked D Δ Γ Ω a → DirectReorgEnd D Δ Γ a b →
      ∀ k, Env.ChainSubTuD (Env.outFrames^[k] a) (Env.outFrames^[k] b))
    (h : Env.P3D D (fun _ => ∅) Φ Ω) : Env.P3D D (fun _ => ∅) Φ Ω' := by
  induction hc with
  | refl => exact h
  | tail hprefix hlast ih =>
      exact hlast.2.2.1.p3D (fun hg => hgb _ _ hprefix hg) (hC _ _ hprefix hlast.2.2.1) ih

end BorrowCheck.LLBCA

end
