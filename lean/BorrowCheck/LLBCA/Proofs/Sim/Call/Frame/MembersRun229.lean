module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersUnexposed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SoftSlotsRun284
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SoftSlots
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndPhaseChains
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterE2Steps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXDrop
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterProt

/-!
# The member fact along the End run (round m229B, plan round M2 of `reports/bc3-wC-m210.md`)

P3-N (`Env.TrackedUnexposed`) across the End's runtime cleanup, for every family: the 26
`DirectReorgEnd` rules (the twin of `DirectReorgEnd.trackedUncrossableX_m23`: leaf / spine-free
writes by `Env.TrackedUnexposed.envWrite_leaf`, same-children rewrites by
`Env.TrackedUnexposed.envWrite_same`, the cyclic-set enlargement, the eight give-backs as a
premise), the run (`ReorgEnd.Checked.trackedUnexposed_m229B`), the batch of hard shared borrows,
and the give-backs discharged at the End by `Env.TrackedUnexposed.giveBackC_m210C` with the run's
facts (round m284A: `ReorgEnd.Checked.dyingSoftC_m284A`, the dying outer loans and the run-carried
soft slots `Env.SoftSlotsC_m210C`, `Call/Frame/SoftSlotsRun284.lean`), then the metadata End.
The member fact `Env.MembersUnexposed_m210C` follows by `Env.MembersUnexposed_m210C.of_tracked`:
the member lifetimes do not grow from `(Γ, Ω)` to `(Γ.kill Α, Ω_f)` (the run keeps the anchors and
the hidden lifetimes, `Γ.kill Α` has fewer live lifetimes and the frozen set of `Γ`).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- **P3-N across `ReorgEnd-EnlargeCyclicSets`**: both writes are leaves. -/
theorem Env.TrackedUnexposed.enlargeCyclicSets_m229B {L Φ : Nat → Finset Lifetime}
    {Γ : LftCtx} {Ω Ω' : Env} (hP3 : Env.TrackedUnexposed D L Φ Ω)
    (h : EnlargeCyclicSets Γ Ω Ω') : Env.TrackedUnexposed D L Φ Ω' := by
  induction h with
  | refl => exact hP3
  | tail _ hs ih =>
      cases hs with
      | mutable _ _ _ _ hw₁ hw₂ =>
          exact (ih.envWrite_leaf hw₁
            (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
            (fun _ _ _ _ _ _ h => by cases h)).envWrite_leaf hw₂
            (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
            (fun _ _ _ _ _ _ h => by cases h)
      | reserved _ _ _ _ hw₁ hw₂ =>
          exact (ih.envWrite_leaf hw₁
            (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
            (fun _ _ _ _ _ _ h => by cases h)).envWrite_leaf hw₂
            (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
            (fun _ _ _ _ _ _ h => by cases h)

/-- **P3-N across one End-phase step** (twin of `DirectReorgEnd.trackedUncrossableX_m23`), given
    P3-N across it when it is a give-back (`hgb`). -/
theorem DirectReorgEnd.trackedUnexposed_m229B {L Φ : Nat → Finset Lifetime} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : DirectReorgEnd D Δ Γ Ω Ω')
    (hgb : DirectReorgEnd.GiveBack D Δ Γ Ω Ω' →
      Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω')
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' := by
  cases h with
  | deadMutBorrow _ hw =>
      exact hP3.envWrite_leaf hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ h => by cases h)
  | pinnedMutBorrowReset _ _ hw =>
      exact hP3.envWrite_leaf hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ h => by cases h)
  | deadShrBorrow _ hw =>
      exact hP3.envWrite_leaf hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ h => by cases h)
  | shrBorrowKeep _ _ _ hw =>
      exact hP3.envWrite_leaf hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ h => by cases h)
  | shrBorrowKill _ _ hw =>
      exact hP3.envWrite_leaf hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ h => by cases h)
  | shrLoan hr _ hw =>
      exact hP3.envWrite_same hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | loan => simpa [Value.FoldedSpineAlong] using h
                | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (by
            refine (Value.headEq_of_inert_m23 ?_ ?_ Value.inert_shrLoan_tuD Value.inert_shrLoan_tuD ?_).1
            · exact PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            · intro e
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong]
            · exact Iff.rfl)
          (by
            refine (Value.headEq_of_inert_m23 ?_ ?_ Value.inert_shrLoan_tuD Value.inert_shrLoan_tuD ?_).2
            · exact PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            · intro e
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong]
            · exact Iff.rfl)
  | mutBorrowKeep hr _ _ hw =>
      exact hP3.envWrite_same hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | deref => simpa [Value.FoldedSpineAlong] using h
                | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ h => by cases h; exact ⟨_, rfl⟩)
          (fun _ _ _ _ _ _ _ _ hx _ h => by obtain ⟨a, ha, -⟩ := h; cases hx; cases ha)
          Value.walkHeadEq_mutBorrow_tuD
          Value.anchorHeadEq_mutBorrow_tuD
  | mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) hP3
  | virtualMutLoan h1 h2 h3 h4 h5 h6 h7 =>
      exact hgb (.virtualMutLoan h1 h2 h3 h4 h5 h6 h7) hP3
  | fakeMutLoan hr _ hw =>
      exact hP3.envWrite_same hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | loan => simpa [Value.FoldedSpineAlong] using h
                | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          (by
            refine (Value.headEq_of_inert_m23 ?_ ?_ Value.inert_fakeMutLoan_tuD Value.inert_fakeMutLoan_tuD ?_).1
            · exact PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            · intro e
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong]
            · exact Iff.rfl)
          (by
            refine (Value.headEq_of_inert_m23 ?_ ?_ Value.inert_fakeMutLoan_tuD Value.inert_fakeMutLoan_tuD ?_).2
            · exact PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            · intro e
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong]
            · exact Iff.rfl)
  | cyclicMutBorrowKeep _ hw =>
      exact hP3.envWrite_leaf hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ h => by cases h)
  | cyclicMutLoan _ _ hw =>
      exact hP3.envWrite_leaf hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ h => by cases h)
  | mutBorrowCyclic _ _ _ _ _ hw =>
      exact hP3.envWrite_leaf hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ h => by cases h)
  | pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) hP3
  | pinnedMutBorrowCyclic _ _ _ _ _ hw =>
      exact hP3.envWrite_leaf hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ h => by cases h)
  | cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8) hP3
  | resBorrowKeep _ _ _ hw =>
      exact hP3.envWrite_leaf hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ h => by cases h)
  | resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact hgb (.resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16) hP3
  | resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      exact hgb (.resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) hP3
  | cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8) hP3
  | cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact hgb (.cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11) hP3
  | cyclicResBorrowKeep _ _ _ hw =>
      exact hP3.envWrite_leaf hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ h => by cases h)
  | activatedResBorrow hr _ _ hw =>
      exact hP3.envWrite_same hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | loan => simpa [Value.FoldedSpineAlong] using h
                | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          Value.headEq_activatedResBorrow_tuD.1
          Value.headEq_activatedResBorrow_tuD.2
  | @resLoanKeep _ res _ _ _ _ _ _ _ _ _ _ hr _ _ hw =>
      cases res with
      | false =>
          exact hP3.envWrite_same hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
              (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | deref | loan | bot | var | cycle | field _ | ifThenElse =>
                    simp [Value.FoldedSpineAlong] at h)
              (fun _ _ _ _ _ _ h => by cases h)
              (fun _ _ _ _ _ _ _ _ _ h => by cases h)
              Value.headEq_resLoan_tuD.1
              Value.headEq_resLoan_tuD.2.1
      | true =>
          exact hP3.envWrite_same hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
              (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | loan => simpa [Value.FoldedSpineAlong] using h
                | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
              (fun _ _ _ _ _ _ h => by cases h)
              (fun _ _ _ _ _ _ _ _ _ h => by cases h)
              Value.headEq_resLoan_tuD.1
              Value.headEq_resLoan_tuD.2.1
  | activatedResLoan hr _ _ hw =>
      exact hP3.envWrite_same hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | loan => simpa [Value.FoldedSpineAlong] using h
                | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ h => by cases h)
          Value.headEq_activatedResLoan_tuD.1
          Value.headEq_activatedResLoan_tuD.2
  | enlargeCyclicSets he =>
      exact hP3.enlargeCyclicSets_m229B he

/-- P3-N across the End phase's runtime cleanup, given P3-N across its give-back steps. -/
theorem ReorgEnd.Checked.trackedUnexposed_m229B {L Φ : Nat → Finset Lifetime} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : ReorgEnd.Checked D Δ Γ Ω Ω')
    (hgb : ∀ a b, ReorgEnd.Checked D Δ Γ Ω a → DirectReorgEnd.GiveBack D Δ Γ a b →
      Env.TrackedUnexposed D L Φ a → Env.TrackedUnexposed D L Φ b)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' := by
  induction h with
  | refl => exact hP3
  | tail hprefix hlast ih =>
      exact hlast.2.2.1.trackedUnexposed_m229B (fun hg => hgb _ _ hprefix hg) ih

/-- P3-N across the ending of the hard shared borrows: leaf writes. -/
theorem Env.TrackedUnexposed.shrEnvEnd_m229B {L Φ : Nat → Finset Lifetime} {Γ : LftCtx}
    {Ω Ω' : Env} (hP3 : Env.TrackedUnexposed D L Φ Ω) (h : ShrEnvEnd Γ Ω Ω') :
    Env.TrackedUnexposed D L Φ Ω' := by
  induction h with
  | refl => exact hP3
  | tail _ hs ih =>
      cases hs with
      | kill _ _ hw =>
          exact ih.envWrite_leaf hw
            (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
            (fun _ _ _ _ _ _ h => by cases h)

/-- **P3-N along the End's runtime cleanup, the give-backs discharged** (for every family): the
    dying outer loans are landed at the End's entry and along the run, a dying lifetime is not
    hidden, the borrow slots of the run are landed (round m284A: the run-carried
    `Env.SoftSlotsC_m210C`, carried with the dying outer loans by
    `ReorgEnd.Checked.dyingSoftC_m284A` from its entry `Env.SoftSlotsC_m210C.endEntry_m284A`; before,
    `ReorgEnd.Checked.softSlotsLanded`, which read the row `Env.P3DTransportOpen.softSlotFold`), and
    a give-back keeps P3-N (`Env.TrackedUnexposed.giveBackC_m210C`). As
    `Env.TrackedCrossPromise.endPhase_giveBack_m55A`.
    Round m301B (docstring only): **conclusion false at crate KD5/KD8 under the current LLBCα
    choices** (`reports/bc3-wC-m296.md` cp. 4, `reports/bc3-wI-m299.md` cp. 3; the callee's member
    borrow arrives exposed in the caller's folded binding, `kd5_tracked_exposed`,
    `kd8_tracked_exposed`); reached only through the FALSE-at-use row
    `Env.P3DTransportOpen.outerSlotRobust` (deleted, round m430A); fix in progress: DR-F at the reveal (m299I).
    Round m306B (docstring only): DR-F at the reveal is now part of the simulation (`reveal_sim`,
    `Env.revealDrf_maxRun_m306B`) for the strict zero-cross class; at KD5 / KD8 the caller's
    Dead-Right-typed borrow is rewritten at the reveal, the slot is off the folded spines at the End
    and the arrival is unexposed (`Tests/M306BKD58Scratch.lean`: `kd5_drf_at_reveal`,
    `kd58_drf_fixed`), so those instances are no longer false; still false at KD7 (a crossed caller
    reservation with frozen hard initial lifetimes, not in the class; `reports/bc3-wB-m306.md`). -/
theorem Env.TrackedUnexposed.endRun_m229B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω Ω_f : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hS : Env.EndRunSafe_m328B D Δ Γ Alpha Ω)
    (hP : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω_f := by
  have hC : ∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      DirectReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
      Env.ChainSubTuD a b :=
    fun _ _ _ hs => hs.chainSub_zero_m219A
  have hLL : Env.LoansLandedOuter D Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter
  have hshr := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
    (fun _ hα => BC.LftDead.dead rfl hα) Ω
  have hdl₀ : Env.DyingOuterLanded D (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    ((Env.P3D.of_landing_tuD (Env.DyingOuterLanded.of_loansLanded hLL hgroup)).shrEnvEnd hshr).2
  refine hsteps.trackedUnexposed_m229B (fun a b ha hg hPa => ?_) (hP.shrEnvEnd_m229B hshr)
  obtain ⟨hdla, hsla⟩ := ha.dyingSoftC_m284A hC hS
    ⟨hdl₀, Env.SoftSlotsC_m210C.endEntry_m284A hinv⟩
  have hctxa : Env.hctx (Γ.kill Alpha) a = Env.hctx (Γ.kill Alpha) Ω :=
    ReorgEnd.hctx_eq ((ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hshr).trans ha.toReorgEnd)
  have hGh : ∀ α₀, α₀ ∉ (Env.hctx (Γ.kill Alpha) Ω).live → α₀ ∉ a.hidden := fun α₀ hα hh =>
    hα (by
      rw [← hctxa, Env.hctx_live_mem_iff]
      exact .inr hh)
  exact hPa.giveBackC_m210C hg hdla hGh hsla (hS a ha)

/-- **The member lifetimes do not grow along the End's batch and checked run**: from `(Γ, Ω)` to
    `(Γ.kill Α, Ω_f)` (the run keeps the anchors, so `prot` and `frz`; `Γ.kill Α` has fewer live
    lifetimes and, by `BC.NoOutliveFrozen`, the frozen set of `Γ`). -/
theorem Env.memLfts_endRun_m229B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_f : Env} (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f) :
    Env.memLfts_m210C (Γ.kill Alpha) Ω_f ⊆ Env.memLfts_m210C Γ Ω := by
  classical
  have hfrz : Env.frz (Γ.kill Alpha) Ω_f = Env.frz Γ Ω := by
    rw [ReorgEnd.frz_eq_oe2 htr]
    unfold Env.frz
    rw [hgroup.killSet_frozen]
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_sdiff.mp hx
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · rcases Finset.mem_union.mp hx₁ with hl | hp
    · exact Finset.mem_union_left _ (Finset.mem_filter.mp hl).1
    · have hp' : x ∈ Env.prot (Γ.kill Alpha) Ω := by
        rwa [Env.prot_congr_perm rfl (ReorgEnd.anchors_iff htr)] at hp
      exact Finset.mem_union_right _
        (Env.prot_mono Ω (fun y hy => (Finset.mem_filter.mp hy).1) hp')
  · rwa [hfrz, hgroup.killSet_frozen] at hx₂

/-- **M2: the member fact along the End's batch and checked run** (`reports/bc3-wC-m210.md`): from
    the member fact at the End's entry in `Γ` to the member fact at the end of the checked run in
    the killed context `Γ.kill Α`.
    Round m301B (docstring only): **conclusion false at crate KD5/KD8 under the current LLBCα
    choices** (`reports/bc3-wC-m296.md` cp. 4, `reports/bc3-wI-m299.md` cp. 3; the callee's member
    borrow arrives exposed in the caller's folded binding, `kd5_tracked_exposed`,
    `kd8_tracked_exposed`); reached only through the FALSE-at-use row
    `Env.P3DTransportOpen.outerSlotRobust` (deleted, round m430A); fix in progress: DR-F at the reveal (m299I).
    Round m306B (docstring only): DR-F at the reveal is now part of the simulation (`reveal_sim`,
    `Env.revealDrf_maxRun_m306B`) for the strict zero-cross class; at KD5 / KD8 the caller's
    Dead-Right-typed borrow is rewritten at the reveal, the slot is off the folded spines at the End
    and the arrival is unexposed (`Tests/M306BKD58Scratch.lean`: `kd5_drf_at_reveal`,
    `kd58_drf_fixed`), so those instances are no longer false; still false at KD7 (a crossed caller
    reservation with frozen hard initial lifetimes, not in the class; `reports/bc3-wB-m306.md`). -/
theorem Env.MembersUnexposed_m210C.endRun_m229B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_f : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hS : Env.EndRunSafe_m328B D Δ Γ Alpha Ω)
    (h : Env.MembersUnexposed_m210C D Γ Ω) :
    Env.MembersUnexposed_m210C D (Γ.kill Alpha) Ω_f := by
  have hshr := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
    (fun _ hα => BC.LftDead.dead rfl hα) Ω
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hshr).trans hsteps.toReorgEnd
  exact h.of_tracked (fun _ _ hP => Env.TrackedUnexposed.endRun_m229B hinv hgroup hsteps hS hP)
    (Env.memLfts_endRun_m229B hgroup htr)

/-- **P3-N across the metadata End** (twin of `Env.TrackedUncrossableX.endLifetimes_m23`): the
    exposure pulls back by `Value.ExposedMB.of_endLifetimes_m23`. -/
theorem Env.TrackedUnexposed.endLifetimes_m229B {L Φ : Nat → Finset Lifetime} {Γ : LftCtx}
    {Ω Ω' : Env} (hP3 : Env.TrackedUnexposed D L Φ Ω) (h : Env.EndLifetimes D Γ Ω Ω') :
    Env.TrackedUnexposed D L Φ Ω' := by
  have hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω := fun d =>
    Call.Env.outOffset_of_frames d h.1
  refine hP3.of_pointwise hoff fun k j x v' _ hb S ℓ α₀ α τ_p_0 τ_p w hr htr hx => ?_
  obtain ⟨⟨b₀, v⟩, hsrc, hb₀, hR⟩ := List.Forall₂.exists_of_getElem?_right h.2.1 hb
  simp only at hb₀
  subst hb₀
  obtain ⟨r, hr₀, hrel⟩ := hR.read_back_tu _ hr
  obtain ⟨τ₁, τ₂, w₀, rfl⟩ := hrel.mutBorrow_back_tu
  exact ⟨v, S, ℓ, α₀, α, τ₁, τ₂, w₀, hsrc, hr₀, htr, hx.of_endLifetimes_m23 hR⟩

/-- **The member lifetimes do not grow across the metadata End** (`Γ.endLifetimes Α` is
    `Γ.kill Α`): the End keeps the hidden lifetimes and exactly the anchor pairs whose anchor is live
    in `Γ.kill Α`'s view of the state, so `prot` can only shrink, and the chains reached from a
    frozen lifetime — which is live — through hidden lifetimes are kept, so `frz` can only grow. -/
theorem Env.memLfts_endLifetimes_m229B {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω Ω') :
    Env.memLfts_m210C (Γ.endLifetimes Alpha) Ω' ⊆ Env.memLfts_m210C (Γ.kill Alpha) Ω := by
  classical
  have hkeep : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors := fun ⟨_, _⟩ hp => (hend.mem_anchors.mp hp).1
  have hkept : ∀ {a b : Lifetime}, Env.AnchorStep Ω a b →
      (a ∈ (Γ.kill Alpha).live ∨ a ∈ Ω.hidden) → Env.AnchorStep Ω' a b := fun hs ha =>
    ⟨hend.mem_anchors.mpr ⟨hs.1, (Env.hctx_live_mem_iff _ _ _).2 ha⟩,
      Env.mem_hidden_of_mem_anchors (hend.mem_anchors.mpr
        ⟨hs.1, (Env.hctx_live_mem_iff _ _ _).2 ha⟩)⟩
  have hlast : ∀ {a c : Lifetime}, Relation.TransGen (Env.AnchorStep Ω) a c → c ∈ Ω.hidden := by
    intro a c h
    induction h with
    | single hs => exact Env.mem_hidden_of_mem_anchors hs.1
    | tail _ hs _ => exact Env.mem_hidden_of_mem_anchors hs.1
  have hchain : ∀ {a b : Lifetime}, Relation.TransGen (Env.AnchorStep Ω) a b →
      (a ∈ (Γ.kill Alpha).live ∨ a ∈ Ω.hidden) → Relation.TransGen (Env.AnchorStep Ω') a b := by
    intro a b h
    induction h with
    | single hs => exact fun ha => .single (hkept hs ha)
    | tail h₁ hs ih => exact fun ha => .tail (ih ha) (hkept hs (.inr (hlast h₁)))
  have hfrz : Env.frz (Γ.kill Alpha) Ω ⊆ Env.frz (Γ.kill Alpha) Ω' := by
    intro η hη
    obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp hη
    exact Env.mem_reach.mpr ⟨ζ, hζ, hchain hr (.inl ((Γ.kill Alpha).frozenLive hζ))⟩
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_sdiff.mp hx
  refine Finset.mem_sdiff.mpr ⟨?_, fun hm => hx₂ ?_⟩
  · rcases Finset.mem_union.mp hx₁ with hl | hp
    · exact Finset.mem_union_left _ hl
    · exact Finset.mem_union_right _ (Env.reach_mono_of_anchors subset_rfl hkeep hp)
  · rcases Finset.mem_union.mp hm with hf | hf
    · exact Finset.mem_union_left _ hf
    · exact Finset.mem_union_right _ (hfrz hf)

/-- **M2, to the metadata End**: the member fact at the End's entry gives it at the End's target
    `Ω'`, in the walk's context `Γ.endLifetimes Α`. The next step of the End, `dropDeadHidden`, is
    `Env.MembersUnexposed_m210C.endExit_m237A` (edge E1 of `reports/bc3-wC-m210.md`, deleted by
    (R-a′) in round m237A).
    Round m301B (docstring only): **conclusion false at crate KD5/KD8 under the current LLBCα
    choices** (`reports/bc3-wC-m296.md` cp. 4, `reports/bc3-wI-m299.md` cp. 3; the callee's member
    borrow arrives exposed in the caller's folded binding, `kd5_tracked_exposed`,
    `kd8_tracked_exposed`); reached only through the FALSE-at-use row
    `Env.P3DTransportOpen.outerSlotRobust` (deleted, round m430A); fix in progress: DR-F at the reveal (m299I).
    Round m306B (docstring only): DR-F at the reveal is now part of the simulation (`reveal_sim`,
    `Env.revealDrf_maxRun_m306B`) for the strict zero-cross class; at KD5 / KD8 the caller's
    Dead-Right-typed borrow is rewritten at the reveal, the slot is off the folded spines at the End
    and the arrival is unexposed (`Tests/M306BKD58Scratch.lean`: `kd5_drf_at_reveal`,
    `kd58_drf_fixed`), so those instances are no longer false; still false at KD7 (a crossed caller
    reservation with frozen hard initial lifetimes, not in the class; `reports/bc3-wB-m306.md`). -/
theorem Env.MembersUnexposed_m210C.endTarget_m229B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hS : Env.EndRunSafe_m328B D Δ Γ Alpha Ω)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (h : Env.MembersUnexposed_m210C D Γ Ω) :
    Env.MembersUnexposed_m210C D (Γ.endLifetimes Alpha) Ω' :=
  (h.endRun_m229B hinv hgroup hsteps hS).of_tracked (fun _ _ hP => hP.endLifetimes_m229B hend)
    (Env.memLfts_endLifetimes_m229B hend)

/-! ### Across `dropDeadHidden` (round m237A)

Since (R-a′) (`Value.StructAtD.tyIte` at any value, `reports/bc3-wC-m235.md`) the removal of a
shared loan node has no edge for the landing walk, so an exposed borrow pulls back across the
dead-hidden cleanup (`Value.ExposedMB.slFwd_m24`, no premise) and P3-N is kept. -/

/-- **An exposed borrow pulls back across the removal of a shared loan node**, at the canonical
    corresponding path with the same fields (the P3-N twin of `Value.SlRemoveTuD.p3xBack_m24`). -/
theorem Value.SlRemoveTuD.p3nBack_m237A {big small : Value} (h : Value.SlRemoveTuD big small)
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ₁ τ₂ : BC.Ty}
    {w : Value} (hm : Read small S (.mutBorrow ℓ α₀ α τ₁ τ₂ w)) (hx : small.ExposedMB D S) :
    ∃ S' w', Read big S' (.mutBorrow ℓ α₀ α τ₁ τ₂ w') ∧ big.ExposedMB D S' := by
  obtain ⟨W, m, vis, ℓ', α', hr, hw⟩ := h
  obtain ⟨S', hS, hcan⟩ := PathElems.ShiftTuD.exists_tuD W S
  have hne : S = W → S' ≠ W := by
    rintro rfl he
    obtain ⟨Y, -, hY⟩ := hcan (List.prefix_refl S)
    have := congrArg List.length (hY.symm.trans he)
    simp at this
  obtain ⟨y', hy', hcase⟩ := Read.slFwd_tuD hr hw hm hS hne
  obtain ⟨w', rfl⟩ : ∃ w', y' = .mutBorrow ℓ α₀ α τ₁ τ₂ w' := by
    rcases hcase with rfl | ⟨Z, hZ, hwZ⟩
    · exact ⟨w, rfl⟩
    · exact Write.mutBorrow_fwd_tuD hwZ hZ
  exact ⟨S', w', hy', hx.slFwd_m24 hr hw hS hcan⟩

/-- **An exposed borrow pulls back across removals of shared loan nodes.** -/
theorem Value.p3nBack_slRemove_rtg_m237A {a b : Value}
    (h : Relation.ReflTransGen Value.SlRemoveTuD a b) :
    ∀ {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ₁ τ₂ : BC.Ty}
      {w : Value}, Read b S (.mutBorrow ℓ α₀ α τ₁ τ₂ w) → b.ExposedMB D S →
      ∃ S₀ w₀, Read a S₀ (.mutBorrow ℓ α₀ α τ₁ τ₂ w₀) ∧ a.ExposedMB D S₀ := by
  induction h with
  | refl => exact fun hm hx => ⟨_, _, hm, hx⟩
  | tail _ hbc ih =>
      intro S ℓ α₀ α τ₁ τ₂ w hm hx
      obtain ⟨S', w', hm', hx'⟩ := hbc.p3nBack_m237A hm hx
      exact ih hm' hx'

/-- **P3-N across the dead-hidden cleanup** (the P3-N twin of
    `Env.TrackedUncrossableX.dropDeadHidden_m24`). -/
theorem Env.TrackedUnexposed.dropDeadHidden_m237A {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω.dropDeadHidden := by
  have hoff : ∀ d, Call.Env.outOffset d Ω.dropDeadHidden = Call.Env.outOffset d Ω := fun d =>
    Call.Env.outOffset_of_frames d (Env.frames_dropDeadHidden Ω).symm
  intro d π x' root' ℓ α₀ α τ_p_0 τ_p w ho hb hrr htr hx
  have hcur : (Env.outFrames^[d] Ω.dropDeadHidden).curFrame.bindings.length =
      (Env.outFrames^[d] Ω).curFrame.bindings.length := by
    have h₁ := Call.Env.outOffset_succ_iterate d Ω.dropDeadHidden
    have h₂ := Call.Env.outOffset_succ_iterate d Ω
    rw [hoff, hoff] at h₁
    omega
  have ho' : ∀ S, (Env.outFrames^[d] Ω).OutsideCurFrame ⟨π.pos, S⟩ := by
    intro S
    unfold Env.OutsideCurFrame at ho ⊢
    rw [← hcur]
    exact ho
  rw [Call.Env.iterate_outFrames_getElem?, hoff, Env.bindings_dropDeadHidden,
    List.getElem?_map] at hb
  obtain ⟨⟨b, v⟩, hsrc, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨S, w₀, hr₀, hx₀⟩ :=
    Value.p3nBack_slRemove_rtg_m237A (Value.dropDeadHidden_chain_tuD v) hrr hx
  refine hP3 d ⟨π.pos, S⟩ x' v ℓ α₀ α τ_p_0 τ_p w₀ (ho' S) ?_ hr₀ htr hx₀
  rw [Call.Env.iterate_outFrames_getElem?]
  exact hsrc

/-- The member lifetimes are those of the environment before the dead-hidden cleanup (same
    hidden lifetimes and anchors). -/
theorem Env.memLfts_dropDeadHidden_m237A (Γ : BC.LftCtx) (Ω : Env) :
    Env.memLfts_m210C Γ Ω.dropDeadHidden = Env.memLfts_m210C Γ Ω := by
  have hr : ∀ Z, Ω.dropDeadHidden.reach Z = Ω.reach Z := fun Z =>
    Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => by
        rwa [Env.anchors_dropDeadHidden] at hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => by
        rwa [Env.anchors_dropDeadHidden])
  simp only [Env.memLfts_m210C, Env.prot, Env.frz, hr]

/-- **The member fact across the dead-hidden cleanup.** -/
theorem Env.MembersUnexposed_m210C.dropDeadHidden_m237A {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.MembersUnexposed_m210C D Γ Ω) : Env.MembersUnexposed_m210C D Γ Ω.dropDeadHidden :=
  h.of_tracked (fun _ _ hP => hP.dropDeadHidden_m237A)
    (by rw [Env.memLfts_dropDeadHidden_m237A])

/-- **M2, to the End's exit**: the member fact at the End's entry gives it after the metadata End
    and the dead-hidden cleanup, in the walk's context `Γ.endLifetimes Α`
    (`Env.MembersUnexposed_m210C.endTarget_m229B`, then
    `Env.MembersUnexposed_m210C.dropDeadHidden_m237A`).
    Round m301B (docstring only): **conclusion false at crate KD5/KD8 under the current LLBCα
    choices** (`reports/bc3-wC-m296.md` cp. 4, `reports/bc3-wI-m299.md` cp. 3; the callee's member
    borrow arrives exposed in the caller's folded binding, `kd5_tracked_exposed`,
    `kd8_tracked_exposed`); reached only through the FALSE-at-use row
    `Env.P3DTransportOpen.outerSlotRobust` (deleted, round m430A); fix in progress: DR-F at the reveal (m299I).
    Round m306B (docstring only): DR-F at the reveal is now part of the simulation (`reveal_sim`,
    `Env.revealDrf_maxRun_m306B`) for the strict zero-cross class; at KD5 / KD8 the caller's
    Dead-Right-typed borrow is rewritten at the reveal, the slot is off the folded spines at the End
    and the arrival is unexposed (`Tests/M306BKD58Scratch.lean`: `kd5_drf_at_reveal`,
    `kd58_drf_fixed`), so those instances are no longer false; still false at KD7 (a crossed caller
    reservation with frozen hard initial lifetimes, not in the class; `reports/bc3-wB-m306.md`). -/
theorem Env.MembersUnexposed_m210C.endExit_m237A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hS : Env.EndRunSafe_m328B D Δ Γ Alpha Ω)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (h : Env.MembersUnexposed_m210C D Γ Ω) :
    Env.MembersUnexposed_m210C D (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
  (h.endTarget_m229B hinv hgroup hsteps hS hend).dropDeadHidden_m237A

end BorrowCheck.LLBCA

end
