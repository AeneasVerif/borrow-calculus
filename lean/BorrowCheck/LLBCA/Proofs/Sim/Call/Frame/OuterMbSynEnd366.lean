module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynEnd360
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynWalk360
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedWriteKit248
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ReachPersistEnd

@[expose] public section

/-! # `outer_mb_syn` across the End: value-level helpers (round m366A, restated round m402A)

Proof-only (`reports/bc3-wA-m366.md`, `reports/bc3-wA-m402.md`). Round m366A carried the stored
clause `Env.OuterMbSyn_m353I` from the End's entry to every state of the post-phase walk in a fixed
form with C2-FD's activated-content exemption. Round m402A (V1, exemption-free clause): the End run
is carried in the run form with the pending exemption (`Call/Frame/SynEndRun402.lean`,
`Env.endRunPlain_m402A`), the metadata End, the dead-hidden cleanup and the walk by the depth kit
(`Call/Frame/MbSynDepth372.lean`), where `Env.OuterMbSyn_m353I.walkState_m366A` now lives. This file
keeps the node-kind test and the value-level clause across the removal of one shared loan node.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- The node kinds that are mutable borrows. -/
def Value.isMb_m366A : Value → Bool
  | .mutBorrow .. => true
  | _ => false

/-- A node of another kind is no mutable borrow. -/
theorem Value.notMb_of_m366A {x : Value} (hx : x.isMb_m366A = false) :
    ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
  intro ℓ α₀ α τ_p_0 τ_p w he
  subst he
  simp [Value.isMb_m366A] at hx

/-- **The value-level clause across the removal of one shared loan node** (at the shifted path;
    round m402A: V1's two disjuncts). -/
theorem Value.mbSyn_slRemove_m366A {E : Env} {big small : Value} {g : Lifetime → Prop}
    (h : Value.SlRemoveTuD big small)
    (hb : ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), Read big P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (g α₀ → ¬ big.FoldedSpineAlong P ∨ big.InsideFoldedHidingChainAlong E P α₀) ∧
      (∀ a, α = some a → g a →
        ¬ big.FoldedSpineAlong P ∨ big.InsideFoldedHidingChainAlong E P a)) :
    ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), Read small P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (g α₀ → ¬ small.FoldedSpineAlong P ∨ small.InsideFoldedHidingChainAlong E P α₀) ∧
      (∀ a, α = some a → g a →
        ¬ small.FoldedSpineAlong P ∨ small.InsideFoldedHidingChainAlong E P a) := by
  obtain ⟨W, m, vis, ℓs, αs, hr, hw⟩ := h
  intro P ℓ α₀ α τ_p_0 τ_p w hm
  obtain ⟨P', hP, hc⟩ := PathElems.ShiftTuD.exists_tuD W P
  obtain ⟨n', hn', hk⟩ := Read.slFwd_tuD hr hw hm hP fun he he' => by
    obtain ⟨Y, hY, rfl⟩ := hc (he ▸ List.prefix_refl W)
    simp at he'
  have hbig : ∃ w', Read big P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
    rcases hk with rfl | ⟨Z, hZ, hwZ⟩
    · exact ⟨w, hn'⟩
    · obtain ⟨w', hw'⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
      rw [hw'] at hn'
      exact ⟨w', hn'⟩
  obtain ⟨w', hbig⟩ := hbig
  have h' := hb P' ℓ α₀ α τ_p_0 τ_p w' hbig
  refine ⟨fun hg => ?_, fun a ha hg => ?_⟩
  · rcases h'.1 hg with hns | hfc
    · exact .inl fun hs => hns (Value.FoldedSpineAlong.slFwd_tuD hr hw hs hP)
    · exact .inr (Value.InsideFoldedHidingChainAlong.slBack_tuD hr hw hfc hP)
  · rcases h'.2 a ha hg with hns | hfc
    · exact .inl fun hs => hns (Value.FoldedSpineAlong.slFwd_tuD hr hw hs hP)
    · exact .inr (Value.InsideFoldedHidingChainAlong.slBack_tuD hr hw hfc hP)

end BorrowCheck.LLBCA

end
