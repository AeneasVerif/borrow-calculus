module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19ViewKS395
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarry297
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedNotExposedSubst252

/-!
# The entries of the depth-0 view kill-steps at a call (round m395A)

`reports/bc3-wA-m395.md`. At the body's entry, for a set `F` of lifetimes fresh at the call from
which no anchor pair starts, the two depth-0 families read by `Call.CallerViewKS_m395A` are
vacuous: no borrow of the caller's frames has its view in `F` (`Env.AvoidsViewB`), and no hidden
lifetime is reached from `F` (`Env.reach_eq_empty_m395A`); the P3-NR premise of the reach-tracked
carry at the exempt family `L \ F` (depth `0`) is vacuous for the same reasons. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **No hidden lifetime is reached from a set no anchor pair starts from.** -/
theorem Env.reach_eq_empty_m395A {Ω : Env} {F : Finset Lifetime}
    (h : ∀ p ∈ Ω.anchors, p.1 ∉ F) : Ω.reach F = ∅ := by
  ext η
  simp only [Finset.notMem_empty, iff_false]
  intro hη
  obtain ⟨ζ, hζ, ht⟩ := Env.mem_reach.mp hη
  obtain ⟨b, hab, -⟩ := Relation.TransGen.head'_iff.mp ht
  exact h _ hab.1 hζ

/-- The lifetimes reached from `A` are reached from `A \ F` or from `F`. -/
theorem Env.reach_subset_sdiff_union_m395A (Ω : Env) (A F : Finset Lifetime) :
    Ω.reach A ⊆ Ω.reach (A \ F) ∪ Ω.reach F := by
  intro η hη
  obtain ⟨ζ, hζ, ht⟩ := Env.mem_reach.mp hη
  by_cases hF : ζ ∈ F
  · exact Finset.mem_union_right _ (Env.mem_reach.mpr ⟨ζ, hF, ht⟩)
  · exact Finset.mem_union_left _ (Env.mem_reach.mpr ⟨ζ, Finset.mem_sdiff.mpr ⟨hζ, hF⟩, ht⟩)

/-- **The reach-tracked clause family of no subject.** -/
theorem Env.RFormsX_m297A.of_empty_m395A {H : Finset Lifetime} {Θ : BC.LftCtx} {E : Env} :
    Env.RFormsX_m297A D Δ ∅ H Θ E := by
  intro x
  cases x with
  | none =>
      intro _ _ _ _ _ _ _ _ _ _ hP
      exact absurd hP.1 (Finset.notMem_empty _)
  | some y =>
      intro _ _ _ _ _ _ _ _ _ _ hP
      exact absurd hP.2 (Finset.notMem_empty _)

/-- **P3-NR at the exempt family `L \ F` (depth `0`), `L` deeper**, for a set `F` that the frames
    below the current one avoid (as hard heads and as views) and from which no hidden lifetime is
    reached. -/
theorem Env.trackedUnexposedR_fresh_m395A {L F : Finset Lifetime} {Ω : Env}
    (hreach : Ω.reach F = ∅)
    (hav : ∀ a ∈ F, Ω.outFrames.AvoidsHard a ∧ Ω.outFrames.AvoidsViewB a) :
    Env.TrackedUnexposedR_m210C D (fun _ => L) (fun k => if k = 0 then L \ F else L) Ω := by
  unfold Env.TrackedUnexposedR_m210C
  refine (Env.TrackedUnexposed.depth0_avoids (D := D) (L₀ := L ∪ Ω.reach L)
    (Φ := fun k => (if k = 0 then L \ F else L) ∪ Ω.reach (if k = 0 then L \ F else L))
    ?_).tracked_mono ?_
  · intro a ha hn
    simp only [if_true, Finset.mem_union, not_or] at hn
    apply hav
    rcases Finset.mem_union.mp ha with ha | ha
    · by_contra haF
      exact hn.1 (Finset.mem_sdiff.mpr ⟨ha, haF⟩)
    · rcases Finset.mem_union.mp (Env.reach_subset_sdiff_union_m395A Ω L F ha) with h | h
      · exact absurd h hn.2
      · rw [hreach] at h
        exact absurd h (Finset.notMem_empty _)
  · intro k a ha hn
    cases k with
    | zero =>
        simp only [if_true] at hn ⊢
        exact ⟨ha, hn⟩
    | succ k =>
        simp only [Nat.add_one_ne_zero, if_false] at hn
        exact absurd ha hn

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **Entry vacuity of the view-tracked clauses**: no borrow of the frames below the current one
    has a view they avoid. -/
theorem Env.CallerKillStepsV.of_avoidsView_m395A {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω : Env}
    (h : ∀ a ∈ F, Ω.outFrames.AvoidsViewB a) :
    Env.CallerKillStepsV D Δ (fun _ a => a ∈ F) Θ Ω := by
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr _ hout hF
  obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  rw [Env.bindings_eq_curFrame_append, List.getElem?_append_right hout] at hb
  have hmem : (b, root) ∈ Ω.outFrames.bindings := by
    rw [Env.outFrames_bindings]
    exact List.mem_of_getElem? hb
  exact absurd rfl ((h a hF) _ hmem π_b.projs _ hrd ℓ α₀ τ_p_0 τ_p w)

end BorrowCheck.LLBCA.Call

end
