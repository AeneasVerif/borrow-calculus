module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CarryR262

/-!
# The N half at a call's entry and return (round m262B)

- `Env.TrackedUnexposedR_m210C.callEntry_m262B`: P3-NR at a body's entry for the body's family
  (the caller's live set `Γ.live`, exempt `Γ.live` at depth `0` and `Φ k ∪ (Γ.frozen \ L)` one
  frame down), from P3-NR at the caller's family `(L, Φ)` and the caller's
  stored field `outer_unexposed` (the caller's live non-frozen lifetimes and the hidden lifetimes
  they reach); the anchor pairs are those of the caller.
- `Env.TrackedUnexposedR_m210C.callReturn_m262B`: P3-NR after the return, one frame up, from
  P3-NR at the body's final state, the anchor pairs only shrinking.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **P3-NR at a body's entry** (round m262B). -/
theorem Env.TrackedUnexposedR_m210C.callEntry_m262B {Γ : BC.LftCtx} {L : Finset Lifetime}
    {Φ : Nat → Finset Lifetime} {Ω Ω_args Ω_e : Env}
    (hcaller : Env.TrackedUnexposedR_m210C D (fun _ => L) Φ Ω)
    (hM : Env.MembersUnexposed_m210C D Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hargs_out : Ω_args.outFrames = Ω.outFrames) (he_out : Ω_e.outFrames = Ω_args)
    (hA : ∀ p, p ∈ Ω_e.anchors ↔ p ∈ Ω.anchors) :
    Env.TrackedUnexposedR_m210C D (fun _ => Γ.live)
      (fun k => if k = 0 then Γ.live else Φ (k - 1) ∪ (Γ.frozen \ L)) Ω_e := by
  have hfz : ∀ f ∈ Γ.frozen, f ∉ Ω.hidden := fun f hf hh => hhw.not_live f hh (Γ.frozenLive hf)
  have hlv : ∀ f ∈ Γ.live, f ∉ Ω.hidden := fun f hf hh => hhw.not_live f hh hf
  have h₀ := Env.TrackedUnexposed.combine_m262B hcaller hM
  unfold Env.TrackedUnexposedR_m210C
  simp only [Env.reach_congr_anchors_m262B hA]
  refine Env.TrackedUnexposed.callEntry h₀ hargs_out he_out (fun k a ha hn => ?_) ?_
  · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at ha hn
    refine ⟨?_, Finset.notMem_empty a⟩
    have hnΦ : a ∉ Φ k := fun hm =>
      hn (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    have hnR : ∀ Z, Z ⊆ Φ k ∪ (Γ.frozen \ L) → a ∉ Ω.reach Z := fun Z hZ hm =>
      hn (Finset.mem_union_right _ (Env.reach_mono hZ hm))
    rcases Finset.mem_union.mp ha with hl | hr
    · by_cases hf : a ∈ Γ.frozen
      · have haL : a ∈ L := Classical.byContradiction fun hnl =>
          hn (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hf, hnl⟩)))
        refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_left _ haL, fun hm => ?_⟩)
        rcases Finset.mem_union.mp hm with hm | hm
        · exact hnΦ hm
        · exact hnR _ Finset.subset_union_left hm
      · exact Finset.mem_union_right _
          (Env.memLfts_of_newTarget_m262B hhw.1 hfz hl hf (hlv a hl) .refl)
    · obtain ⟨l, hlL, hla⟩ := Env.mem_reach.mp hr
      by_cases hf : l ∈ Γ.frozen
      · have hlL' : l ∈ L := Classical.byContradiction fun hnl =>
          hnR {l} (Finset.singleton_subset_iff.mpr
            (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hf, hnl⟩)))
            (Env.mem_reach.mpr ⟨l, Finset.mem_singleton_self l, hla⟩)
        refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_right _ (Env.mem_reach.mpr ⟨l, hlL', hla⟩), fun hm => ?_⟩)
        rcases Finset.mem_union.mp hm with hm | hm
        · exact hnΦ hm
        · exact hnR _ Finset.subset_union_left hm
      · exact Finset.mem_union_right _
          (Env.memLfts_of_newTarget_m262B hhw.1 hfz hlL hf (hlv l hlL) hla.to_reflTransGen)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ htr
    simp only [if_true] at htr
    rcases htr with ⟨h₁, h₂⟩ | ⟨_, -, h₁, h₂⟩
    · exact absurd h₁ h₂
    · exact absurd h₁ h₂

/-- **P3-NR after a call's return** (round m262B): the frames below the caller's current one are
    those of the body one frame down; a lifetime tracked there at `(L, Φ)` is tracked by the
    body's family `B` one frame down (anchor paths of the target are paths of the body's state,
    whose anchor pairs have unique predecessors). -/
theorem Env.TrackedUnexposedR_m210C.callReturn_m262B {B : Finset Lifetime}
    {L Φ Φ_b : Nat → Finset Lifetime} {Ω_b Ω_f : Env}
    (hbody : Env.TrackedUnexposedR_m210C D (fun _ => B) Φ_b Ω_b)
    (hfin : Ω_f.outFrames = Ω_b.outFrames.outFrames)
    (hanc : ∀ p ∈ Ω_f.anchors, p ∈ Ω_b.anchors) (hnd : Ω_b.hidden.Nodup)
    (hroot : ∀ a ∈ B, a ∉ Ω_b.hidden) (hΦroot : ∀ k, ∀ a ∈ Φ_b (k + 1), a ∉ Ω_b.hidden)
    (hLB : ∀ k, L k ⊆ B)
    (hshift : ∀ k a, a ∈ L k → a ∈ Φ_b (k + 1) → a ∈ Φ k) :
    Env.TrackedUnexposedR_m210C D L Φ Ω_f := by
  refine (hbody.outFrames.of_outFrames_eq hfin).tracked_mono fun k a ha hn => ?_
  have hnΦ : a ∉ Φ k := fun hm => hn (Finset.mem_union_left _ hm)
  rcases Finset.mem_union.mp ha with hl | hr
  · refine ⟨Finset.mem_union_left _ (hLB k hl), fun hm => ?_⟩
    rcases Finset.mem_union.mp hm with hm | hm
    · exact hnΦ (hshift k a hl hm)
    · exact hroot a (hLB k hl) (List.mem_toFinset.mp (Env.reach_subset_hidden Ω_b _ hm))
  · obtain ⟨l, hlL, hla⟩ := Env.mem_reach.mp hr
    have hla_b : Relation.TransGen (Env.AnchorStep Ω_b) l a :=
      Relation.TransGen.mono (fun _ _ h => Env.anchorStep_iff.mpr (hanc _ h.1)) _ _ hla
    have hah : a ∈ Ω_b.hidden := by
      cases hla_b with
      | single h => exact h.2
      | tail _ h => exact h.2
    refine ⟨Finset.mem_union_right _ (Env.mem_reach.mpr ⟨l, hLB k hlL, hla_b⟩), fun hm => ?_⟩
    rcases Finset.mem_union.mp hm with hm | hm
    · exact hΦroot k a hm hah
    · obtain ⟨f, hf, hfa⟩ := Env.mem_reach.mp hm
      have he := Env.anchorRoot_unique_m262B hnd hla_b.to_reflTransGen hfa.to_reflTransGen
        (hroot l (hLB k hlL)) (hΦroot k f hf)
      subst he
      exact hn (Finset.mem_union_right _
        (Env.mem_reach.mpr ⟨l, hshift k l hlL hf, hla⟩))

/-- The anchor pairs depend on the folds only. -/
theorem Env.anchors_iff_of_folds_m262B {Ω Ω' : Env} (hf : ∀ f, f ∈ Ω'.folds ↔ f ∈ Ω.folds) :
    ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p =>
  ⟨Call.Env.anchors_mem_of_folds (fun f h => (hf f).mp h) p,
    Call.Env.anchors_mem_of_folds (fun f h => (hf f).mpr h) p⟩

end BorrowCheck.LLBCA

end
