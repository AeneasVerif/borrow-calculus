module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersUnexposed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterUnexposedCollapse
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealPayload

/-!
# The N half of the caller carries, reach-closed (round m262B, R5 of `reports/bc3-wI-m238.md`)

The carries of a call body (`Call.OutcomeCarry`, `Call.PreparedReorgFrameResult`) carry P3-X for
the kill carry; the caller's stored conjunct `outer_unexposed` at the return needs P3-N, closed
under the anchor reach of the current state (`Env.TrackedUnexposedR_m210C`): the caller's member
set contains the hidden lifetimes reached from its live ones, which the callee changes by hides,
reveals and Ends (m238 A-HIDE). This file:
- the N half `Env.NCarryR_m262B D F Ω Ω'`: P3-NR transported from `Ω` to `Ω'` for every constant
  family `L ⊆ F` and every exempt family `Φ` below it (the exempt family is free: the return reads
  the carry at `Φ = fun _ => Γ.frozen` whatever the body's P3-X family was);
- the R-lift of a family-agnostic P3-N transport (`Env.TrackedUnexposedR_m210C.of_step_m262B`):
  a lifetime newly tracked at the target is tracked at the source or a member lifetime of the
  source (the source's stored field); `Env.reachTrack_m262B` gives that condition when the anchor
  pairs of the target are those of the source or new pairs onto member lifetimes (a hide), with
  unique anchor predecessors (`Env.anchors_pred_unique_m159D`);
- `Env.NCarryR_m262B.of_step_m262B`: the N half of one step from the source's invariant pieces.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m262B): **the N half of the caller carries**: P3-NR
    (`Env.TrackedUnexposedR_m210C`) from `Ω` to `Ω'`, for every constant family `L ⊆ F` and every
    exempt family `Φ` below `L`. -/
def Env.NCarryR_m262B (D : BC.DeclCtx) (F : Finset Lifetime) (Ω Ω' : Env) : Prop :=
  ∀ L : Finset Lifetime, L ⊆ F → ∀ Φ : Nat → Finset Lifetime, (∀ k, Φ k ⊆ L) →
    Env.TrackedUnexposedR_m210C D (fun _ => L) Φ Ω →
    Env.TrackedUnexposedR_m210C D (fun _ => L) Φ Ω'

theorem Env.NCarryR_m262B.refl (F : Finset Lifetime) (Ω : Env) : Env.NCarryR_m262B D F Ω Ω :=
  fun _ _ _ _ h => h

theorem Env.NCarryR_m262B.trans {F : Finset Lifetime} {Ω Ω₁ Ω₂ : Env}
    (h₁ : Env.NCarryR_m262B D F Ω Ω₁) (h₂ : Env.NCarryR_m262B D F Ω₁ Ω₂) :
    Env.NCarryR_m262B D F Ω Ω₂ :=
  fun L hL Φ hΦ h => h₂ L hL Φ hΦ (h₁ L hL Φ hΦ h)

theorem Env.NCarryR_m262B.mono {F F' : Finset Lifetime} {Ω Ω' : Env}
    (h : Env.NCarryR_m262B D F Ω Ω') (hF : F' ⊆ F) : Env.NCarryR_m262B D F' Ω Ω' :=
  fun L hL => h L (hL.trans hF)

theorem Env.NCarryR_m262B.of_eq {F : Finset Lifetime} {Ω Ω' : Env} (h : Ω' = Ω) :
    Env.NCarryR_m262B D F Ω Ω' := by
  subst h
  exact Env.NCarryR_m262B.refl F Ω'

/-! ### The R-lift of a family-agnostic transport -/

/-- P3-N at the tracked lifetimes of a family, and at the member lifetimes. -/
theorem Env.TrackedUnexposed.combine_m262B {L Φ : Nat → Finset Lifetime} {Γ : BC.LftCtx}
    {Ω : Env} (h : Env.TrackedUnexposed D L Φ Ω) (hM : Env.MembersUnexposed_m210C D Γ Ω) :
    Env.TrackedUnexposed D (fun k => (L k \ Φ k) ∪ Env.memLfts_m210C Γ Ω) (fun _ => ∅) Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
  rcases htr with ⟨h₀, -⟩ | ⟨a, ha, h₁, -⟩
  · rcases Finset.mem_union.mp h₀ with h₀ | h₀
    · obtain ⟨h₀₁, h₀₂⟩ := Finset.mem_sdiff.mp h₀
      exact h k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr (.inl ⟨h₀₁, h₀₂⟩)
    · exact hM.atDepth_m244B ho hb hr (.inl h₀)
  · rcases Finset.mem_union.mp h₁ with h₁ | h₁
    · obtain ⟨h₁₁, h₁₂⟩ := Finset.mem_sdiff.mp h₁
      exact h k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr (.inr ⟨a, ha, h₁₁, h₁₂⟩)
    · exact hM.atDepth_m244B ho hb hr (.inr ⟨a, ha, h₁⟩)

/-- **The R-lift of a family-agnostic P3-N transport**: every lifetime tracked by the reach-closed
    family at the target is tracked at the source, or is a member lifetime of the source (whose
    stored field `hM` covers it). -/
theorem Env.TrackedUnexposedR_m210C.of_step_m262B {Γ : BC.LftCtx} {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} (h : Env.TrackedUnexposedR_m210C D L Φ Ω)
    (hM : Env.MembersUnexposed_m210C D Γ Ω)
    (hstep : ∀ L Φ : Nat → Finset Lifetime, Env.TrackedUnexposed D L Φ Ω →
      Env.TrackedUnexposed D L Φ Ω')
    (hR : ∀ k a, a ∈ L k ∪ Ω'.reach (L k) → a ∉ Φ k ∪ Ω'.reach (Φ k) →
      (a ∈ L k ∪ Ω.reach (L k) ∧ a ∉ Φ k ∪ Ω.reach (Φ k)) ∨ a ∈ Env.memLfts_m210C Γ Ω) :
    Env.TrackedUnexposedR_m210C D L Φ Ω' := by
  refine (hstep _ _ (Env.TrackedUnexposed.combine_m262B h hM)).tracked_mono
    fun k a ha hn => ⟨?_, Finset.notMem_empty a⟩
  rcases hR k a ha hn with ⟨h₁, h₂⟩ | hm
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h₁, h₂⟩)
  · exact Finset.mem_union_right _ hm

/-! ### The anchor condition -/

/-- A transitive anchor path ends at a hidden lifetime with a predecessor. -/
theorem Env.transGen_anchorStep_last_m262B {Ω : Env} {x y : Lifetime}
    (h : Relation.TransGen (Env.AnchorStep Ω) x y) : ∃ z, (z, y) ∈ Ω.anchors := by
  cases h with
  | single h => exact ⟨_, h.1⟩
  | tail _ h => exact ⟨_, h.1⟩

/-- An anchor path of the target is an anchor path of the source, or ends with a path of the
    source from a new target `γ ∈ G`. -/
theorem Env.transGen_anchorStep_split_m262B {Ω Ω' : Env} {G : Finset Lifetime}
    (hsub : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors ∨ p.2 ∈ G) {x y : Lifetime}
    (h : Relation.TransGen (Env.AnchorStep Ω') x y) :
    Relation.TransGen (Env.AnchorStep Ω) x y ∨
      ∃ γ ∈ G, Relation.ReflTransGen (Env.AnchorStep Ω) γ y := by
  induction h with
  | single hs =>
      rcases hsub _ hs.1 with hp | hp
      · exact .inl (.single (Env.anchorStep_iff.mpr hp))
      · exact .inr ⟨_, hp, .refl⟩
  | tail _ hs ih =>
      rcases hsub _ hs.1 with hp | hp
      · rcases ih with ih | ⟨γ, hγ, ih⟩
        · exact .inl (ih.tail (Env.anchorStep_iff.mpr hp))
        · exact .inr ⟨γ, hγ, ih.tail (Env.anchorStep_iff.mpr hp)⟩
      · exact .inr ⟨_, hp, .refl⟩

/-- The anchor steps of a state with distinct hidden lifetimes have unique predecessors. -/
theorem Env.anchorStep_unique_m262B {Ω : Env} (hnd : Ω.hidden.Nodup) :
    ∀ a b c, Env.AnchorStep Ω a c → Env.AnchorStep Ω b c → a = b :=
  fun _ _ _ ha hb => Env.anchors_pred_unique_m159D hnd ha.1 hb.1

/-- Two anchor paths of the source to the same lifetime, from lifetimes with no predecessor,
    start at the same lifetime. -/
theorem Env.anchorRoot_unique_m262B {Ω : Env} (hnd : Ω.hidden.Nodup) {x y c : Lifetime}
    (hx : Relation.ReflTransGen (Env.AnchorStep Ω) x c)
    (hy : Relation.ReflTransGen (Env.AnchorStep Ω) y c)
    (hxr : x ∉ Ω.hidden) (hyr : y ∉ Ω.hidden) : x = y := by
  rcases Relation.reflTransGen_linear_m159D (Env.anchorStep_unique_m262B hnd) hx hy with h | h
  · rcases Relation.ReflTransGen.cases_tail h with he | ⟨d, -, hd⟩
    · exact he.symm
    · exact absurd hd.2 hyr
  · rcases Relation.ReflTransGen.cases_tail h with he | ⟨d, -, hd⟩
    · exact he
    · exact absurd hd.2 hxr

/-- The lifetimes reached from a new target `γ` of a hide (live, not frozen, not hidden at the
    source) are member lifetimes of the source. -/
theorem Env.memLfts_of_newTarget_m262B {Γ : BC.LftCtx} {Ω : Env} (hnd : Ω.hidden.Nodup)
    (hfz : ∀ f ∈ Γ.frozen, f ∉ Ω.hidden) {γ a : Lifetime} (hγl : γ ∈ Γ.live)
    (hγf : γ ∉ Γ.frozen) (hγh : γ ∉ Ω.hidden)
    (h : Relation.ReflTransGen (Env.AnchorStep Ω) γ a) : a ∈ Env.memLfts_m210C Γ Ω := by
  refine Finset.mem_sdiff.mpr ⟨?_, fun hm => ?_⟩
  · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨b, hb, hba⟩
    · exact Finset.mem_union_left _ hγl
    · exact Finset.mem_union_right _
        (Env.mem_reach.mpr ⟨γ, hγl, Relation.TransGen.head' hb hba⟩)
  · rcases Finset.mem_union.mp hm with hf | hf
    · rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨b, -, hb⟩
      · exact hγf hf
      · exact hfz a hf hb.2
    · obtain ⟨f, hfm, hfa⟩ := Env.mem_reach.mp hf
      have he := Env.anchorRoot_unique_m262B hnd h hfa.to_reflTransGen hγh (hfz f hfm)
      subst he
      exact hγf hfm

/-- **The anchor condition of the R-lift** (one depth): the anchor pairs of the target are those
    of the source or new pairs onto lifetimes of `G` (live, not frozen, not hidden at the source);
    the anchor pairs of the source have unique predecessors; the family's lifetimes are not hidden
    at the source. A lifetime tracked at the target is tracked at the source or a
    member lifetime of the source. -/
theorem Env.reachTrack_m262B {Γ : BC.LftCtx} {Ω Ω' : Env} {G L Φ : Finset Lifetime}
    (hnd : Ω.hidden.Nodup) (hsub : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors ∨ p.2 ∈ G)
    (hG : ∀ γ ∈ G, γ ∈ Γ.live ∧ γ ∉ Γ.frozen ∧ γ ∉ Ω.hidden)
    (hfz : ∀ f ∈ Γ.frozen, f ∉ Ω.hidden)
    (hroot : ∀ a, a ∈ L ∨ a ∈ Φ → a ∉ Ω.hidden)
    {a : Lifetime} (ha : a ∈ L ∪ Ω'.reach L) (hn : a ∉ Φ ∪ Ω'.reach Φ) :
    (a ∈ L ∪ Ω.reach L ∧ a ∉ Φ ∪ Ω.reach Φ) ∨ a ∈ Env.memLfts_m210C Γ Ω := by
  have hnΦ : a ∉ Φ := fun h => hn (Finset.mem_union_left _ h)
  rcases Finset.mem_union.mp ha with haL | haR
  · refine .inl ⟨Finset.mem_union_left _ haL, fun hm => ?_⟩
    rcases Finset.mem_union.mp hm with hm | hm
    · exact hnΦ hm
    · exact hroot a (.inl haL) (List.mem_toFinset.mp (Env.reach_subset_hidden Ω Φ hm))
  · obtain ⟨l, hl, hla⟩ := Env.mem_reach.mp haR
    rcases Env.transGen_anchorStep_split_m262B hsub hla with hla₀ | ⟨γ, hγ, hγa⟩
    · refine .inl ⟨Finset.mem_union_right _ (Env.mem_reach.mpr ⟨l, hl, hla₀⟩), fun hm => ?_⟩
      rcases Finset.mem_union.mp hm with hm | hm
      · exact hnΦ hm
      · obtain ⟨f, hf, hfa⟩ := Env.mem_reach.mp hm
        have he := Env.anchorRoot_unique_m262B hnd hla₀.to_reflTransGen hfa.to_reflTransGen
          (hroot l (.inl hl)) (hroot f (.inr hf))
        subst he
        exact hn (Finset.mem_union_right _ (Env.mem_reach.mpr ⟨l, hf, hla⟩))
    · obtain ⟨hγl, hγf, hγh⟩ := hG γ hγ
      exact .inr (Env.memLfts_of_newTarget_m262B hnd hfz hγl hγf hγh hγa)

/-- **The N half of one step** (round m262B): a family-agnostic P3-N transport, the source's stored
    field `outer_unexposed` and `hidden_wf`, and anchor pairs of the target that are those of the
    source or new pairs onto lifetimes of `G` (live and not frozen in `Γ`, not hidden at the
    source). -/
theorem Env.NCarryR_m262B.of_step_m262B {Γ : BC.LftCtx} {F G : Finset Lifetime} {Ω Ω' : Env}
    (hF : F ⊆ Γ.frozen) (hM : Env.MembersUnexposed_m210C D Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hstep : ∀ L Φ : Nat → Finset Lifetime, Env.TrackedUnexposed D L Φ Ω →
      Env.TrackedUnexposed D L Φ Ω')
    (hsub : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors ∨ p.2 ∈ G)
    (hG : ∀ γ ∈ G, γ ∈ Γ.live ∧ γ ∉ Γ.frozen ∧ γ ∉ Ω.hidden) :
    Env.NCarryR_m262B D F Ω Ω' := by
  have hfz : ∀ f ∈ Γ.frozen, f ∉ Ω.hidden := fun f hf hh =>
    hhw.not_live f hh (Γ.frozenLive hf)
  intro L hL Φ hΦ h
  refine h.of_step_m262B hM hstep fun k a ha hn => Env.reachTrack_m262B hhw.1 hsub hG hfz
    (fun b hb => ?_) ha hn
  rcases hb with hb | hb
  · exact hfz b (hF (hL hb))
  · exact hfz b (hF (hL (hΦ k hb)))

/-- `Env.NCarryR_m262B.of_step_m262B` with the anchor pairs of the target among those of the
    source. -/
theorem Env.NCarryR_m262B.of_anchorsSub_m262B {Γ : BC.LftCtx} {F : Finset Lifetime} {Ω Ω' : Env}
    (hF : F ⊆ Γ.frozen) (hM : Env.MembersUnexposed_m210C D Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hstep : ∀ L Φ : Nat → Finset Lifetime, Env.TrackedUnexposed D L Φ Ω →
      Env.TrackedUnexposed D L Φ Ω')
    (hsub : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) :
    Env.NCarryR_m262B D F Ω Ω' :=
  Env.NCarryR_m262B.of_step_m262B (G := ∅) hF hM hhw hstep (fun p hp => .inl (hsub p hp))
    fun _ h => absurd h (Finset.notMem_empty _)

/-- The reach depends on the anchor pairs only. -/
theorem Env.reach_congr_anchors_m262B {Ω Ω' : Env} (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (Z : Finset Lifetime) : Ω'.reach Z = Ω.reach Z :=
  Finset.Subset.antisymm (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
    (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)

/-- **The N half of a step keeping the anchor pairs**: no invariant needed. -/
theorem Env.NCarryR_m262B.of_anchorsEq_m262B {F : Finset Lifetime} {Ω Ω' : Env}
    (hstep : ∀ L Φ : Nat → Finset Lifetime, Env.TrackedUnexposed D L Φ Ω →
      Env.TrackedUnexposed D L Φ Ω')
    (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) : Env.NCarryR_m262B D F Ω Ω' := by
  intro L _ Φ _ h
  have h' := hstep _ _ h
  unfold Env.TrackedUnexposedR_m210C
  simp only [Env.reach_congr_anchors_m262B hA]
  exact h'

/-- **The anchor pairs of a state with distinct hidden lifetimes, keeping the folds of the source
    and with fewer hidden lifetimes, are among those of the source.** -/
theorem Env.anchors_sub_of_folds_m262B {Ω Ω' : Env} (hnd : Ω'.hidden.Nodup)
    (hf : ∀ f ∈ Ω.folds, f ∈ Ω'.folds) (hh : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) :
    ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors := by
  rintro ⟨z, y⟩ hp
  obtain ⟨ηs, hft, hy⟩ := Env.mem_anchors.mp hp
  have hy' : y ∈ Ω.hidden := hh y (by
    rw [Env.hidden_eq_folds]
    exact List.mem_flatMap.mpr ⟨_, hft, hy⟩)
  rw [Env.hidden_eq_folds] at hy'
  obtain ⟨fs, hfs, hyfs⟩ := List.mem_flatMap.mp hy'
  have hfs' := hf fs hfs
  rw [Env.hidden_eq_folds, List.nodup_flatMap] at hnd
  by_cases hne : (ηs, some z) = fs
  · subst hne
    exact Env.mem_anchors.mpr ⟨ηs, hfs, hy⟩
  · have : Std.Symm (Function.onFun List.Disjoint fun f : List Lifetime × Option Lifetime => f.1) :=
      ⟨fun _ _ h => List.disjoint_comm.mp h⟩
    exact absurd hyfs (List.disjoint_left.mp (hnd.2.forall hft hfs' hne) hy)

end BorrowCheck.LLBCA

end
