module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.FrzMono
public import BorrowCheck.LLBCA.Proofs.Frozen

/-!
# `outer_unexposed` across a step keeping the frames below the current one (round m244B)

Low in the import graph (it imports `Environment/Invariant.lean` only), so that the producers of
`Env.SimInvariant` that leave the outer frames unchanged (m238I's R2: assignments, operands,
rvalues, pushes of held values, …) can supply the field `outerUnexposed` without the temporary
row `outerUnexposed_m238I` (deleted round m268B):
- `Env.TrackedUnexposed.of_outFrames_eq_m244B` (P3-N reads the frames below the current one only;
  the twin of `Env.TrackedUnexposed.of_outFrames_eq`, `Call/Frame/TrackedNotExposed.lean`, here
  without its imports);
- `Env.memLfts_m210C_subset_m244B` (the member lifetimes do not grow when the live set does not
  grow, the frozen set does not shrink, and the anchor pairs are the same);
- `Env.MembersUnexposed_m210C.of_outFrames_m244B` (m238I's `of_outFrames_m238I`, low) and its
  instance `Env.MembersUnexposed_m210C.of_outFrames_anchors_m244B`;
- pushing a held value that hides no lifetime (`Env.MembersUnexposed_m210C.pushNoHidden_m244B`);
- a context whose live lifetimes are all frozen (`of_live_frozen_m238I`, `freeze_m238I`: the
  entry of a call body, m238I).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- A binding outside the current frame of `Ω` is the binding of `Ω.outFrames` shifted by the
    length of the current frame. -/
theorem Env.getElem?_outside_m244B {Ω : Env} {i : Nat} (h : Ω.curFrame.bindings.length ≤ i) :
    Ω.bindings[i]? = Ω.outFrames.bindings[i - Ω.curFrame.bindings.length]? := by
  rw [Env.outFrames_bindings, Env.bindings_eq_curFrame_append Ω, List.getElem?_append_right h]

/-- **P3-N depends only on the frames below the current one** (round m244B; low twin of
    `Env.TrackedUnexposed.of_outFrames_eq`). -/
theorem Env.TrackedUnexposed.of_outFrames_eq_m244B {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (h : Env.TrackedUnexposed D L Φ Ω) (hout : Ω'.outFrames = Ω.outFrames) :
    Env.TrackedUnexposed D L Φ Ω' := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
  cases k with
  | zero =>
      simp only [Function.iterate_zero, id] at ho hb
      have hge : Ω'.curFrame.bindings.length ≤ π.pos := ho
      rw [Env.getElem?_outside_m244B hge, hout] at hb
      have hge₀ : Ω.curFrame.bindings.length ≤
          π.pos - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length :=
        Nat.le_add_left _ _
      have hb₀ := Env.getElem?_outside_m244B hge₀
      rw [Nat.add_sub_cancel, hb] at hb₀
      exact h 0 ⟨π.pos - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length, π.projs⟩
        x root ℓ α₀ α τ_p_0 τ_p w hge₀ hb₀ hr htr
  | succ k =>
      rw [Function.iterate_succ_apply, hout] at ho hb
      exact h (k + 1) π x root ℓ α₀ α τ_p_0 τ_p w
        (by rw [Function.iterate_succ_apply]; exact ho)
        (by rw [Function.iterate_succ_apply]; exact hb) hr htr

/-- **The member lifetimes do not grow** when the live set does not grow, the frozen set does not
    shrink, and the anchor pairs are the same (round m244B). -/
theorem Env.memLfts_m210C_subset_m244B {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (hl : Γ'.live ⊆ Γ.live) (hf : Γ.frozen ⊆ Γ'.frozen)
    (ha : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.memLfts_m210C Γ' Ω' ⊆ Env.memLfts_m210C Γ Ω := by
  intro a hm
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hm
  refine Finset.mem_sdiff.mpr ⟨?_, fun h₃ => h₂ ?_⟩
  · rcases Finset.mem_union.mp h₁ with h | h
    · exact Finset.mem_union_left _ (hl h)
    · exact Finset.mem_union_right _
        (Env.reach_mono_of_anchors hl (fun p hp => (ha p).mp hp) h)
  · rcases Finset.mem_union.mp h₃ with h | h
    · exact Finset.mem_union_left _ (hf h)
    · exact Finset.mem_union_right _
        (Env.reach_mono_of_anchors hf (fun p hp => (ha p).mpr hp) h)

/-- **The member lifetimes do not grow across a hide** (round m248B; Reorg-Fold, Forget-MB):
    the live set does not grow, the frozen set does not shrink, and the only new anchor pairs are
    `(β, γ)` with `γ ∈ H`, a set of lifetimes live before the step (the lifetimes it hides). -/
theorem Env.memLfts_m210C_subset_hide_m248B {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    {H : List Lifetime} {β : Lifetime}
    (hl : Γ'.live ⊆ Γ.live) (hf : Γ.frozen ⊆ Γ'.frozen)
    (hA : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors ∨ (q.1 = β ∧ q.2 ∈ H))
    (hH : ∀ γ ∈ H, γ ∈ Γ.live) :
    Env.memLfts_m210C Γ' Ω' ⊆ Env.memLfts_m210C Γ Ω := by
  intro b hm
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hm
  refine Finset.mem_sdiff.mpr ⟨?_, fun h₃ => h₂ ?_⟩
  · rcases Finset.mem_union.mp h₁ with h | h
    · exact Finset.mem_union_left _ (hl h)
    · obtain ⟨s₀, hs, ht⟩ := Env.mem_reach.mp h
      have key : ∀ t, Relation.TransGen (Env.AnchorStep Ω') s₀ t → t ∈ H ∨
          ∃ ζ ∈ Γ.live, Relation.TransGen (Env.AnchorStep Ω) ζ t := by
        intro t ht
        induction ht with
        | single hst =>
            rcases (hA _).mp (Env.anchorStep_iff.mp hst) with hq | ⟨-, hq⟩
            · exact .inr ⟨s₀, hl hs, .single (Env.anchorStep_iff.mpr hq)⟩
            · exact .inl hq
        | tail _ hst ih =>
            rcases (hA _).mp (Env.anchorStep_iff.mp hst) with hq | ⟨-, hq⟩
            · rcases ih with hmH | ⟨ζ, hζ, hr'⟩
              · exact .inr ⟨_, hH _ hmH, .single (Env.anchorStep_iff.mpr hq)⟩
              · exact .inr ⟨ζ, hζ, hr'.tail (Env.anchorStep_iff.mpr hq)⟩
            · exact .inl hq
      rcases key _ ht with hmH | ⟨ζ, hζ, hr'⟩
      · exact Finset.mem_union_left _ (hH _ hmH)
      · exact Finset.mem_union_right _ (Env.mem_reach.mpr ⟨ζ, hζ, hr'⟩)
  · rcases Finset.mem_union.mp h₃ with h | h
    · exact Finset.mem_union_left _ (hf h)
    · exact Finset.mem_union_right _
        (Env.reach_mono_of_anchors hf (fun p hp => (hA p).mpr (.inl hp)) h)

/-- **A step keeping the frames below the current one** keeps the stored form when the member
    lifetimes do not grow (m238I's `Env.MembersUnexposed_m210C.of_outFrames_m238I`, low). -/
theorem Env.MembersUnexposed_m210C.of_outFrames_m244B {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.MembersUnexposed_m210C D Γ Ω) (hout : Ω'.outFrames = Ω.outFrames)
    (hM : Env.memLfts_m210C Γ' Ω' ⊆ Env.memLfts_m210C Γ Ω) :
    Env.MembersUnexposed_m210C D Γ' Ω' := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
  refine (Env.TrackedUnexposed.of_outFrames_eq_m244B (L := Env.famAt0_m210C
    (Env.memLfts_m210C Γ Ω)) (Φ := fun _ => ∅) h hout) k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ?_
  simp only [Env.famAt0_m210C] at htr ⊢
  by_cases hk : k = 0
  · simp only [hk, if_true] at htr ⊢
    rcases htr with ⟨h₀, h₀'⟩ | ⟨a, ha, h₁, h₁'⟩
    · exact .inl ⟨hM h₀, h₀'⟩
    · exact .inr ⟨a, ha, hM h₁, h₁'⟩
  · simp only [hk, if_false, Finset.notMem_empty, false_and, and_false, exists_false,
      or_false] at htr

/-- `Env.MembersUnexposed_m210C.of_outFrames_m244B` with the member lifetimes compared by the
    contexts and the anchor pairs. -/
theorem Env.MembersUnexposed_m210C.of_outFrames_anchors_m244B {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.MembersUnexposed_m210C D Γ Ω) (hout : Ω'.outFrames = Ω.outFrames)
    (hl : Γ'.live ⊆ Γ.live) (hf : Γ.frozen ⊆ Γ'.frozen)
    (ha : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.MembersUnexposed_m210C D Γ' Ω' :=
  h.of_outFrames_m244B hout (Env.memLfts_m210C_subset_m244B hl hf ha)

/-- **`outer_unexposed` after pushing a held value hiding no lifetime** (round m244B; literals,
    copies): the frames below the current one and the anchor pairs are unchanged. -/
theorem Env.MembersUnexposed_m210C.pushNoHidden_m244B {Γ : BC.LftCtx} {held : List Value}
    {Ω : Env} {u : Value} (h : Env.MembersUnexposed_m210C D Γ (Env.consAnonList held Ω))
    (hu : u.hidden = []) :
    Env.MembersUnexposed_m210C D Γ (Env.consAnonList (u :: held) Ω) :=
  h.of_outFrames_anchors_m244B
    (by rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]) subset_rfl subset_rfl
    fun p => by
      rw [Env.anchors_consAnonList, Env.anchors_consAnonList, List.flatMap_cons,
        Value.anchorList_eq_nil_of_hidden hu, List.nil_append]

/-- **`outer_unexposed` across a step that only shrinks the region outside the current frame**
    (round m248B; e.g. `popFrame`): every binding outside the target's current frame is outside
    the source's, at the same position, with the same binder and value. -/
theorem Env.MembersUnexposed_m210C.of_outerSub_m248B {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.MembersUnexposed_m210C D Γ Ω)
    (hs : ∀ j, Ω'.curFrame.bindings.length ≤ j →
      Ω.curFrame.bindings.length ≤ j ∧ Ω'.bindings[j]? = Ω.bindings[j]?)
    (hM : Env.memLfts_m210C Γ' Ω' ⊆ Env.memLfts_m210C Γ Ω) :
    Env.MembersUnexposed_m210C D Γ' Ω' := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
  simp only [Env.famAt0_m210C] at htr
  by_cases hk : k = 0
  · subst hk
    simp only [Function.iterate_zero, id] at ho hb
    simp only [if_true] at htr
    obtain ⟨ho₀, hb₀⟩ := hs π.pos ho
    refine h 0 π x root ℓ α₀ α τ_p_0 τ_p w ho₀ (by
      simp only [Function.iterate_zero, id]
      rw [← hb₀]; exact hb) hr ?_
    simp only [Env.famAt0_m210C, if_true]
    rcases htr with ⟨h₀, h₀'⟩ | ⟨a, ha, h₁, h₁'⟩
    · exact .inl ⟨hM h₀, h₀'⟩
    · exact .inr ⟨a, ha, hM h₁, h₁'⟩
  · simp only [hk, if_false, Finset.notMem_empty, false_and, and_false, exists_false,
      or_false] at htr

/-- **`outer_unexposed` across a step keeping the outer bindings** (round m248B; the hypotheses
    of `Env.SimInvariant.outerSame_m197A`): the current frame keeps its length, every binding
    outside it is kept, and the anchor pairs are kept. -/
theorem Env.SimInvariant.outerUnexposed_outerSame_m248B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.MembersUnexposed_m210C D Γ (Env.consAnonList [] Ω') := by
  have h : Env.MembersUnexposed_m210C D Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerUnexposed
  simpa only [Env.consAnonList_nil] using
    h.of_outerSub_m248B (fun j hj => ⟨hcur ▸ hj, hout j (hcur ▸ hj)⟩)
      (Env.memLfts_m210C_subset_m244B subset_rfl subset_rfl hA)

/-- **`outer_unexposed` across a change of the lifetime context alone** (round m248B): enough
    that a lifetime valid in `Env.hctx Γ Ω` (the lifetimes a borrow of `Ω` carries) and a member
    lifetime for `Γ'` is one for `Γ`. -/
theorem Env.MembersUnexposed_m210C.of_ctx_m248B {Γ Γ' : BC.LftCtx} {Ω : Env}
    (h : Env.MembersUnexposed_m210C D Γ Ω) (hval : Env.AllValidLifetimes Γ Ω)
    (hM : ∀ b, b ∈ (Env.hctx Γ Ω).live → b ∈ Env.memLfts_m210C Γ' Ω →
      b ∈ Env.memLfts_m210C Γ Ω) :
    Env.MembersUnexposed_m210C D Γ' Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
  simp only [Env.famAt0_m210C] at htr
  by_cases hk : k = 0
  · subst hk
    have hb₀ : Ω.bindings[π.pos]? = some (.named x, root) := hb
    have hlb := (hval _ (List.mem_of_getElem? hb₀)).read hr
    refine h 0 π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ?_
    simp only [Env.famAt0_m210C, if_true] at htr ⊢
    rcases htr with ⟨h₀, -⟩ | ⟨a, rfl, h₁, -⟩
    · exact .inl ⟨hM _ hlb.1 h₀, Finset.notMem_empty _⟩
    · exact .inr ⟨a, rfl, hM _ (BC.LftValid_some.mp hlb.2.1) h₁, Finset.notMem_empty _⟩
  · simp only [hk, if_false, Finset.notMem_empty, false_and, and_false, exists_false,
      or_false] at htr

/-- **`outer_unexposed` across a change of the held values keeping the anchor pairs** (round
    m248B): the frames below the current one do not read the held values. -/
theorem Env.MembersUnexposed_m210C.heldSwap_m248B {Γ : BC.LftCtx} {held held' : List Value}
    {Ω : Env} (h : Env.MembersUnexposed_m210C D Γ (Env.consAnonList held Ω))
    (hA : ∀ p, p ∈ (Env.consAnonList held' Ω).anchors ↔ p ∈ (Env.consAnonList held Ω).anchors) :
    Env.MembersUnexposed_m210C D Γ (Env.consAnonList held' Ω) :=
  h.of_outFrames_anchors_m244B
    (by rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]) subset_rfl subset_rfl hA

/-- **`outer_unexposed` after popping a held value hiding no lifetime** (round m248B). -/
theorem Env.MembersUnexposed_m210C.popNoHidden_m248B {Γ : BC.LftCtx} {held : List Value}
    {Ω : Env} {u : Value} (h : Env.MembersUnexposed_m210C D Γ (Env.consAnonList (u :: held) Ω))
    (hu : u.hidden = []) :
    Env.MembersUnexposed_m210C D Γ (Env.consAnonList held Ω) :=
  h.heldSwap_m248B fun p => by
    rw [Env.anchors_consAnonList, Env.anchors_consAnonList, List.flatMap_cons,
      Value.anchorList_eq_nil_of_hidden hu, List.nil_append]

/-- **The stored form at a context whose live lifetimes are all frozen** (m238I; the entry of a
    call body, `Γ.freeze`): there is no member lifetime. -/
theorem Env.MembersUnexposed_m210C.of_live_frozen_m238I {Γ : BC.LftCtx} {Ω : Env}
    (h : Γ.live ⊆ Γ.frozen) : Env.MembersUnexposed_m210C D Γ Ω := by
  have hemp : ∀ a, a ∉ Env.memLfts_m210C Γ Ω := fun a ha => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ha
    rcases Finset.mem_union.mp h1 with h1 | h1
    · exact h2 (Finset.mem_union_left _ (h h1))
    · exact h2 (Finset.mem_union_right _ (Env.reach_mono h h1))
  intro k π x root ℓ α₀ α τ_p_0 τ_p w _ _ _ htr
  simp only [Env.famAt0_m210C] at htr
  by_cases hk : k = 0
  · simp only [hk, if_true] at htr
    rcases htr with ⟨h₀, -⟩ | ⟨a, -, h₁, -⟩
    · exact absurd h₀ (hemp _)
    · exact absurd h₁ (hemp _)
  · simp only [hk, if_false, Finset.notMem_empty, false_and, and_false, exists_false,
      or_false] at htr

/-- `outer_unexposed` holds in the frozen context of a call body's entry (m238I). -/
theorem Env.MembersUnexposed_m210C.freeze_m238I {Γ : BC.LftCtx} {Ω : Env} :
    Env.MembersUnexposed_m210C D Γ.freeze Ω :=
  Env.MembersUnexposed_m210C.of_live_frozen_m238I fun _ ha => Finset.mem_union_left _ ha

end BorrowCheck.LLBCA

end
