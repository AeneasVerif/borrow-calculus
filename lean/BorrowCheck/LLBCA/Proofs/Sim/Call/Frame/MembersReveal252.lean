module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersUnexposed
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Fold
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillStepTransports

/-!
# `outer_unexposed` across a reveal (round m252B, m238I's R3)

A reveal (Reorg-Unfold of a fold `(γs, none)` of a binding `i` of the current frame, after the
normalization and the fit) makes `γs` live: the member lifetimes of the target in
`Γ ∪ {γs, ∅}` are those of the source, the revealed `γs`, and the lifetimes they reach along the
anchor pairs (`Env.memLfts_reveal_m252B`; the anchor pairs are kept). A mutable borrow of a named
binding of the frames below carrying such a lifetime as its initial lifetime is on no folded spine
(`Env.SimInvariant.revealed_notOnSpine_m156C`, `revealedReach_notOnSpine_m210C`); as its view, the
view is below the initial lifetime in `Γ^Ω` (well-formedness), so the initial lifetime's chain
reaches `γs` too (`Env.hctx_lftLe_hidden_chain`), or `revealedView_notOnSpine_m159D`. The frames
below are unchanged, so the fact at the source gives it at the target
(`Env.SimInvariant.revealMembers_m252B`).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- The target of an anchor step is hidden. -/
theorem Env.transGen_anchorStep_hidden_m252B {Ω : Env} {x y : Lifetime}
    (h : Relation.TransGen (Env.AnchorStep Ω) x y) : y ∈ Ω.hidden := by
  induction h with
  | single h => exact h.2
  | tail _ h _ => exact h.2

/-- An anchor path from a hidden lifetime is a chain path. -/
theorem Env.transGen_chainStep_of_anchor_m252B {Ω : Env} {x y : Lifetime}
    (h : Relation.TransGen (Env.AnchorStep Ω) x y) (hx : x ∈ Ω.hidden) :
    Relation.TransGen (Env.ChainStep Ω) x y := by
  induction h with
  | single h => exact .single ⟨h.1, hx⟩
  | tail hab hbc ih => exact ih.tail ⟨hbc.1, Env.transGen_anchorStep_hidden_m252B hab⟩

/-- Anchor paths of `Ω'` are anchor paths of `Ω` when the anchor pairs are kept. -/
theorem Env.transGen_anchorStep_congr_m252B {Ω Ω' : Env}
    (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) {x y : Lifetime}
    (h : Relation.TransGen (Env.AnchorStep Ω') x y) :
    Relation.TransGen (Env.AnchorStep Ω) x y := by
  induction h with
  | single h =>
      have h₁ := (hA _).mp h.1
      exact .single ⟨h₁, Env.mem_hidden_of_mem_anchors h₁⟩
  | tail _ h ih =>
      have h₁ := (hA _).mp h.1
      exact ih.tail ⟨h₁, Env.mem_hidden_of_mem_anchors h₁⟩

/-- **The member lifetimes after a reveal** (round m252B): with the anchor pairs kept, a member
    lifetime of `(Γ ∪ {γs, ∅}, Ω')` is one of `(Γ, Ω)`, a revealed lifetime, or reached from one
    along a hidden chain of `Ω`. -/
theorem Env.memLfts_reveal_m252B {Γ : BC.LftCtx} {Ω Ω' : Env} {γs : List Lifetime}
    (hγh : ∀ a ∈ γs, a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) {a : Lifetime}
    (ha : a ∈ Env.memLfts_m210C (Γ.extend γs []) Ω') :
    a ∈ Env.memLfts_m210C Γ Ω ∨ a ∈ γs ∨ ∃ η ∈ γs, η ∈ Env.chain Ω a := by
  unfold Env.memLfts_m210C at ha ⊢
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp ha
  have hfrz : Env.frz (Γ.extend γs []) Ω' = Env.frz Γ Ω := by
    unfold Env.frz
    rw [BC.LftCtx.extend_nil_frozen]
    exact Env.frz_congr_m146D (Γ := Γ) hA
  have hnf : a ∉ Γ.frozen ∪ Env.frz Γ Ω := by
    rw [← hfrz, ← BC.LftCtx.extend_nil_frozen Γ γs]
    exact h₂
  rcases Finset.mem_union.mp h₁ with hl | hp
  · rcases (BC.LftCtx.extend_nil_live Γ γs a).mp hl with hl | hγ
    · exact .inl (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hl, hnf⟩)
    · exact .inr (.inl hγ)
  · obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp hp
    have hr₀ := Env.transGen_anchorStep_congr_m252B hA hr
    rcases (BC.LftCtx.extend_nil_live Γ γs ζ).mp hζ with hl | hγ
    · exact .inl (Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_right _ (Env.mem_reach.mpr ⟨ζ, hl, hr₀⟩), hnf⟩)
    · exact .inr (.inr ⟨ζ, hγ, Env.mem_chain.mpr
        (Env.transGen_chainStep_of_anchor_m252B hr₀ (hγh ζ hγ))⟩)

/-- **The member fact after a reveal, read at the source** (round m252B): at a state of `sim_inv`
    with a fold `(γs, none)` of a binding `i` of the current frame, every target `Ω'` with the
    same frames below and the same anchor pairs has the member fact in `Γ ∪ {γs, ∅}`. -/
theorem Env.SimInvariant.revealMembers_m252B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {γs : List Lifetime} (hf : (γs, none) ∈ Ω.folds)
    {i : Nat} {bi : BC.Binder} {vi : Value} (hi : Ω.bindings[i]? = some (bi, vi))
    (hγi : ∀ a ∈ γs, a ∈ vi.hidden) (hicur : i < Ω.curFrame.bindings.length)
    (hout : Ω'.outFrames = Ω.outFrames) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.MembersUnexposed_m210C D (Γ.extend γs []) Ω' := by
  have hhw : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hou : Env.MembersUnexposed_m210C D Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerUnexposed
  have hγh : ∀ a ∈ γs, a ∈ Ω.hidden := fun a ha => by
    rw [Env.hidden_eq_folds]
    exact List.mem_flatMap.mpr ⟨_, hf, ha⟩
  refine Env.TrackedUnexposed.of_outFrames_eq_m244B (Ω := Ω) ?_ hout
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr hx
  cases k with
  | succ k =>
      simp only [Env.famAt0_m210C, Nat.add_one_ne_zero, if_false, Finset.notMem_empty,
        false_and, and_false, exists_false, or_false] at htr
  | zero =>
  simp only [Function.iterate_zero, id] at ho hb
  simp only [Env.famAt0_m210C, if_true] at htr
  have hne : π.pos ≠ i := fun he => by
    have h' : Ω.curFrame.bindings.length ≤ π.pos := ho
    omega
  have hroot : ∀ a ∈ γs, a ∉ root.hidden := fun a ha =>
    Env.hidden_disjoint_m159D hhw.1 (Ne.symm hne) hi hb (hγi a ha)
  have hold : ∀ a, a ∈ Env.memLfts_m210C Γ Ω → (α₀ = a ∨ α = some a) → False := by
    intro a ha he
    refine hou 0 π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ?_ hx
    simp only [Env.famAt0_m210C, if_true]
    rcases he with rfl | rfl
    · exact .inl ⟨ha, Finset.notMem_empty _⟩
    · exact .inr ⟨a, rfl, ha, Finset.notMem_empty _⟩
  rcases htr with ⟨hα, -⟩ | ⟨a, rfl, ha, -⟩
  · rcases Env.memLfts_reveal_m252B hγh hA hα with hm | hγ | ⟨η, hη, hch⟩
    · exact hold α₀ hm (.inl rfl)
    · exact Env.SimInvariant.revealed_notOnSpine_m156C hinv hf hγ hb (hroot α₀ hγ) hr hx.1
    · exact Env.SimInvariant.revealedReach_notOnSpine_m210C hinv hf hη hb hroot hr hch hx.1
  · rcases Env.memLfts_reveal_m252B hγh hA ha with hm | hγ | ⟨η, hη, hch⟩
    · exact hold a hm (.inr rfl)
    · exact Env.SimInvariant.revealedView_notOnSpine_m159D hinv hf hγ hb hroot hr hx.1
    · /- the view is below the initial lifetime: the initial lifetime's chain reaches `η` -/
      have hD : D.WellFormed := hwf.declsWf
      have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
      obtain ⟨Α', hwfM⟩ := (hwf.bindingsWf _ hmem).read hr
      have hle : BC.LftLe (Env.hctx Γ Ω) (some a) (some α₀) := hwfM.1
      have hηa := Env.mem_chain.mp hch
      have haH : a ∈ Ω.hidden := by
        obtain ⟨c, -, hc⟩ := Relation.TransGen.tail'_iff.mp hηa
        exact Env.mem_hidden_of_mem_anchors hc.1
      have hch₀ : η ∈ Env.chain Ω α₀ := by
        rcases Env.hctx_lftLe_hidden_chain hhw.2.1 hle haH with he | hac
        · subst he
          exact hch
        · exact Env.mem_chain.mpr (hηa.trans (Env.mem_chain.mp hac))
      exact Env.SimInvariant.revealedReach_notOnSpine_m210C hinv hf hη hb hroot hr hch₀ hx.1

/-- **The member fact after the plain unfold of a reveal** (round m252B): from `sim_inv` at the
    state where the unfolded place `π` (current frame) reads the fold `(γs, none)`, through a fit
    state `Ω₁` (same frames below, same anchor pairs, the fold still at `π`), to the plain unfold
    `Ω₁ ↦ Ω'` (the fold's own anchor list is empty, so the anchor pairs are kept). -/
theorem Env.SimInvariant.unfoldMembers_m252B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {p : BC.Place} {π : Path} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {υs : List Value}
    {γs : List Lifetime} {φ : Bool}
    (hp : Place Γ Ω p .mut (.adt T n false (some (αs, θ₀)) τs υs γs none φ) π)
    (hout₁ : Ω₁.outFrames = Ω.outFrames) (hA₁ : ∀ q, q ∈ Ω₁.anchors ↔ q ∈ Ω.anchors)
    {T₁ : String} {n₁ : Nat} {αs₁ : List (Option Lifetime)} {θ₁ : BC.Ty} {τs₁ : List BC.Ty}
    {υs₁ : List Value} {φ₁ : Bool}
    (hr₁ : EnvRead Ω₁ π (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ υs₁ γs none φ₁))
    (hcur₁ : π.pos < Ω₁.curFrame.bindings.length)
    (hw : EnvWrite Ω₁ π (.adt T₁ n₁ true none τs₁ υs₁ [] none false) Ω') :
    Env.MembersUnexposed_m210C D (Γ.extend γs []) Ω' := by
  have hcc : Ω.ClosedCycles := hinv.closedCycles
  have hcur := Env.lt_curFrame_length_of_findVarPos (hp.findVarPos_of_closed hcc)
  have hr : EnvRead Ω π (.adt T n false (some (αs, θ₀)) τs υs γs none φ) := by
    cases hp with
    | base hf hl hi => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) hi rfl
  obtain ⟨root, hl, hrd⟩ : ∃ root, Ω.lookup π.pos = some root ∧
      Read root π.projs (.adt T n false (some (αs, θ₀)) τs υs γs none φ) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨⟨b, root₀⟩, hget, he⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at he
  subst he
  have hfold : (γs, none) ∈ Ω.folds :=
    List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hget, hrd.folds_subset _ (by simp [Value.folds])⟩
  have hA' : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω₁.anchors := fun q =>
    (hw.anchors_perm_of_anchorList_eq hr₁
      (by simp [Value.anchorList, Value.folds, foldAnchors])).mem_iff
  have hout' : Ω'.outFrames = Ω₁.outFrames := by
    cases hw with
    | base hl' hwr hΩ' =>
        subst hΩ'
        exact Env.outFrames_update_of_lt_cur_kst Ω₁ π.pos _ hcur₁
  exact hinv.revealMembers_m252B hfold hget
    (fun a ha => hrd.hidden_subset a (by simp [Value.hidden, ha])) hcur
    (hout'.trans hout₁) fun q => (hA' q).trans (hA₁ q)

end BorrowCheck.LLBCA

end
