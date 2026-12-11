module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CarryR262
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXRename
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

/-!
# The N half across an injective renaming (round m262B)

The reach-closed P3-N (`Env.TrackedUnexposedR_m210C`) across `Ω.substLifetimes σ` for an
injective `σ` fixing the family (the reveal's normalization, RenameHidden): the anchor pairs are
the image of those of `Ω` (`Env.hidden_anchors_substLifetimes`), so a lifetime `σ a` is reached
from a fixed set iff `a` is (`Env.Reaches.map_injective`), and the tracking pulls back
(`Env.TrackedUnexposed.substLifetimes_m262B`, a copy of `Env.TrackedUnexposed.substLifetimes`
of `TrackedNotExposedSubst252.lean`, which is above the call-source files). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **P3-N across a lifetime substitution** (copy of `Env.TrackedUnexposed.substLifetimes`, low in
    the import graph): the tracking pull-back `hσ` is asked at exposed borrows only. -/
theorem Env.TrackedUnexposed.substLifetimes_m262B {L L' Φ : Nat → Finset Lifetime} {Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.TrackedUnexposed D L Φ Ω)
    (hσ : ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      (Env.outFrames^[k] Ω).OutsideCurFrame π →
      (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
      Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → root.ExposedMB D π.projs →
      ((σ α₀ ∈ L' k ∧ σ α₀ ∉ Φ k) ∨ ∃ a, α.map σ = some a ∧ a ∈ L' k ∧ a ∉ Φ k) →
      (α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) :
    Env.TrackedUnexposed D L' Φ (Ω.substLifetimes σ) := by
  intro d π x root' ℓ α₀' α' τ_p_0' τ_p' w' ho hb hr htr hx
  rw [Call.Env.iterate_outFrames_substLifetimes] at ho hb
  have ho₀ : (Env.outFrames^[d] Ω).OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [Env.curFrame_bindings_substLifetimes, List.length_map] at ho
    exact ho
  rw [Env.bindings_substLifetimes', List.getElem?_map] at hb
  obtain ⟨⟨b, v⟩, hv, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨w₀, hr₀, hw₀⟩ := Read.substLifetimes_inv σ π.projs hr
  cases w₀ with
  | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
      simp only [Value.substLifetimes, Value.mutBorrow.injEq] at hw₀
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hw₀
      have hx₀ := Value.ExposedMB.of_substLifetimes_m23 σ hx
      exact h d π x v ℓ α₀ α τ_p_0 τ_p w ho₀ hv hr₀
        (hσ d π x v ℓ α₀ α τ_p_0 τ_p w ho₀ hv hr₀ hx₀ htr) hx₀
  | bot o τ =>
      cases o with
      | none => simp [Value.substLifetimes] at hw₀
      | some u => simp [Value.substLifetimes] at hw₀
  | _ => simp [Value.substLifetimes] at hw₀

/-- **P3-N across an injective substitution fixing the tracked lifetimes** (copy of
    `Env.TrackedUnexposed.substLifetimes_fix`, low in the import graph). -/
theorem Env.TrackedUnexposed.substLifetimes_fix_m262B {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {σ : Lifetime → Lifetime} (hinj : Function.Injective σ) (hfix : ∀ k, ∀ a ∈ L k, σ a = a)
    (h : Env.TrackedUnexposed D L Φ Ω) :
    Env.TrackedUnexposed D L Φ (Ω.substLifetimes σ) := by
  have hback : ∀ k a, σ a ∈ L k → σ a = a := fun k a ha => hinj (hfix k (σ a) ha)
  refine h.substLifetimes_m262B σ fun k _ _ _ _ α₀ α _ _ _ _ _ _ _ htr => ?_
  rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
  · have he := hback k α₀ hl
    rw [he] at hl hn
    exact .inl ⟨hl, hn⟩
  · cases α with
    | none => simp at ha
    | some b =>
        simp only [Option.map_some, Option.some.injEq] at ha
        subst ha
        have he := hback k b hl
        rw [he] at hl hn
        exact .inr ⟨b, rfl, hl, hn⟩

/-- An injective `σ` fixing `Z` maps into `Z` exactly the lifetimes of `Z`. -/
theorem Env.mem_of_fix_injective_m262B {σ : Lifetime → Lifetime} (hinj : Function.Injective σ)
    {Z : Finset Lifetime} (hfix : ∀ a ∈ Z, σ a = a) {a : Lifetime} : σ a ∈ Z ↔ a ∈ Z := by
  constructor
  · intro h
    have he : σ a = a := hinj (hfix (σ a) h)
    rwa [he] at h
  · intro h
    rwa [hfix a h]

/-- **The reach of a fixed set pulls back along an injective renaming fixing it.** -/
theorem Env.mem_reach_substLifetimes_fix_m262B {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ) {Ω : Env} {Z : Finset Lifetime} (hfix : ∀ a ∈ Z, σ a = a)
    {a : Lifetime} : σ a ∈ (Ω.substLifetimes σ).reach Z ↔ a ∈ Ω.reach Z := by
  rw [Env.mem_reach, Env.mem_reach,
    Env.Reaches.map_injective hinj (Env.hidden_anchors_substLifetimes σ Ω).2]
  exact ⟨fun ⟨ζ, hζ, h⟩ => ⟨ζ, (Env.mem_of_fix_injective_m262B hinj hfix).mp hζ, h⟩,
    fun ⟨ζ, hζ, h⟩ => ⟨ζ, (Env.mem_of_fix_injective_m262B hinj hfix).mpr hζ, h⟩⟩

/-- **P3-NR across an injective renaming fixing the family.** -/
theorem Env.TrackedUnexposedR_m210C.substLifetimes_fix_m262B {L Φ : Nat → Finset Lifetime}
    {Ω : Env} {σ : Lifetime → Lifetime} (hinj : Function.Injective σ)
    (hfixL : ∀ k, ∀ a ∈ L k, σ a = a) (hfixΦ : ∀ k, ∀ a ∈ Φ k, σ a = a)
    (h : Env.TrackedUnexposedR_m210C D L Φ Ω) :
    Env.TrackedUnexposedR_m210C D L Φ (Ω.substLifetimes σ) := by
  have key : ∀ k a, σ a ∈ L k ∪ (Ω.substLifetimes σ).reach (L k) →
      σ a ∉ Φ k ∪ (Ω.substLifetimes σ).reach (Φ k) →
      a ∈ (L k ∪ Ω.reach (L k)) \ (Φ k ∪ Ω.reach (Φ k)) := by
    intro k a hl hn
    simp only [Finset.mem_union, Env.mem_of_fix_injective_m262B hinj (hfixL k),
      Env.mem_of_fix_injective_m262B hinj (hfixΦ k),
      Env.mem_reach_substLifetimes_fix_m262B hinj (hfixL k),
      Env.mem_reach_substLifetimes_fix_m262B hinj (hfixΦ k)] at hl hn
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr hl, fun hm => hn (Finset.mem_union.mp hm)⟩
  have h₀ : Env.TrackedUnexposed D (fun k => (L k ∪ Ω.reach (L k)) \ (Φ k ∪ Ω.reach (Φ k)))
      (fun _ => ∅) Ω :=
    h.tracked_mono fun _ a ha _ => Finset.mem_sdiff.mp ha
  refine (h₀.substLifetimes_m262B (L' := fun k => (L k ∪ (Ω.substLifetimes σ).reach (L k)) \
      (Φ k ∪ (Ω.substLifetimes σ).reach (Φ k))) σ
      fun k _ _ _ _ α₀ α _ _ _ _ _ _ _ htr => ?_).tracked_mono
    fun _ a ha hn => ⟨Finset.mem_sdiff.mpr ⟨ha, hn⟩, Finset.notMem_empty a⟩
  rcases htr with ⟨hl, -⟩ | ⟨b, hb, hl, -⟩
  · obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hl
    exact .inl ⟨key k α₀ h₁ h₂, Finset.notMem_empty _⟩
  · cases α with
    | none => simp at hb
    | some c =>
        simp only [Option.map_some, Option.some.injEq] at hb
        subst hb
        obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hl
        exact .inr ⟨c, rfl, key k c h₁ h₂, Finset.notMem_empty _⟩

/-- **The N half across an injective renaming fixing `F`.** -/
theorem Env.NCarryR_m262B.substLifetimes_fix_m262B {F : Finset Lifetime} {Ω : Env}
    {σ : Lifetime → Lifetime} (hinj : Function.Injective σ) (hfix : ∀ a ∈ F, σ a = a) :
    Env.NCarryR_m262B D F Ω (Ω.substLifetimes σ) :=
  fun _ hL _ hΦ h => h.substLifetimes_fix_m262B hinj (fun _ a ha => hfix a (hL ha))
    (fun k a ha => hfix a (hL (hΦ k ha)))

/-! ### A substitution moving member lifetimes only (Reorg-CollapseLifetimes) -/

/-- An anchor path of `Ω.substLifetimes σ`, `σ` fixing the hidden lifetimes, is the image of an
    anchor path of `Ω` ending at the same lifetime. -/
theorem Env.transGen_anchorStep_subst_back_m262B {σ : Lifetime → Lifetime} {Ω : Env}
    (hh : ∀ y ∈ Ω.hidden, σ y = y) (hmH : ∀ a, σ a ≠ a → σ a ∉ Ω.hidden) {l a : Lifetime}
    (h : Relation.TransGen (Env.AnchorStep (Ω.substLifetimes σ)) l a) :
    ∃ x, σ x = l ∧ Relation.TransGen (Env.AnchorStep Ω) x a := by
  obtain ⟨-, ha⟩ := Env.hidden_anchors_substLifetimes σ Ω
  have step : ∀ {u b}, Env.AnchorStep (Ω.substLifetimes σ) u b →
      ∃ x, σ x = u ∧ Env.AnchorStep Ω x b := by
    intro u b hs
    have hp := hs.1
    rw [ha] at hp
    obtain ⟨⟨x, y⟩, hxy, he⟩ := List.mem_map.mp hp
    simp only [Prod.map, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hy := Env.mem_hidden_of_mem_anchors hxy
    rw [hh y hy]
    exact ⟨x, rfl, Env.anchorStep_iff.mpr hxy⟩
  induction h with
  | single hs =>
      obtain ⟨x, hx, hs'⟩ := step hs
      exact ⟨x, hx, .single hs'⟩
  | @tail b c _ hs ih =>
      obtain ⟨x, hx, ht⟩ := ih
      obtain ⟨x', hx', hs'⟩ := step hs
      have hbh : b ∈ Ω.hidden := by
        cases ht with
        | single h => exact h.2
        | tail _ h => exact h.2
      have hx'b : x' = b := by
        by_cases hm : σ x' = x'
        · exact hm.symm.trans hx'
        · exact absurd (hx' ▸ hbh) (hmH x' hm)
      subst hx'b
      exact ⟨x, hx, ht.tail hs'⟩

/-- An anchor path of `Ω` maps to one of `Ω.substLifetimes σ`, `σ` fixing the hidden
    lifetimes. -/
theorem Env.transGen_anchorStep_subst_fwd_m262B {σ : Lifetime → Lifetime} {Ω : Env}
    (hh : ∀ y ∈ Ω.hidden, σ y = y) {f a : Lifetime}
    (h : Relation.TransGen (Env.AnchorStep Ω) f a) :
    Relation.TransGen (Env.AnchorStep (Ω.substLifetimes σ)) (σ f) a := by
  obtain ⟨-, ha⟩ := Env.hidden_anchors_substLifetimes σ Ω
  have step : ∀ {u b}, Env.AnchorStep Ω u b → Env.AnchorStep (Ω.substLifetimes σ) (σ u) b := by
    intro u b hs
    have hb := Env.mem_hidden_of_mem_anchors hs.1
    refine Env.anchorStep_iff.mpr ?_
    rw [ha]
    exact List.mem_map.mpr ⟨(u, b), hs.1, by simp [Prod.map, hh b hb]⟩
  induction h with
  | single hs => exact .single (step hs)
  | @tail b c ht hs ih =>
      have hb : b ∈ Ω.hidden := by
        cases ht with
        | single h => exact h.2
        | tail _ h => exact h.2
      exact ih.tail (by simpa only [hh _ hb] using step hs)

/-- **P3-NR across a substitution fixing the hidden lifetimes and moving only member lifetimes**
    (Reorg-CollapseLifetimes `α ↦ β`, `α` live, not frozen, not hidden): a borrow carrying a moved
    lifetime is a member borrow of the source (its stored field `hM`); the anchor paths of the
    target are images of those of the source, and one starting at a moved lifetime reaches member
    lifetimes only. -/
theorem Env.TrackedUnexposedR_m210C.substLifetimes_moveMembers_m262B {Γ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω : Env} {σ : Lifetime → Lifetime}
    (h : Env.TrackedUnexposedR_m210C D L Φ Ω) (hM : Env.MembersUnexposed_m210C D Γ Ω)
    (hnd : Ω.hidden.Nodup) (hfz : ∀ f ∈ Γ.frozen, f ∉ Ω.hidden)
    (hh : ∀ y ∈ Ω.hidden, σ y = y) (hfixΦ : ∀ k, ∀ a ∈ Φ k, σ a = a)
    (hroot : ∀ k a, a ∈ L k ∨ a ∈ Φ k → a ∉ Ω.hidden) (hLlive : ∀ k, L k ⊆ Γ.live)
    (hmove : ∀ a, σ a ≠ a → σ a ∈ Γ.live → a ∈ Γ.live ∧ a ∉ Γ.frozen ∧ a ∉ Ω.hidden)
    (hmH : ∀ a, σ a ≠ a → σ a ∉ Ω.hidden) :
    Env.TrackedUnexposedR_m210C D L Φ (Ω.substLifetimes σ) := by
  have hidΩ' : ∀ a, a ∈ (Ω.substLifetimes σ).hidden → a ∈ Ω.hidden := fun a ha => by
    rw [(Env.hidden_anchors_substLifetimes σ Ω).1] at ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    rwa [hh y hy]
  have hmem : ∀ k a, σ a ≠ a → σ a ∈ L k ∪ (Ω.substLifetimes σ).reach (L k) →
      a ∈ Env.memLfts_m210C Γ Ω := fun k a ha hl => by
    have hlL : σ a ∈ L k := by
      rcases Finset.mem_union.mp hl with hl | hl
      · exact hl
      · exact absurd (hidΩ' _ (List.mem_toFinset.mp
          (Env.reach_subset_hidden (Ω.substLifetimes σ) _ hl))) (hmH a ha)
    obtain ⟨h1, h2, h3⟩ := hmove a ha (hLlive k hlL)
    exact Env.memLfts_of_newTarget_m262B hnd hfz h1 h2 h3 .refl
  have key : ∀ k a, σ a ∈ L k ∪ (Ω.substLifetimes σ).reach (L k) →
      σ a ∉ Φ k ∪ (Ω.substLifetimes σ).reach (Φ k) →
      a ∈ ((L k ∪ Ω.reach (L k)) \ (Φ k ∪ Ω.reach (Φ k))) ∪ Env.memLfts_m210C Γ Ω := by
    intro k a hl hn
    by_cases hσa : σ a = a
    swap
    · exact Finset.mem_union_right _ (hmem k a hσa hl)
    rw [hσa] at hl hn
    have hnΦ : a ∉ Φ k := fun hm => hn (Finset.mem_union_left _ hm)
    have hnR : a ∈ Ω.hidden → a ∉ Ω.reach (Φ k) := fun hah hm => by
      obtain ⟨f, hf, hfa⟩ := Env.mem_reach.mp hm
      have h' := Env.transGen_anchorStep_subst_fwd_m262B hh hfa
      rw [hfixΦ k f hf] at h'
      exact hn (Finset.mem_union_right _ (Env.mem_reach.mpr ⟨f, hf, h'⟩))
    rcases Finset.mem_union.mp hl with hl | hl
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hl,
        fun hm => ?_⟩)
      rcases Finset.mem_union.mp hm with hm | hm
      · exact hnΦ hm
      · exact hroot k a (.inl hl) (List.mem_toFinset.mp (Env.reach_subset_hidden Ω _ hm))
    · obtain ⟨l, hlL, hla⟩ := Env.mem_reach.mp hl
      obtain ⟨x, hx, hxa⟩ := Env.transGen_anchorStep_subst_back_m262B hh hmH hla
      have hah : a ∈ Ω.hidden := by
        cases hxa with
        | single h => exact h.2
        | tail _ h => exact h.2
      by_cases hσx : σ x = x
      · rw [hσx] at hx
        subst hx
        refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_right _ (Env.mem_reach.mpr ⟨x, hlL, hxa⟩), fun hm => ?_⟩)
        rcases Finset.mem_union.mp hm with hm | hm
        · exact hnΦ hm
        · exact hnR hah hm
      · obtain ⟨h1, h2, h3⟩ := hmove x hσx (hx ▸ hLlive k hlL)
        exact Finset.mem_union_right _
          (Env.memLfts_of_newTarget_m262B hnd hfz h1 h2 h3 hxa.to_reflTransGen)
  have h₀ := Env.TrackedUnexposed.combine_m262B h hM
  refine (h₀.substLifetimes_m262B (L' := fun k => (L k ∪ (Ω.substLifetimes σ).reach (L k)) \
      (Φ k ∪ (Ω.substLifetimes σ).reach (Φ k))) σ
      fun k _ _ _ _ α₀ α _ _ _ _ _ _ _ htr => ?_).tracked_mono
    fun _ a ha hn => ⟨Finset.mem_sdiff.mpr ⟨ha, hn⟩, Finset.notMem_empty a⟩
  rcases htr with ⟨hl, -⟩ | ⟨b, hb, hl, -⟩
  · obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hl
    exact .inl ⟨key k α₀ h₁ h₂, Finset.notMem_empty _⟩
  · cases α with
    | none => simp at hb
    | some c =>
        simp only [Option.map_some, Option.some.injEq] at hb
        subst hb
        obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hl
        exact .inr ⟨c, rfl, key k c h₁ h₂, Finset.notMem_empty _⟩

/-- **The N half across a substitution fixing the hidden lifetimes and `F`, moving only member
    lifetimes.** -/
theorem Env.NCarryR_m262B.substLifetimes_moveMembers_m262B {Γ : BC.LftCtx} {F : Finset Lifetime}
    {Ω : Env} {σ : Lifetime → Lifetime} (hF : F ⊆ Γ.frozen)
    (hM : Env.MembersUnexposed_m210C D Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hh : ∀ y ∈ Ω.hidden, σ y = y) (hfix : ∀ a ∈ F, σ a = a)
    (hmove : ∀ a, σ a ≠ a → σ a ∈ Γ.live → a ∈ Γ.live ∧ a ∉ Γ.frozen ∧ a ∉ Ω.hidden)
    (hmH : ∀ a, σ a ≠ a → σ a ∉ Ω.hidden) :
    Env.NCarryR_m262B D F Ω (Ω.substLifetimes σ) := by
  have hfz : ∀ f ∈ Γ.frozen, f ∉ Ω.hidden := fun f hf hh' =>
    hhw.not_live f hh' (Γ.frozenLive hf)
  intro L hL Φ hΦ h
  refine h.substLifetimes_moveMembers_m262B hM hhw.1 hfz hh
    (fun k a ha => hfix a (hL (hΦ k ha))) (fun k a ha => ?_)
    (fun _ a ha => Γ.frozenLive (hF (hL ha))) hmove hmH
  rcases ha with ha | ha
  · exact hfz a (hF (hL ha))
  · exact hfz a (hF (hL (hΦ k ha)))

end BorrowCheck.LLBCA

end
