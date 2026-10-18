/-
  BorrowCheck.LLBCA.Proofs.Ghost.GhostFresh — L6.4: the pre-call ghost of a pointer
  call, and the collapse requirements at the call.

  Before calling a function pointer, a fresh lifetime `γ` is placed below every
  live lifetime (`Γ_γ = LftCtx.freshBelow Γ γ`) and made a ghost. The typing
  context does not change (L6.4: `Ctx.Le.killSet_freshBelow` and
  `Ctx.LeExcept.killSet_freshBelow_back`, a weakening in both directions except on
  `{γ}`), and the call contexts satisfy the requirements of the collapse
  transports (`CollapseCtx.freshBelow`, `CollapseCtx.freshBelow_freeze`): the
  collapse instances of `BC/Proofs/Ghost/Collapse.lean` are available in the
  machine context `Γ₀ = Γ_γ` and in `Γ₁ = freeze(Γ₀)`, with typing context
  `Γ₀♭ = kill(Γ_γ, G ∪ {γ})`. `collapse_lftLe_freshBelow` is `collapse_lftLe` of
  `reports/ghost-phase0.md` § 2 (c), at the planned R1 collapse.

  These are BC-level statements; they live under `LLBCA/Proofs` because the
  orderings of `LftCtx.freshBelow` are proved in `LLBCA/Proofs/FnPtrFresh.lean`.
-/
module

public import BorrowCheck.BC.Proofs.Ghost.Collapse
public import BorrowCheck.LLBCA.Proofs.FnPtrFresh

@[expose] public section

namespace BorrowCheck.BC

open Classical

theorem LftCtx.mem_freshBelow_live {Γ : LftCtx} {γ x : Lifetime} :
    x ∈ (Γ.freshBelow γ).live ↔ x = γ ∨ x ∈ Γ.live := by
  simp [LftCtx.freshBelow]

/-- L6.4 **Entering a pointer call**: the pre-call `γ` (fresh, placed below every
    live lifetime and made a ghost) does not change the typing context, up to
    weakening: `Γ♭ ≤ (Γ_γ)♭` with `γ` added to the ghosts. -/
theorem Ctx.Le.killSet_freshBelow {Γ : LftCtx} {G : Finset Lifetime} {γ : Lifetime} :
    Ctx.Le (Γ.killSet G) ((Γ.freshBelow γ).killSet (insert γ G)) := by
  refine ⟨fun c hc => ?_, fun x hlive => ?_⟩
  · have hc' := (Finset.mem_filter.mp hc).1
    have hl : LftLive Γ c.shorter := (Γ.liveValid c hc').1
    exact ((LftLe.assum (α := c.shorter) hc').freshBelow_of_live hl).killSet_mono _
  · by_cases hxγ : x = γ
    · subst hxγ
      exact LftDead.killSet_mem _ (Finset.mem_insert_self _ _)
    by_cases hlx : LftLive Γ x
    · have hk : ∃ g ∈ G, LftLe Γ (some x) (some g) := by
        by_contra hn
        exact hlive (Finset.mem_filter.mpr ⟨hlx, hn⟩)
      obtain ⟨g, hg, hle⟩ := hk
      exact .leDead (LftDead.killSet_mem _ (Finset.mem_insert_of_mem hg))
        ((hle.freshBelow_of_live hlx).killSet_mono _)
    · refine LftDead.killSet_mono _ (.mem fun h => ?_)
      rcases LftCtx.mem_freshBelow_live.mp h with h | h
      · exact hxγ h
      · exact hlx h

/-- An ordering of `Γ_γ` whose lower end is not `γ` is an ordering of `Γ`, or its
    lower end is dead in `Γ_γ` (`γ` fresh). -/
theorem LftLe.of_freshBelow_ne {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live)
    {a b : Option Lifetime} (h : LftLe (Γ.freshBelow γ) a b) (hne : a ≠ some γ) :
    LftDead (Γ.freshBelow γ) a ∨ LftLe Γ a b := by
  induction h with
  | refl he => exact .inr (.refl he)
  | assum hc =>
      rcases Finset.mem_union.mp hc with hc | hc
      · exact .inr (.assum hc)
      · obtain ⟨l, -, he⟩ := Finset.mem_image.mp hc
        cases he
        exact absurd rfl hne
  | @trans a m b h₁ h₂ ih₁ ih₂ =>
      rcases ih₁ hne with hd | h₁'
      · exact .inl hd
      · by_cases hm : m = some γ
        · subst hm
          have hdΓ : LftDead Γ a := (LftDead.mem hγ).leDead h₁'
          rcases hdΓ with ⟨hn⟩ | _
          · rename_i a₀
            by_cases ha₀ : a₀ = γ
            · exact absurd (congrArg some ha₀) hne
            · exact .inl (.mem fun h => by
                rcases LftCtx.mem_freshBelow_live.mp h with h | h
                · exact ha₀ h
                · exact hn h)
          · exact .inl .empty
        · rcases ih₂ hm with hd | h₂'
          · rcases hd with ⟨hn⟩ | _
            · rename_i b₀
              by_cases hb₀ : b₀ = γ
              · exact absurd (congrArg some hb₀) hm
              · have hn' : b₀ ∉ Γ.live := fun h =>
                  hn (LftCtx.mem_freshBelow_live.mpr (.inr h))
                exact .inr (.trans h₁' (.deadLe (.mem hn')))
            · exact .inr (.trans h₁' (.deadLe .empty))
          · exact .inr (.trans h₁' h₂')
  | deadLe hd => exact .inl hd

/-- L6.4 and back: `(Γ_γ)♭ ≤ Γ♭` on every lifetime but `γ` (a weakening except on
    `{γ}`), so the typing context is unchanged by the pre-call `γ`. -/
theorem Ctx.LeExcept.killSet_freshBelow_back {Γ : LftCtx} {G : Finset Lifetime}
    {γ : Lifetime} (hγ : γ ∉ Γ.live) :
    Ctx.LeExcept {γ} ((Γ.freshBelow γ).killSet (insert γ G)) (Γ.killSet G) := by
  refine ⟨fun c hc => ?_, fun x hxZ hlive => ?_⟩
  · obtain ⟨hc', hnk⟩ := Finset.mem_filter.mp hc
    rcases Finset.mem_union.mp hc' with hc' | hc'
    · exact (LftLe.assum (α := c.shorter) hc').killSet_mono G
    · exfalso
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hc'
      exact hnk ⟨γ, Finset.mem_insert_self _ _, Or.inl (.refl rfl)⟩
  · have hxγ : x ≠ γ := fun h => hxZ (by simp [h])
    by_cases hlx : LftLive Γ x
    · have hk : ∃ g ∈ insert γ G, LftLe (Γ.freshBelow γ) (some x) (some g) := by
        by_contra hn
        exact hlive (Finset.mem_filter.mpr ⟨LftCtx.mem_freshBelow_live.mpr (.inr hlx), hn⟩)
      obtain ⟨g, hg, hle⟩ := hk
      have hle' : LftLe Γ (some x) (some g) := by
        rcases LftLe.of_freshBelow_ne hγ hle (fun h => hxγ (Option.some.inj h)) with hd | h
        · rcases hd with ⟨hn⟩
          exact absurd (LftCtx.mem_freshBelow_live.mpr (.inr hlx)) hn
        · exact h
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact absurd (hle'.live hlx) hγ
      · exact .leDead (LftDead.killSet_mem Γ hg) (hle'.killSet_mono G)
    · exact (LftDead.mem hlx).killSet_mono G

/-- **The pointer-call contexts satisfy the collapse requirements**: machine
    context `Γ₀ = Γ_γ`, typing context `Γ₀♭ = kill(Γ_γ, G ∪ {γ})`. -/
theorem CollapseCtx.freshBelow {Γ : LftCtx} {G : Finset Lifetime} {γ : Lifetime} :
    CollapseCtx (Γ.freshBelow γ) ((Γ.freshBelow γ).killSet (insert γ G)) γ := by
  refine CollapseCtx.of_killSet (Finset.mem_insert_self _ _)
    (LftCtx.mem_freshBelow_live.mpr (.inl rfl)) fun x hx => ?_
  have hxl := LftLive.of_killSet hx
  rcases LftCtx.mem_freshBelow_live.mp hxl with rfl | hxΓ
  · rcases LftDead.killSet_mem (Γ.freshBelow x) (Finset.mem_insert_self x G) with ⟨hn⟩
    exact absurd hx hn
  · exact LftLe.freshBelow_fresh hxΓ

/-- …and in the frozen callee context `Γ₁ = freeze(Γ₀)`. -/
theorem CollapseCtx.freshBelow_freeze {Γ : LftCtx} {G : Finset Lifetime} {γ : Lifetime} :
    CollapseCtx (Γ.freshBelow γ).freeze ((Γ.freshBelow γ).killSet (insert γ G)) γ :=
  CollapseCtx.freshBelow.freeze

/-- **`collapse_lftLe`**: every ordering of the caller's machine context `Γ` holds
    between the collapsed endpoints in `Γ_γ`, the collapse being taken in the
    call's typing context `(Γ_γ)♭` (`killSet` is downward closed). Hence the
    collapsed instantiation satisfies the callee's constraints in `Γ₀ = Γ_γ`
    whenever the stored one satisfied them in `Γ`. -/
theorem collapse_lftLe_freshBelow {Γ : LftCtx} {G : Finset Lifetime} {γ : Lifetime}
    {a b : Option Lifetime} (h : LftLe Γ a b) :
    LftLe (Γ.freshBelow γ)
      (collapseLft ((Γ.freshBelow γ).killSet (insert γ G)) γ a)
      (collapseLft ((Γ.freshBelow γ).killSet (insert γ G)) γ b) := by
  have hc : CollapseCtx (Γ.freshBelow γ) ((Γ.freshBelow γ).killSet (insert γ G)) γ :=
    CollapseCtx.freshBelow
  have hγb : LftLe (Γ.freshBelow γ) (some γ)
      (collapseLft ((Γ.freshBelow γ).killSet (insert γ G)) γ b) := by
    rcases CollapseCtx.collapse_cases ((Γ.freshBelow γ).killSet (insert γ G)) γ b with
      hb | ⟨y, hb, hy⟩
    · rw [hb]; exact .refl rfl
    · rw [hb]; exact hc.below y hy
  rcases a with _ | x
  · rw [collapseLft_none]
    exact hγb
  · by_cases hx : LftLive Γ x
    · rcases b with _ | y
      · rcases (LftDead.empty (Γ := Γ)).leDead h with ⟨hn⟩
        exact absurd hx hn
      · exact hc.lftLe (h.freshBelow_of_live hx)
    · have hxd : LftDead ((Γ.freshBelow γ).killSet (insert γ G)) (some x) := by
        by_cases hxγ : x = γ
        · subst hxγ; exact LftDead.killSet_mem _ (Finset.mem_insert_self _ _)
        · refine LftDead.killSet_mono _ (.mem fun hm => ?_)
          rcases LftCtx.mem_freshBelow_live.mp hm with h' | h'
          · exact hxγ h'
          · exact hx h'
      rw [collapseLft_of_dead hxd]
      exact hγb

end BorrowCheck.BC

end
