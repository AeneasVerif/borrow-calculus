module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.BC

/-! # Killing a fresh-below lifetime keeps the old live lifetimes (proof lemma)

`reports/bc3-hcs-design-v17.md` Revision 8, R8.2 (`LftLive.freshBelow_killSet`): Eval-CallPtr
creates `γ` fresh below every live lifetime and ends it with `kill({γ})`. No lifetime live before
the creation is shorter than `γ`, so all of them stay live. -/

/-- In `Γ.freshBelow γ` with `γ` fresh, only `γ` itself and dead lifetimes are below `γ`. -/
theorem LftLe.freshBelow_target {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) :
    ∀ {a b : Option Lifetime}, LftLe (Γ.freshBelow γ) a b → b = some γ →
      a = some γ ∨ LftDead (Γ.freshBelow γ) a := by
  intro a b h
  induction h with
  | refl he => exact fun hb => .inl (he.trans hb)
  | @assum α β hc =>
      intro hb
      cases hb
      rcases Finset.mem_union.mp hc with hc | hc
      · exact absurd (Γ.liveValid _ hc).2 hγ
      · obtain ⟨l, hl, he⟩ := Finset.mem_image.mp hc
        simp only [LftConstraint.mk.injEq] at he
        exact absurd (he.2 ▸ hl) hγ
  | trans h₁ _ ih₁ ih₂ =>
      intro hb
      rcases ih₂ hb with hb' | hd
      · exact ih₁ hb'
      · exact .inr (hd.leDead h₁)
  | deadLe hd => exact fun _ => .inr hd

/-- **`LftLive.freshBelow_killSet`** (design v17.8 R8.2): a lifetime live in `Γ` stays live once a
    fresh `γ` is created below every live lifetime and then killed. -/
theorem LftLive.freshBelow_killSet {Γ : LftCtx} {γ β : Lifetime} (hγ : γ ∉ Γ.live)
    (hβ : LftLive Γ β) : LftLive ((Γ.freshBelow γ).kill {γ}) β := by
  have hβ' : β ∈ (Γ.freshBelow γ).live := Finset.mem_insert_of_mem hβ
  unfold LftLive LftCtx.kill
  simp only [Finset.mem_filter]
  refine ⟨hβ', ?_⟩
  rintro ⟨α, hα, hle⟩
  rw [Finset.mem_singleton] at hα
  subst hα
  rcases LftLe.freshBelow_target hγ hle rfl with he | hd
  · cases he
    exact hγ hβ
  · cases hd with
    | dead he hn =>
        cases he
        exact hn hβ'
    | emptyDead he => cases he

end BorrowCheck.BC

end
