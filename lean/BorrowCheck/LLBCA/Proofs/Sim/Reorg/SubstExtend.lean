module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstCompat
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.Rename
public import BorrowCheck.BC.Proofs.Equivariance

@[expose] public section

/-!
# Compatible renamings and context extensions

A renaming `σ` compatible with a context (`LftSubstCompat`: it only identifies
equivalent lifetimes of the same liveness) maps the context to its plain image,
commutes with killing a set of lifetimes and, when it is also compatible with the
context extended before its kill, with extending the context with fresh lifetimes
and constraints (`LftSubstCompat.extend_subst`). Used for the function-pointer cases
of `substLifetimesBlock` (`Reorg/Substitution.lean`): the opened premises are renamed
along a modified renaming sending the opened lifetimes `β⃗` to fresh `γ⃗`
(`LftSubstCompat.fnPtr_renaming`).
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)
open scoped Classical

variable {σ : Lifetime → Lifetime} {Γ : BC.LftCtx}

theorem LftSubstCompat.tight_eq (hc : LftSubstCompat σ Γ) :
    BC.LftCtx.substLifetimesTight σ Γ (hc := hc) = Γ.substLifetimes σ :=
  BC.LftCtx.substLifetimesTight_eq hc Γ.frozenLive

theorem LftSubstCompat.le_iff (hc : LftSubstCompat σ Γ) {x y : Lifetime} :
    BC.LftLe (Γ.substLifetimes σ) (some (σ x)) (some (σ y)) ↔ BC.LftLe Γ (some x) (some y) := by
  have := hc
  rw [← hc.tight_eq]
  exact ⟨BC.LftLe.substLifetimesTight_inv, BC.LftLe.substLifetimesTight σ⟩

theorem LftSubstCompat.live_iff (hc : LftSubstCompat σ Γ) {x : Lifetime} :
    BC.LftLive (Γ.substLifetimes σ) (σ x) ↔ BC.LftLive Γ x := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h
    exact hc.live x y hyx.symm hy
  · intro h
    exact Finset.mem_image.mpr ⟨x, h, rfl⟩

theorem LftSubstCompat.dead_iff (hc : LftSubstCompat σ Γ) {a : Option Lifetime} :
    BC.LftDead (Γ.substLifetimes σ) (a.map σ) ↔ BC.LftDead Γ a := by
  rcases a with _ | x
  · exact ⟨fun _ => .empty, fun _ => .empty⟩
  · simp only [Option.map_some, BC.LftDead.some_iff]
    exact not_congr hc.live_iff

/-- Compatibility survives killing a set of lifetimes. -/
theorem LftSubstCompat.killSet (hc : LftSubstCompat σ Γ) (A : Finset Lifetime) :
    LftSubstCompat σ (Γ.killSet A) where
  live := by
    intro γ δ hσ hδ
    simp only [BC.LftLive, BC.LftCtx.killSet, Finset.mem_filter] at hδ ⊢
    exact ⟨hc.live γ δ hσ hδ.1, fun ⟨α, hα, hle⟩ =>
      hδ.2 ⟨α, hα, .trans (hc.lftLe δ γ hσ.symm) hle⟩⟩
  lftLe := fun γ δ hσ => (hc.lftLe γ δ hσ).killSet_mono A

/-- Killing a set of lifetimes commutes with a compatible renaming. -/
theorem LftSubstCompat.killSet_subst (hc : LftSubstCompat σ Γ) (A : Finset Lifetime) :
    (Γ.killSet A).substLifetimes σ = (Γ.substLifetimes σ).killSet (A.image σ) := by
  have hle : ∀ x y : Lifetime, BC.LftLe (Γ.substLifetimes σ) (some (σ x)) (some (σ y)) ↔
      BC.LftLe Γ (some x) (some y) := fun x y => hc.le_iff
  ext x
  · simp only [BC.LftCtx.substLifetimes_live', BC.LftCtx.killSet, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨hy, hnot⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      rintro ⟨_, ⟨z, hz, rfl⟩, hle'⟩
      exact hnot ⟨z, hz, (hle y z).mp hle'⟩
    · rintro ⟨⟨y, hy, rfl⟩, hnot⟩
      exact ⟨y, ⟨hy, fun ⟨z, hz, h⟩ => hnot ⟨σ z, ⟨z, hz, rfl⟩, (hle y z).mpr h⟩⟩, rfl⟩
  · simp only [BC.LftCtx.substLifetimes_frozen', BC.LftCtx.killSet, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨hy, hnot⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      rintro ⟨_, ⟨z, hz, rfl⟩, hle'⟩
      exact hnot ⟨z, hz, (hle y z).mp hle'⟩
    · rintro ⟨⟨y, hy, rfl⟩, hnot⟩
      exact ⟨y, ⟨hy, fun ⟨z, hz, h⟩ => hnot ⟨σ z, ⟨z, hz, rfl⟩, (hle y z).mpr h⟩⟩, rfl⟩
  · simp only [BC.LftCtx.substLifetimes_constraints', BC.LftCtx.killSet, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨c, ⟨hc', hnot⟩, rfl⟩
      refine ⟨⟨c, hc', rfl⟩, ?_⟩
      rintro ⟨_, ⟨z, hz, rfl⟩, hle'⟩
      rcases hle' with h | h
      · exact hnot ⟨z, hz, Or.inl ((hle c.shorter z).mp h)⟩
      · exact hnot ⟨z, hz, Or.inr ((hle c.longer z).mp h)⟩
    · rintro ⟨⟨c, hc', rfl⟩, hnot⟩
      refine ⟨c, ⟨hc', fun ⟨z, hz, h⟩ => hnot ⟨σ z, ⟨z, hz, rfl⟩, ?_⟩⟩, rfl⟩
      rcases h with h | h
      · exact Or.inl ((hle c.shorter z).mpr h)
      · exact Or.inr ((hle c.longer z).mpr h)

/-- The live lifetimes of the renamed extension before its kill. -/
private theorem extendPre_subst_live (βs : List Lifetime) (C : List BC.LftOptConstraint) :
    ((Γ.substLifetimes σ).extendPre (βs.map σ) (BC.LftOptConstraint.substLifetimes σ C)).live =
      (Γ.extendPre βs C).live.image σ := by
  ext x
  rw [BC.LftCtx.mem_extendPre_live, Finset.mem_image]
  simp only [BC.LftCtx.substLifetimes_live', Finset.mem_image, List.mem_map,
    BC.LftCtx.mem_extendPre_live]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, Or.inl ha, rfl⟩
    · exact ⟨a, Or.inr ha, rfl⟩
  · rintro ⟨a, ha | ha, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩

/-- Extending before the kill commutes with a renaming compatible with the result. -/
theorem LftSubstCompat.extendPre_subst {βs : List Lifetime} {C : List BC.LftOptConstraint}
    (hpre : LftSubstCompat σ (Γ.extendPre βs C)) :
    (Γ.extendPre βs C).substLifetimes σ =
      (Γ.substLifetimes σ).extendPre (βs.map σ) (BC.LftOptConstraint.substLifetimes σ C) := by
  have hlive := extendPre_subst_live (Γ := Γ) (σ := σ) βs C
  refine BC.LftCtx.ext hlive.symm rfl ?_
  ext ⟨u', v'⟩
  simp only [BC.LftCtx.substLifetimes_constraints', Finset.mem_image]
  constructor
  · rintro ⟨⟨u, v⟩, hc, he⟩
    simp only [BC.LftConstraint.substLifetimes, BC.LftConstraint.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rcases BC.LftCtx.mem_extendPre_constraints hc with h | ⟨⟨c, hcC, hu, hv⟩, hul, hvl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨u, v⟩, h, rfl⟩)
    · refine BC.LftCtx.mem_extendPre_constraints_of
        (BC.LftOptConstraint.mem_substLifetimes.mpr ⟨c, hcC, rfl⟩) (by simp [hu]) (by simp [hv])
        ?_ ?_
      · rw [hlive]; exact Finset.mem_image_of_mem σ hul
      · rw [hlive]; exact Finset.mem_image_of_mem σ hvl
  · intro h
    rcases BC.LftCtx.mem_extendPre_constraints h with h | ⟨⟨c', hc', hu, hv⟩, hul, hvl⟩
    · obtain ⟨c, hc, he⟩ := Finset.mem_image.mp h
      exact ⟨c, Finset.mem_union_left _ hc, he⟩
    · obtain ⟨c, hc, rfl⟩ := BC.LftOptConstraint.mem_substLifetimes.mp hc'
      obtain ⟨u, hu₀, rfl⟩ := Option.map_eq_some_iff.mp hu
      obtain ⟨v, hv₀, rfl⟩ := Option.map_eq_some_iff.mp hv
      rw [hlive] at hul hvl
      obtain ⟨u₁, hu₁, hu₁e⟩ := Finset.mem_image.mp hul
      obtain ⟨v₁, hv₁, hv₁e⟩ := Finset.mem_image.mp hvl
      exact ⟨⟨u, v⟩, BC.LftCtx.mem_extendPre_constraints_of hc hu₀ hv₀
        (hpre.live u u₁ hu₁e.symm hu₁) (hpre.live v v₁ hv₁e.symm hv₁), rfl⟩

/-- **Extending a context commutes with a compatible renaming**, compatible with the
    extension before its kill. -/
theorem LftSubstCompat.extend_subst {βs : List Lifetime} {C : List BC.LftOptConstraint}
    (hpre : LftSubstCompat σ (Γ.extendPre βs C)) :
    (Γ.extend βs C).substLifetimes σ =
      (Γ.substLifetimes σ).extend (βs.map σ) (BC.LftOptConstraint.substLifetimes σ C) := by
  have hpreEq := hpre.extendPre_subst
  rw [BC.LftCtx.extend_eq_killSet, BC.LftCtx.extend_eq_killSet, hpre.killSet_subst, hpreEq]
  congr 1
  ext x
  simp only [Finset.mem_image, BC.LftCtx.mem_extendKilled]
  constructor
  · rintro ⟨y, ⟨hy, c, hc, hs, hd⟩, rfl⟩
    refine ⟨?_, _, BC.LftOptConstraint.mem_substLifetimes.mpr ⟨c, hc, rfl⟩, by simp [hs], ?_⟩
    · rw [← hpreEq]
      exact Finset.mem_image_of_mem σ hy
    · rw [← hpreEq]
      exact hpre.dead_iff.mpr hd
  · rintro ⟨hx, c', hc', hs, hd⟩
    rw [← hpreEq] at hx hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c, hc, rfl⟩ := BC.LftOptConstraint.mem_substLifetimes.mp hc'
    obtain ⟨u, hu, hue⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨u, ⟨hpre.live u w hue hw, c, hc, hu, hpre.dead_iff.mp hd⟩, hue⟩

/-- Renamings agreeing on the live lifetimes rename a context alike. -/
theorem BC.LftCtx.substLifetimes_congr_live {σ' : Lifetime → Lifetime}
    (h : ∀ x ∈ Γ.live, σ' x = σ x) : Γ.substLifetimes σ' = Γ.substLifetimes σ := by
  refine BC.LftCtx.ext ?_ ?_ ?_
  · exact Finset.image_congr fun x hx => h x hx
  · exact Finset.image_congr fun x hx => h x (Γ.frozenLive hx)
  · refine Finset.image_congr fun c hc => ?_
    have := Γ.liveValid c hc
    simp only [BC.LftConstraint.substLifetimes, h _ this.1, h _ this.2]

/-- **The renaming of an opened function-pointer premise.** For a renaming `σ`
    compatible with `Γ` and lifetimes `β⃗` opened fresh for `Γ` and for the lifetimes `R`
    of the pointers (which contain those of the constraints `C'`), there are lifetimes `γ⃗`
    fresh for the renamed context and for `σ(R)`, and a renaming `σ'` agreeing with `σ`
    on `R`, sending `β⃗` to `γ⃗`, compatible with the extended context
    `Γ ∪ {β⃗, open(β⃗, C')}`, whose image is the extension of the renamed context
    `σ(Γ) ∪ {γ⃗, open(γ⃗, σ(C'))}`. The lifetimes outside `R` and `Γ` whose `σ`-image
    falls in `γ⃗` are sent to a fresh dead lifetime `ω` instead (they are dead, and
    must not be identified with the live `β⃗`); in particular only `β⃗` is sent into `γ⃗`.
    The target lifetimes `γ⃗` are given. -/
theorem LftSubstCompat.fnPtr_renaming_to (hc : LftSubstCompat σ Γ) {n : Nat}
    {βs : List Lifetime} {C' : List BC.LftVarConstraint} {R : Finset Lifetime}
    (γs : List Lifetime)
    (hR : ∀ x ∈ BC.LftVarConstraint.lifetimes C', x ∈ R)
    (hfr : BC.Fresh n βs (Γ.lifetimes ∪ R))
    (hγs : BC.Fresh n γs ((Γ.substLifetimes σ).lifetimes ∪ R.image σ)) :
    ∃ σ' : Lifetime → Lifetime,
      βs.map σ' = γs ∧ (∀ x ∈ R, σ' x = σ x) ∧ (∀ x ∈ Γ.live, σ' x = σ x) ∧
      (∀ x, x ∉ βs → σ' x ∉ γs) ∧ (∀ x, ∀ y ∈ R, σ' x = σ y → σ x = σ y) ∧
      ∃ hc' : LftSubstCompat σ'
          (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C')),
        BC.LftCtx.substLifetimesTight σ'
            (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C')) (hc := hc') =
          (Γ.substLifetimes σ).extend γs (BC.LftVarConstraint.openFree (γs.map some)
            (BC.LftVarConstraint.substLifetimes σ C')) := by
  obtain ⟨ωs, hωs⟩ := BC.Fresh.exists (Γ.live.image σ ∪ R.image σ ∪ γs.toFinset) 1
  obtain ⟨ω, rfl⟩ := List.length_eq_one_iff.mp hωs.1
  have hω := hωs.not_mem (List.mem_singleton_self ω)
  simp only [Finset.mem_union, Finset.mem_image, List.mem_toFinset, not_or] at hω
  obtain ⟨⟨hωΓ, hωR⟩, hωγ⟩ := hω
  let ρ₀ : Lifetime → Lifetime := fun x => if σ x ∈ γs then ω else σ x
  have hlen : βs.length = γs.length := by rw [hfr.1, hγs.1]
  let σ' : Lifetime → Lifetime := fun x => if h : x ∈ βs then
      γs[βs.idxOf x]'(by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr h) else ρ₀ x
  have hσ'out : ∀ x, x ∉ βs → σ' x = ρ₀ x := fun x hx => by simp only [σ', hx, dite_false]
  have hmap : βs.map σ' = γs := by
    apply List.ext_getElem (by simp [hlen])
    intro i h₁ h₂
    simp only [List.getElem_map, σ', dif_pos (List.getElem_mem _)]
    congr 1
    exact hfr.2.1.idxOf_getElem i _
  have hliveL : ∀ x ∈ Γ.live, x ∈ Γ.lifetimes := fun x hx => by
    simp [BC.LftCtx.lifetimes, hx]
  have hσΓ : ∀ x ∈ Γ.live, σ x ∉ γs := fun x hx hm => hγs.not_mem hm
    (Finset.mem_union_left _ (by
      simp only [BC.LftCtx.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inl (Finset.mem_image_of_mem σ hx))))
  have hσR : ∀ x ∈ R, σ x ∉ γs := fun x hx hm => hγs.not_mem hm
    (Finset.mem_union_right _ (Finset.mem_image_of_mem σ hx))
  have hβΓ : ∀ x ∈ βs, x ∉ Γ.live := fun x hx hl =>
    hfr.not_mem hx (Finset.mem_union_left _ (hliveL x hl))
  have hβR : ∀ x ∈ βs, x ∉ R := fun x hx hl => hfr.not_mem hx (Finset.mem_union_right _ hl)
  have hR' : ∀ x ∈ R, σ' x = σ x := fun x hx => by
    rw [hσ'out x (fun h => hβR x h hx)]
    simp only [ρ₀, if_neg (hσR x hx)]
  have hΓ' : ∀ x ∈ Γ.live, σ' x = σ x := fun x hx => by
    rw [hσ'out x (fun h => hβΓ x h hx)]
    simp only [ρ₀, if_neg (hσΓ x hx)]
  have hout : ∀ x, x ∉ βs → σ' x ∉ γs := fun x hx => by
    rw [hσ'out x hx]
    simp only [ρ₀]
    split
    · exact hωγ
    · assumption
  have hin : ∀ x ∈ βs, σ' x ∈ γs := fun x hx => hmap ▸ List.mem_map_of_mem hx
  have hinj : ∀ x ∈ βs, ∀ y ∈ βs, σ' x = σ' y → x = y := by
    have hnd : (βs.map σ').Nodup := hmap ▸ hγs.2.1
    exact fun x hx y hy he => List.inj_on_of_nodup_map hnd hx hy he
  have hωdead : ∀ x, x ∉ βs → σ' x = ω → x ∉ Γ.live := by
    intro x hx he hl
    rw [hσ'out x hx] at he
    simp only [ρ₀] at he
    split at he
    · exact hσΓ x hl (by assumption)
    · exact hωΓ ⟨x, hl, he⟩
  have hagree : ∀ x, x ∉ βs → σ' x ≠ ω → σ' x = σ x := by
    intro x hx hne
    rw [hσ'out x hx] at hne ⊢
    simp only [ρ₀] at hne ⊢
    split at hne
    · exact (hne rfl).elim
    · rw [if_neg (by assumption)]
  let C₁ := BC.LftVarConstraint.openFree (βs.map some) C'
  have hpre : LftSubstCompat σ' (Γ.extendPre βs C₁) := by
    refine ⟨fun γ δ hσ hδ => ?_, fun γ δ hσ => ?_⟩
    · rw [BC.LftLive, BC.LftCtx.mem_extendPre_live] at hδ ⊢
      rcases hδ with hδ | hδ
      · have hδβ : δ ∉ βs := fun h => hβΓ δ h hδ
        have hγβ : γ ∉ βs := fun h => hσΓ δ hδ (by
          rw [← hΓ' δ hδ, ← hσ]; exact hin γ h)
        have hne : σ' γ ≠ ω := fun he => hωΓ ⟨δ, hδ, by rw [← hΓ' δ hδ, ← hσ, he]⟩
        rw [hagree γ hγβ hne, hΓ' δ hδ] at hσ
        exact Or.inl (hc.live γ δ hσ hδ)
      · exact Or.inr (by_contra fun h => hout γ h (hσ ▸ hin δ hδ))
    · by_cases hγβ : γ ∈ βs
      · have hδβ : δ ∈ βs := by_contra fun h => hout δ h (hσ ▸ hin γ hγβ)
        exact .refl (congrArg some (hinj γ hγβ δ hδβ hσ))
      · have hδβ : δ ∉ βs := fun h => hout γ hγβ (hσ ▸ hin δ h)
        have hdeadPre : ∀ x, x ∉ βs → x ∉ Γ.live →
            BC.LftDead (Γ.extendPre βs C₁) (some x) := fun x hxβ hxΓ =>
          .mem fun hm => (BC.LftCtx.mem_extendPre_live.mp hm).elim hxΓ hxβ
        by_cases hω' : σ' γ = ω
        · exact .deadLe (hdeadPre γ hγβ (hωdead γ hγβ hω'))
        · have hδω : σ' δ ≠ ω := fun he => hω' (hσ.trans he)
          rw [hagree γ hγβ hω', hagree δ hδβ hδω] at hσ
          rcases BC.LftLe.dead_or_of_constraints_subset (Γ' := Γ.extendPre βs C₁)
              (fun _ h => Finset.mem_union_left _ h) (hc.lftLe γ δ hσ) with hd | hle
          · exact .deadLe (hdeadPre γ hγβ (BC.LftDead.not_live hd))
          · exact hle
  have hext : LftSubstCompat σ' (Γ.extend βs C₁) := by
    rw [BC.LftCtx.extend_eq_killSet]
    exact hpre.killSet _
  have hmerge : ∀ x, ∀ y ∈ R, σ' x = σ y → σ x = σ y := by
    intro x y hy he
    by_cases hxβ : x ∈ βs
    · exact absurd (he ▸ hin x hxβ) (hσR y hy)
    · rw [hσ'out x hxβ] at he
      simp only [ρ₀] at he
      split at he
      · exact absurd ⟨y, hy, he.symm⟩ hωR
      · exact he
  refine ⟨σ', hmap, hR', hΓ', hout, hmerge, hext, ?_⟩
  rw [hext.tight_eq, hpre.extend_subst, BC.LftCtx.substLifetimes_congr_live hΓ', hmap,
    BC.LftVarConstraint.substLifetimes_openFree, hmap]
  congr 2
  simp only [BC.LftVarConstraint.substLifetimes]
  exact BC.LftVarConstraint.map_rename_congr C' fun x hx => hR' x (hR x hx)

/-- `LftSubstCompat.fnPtr_renaming_to` at lifetimes `γ⃗` chosen fresh, also for `Z`. -/
theorem LftSubstCompat.fnPtr_renaming_avoid (hc : LftSubstCompat σ Γ) {n : Nat}
    {βs : List Lifetime} {C' : List BC.LftVarConstraint} {R : Finset Lifetime}
    (Z : Finset Lifetime)
    (hR : ∀ x ∈ BC.LftVarConstraint.lifetimes C', x ∈ R)
    (hfr : BC.Fresh n βs (Γ.lifetimes ∪ R)) :
    ∃ (γs : List Lifetime) (σ' : Lifetime → Lifetime),
      BC.Fresh n γs ((Γ.substLifetimes σ).lifetimes ∪ R.image σ ∪ Z) ∧
      βs.map σ' = γs ∧ (∀ x ∈ R, σ' x = σ x) ∧ (∀ x ∈ Γ.live, σ' x = σ x) ∧
      ∃ hc' : LftSubstCompat σ'
          (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C')),
        BC.LftCtx.substLifetimesTight σ'
            (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C')) (hc := hc') =
          (Γ.substLifetimes σ).extend γs (BC.LftVarConstraint.openFree (γs.map some)
            (BC.LftVarConstraint.substLifetimes σ C')) := by
  obtain ⟨γs, hγsZ⟩ := BC.Fresh.exists ((Γ.substLifetimes σ).lifetimes ∪ R.image σ ∪ Z) n
  have hγs : BC.Fresh n γs ((Γ.substLifetimes σ).lifetimes ∪ R.image σ) :=
    hγsZ.mono fun x hx => Finset.mem_union_left _ hx
  obtain ⟨σ', hmap, hR', hΓ', -, -, hext, heq⟩ := hc.fnPtr_renaming_to γs hR hfr hγs
  exact ⟨γs, σ', hγsZ, hmap, hR', hΓ', hext, heq⟩

/-- `LftSubstCompat.fnPtr_renaming_avoid` with nothing more to avoid. -/
theorem LftSubstCompat.fnPtr_renaming (hc : LftSubstCompat σ Γ) {n : Nat}
    {βs : List Lifetime} {C' : List BC.LftVarConstraint} {R : Finset Lifetime}
    (hR : ∀ x ∈ BC.LftVarConstraint.lifetimes C', x ∈ R)
    (hfr : BC.Fresh n βs (Γ.lifetimes ∪ R)) :
    ∃ (γs : List Lifetime) (σ' : Lifetime → Lifetime),
      BC.Fresh n γs ((Γ.substLifetimes σ).lifetimes ∪ R.image σ) ∧
      βs.map σ' = γs ∧ (∀ x ∈ R, σ' x = σ x) ∧
      ∃ hc' : LftSubstCompat σ'
          (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C')),
        BC.LftCtx.substLifetimesTight σ'
            (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C')) (hc := hc') =
          (Γ.substLifetimes σ).extend γs (BC.LftVarConstraint.openFree (γs.map some)
            (BC.LftVarConstraint.substLifetimes σ C')) := by
  obtain ⟨γs, σ', hγs, hmap, hR', -, hc', heq⟩ := hc.fnPtr_renaming_avoid ∅ hR hfr
  exact ⟨γs, σ', hγs.mono fun x hx => Finset.mem_union_left _ hx, hmap, hR', hc', heq⟩

end BorrowCheck.LLBCA

end
