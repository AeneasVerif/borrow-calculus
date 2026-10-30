/-
  BorrowCheck.LLBCA.Proofs.Sim.Call.Source.RevealPath — the lifetime contexts of
  InstExists-Reveal in the simulation of BC's Eval-Match-Adt (`source_match_instExists`).

  BC reveals the existential lifetimes of the matched constructor as fresh lifetimes `γ⃗`
  with constraints `C` (BC InstExists-Reveal, `Γc = toBC(Γ) ∪ {γ⃗, C}`). LLBCα renames the
  hidden list `η⃗` of the observed value to `γ⃗` by a permutation `σ` (`exists_reveal_perm`), and
  records `Γ' = {live = σ(Γ).live, frozen = σ(Γ).frozen,
  constraints = {c ∈ σ(Γ).constraints | c.longer ∉ γ⃗} ∪ C, hidden = σ(Γ).hidden ∖ γ⃗}`.
  This file shows that `Γ'` is a lifetime context, that `toBC(Γ') = Γc`, and reduces the
  premise "every constraint of `σ(Γ)` into `γ⃗` holds in `Γ'`" to the fact that every hidden
  constraint `s ≤ η_l` of `Γ` has a visible shorter end below a shared loan crossed by BC's
  path (`exadt-implied-bounds.md` §G.3).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Normalize
public import BorrowCheck.BC.Proofs.HR.Ctx

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The free constraints of a list of BC constraints between optional lifetimes (the
    constraints that `BC.LftCtx.extend` adds). Proof-only. -/
noncomputable def revealConstraints (C : List BC.LftOptConstraint) : Finset BC.LftConstraint :=
  (C.filterMap (fun c =>
    match c.shorter, c.longer with
    | some γ, some γ' => some (⟨γ, γ'⟩ : BC.LftConstraint)
    | _, _ => none)).toFinset

theorem mem_revealConstraints {C : List BC.LftOptConstraint} {c : BC.LftConstraint} :
    c ∈ revealConstraints C ↔ ⟨some c.shorter, some c.longer⟩ ∈ C := by
  simp only [revealConstraints, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, hm⟩
    obtain ⟨ds, dl⟩ := d
    cases ds with
    | none => simp at hm
    | some a =>
        cases dl with
        | none => simp at hm
        | some b =>
            simp only [Option.some.injEq] at hm
            subst hm
            exact hd
  · intro h
    exact ⟨_, h, rfl⟩

/-- The renaming of InstExists-Reveal fixes the lifetimes BC sees: it moves only hidden
    lifetimes, the BC-fresh `γ⃗` and lifetimes outside `F ⊇ Γ.live`. -/
theorem reveal_perm_fixes {Γ : LftCtx} {ηs γs : List Lifetime} {F : Finset Lifetime}
    {σ : Lifetime → Lifetime} (hηh : ∀ e ∈ ηs, e ∈ Γ.hidden)
    (hγ : ∀ g ∈ γs, g ∉ Γ.toBC.live) (hF : Γ.live ⊆ F)
    (hmv : ∀ x, σ x ≠ x → x ∈ ηs ∨ x ∈ γs ∨ x ∉ F) :
    ∀ x ∈ Γ.toBC.live, σ x = x := by
  intro x hx
  by_contra hne
  obtain ⟨hl, hh⟩ := Finset.mem_sdiff.mp hx
  rcases hmv x hne with he | hg | hnF
  · exact hh (hηh x he)
  · exact hγ x hg hx
  · exact hnF (hF hl)

/-- Extending a context without killing anything keeps its orderings from lifetimes other than
    the added ones. -/
theorem extend_leExcept {Γ : BC.LftCtx} {βs : List Lifetime} {C : List BC.LftOptConstraint}
    (hkill : Γ.extendKilled βs C = ∅) :
    BC.Ctx.LeExcept βs.toFinset Γ (Γ.extend βs C) := by
  rw [BC.LftCtx.extend_eq_killSet, hkill, killSet_empty]
  refine ⟨fun c hc => .assum ?_, fun x hx hl => .mem ?_⟩
  · simp only [BC.LftCtx.extendPre, Finset.mem_union]
    exact Or.inl hc
  · rw [BC.LftCtx.mem_extendPre_live]
    rintro (h | h)
    · exact hl h
    · exact hx (List.mem_toFinset.mpr h)

/-- BC's constraints of InstExists-Reveal kill nothing: their longer ends are the new
    lifetimes `γ⃗`. -/
theorem reveal_extendKilled {Γ : BC.LftCtx} {γs : List Lifetime} {C : List BC.LftOptConstraint}
    (hC : ∀ c ∈ C, ∃ «λ» ∈ Γ.live, ∃ g ∈ γs, c = ⟨some «λ», some g⟩) :
    Γ.extendKilled γs C = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨-, c, hc, -, hd⟩ := BC.LftCtx.mem_extendKilled.mp hx
  obtain ⟨l, -, g, hg, rfl⟩ := hC c hc
  cases hd with
  | mem hn => exact hn (BC.LftCtx.mem_extendPre_live.mpr (Or.inr hg))

/-- A renaming fixing the lifetimes BC sees keeps them out of the renamed hidden lifetimes. -/
theorem reveal_visible_not_hidden {Γ : LftCtx} {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ) (hfix : ∀ x ∈ Γ.toBC.live, σ x = x) :
    ∀ x ∈ Γ.toBC.live, x ∉ (Γ.substInj σ hinj).hidden := by
  intro x hx hm
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
  have : y = x := hinj (hyx.trans (hfix x hx).symm)
  exact (Finset.mem_sdiff.mp hx).2 (this ▸ hy)

/-- **The context of InstExists-Reveal.** For `Γ₀ = σ(Γ)` (with `σ` fixing the lifetimes BC
    sees, mapping the hidden `η⃗` to the BC-fresh `γ⃗`) and BC's constraints `C` from live
    lifetimes BC sees into `γ⃗`, the record `Γ'` of InstExists-Reveal (with `C_H = ∅`) is a
    lifetime context, and BC sees it as `toBC(Γ) ∪ {γ⃗, C}`. -/
theorem reveal_ctx {Γ : LftCtx} {ηs γs : List Lifetime} {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ) (hfix : ∀ x ∈ Γ.toBC.live, σ x = x)
    (hηh : ∀ e ∈ ηs, e ∈ Γ.hidden) (hlen : γs.length = ηs.length)
    (hσ : ∀ l (hl : l < ηs.length) (hl' : l < γs.length), σ ηs[l] = γs[l])
    (hγ : ∀ g ∈ γs, g ∉ Γ.toBC.live)
    {C : List BC.LftOptConstraint}
    (hC : ∀ c ∈ C, ∃ «λ» ∈ Γ.toBC.live, ∃ g ∈ γs, c = ⟨some «λ», some g⟩) :
    ∃ Γ' : LftCtx,
      Γ'.IsRecord (Γ.substInj σ hinj).live (Γ.substInj σ hinj).frozen
        ((Γ.substInj σ hinj).constraints.filter (fun c => c.longer ∉ γs.toFinset) ∪
          revealConstraints C ∪ ∅)
        ((Γ.substInj σ hinj).hidden \ γs.toFinset) ∧
      Γ'.toBC = Γ.toBC.extend γs C := by
  set Γ₀ := Γ.substInj σ hinj with hΓ₀
  have hγη : ∀ g ∈ γs, ∃ e ∈ ηs, σ e = g := by
    intro g hg
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hg
    exact ⟨ηs[l]'(hlen ▸ hl), List.getElem_mem _, hσ l (hlen ▸ hl) hl⟩
  have hγh₀ : ∀ g ∈ γs, g ∈ Γ₀.hidden := by
    intro g hg
    obtain ⟨e, he, rfl⟩ := hγη g hg
    exact Finset.mem_image_of_mem σ (hηh e he)
  have hγl₀ : ∀ g ∈ γs, g ∈ Γ₀.live := fun g hg => Γ₀.hiddenLive (hγh₀ g hg)
  have hvis₀ : ∀ x ∈ Γ.toBC.live, x ∈ Γ₀.live ∧ x ∉ Γ₀.hidden := by
    intro x hx
    obtain ⟨hl, hh⟩ := Finset.mem_sdiff.mp hx
    refine ⟨?_, ?_⟩
    · change x ∈ Γ.live.image σ
      exact hfix x hx ▸ Finset.mem_image_of_mem σ hl
    · exact reveal_visible_not_hidden hinj hfix x hx
  have hCmem : ∀ c ∈ revealConstraints C, c.shorter ∈ Γ.toBC.live ∧ c.longer ∈ γs := by
    intro c hc
    obtain ⟨l, hl, g, hg, he⟩ := hC _ (mem_revealConstraints.mp hc)
    simp only [BC.LftOptConstraint.mk.injEq, Option.some.injEq] at he
    exact ⟨he.1 ▸ hl, he.2 ▸ hg⟩
  let Γ' : LftCtx :=
    { live := Γ₀.live
      frozen := Γ₀.frozen
      constraints := Γ₀.constraints.filter (fun c => c.longer ∉ γs.toFinset) ∪
        revealConstraints C ∪ ∅
      frozenLive := Γ₀.frozenLive
      liveValid := by
        intro c hc
        simp only [Finset.union_empty, Finset.mem_union, Finset.mem_filter] at hc
        rcases hc with ⟨hc, -⟩ | hc
        · exact Γ₀.liveValid c hc
        · obtain ⟨hs, hl⟩ := hCmem c hc
          exact ⟨(hvis₀ _ hs).1, hγl₀ _ hl⟩
      hidden := Γ₀.hidden \ γs.toFinset
      hiddenLive := fun x hx => Γ₀.hiddenLive (Finset.mem_sdiff.mp hx).1
      hiddenFrozen := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨hh, hf⟩ := Finset.mem_inter.mp hx
        have h := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hh).1, hf⟩
        rw [Γ₀.hiddenFrozen] at h
        exact Finset.notMem_empty x h
      hiddenConstraints := by
        intro c hc hs
        simp only [Finset.union_empty, Finset.mem_union, Finset.mem_filter] at hc
        rcases hc with ⟨hc, hl⟩ | hc
        · exact Finset.mem_sdiff.mpr
            ⟨Γ₀.hiddenConstraints c hc (Finset.mem_sdiff.mp hs).1, hl⟩
        · exact ((hvis₀ _ (hCmem c hc).1).2 (Finset.mem_sdiff.mp hs).1).elim }
  refine ⟨Γ', ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  have hkill : Γ.toBC.extendKilled γs C = ∅ := reveal_extendKilled hC
  have hfrozen₀ : Γ₀.frozen = Γ.frozen := by
    change Γ.frozen.image σ = Γ.frozen
    conv_rhs => rw [← Finset.image_id (s := Γ.frozen)]
    apply Finset.image_congr
    intro x hx
    exact hfix x (Γ.toBC.frozenLive hx)
  rw [BC.LftCtx.extend_eq_killSet, hkill, killSet_empty]
  apply BC.LftCtx.ext
  · -- live
    ext x
    simp only [LftCtx.toBC, Γ', BC.LftCtx.extendPre, Finset.mem_sdiff, Finset.mem_union,
      List.mem_toFinset]
    constructor
    · rintro ⟨hl, hnh⟩
      by_cases hxγ : x ∈ γs
      · exact Or.inr hxγ
      · have hxh : x ∉ Γ₀.hidden := fun h => hnh ⟨h, hxγ⟩
        refine Or.inl ⟨?_, ?_⟩
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hl
          have hyh : y ∉ Γ.hidden := fun h => hxh (Finset.mem_image_of_mem σ h)
          rw [hfix y (Finset.mem_sdiff.mpr ⟨hy, hyh⟩)]
          exact hy
        · intro h
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hl
          have hyh : y ∉ Γ.hidden := fun h => hxh (Finset.mem_image_of_mem σ h)
          rw [hfix y (Finset.mem_sdiff.mpr ⟨hy, hyh⟩)] at h
          exact hyh h
    · rintro (⟨hl, hh⟩ | hg)
      · obtain ⟨h₁, h₂⟩ := hvis₀ x (Finset.mem_sdiff.mpr ⟨hl, hh⟩)
        exact ⟨h₁, fun h => h₂ h.1⟩
      · exact ⟨hγl₀ x hg, fun h => h.2 hg⟩
  · -- frozen
    exact hfrozen₀
  · -- constraints
    ext c
    simp only [LftCtx.toBC, Γ', BC.LftCtx.extendPre, Finset.union_empty, Finset.mem_union,
      Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset, not_and, not_not]
    have hRC : c ∈ revealConstraints C ↔ c ∈ List.filterMap (fun c =>
        match c.shorter, c.longer with
        | some γ, some γ' => some (⟨γ, γ'⟩ : BC.LftConstraint)
        | _, _ => none) C := by
      simp only [revealConstraints, List.mem_toFinset]
      exact Iff.rfl
    have hfixc : ∀ c₀ ∈ Γ.constraints, c₀.shorter ∉ Γ.hidden → c₀.longer ∉ Γ.hidden →
        BC.LftConstraint.substLifetimes σ c₀ = c₀ := by
      intro c₀ hc₀ hs hl
      have hs' : c₀.shorter ∈ Γ.toBC.live := Finset.mem_sdiff.mpr ⟨(Γ.liveValid c₀ hc₀).1, hs⟩
      have hl' : c₀.longer ∈ Γ.toBC.live := Finset.mem_sdiff.mpr ⟨(Γ.liveValid c₀ hc₀).2, hl⟩
      obtain ⟨a, b⟩ := c₀
      simp only [BC.LftConstraint.substLifetimes, hfix a hs', hfix b hl']
    have hmem₀ : c ∈ Γ₀.constraints ↔
        ∃ c₀ ∈ Γ.constraints, BC.LftConstraint.substLifetimes σ c₀ = c := by
      change c ∈ Γ.constraints.image _ ↔ _
      rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨hc, hlγ⟩ | hc, hsh, hlh⟩
      · have hlh' : c.longer ∉ Γ₀.hidden := fun h => hlγ (hlh h)
        have hsh' : c.shorter ∉ Γ₀.hidden := fun h => hlh' (Γ₀.hiddenConstraints c hc h)
        obtain ⟨c₀, hc₀, rfl⟩ := hmem₀.mp hc
        have hs₀ : c₀.shorter ∉ Γ.hidden := fun h => hsh' (Finset.mem_image_of_mem σ h)
        have hl₀ : c₀.longer ∉ Γ.hidden := fun h => hlh' (Finset.mem_image_of_mem σ h)
        rw [hfixc c₀ hc₀ hs₀ hl₀]
        exact Or.inl ⟨hc₀, hs₀, hl₀⟩
      · obtain ⟨hs, hl⟩ := hCmem c hc
        obtain ⟨hs₁, hs₂⟩ := Finset.mem_sdiff.mp hs
        exact Or.inr ⟨hRC.mp hc, Or.inl ⟨hs₁, hs₂⟩, Or.inr hl⟩
    · rintro (⟨hc, hs, hl⟩ | ⟨hc, -, -⟩)
      · have hsv : c.shorter ∈ Γ.toBC.live := Finset.mem_sdiff.mpr ⟨(Γ.liveValid c hc).1, hs⟩
        have hlv : c.longer ∈ Γ.toBC.live := Finset.mem_sdiff.mpr ⟨(Γ.liveValid c hc).2, hl⟩
        refine ⟨Or.inl ⟨hmem₀.mpr ⟨c, hc, hfixc c hc hs hl⟩, fun h => hγ _ h hlv⟩,
          fun h => ((hvis₀ _ hsv).2 h).elim, fun h => ((hvis₀ _ hlv).2 h).elim⟩
      · have hc' := hRC.mpr hc
        obtain ⟨hs, hl⟩ := hCmem c hc'
        exact ⟨Or.inr hc', fun h => ((hvis₀ _ hs).2 h).elim, fun _ => hl⟩

/-- **The constraints into `γ⃗` hold after the reveal.** A constraint of `σ(Γ)` into `γ⃗` is the
    renaming `σ(s) ≤ γ_l` of a hidden constraint `s ≤ η_l` of `Γ`. If `s` is visible and below,
    in `toBC(Γ)`, a lifetime `ρ` that `toBC(Γ')` puts below every `γ_l` (BC's premise on the
    shared loans crossed by the matched place), then `σ(s) = s` and `Γ' ⊢ s ≤ γ_l`. -/
theorem reveal_hle {Γ Γ' : LftCtx} {ηs γs : List Lifetime} {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ) (hfix : ∀ x ∈ Γ.toBC.live, σ x = x)
    (hlen : γs.length = ηs.length)
    (hσ : ∀ l (hl : l < ηs.length) (hl' : l < γs.length), σ ηs[l] = γs[l])
    (hηh : ∀ e ∈ ηs, e ∈ Γ.hidden) (hγ : ∀ g ∈ γs, g ∉ Γ.toBC.live)
    {P : Option Lifetime → Prop}
    (hcore : ∀ c ∈ Γ.hconstraints, c.longer ∈ ηs → c.shorter ∉ Γ.hidden ∧
      ∃ ρ, P ρ ∧ BC.LftLe Γ.toBC (some c.shorter) ρ)
    (hlive : ∀ ρ, P ρ → ∀ l (hl : l < γs.length), BC.LftLe Γ'.toBC ρ (some γs[l]))
    (hleE : BC.Ctx.LeExcept γs.toFinset Γ.toBC Γ'.toBC)
    (hvis' : ∀ x ∈ Γ.toBC.live, x ∉ Γ'.hidden) :
    ∀ c ∈ (Γ.substInj σ hinj).constraints, c.longer ∈ γs →
      BC.LftLe Γ' (some c.shorter) (some c.longer) := by
  intro c hc hcl
  obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨l, hl, hlγ⟩ := List.getElem_of_mem hcl
  have hlη : l < ηs.length := hlen ▸ hl
  have hlong : c₀.longer = ηs[l] := hinj (by
    rw [hσ l hlη hl]
    exact hlγ.symm)
  have hη : c₀.longer ∈ ηs := hlong ▸ List.getElem_mem _
  have hhc : c₀ ∈ Γ.hconstraints := Finset.mem_filter.mpr ⟨hc₀, hηh _ hη⟩
  obtain ⟨hsh, ρ, hP, hsρ⟩ := hcore c₀ hhc hη
  have hsv : c₀.shorter ∈ Γ.toBC.live :=
    Finset.mem_sdiff.mpr ⟨(Γ.liveValid c₀ hc₀).1, hsh⟩
  have hsfix : σ c₀.shorter = c₀.shorter := hfix _ hsv
  have hav : BC.LftAvoids γs.toFinset (some c₀.shorter) := by
    intro z hz he
    cases he
    exact hγ _ (List.mem_toFinset.mp hz) hsv
  have h₁ : BC.LftLe Γ'.toBC (some c₀.shorter) ρ := hleE.lftLe hsρ hav
  have h₂ : BC.LftLe Γ'.toBC (some c₀.shorter) (some γs[l]) := h₁.trans (hlive ρ hP l hl)
  have h₃ := LftLe.of_toBC_not_hidden (hvis' _ hsv) h₂
  have hlong' : σ c₀.longer = γs[l] := by rw [hlong, hσ l hlη hl]
  change BC.LftLe Γ' (some (σ c₀.shorter)) (some (σ c₀.longer))
  rw [hsfix, hlong']
  exact h₃

end BorrowCheck.LLBCA.Call

end
