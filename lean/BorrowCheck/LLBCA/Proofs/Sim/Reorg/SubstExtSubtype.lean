/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstExtSubtype — the extended kill-step of
  Forgettable-MutableBorrow / -ReservedLoan along a lifetime substitution `σ` with
  `LftSubstCompat σ Ξ`: an instance of the extended collapse `ExtSubtype.collapses`.

  `σ` is arbitrary (not cofinitely the identity), so the morphism used is a finite
  modification `σ'` of `σ`, which agrees with `σ` on the lifetimes of `Ξ`, of the hide set
  and of the two endpoints. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstCompat
public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Collapse
public import BorrowCheck.BC.Proofs.HR.Ctx

@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

/-- The tight image of `Ξ` along `σ` is the target of a collapse morphism from `Ξ`,
    along a finite modification `σ'` of `σ` which agrees with `σ` on a finite set `S`
    containing the lifetimes of `Ξ`. -/
theorem LftSubstCompat.exists_lftMorph {σ : Lifetime → Lifetime} {Ξ : BC.LftCtx}
    [hc : LftSubstCompat σ Ξ] (S : Finset Lifetime) (hS : Ξ.lifetimes ⊆ S) :
    ∃ σ' : Lifetime → Lifetime, (∀ x ∈ S, σ' x = σ x) ∧
      (∀ x, σ' x ∈ S.image σ → x ∈ S) ∧
      BC.LftMorph (Option.map σ') Ξ (BC.LftCtx.substLifetimesTight σ Ξ) := by
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset (S ∪ S.image σ)
  simp only [Finset.mem_union, not_or] at hd
  obtain ⟨hdS, hdσS⟩ := hd
  let σ' : Lifetime → Lifetime := fun z => if z ∈ S then σ z else if z ∈ S.image σ then d else z
  have hS' : ∀ x ∈ S, σ' x = σ x := fun x hx => if_pos hx
  have hσS : ∀ x, x ∉ S → x ∈ S.image σ → σ' x = d := fun x hx hx' => by
    simp only [σ', if_neg hx, if_pos hx']
  have hout : ∀ x, x ∉ S → x ∉ S.image σ → σ' x = x := fun x hx hx' => by
    simp only [σ', if_neg hx, if_neg hx']
  have hlive : ∀ x, x ∈ (BC.LftCtx.substLifetimesTight σ Ξ).live → x ∈ S.image σ := by
    intro x hx
    obtain ⟨⟨γ, hγ, rfl⟩, -⟩ := (BC.LftCtx.mem_substSet _ _ _).mp hx
    exact Finset.mem_image_of_mem σ
      (hS (Finset.mem_union_left _ (Finset.mem_union_left _ hγ)))
  have hback : ∀ x, σ' x ∈ S.image σ → x ∈ S := by
    intro x hx
    by_contra hxS
    by_cases hx' : x ∈ S.image σ
    · rw [hσS x hxS hx'] at hx
      exact hdσS hx
    · rw [hout x hxS hx'] at hx
      exact hx' hx
  refine ⟨σ', hS', hback, ⟨fun k hk => ?_, fun x hx => ?_, rfl, ⟨insert d (S ∪ S.image σ), fun x hx => ?_⟩⟩⟩
  · have hks : k.shorter ∈ S := hS (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk)))
    have hkl : k.longer ∈ S := hS (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)))
    simp only [Option.map_some, hS' _ hks, hS' _ hkl]
    exact .assum (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
  · simp only [Option.map_some]
    by_cases hxS : x ∈ S
    · rw [hS' x hxS]
      exact BC.LftDead.substLifetimesTight σ (.mem hx)
    · by_cases hx' : x ∈ S.image σ
      · rw [hσS x hxS hx']
        exact .mem (fun hl => hdσS (hlive d hl))
      · rw [hout x hxS hx']
        exact .mem (fun hl => hx' (hlive x hl))
  · simp only [Finset.mem_insert, Finset.mem_union, not_or] at hx
    obtain ⟨hxd, hx⟩ := hx
    refine ⟨by simp only [Option.map_some, hout x hx.1 hx.2], fun a ha => ?_⟩
    rcases a with _ | a
    · cases ha
    · simp only [Option.map_some, Option.some.injEq] at ha
      have haS : a ∉ S := fun haS => hx.2 (by
        rw [← ha, hS' a haS]
        exact Finset.mem_image_of_mem σ haS)
      by_cases ha' : a ∈ S.image σ
      · rw [hσS a haS ha'] at ha
        exact absurd ha.symm hxd
      · rw [hout a haS ha'] at ha
        rw [ha]

/-- The extended kill-step along a substitution `σ` compatible with `Ξ`, when `σ` is
    injective on the hide set `H` (no other lifetime is mapped onto `σ(H)`) and the
    lifetimes of `H` are unconstrained in `Ξ`. -/
theorem ExtSubtype.substLifetimesTight {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {σ : Lifetime → Lifetime} {Ξ : BC.LftCtx} [hc : LftSubstCompat σ Ξ] {H : Finset Lifetime}
    {m : BC.SubtypeMode} {τ τ' : BC.Value}
    (hinj : ∀ x ∈ H, ∀ y, σ y = σ x → y = x) (hun : ∀ x ∈ H, Ξ.Unconstrained x)
    (h : ExtSubtype .permissive D Δ ⟨Ξ, H, ∅, ∅⟩ ∅ m τ τ') :
    ExtSubtype .permissive D Δ ⟨BC.LftCtx.substLifetimesTight σ Ξ, H.image σ, ∅, ∅⟩ ∅ m
      (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  obtain ⟨σ', hσ', hback, hm⟩ := LftSubstCompat.exists_lftMorph (σ := σ) (Ξ := Ξ)
    (Ξ.lifetimes ∪ H ∪ τ.allLifetimes ∪ τ'.allLifetimes)
    (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  have hH : ∀ x ∈ H, σ' x = σ x := fun x hx =>
    hσ' x (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
  have hM : BC.ExtMorph σ' ⟨Ξ, H, ∅, ∅⟩ ⟨BC.LftCtx.substLifetimesTight σ Ξ, H.image σ, ∅, ∅⟩ := by
    refine ⟨hm, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
      fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx hl => ?_, fun x hx => ?_⟩
    · exact absurd hx (Finset.notMem_empty _)
    · change σ' x ∈ H.image σ at hx
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
      have hxS := hback x (Finset.mem_image.mpr ⟨z, Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ hz)), hzx⟩)
      rw [hσ' x hxS] at hzx
      exact Or.inl (hinj z hz x hzx.symm ▸ hz)
    · exact absurd hx (Finset.notMem_empty _)
    · change σ' x ∈ H.image σ
      rw [hH x hx]
      exact Finset.mem_image_of_mem σ hx
    · exact absurd hx (Finset.notMem_empty _)
    · simp only [BC.ExtLftCtx.exists, Finset.union_empty] at hx hy
      rw [hH x hx, hH y hy] at hxy
      exact hinj y hy x hxy
    · simp only [BC.ExtLftCtx.exists, Finset.union_empty] at hx
      change (BC.LftCtx.substLifetimesTight σ Ξ).Unconstrained (σ' x)
      rw [hH x hx]
      refine ⟨BC.LftLive.substLifetimesTight hc (hun x hx).1, fun c hc' heq => ?_⟩
      obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc'
      have he := (hun x hx).2 c₀ hc₀ (hinj x hx c₀.shorter heq)
      simp only [BC.LftConstraint.substLifetimes, he]
    · simp only [BC.ExtLftCtx.exists, Finset.union_empty] at hx
      exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (hun x hx).1))
  have h' := h.collapses hM (Α' := ∅) (fun β hβ => absurd hβ (Finset.notMem_empty _))
  rwa [BC.Value.substLifetimes_congr τ (fun x hx => hσ' x (Finset.mem_union_left _
      (Finset.mem_union_right _ hx))),
    BC.Value.substLifetimes_congr τ' (fun x hx => hσ' x (Finset.mem_union_right _ hx))] at h'

/-- An unconstrained lifetime on which `σ` is injective stays unconstrained in the tight
    image. -/
theorem BC.LftCtx.Unconstrained.substLifetimesTight {σ : Lifetime → Lifetime}
    {Ξ : BC.LftCtx} [hc : LftSubstCompat σ Ξ] {x : Lifetime}
    (hinj : ∀ y, σ y = σ x → y = x) (hu : Ξ.Unconstrained x) :
    (BC.LftCtx.substLifetimesTight σ Ξ).Unconstrained (σ x) := by
  refine ⟨BC.LftLive.substLifetimesTight hc hu.1, fun c hc' heq => ?_⟩
  obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc'
  have he := hu.2 c₀ hc₀ (hinj c₀.shorter heq)
  simp only [BC.LftConstraint.substLifetimes, he]

/-- Adding constraints weakens a BC lifetime context. -/
theorem BC.Ctx.Le.self_extend_nil (Ξ : BC.LftCtx) (C : List BC.LftOptConstraint) :
    BC.Ctx.Le Ξ (Ξ.extend [] C) := by
  have he : Ξ.extend [] [] = Ξ := by
    cases Ξ
    simp [BC.LftCtx.extend, BC.LftCtx.killSet]
  have h := BC.Ctx.Le.addLives_extend Ξ [] C
  rw [BC.LftCtx.addLives, he] at h
  exact h

/-- `Ξ ∪ {β^? ≤ η | η ∈ L}` kills nothing when the lifetimes of `L` are live. -/
theorem BC.LftCtx.extend_leSet_eq_pre {Ξ : BC.LftCtx} {β : Option Lifetime}
    {L : Finset Lifetime} (hL : ∀ η ∈ L, η ∈ Ξ.live) :
    Ξ.extend [] (LftOptConstraint.leSet β L) = Ξ.extendPre [] (LftOptConstraint.leSet β L) := by
  rw [BC.LftCtx.extend_eq_killSet]
  have hk : Ξ.extendKilled [] (LftOptConstraint.leSet β L) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨-, c, hc, -, hd⟩ := BC.LftCtx.mem_extendKilled.mp hx
    simp only [LftOptConstraint.leSet, List.mem_map, Finset.mem_toList] at hc
    obtain ⟨η, hη, rfl⟩ := hc
    exact BC.LftDead.some_iff.mp hd
      (BC.LftCtx.mem_extendPre_live.mpr (Or.inl (hL η hη)))
  rw [hk]
  apply BC.LftCtx.ext
  · simp [BC.LftCtx.killSet]
  · simp [BC.LftCtx.killSet]
  · simp [BC.LftCtx.killSet]

/-- `LftSubstCompat` for `Ξ ∪ {β^? ≤ η | η ∈ L}` when the lifetimes of `L` are live. -/
theorem LftSubstCompat.extend_leSet {σ : Lifetime → Lifetime} {Ξ : BC.LftCtx}
    [hc : LftSubstCompat σ Ξ] {β : Option Lifetime} {L : Finset Lifetime}
    (hL : ∀ η ∈ L, η ∈ Ξ.live) :
    LftSubstCompat σ (Ξ.extend [] (LftOptConstraint.leSet β L)) where
  live := by
    intro γ δ hσ hδ
    change δ ∈ (Ξ.extend [] _).live at hδ
    change γ ∈ (Ξ.extend [] _).live
    rw [BC.LftCtx.extend_leSet_eq_pre hL, BC.LftCtx.mem_extendPre_live] at hδ ⊢
    rcases hδ with hδ | hδ
    · exact Or.inl (hc.live γ δ hσ hδ)
    · cases hδ
  lftLe := fun γ δ hσ => (BC.Ctx.Le.self_extend_nil Ξ _).lftLe (hc.lftLe γ δ hσ)

/-- The tight image of `Ξ ∪ {β^? ≤ η | η ∈ L}` is weaker than
    `σ(Ξ) ∪ {σ(β^?) ≤ η | η ∈ σ(L)}`. -/
theorem BC.Ctx.Le.substLifetimesTight_extend_leSet {σ : Lifetime → Lifetime}
    {Ξ : BC.LftCtx} [hc : LftSubstCompat σ Ξ] {β : Option Lifetime} {L : Finset Lifetime}
    (hL : ∀ η ∈ L, η ∈ Ξ.live) :
    BC.Ctx.Le
      (BC.LftCtx.substLifetimesTight σ (Ξ.extend [] (LftOptConstraint.leSet β L))
        (hc := LftSubstCompat.extend_leSet hL))
      ((BC.LftCtx.substLifetimesTight σ Ξ).extend []
        (LftOptConstraint.leSet (β.map σ) (L.image σ))) := by
  have hle := BC.Ctx.Le.self_extend_nil (BC.LftCtx.substLifetimesTight σ Ξ)
    (LftOptConstraint.leSet (β.map σ) (L.image σ))
  have hlive : (Ξ.extend [] (LftOptConstraint.leSet β L)).live = Ξ.live := by
    rw [BC.LftCtx.extend_leSet_eq_pre hL]
    ext x
    rw [BC.LftCtx.mem_extendPre_live]
    simp
  refine ⟨fun k hk => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨u, v⟩, hk₀, rfl⟩ := Finset.mem_image.mp hk
    have hk₀' : (⟨u, v⟩ : BC.LftConstraint) ∈
        (Ξ.extendPre [] (LftOptConstraint.leSet β L)).constraints := by
      rw [← BC.LftCtx.extend_leSet_eq_pre hL]
      exact hk₀
    rcases BC.LftCtx.mem_extendPre_constraints hk₀' with hΞ | ⟨⟨c, hcC, hu, hv⟩, hul, hvl⟩
    · exact hle.lftLe (.assum (Finset.mem_image.mpr ⟨_, hΞ, rfl⟩))
    · simp only [LftOptConstraint.leSet, List.mem_map, Finset.mem_toList] at hcC
      obtain ⟨η, hη, rfl⟩ := hcC
      simp only [Option.some.injEq] at hu hv
      subst hu hv
      rw [BC.LftCtx.mem_extendPre_live] at hul hvl
      have hul' : u ∈ Ξ.live := hul.resolve_right (List.not_mem_nil)
      have hvl' : η ∈ Ξ.live := hvl.resolve_right (List.not_mem_nil)
      have hmem : (⟨σ u, σ η⟩ : BC.LftConstraint) ∈
          ((BC.LftCtx.substLifetimesTight σ Ξ).extendPre []
            (LftOptConstraint.leSet (some u |>.map σ) (L.image σ))).constraints :=
        BC.LftCtx.mem_extendPre_constraints_of
          (c := ⟨some (σ u), some (σ η)⟩)
          (by simp only [LftOptConstraint.leSet, List.mem_map, Finset.mem_toList,
                Option.map_some]
              exact ⟨σ η, Finset.mem_image_of_mem σ hη, rfl⟩) rfl rfl
          (BC.LftCtx.mem_extendPre_live.mpr (Or.inl (BC.LftLive.substLifetimesTight hc hul')))
          (BC.LftCtx.mem_extendPre_live.mpr (Or.inl (BC.LftLive.substLifetimesTight hc hvl')))
      rw [BC.LftCtx.extend_eq_killSet]
      exact (BC.Ctx.Le.killSet_self _ _).lftLe (.assum hmem)
  · refine hle.2 x (fun hx' => hx ?_)
    change x ∈ BC.LftCtx.substSet σ _
    rw [hlive]
    exact hx'

end BorrowCheck.LLBCA

end
