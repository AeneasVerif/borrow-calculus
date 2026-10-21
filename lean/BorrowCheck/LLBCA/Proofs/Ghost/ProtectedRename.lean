/-
  BorrowCheck.LLBCA.Proofs.Ghost.ProtectedRename — `pos_occurrence` and `safe` (RC-5) are
  equivariant under a permutation of the lifetimes.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.Protected
public import BorrowCheck.BC.Proofs.Rename

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The opened context of `PosOccurrence-FnPtr-*`, renamed along a permutation. -/
theorem liftExtend_open_substLifetimes (ρ : Equiv.Perm BC.Lifetime) {Γ Γn : LftCtx}
    (hΓ : Γn.toLftCtx = Γ.toLftCtx.substLifetimes ρ) (βs : List BC.Lifetime)
    (C : List BC.LftVarConstraint) :
    (Γn.liftExtend (βs.map ρ) (BC.LftVarConstraint.openFree ((βs.map ρ).map some)
        (BC.LftVarConstraint.substLifetimes ρ C))).toLftCtx =
      (Γ.liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C)).toLftCtx.substLifetimes
        ρ := by
  show Γn.toLftCtx.extend _ _ = (Γ.toLftCtx.extend _ _).substLifetimes ρ
  rw [hΓ, BC.LftCtx.extend_substLifetimes, BC.LftVarConstraint.substLifetimes_openFree]

/-- The stored constraints of a renamed list of optional constraints. -/
theorem storedConstraints_substLifetimes (ρ : BC.Lifetime → BC.Lifetime)
    (C : List BC.LftOptConstraint) :
    (storedConstraints C).image (BC.LftConstraint.substLifetimes ρ) =
      storedConstraints (BC.LftOptConstraint.substLifetimes ρ C) := by
  ext c
  simp only [storedConstraints, BC.LftOptConstraint.substLifetimes, Finset.mem_image,
    List.mem_toFinset, List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨c₀, ⟨⟨ds, dl⟩, hd, hd'⟩, rfl⟩
    refine ⟨_, ⟨⟨ds, dl⟩, hd, rfl⟩, ?_⟩
    cases ds with
    | none => simp at hd'
    | some a =>
      cases dl with
      | none => simp at hd'
      | some b =>
        simp only [Option.some.injEq] at hd'
        subst hd'
        simp [BC.LftConstraint.substLifetimes]
  · rintro ⟨_, ⟨⟨ds, dl⟩, hd, rfl⟩, hc⟩
    cases ds with
    | none => simp at hc
    | some a =>
      cases dl with
      | none => simp at hc
      | some b =>
        simp only [Option.map_some, Option.some.injEq] at hc
        subst hc
        exact ⟨⟨a, b⟩, ⟨_, hd, rfl⟩, rfl⟩

/-- The lifetimes of a renamed set of constraints. -/
theorem lftConstraint_lifetimes_image (ρ : BC.Lifetime → BC.Lifetime)
    (K : Finset BC.LftConstraint) :
    BC.LftConstraint.lifetimes (K.image (BC.LftConstraint.substLifetimes ρ)) =
      (BC.LftConstraint.lifetimes K).image ρ := by
  simp only [BC.LftConstraint.lifetimes, Finset.image_union, Finset.image_image,
    Function.comp_def, BC.LftConstraint.substLifetimes]

/-- The `Fresh` premise of `PosOccurrence-FnPtr-*`, renamed along a permutation. -/
theorem fresh_posOcc_substLifetimes (ρ : Equiv.Perm BC.Lifetime) {Γ Γn Γ_b Γ_bn : LftCtx}
    (hb : Γ_bn.toLftCtx = Γ_b.toLftCtx.substLifetimes ρ)
    (hΓ : Γn.toLftCtx = Γ.toLftCtx.substLifetimes ρ) {K : Finset BC.LftConstraint}
    {G : Finset BC.Lifetime} {n : Nat} {βs : List BC.Lifetime} {v : BC.Value}
    (h : BC.Fresh n βs (Γ.lifetimes ∪ BC.LftConstraint.lifetimes K ∪ Γ_b.lifetimes ∪ G ∪
      v.allLifetimes)) :
    BC.Fresh n (βs.map ρ) (Γn.lifetimes ∪
      BC.LftConstraint.lifetimes (K.image (BC.LftConstraint.substLifetimes ρ)) ∪
      Γ_bn.lifetimes ∪ G.image ρ ∪ (v.substLifetimes ρ).allLifetimes) := by
  have := BC.Fresh.substLifetimes ρ h
  rw [Finset.image_union, Finset.image_union, Finset.image_union, Finset.image_union] at this
  show BC.Fresh n (βs.map ρ) (Γn.toLftCtx.lifetimes ∪
      BC.LftConstraint.lifetimes (K.image (BC.LftConstraint.substLifetimes ρ)) ∪
      Γ_bn.toLftCtx.lifetimes ∪ G.image ρ ∪ (v.substLifetimes ρ).allLifetimes)
  rw [hb, hΓ, BC.LftCtx.lifetimes_substLifetimes, BC.LftCtx.lifetimes_substLifetimes,
    BC.Value.allLifetimes_substLifetimes, lftConstraint_lifetimes_image]
  exact this

/-- The stored constraints of an opened clause list, renamed along a permutation. -/
theorem stored_open_substLifetimes (ρ : Equiv.Perm BC.Lifetime) (K : Finset BC.LftConstraint)
    (βs : List BC.Lifetime) (C : List BC.LftVarConstraint) :
    (K ∪ storedConstraints (BC.LftVarConstraint.openFree (βs.map some) C)).image
        (BC.LftConstraint.substLifetimes ρ) =
      K.image (BC.LftConstraint.substLifetimes ρ) ∪ storedConstraints
        (BC.LftVarConstraint.openFree ((βs.map ρ).map some)
          (BC.LftVarConstraint.substLifetimes ρ C)) := by
  rw [Finset.image_union, storedConstraints_substLifetimes,
    BC.LftVarConstraint.substLifetimes_openFree]

/-- The binder list of `PosOccurrence-FnPtr-*`, renamed along a permutation. -/
theorem binders_substLifetimes (ρ : BC.Lifetime → BC.Lifetime) (variance : BC.Variance)
    (B βs : List BC.Lifetime) :
    (if variance = .contravariant then B else B ++ βs).map ρ =
      if variance = .contravariant then B.map ρ else B.map ρ ++ βs.map ρ := by
  split
  · rfl
  · exact List.map_append

/-- **`pos_occurrence` is equivariant** under a permutation of the lifetimes. -/
theorem PosOccurrence.rename (ρ : Equiv.Perm BC.Lifetime) {Γ_b : LftCtx}
    {G : Finset BC.Lifetime} {D : BC.DeclCtx} {Γ : LftCtx} {K : Finset BC.LftConstraint}
    {B : List BC.Lifetime} {variance : BC.Variance} {τ : BC.Value} {Γ' : LftCtx}
    {K' : Finset BC.LftConstraint} {B' : List BC.Lifetime} {o : BC.Lifetime}
    (h : PosOccurrence Γ_b G D Γ K B variance τ Γ' K' B' o) :
    ∀ (Γ_bn Γn : LftCtx), Γ_bn.toLftCtx = Γ_b.toLftCtx.substLifetimes ρ →
      Γn.toLftCtx = Γ.toLftCtx.substLifetimes ρ →
      ∃ Γn' : LftCtx, Γn'.toLftCtx = Γ'.toLftCtx.substLifetimes ρ ∧
        PosOccurrence Γ_bn (G.image ρ) D Γn (K.image (BC.LftConstraint.substLifetimes ρ))
          (B.map ρ) variance (τ.substLifetimes ρ) Γn'
          (K'.image (BC.LftConstraint.substLifetimes ρ)) (B'.map ρ) (ρ o) := by
  induction h with
  | shrBorrowLft he hΓ' hK' hB hv =>
      intro Γ_bn Γn _ hΓn
      subst he hΓ' hK' hB
      refine ⟨Γn, hΓn, ?_⟩
      simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_ofOpt, Option.map_some]
      exact .shrBorrowLft rfl rfl rfl rfl hv
  | shrBorrow he _ ih =>
      intro Γ_bn Γn hb hΓn
      subst he
      obtain ⟨Γn', hΓn', h'⟩ := ih Γ_bn Γn hb hΓn
      refine ⟨Γn', hΓn', ?_⟩
      simp only [BC.Value.substLifetimes]
      exact .shrBorrow rfl h'
  | mutBorrowLft he hΓ' hK' hB hv =>
      intro Γ_bn Γn _ hΓn
      subst he hΓ' hK' hB
      refine ⟨Γn, hΓn, ?_⟩
      simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_ofOpt, Option.map_some]
      exact .mutBorrowLft rfl rfl rfl rfl hv
  | mutBorrowPromise he _ ih =>
      intro Γ_bn Γn hb hΓn
      subst he
      obtain ⟨Γn', hΓn', h'⟩ := ih Γ_bn Γn hb hΓn
      refine ⟨Γn', hΓn', ?_⟩
      simp only [BC.Value.substLifetimes]
      exact .mutBorrowPromise rfl h'
  | mutBorrowCurrent he _ ih =>
      intro Γ_bn Γn hb hΓn
      subst he
      obtain ⟨Γn', hΓn', h'⟩ := ih Γ_bn Γn hb hΓn
      refine ⟨Γn', hΓn', ?_⟩
      simp only [BC.Value.substLifetimes]
      exact .mutBorrowCurrent rfl h'
  | box he _ ih =>
      intro Γ_bn Γn hb hΓn
      subst he
      obtain ⟨Γn', hΓn', h'⟩ := ih Γ_bn Γn hb hΓn
      refine ⟨Γn', hΓn', ?_⟩
      simp only [BC.Value.substLifetimes]
      exact .box rfl h'
  | tuple he i hi _ ih =>
      intro Γ_bn Γn hb hΓn
      subst he
      obtain ⟨Γn', hΓn', h'⟩ := ih Γ_bn Γn hb hΓn
      refine ⟨Γn', hΓn', ?_⟩
      simp only [BC.Value.substLifetimes]
      exact .tuple rfl i (by simpa only [List.length_map] using hi)
        (by simpa only [List.getElem_map] using h')
  | adtLft he hΓ' hK' hB i hi hd hκ hv =>
      intro Γ_bn Γn _ hΓn
      subst he hΓ' hK' hB
      refine ⟨Γn, hΓn, ?_⟩
      simp only [BC.Value.substLifetimes]
      refine .adtLft rfl rfl rfl rfl i (by simpa only [List.length_map] using hi) hd ?_ hv
      simp only [List.getElem_map, hκ, BC.LftVar.map_rename_ofOpt, Option.map_some]
  | adtArg he j hj hd _ ih =>
      intro Γ_bn Γn hb hΓn
      subst he
      obtain ⟨Γn', hΓn', h'⟩ := ih Γ_bn Γn hb hΓn
      refine ⟨Γn', hΓn', ?_⟩
      simp only [BC.Value.substLifetimes]
      exact .adtArg rfl j (by simpa only [List.length_map] using hj) hd
        (by simpa only [List.getElem_map] using h')
  | cons he k hk _ ih =>
      intro Γ_bn Γn hb hΓn
      subst he
      obtain ⟨Γn', hΓn', h'⟩ := ih Γ_bn Γn hb hΓn
      refine ⟨Γn', hΓn', ?_⟩
      simp only [BC.Value.substLifetimes]
      exact .cons rfl k (by simpa only [List.length_map] using hk)
        (by simpa only [List.getElem_map] using h')
  | fnPtrParam he k hk hfr hB₁ _ ih =>
      intro Γ_bn Γn hb hΓn
      have hfr' := fresh_posOcc_substLifetimes ρ hb hΓn hfr
      subst he hB₁
      obtain ⟨Γn', hΓn', h'⟩ := ih Γ_bn _ hb (liftExtend_open_substLifetimes ρ hΓn _ _)
      refine ⟨Γn', hΓn', ?_⟩
      rw [BC.Value.substLifetimes_fnPtr] at hfr' ⊢
      rw [stored_open_substLifetimes, binders_substLifetimes,
        BC.Value.substLifetimes_openBody] at h'
      exact .fnPtrParam rfl k (by simpa only [List.length_map] using hk) hfr' rfl
        (by simpa only [List.getElem_map] using h')
  | fnPtrOut he hfr hB₁ _ ih =>
      intro Γ_bn Γn hb hΓn
      have hfr' := fresh_posOcc_substLifetimes ρ hb hΓn hfr
      subst he hB₁
      obtain ⟨Γn', hΓn', h'⟩ := ih Γ_bn _ hb (liftExtend_open_substLifetimes ρ hΓn _ _)
      refine ⟨Γn', hΓn', ?_⟩
      rw [BC.Value.substLifetimes_fnPtr] at hfr' ⊢
      rw [stored_open_substLifetimes, binders_substLifetimes,
        BC.Value.substLifetimes_openBody] at h'
      exact .fnPtrOut rfl hfr' rfl h'
  | ifThenElse he hτ _ ih =>
      intro Γ_bn Γn hb hΓn
      subst he
      obtain ⟨Γn', hΓn', h'⟩ := ih Γ_bn Γn hb hΓn
      refine ⟨Γn', hΓn', ?_⟩
      simp only [BC.Value.substLifetimes]
      rcases hτ with rfl | rfl
      · exact .ifThenElse rfl (.inl rfl) h'
      · exact .ifThenElse rfl (.inr rfl) h'

/-- A path of stored constraints, renamed along a renaming. -/
theorem LftPath.substLifetimes (ρ : BC.Lifetime → BC.Lifetime) {K : Finset BC.LftConstraint}
    {r o : BC.Lifetime} (h : LftPath K r o) :
    LftPath (K.image (BC.LftConstraint.substLifetimes ρ)) (ρ r) (ρ o) := by
  unfold LftPath at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (Finset.mem_image.mpr ⟨_, hbc, rfl⟩)

/-- A renaming fixing the lifetimes of `Γ_b` fixes its anchors (RC-22: both lifetimes of an
    anchor are frozen, hence lifetimes of `Γ_b`). -/
theorem anchors_rename_fix {Γ_b Γ_b' : LftCtx} {σ : BC.Lifetime → BC.Lifetime}
    (hfix : ∀ x ∈ Γ_b.toLftCtx.lifetimes, σ x = x) (hA : ∀ p ∈ Γ_b.anchors, p ∈ Γ_b'.anchors) :
    ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (σ g, σ r) ∈ Γ_b'.anchors := by
  intro g r _ ha
  have hf := Γ_b.anchorsFrozen _ ha
  have hg : g ∈ Γ_b.toLftCtx.lifetimes := by
    unfold BC.LftCtx.lifetimes; simp [Γ_b.frozenLive hf.1]
  have hr : r ∈ Γ_b.toLftCtx.lifetimes := by
    unfold BC.LftCtx.lifetimes; simp [Γ_b.frozenLive hf.2]
  rw [hfix g hg, hfix r hr]
  exact hA _ ha

/-- **`safe` is equivariant** under a permutation of the lifetimes. -/
theorem Safe.rename (ρ : Equiv.Perm BC.Lifetime) {Γ_b : LftCtx} {G : Finset BC.Lifetime}
    {Γ : LftCtx} {K : Finset BC.LftConstraint} {B : List BC.Lifetime} {o : BC.Lifetime}
    (h : Safe Γ_b G Γ K B o) :
    ∀ (Γ_bn Γn : LftCtx), Γ_bn.toLftCtx = Γ_b.toLftCtx.substLifetimes ρ →
      (∀ g ∈ G, ∀ r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (ρ g, ρ r) ∈ Γ_bn.anchors) →
      Γn.toLftCtx = Γ.toLftCtx.substLifetimes ρ →
      Safe Γ_bn (G.image ρ) Γn (K.image (BC.LftConstraint.substLifetimes ρ)) (B.map ρ)
        (ρ o) := by
  induction h with
  | anchor hfrz hanc hkill hpath =>
      rintro Γ_bn Γn hb ha -
      rename_i r
      refine .anchor (r := ρ r) ?_ (fun g' hg' => ?_) ?_ (hpath.substLifetimes ρ)
      · show ρ r ∈ Γ_bn.toLftCtx.frozen
        rw [hb]
        exact Finset.mem_image_of_mem ρ hfrz
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
        exact ha g hg r hfrz (hanc g hg)
      · rw [hb, ← BC.LftCtx.killSet_substLifetimes]
        exact (BC.LftLive.substLifetimes_iff ρ).mpr hkill
  | dead hfrz hanc hkill hpath hdead =>
      intro Γ_bn Γn hb ha hΓn
      rename_i r d
      refine .dead (r := ρ r) (d := ρ d) ?_ (fun g' hg' => ?_) ?_ (hpath.substLifetimes ρ) ?_
      · show ρ r ∈ Γ_bn.toLftCtx.frozen
        rw [hb]
        exact Finset.mem_image_of_mem ρ hfrz
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
        exact ha g hg r hfrz (hanc g hg)
      · rw [hb, ← BC.LftCtx.killSet_substLifetimes]
        exact (BC.LftLive.substLifetimes_iff ρ).mpr hkill
      · rw [hΓn]
        exact (BC.LftDead.substLifetimes_iff (ρ := ρ) (a := some d)).mpr hdead
  | bound hB _ ih =>
      intro Γ_bn Γn hb ha hΓn
      refine .bound (List.mem_map_of_mem hB) (fun γ hγ => ?_)
      obtain ⟨⟨cs, cl⟩, hc, hceq⟩ := Finset.mem_image.mp hγ
      simp only [BC.LftConstraint.substLifetimes, BC.LftConstraint.mk.injEq] at hceq
      obtain ⟨h1, rfl⟩ := hceq
      rw [ρ.injective h1] at hc
      exact ih cl hc Γ_bn Γn hb ha hΓn

theorem Finset.image_perm_symm (ρ : Equiv.Perm BC.Lifetime) (G : Finset BC.Lifetime) :
    (G.image ρ).image ρ.symm = G := by
  rw [Finset.image_image]
  simp

theorem Value.substLifetimes_perm_symm (ρ : Equiv.Perm BC.Lifetime) (τ : BC.Value) :
    (τ.substLifetimes ρ).substLifetimes ρ.symm = τ := by
  rw [BC.Value.substLifetimes_comp]
  have hc : (⇑ρ.symm ∘ ⇑ρ) = id := by
    funext x
    exact ρ.symm_apply_apply x
  rw [hc, BC.Value.substLifetimes_id]

/-- **`protected` is equivariant** under a permutation of the lifetimes (RC-5). -/
theorem Protected.rename (ρ : Equiv.Perm BC.Lifetime) {D : BC.DeclCtx}
    {Γ_b Γ_bn Γ Γn : LftCtx} {G : Finset BC.Lifetime} {τ : BC.Value}
    (hb : Γ_bn.toLftCtx = Γ_b.toLftCtx.substLifetimes ρ)
    (ha : ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (ρ g, ρ r) ∈ Γ_bn.anchors)
    (hΓ : Γn.toLftCtx = Γ.toLftCtx.substLifetimes ρ)
    (h : Protected Γ_b G D Γ τ) :
    Protected Γ_bn (G.image ρ) D Γn (τ.substLifetimes ρ) := by
  intro Γ' K' B' o ⟨hocc, hlive⟩
  have hb' : Γ_b.toLftCtx = Γ_bn.toLftCtx.substLifetimes ρ.symm := by
    rw [hb, BC.LftCtx.substLifetimes_symm]
  have hΓ' : Γ.toLftCtx = Γn.toLftCtx.substLifetimes ρ.symm := by
    rw [hΓ, BC.LftCtx.substLifetimes_symm]
  obtain ⟨Γ0, hΓ0, hocc0⟩ := hocc.rename ρ.symm Γ_b Γ hb' hΓ'
  have hK : (Γn.constraints).image (BC.LftConstraint.substLifetimes ρ.symm) = Γ.constraints := by
    rw [show Γn.constraints = Γn.toLftCtx.constraints from rfl, hΓ',
      BC.LftCtx.substLifetimes_constraints']
  rw [Finset.image_perm_symm, Value.substLifetimes_perm_symm, List.map_nil, hK] at hocc0
  have hlive0 : BC.LftLive Γ0.toLftCtx (ρ.symm o) := by
    rw [hΓ0]
    exact (BC.LftLive.substLifetimes_iff ρ.symm).mpr hlive
  have hs := (h Γ0 _ _ _ ⟨hocc0, hlive0⟩).rename ρ Γ_bn Γ' hb (fun g _ => ha g) (by
    rw [hΓ0]
    exact (BC.LftCtx.substLifetimes_symm (ρ := ρ.symm) _).symm)
  rw [List.map_map, Equiv.apply_symm_apply, Finset.image_image] at hs
  simpa [Function.comp_def] using hs

end BorrowCheck.LLBCA

end
