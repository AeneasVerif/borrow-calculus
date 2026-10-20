/-
  BorrowCheck.LLBCA.Proofs.Ghost.ProtectedRechoice — re-choosing the binders opened by a
  `pos_occurrence` derivation (RC-5/RC-7) along a permutation, into a weaker reading context.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.ProtectedRename
public import BorrowCheck.BC.Proofs.EndCongr
public import BorrowCheck.BC.Proofs.Ghost.DeadRename
public import BorrowCheck.BC.Proofs.SubtypingBase

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Renaming a context only depends on the renaming of its lifetimes. -/
theorem lftCtx_substLifetimes_congr {Γ : BC.LftCtx} {f g : BC.Lifetime → BC.Lifetime}
    (h : ∀ x ∈ Γ.lifetimes, f x = g x) : Γ.substLifetimes f = Γ.substLifetimes g := by
  have hl : Γ.live.image f = Γ.live.image g :=
    Finset.image_congr fun x hx => h x (by
      simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact .inl (.inl hx))
  have hf : Γ.frozen.image f = Γ.frozen.image g :=
    Finset.image_congr fun x hx => h x (by
      simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact .inl (.inr hx))
  have hc : Γ.constraints.image (BC.LftConstraint.substLifetimes f) =
      Γ.constraints.image (BC.LftConstraint.substLifetimes g) := by
    refine Finset.image_congr fun c hc => ?_
    have h₁ : f c.shorter = g c.shorter :=
      h _ (by simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
        Finset.mem_image]; exact Or.inr (Or.inl ⟨c, hc, rfl⟩))
    have h₂ : f c.longer = g c.longer :=
      h _ (by simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
        Finset.mem_image]; exact Or.inr (Or.inr ⟨c, hc, rfl⟩))
    simp only [BC.LftConstraint.substLifetimes, h₁, h₂]
  ext x
  · simp only [BC.LftCtx.substLifetimes, hl]
  · simp only [BC.LftCtx.substLifetimes, hf]
  · simp only [BC.LftCtx.substLifetimes, hc]

/-- The live lifetimes of an opened context: the live lifetimes of the context and the
    opened binders. -/
theorem mem_extend_live {Γ : BC.LftCtx} {βs : List BC.Lifetime} {C : List BC.LftOptConstraint}
    {x : BC.Lifetime} (h : x ∈ (Γ.extend βs C).live) : x ∈ Γ.live ∨ x ∈ βs := by
  rw [BC.LftCtx.extend_eq_killSet] at h
  simp only [BC.LftCtx.killSet, Finset.mem_filter] at h
  exact BC.LftCtx.mem_extendPre_live.mp h.1

/-- The lifetimes of the stored constraints of an opened clause list. -/
theorem mem_lifetimes_stored_open {βs : List BC.Lifetime} {C : List BC.LftVarConstraint}
    {x : BC.Lifetime}
    (h : x ∈ BC.LftConstraint.lifetimes
      (storedConstraints (BC.LftVarConstraint.openFree (βs.map some) C))) :
    x ∈ BC.LftVarConstraint.lifetimes C ∨ x ∈ βs := by
  simp only [BC.LftConstraint.lifetimes, Finset.mem_union, Finset.mem_image, storedConstraints,
    List.mem_toFinset, List.mem_filterMap] at h
  rcases h with ⟨c, ⟨d, hd, hdc⟩, rfl⟩ | ⟨c, ⟨d, hd, hdc⟩, rfl⟩
  · rcases d with ⟨_ | a, _ | b⟩
    · simp at hdc
    · simp at hdc
    · simp at hdc
    · simp only [Option.some.injEq] at hdc
      subst hdc
      exact BC.LftVarConstraint.mem_openFree hd (.inl rfl)
  · rcases d with ⟨_ | a, _ | b⟩
    · simp at hdc
    · simp at hdc
    · simp at hdc
    · simp only [Option.some.injEq] at hdc
      subst hdc
      exact BC.LftVarConstraint.mem_openFree hd (.inr rfl)

/-- The lifetimes of a union of constraint sets. -/
theorem mem_lifetimes_union {K K' : Finset BC.LftConstraint} {x : BC.Lifetime}
    (h : x ∈ BC.LftConstraint.lifetimes (K ∪ K')) :
    x ∈ BC.LftConstraint.lifetimes K ∨ x ∈ BC.LftConstraint.lifetimes K' := by
  simp only [BC.LftConstraint.lifetimes, Finset.mem_union, Finset.mem_image] at h ⊢
  rcases h with ⟨c, hc | hc, rfl⟩ | ⟨c, hc | hc, rfl⟩
  · exact .inl (.inl ⟨c, hc, rfl⟩)
  · exact .inr (.inl ⟨c, hc, rfl⟩)
  · exact .inl (.inr ⟨c, hc, rfl⟩)
  · exact .inr (.inr ⟨c, hc, rfl⟩)

/-- The lifetimes of a subset of constraints. -/
theorem lifetimes_mono {K K' : Finset BC.LftConstraint} (hK : K ⊆ K') {x : BC.Lifetime}
    (h : x ∈ BC.LftConstraint.lifetimes K) : x ∈ BC.LftConstraint.lifetimes K' := by
  simp only [BC.LftConstraint.lifetimes, Finset.mem_union, Finset.mem_image] at h ⊢
  rcases h with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · exact .inl ⟨c, hK hc, rfl⟩
  · exact .inr ⟨c, hK hc, rfl⟩

/-- **One opening step of `PosOccurrence.rechoose`**: the binders `β⃗` opened by the target
    are replaced by binders `η⃗` fresh for the source sets, along `ρ' = swap(ρβ⃗, η⃗) ∘ ρ`, which
    agrees with `ρ` on everything the target node reads; the invariants of the re-choice move
    to the opened contexts. -/
theorem rechoose_open {Γ_b Γ_b' Γt Γs Γn : LftCtx} {G G' U Dd : Finset BC.Lifetime}
    {Kt K₀ K₀' W : Finset BC.LftConstraint} {Bt Bs : List BC.Lifetime} {variance : BC.Variance}
    {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ_o τb : BC.Value}
    {βs : List BC.Lifetime} (ρ : Equiv.Perm BC.Lifetime)
    (hfr : BC.Fresh n βs (Γt.lifetimes ∪ BC.LftConstraint.lifetimes Kt ∪ Γ_b'.lifetimes ∪ G' ∪
      (BC.Value.fnPtr n C τs τ_o).allLifetimes))
    (hτb : ∀ x ∈ τb.allLifetimes, x ∈ (BC.Value.fnPtr n C τs τ_o).allLifetimes)
    (hΓn : Γn.toLftCtx = Γt.toLftCtx.substLifetimes ρ)
    (hle : BC.Ctx.Le Γs.toLftCtx Γn.toLftCtx)
    (hK : Kt.image (BC.LftConstraint.substLifetimes ρ) = K₀' ∪ W)
    (hDd : ∀ u ∈ Dd, BC.LftDead Γn.toLftCtx (some u))
    (hBK : ∀ b ∈ Bs, b ∉ BC.LftConstraint.lifetimes K₀ ∧ b ∉ BC.LftConstraint.lifetimes K₀')
    (hBr : ∀ x ∈ Γt.live ∪ BC.LftConstraint.lifetimes Kt ∪
      (BC.Value.fnPtr n C τs τ_o).allLifetimes, ρ x ∈ Bs → x ∈ Bt) :
    ∃ (ηs : List BC.Lifetime) (ρ' : Equiv.Perm BC.Lifetime),
      BC.Fresh n ηs (Γs.lifetimes ∪ BC.LftConstraint.lifetimes (K₀ ∪ W) ∪ Γ_b.lifetimes ∪
        (G ∪ U) ∪ ((BC.Value.fnPtr n C τs τ_o).substLifetimes ρ).allLifetimes) ∧
      (∀ x ∈ Γ_b'.lifetimes ∪ G', ρ' x = ρ x) ∧
      (τb.openBody (βs.map some)).substLifetimes ρ' =
        (τb.substLifetimes ρ).openBody (ηs.map some) ∧
      (Γn.liftExtend ηs (BC.LftVarConstraint.openFree (ηs.map some)
          (BC.LftVarConstraint.substLifetimes ρ C))).toLftCtx =
        (Γt.liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C)).toLftCtx.substLifetimes
          ρ' ∧
      BC.Ctx.Le (Γs.liftExtend ηs (BC.LftVarConstraint.openFree (ηs.map some)
          (BC.LftVarConstraint.substLifetimes ρ C))).toLftCtx
        (Γn.liftExtend ηs (BC.LftVarConstraint.openFree (ηs.map some)
          (BC.LftVarConstraint.substLifetimes ρ C))).toLftCtx ∧
      (Kt ∪ storedConstraints (BC.LftVarConstraint.openFree (βs.map some) C)).image
          (BC.LftConstraint.substLifetimes ρ') =
        K₀' ∪ (W ∪ storedConstraints (BC.LftVarConstraint.openFree (ηs.map some)
          (BC.LftVarConstraint.substLifetimes ρ C))) ∧
      (∀ u ∈ Dd, BC.LftDead (Γn.liftExtend ηs (BC.LftVarConstraint.openFree (ηs.map some)
          (BC.LftVarConstraint.substLifetimes ρ C))).toLftCtx (some u)) ∧
      (∀ b ∈ (if variance = .contravariant then Bs else Bs ++ ηs),
        b ∉ BC.LftConstraint.lifetimes K₀ ∧ b ∉ BC.LftConstraint.lifetimes K₀') ∧
      (∀ x ∈ (Γt.liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C)).live ∪
          BC.LftConstraint.lifetimes
            (Kt ∪ storedConstraints (BC.LftVarConstraint.openFree (βs.map some) C)) ∪
          (τb.openBody (βs.map some)).allLifetimes,
        ρ' x ∈ (if variance = .contravariant then Bs else Bs ++ ηs) →
        x ∈ (if variance = .contravariant then Bt else Bt ++ βs)) := by
  set v₀ := BC.Value.fnPtr n C τs τ_o with hv₀
  set S : Finset BC.Lifetime := Γs.lifetimes ∪ BC.LftConstraint.lifetimes (K₀ ∪ W) ∪
    Γ_b.lifetimes ∪ (G ∪ U) ∪ (v₀.substLifetimes ρ).allLifetimes with hS
  set Y : Finset BC.Lifetime := S ∪ (Γn.lifetimes ∪
    BC.LftConstraint.lifetimes K₀ ∪ BC.LftConstraint.lifetimes K₀' ∪
    BC.LftConstraint.lifetimes (K₀' ∪ W) ∪ Dd ∪ Bs.toFinset ∪ Γ_b'.lifetimes.image ρ ∪
    G'.image ρ ∪ (βs.map ρ).toFinset) with hY
  obtain ⟨ηs, hlen, hnd, hηY⟩ := BC.Lifetime.exists_fresh_list Y n
  have hβnd : (βs.map ρ).Nodup := hfr.2.1.map ρ.injective
  have hβlen : βs.length = n := hfr.1
  have hdisj : ∀ β ∈ βs.map ρ, β ∉ ηs := fun β hβ hη => hηY β hη (by simp [hY, hβ])
  set ρ' : Equiv.Perm BC.Lifetime := ρ.trans (BC.Lifetime.swapList (βs.map ρ) ηs) with hρ'
  have hmap : βs.map ρ' = ηs := by
    have : βs.map ρ' = (βs.map ρ).map (BC.Lifetime.swapList (βs.map ρ) ηs) := by
      simp only [hρ', Equiv.coe_trans, List.map_map]
    rw [this, BC.Lifetime.swapList_map hβnd hnd hdisj (by simp [hβlen, hlen])]
  have hagree : ∀ x, x ∉ βs → ρ x ∉ ηs → ρ' x = ρ x := by
    intro x hx hxη
    simp only [hρ', Equiv.trans_apply]
    refine BC.Lifetime.swapList_fix ?_ hxη
    simp only [List.mem_map, not_exists, not_and]
    exact fun y hy hyx => hx (ρ.injective hyx ▸ hy)
  have hnβ : ∀ x, x ∈ Γt.lifetimes ∪ BC.LftConstraint.lifetimes Kt ∪ Γ_b'.lifetimes ∪ G' ∪
      v₀.allLifetimes → x ∉ βs := fun x hx hβ => hfr.not_mem hβ hx
  have hΓnl : Γn.toLftCtx.lifetimes = Γt.toLftCtx.lifetimes.image ρ := by
    rw [hΓn, BC.LftCtx.lifetimes_substLifetimes]
  have hΓnlive : Γn.toLftCtx.live = Γt.toLftCtx.live.image ρ := by
    rw [hΓn]; rfl
  have hKl : BC.LftConstraint.lifetimes (K₀' ∪ W) = (BC.LftConstraint.lifetimes Kt).image ρ := by
    rw [← hK, lftConstraint_lifetimes_image]
  have hvl : (v₀.substLifetimes ρ).allLifetimes = v₀.allLifetimes.image ρ :=
    BC.Value.allLifetimes_substLifetimes ρ v₀
  -- `ρ'` agrees with `ρ` on what the target node reads.
  have hagΓ : ∀ x ∈ Γt.lifetimes, ρ' x = ρ x := fun x hx =>
    hagree x (hnβ x (by simp [hx])) (fun hη => hηY _ hη (by
      have : ρ x ∈ Γn.toLftCtx.lifetimes := by rw [hΓnl]; exact Finset.mem_image_of_mem ρ hx
      simp [hY, hS, this]))
  have hagK : ∀ x ∈ BC.LftConstraint.lifetimes Kt, ρ' x = ρ x := fun x hx =>
    hagree x (hnβ x (by simp [hx])) (fun hη => hηY _ hη (by
      have : ρ x ∈ BC.LftConstraint.lifetimes (K₀' ∪ W) := by
        rw [hKl]; exact Finset.mem_image_of_mem ρ hx
      simp [hY, hS, this]))
  have hagv : ∀ x ∈ v₀.allLifetimes, ρ' x = ρ x := fun x hx =>
    hagree x (hnβ x (by simp [hx])) (fun hη => hηY _ hη (by
      have : ρ x ∈ (v₀.substLifetimes ρ).allLifetimes := by
        rw [hvl]; exact Finset.mem_image_of_mem ρ hx
      simp [hY, hS, this]))
  have hagb : ∀ x ∈ Γ_b'.lifetimes ∪ G', ρ' x = ρ x := by
    intro x hx
    refine hagree x (hnβ x (by simp only [Finset.mem_union] at hx ⊢; tauto)) (fun hη => ?_)
    refine hηY _ hη ?_
    rcases Finset.mem_union.mp hx with h | h
    · have : ρ x ∈ Γ_b'.lifetimes.image ρ := Finset.mem_image_of_mem ρ h
      simp [hY, hS, this]
    · have : ρ x ∈ G'.image ρ := Finset.mem_image_of_mem ρ h
      simp [hY, hS, this]
  have hcomp := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs) (τ := τ_o)
  have hC : BC.LftVarConstraint.substLifetimes ρ' C = BC.LftVarConstraint.substLifetimes ρ C :=
    BC.LftVarConstraint.map_rename_congr C fun x hx => hagv x (hcomp.1 x hx)
  have hτbρ : τb.substLifetimes ρ' = τb.substLifetimes ρ :=
    BC.Value.substLifetimes_congr τb fun x hx => hagv x (hτb x hx)
  have hΓt' : Γt.toLftCtx.substLifetimes ρ' = Γt.toLftCtx.substLifetimes ρ :=
    lftCtx_substLifetimes_congr hagΓ
  have hKt' : Kt.image (BC.LftConstraint.substLifetimes ρ') =
      Kt.image (BC.LftConstraint.substLifetimes ρ) := by
    refine Finset.image_congr fun c hc => ?_
    have h₁ : ρ' c.shorter = ρ c.shorter :=
      hagK _ (by simp only [BC.LftConstraint.lifetimes, Finset.mem_union, Finset.mem_image];
                 exact .inl ⟨c, hc, rfl⟩)
    have h₂ : ρ' c.longer = ρ c.longer :=
      hagK _ (by simp only [BC.LftConstraint.lifetimes, Finset.mem_union, Finset.mem_image];
                 exact .inr ⟨c, hc, rfl⟩)
    simp only [BC.LftConstraint.substLifetimes, h₁, h₂]
  have hηY' : ∀ η ∈ ηs, η ∉ Y := hηY
  refine ⟨ηs, ρ', ⟨hlen, hnd, ?_⟩, hagb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
    intro hx hX
    exact hηY' x hx (Finset.mem_union_left _ hX)
  · rw [BC.Value.substLifetimes_openBody, hτbρ, hmap]
  · have h := liftExtend_open_substLifetimes ρ' (Γ := Γt) (Γn := Γn) (hΓn.trans hΓt'.symm) βs C
    rw [hmap, hC] at h
    exact h
  · exact BC.Ctx.Le.extend hle (fun η hη hl => hηY' η hη (by
      have : η ∈ Γs.toLftCtx.lifetimes := by simp [BC.LftCtx.lifetimes, hl]
      simp [hY, hS, this])) _
  · rw [stored_open_substLifetimes, hmap, hC, hKt', hK, Finset.union_assoc]
  · intro u hu
    exact BC.LftDead.extend_of_not_mem (hDd u hu)
      (fun x hx hxη => hηY' x hxη (by cases hx; simp [hY, hu]))
  · intro b hb
    split at hb
    · exact hBK b hb
    · rcases List.mem_append.mp hb with hb | hb
      · exact hBK b hb
      · exact ⟨fun h => hηY' b hb (by simp [hY, h]), fun h => hηY' b hb (by simp [hY, h])⟩
  · intro x hx hρx
    by_cases hxβ : x ∈ βs
    · split
      · rename_i hcon
        rw [if_pos hcon] at hρx
        have : ρ' x ∈ ηs := hmap ▸ List.mem_map_of_mem hxβ
        exact absurd (List.mem_toFinset.mpr hρx) (fun h => hηY' _ this (by simp [hY, hρx]))
      · exact List.mem_append_right _ hxβ
    · -- `x` is read by the target node.
      have hxr : x ∈ Γt.live ∪ BC.LftConstraint.lifetimes Kt ∪ v₀.allLifetimes := by
        rcases Finset.mem_union.mp hx with hx | hx
        · rcases Finset.mem_union.mp hx with hx | hx
          · rcases mem_extend_live hx with h | h
            · simp [h]
            · exact absurd h hxβ
          · rcases mem_lifetimes_union hx with h | h
            · simp [h]
            · rcases mem_lifetimes_stored_open h with h | h
              · exact Finset.mem_union_right _ (hcomp.1 x h)
              · exact absurd h hxβ
        · rcases BC.Value.mem_allLifetimes_openBody hx with h | h
          · exact Finset.mem_union_right _ (hτb x h)
          · exact absurd h hxβ
      have hxl : x ∈ Γt.lifetimes ∪ BC.LftConstraint.lifetimes Kt ∪ v₀.allLifetimes := by
        simp only [Finset.mem_union] at hxr ⊢
        rcases hxr with (h | h) | h
        · exact .inl (.inl (by simp [BC.LftCtx.lifetimes, h]))
        · exact .inl (.inr h)
        · exact .inr h
      have hag : ρ' x = ρ x := by
        simp only [Finset.mem_union] at hxl
        rcases hxl with (h | h) | h
        · exact hagΓ x h
        · exact hagK x h
        · exact hagv x h
      rw [hag] at hρx
      have hρxη : ρ x ∉ ηs := fun hη => by
        simp only [Finset.mem_union] at hxl
        refine hηY' _ hη ?_
        rcases hxl with (h | h) | h
        · have : ρ x ∈ Γn.toLftCtx.lifetimes := by rw [hΓnl]; exact Finset.mem_image_of_mem ρ h
          simp [hY, hS, this]
        · have : ρ x ∈ BC.LftConstraint.lifetimes (K₀' ∪ W) := by
            rw [hKl]; exact Finset.mem_image_of_mem ρ h
          simp [hY, hS, this]
        · have : ρ x ∈ (v₀.substLifetimes ρ).allLifetimes := by
            rw [hvl]; exact Finset.mem_image_of_mem ρ h
          simp [hY, hS, this]
      have hρxB : ρ x ∈ Bs := by
        split at hρx
        · exact hρx
        · rcases List.mem_append.mp hρx with h | h
          · exact h
          · exact absurd h hρxη
      have := hBr x hxr hρxB
      split
      · exact this
      · exact List.mem_append_left _ this

/-- The lifetimes read by a node of `PosOccurrence.rechoose`, moved to an enclosing value. -/
theorem read_mono {A A' : Finset BC.Lifetime} {τ τ' : BC.Value}
    (h : ∀ x ∈ τ.allLifetimes, x ∈ τ'.allLifetimes) {x : BC.Lifetime}
    (hx : x ∈ A ∪ A' ∪ τ.allLifetimes) : x ∈ A ∪ A' ∪ τ'.allLifetimes := by
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_union_left _ hx
  · exact Finset.mem_union_right _ (h x hx)

/-- **Re-choice of the opened binders** (`pos_occurrence`, RC-5/RC-7). A derivation of
    `pos_occurrence_{Γ_b′,G′}` read in `Γt` is re-derived, renamed along `ρ`, in any reading
    context `Γs` weaker than `ρ(Γt)` (`Γs ≤ ρ(Γt)`, `K = K₀ ∪ W` against `ρ(Kt) = K₀′ ∪ W`) and for
    any protection base `Γ_b, G`, with all the opened binders re-chosen fresh for the source sets
    and for an arbitrary finite set `U` (read through `G ∪ U`). The final permutation `π` extends
    `ρ` by the renamings of the opened binders: it agrees with `ρ` on `Γ_b′` and `G′`, keeps the
    lifetimes `Dd` dead, and the source binders read at the end come from target binders. With
    `Γs = ρ(Γt)` and `ρ = 1`, this is the plain re-choice of the binders away from `U`. -/
theorem PosOccurrence.rechoose {Γ_b Γ_b' : LftCtx} {G G' : Finset BC.Lifetime}
    {D : BC.DeclCtx} {Γt : LftCtx} {Kt : Finset BC.LftConstraint} {Bt : List BC.Lifetime}
    {variance : BC.Variance} {vt : BC.Value} {Γt' : LftCtx} {Kt' : Finset BC.LftConstraint}
    {Bt' : List BC.Lifetime} {ot : BC.Lifetime}
    (h : PosOccurrence Γ_b' G' D Γt Kt Bt variance vt Γt' Kt' Bt' ot) :
    ∀ (ρ : Equiv.Perm BC.Lifetime) (U : Finset BC.Lifetime) (Γs Γn : LftCtx)
      (K₀ K₀' W : Finset BC.LftConstraint) (Bs : List BC.Lifetime) (Dd : Finset BC.Lifetime),
      Γn.toLftCtx = Γt.toLftCtx.substLifetimes ρ →
      BC.Ctx.Le Γs.toLftCtx Γn.toLftCtx →
      Kt.image (BC.LftConstraint.substLifetimes ρ) = K₀' ∪ W →
      (∀ u ∈ Dd, BC.LftDead Γn.toLftCtx (some u)) →
      (∀ b ∈ Bs, b ∉ BC.LftConstraint.lifetimes K₀ ∧ b ∉ BC.LftConstraint.lifetimes K₀') →
      (∀ x ∈ Γt.live ∪ BC.LftConstraint.lifetimes Kt ∪ vt.allLifetimes, ρ x ∈ Bs → x ∈ Bt) →
      ∃ (π : Equiv.Perm BC.Lifetime) (Γs' Γn' : LftCtx) (W' : Finset BC.LftConstraint)
        (Bs' : List BC.Lifetime),
        (∀ x ∈ Γ_b'.lifetimes ∪ G', π x = ρ x) ∧
        Γn'.toLftCtx = Γt'.toLftCtx.substLifetimes π ∧
        Kt'.image (BC.LftConstraint.substLifetimes π) = K₀' ∪ W' ∧
        PosOccurrence Γ_b (G ∪ U) D Γs (K₀ ∪ W) Bs variance (vt.substLifetimes ρ) Γs'
          (K₀ ∪ W') Bs' (π ot) ∧
        BC.Ctx.Le Γs'.toLftCtx Γn'.toLftCtx ∧
        (∀ u ∈ Dd, BC.LftDead Γn'.toLftCtx (some u)) ∧
        (∀ b ∈ Bs', b ∉ BC.LftConstraint.lifetimes K₀ ∧ b ∉ BC.LftConstraint.lifetimes K₀') ∧
        (∀ x ∈ Γt'.live ∪ BC.LftConstraint.lifetimes Kt', π x ∈ Bs' → x ∈ Bt') := by
  induction h with
  | shrBorrowLft he hΓ' hK' hB hv =>
      intro ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK hBr
      subst he hΓ' hK' hB
      refine ⟨ρ, Γs, Γn, W, Bs, fun _ _ => rfl, hΓn, hK, ?_, hle, hDd, hBK,
        fun x hx hρx => hBr x (Finset.mem_union_left _ hx) hρx⟩
      simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_ofOpt, Option.map_some]
      exact .shrBorrowLft rfl rfl rfl rfl hv
  | shrBorrow he _ ih =>
      intro ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK hBr
      subst he
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK (fun x hx hρx => hBr x
          (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx)
      refine ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', ?_, hle', hDd', hBK', hBr'⟩
      simp only [BC.Value.substLifetimes]
      exact .shrBorrow rfl hocc
  | mutBorrowLft he hΓ' hK' hB hv =>
      intro ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK hBr
      subst he hΓ' hK' hB
      refine ⟨ρ, Γs, Γn, W, Bs, fun _ _ => rfl, hΓn, hK, ?_, hle, hDd, hBK,
        fun x hx hρx => hBr x (Finset.mem_union_left _ hx) hρx⟩
      simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_ofOpt, Option.map_some]
      exact .mutBorrowLft rfl rfl rfl rfl hv
  | mutBorrowPromise he _ ih =>
      intro ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK hBr
      subst he
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK (fun x hx hρx => hBr x
          (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx)
      refine ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', ?_, hle', hDd', hBK', hBr'⟩
      simp only [BC.Value.substLifetimes]
      exact .mutBorrowPromise rfl hocc
  | mutBorrowCurrent he _ ih =>
      intro ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK hBr
      subst he
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK (fun x hx hρx => hBr x
          (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx)
      refine ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', ?_, hle', hDd', hBK', hBr'⟩
      simp only [BC.Value.substLifetimes]
      exact .mutBorrowCurrent rfl hocc
  | box he _ ih =>
      intro ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK hBr
      subst he
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK (fun x hx hρx => hBr x
          (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx)
      refine ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', ?_, hle', hDd', hBK', hBr'⟩
      simp only [BC.Value.substLifetimes]
      exact .box rfl hocc
  | tuple he i hi _ ih =>
      intro ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK hBr
      subst he
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK (fun x hx hρx => hBr x
          (read_mono (fun y hy => by
            simp only [BC.Value.allLifetimes]
            exact BC.Values.mem_foldl_allLifetimes (List.getElem_mem hi) hy) hx) hρx)
      refine ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', ?_, hle', hDd', hBK', hBr'⟩
      simp only [BC.Value.substLifetimes]
      exact .tuple rfl i (by simpa only [List.length_map] using hi)
        (by simpa only [List.getElem_map] using hocc)
  | adtLft he hΓ' hK' hB i hi hd hκ hv =>
      intro ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK hBr
      subst he hΓ' hK' hB
      refine ⟨ρ, Γs, Γn, W, Bs, fun _ _ => rfl, hΓn, hK, ?_, hle, hDd, hBK,
        fun x hx hρx => hBr x (Finset.mem_union_left _ hx) hρx⟩
      simp only [BC.Value.substLifetimes]
      refine .adtLft rfl rfl rfl rfl i (by simpa only [List.length_map] using hi) hd ?_ hv
      simp only [List.getElem_map, hκ, BC.LftVar.map_rename_ofOpt, Option.map_some]
  | adtArg he j hj hd _ ih =>
      intro ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK hBr
      subst he
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK (fun x hx hρx => hBr x
          (read_mono (fun y hy => by
            simp only [BC.Value.allLifetimes]
            exact Finset.mem_union_right _
              (BC.Values.mem_foldl_allLifetimes (List.getElem_mem hj) hy)) hx) hρx)
      refine ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', ?_, hle', hDd', hBK', hBr'⟩
      simp only [BC.Value.substLifetimes]
      exact .adtArg rfl j (by simpa only [List.length_map] using hj) hd
        (by simpa only [List.getElem_map] using hocc)
  | cons he k hk _ ih =>
      intro ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK hBr
      subst he
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK (fun x hx hρx => hBr x
          (read_mono (fun y hy => by
            simp only [BC.Value.allLifetimes]
            exact Finset.mem_union_right _
              (BC.Values.mem_foldl_allLifetimes (List.getElem_mem hk) hy)) hx) hρx)
      refine ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', ?_, hle', hDd', hBK', hBr'⟩
      simp only [BC.Value.substLifetimes]
      exact .cons rfl k (by simpa only [List.length_map] using hk)
        (by simpa only [List.getElem_map] using hocc)
  | fnPtrParam he k hk hfr hB₁ _ ih =>
      intro ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK hBr
      subst he hB₁
      obtain ⟨ηs, ρ', hηfr, hagb, hbody, hΓi, hlei, hKi, hDdi, hBKi, hBri⟩ :=
        rechoose_open (Γ_b := Γ_b) (G := G) (U := U) ρ hfr
          (fun x hx => BC.Value.allLifetimes_fnPtr_components.2.1 _ (List.getElem_mem hk) x hx)
          hΓn hle hK hDd hBK hBr
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ' U _ _ K₀ K₀' _ _ Dd hΓi hlei hKi hDdi hBKi hBri
      refine ⟨π, Γs', Γn', W', Bs', fun x hx => (hπ x hx).trans (hagb x hx), hΓn', hK', ?_,
        hle', hDd', hBK', hBr'⟩
      rw [hbody, ← Finset.union_assoc K₀ W] at hocc
      rw [BC.Value.substLifetimes_fnPtr] at hηfr ⊢
      exact .fnPtrParam rfl k (by simpa only [List.length_map] using hk) hηfr rfl
        (by simpa only [List.getElem_map] using hocc)
  | fnPtrOut he hfr hB₁ _ ih =>
      intro ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK hBr
      subst he hB₁
      obtain ⟨ηs, ρ', hηfr, hagb, hbody, hΓi, hlei, hKi, hDdi, hBKi, hBri⟩ :=
        rechoose_open (Γ_b := Γ_b) (G := G) (U := U) ρ hfr
          BC.Value.allLifetimes_fnPtr_components.2.2 hΓn hle hK hDd hBK hBr
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ' U _ _ K₀ K₀' _ _ Dd hΓi hlei hKi hDdi hBKi hBri
      refine ⟨π, Γs', Γn', W', Bs', fun x hx => (hπ x hx).trans (hagb x hx), hΓn', hK', ?_,
        hle', hDd', hBK', hBr'⟩
      rw [hbody, ← Finset.union_assoc K₀ W] at hocc
      rw [BC.Value.substLifetimes_fnPtr] at hηfr ⊢
      exact .fnPtrOut rfl hηfr rfl hocc
  | ifThenElse he hτ _ ih =>
      intro ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK hBr
      subst he
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ U Γs Γn K₀ K₀' W Bs Dd hΓn hle hK hDd hBK (fun x hx hρx => hBr x
          (read_mono (fun y hy => by
            rcases hτ with rfl | rfl
            · simp [BC.Value.allLifetimes, hy]
            · simp [BC.Value.allLifetimes, hy]) hx) hρx)
      refine ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', ?_, hle', hDd', hBK', hBr'⟩
      simp only [BC.Value.substLifetimes]
      rcases hτ with rfl | rfl
      · exact .ifThenElse rfl (.inl rfl) hocc
      · exact .ifThenElse rfl (.inr rfl) hocc

end BorrowCheck.LLBCA

end
