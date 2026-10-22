/-
  BorrowCheck.BC.Proofs.DeepTF.Rename — renaming the lifetimes of a height
  certificate (`SubtypeDTFH`, `SharedDTFH`) along a permutation, at the same
  height. Used by `hasHeight` (`DeepTF/HeightExists.lean`) to give the deep
  function-pointer premises a uniform height over every fresh opening.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Height
public import BorrowCheck.BC.Proofs.LftMorph

@[expose] public section

namespace BorrowCheck.BC


/-! ### Renaming the fresh choices of a deep function-pointer premise -/

section
variable (ρ : Equiv.Perm Lifetime)

/-- Renaming the opened premise context `Γ''` of a function-pointer premise. -/
theorem fnCtx2_rename (Γ : LftCtx) (γ' : Lifetime) (βs' : List Lifetime)
    (C' : List LftVarConstraint) :
    ((Γ.substLifetimes ρ).freshBelow γ').extend βs' (LftVarConstraint.openFree (βs'.map some)
      (LftVarConstraint.mapFree ((Γ.substLifetimes ρ).substDead γ')
        (LftVarConstraint.substLifetimes ρ C'))) =
    ((Γ.freshBelow (ρ.symm γ')).extend (βs'.map ρ.symm)
      (LftVarConstraint.openFree ((βs'.map ρ.symm).map some)
        (LftVarConstraint.mapFree (Γ.substDead (ρ.symm γ')) C'))).substLifetimes ρ := by
  rw [LftCtx.extend_openFree_rename, LftVarConstraint.mapFree_substDead_rename,
    LftCtx.freshBelow_rename]

/-- Renaming the premise context `Γ''' = Γ''.freshBelow δ` of a function-pointer premise. -/
theorem fnCtx3_rename (Γ : LftCtx) (γ' δ' : Lifetime) (βs' : List Lifetime)
    (C' : List LftVarConstraint) :
    (((Γ.substLifetimes ρ).freshBelow γ').extend βs' (LftVarConstraint.openFree (βs'.map some)
      (LftVarConstraint.mapFree ((Γ.substLifetimes ρ).substDead γ')
        (LftVarConstraint.substLifetimes ρ C')))).freshBelow δ' =
    (((Γ.freshBelow (ρ.symm γ')).extend (βs'.map ρ.symm)
      (LftVarConstraint.openFree ((βs'.map ρ.symm).map some)
        (LftVarConstraint.mapFree (Γ.substDead (ρ.symm γ')) C'))).freshBelow
          (ρ.symm δ')).substLifetimes ρ := by
  rw [fnCtx2_rename, LftCtx.freshBelow_rename]

/-- Renaming the closedness of opened constraints. -/
theorem closed_openBody_rename (βs' : List Lifetime) {C₀ : List LftVarConstraint}
    (h₀ : LftVarConstraint.Closed (LftVarConstraint.openBody ((βs'.map ρ.symm).map some) C₀)) :
    LftVarConstraint.Closed (LftVarConstraint.openBody (βs'.map some)
      (LftVarConstraint.substLifetimes ρ C₀)) := by
  rw [← LftVarConstraint.closed_substLifetimes_iff (f := ρ),
    LftVarConstraint.substLifetimes_openBody] at h₀
  simpa only [List.map_map, Function.comp_def, Equiv.apply_symm_apply, List.map_id'] using h₀

/-- Renaming the side conditions of an instantiation. -/
theorem fnInst_cond_rename {Θ : LftCtx} {ιs : List Lifetime} {E : List LftVarConstraint}
    (hι : ∀ ι ∈ ιs, LftLive Θ ι)
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some) E))
    (hsat : Θ.SatisfiesList (LftVarConstraint.openFree (ιs.map some) E)) :
    (∀ ι ∈ ιs.map ρ, LftLive (Θ.substLifetimes ρ) ι) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody ((ιs.map ρ).map some)
        (LftVarConstraint.substLifetimes ρ E)) ∧
      (Θ.substLifetimes ρ).SatisfiesList (LftVarConstraint.openFree ((ιs.map ρ).map some)
        (LftVarConstraint.substLifetimes ρ E)) := by
  refine ⟨fun ι hι' => ?_, ?_, fun c hc => ?_⟩
  · obtain ⟨ι₀, hι₀, rfl⟩ := List.mem_map.mp hι'
    exact (LftLive.substLifetimes_iff ρ).mpr (hι ι₀ hι₀)
  · rw [← LftVarConstraint.substLifetimes_openBody, LftVarConstraint.closed_substLifetimes_iff]
    exact hcl
  · rw [← LftVarConstraint.substLifetimes_openFree] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hc
    exact LftLe.substLifetimes ρ (hsat c₀ hc₀)


/-- Closedness of opened constraints does not depend on the opening lifetimes (only on
    their number) nor on the map of the free lifetimes. -/
theorem LftVarConstraint.closed_openBody_mapFree_congr {l l' : List Lifetime}
    (hlen : l.length = l'.length) (f g : Option Lifetime → Option Lifetime)
    {C : List LftVarConstraint}
    (h : LftVarConstraint.Closed (LftVarConstraint.openBody (l.map some)
      (LftVarConstraint.mapFree f C))) :
    LftVarConstraint.Closed (LftVarConstraint.openBody (l'.map some)
      (LftVarConstraint.mapFree g C)) := by
  rw [LftVarConstraint.openBody, LftVarConstraint.closed_openLft_mapFree] at h ⊢
  exact (LftVarConstraint.closed_openLft_congr (by simp [hlen]) C).mp h

/-- **Re-choosing `(γ, β⃗, δ)`.** Two fresh choices for a function-pointer premise are
    exchanged by a permutation fixing the context and `X`, which sends the premise context
    `Γ''' = (Γ.freshBelow γ ∪ {β⃗, open(β⃗, C')}).freshBelow δ` of the first to that of the
    second and the replaced components at `γ₀` to those at `γ`. -/
theorem fnPtr_rechoose_γδ {Γ : LftCtx} {m : Nat} {C' : List LftVarConstraint}
    {X : Finset Lifetime} {γ₀ γ δ₀ δ : Lifetime} {β₀ βs : List Lifetime}
    (hX : ∀ x ∈ LftVarConstraint.lifetimes C', x ∈ X)
    (hγ₀ : γ₀ ∉ Γ.lifetimes ∪ X) (hγ : γ ∉ Γ.lifetimes ∪ X)
    (h₀ : Fresh m β₀ ((Γ.freshBelow γ₀).lifetimes ∪ X))
    (h₁ : Fresh m βs ((Γ.freshBelow γ).lifetimes ∪ X))
    (hcl₀ : LftVarConstraint.Closed (LftVarConstraint.openBody (β₀.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ₀) C')))
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ) C')))
    (hδ₀ : δ₀ ∉ ((Γ.freshBelow γ₀).extend β₀ (LftVarConstraint.openFree (β₀.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).lifetimes ∪ X)
    (hδ : δ ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪ X) :
    ∃ ρ : Equiv.Perm Lifetime,
      (((Γ.freshBelow γ₀).extend β₀ (LftVarConstraint.openFree (β₀.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).freshBelow δ₀).substLifetimes ρ =
        ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ ∧
      β₀.map ρ = βs ∧
      (∀ C₀ : List LftVarConstraint, (∀ x ∈ LftVarConstraint.lifetimes C₀, x ∈ X) →
        LftVarConstraint.substLifetimes ρ (LftVarConstraint.mapFree (Γ.substDead γ₀) C₀) =
          LftVarConstraint.mapFree (Γ.substDead γ) C₀) ∧
      (∀ x : Value, (∀ y ∈ x.allLifetimes, y ∈ X) →
        (x.mapOptLifetimes (Γ.substDead γ₀)).substLifetimes ρ =
          x.mapOptLifetimes (Γ.substDead γ)) := by
  have hsub : ∀ g, Γ.lifetimes ∪ X ⊆ (Γ.freshBelow g).lifetimes ∪ X := fun g y hy => by
    rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.mem_union_left _ (LftCtx.lifetimes_subset_freshBelow Γ g hy)
    · exact Finset.mem_union_right _ hy
  have hF : ∀ (d g : Lifetime) (bs : List Lifetime), g ∉ Γ.lifetimes ∪ X →
      Fresh m bs ((Γ.freshBelow g).lifetimes ∪ X) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (bs.map some)
        (LftVarConstraint.mapFree (Γ.substDead g) C')) →
      d ∉ ((Γ.freshBelow g).extend bs (LftVarConstraint.openFree (bs.map some)
        (LftVarConstraint.mapFree (Γ.substDead g) C'))).lifetimes ∪ X →
      Fresh (m + 2) (d :: g :: bs) (Γ.lifetimes ∪ X) := by
    intro d g bs hg hb hc hd
    simp only [Finset.mem_union, not_or] at hd
    obtain ⟨hdΓ, hdb⟩ := fnPrem_δ_fresh hc hd.1
    have hgb : g ∉ bs := fun hm =>
      hb.not_mem hm (Finset.mem_union_left _ (LftCtx.mem_lifetimes_freshBelow Γ g))
    have hdg : d ≠ g := fun he => hdΓ (by rw [he]; exact LftCtx.mem_lifetimes_freshBelow Γ g)
    refine Fresh.of_forall (by simp [hb.1])
      (List.nodup_cons.mpr ⟨by simp [hdg, hdb], List.nodup_cons.mpr ⟨hgb, hb.2.1⟩⟩)
      (fun β hβ => ?_)
    rcases List.mem_cons.mp hβ with rfl | hβ
    · simp only [Finset.mem_union, not_or]
      exact ⟨fun hm => hdΓ (LftCtx.lifetimes_subset_freshBelow Γ g hm), hd.2⟩
    · rcases List.mem_cons.mp hβ with rfl | hβ
      · exact hg
      · exact fun hm => hb.not_mem hβ (hsub g hm)
  obtain ⟨ρ, hmap, hfix, -⟩ :=
    (hF δ₀ γ₀ β₀ hγ₀ h₀ hcl₀ hδ₀).exists_perm_supp (hF δ γ βs hγ h₁ hcl hδ)
  simp only [List.map_cons, List.cons.injEq] at hmap
  obtain ⟨hρδ, hργ, hmap⟩ := hmap
  have hsymm : ρ.symm γ = γ₀ := by rw [← hργ, Equiv.symm_apply_apply]
  have hΓρ : Γ.substLifetimes ρ = Γ :=
    LftCtx.substLifetimes_eq_self ρ (fun y hy => hfix y (Finset.mem_union_left _ hy))
  have hfb : (Γ.freshBelow γ₀).substLifetimes ρ = Γ.freshBelow γ := by
    rw [LftCtx.freshBelow_substLifetimesR, hΓρ, hργ]
  have hCs : ∀ C₀ : List LftVarConstraint, (∀ x ∈ LftVarConstraint.lifetimes C₀, x ∈ X) →
      LftVarConstraint.substLifetimes ρ (LftVarConstraint.mapFree (Γ.substDead γ₀) C₀) =
        LftVarConstraint.mapFree (Γ.substDead γ) C₀ := fun C₀ hX₀ => by
    have := LftVarConstraint.mapFree_substDead_rename ρ Γ γ C₀
    rw [hΓρ, hsymm, LftVarConstraint.substLifetimes_eq_self
      (fun y hy => hfix y (Finset.mem_union_right _ (hX₀ y hy)))] at this
    exact this.symm
  have hunopen : ∀ x : Value, (∀ y ∈ x.allLifetimes, y ∈ X) →
      (x.mapOptLifetimes (Γ.substDead γ₀)).substLifetimes ρ =
        x.mapOptLifetimes (Γ.substDead γ) := fun x hx => by
    have := Value.mapOpt_substDead_rename ρ Γ γ x
    rw [hΓρ, hsymm, Value.substLifetimes_eq_self
      (fun y hy => hfix y (Finset.mem_union_right _ (hx y hy)))] at this
    exact this.symm
  refine ⟨ρ, ?_, hmap, hCs, hunopen⟩
  rw [LftCtx.freshBelow_substLifetimesR, LftCtx.extend_substLifetimes,
    LftVarConstraint.substLifetimes_openFree, hmap, hfb, hCs C' hX, hρδ]

/-- **A deep function-pointer premise from one fresh choice.** Premises at one fresh
    choice `(γ₀, β⃗₀, δ₀)`, for a relation closed under renaming, give the deep (cofinite)
    premises: every fresh choice is reached by a permutation, which also renames the
    instantiation `ι⃗₀`. -/
theorem fnPtr_deep_of_at {R : LftCtx → Value → Value → Prop}
    (hR : ∀ {Θ : LftCtx} {a b : Value} (ρ : Equiv.Perm Lifetime), R Θ a b →
      R (Θ.substLifetimes ρ) (a.substLifetimes ρ) (b.substLifetimes ρ))
    {Γ : LftCtx} {v w : Value} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} (hv : v = .fnPtr n C τs τ)
    (hw : w = .fnPtr n' C' τs' τ') (hlen : τs.length = τs'.length)
    {γ₀ δ₀ : Lifetime} {β₀ ιs₀ : List Lifetime}
    (hγ₀ : γ₀ ∉ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes)
    (hβ₀ : Fresh n' β₀ ((Γ.freshBelow γ₀).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes))
    (hδ₀ : δ₀ ∉ ((Γ.freshBelow γ₀).extend β₀ (LftVarConstraint.openFree (β₀.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).lifetimes ∪
      v.allLifetimes ∪ w.allLifetimes)
    (hc : LftVarConstraint.Closed (LftVarConstraint.openBody (β₀.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ₀) C')) ∧
      ιs₀.length = n ∧
      (∀ ι ∈ ιs₀, LftLive (((Γ.freshBelow γ₀).extend β₀ (LftVarConstraint.openFree
        (β₀.map some) (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).freshBelow δ₀) ι) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (ιs₀.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ₀) C)) ∧
      (((Γ.freshBelow γ₀).extend β₀ (LftVarConstraint.openFree (β₀.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).freshBelow δ₀).SatisfiesList
        (LftVarConstraint.openFree (ιs₀.map some) (LftVarConstraint.mapFree (Γ.substDead γ₀) C)))
    (hs : ∀ k (hk : k < τs.length),
      R (((Γ.freshBelow γ₀).extend β₀ (LftVarConstraint.openFree (β₀.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).freshBelow δ₀)
        ((τs'[k].mapOptLifetimes (Γ.substDead γ₀)).openBody (β₀.map some))
        ((τs[k].mapOptLifetimes (Γ.substDead γ₀)).openBody (ιs₀.map some)))
    (hr : R (((Γ.freshBelow γ₀).extend β₀ (LftVarConstraint.openFree (β₀.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).freshBelow δ₀)
        ((τ.mapOptLifetimes (Γ.substDead γ₀)).openBody (ιs₀.map some))
        ((τ'.mapOptLifetimes (Γ.substDead γ₀)).openBody (β₀.map some)))
    (L : Finset Lifetime) :
    ∃ ιf : Lifetime → List Lifetime → Lifetime → List Lifetime,
      (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v.allLifetimes ∪ w.allLifetimes →
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')) ∧
        (ιf γ βs δ).length = n ∧
        (∀ ι ∈ ιf γ βs δ, LftLive (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree
          (βs.map some) (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ) ι) ∧
        LftVarConstraint.Closed (LftVarConstraint.openBody ((ιf γ βs δ).map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C)) ∧
        (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ).SatisfiesList
          (LftVarConstraint.openFree ((ιf γ βs δ).map some)
            (LftVarConstraint.mapFree (Γ.substDead γ) C))) ∧
      (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v.allLifetimes ∪ w.allLifetimes →
        ∀ k (hk : k < τs.length),
        R (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ)
          ((τs'[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
          ((τs[k].mapOptLifetimes (Γ.substDead γ)).openBody ((ιf γ βs δ).map some))) ∧
      (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v.allLifetimes ∪ w.allLifetimes →
        R (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ)
          ((τ.mapOptLifetimes (Γ.substDead γ)).openBody ((ιf γ βs δ).map some))
          ((τ'.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))) := by
  obtain ⟨hcl₀, hιlen, hιlive, hclι, hsat⟩ := hc
  obtain ⟨hC₀, hτs₀, hτ₀⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
    (τs := τs) (τ := τ)
  obtain ⟨hC₁, hτs₁, hτ₁⟩ := Value.allLifetimes_fnPtr_components (n := n') (C := C')
    (τs := τs') (τ := τ')
  rw [← hv] at hC₀ hτs₀ hτ₀
  rw [← hw] at hC₁ hτs₁ hτ₁
  set X := v.allLifetimes ∪ w.allLifetimes with hXdef
  have hgX : ∀ (g : Lifetime) (Y : Finset Lifetime),
      g ∉ Y ∪ v.allLifetimes ∪ w.allLifetimes → g ∉ Y ∪ X := fun g Y hg hm => hg (by
    simp only [hXdef, Finset.mem_union] at hm ⊢
    tauto)
  have hgL : ∀ (g : Lifetime) (Y : Finset Lifetime),
      g ∉ L ∪ Y ∪ v.allLifetimes ∪ w.allLifetimes → g ∉ Y ∪ X := fun g Y hg hm => hg (by
    simp only [hXdef, Finset.mem_union] at hm ⊢
    tauto)
  have hβX : ∀ (bs : List Lifetime) (Y : Finset Lifetime),
      Fresh n' bs (L ∪ Y ∪ v.allLifetimes ∪ w.allLifetimes) → Fresh n' bs (Y ∪ X) :=
    fun bs Y h => h.mono fun x hx => by simp only [hXdef, Finset.mem_union] at hx ⊢; tauto
  have hex : ∀ (γ : Lifetime) (βs : List Lifetime) (δ : Lifetime), ∃ ρ : Equiv.Perm Lifetime,
      γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes →
      Fresh n' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
      δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v.allLifetimes ∪ w.allLifetimes →
      (((Γ.freshBelow γ₀).extend β₀ (LftVarConstraint.openFree (β₀.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).freshBelow δ₀).substLifetimes ρ =
        ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ ∧
      β₀.map ρ = βs ∧
      (∀ C₀ : List LftVarConstraint, (∀ x ∈ LftVarConstraint.lifetimes C₀, x ∈ X) →
        LftVarConstraint.substLifetimes ρ (LftVarConstraint.mapFree (Γ.substDead γ₀) C₀) =
          LftVarConstraint.mapFree (Γ.substDead γ) C₀) ∧
      (∀ x : Value, (∀ y ∈ x.allLifetimes, y ∈ X) →
        (x.mapOptLifetimes (Γ.substDead γ₀)).substLifetimes ρ =
          x.mapOptLifetimes (Γ.substDead γ)) := by
    intro γ βs δ
    by_cases hfr : γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes ∧
      Fresh n' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) ∧
      δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v.allLifetimes ∪ w.allLifetimes
    · obtain ⟨hγ, hβ, hδ⟩ := hfr
      have hcl := LftVarConstraint.closed_openBody_mapFree_congr (l := β₀) (l' := βs)
        (hβ₀.1.trans hβ.1.symm)
        (Γ.substDead γ₀) (Γ.substDead γ) hcl₀
      obtain ⟨ρ, h₁, h₂, h₃, h₄⟩ := fnPtr_rechoose_γδ (X := X)
        (fun x hx => Finset.mem_union_right _ (hC₁ x hx)) (hgX γ₀ _ hγ₀) (hgL γ _ hγ)
        (hβ₀.mono fun x hx => by simp only [hXdef, Finset.mem_union] at hx ⊢; tauto)
        (hβX βs _ hβ) hcl₀ hcl (hgX δ₀ _ hδ₀) (hgL δ _ hδ)
      exact ⟨ρ, fun _ _ _ => ⟨h₁, h₂, h₃, h₄⟩⟩
    · exact ⟨Equiv.refl _, fun h₁ h₂ h₃ => absurd ⟨h₁, h₂, h₃⟩ hfr⟩
  choose ρf hρf using hex
  refine ⟨fun γ βs δ => ιs₀.map (ρf γ βs δ), fun γ hγ βs hβ δ hδ => ?_,
    fun γ hγ βs hβ δ hδ k hk => ?_, fun γ hγ βs hβ δ hδ => ?_⟩
  · obtain ⟨hctx, hmap, hCs, -⟩ := hρf γ βs δ hγ hβ hδ
    have hcl := LftVarConstraint.closed_openBody_mapFree_congr (l := β₀) (l' := βs)
        (hβ₀.1.trans hβ.1.symm)
      (Γ.substDead γ₀) (Γ.substDead γ) hcl₀
    obtain ⟨hl', hcl', hsat'⟩ := fnInst_cond_rename (ρf γ βs δ) hιlive hclι hsat
    rw [hctx] at hl' hsat'
    rw [hCs C (fun x hx => Finset.mem_union_left _ (hC₀ x hx))] at hcl' hsat'
    exact ⟨hcl, by simp [hιlen], hl', hcl', hsat'⟩
  · obtain ⟨hctx, hmap, -, hunopen⟩ := hρf γ βs δ hγ hβ hδ
    have ih := hR (ρf γ βs δ) (hs k hk)
    rw [hctx, Value.substLifetimes_openBody, Value.substLifetimes_openBody, hmap,
      hunopen _ (fun y hy => Finset.mem_union_right _ (hτs₁ _ (List.getElem_mem _) y hy)),
      hunopen _ (fun y hy => Finset.mem_union_left _ (hτs₀ _ (List.getElem_mem hk) y hy))] at ih
    exact ih
  · obtain ⟨hctx, hmap, -, hunopen⟩ := hρf γ βs δ hγ hβ hδ
    have ih := hR (ρf γ βs δ) hr
    rw [hctx, Value.substLifetimes_openBody, Value.substLifetimes_openBody, hmap,
      hunopen _ (fun y hy => Finset.mem_union_left _ (hτ₀ y hy)),
      hunopen _ (fun y hy => Finset.mem_union_right _ (hτ₁ y hy))] at ih
    exact ih


/-- **Deep premises from premises of the uninstantiated shape** (same arity, both pointers
    opened at `β⃗`, compared in `Γ''`, cofinite in `(γ, β⃗)`): instantiate at `ι⃗ := β⃗`
    with a fresh `δ` at one choice (`fnPtr_same_setup`), then rename to every fresh choice
    (`fnPtr_deep_of_at`). -/
theorem fnPtr_deep_of_same {R : LftCtx → Value → Value → Prop}
    (hR : ∀ {Θ : LftCtx} {a b : Value} (ρ : Equiv.Perm Lifetime), R Θ a b →
      R (Θ.substLifetimes ρ) (a.substLifetimes ρ) (b.substLifetimes ρ))
    (hweak : ∀ {Θ : LftCtx} {a b : Value} {δ : Lifetime}, R Θ a b → δ ∉ Θ.live →
      δ ∉ a.allLifetimes → δ ∉ b.allLifetimes → R (Θ.freshBelow δ) a b)
    {Γ : LftCtx} {v w : Value} {n : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} (hv : v = .fnPtr n C τs τ)
    (hw : w = .fnPtr n C' τs' τ') (hlen : τs.length = τs'.length) (L : Finset Lifetime)
    (hc : (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')) ∧
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C)) ∧
        ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).SatisfiesList
          (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C))))
    (hs : (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        ∀ k (hk : k < τs.length),
        R ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')))
          ((τs'[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
          ((τs[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))))
    (hr : (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        R ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')))
          ((τ.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
          ((τ'.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some)))) :
    ∃ ιf : Lifetime → List Lifetime → Lifetime → List Lifetime,
      (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v.allLifetimes ∪ w.allLifetimes →
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')) ∧
        (ιf γ βs δ).length = n ∧
        (∀ ι ∈ ιf γ βs δ, LftLive (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ) ι) ∧
        LftVarConstraint.Closed (LftVarConstraint.openBody ((ιf γ βs δ).map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C)) ∧
        (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ).SatisfiesList
          (LftVarConstraint.openFree ((ιf γ βs δ).map some)
            (LftVarConstraint.mapFree (Γ.substDead γ) C))) ∧
      (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v.allLifetimes ∪ w.allLifetimes →
        ∀ k (hk : k < τs.length),
        R (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ)
          ((τs'[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
          ((τs[k].mapOptLifetimes (Γ.substDead γ)).openBody ((ιf γ βs δ).map some))) ∧
      (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v.allLifetimes ∪ w.allLifetimes →
        R (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ)
          ((τ.mapOptLifetimes (Γ.substDead γ)).openBody ((ιf γ βs δ).map some))
          ((τ'.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))) := by
  obtain ⟨γ₀, hγ₀⟩ := Lifetime.exists_fresh (L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes)
  obtain ⟨β₀, hβ₀⟩ := Fresh.exists (L ∪ (Γ.freshBelow γ₀).lifetimes ∪ v.allLifetimes ∪
    w.allLifetimes) n
  obtain ⟨hC', hC, hsat⟩ := hc γ₀ hγ₀ β₀ hβ₀
  have hfr : Fresh n β₀ ((Γ.freshBelow γ₀).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) :=
    hβ₀.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
  obtain ⟨δ₀, hδ₀, hlive, hsat', hargs', hret'⟩ := fnPtr_same_setup (R := R) (τ_fn := v)
    (τ'_fn := w) (γ := γ₀) (C := LftVarConstraint.mapFree (Γ.substDead γ₀) C)
    (C' := LftVarConstraint.mapFree (Γ.substDead γ₀) C')
    (τs := τs.map (Value.mapOptLifetimes (Γ.substDead γ₀)))
    (τs' := τs'.map (Value.mapOptLifetimes (Γ.substDead γ₀)))
    (τ := τ.mapOptLifetimes (Γ.substDead γ₀)) (τ' := τ'.mapOptLifetimes (Γ.substDead γ₀))
    hweak (by rw [hw]; simp only [Value.replaceDead, Value.mapOptLifetimes])
    (by simpa using hlen) hfr hC' hsat
    (fun k hk => by
      simpa only [List.getElem_map] using hs γ₀ hγ₀ β₀ hβ₀ k (by simpa using hk))
    (hr γ₀ hγ₀ β₀ hβ₀)
  exact fnPtr_deep_of_at hR hv hw hlen
    (fun hm => hγ₀ (by simp only [Finset.mem_union] at hm ⊢; tauto)) hfr hδ₀
    ⟨hC', hβ₀.1, hlive, hC, hsat'⟩
    (fun k hk => by
      have h := hargs' k (by simpa using hk)
      rwa [List.getElem_map, List.getElem_map] at h) hret' L

end

mutual

theorem SubtypeDTFH.rename {D : DeclCtx} {Δ : TyVarCtx} (ρ : Equiv.Perm Lifetime) :
    ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v w : Value},
    SubtypeDTFH D Δ n Γ Α v w →
    SubtypeDTFH D Δ n (Γ.substLifetimes ρ) (Α.image (Option.map ρ))
      (v.substLifetimes ρ) (w.substLifetimes ρ)
  | _, _, _, _, _, .refl he => by subst he; exact .refl rfl
  | _, Γ, Α, _, _, .literalValue (lit := l) he₀ he₁ => by
      subst he₀ he₁
      simpa [Value.substLifetimes, Literal.Val.toType] using
        (SubtypeDTFH.literalValue (D := D) (Δ := Δ) (n := _)
          (Γ := Γ.substLifetimes ρ) (Α := Α.image (Option.map ρ)) (lit := l) rfl rfl)
  | _, _, _, _, _, .symbolicElim he₀ he₁ => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .symbolicElim rfl rfl
  | _, _, _, _, _, .symbolicSubtype he₀ he₁ h => by
      subst he₀ he₁
      have ih := h.rename ρ
      simp only [Value.substLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl ih
  | _, _, _, _, _, .ifThenElse he₀ he₁ h₀ h₁ => by
      subst he₀ he₁
      have ih₀ := h₀.rename ρ
      have ih₁ := h₁.rename ρ
      simp only [Value.substLifetimes] at ih₀ ih₁ ⊢
      exact .ifThenElse rfl rfl ih₀ ih₁
  | _, _, _, _, _, .symbolicLeft he h => by
      subst he
      have ih := h.rename ρ
      simp only [Value.substLifetimes] at ih ⊢
      exact .symbolicLeft rfl ih
  | _, _, _, _, _, .mutBorrow he₀ he₁ hl hp hc hwN => by
      subst he₀ he₁
      have ihp := hp.rename ρ
      have ihc := hc.rename ρ
      simp only [Finset.image_empty] at ihp
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl rfl (LftLe.substLifetimesR ρ hl) ihp
        (ihc.retarget (LftSet.filterLe_image_subst_retarget ρ))
        (Value.WellFormed.substLifetimes ρ hwN)
  | _, _, _, _, _, .shrBorrow he₀ he₁ hl h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl rfl (LftLe.substLifetimesR ρ hl) (h.rename ρ)
  | _, _, _, _, _, .mutLoan he₀ he₁ hl h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl rfl (LftLe.substLifetimesR ρ hl) (h.rename ρ)
  | _, _, _, _, _, .shrLoan he₀ he₁ hl h => by
      subst he₀ he₁
      have ih := h.rename ρ
      rw [Finset.image_insert] at ih
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoan rfl rfl (LftLe.substLifetimesR ρ hl) ih
  | _, _, _, _, _, .resLoan he₀ he₁ hα hβ hp hc hf hwN => by
      subst he₀ he₁
      have ihp := hp.rename ρ
      simp only [Finset.image_empty] at ihp
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl rfl (LftLe.substLifetimesR ρ hα) (LftLe.substLifetimesR ρ hβ) ihp
        ((hc.rename ρ).retarget (LftSet.filterLe_image_subst_retarget ρ)) (hf.rename ρ)
        (Value.WellFormed.substLifetimes ρ hwN)
  | _, _, _, _, _, .resBorrow he₀ he₁ hα hβ hp hf hwN => by
      subst he₀ he₁
      have ihf := hf.rename ρ
      simp only [Finset.image_empty] at ihf
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrow rfl rfl (LftLe.substLifetimesR ρ hα) (LftLe.substLifetimesR ρ hβ)
        ((hp.rename ρ).retarget (LftSet.filterLe_image_subst_retarget ρ)) ihf
        (Value.WellFormed.substLifetimes ρ hwN)
  | _, _, _, _, _, .resLoanLeft he hpc hcf hs hce hguard h hwN => by
      subst he
      have ih := h.rename ρ
      have hs' := ((subtypeBlock_substLifetimes (D := D) (Δ := Δ)).2.1 hs (σ := ρ)).change_alpha
        (LftSet.filterLe_image_subst ρ)
      have hg := Forgettable.substLifetimesR ρ hguard
      simp only [Finset.image_empty, Value.substLifetimes] at hg
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resLoanLeft rfl (Compat.substLifetimes ρ hpc) (Compat.substLifetimes ρ hcf) hs'
        (Compat.substLifetimes ρ hce) hg ih
        (Value.WellFormed.substLifetimes ρ hwN)
  | _, _, _, _, _, .resBorrowLeft he hd h => by
      subst he
      have ih := h.rename ρ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resBorrowLeft rfl (LftDead.substLifetimesR ρ hd) ih
  | _, _, _, _, _, .resLoanRight he hd hpc hcf h hwN₁ hwN₂ => by
      subst he
      have ih := h.rename ρ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resLoanRight rfl (LftDead.substLifetimesR ρ hd) (Compat.substLifetimes ρ hpc)
        (Compat.substLifetimes ρ hcf) ih
        (Value.WellFormed.substLifetimes ρ hwN₁)
        (Value.WellFormed.substLifetimes ρ hwN₂)
  | _, _, _, _, _, .resBorrowRight he h hwN => by
      subst he
      have ih := h.rename ρ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resBorrowRight rfl ih
        (Value.WellFormed.substLifetimes ρ hwN)
  | _, _, _, _, _, .shrLoanSubsumed he₀ he₁ hm hl h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem (Option.map ρ) hm)
        (LftLe.substLifetimesR ρ hl) (h.rename ρ)
  | _, _, _, _, _, .box he₀ he₁ h => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .box rfl rfl (h.rename ρ)
  | _, _, _, _, _, .tuple he₀ he₁ hlen h => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .tuple rfl rfl (by simpa using hlen) (fun i hi => by
        simpa only [List.getElem_map] using (h i (by simpa using hi)).rename ρ)
  | _, _, _, _, _, .bot he₀ he₁ hf hc hwN => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .bot rfl rfl (Forgettable.substLifetimesR ρ hf) (Compat.substLifetimes ρ hc)
        (Value.WellFormed.substLifetimes ρ hwN)
  | _, _, _, _, _, .mutLoanDeadLeft he₀ he₁ hd h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanDeadLeft rfl rfl (LftDead.substLifetimesR ρ hd) (h.rename ρ)
  | _, _, _, _, _, .shrLoanDeadLeft he₀ he₁ hd h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanDeadLeft rfl rfl (LftDead.substLifetimesR ρ hd) (h.rename ρ)
  | _, _, _, _, _, .mutLoanRight he₀ he₁ h hf => by
      subst he₀ he₁
      have ih := h.rename ρ
      rw [LftCtx.kill_substLifetimesR] at ih
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanRight rfl rfl ih (Forgettable.substLifetimesR ρ hf)
  | _, _, _, _, _, .mutLoanSame he₀ he₁ h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanSame rfl rfl (h.rename ρ)
  | _, _, _, _, _, .shrLoanRight he₀ he₁ h => by
      subst he₀ he₁
      have ih := h.rename ρ
      rw [Finset.image_insert] at ih
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanRight rfl rfl ih
  | _, _, _, _, _, .adt he₀ he₁ hd hlenα hα hlenτ h hcall hwN' hwN => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .adt rfl rfl hd (by simpa using hlenα)
        (fun i hi => by
          simpa only [List.getElem_map] using
            LftComp.substLifetimesR ρ (hα i (by simpa using hi)))
        (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using (h j (by simpa using hj)).rename ρ)
        (fun j hj hcj => by
          have hc := hcall j (by simpa using hj) hcj
          simp only [List.getElem_map]
          exact ⟨hc.1.substLifetimes _ _, hc.2.substLifetimes _ _⟩)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes ρ (hwN' j (by simpa using hj)))
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes ρ (hwN j (by simpa using hj)))
  | _, _, _, _, _, .cons he₀ he₁ hlenτ hc hlenυ h hwN' => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .cons rfl rfl (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes ρ (hc j (by simpa using hj)))
        (by simpa using hlenυ)
        (fun k hk => by
          simpa only [List.getElem_map] using (h k (by simpa using hk)).rename ρ)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes ρ (hwN' j (by simpa using hj)))
  | _, _, _, _, _, .consAdt he₀ he₁ hd hlenα hlenτ hc hcs hwf hn hτf hlenυ h => by
      subst he₀ he₁ hτf
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes ρ (hc j (by simpa using hj)))
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcs j (by simpa using hj) hcj).substLifetimes ρ _)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes ρ (hwf j (by simpa using hj)))
        hn (TypeDecl.fieldTypes_substLifetimes (σ := ρ) rfl)
        (by simpa using hlenυ)
        (fun k hk => by
          simpa only [List.getElem_map] using (h k (by simpa using hk)).rename ρ)
  | _, _, _, _, _, .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h hcN hwN hwN' => by
      subst he₀ he₁ hτf
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .adtStruct rfl rfl hd (by simpa using hlenα) hone (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes ρ (hc j (by simpa using hj)))
        (TypeDecl.fieldTypes_substLifetimes (σ := ρ) rfl)
        (by simpa using hlenυ)
        (fun k hk => by
          simpa only [List.getElem_map] using (h k (by simpa using hk)).rename ρ)
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcN j (by simpa using hj) hcj).substLifetimesMap _)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes ρ (hwN j (by simpa using hj)))
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes ρ (hwN' j (by simpa using hj)))
  | _, _, _, _, _, .adtStructAdt (T_d := T_d) (αs := αs) (αs' := αs') (τs := τs) (τs' := τs')
      he₀ he₁ hd hone hlenα hlenα' hlenτ hc hcs hwf h hcN hwN => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adtStructAdt rfl rfl hd hone (by simpa using hlenα) (by simpa using hlenα')
        (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes ρ (hc j (by simpa using hj)))
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcs j (by simpa using hj) hcj).substLifetimes ρ _)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes ρ (hwf j (by simpa using hj)))
        (fun k hk => ?_)
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcN j (by simpa using hj) hcj).substLifetimesMap _)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes ρ (hwN j (by simpa using hj)))
      have e₀ := TypeDecl.fieldTypes_substLifetimes (T_d := T_d) (n := 0) (αs := αs) (τs := τs)
        (σ := ρ) rfl
      have e₁ := TypeDecl.fieldTypes_substLifetimes (T_d := T_d) (n := 0) (αs := αs')
        (τs := τs') (σ := ρ) rfl
      have hk' : k < (T_d.fieldTypes 0 αs τs).length := by simpa [e₀] using hk
      have ih := (h k hk').rename ρ
      simp only [e₀, e₁, List.getElem_map]
      exact ih
  | _, _, _, _, _, .fnPtr (m := m) (m' := m') (C := C) (C' := C') (τs := τs) (τs' := τs')
      (τ := τ) (τ' := τ') he₀ he₁ hcs hcs' hlen L ιf hc hs h hwN => by
      subst he₀ he₁
      have e₀ : (Value.fnPtr m C τs τ).substLifetimes ρ = .fnPtr m
          (LftVarConstraint.substLifetimes ρ C) (τs.map (Value.substLifetimes ρ))
          (τ.substLifetimes ρ) := by
        simp [Value.substLifetimes, LftVarConstraint.substLifetimes]
      have e₁ : (Value.fnPtr m' C' τs' τ').substLifetimes ρ = .fnPtr m'
          (LftVarConstraint.substLifetimes ρ C') (τs'.map (Value.substLifetimes ρ))
          (τ'.substLifetimes ρ) := by
        simp [Value.substLifetimes, LftVarConstraint.substLifetimes]
      refine .fnPtr e₀ e₁ (hcs.substLifetimes _ _) (hcs'.substLifetimes _ _)
        (by simpa using hlen) (L.image ρ)
        (fun γ' βs' δ' => (ιf (ρ.symm γ') (βs'.map ρ.symm) (ρ.symm δ')).map ρ)
        (fun γ' hγ' βs' hfr' δ' hδ' => ?_) (fun γ' hγ' βs' hfr' δ' hδ' k hk => ?_)
        (fun γ' hγ' βs' hfr' δ' hδ' => ?_)
        (by simpa using Value.WellFormed.substLifetimes ρ hwN)
      · rw [LftCtx.freshBelow_rename] at hfr'
        rw [fnCtx2_rename] at hδ'
        obtain ⟨hc₁, hιlen, hιl, hclι, hsat⟩ := hc _ (Lifetime.not_mem_rename_back ρ hγ') _
          (Fresh.rename_back ρ hfr') _ (Lifetime.not_mem_rename_back ρ hδ')
        obtain ⟨hl', hcl', hsat'⟩ := fnInst_cond_rename ρ hιl hclι hsat
        rw [fnCtx3_rename, LftVarConstraint.mapFree_substDead_rename,
          LftVarConstraint.mapFree_substDead_rename]
        exact ⟨closed_openBody_rename ρ βs' hc₁, by simp [hιlen], hl', hcl', hsat'⟩
      · rw [LftCtx.freshBelow_rename] at hfr'
        rw [fnCtx2_rename] at hδ'
        have ih := (hs _ (Lifetime.not_mem_rename_back ρ hγ') _ (Fresh.rename_back ρ hfr') _
          (Lifetime.not_mem_rename_back ρ hδ') k (by simpa using hk)).rename ρ
        rw [← fnCtx3_rename, Value.openBody_rename, Value.substLifetimes_openBody, Finset.image_empty] at ih
        simp only [List.getElem_map, Value.mapOpt_substDead_rename]
        exact ih
      · rw [LftCtx.freshBelow_rename] at hfr'
        rw [fnCtx2_rename] at hδ'
        have ih := (h _ (Lifetime.not_mem_rename_back ρ hγ') _ (Fresh.rename_back ρ hfr') _
          (Lifetime.not_mem_rename_back ρ hδ')).rename ρ
        rw [← fnCtx3_rename, Value.openBody_rename, Value.substLifetimes_openBody, Finset.image_empty] at ih
        simp only [Value.mapOpt_substDead_rename]
        exact ih

theorem SubtypeVDTFH.rename {D : DeclCtx} {Δ : TyVarCtx} (ρ : Equiv.Perm Lifetime) :
    ∀ {n : Nat} {Γ : LftCtx} {q : Variance} {v w : Value},
    SubtypeVDTFH D Δ n Γ q v w →
    SubtypeVDTFH D Δ n (Γ.substLifetimes ρ) q (v.substLifetimes ρ) (w.substLifetimes ρ)
  | _, _, _, _, _, .covariant h => by
      have ih := h.rename ρ
      rw [Finset.image_empty] at ih
      exact .covariant ih
  | _, _, _, _, _, .contravariant h => by
      have ih := h.rename ρ
      rw [Finset.image_empty] at ih
      exact .contravariant ih
  | _, _, _, _, _, .invariant h h' => by
      have ih := h.rename ρ
      have ih' := h'.rename ρ
      rw [Finset.image_empty] at ih ih'
      exact .invariant ih ih'

theorem SharedDTFH.rename {D : DeclCtx} {Δ : TyVarCtx} (ρ : Equiv.Perm Lifetime) :
    ∀ {n : Nat} {Γ : LftCtx} {v w : Value},
    SharedDTFH D Δ n Γ v w →
    SharedDTFH D Δ n (Γ.substLifetimes ρ) (v.substLifetimes ρ) (w.substLifetimes ρ)
  | _, _, _, _, .refl he => by subst he; exact .refl rfl
  | _, Γ, _, _, .literalValue (lit := l) he₀ he₁ => by
      subst he₀ he₁
      simpa [Value.substLifetimes, Literal.Val.toType] using
        (SharedDTFH.literalValue (D := D) (Δ := Δ) (n := _)
          (Γ := Γ.substLifetimes ρ) (lit := l) rfl rfl)
  | _, _, _, _, .mutBorrow he₀ he₁ hl hp hc hwN => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl rfl (LftLe.substLifetimesR ρ hl) (hp.rename ρ) (hc.rename ρ)
        (Value.WellFormed.substLifetimes ρ hwN)
  | _, _, _, _, .shrBorrow he₀ he₁ hl h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl rfl (LftLe.substLifetimesR ρ hl) (h.rename ρ)
  | _, _, _, _, .mutLoan he₀ he₁ hl h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl rfl (LftLe.substLifetimesR ρ hl) (h.rename ρ)
  | _, _, _, _, .shrLoan he₀ he₁ h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoan rfl rfl (h.rename ρ)
  | _, _, _, _, .resBorrow he₀ he₁ hα hβ hp hf hwN => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrow rfl rfl (LftLe.substLifetimesR ρ hα) (LftLe.substLifetimesR ρ hβ)
        (hp.rename ρ) (hf.rename ρ)
        (Value.WellFormed.substLifetimes ρ hwN)
  | _, _, _, _, .resLoan he₀ he₁ hα hβ hp hc hf hwN => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl rfl (LftLe.substLifetimesR ρ hα) (LftLe.substLifetimesR ρ hβ)
        (Compat.substLifetimes ρ hp) (hc.rename ρ) (hf.rename ρ)
        (Value.WellFormed.substLifetimes ρ hwN)
  | _, _, _, _, .symbolicLeft he h => by
      subst he
      have ih := h.rename ρ
      simp only [Value.substLifetimes] at ih ⊢
      exact .symbolicLeft rfl ih
  | _, _, _, _, .resBorrowLeft he hd h => by
      subst he
      have ih := h.rename ρ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resBorrowLeft rfl (LftDead.substLifetimesR ρ hd) ih
  | _, _, _, _, .resBorrowRightF he h => by
      subst he
      have ih := h.rename ρ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resBorrowRightF rfl ih
  | _, _, _, _, .resLoanLeft he hpc hcf h hwN => by
      subst he
      have ih := h.rename ρ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      refine .resLoanLeft rfl (Compat.substLifetimes ρ hpc) (Compat.substLifetimes ρ hcf) ih ?_
      rcases hwN with hd | ⟨t, hpt, hwt⟩
      · exact .inl (LftDead.substLifetimesR ρ hd)
      · exact .inr ⟨t.substLifetimes ρ, Compat.substLifetimes ρ hpt,
          Value.WellFormed.substLifetimes ρ hwt⟩
  | _, _, _, _, .resLoanRightF he hd hpc hcf h hwN₁ hwN₂ => by
      subst he
      have ih := h.rename ρ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resLoanRightF rfl (LftDead.substLifetimesR ρ hd) (Compat.substLifetimes ρ hpc)
        (Compat.substLifetimes ρ hcf) ih
        (Value.WellFormed.substLifetimes ρ hwN₁)
        (Value.WellFormed.substLifetimes ρ hwN₂)
  | _, _, _, _, .box he₀ he₁ h => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .box rfl rfl (h.rename ρ)
  | _, _, _, _, .tuple he₀ he₁ hlen h => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .tuple rfl rfl (by simpa using hlen) (fun i hi => by
        simpa only [List.getElem_map] using (h i (by simpa using hi)).rename ρ)
  | _, _, _, _, .bot he₀ he₁ hc hwN => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .bot rfl rfl (Compat.substLifetimes ρ hc)
        (Value.WellFormed.substLifetimes ρ hwN)
  | _, _, _, _, .mutLoanDeadLeft he₀ he₁ hd h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanDeadLeft rfl rfl (LftDead.substLifetimesR ρ hd) (h.rename ρ)
  | _, _, _, _, .shrLoanLeft he₀ he₁ h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanLeft rfl rfl (h.rename ρ)
  | _, _, _, _, .mutLoanRight he₀ he₁ h => by
      subst he₀ he₁
      have ih := h.rename ρ
      rw [LftCtx.kill_substLifetimesR] at ih
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanRight rfl rfl ih
  | _, _, _, _, .shrLoanRight he₀ he₁ h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanRight rfl rfl (h.rename ρ)
  | _, _, _, _, .adt he₀ he₁ hd hlenα hα hlenτ h hcall hwN' hwN => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .adt rfl rfl hd (by simpa using hlenα)
        (fun i hi => by
          simpa only [List.getElem_map] using
            LftComp.substLifetimesR ρ (hα i (by simpa using hi)))
        (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using (h j (by simpa using hj)).rename ρ)
        (fun j hj hcj => by
          have hc := hcall j (by simpa using hj) hcj
          simp only [List.getElem_map]
          exact ⟨hc.1.substLifetimes _ _, hc.2.substLifetimes _ _⟩)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes ρ (hwN' j (by simpa using hj)))
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes ρ (hwN j (by simpa using hj)))
  | _, _, _, _, .cons he₀ he₁ hlenτ hc hlenυ h hwN' => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .cons rfl rfl (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes ρ (hc j (by simpa using hj)))
        (by simpa using hlenυ)
        (fun k hk => by
          simpa only [List.getElem_map] using (h k (by simpa using hk)).rename ρ)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes ρ (hwN' j (by simpa using hj)))
  | _, _, _, _, .consAdt he₀ he₁ hd hlenα hlenτ hc hcs hwf hn hτf hlenυ h => by
      subst he₀ he₁ hτf
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes ρ (hc j (by simpa using hj)))
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcs j (by simpa using hj) hcj).substLifetimes ρ _)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes ρ (hwf j (by simpa using hj)))
        hn (TypeDecl.fieldTypes_substLifetimes (σ := ρ) rfl)
        (by simpa using hlenυ)
        (fun k hk => by
          simpa only [List.getElem_map] using (h k (by simpa using hk)).rename ρ)
  | _, _, _, _, .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h hcN hwN hwN' => by
      subst he₀ he₁ hτf
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .adtStruct rfl rfl hd (by simpa using hlenα) hone (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes ρ (hc j (by simpa using hj)))
        (TypeDecl.fieldTypes_substLifetimes (σ := ρ) rfl)
        (by simpa using hlenυ)
        (fun k hk => by
          simpa only [List.getElem_map] using (h k (by simpa using hk)).rename ρ)
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcN j (by simpa using hj) hcj).substLifetimesMap _)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes ρ (hwN j (by simpa using hj)))
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes ρ (hwN' j (by simpa using hj)))
  | _, _, _, _, .adtStructAdt (T_d := T_d) (αs := αs) (αs' := αs') (τs := τs) (τs' := τs')
      he₀ he₁ hd hone hlenα hlenα' hlenτ hc hcs hwf h hcN hwN => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adtStructAdt rfl rfl hd hone (by simpa using hlenα) (by simpa using hlenα')
        (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes ρ (hc j (by simpa using hj)))
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcs j (by simpa using hj) hcj).substLifetimes ρ _)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes ρ (hwf j (by simpa using hj)))
        (fun k hk => ?_)
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcN j (by simpa using hj) hcj).substLifetimesMap _)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes ρ (hwN j (by simpa using hj)))
      have e₀ := TypeDecl.fieldTypes_substLifetimes (T_d := T_d) (n := 0) (αs := αs) (τs := τs)
        (σ := ρ) rfl
      have e₁ := TypeDecl.fieldTypes_substLifetimes (T_d := T_d) (n := 0) (αs := αs')
        (τs := τs') (σ := ρ) rfl
      have hk' : k < (T_d.fieldTypes 0 αs τs).length := by simpa [e₀] using hk
      have ih := (h k hk').rename ρ
      simp only [e₀, e₁, List.getElem_map]
      exact ih
  | _, _, _, _, .fnPtr (m := m) (m' := m') (C := C) (C' := C') (τs := τs) (τs' := τs')
      (τ := τ) (τ' := τ') he₀ he₁ hcs hcs' hlen L ιf hc hs h hwN => by
      subst he₀ he₁
      have e₀ : (Value.fnPtr m C τs τ).substLifetimes ρ = .fnPtr m
          (LftVarConstraint.substLifetimes ρ C) (τs.map (Value.substLifetimes ρ))
          (τ.substLifetimes ρ) := by
        simp [Value.substLifetimes, LftVarConstraint.substLifetimes]
      have e₁ : (Value.fnPtr m' C' τs' τ').substLifetimes ρ = .fnPtr m'
          (LftVarConstraint.substLifetimes ρ C') (τs'.map (Value.substLifetimes ρ))
          (τ'.substLifetimes ρ) := by
        simp [Value.substLifetimes, LftVarConstraint.substLifetimes]
      refine .fnPtr e₀ e₁ (hcs.substLifetimes _ _) (hcs'.substLifetimes _ _)
        (by simpa using hlen) (L.image ρ)
        (fun γ' βs' δ' => (ιf (ρ.symm γ') (βs'.map ρ.symm) (ρ.symm δ')).map ρ)
        (fun γ' hγ' βs' hfr' δ' hδ' => ?_) (fun γ' hγ' βs' hfr' δ' hδ' k hk => ?_)
        (fun γ' hγ' βs' hfr' δ' hδ' => ?_)
        (by simpa using Value.WellFormed.substLifetimes ρ hwN)
      · rw [LftCtx.freshBelow_rename] at hfr'
        rw [fnCtx2_rename] at hδ'
        obtain ⟨hc₁, hιlen, hιl, hclι, hsat⟩ := hc _ (Lifetime.not_mem_rename_back ρ hγ') _
          (Fresh.rename_back ρ hfr') _ (Lifetime.not_mem_rename_back ρ hδ')
        obtain ⟨hl', hcl', hsat'⟩ := fnInst_cond_rename ρ hιl hclι hsat
        rw [fnCtx3_rename, LftVarConstraint.mapFree_substDead_rename,
          LftVarConstraint.mapFree_substDead_rename]
        exact ⟨closed_openBody_rename ρ βs' hc₁, by simp [hιlen], hl', hcl', hsat'⟩
      · rw [LftCtx.freshBelow_rename] at hfr'
        rw [fnCtx2_rename] at hδ'
        have ih := (hs _ (Lifetime.not_mem_rename_back ρ hγ') _ (Fresh.rename_back ρ hfr') _
          (Lifetime.not_mem_rename_back ρ hδ') k (by simpa using hk)).rename ρ
        rw [← fnCtx3_rename, Value.openBody_rename, Value.substLifetimes_openBody] at ih
        simp only [List.getElem_map, Value.mapOpt_substDead_rename]
        exact ih
      · rw [LftCtx.freshBelow_rename] at hfr'
        rw [fnCtx2_rename] at hδ'
        have ih := (h _ (Lifetime.not_mem_rename_back ρ hγ') _ (Fresh.rename_back ρ hfr') _
          (Lifetime.not_mem_rename_back ρ hδ')).rename ρ
        rw [← fnCtx3_rename, Value.openBody_rename, Value.substLifetimes_openBody] at ih
        simp only [Value.mapOpt_substDead_rename]
        exact ih
  | _, _, _, _, .symbolicElim he₀ he₁ => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .symbolicElim rfl rfl
  | _, _, _, _, .symbolicSubtype he₀ he₁ h => by
      subst he₀ he₁
      have ih := h.rename ρ
      simp only [Value.substLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl ih
  | _, _, _, _, .ifThenElse he₀ he₁ h₀ h₁ => by
      subst he₀ he₁
      have ih₀ := h₀.rename ρ
      have ih₁ := h₁.rename ρ
      simp only [Value.substLifetimes] at ih₀ ih₁ ⊢
      exact .ifThenElse rfl rfl ih₀ ih₁

theorem SharedVDTFH.rename {D : DeclCtx} {Δ : TyVarCtx} (ρ : Equiv.Perm Lifetime) :
    ∀ {n : Nat} {Γ : LftCtx} {q : Variance} {v w : Value},
    SharedVDTFH D Δ n Γ q v w →
    SharedVDTFH D Δ n (Γ.substLifetimes ρ) q (v.substLifetimes ρ) (w.substLifetimes ρ)
  | _, _, _, _, _, .covariant h => .covariant (h.rename ρ)
  | _, _, _, _, _, .contravariant h => .contravariant (h.rename ρ)
  | _, _, _, _, _, .invariant h h' => .invariant (h.rename ρ) (h'.rename ρ)

end

end BorrowCheck.BC

end
