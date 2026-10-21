/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedMonoPos — P-mono at the polarity `+`.

  BC's (shared) subtyping read in a context below `Γ` is a mixed derivation at `+`. The only
  case beyond `ofBCBlock` is BC's `Subtype-FnPtr`, read by `-FnPtr-Pos`, whose `β⃗` must be
  fresh for `lifetimes(Γ) ∪ G` (RC-1) while BC opens them fresh for `lifetimes(K)` only: the
  output premise is obtained by the induction hypothesis in the context renamed along the
  permutation `ρ` exchanging BC's `β⃗` with fresh `β⃗'`, then renamed back along `ρ`
  (`SubtypeMixed.substLifetimes_pol`); the parameters are BC derivations, renamed by BC's
  transport and read at `−Γ` by `-FnPtr-Neg-Local` (P-mono at `ε ≠ +`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedRename

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftLe LftRenaming)

/-- The renaming data of the function-pointer case of P-mono at `+`. -/
private theorem fnPos_swap {K : BC.LftCtx} {Γ : LftCtx} {G Y : Finset BC.Lifetime} {n : Nat}
    {C C' : List BC.LftVarConstraint} {τs τs' : List BC.Value} {τ τ' : BC.Value}
    {βs : List BC.Lifetime}
    (hfr : BC.Fresh n βs (K.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes ∪
      (BC.Value.fnPtr n C' τs' τ').allLifetimes))
    (hC' : BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (βs.map some) C'))
    (hC : BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (βs.map some) C))
    (hsat : (K.extend βs (BC.LftVarConstraint.openFree (βs.map some) C')).SatisfiesList
      (BC.LftVarConstraint.openFree (βs.map some) C))
    (hle : BC.Ctx.Le K Γ.toLftCtx) :
    ∃ (βs' : List BC.Lifetime) (ρ : Equiv.Perm BC.Lifetime),
      BC.Fresh n βs' (Γ.lifetimes ∪ Y ∪ G ∪ (BC.Value.fnPtr n C τs τ).allLifetimes ∪
        (BC.Value.fnPtr n C' τs' τ').allLifetimes) ∧
      BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (βs'.map some) C') ∧
      BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (βs'.map some) C) ∧
      (Γ.toLftCtx.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C')).SatisfiesList
        (BC.LftVarConstraint.openFree (βs'.map some) C) ∧
      BC.Ctx.Le (K.extend βs (BC.LftVarConstraint.openFree (βs.map some) C'))
        ((Γ.toLftCtx.substLifetimes ρ.symm).extend βs
          (BC.LftVarConstraint.openFree (βs.map some) C')) ∧
      BC.LftCtx.substLifetimes ρ ((Γ.toLftCtx.substLifetimes ρ.symm).extend βs
          (BC.LftVarConstraint.openFree (βs.map some) C')) =
        Γ.toLftCtx.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C') ∧
      (G.image ρ.symm).image ρ = G ∧
      (∀ k (hk : k < τs.length),
        (τs[k].openBody (βs.map some)).substLifetimes ρ = τs[k].openBody (βs'.map some)) ∧
      (∀ k (hk : k < τs'.length),
        (τs'[k].openBody (βs.map some)).substLifetimes ρ = τs'[k].openBody (βs'.map some)) ∧
      (τ.openBody (βs.map some)).substLifetimes ρ = τ.openBody (βs'.map some) ∧
      (τ'.openBody (βs.map some)).substLifetimes ρ = τ'.openBody (βs'.map some) := by
  obtain ⟨βs', ρ, hfr', hmap, hfixK, hfix₀, hfix₁, -⟩ :=
    BC.fnPtr_swap_fresh_set (Γ.lifetimes ∪ Y ∪ G) hfr
  obtain ⟨hC₀, hτs₀, hτ₀⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C)
    (τs := τs) (τ := τ)
  obtain ⟨hC₁, hτs₁, hτ₁⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C')
    (τs := τs') (τ := τ')
  have hfixK' : ∀ x ∈ K.lifetimes, ρ.symm x = x := fun x hx => by
    conv_lhs => rw [← hfixK x hx]
    simp
  have hle₂ : BC.Ctx.Le K (Γ.toLftCtx.substLifetimes ρ.symm) := by
    have := hle.substLifetimes ρ.symm
    rwa [BC.LftCtx.substLifetimes_eq_self ρ.symm hfixK'] at this
  have hβK : ∀ β ∈ βs, β ∉ K.live := by
    intro β hβ hl
    obtain ⟨-, -, hd⟩ := hfr
    have hKl : β ∈ K.lifetimes := by
      simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hl)
    have : β ∈ βs.toFinset ∩ (K.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes ∪
        (BC.Value.fnPtr n C' τs' τ').allLifetimes) := Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr hβ, Finset.mem_union_left _ (Finset.mem_union_left _ hKl)⟩
    rw [hd] at this
    exact Finset.notMem_empty _ this
  have hext := hle₂.extend hβK (BC.LftVarConstraint.openFree (βs.map some) C')
  have hρext : BC.LftCtx.substLifetimes ρ ((Γ.toLftCtx.substLifetimes ρ.symm).extend βs
      (BC.LftVarConstraint.openFree (βs.map some) C')) =
      Γ.toLftCtx.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C') := by
    rw [BC.LftCtx.extend_substLifetimes, BC.LftVarConstraint.substLifetimes_openFree, hmap,
      BC.LftVarConstraint.substLifetimes_eq_self (fun x hx => hfix₁ x (hC₁ x hx)),
      BC.LftCtx.substLifetimes_symm']
  have hclosed : ∀ C₀ : List BC.LftVarConstraint,
      (∀ x ∈ BC.LftVarConstraint.lifetimes C₀, ρ x = x) →
      BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (βs.map some) C₀) →
      BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (βs'.map some) C₀) := by
    intro C₀ hfix h
    rw [← BC.LftVarConstraint.closed_substLifetimes_iff (f := ρ),
      BC.LftVarConstraint.substLifetimes_openBody, hmap,
      BC.LftVarConstraint.substLifetimes_eq_self hfix] at h
    exact h
  have hopen : ∀ x : BC.Value, (∀ y ∈ x.allLifetimes, ρ y = y) →
      (x.openBody (βs.map some)).substLifetimes ρ = x.openBody (βs'.map some) := by
    intro x hx
    rw [BC.Value.substLifetimes_openBody, hmap, BC.Value.substLifetimes_eq_self hx]
  refine ⟨βs', ρ, hfr', hclosed C' (fun x hx => hfix₁ x (hC₁ x hx)) hC',
    hclosed C (fun x hx => hfix₀ x (hC₀ x hx)) hC, ?_, hext, hρext, ?_,
    fun k hk => hopen _ (fun y hy => hfix₀ y (hτs₀ _ (List.getElem_mem hk) y hy)),
    fun k hk => hopen _ (fun y hy => hfix₁ y (hτs₁ _ (List.getElem_mem hk) y hy)),
    hopen _ (fun y hy => hfix₀ y (hτ₀ y hy)), hopen _ (fun y hy => hfix₁ y (hτ₁ y hy))⟩
  · intro c hc
    have hc' : c ∈ BC.LftOptConstraint.substLifetimes ρ
        (BC.LftVarConstraint.openFree (βs.map some) C) := by
      rw [BC.LftVarConstraint.substLifetimes_openFree, hmap,
        BC.LftVarConstraint.substLifetimes_eq_self (fun x hx => hfix₀ x (hC₀ x hx))]
      exact hc
    obtain ⟨c₀, hc₀, rfl⟩ := BC.LftOptConstraint.mem_substLifetimes.mp hc'
    rw [← hρext]
    exact BC.LftLe.substLifetimes ρ (hext.lftLe (hsat c₀ hc₀))
  · rw [Finset.image_image]
    have : (⇑ρ ∘ ⇑ρ.symm) = id := by
      funext x
      exact ρ.apply_symm_apply x
    rw [this, Finset.image_id]

/-- The function-pointer cases of P-mono at `+`. -/
theorem fnPosHandlers {D : BC.DeclCtx} {Δ : TyVarCtx} : FnPosHandlers D Δ := by
  refine ⟨?_, ?_⟩
  · intro K K₁ v₀ v₁ n C C' τs τs' τ τ' βs hv₀ hv₁ hlen hfr hC' hK₁ hC hsat hargs ihret Γ G Γ_b hle
    subst hv₀ hv₁ hK₁
    obtain ⟨βs', ρ, hfr', hC'', hC₂, hsat', hext, hρext, hG, hτs, hτs', hτ, hτ'⟩ :=
      fnPos_swap (G := G) (Y := Γ_b.lifetimes) hfr hC' hC hsat hle
    have hΓnew : (Γ.liftExtend βs' (BC.LftVarConstraint.openFree (βs'.map some) C')).toLftCtx =
        BC.LftCtx.substLifetimes ρ (LftCtx.ofBC ((Γ.toLftCtx.substLifetimes ρ.symm).extend βs
          (BC.LftVarConstraint.openFree (βs.map some) C'))).toLftCtx := hρext.symm
    refine .fnPtrPos (ε := .pos Γ_b) (Γ_b := Γ_b) (by simp) rfl rfl hlen hfr' hC'' rfl hC₂ hsat' ?_ ?_
    · intro k hk
      have h := (BC.subtypeBlock_substLifetimes (D := D) (Δ := Δ.toBC)).1
        (BC.SharedSubtype.mono hext (hargs k hk)) (σ := ρ)
      rw [hρext, hτs' k (by omega), hτs k hk] at h
      exact SharedSubtypeMixed.of_bc_le_pol (fun _ h => nomatch h) h (BC.Ctx.Le.refl _)
    · have h := (ihret _ (G.image ρ.symm) (LftCtx.substLifetimes ρ.symm Γ_b)
      hext).substLifetimes_pol ρ hΓnew ⟨Γ_b, rfl, (BC.LftCtx.substLifetimes_symm' ρ _).symm,
        fun g r _ ha => by
          obtain ⟨⟨g₀, a₀⟩, ha', he⟩ := Finset.mem_image.mp ha
          simp only [Prod.map, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simpa using ha'⟩
      rw [hG, hτ, hτ'] at h
      exact h
  · intro K K₁ Α v₀ v₁ n C C' τs τs' τ τ' βs hv₀ hv₁ hlen hfr hC' hK₁ hC hsat hargs ihret Γ G
      Γ_b hle
    subst hv₀ hv₁ hK₁
    obtain ⟨βs', ρ, hfr', hC'', hC₂, hsat', hext, hρext, hG, hτs, hτs', hτ, hτ'⟩ :=
      fnPos_swap (G := G) (Y := Γ_b.lifetimes) hfr hC' hC hsat hle
    have hΓnew : (Γ.liftExtend βs' (BC.LftVarConstraint.openFree (βs'.map some) C')).toLftCtx =
        BC.LftCtx.substLifetimes ρ (LftCtx.ofBC ((Γ.toLftCtx.substLifetimes ρ.symm).extend βs
          (BC.LftVarConstraint.openFree (βs.map some) C'))).toLftCtx := hρext.symm
    refine .fnPtrPos (ε := .pos Γ_b) (Γ_b := Γ_b) (by simp) rfl rfl hlen hfr' hC'' rfl hC₂ hsat' ?_ ?_
    · intro k hk
      have h := (BC.subtypeBlock_substLifetimes (D := D) (Δ := Δ.toBC)).2.1
        (BC.Subtype.mono hext (hargs k hk)) (σ := ρ)
      rw [hρext, hτs' k (by omega), hτs k hk, Finset.image_empty] at h
      exact SubtypeMixed.of_bc_le_pol (fun _ h => nomatch h) h (BC.Ctx.Le.refl _)
    · have h := (ihret _ (G.image ρ.symm) (LftCtx.substLifetimes ρ.symm Γ_b)
      hext).substLifetimes_pol ρ hΓnew ⟨Γ_b, rfl, (BC.LftCtx.substLifetimes_symm' ρ _).symm,
        fun g r _ ha => by
          obtain ⟨⟨g₀, a₀⟩, ha', he⟩ := Finset.mem_image.mp ha
          simp only [Prod.map, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simpa using ha'⟩
      rw [hG, hτ, hτ', Finset.image_empty] at h
      exact h

/-- **P-mono at `+`** (spec § 2.5 P-mono). Function pointers are read by `-FnPtr-Pos`, whose
    `β⃗` must be fresh for `lifetimes(Γ) ∪ G` (RC-1), while BC's `Subtype-FnPtr` opens them
    fresh for `lifetimes(K)` only (`fnPosHandlers`). -/
private theorem ofBC_pos {D : BC.DeclCtx} {Δ : TyVarCtx} :
    (∀ {K : BC.LftCtx} {Γ Γ_b : LftCtx} {G : Finset BC.Lifetime} {τ τ' : BC.Value},
      BC.SharedSubtype D Δ.toBC K τ τ' → BC.Ctx.Le K Γ.toLftCtx →
        SharedSubtypeMixed D Δ Γ G (.pos Γ_b) τ τ') ∧
    (∀ {K : BC.LftCtx} {Γ Γ_b : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet}
      {τ τ' : BC.Value}, BC.Subtype D Δ.toBC K Α τ τ' → BC.Ctx.Le K Γ.toLftCtx →
        SubtypeMixed D Δ Γ G (.pos Γ_b) Α τ τ') ∧
    (∀ {K : BC.LftCtx} {Γ Γ_b : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet}
      {inside : Bool} {τ : BC.Value}, BC.Forgettable D Δ.toBC K Α inside τ →
        BC.Ctx.Le K Γ.toLftCtx → ForgettableMixed D Δ Γ G (.pos Γ_b) Α inside τ) :=
  have hB := ofBCBlock (D := D) (Δ := Δ) (fun ε => ∃ b, ε = .pos b)
    fun _ _ => ⟨fnPosHandlers, fun b => ⟨b, rfl⟩⟩
  ⟨fun h hK => hB.1 h _ _ _ ⟨_, rfl⟩ hK, fun h hK => hB.2.1 h _ _ _ ⟨_, rfl⟩ hK,
    fun h hK => hB.2.2 h _ _ _ ⟨_, rfl⟩ hK⟩

/-- **P-mono at every polarity**: `K ⊢ ≤&` ⇒ `⊢_G^ε ≤&` in every `Γ` weaker than `K`. -/
theorem SharedSubtypeMixed.of_bc_le_any {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {τ τ' : BC.Value}
    (h : BC.SharedSubtype D Δ.toBC K τ τ') (hK : BC.Ctx.Le K Γ.toLftCtx) :
    SharedSubtypeMixed D Δ Γ G ε τ τ' := by
  by_cases hε : ∃ Γ_b, ε = .pos Γ_b
  · obtain ⟨Γ_b, rfl⟩ := hε
    exact ofBC_pos.1 h hK
  · exact SharedSubtypeMixed.of_bc_le_pol (fun Γ_b hb => hε ⟨Γ_b, hb⟩) h hK

/-- **P-mono at every polarity**: `K ⊢ ≤` ⇒ `⊢_G^ε ≤` in every `Γ` weaker than `K`. -/
theorem SubtypeMixed.of_bc_le_any {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : BC.Subtype D Δ.toBC K Α τ τ') (hK : BC.Ctx.Le K Γ.toLftCtx) :
    SubtypeMixed D Δ Γ G ε Α τ τ' := by
  by_cases hε : ∃ Γ_b, ε = .pos Γ_b
  · obtain ⟨Γ_b, rfl⟩ := hε
    exact ofBC_pos.2.1 h hK
  · exact SubtypeMixed.of_bc_le_pol (fun Γ_b hb => hε ⟨Γ_b, hb⟩) h hK

/-- **P-mono at every polarity** for forgettability (`ForgettableMixed` has no polarity-specific
    rule: `ofBCBlock` at `+`). -/
theorem ForgettableMixed.of_bc_le_any {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
    {τ : BC.Value} (h : BC.Forgettable D Δ.toBC K Α inside τ) (hK : BC.Ctx.Le K Γ.toLftCtx) :
    ForgettableMixed D Δ Γ G ε Α inside τ := by
  by_cases hε : ∃ Γ_b, ε = .pos Γ_b
  · obtain ⟨Γ_b, rfl⟩ := hε
    exact ofBC_pos.2.2 h hK
  · exact ForgettableMixed.of_bc_le_pol (fun Γ_b hb => hε ⟨Γ_b, hb⟩) h hK

end BorrowCheck.LLBCA

end
