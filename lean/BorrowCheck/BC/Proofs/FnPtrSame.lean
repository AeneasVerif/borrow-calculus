/-
  BorrowCheck.BC.Proofs.FnPtrSame — `Subtype-FnPtr` and `SharedSubtype-FnPtr` from premises
  in the shape of the uninstantiated rules: both pointers have the same arity `n` and are
  opened at the same fresh `β⃗`, the components being compared in
  `Γ'' = Γ' ∪ {β⃗, open(β⃗, C')}`. The rules then hold with the instantiation `ι⃗ := β⃗` and
  any fresh `δ`: the comparisons are weakened from `Γ''` to `Γ''.freshBelow δ`
  (`Ctx.LeExcept.freshBelow_self`, `subtypeBlock_leExcept`). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.WeakenExcept

@[expose] public section

open scoped Classical

namespace BorrowCheck.BC

/-- `Γ.freshBelow δ` weakens `Γ` except on `δ`. -/
theorem Ctx.LeExcept.freshBelow_self (Γ : LftCtx) (δ : Lifetime) :
    Ctx.LeExcept {δ} Γ (Γ.freshBelow δ) := by
  refine ⟨fun c hc => .assum (Finset.mem_union_left _ hc), fun x hx hl => .mem fun hl' => ?_⟩
  rcases Finset.mem_insert.mp hl' with he | hl'
  · exact hx (Finset.mem_singleton.mpr he)
  · exact hl hl'

/-- Subtyping at `∅` survives the addition of a fresh lifetime below the live ones, in every
    mode. -/
theorem SubtypeM.weaken_freshBelow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode}
    {v₀ v₁ : Value} (h : SubtypeM D Δ Γ ∅ m v₀ v₁) {δ : Lifetime} (hδΓ : δ ∉ Γ.live)
    (hδ₀ : δ ∉ v₀.fullLifetimes) (hδ₁ : δ ∉ v₁.fullLifetimes) :
    SubtypeM D Δ (Γ.freshBelow δ) ∅ m v₀ v₁ :=
  subtypeMBlock_leExcept.1 h _ _ (Ctx.LeExcept.freshBelow_self Γ δ)
    (fun _ hz => Finset.mem_singleton.mp hz ▸ hδΓ)
    (fun _ hz => Finset.mem_singleton.mp hz ▸ hδ₀)
    (fun _ hz => Finset.mem_singleton.mp hz ▸ hδ₁)
    (fun z _ hm => by simp [LftSet.lifetimes] at hm)

/-- Shared subtyping survives the addition of a fresh lifetime below the live ones. -/
theorem SharedSubtype.weaken_freshBelow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁) {δ : Lifetime} (hδΓ : δ ∉ Γ.live)
    (hδ₀ : δ ∉ v₀.fullLifetimes) (hδ₁ : δ ∉ v₁.fullLifetimes) :
    SharedSubtype D Δ (Γ.freshBelow δ) v₀ v₁ :=
  SubtypeM.weaken_freshBelow h hδΓ hδ₀ hδ₁

/-- Subtyping at `∅` survives the addition of a fresh lifetime below the live ones. -/
theorem Subtype.weaken_freshBelow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} (h : Subtype D Δ Γ ∅ v₀ v₁) {δ : Lifetime} (hδΓ : δ ∉ Γ.live)
    (hδ₀ : δ ∉ v₀.fullLifetimes) (hδ₁ : δ ∉ v₁.fullLifetimes) :
    Subtype D Δ (Γ.freshBelow δ) ∅ v₀ v₁ :=
  SubtypeM.weaken_freshBelow h hδΓ hδ₀ hδ₁

/-- The ingredients of the function-pointer rules at the instantiation `ι⃗ := β⃗` and a
    fresh `δ`, from premises in the shape of the uninstantiated rules. -/
theorem fnPtr_same_setup {R : LftCtx → Value → Value → Prop} {Γ : LftCtx}
    {τ_fn τ'_fn : Value} {γ : Lifetime} {n : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} {βs : List Lifetime}
    (hweak : ∀ {Θ : LftCtx} {a b : Value} {δ : Lifetime}, R Θ a b → δ ∉ Θ.live →
      δ ∉ a.fullLifetimes → δ ∉ b.fullLifetimes → R (Θ.freshBelow δ) a b)
    (hv₁ : Value.replaceDead Γ γ τ'_fn = .fnPtr n C' τs' τ')
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n βs ((Γ.freshBelow γ).lifetimes ∪ τ_fn.fullLifetimes ∪ τ'_fn.fullLifetimes))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C'))
    (hsat : ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).SatisfiesList
      (LftVarConstraint.openFree (βs.map some) C))
    (hargs : ∀ k (hk : k < τs.length),
      R ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C'))
        ((τs'[k]'(hlen ▸ hk)).openBody (βs.map some)) (τs[k].openBody (βs.map some)))
    (hret : R ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C'))
      (τ.openBody (βs.map some)) (τ'.openBody (βs.map some))) :
    ∃ δ : Lifetime,
      δ ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪
        τ_fn.fullLifetimes ∪ τ'_fn.fullLifetimes ∧
      (∀ ι ∈ βs, LftLive (((Γ.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ι) ∧
      (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow
        δ).SatisfiesList (LftVarConstraint.openFree (βs.map some) C) ∧
      (∀ k (hk : k < τs.length),
        R (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ)
          ((τs'[k]'(hlen ▸ hk)).openBody (βs.map some)) (τs[k].openBody (βs.map some))) ∧
      R (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ)
        (τ.openBody (βs.map some)) (τ'.openBody (βs.map some)) := by
  unfold Value.replaceDead at hv₁
  obtain ⟨C₁, τs₁, τ₁, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
  have hv₁' := hv₁
  simp only [Value.mapOptLifetimes, Value.fnPtr.injEq] at hv₁'
  obtain ⟨-, rfl, rfl, rfl⟩ := hv₁'
  set Γ'' := (Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
    (LftVarConstraint.mapFree (Γ.substDead γ) C₁)) with hΓ''
  obtain ⟨δ, hδ⟩ := Infinite.exists_notMem_finset (Γ''.lifetimes ∪ τ_fn.fullLifetimes ∪
    (Value.fnPtr n C₁ τs₁ τ₁).fullLifetimes ∪ (Value.fnPtr n C τs τ).fullLifetimes ∪
    (Value.fnPtr n (LftVarConstraint.mapFree (Γ.substDead γ) C₁)
      (τs₁.map (Value.mapOptLifetimes (Γ.substDead γ)))
      (τ₁.mapOptLifetimes (Γ.substDead γ))).fullLifetimes ∪ βs.toFinset)
  simp only [Finset.mem_union, List.mem_toFinset, not_or] at hδ
  obtain ⟨⟨⟨⟨⟨hδΓ, hδf⟩, hδg⟩, hδ₀⟩, hδ₁⟩, hδβ⟩ := hδ
  have hδl : δ ∉ Γ''.live := fun hm => hδΓ (by
    simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hm))
  obtain ⟨hC₀X, hτs₀X, hτ₀X⟩ := Value.fullLifetimes_fnPtr_components (n := n) (C := C)
    (τs := τs) (τ := τ)
  obtain ⟨-, hτs₁X, hτ₁X⟩ := Value.fullLifetimes_fnPtr_components (n := n)
    (C := LftVarConstraint.mapFree (Γ.substDead γ) C₁)
    (τs := τs₁.map (Value.mapOptLifetimes (Γ.substDead γ)))
    (τ := τ₁.mapOptLifetimes (Γ.substDead γ))
  have hop : ∀ (x : Value) (X : Finset Lifetime), δ ∉ X → (∀ y ∈ x.fullLifetimes, y ∈ X) →
      δ ∉ (x.openBody (βs.map some)).fullLifetimes := fun x X hX hx hm => by
    rcases Value.mem_fullLifetimes_openBody hm with hm | hm
    · exact hX (hx δ hm)
    · exact hδβ hm
  have hle := Ctx.LeExcept.freshBelow_self Γ'' δ
  refine ⟨δ, by simp only [Finset.mem_union, not_or]; exact ⟨⟨hδΓ, hδf⟩, hδg⟩,
    fun ι hι => Finset.mem_insert_of_mem (LftCtx.mem_extend_replaced_live hC' (Or.inr hι)),
    fun c hc => ?_, fun k hk => ?_, ?_⟩
  · refine hle.lftLe (hsat c hc) (fun z hz he => ?_)
    rw [Finset.mem_singleton.mp hz] at he
    rcases (LftVarConstraint.openFree_endpoints hc).1 δ he with h | h
    · exact hδβ h
    · exact hδ₀ (hC₀X δ h)
  · exact hweak (hargs k hk) hδl (hop _ _ hδ₁ (hτs₁X _ (List.getElem_mem _)))
      (hop _ _ hδ₀ (hτs₀X _ (List.getElem_mem hk)))
  · exact hweak hret hδl (hop _ _ hδ₀ hτ₀X) (hop _ _ hδ₁ hτ₁X)

/-- **`Subtype-FnPtr` from premises of the uninstantiated shape** (same arity, both
    pointers opened at `β⃗`, compared in `Γ''`): instantiate at `ι⃗ := β⃗`. Every mode. -/
theorem SubtypeM.fnPtr_same {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' Γ'' : LftCtx} {Α : LftSet}
    {m : SubtypeMode}
    {τ_fn τ'_fn : Value} {γ : Lifetime} {n : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} {βs : List Lifetime}
    (hγ : γ ∉ Γ.lifetimes ∪ τ_fn.fullLifetimes ∪ τ'_fn.fullLifetimes)
    (hΓ' : Γ' = Γ.freshBelow γ)
    (hv₀ : Value.replaceDead Γ γ τ_fn = .fnPtr n C τs τ)
    (hv₁ : Value.replaceDead Γ γ τ'_fn = .fnPtr n C' τs' τ')
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n βs (Γ'.lifetimes ∪ τ_fn.fullLifetimes ∪ τ'_fn.fullLifetimes))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C'))
    (hΓ'' : Γ'' = Γ'.extend βs (LftVarConstraint.openFree (βs.map some) C'))
    (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C))
    (hsat : Γ''.SatisfiesList (LftVarConstraint.openFree (βs.map some) C))
    (hargs : ∀ k (hk : k < τs.length),
      SubtypeM D Δ Γ'' ∅ .fnptr (τs'[k].openBody (βs.map some))
        (τs[k].openBody (βs.map some)))
    (hret : SubtypeM D Δ Γ'' ∅ .fnptr (τ.openBody (βs.map some)) (τ'.openBody (βs.map some))) :
    SubtypeM D Δ Γ Α m τ_fn τ'_fn := by
  subst hΓ' hΓ''
  obtain ⟨δ, hδ, hlive, hsat', hargs', hret'⟩ := fnPtr_same_setup
    (R := fun Θ a b => SubtypeM D Δ Θ ∅ .fnptr a b)
    (fun h hδΓ hδ₀ hδ₁ => h.weaken_freshBelow hδΓ hδ₀ hδ₁) hv₁ hlen hfr hC' hsat hargs hret
  exact .fnPtr (Value.not_mem_union_lifetimes_of_full hγ) rfl hv₀ hv₁ hlen
    (hfr.mono (Value.union_lifetimes_subset_fullLifetimes _ _ _)) hC' rfl
    (Value.not_mem_union_lifetimes_of_full hδ) rfl hfr.1 hlive hC hsat' hargs' hret'

/-- **`SharedSubtype-FnPtr` from premises of the uninstantiated shape**. -/
theorem SharedSubtype.fnPtr_same {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' Γ'' : LftCtx}
    {τ_fn τ'_fn : Value} {γ : Lifetime} {n : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} {βs : List Lifetime}
    (hγ : γ ∉ Γ.lifetimes ∪ τ_fn.fullLifetimes ∪ τ'_fn.fullLifetimes)
    (hΓ' : Γ' = Γ.freshBelow γ)
    (hv₀ : Value.replaceDead Γ γ τ_fn = .fnPtr n C τs τ)
    (hv₁ : Value.replaceDead Γ γ τ'_fn = .fnPtr n C' τs' τ')
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n βs (Γ'.lifetimes ∪ τ_fn.fullLifetimes ∪ τ'_fn.fullLifetimes))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C'))
    (hΓ'' : Γ'' = Γ'.extend βs (LftVarConstraint.openFree (βs.map some) C'))
    (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C))
    (hsat : Γ''.SatisfiesList (LftVarConstraint.openFree (βs.map some) C))
    (hargs : ∀ k (hk : k < τs.length),
      SubtypeM D Δ Γ'' ∅ .fnptr (τs'[k].openBody (βs.map some))
        (τs[k].openBody (βs.map some)))
    (hret : SubtypeM D Δ Γ'' ∅ .fnptr (τ.openBody (βs.map some)) (τ'.openBody (βs.map some))) :
    SharedSubtype D Δ Γ τ_fn τ'_fn :=
  SubtypeM.fnPtr_same hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hC hsat hargs hret

/-- **`Subtype-FnPtr` from premises of the uninstantiated shape**. -/
theorem Subtype.fnPtr_same {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' Γ'' : LftCtx} {Α : LftSet}
    {τ_fn τ'_fn : Value} {γ : Lifetime} {n : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} {βs : List Lifetime}
    (hγ : γ ∉ Γ.lifetimes ∪ τ_fn.fullLifetimes ∪ τ'_fn.fullLifetimes)
    (hΓ' : Γ' = Γ.freshBelow γ)
    (hv₀ : Value.replaceDead Γ γ τ_fn = .fnPtr n C τs τ)
    (hv₁ : Value.replaceDead Γ γ τ'_fn = .fnPtr n C' τs' τ')
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n βs (Γ'.lifetimes ∪ τ_fn.fullLifetimes ∪ τ'_fn.fullLifetimes))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C'))
    (hΓ'' : Γ'' = Γ'.extend βs (LftVarConstraint.openFree (βs.map some) C'))
    (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C))
    (hsat : Γ''.SatisfiesList (LftVarConstraint.openFree (βs.map some) C))
    (hargs : ∀ k (hk : k < τs.length),
      SubtypeM D Δ Γ'' ∅ .fnptr (τs'[k].openBody (βs.map some))
        (τs[k].openBody (βs.map some)))
    (hret : SubtypeM D Δ Γ'' ∅ .fnptr (τ.openBody (βs.map some)) (τ'.openBody (βs.map some))) :
    Subtype D Δ Γ Α τ_fn τ'_fn :=
  SubtypeM.fnPtr_same hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hC hsat hargs hret

end BorrowCheck.BC

end
