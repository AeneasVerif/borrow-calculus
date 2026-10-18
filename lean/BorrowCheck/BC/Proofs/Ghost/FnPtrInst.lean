/-
  BorrowCheck.BC.Proofs.Ghost.FnPtrInst — F-inst: a (shared) subtyping between
  function-pointer types, opened at the lifetime arguments `α⃗` of a call.

  `Eval-CallPtr` (`doc/BC/13-statements.typ`) instantiates the binder of the
  pointer type it sees at the live lifetimes `α⃗` of the call and checks
  `Γ ⊢ open(α⃗, C')` there. F-open (`BC/Proofs/FnPtrOpen.lean`) only gives the
  premises of `Subtype-FnPtr` at *fresh* opening lifetimes `β⃗`, in the extended
  context `Γ ∪ {β⃗, open(β⃗, C')}`. F-inst instantiates them at `α⃗`, in `Γ`
  itself:

  * the renaming `β⃗ ↦ α⃗` is an order morphism from `Γ ∪ {β⃗, open(β⃗, C')}` to
    `Γ` as soon as `Γ ⊢ open(α⃗, C')` (`LftCtx.extend_renMorphism`). In
    particular a binder killed on opening (constrained below a dead lifetime)
    is sent to a dead lifetime: no live `α_i` can instantiate it
    (`LftCtx.extend_killed_inst_dead`);
  * subtyping is transported along order morphisms
    (`Subtype.substLifetimes_of_morphism`, `Ghost/LftRenMorphism.lean`).
-/
module

public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.WFReopen
public import BorrowCheck.BC.Proofs.Ghost.LftRenMorphism

@[expose] public section

namespace BorrowCheck.BC

/-- A renaming sending pairwise distinct lifetimes `β⃗` to `α⃗` and fixing every
    other lifetime. -/
theorem exists_rename_list : ∀ {βs : List Lifetime} {αs : List Lifetime},
    βs.Nodup → βs.length = αs.length →
    ∃ ρ : Lifetime → Lifetime, βs.map ρ = αs ∧ ∀ x, x ∉ βs → ρ x = x
  | [], [], _, _ => ⟨id, rfl, fun _ _ => rfl⟩
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | β :: βs, α :: αs, hnd, hlen => by
      obtain ⟨hβ, hnd'⟩ := List.nodup_cons.mp hnd
      obtain ⟨ρ, hmap, hfix⟩ := exists_rename_list hnd' (Nat.succ.inj hlen)
      refine ⟨Function.update ρ β α, ?_, fun x hx => ?_⟩
      · simp only [List.map_cons, Function.update_self, List.cons.injEq, true_and]
        rw [← hmap]
        exact List.map_congr_left fun b hb =>
          Function.update_of_ne (fun h => hβ (by subst h; exact hb)) _ _
      · simp only [List.mem_cons, not_or] at hx
        rw [Function.update_of_ne hx.1]
        exact hfix x hx.2

/-! ### The opened context is mapped into `Γ` -/

section ExtendMorphism

variable {Γ : LftCtx} {βs : List Lifetime} {C : List LftOptConstraint}
  {ρ : Lifetime → Lifetime}

/-- Before killing, the renaming is an order morphism of the opened context. -/
private theorem extendPre_renMorphism (hβ : ∀ β ∈ βs, β ∉ Γ.live)
    (hfix : ∀ x, x ∉ βs → ρ x = x)
    (hsat : Γ.SatisfiesList (LftOptConstraint.substLifetimes ρ C)) :
    LftRenMorphism ρ (Γ.extendPre βs C) Γ := by
  have hfixΓ : ∀ x ∈ Γ.live, ρ x = x := fun x hx => hfix x fun hb => hβ x hb hx
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v⟩ hc
    rcases LftCtx.mem_extendPre_constraints hc with hc | ⟨⟨c, hcC, hs, hl⟩, -⟩
    · rw [hfixΓ u (Γ.liveValid _ hc).1, hfixΓ v (Γ.liveValid _ hc).2]
      exact .assum hc
    · have h := hsat _ (List.mem_map_of_mem (f := fun c => (⟨c.shorter.map ρ, c.longer.map ρ⟩ :
        LftOptConstraint)) hcC)
      simp only [hs, hl, Option.map_some] at h
      exact h
  · intro x hx
    have hx' : x ∉ Γ.live ∧ x ∉ βs := by
      simpa [LftLive, LftCtx.mem_extendPre_live, not_or] using hx
    rw [hfix x hx'.2]
    exact .mem hx'.1

/-- **The opening of a binder is mapped into `Γ` by its instantiation.** If the
    renaming `ρ` fixes every lifetime but the fresh `β⃗`, and `Γ` satisfies the
    renamed constraints `ρ(C)`, then `ρ` is an order morphism from `Γ ∪ {β⃗, C}`
    (`doc/BC/04-lifetimes.typ`, § Bound lifetimes, *Extending a lifetime
    context*) to `Γ`. The lifetimes killed on opening are sent to dead lifetimes of
    `Γ`. -/
theorem LftCtx.extend_renMorphism (hβ : ∀ β ∈ βs, β ∉ Γ.live)
    (hfix : ∀ x, x ∉ βs → ρ x = x)
    (hsat : Γ.SatisfiesList (LftOptConstraint.substLifetimes ρ C)) :
    LftRenMorphism ρ (Γ.extend βs C) Γ := by
  classical
  have hP := extendPre_renMorphism hβ hfix hsat
  rw [LftCtx.extend_eq_killSet]
  refine ⟨fun c hc => hP.le c (Finset.mem_filter.mp hc).1, ?_⟩
  intro x hx
  by_cases hxP : LftLive (Γ.extendPre βs C) x
  · have hk : ∃ k ∈ Γ.extendKilled βs C,
        LftLe (Γ.extendPre βs C) (some x) (some k) := by
      by_contra hn
      exact hx (Finset.mem_filter.mpr ⟨hxP, hn⟩)
    obtain ⟨k, hkK, hxk⟩ := hk
    obtain ⟨-, c, hcC, hs, hd⟩ := LftCtx.mem_extendKilled.mp hkK
    have hle := hsat _ (List.mem_map_of_mem (f := fun c => (⟨c.shorter.map ρ, c.longer.map ρ⟩ :
        LftOptConstraint)) hcC)
    simp only [hs, Option.map_some] at hle
    have hkdead : LftDead Γ (some (ρ k)) := LftDead.leDead (hP.lftDead hd) hle
    exact LftDead.leDead hkdead (hP.lftLe hxk)
  · exact hP.dead x hxP

/-- **Killed binders cannot be instantiated by live lifetimes.** A lifetime of
    `Γ ∪ {β⃗, C}` killed on opening (or otherwise not live there) is sent to a
    dead lifetime of `Γ` by any instantiation `ρ` of `β⃗` satisfying `ρ(C)`; in
    particular, when the instantiation `ρ(β⃗)` consists of live lifetimes, every
    `β_i` stays live on opening. -/
theorem LftCtx.extend_inst_live (hβ : ∀ β ∈ βs, β ∉ Γ.live)
    (hfix : ∀ x, x ∉ βs → ρ x = x)
    (hsat : Γ.SatisfiesList (LftOptConstraint.substLifetimes ρ C))
    (hlive : ∀ β ∈ βs, LftLive Γ (ρ β)) :
    ∀ β ∈ βs, LftLive (Γ.extend βs C) β := by
  intro β hb
  by_contra hn
  cases (LftCtx.extend_renMorphism hβ hfix hsat).dead β hn with
  | mem h => exact h (hlive β hb)

end ExtendMorphism

/-! ### F-inst -/

section FnInst
variable {R : LftCtx → Value → Value → Prop}

/-- The premises of `Subtype-FnPtr` (`R = Subtype ∅`) or of
    `SharedSubtype-FnPtr` (`R = SharedSubtype`) for
    `fn<n>(τ⃗) → τ where C ≤ fn<n>(τ⃗') → τ' where C'`, *instantiated* at the
    lifetimes `α⃗` in `Γ` itself (instead of opened at fresh lifetimes in an
    extended context, `FnPremAt`): the shapes used by `Eval-CallPtr`. -/
def FnPremInst (R : LftCtx → Value → Value → Prop) (Γ : LftCtx) (αs : List Lifetime)
    (C : List LftVarConstraint) (τs : List Value) (τ : Value)
    (τs' : List Value) (τ' : Value) : Prop :=
  ∃ hlen : τs.length = τs'.length,
    LftVarConstraint.Closed (LftVarConstraint.openBody (αs.map some) C) ∧
    Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C) ∧
    (∀ k (hk : k < τs.length),
      R Γ ((τs'[k]'(hlen ▸ hk)).openBody (αs.map some)) (τs[k].openBody (αs.map some))) ∧
    R Γ (τ.openBody (αs.map some)) (τ'.openBody (αs.map some))

/-- Instantiating the opened constraints: renaming the opening `β⃗` of constraints
    avoiding `β⃗` gives their opening at the images. -/
private theorem openFree_rename {βs αs : List Lifetime} {ρ : Lifetime → Lifetime}
    (hmap : βs.map ρ = αs) {C : List LftVarConstraint}
    (hC : ∀ x ∈ LftVarConstraint.lifetimes C, ρ x = x) :
    LftOptConstraint.substLifetimes ρ (LftVarConstraint.openFree (βs.map some) C) =
      LftVarConstraint.openFree (αs.map some) C := by
  rw [LftVarConstraint.substLifetimes_openFree, hmap,
    LftVarConstraint.substLifetimes_eq_self hC]

/-- Instantiating an opened type. -/
private theorem openBody_rename {βs αs : List Lifetime} {ρ : Lifetime → Lifetime}
    (hmap : βs.map ρ = αs) {τ : Value} (hτ : ∀ x ∈ τ.allLifetimes, ρ x = x) :
    (τ.openBody (βs.map some)).substLifetimes ρ = τ.openBody (αs.map some) := by
  rw [Value.substLifetimes_openBody, hmap, Value.substLifetimes_eq_self hτ]

/-- **F-inst at one opening.** The premises of a function-pointer step opened at
    fresh lifetimes `β⃗` (`FnPremAt`) give them instantiated at any `α⃗` (of the
    right length) satisfying the target constraints, `Γ ⊢ open(α⃗, C')`, in `Γ`
    itself (`FnPremInst`). `R` must be transported along order morphisms between
    well-formed types. No liveness of `α⃗` is needed. -/
theorem FnPremAt.inst {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (htr : ∀ {ρ : Lifetime → Lifetime} {Ξ Γ' : LftCtx} {v w : Value},
      LftRenMorphism ρ Ξ Γ' → v.WellFormed D Δ → R Ξ v w →
        R Γ' (v.substLifetimes ρ) (w.substLifetimes ρ))
    {Γ : LftCtx} {n : Nat} {βs αs : List Lifetime}
    {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (hβ : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C' τs' τ').allLifetimes))
    (hwf₀ : (Value.fnPtr n C τs τ).WellFormed D Δ)
    (hwf₁ : (Value.fnPtr n C' τs' τ').WellFormed D Δ)
    (hαs : αs.length = n)
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C'))
    (h : FnPremAt R Γ βs C τs τ C' τs' τ') :
    FnPremInst R Γ αs C τs τ τs' τ' := by
  obtain ⟨hlen, -, -, hsatβ, hargs, hret⟩ := h
  obtain ⟨ρ, hmap, hfix⟩ := exists_rename_list hβ.2.1 (hβ.1.trans hαs.symm)
  have hfix₀ : ∀ x ∈ (Value.fnPtr n C τs τ).allLifetimes, ρ x = x := fun x hx =>
    hfix x fun hb => hβ.not_mem hb (by simp [hx])
  have hfix₁ : ∀ x ∈ (Value.fnPtr n C' τs' τ').allLifetimes, ρ x = x := fun x hx =>
    hfix x fun hb => hβ.not_mem hb (by simp [hx])
  have hc₀ := Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs) (τ := τ)
  have hc₁ := Value.allLifetimes_fnPtr_components (n := n) (C := C') (τs := τs') (τ := τ')
  have hβΓ : ∀ β ∈ βs, β ∉ Γ.live := fun β hb hl =>
    hβ.not_mem hb (by simp [LftCtx.lifetimes, hl])
  have hm : LftRenMorphism ρ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')) Γ :=
    LftCtx.extend_renMorphism hβΓ hfix
      (by rwa [openFree_rename hmap fun x hx => hfix₁ x (hc₁.1 x hx)])
  obtain ⟨hcl₀, hw₀s, hw₀⟩ := Value.WellFormed.fnPtr_at hD hwf₀ hβ.1
  obtain ⟨-, hw₁s, -⟩ := Value.WellFormed.fnPtr_at hD hwf₁ hβ.1
  obtain ⟨hcl, -, -⟩ := Value.WellFormed.fnPtr_at hD hwf₀ hαs
  refine ⟨hlen, hcl, ?_, fun k hk => ?_, ?_⟩
  · have hs := hm.satisfiesList hsatβ
    rwa [openFree_rename hmap fun x hx => hfix₀ x (hc₀.1 x hx)] at hs
  · have hk' : k < τs'.length := hlen ▸ hk
    have hs := htr hm (hw₁s _ (List.getElem_mem hk')) (hargs k hk)
    rwa [openBody_rename hmap fun x hx => hfix₁ x (hc₁.2.1 _ (List.getElem_mem hk') x hx),
      openBody_rename hmap fun x hx => hfix₀ x (hc₀.2.1 _ (List.getElem_mem hk) x hx)] at hs
  · have hs := htr hm hw₀ hret
    rwa [openBody_rename hmap fun x hx => hfix₀ x (hc₀.2.2 x hx),
      openBody_rename hmap fun x hx => hfix₁ x (hc₁.2.2 x hx)] at hs

/-- The instantiated premises of a reflexive step. -/
theorem FnPremInst.refl {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (hR : ∀ {Γ' : LftCtx} {v : Value}, R Γ' v v) {Γ : LftCtx} {n : Nat}
    {αs : List Lifetime} {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (hwf : (Value.fnPtr n C τs τ).WellFormed D Δ) (hαs : αs.length = n)
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C)) :
    FnPremInst R Γ αs C τs τ τs τ :=
  ⟨rfl, (Value.WellFormed.fnPtr_at hD hwf hαs).1, hsat, fun _ _ => hR, hR⟩

/-- The instantiated input premises, in the `getElem?` form of `Eval-CallPtr`. -/
theorem FnPremInst.arg {Γ : LftCtx} {αs : List Lifetime} {C : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} (h : FnPremInst R Γ αs C τs τ τs' τ')
    {k : Nat} {τ_k τ'_k : Value} (hk : τs[k]? = some τ_k) (hk' : τs'[k]? = some τ'_k) :
    R Γ (τ'_k.openBody (αs.map some)) (τ_k.openBody (αs.map some)) := by
  obtain ⟨hlen, -, -, hargs, -⟩ := h
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.mp hk'
  exact hargs k hlt

end FnInst

/-- **F-inst** (obstacle N10 of `reports/ghost-phase0.md`). A subtyping between
    two function-pointer types — possibly through `Subtype-Trans` and loans or
    `⊥` — instantiated at lifetimes `α⃗` satisfying the constraints of the
    *target* type, `Γ ⊢ open(α⃗, C')` (as `Eval-CallPtr` checks for the pointer
    type it sees), gives in `Γ` itself: the source constraints
    `Γ ⊢ open(α⃗, C)`, the inputs contravariantly
    `Γ ⊢ open(α⃗, τ'_k) ≤ open(α⃗, τ_k)` and the output covariantly
    `Γ ⊢ open(α⃗, τ) ≤ open(α⃗, τ')` (the premises of `Subtype-FnPtr`, read at
    `α⃗`). The target type must be well formed. -/
theorem Subtype.fnPtr_inst {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value}
    {τ τ' : Value}
    (h : Subtype D Δ Γ Α (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ'))
    (hwf : (Value.fnPtr n' C' τs' τ').WellFormed D Δ)
    {αs : List Lifetime} (hαs : αs.length = n')
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C')) :
    n = n' ∧ FnPremInst (SubR D Δ) Γ αs C τs τ τs' τ' := by
  have hwf₀ := (h.wellFormed_iff hD).mpr hwf
  rcases Subtype.fnPtr_open_at h with he | ⟨rfl, hall⟩
  · simp only [Value.fnPtr.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨rfl, FnPremInst.refl hD (Subtype.refl rfl) hwf hαs hsat⟩
  · obtain ⟨βs, hβ⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C' τs' τ').allLifetimes) n
    exact ⟨rfl, (hall βs hβ).inst hD
      (fun hm hv hs => Subtype.substLifetimes_of_morphism_empty hD hm hv hs)
      hβ hwf₀ hwf hαs hsat⟩

/-- **F-inst** for shared subtyping (see `Subtype.fnPtr_inst`). -/
theorem SharedSubtype.fnPtr_inst {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value}
    {τ τ' : Value}
    (h : SharedSubtype D Δ Γ (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ'))
    (hwf : (Value.fnPtr n' C' τs' τ').WellFormed D Δ)
    {αs : List Lifetime} (hαs : αs.length = n')
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C')) :
    n = n' ∧ FnPremInst (SharedR D Δ) Γ αs C τs τ τs' τ' := by
  have hwf₀ := (h.wellFormed_iff hD).mpr hwf
  rcases SharedSubtype.fnPtr_open_at h with he | ⟨rfl, hall⟩
  · simp only [Value.fnPtr.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨rfl, FnPremInst.refl hD (SharedSubtype.refl rfl) hwf hαs hsat⟩
  · obtain ⟨βs, hβ⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C' τs' τ').allLifetimes) n
    exact ⟨rfl, (hall βs hβ).inst hD
      (fun hm hv hs => SharedSubtype.substLifetimes_of_morphism hD hm hv hs)
      hβ hwf₀ hwf hαs hsat⟩

end BorrowCheck.BC

end
